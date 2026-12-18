// Ported from legacy/src/tier.cpp and legacy/src/tier.hpp

#![forbid(unsafe_code)]

use crate::internal::Internal;

/// Format a percentage the same way the C++ code does, i.e., using six
/// decimal digits and then truncating the result to the first five
/// characters ('std::to_string (...).substr (0, 5)' in 'tier.cpp').
fn tier_percent(a: u64, b: u64) -> String {
    let value = crate::util::percent(a as f64, b as f64);
    let formatted = format!("{:.6}", value);
    formatted.chars().take(5).collect()
}

impl Internal {
    /*------------------------------------------------------------------*/

    // Recompute the glue limits of the first and second tier of learned
    // clauses.  The limits are computed from the distribution of the glue
    // values of the clauses which have been used (i.e., bumped) so far.  The
    // first tier then contains the clauses with the smallest glue values
    // which make up 'opts.tier1limit' percent of all used clauses, while
    // the second tier contains the clauses which make up
    // 'opts.tier2limit' percent of all used clauses.

    pub fn recompute_tier(&mut self) {
        if self.opts.recomputetier == 0 {
            return;
        }

        self.stats.recomputed_tiers += 1;
        // The '1u << 16' in C++ is an 'unsigned' shift, but as the shift
        // count is at most 15 for the other branch the result is the same
        // for a 64-bit shift.
        let delta: i64 = if self.stats.recomputed_tiers >= 16 {
            1i64 << 16
        } else {
            1i64 << self.stats.recomputed_tiers
        };
        self.lim.recompute_tier = self.stats.conflicts + delta;
        crate::LOG!(
            "rescheduling in {} at {} (conflicts at {})",
            delta,
            self.lim.recompute_tier,
            self.stats.conflicts
        );

        // The 'stable' flag is used as index into the tier limits and the
        // usage statistics ('0=focused', '1=stable').
        let stable = self.stable as usize;

        debug_assert_eq!(
            self.stats.used[stable].iter().sum::<u64>(),
            self.stats.bump_used[stable]
        );

        if self.stats.bump_used[stable] == 0 {
            self.tier1[stable] = self.opts.reducetier1glue;
            self.tier2[stable] = self.opts.reducetier2glue;
            crate::LOG!("tier1 limit = {}", self.tier1[stable]);
            crate::LOG!("tier2 limit = {}", self.tier2[stable]);
            return;
        } else {
            let accumulated_tier1_limit =
                self.stats.bump_used[stable] * self.opts.tier1limit as u64 / 100;
            let accumulated_tier2_limit =
                self.stats.bump_used[stable] * self.opts.tier2limit as u64 / 100;
            self.tier1[stable] = 1;
            self.tier2[stable] = 1;
            let mut accumulated_used = self.stats.used[stable][0];
            let mut glue = 1usize;
            while glue < self.stats.used[stable].len() {
                let u = self.stats.used[stable][glue];
                accumulated_used += u;
                if accumulated_used >= accumulated_tier1_limit {
                    self.tier1[stable] = glue as i32;
                    break;
                }
                glue += 1;
            }
            while glue < self.stats.used[stable].len() {
                let u = self.stats.used[stable][glue];
                accumulated_used += u;
                if accumulated_used >= accumulated_tier2_limit {
                    self.tier2[stable] = glue as i32;
                    break;
                }
                glue += 1;
            }
        }

        debug_assert!(self.tier1[stable] > 0);

        debug_assert!(self.tier1[stable] != 0);
        debug_assert!(self.tier2[stable] != 0);

        if self.tier1[stable] < self.opts.tier1minglue {
            crate::LOG!(
                "tier1 limit of {} is too low, setting {} instead",
                self.tier1[stable],
                self.opts.tier1minglue
            );
            self.tier1[stable] = self.opts.tier1minglue;
        }
        if self.tier2[stable] < self.opts.tier2minglue {
            crate::LOG!(
                "tier2 limit of {} is too low, setting {} instead",
                self.tier2[stable],
                self.opts.tier2minglue
            );
            self.tier2[stable] = self.opts.tier2minglue;
        }
        if self.tier1[stable] >= self.tier2[stable] {
            self.tier2[stable] = self.tier1[stable] + 1;
        }
        debug_assert!(self.tier2[stable] > self.tier1[stable]);

        crate::PHASE!(
            "retiered",
            self.stats.recomputed_tiers,
            "tier1 limit = {} in {} mode, tier2 limit = {} in {} mode",
            self.tier1[stable],
            if stable != 0 { "stable" } else { "focused" },
            self.tier2[stable],
            if stable != 0 { "stable" } else { "focused" }
        );
    }

    /*------------------------------------------------------------------*/

    // Print the glue usage statistics of the two tiers for both the focused
    // and the stable mode.  If the range between the two tier limits is
    // too large only the first and the last few glue values are printed
    // and the ones in between are summarized.

    pub fn print_tier_usage_statistics(&mut self) {
        self.recompute_tier();

        for stable in [false, true] {
            let idx = stable as usize;

            let mut total_used: u64 = 0;
            for glue in 0..self.stats.used[idx].len() {
                total_used += self.stats.used[idx][glue];
            }

            let mode = if stable { "stable" } else { "focused" };
            let tier1 = self.tier1[idx] as usize;
            let tier2 = self.tier2[idx] as usize;
            if tier1 > tier2 && self.opts.reducetier1glue > self.opts.reducetier2glue {
                crate::MSG!("tier1 > tier 2 due to the options, giving up");
                break;
            }
            debug_assert!(tier1 <= tier2);
            let prefix;
            let suffix;
            let span = tier2.saturating_sub(tier1) + 1;
            const MAX_PRINTED: usize = 5;
            debug_assert!((MAX_PRINTED & 1) == 1);
            debug_assert!(MAX_PRINTED / 2 > 0);
            if span > MAX_PRINTED {
                prefix = tier1.saturating_add(MAX_PRINTED / 2).saturating_sub(1);
                suffix = tier2.saturating_sub(MAX_PRINTED / 2).saturating_add(1);
            } else {
                prefix = usize::MAX;
                suffix = 0;
            }

            // The C++ version computes the number of digits of the glue
            // values and the number of clauses, but never uses them.
            let mut accumulated_middle: u64 = 0;
            let mut glue_digits: i64 = 1;
            let mut clauses_digits: i64 = 1;
            for glue in 0..=self.stats.used[idx].len() {
                if glue < tier1 {
                    continue;
                }
                // The C++ version reads 'stats.used[stable][glue]' also for
                // 'glue == stats.used[stable].size ()', which is out of
                // bounds.  We use zero instead of reading beyond the end
                // of the vector.
                let used = self.stats.used[idx].get(glue).copied().unwrap_or(0);
                let mut tmp_glue: i64 = 0;
                let mut tmp_clauses: i64 = 0;
                if glue <= prefix || suffix <= glue {
                    tmp_glue = glue as i64;
                    tmp_clauses = used as i64;
                } else {
                    accumulated_middle += used;
                    if glue + 1 == suffix {
                        tmp_glue = (prefix + 1 + glue + 1) as i64;
                        tmp_clauses = accumulated_middle as i64;
                    }
                }
                if tmp_glue > glue_digits {
                    glue_digits = tmp_glue;
                }
                if tmp_clauses > clauses_digits {
                    clauses_digits = tmp_clauses;
                }
                if glue == tier2 {
                    break;
                }
            }
            let _ = (glue_digits, clauses_digits);

            accumulated_middle = 0;
            let mut accumulated: u64 = 0;
            let mut output = String::new();
            for glue in 0..=self.stats.used[idx].len() {
                // Out of bounds accesses are mapped to zero (see above).
                let used = self.stats.used[idx].get(glue).copied().unwrap_or(0);
                accumulated += used;
                if glue < tier1 {
                    continue;
                }
                if glue <= prefix || suffix <= glue + 1 {
                    output.push_str(mode);
                    output.push_str(" glue ");
                }
                if glue <= prefix || suffix <= glue {
                    output.push_str(&glue.to_string());
                    output.push_str(" used ");
                    output.push_str(&used.to_string());
                    output.push_str(" clauses ");
                    output.push_str(&tier_percent(used, total_used));
                    output.push('%');
                    output.push_str(" accumulated ");
                    output.push_str(&tier_percent(accumulated, total_used));
                    output.push('%');
                    if glue == tier1 {
                        output.push_str(" tier1");
                    }
                    if glue == tier2 {
                        output.push_str(" tier2");
                    }
                    crate::MSG!("{}", output);
                    output.clear();
                } else {
                    accumulated_middle += used;
                    if glue + 1 == suffix {
                        output.push_str(&(prefix + 1).to_string());
                        output.push('-');
                        output.push_str(&(suffix - 1).to_string());
                        output.push_str(" used ");
                        output.push_str(&accumulated_middle.to_string());
                        output.push_str(" clauses ");
                        output.push_str(&tier_percent(accumulated_middle, total_used));
                        output.push('%');
                        output.push_str(" accumulated ");
                        output.push_str(&tier_percent(accumulated, total_used));
                        output.push('%');
                        crate::MSG!("{}", output);
                        output.clear();
                    }
                }
                if glue == tier2 {
                    break;
                }
            }

            crate::LINE!();
        }
    }
}
