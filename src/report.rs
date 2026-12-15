// Ported from legacy/src/report.cpp

use crate::internal::Internal;

// Provide nicely formatted progress report messages while running through
// the 'report' function below.  The code is so complex, because it should
// be easy to add and remove reporting of certain statistics, while still
// providing a nicely looking format with automatically aligned headers.
//
// The 'reports' are shown as 'c <char> ...' with '<char>' as follows:
//
// i  propagated learned unit clause
// O  backtracked after phases reset to original phase
// F  backtracked after flipping phases
// #  backtracked after randomly setting phases
// B  backtracked after resetting to best phases
// W  backtracked after local search improved phases
// b  blocked clause elimination
// G  before garbage collection
// C  after garbage collection
// /  compacted internal literals and remapped external to internal
// c  covered clause elimination
// d  decomposed binary implication graph and substituted equivalent literals
// 2  removed duplicated binary clauses
// e  bounded variable elimination round
// ^  variable elimination bound increased
// I  variable instantiation
// [  start of stable search phase
// ]  end of stable search phase
// {  start of unstable search phase
// }  end of unstable search phase
// P  preprocessing round (capital 'P')
// L  local search round
// *  start of solving without the need to restore clauses
// +  start of solving before restoring clauses
// r  start of solving after restoring clauses
// 1  end of solving returns satisfiable
// 0  end of solving returns unsatisfiable
// ?  end of solving due to interrupt
// k  binary backbone extraction ('kernel')
// l  lucky phase solving
// p  failed literal probing round (lower case 'p')
// .  before reducing redundant clauses
// f  flushed redundant clauses
// -  reduced redundant clauses
// ~  start of resetting phases
// R  restart
// s  subsumed clause removal round
// 3  ternary resolution round
// t  transition reduction of binary implication graph
// u  vivified tier1 clauses
// v  vivified tier2 clauses
// x  vivified tier3 clauses
// w  vivified irredundant clauses

/// A single formatted statistics column ('struct Report' in C++).
struct Report {
    header: &'static str,
    buffer: String,
    pos: i32,
}

impl Report {
    /// ('Report::Report' in C++)
    fn new(header: &'static str, precision: i32, min: i32, value: f64) -> Report {
        // Initial formatting with the given precision ('%-.<prec>f').
        let mut buffer = if precision < 0 {
            format!("{:.*}", (-precision - 1) as usize, value)
        } else {
            format!("{:.*}", precision as usize, value)
        };
        let width = buffer.len() as i32;
        if precision < 0 {
            buffer.push('%');
        }
        if width >= min {
            return Report {
                header,
                buffer,
                pos: 0,
            };
        }
        // Not wide enough: reformat with a minimal field width (the '%%' is
        // appended after the padded number, exactly as in C++).
        buffer = if precision < 0 {
            format!(
                "{:>width$.prec$}%",
                value,
                width = min as usize,
                prec = (-precision - 1) as usize
            )
        } else {
            format!(
                "{:>width$.prec$}",
                value,
                width = min as usize,
                prec = precision as usize
            )
        };
        Report {
            header,
            buffer,
            pos: 0,
        }
    }

    /// ('Report::print_header' in C++)
    fn print_header(&self, line: &mut [u8]) {
        let len = self.header.len() as i32;
        let mut j = self.pos - (len + 1) / 2 - 3;
        for i in -1..len {
            let ch = if i < 0 {
                b' '
            } else {
                self.header.as_bytes()[i as usize]
            };
            line[j as usize] = ch;
            j += 1;
        }
    }
}

// The following statistics are printed in columns, whenever 'report' is
// called.  For instance 'reduce' with prefix '-' will call it.  The other
// more interesting report is due to learning a unit, called iteration, with
// prefix 'i'.  To add another statistics column, add a corresponding entry
// in 'make_reports' below ('REPORTS' macro in C++).
//
//      HEADER, PRECISION, MIN, VALUE

/// Number of statistics columns ('num_reports' in C++).
const NUM_REPORTS: usize = 17;

impl Internal {
    /// Build the list of statistics columns ('REPORTS' macro expansion in
    /// C++).  The 'TIME'/'MB'/'REMAINING'/'TRAIL'/'BEST'/'TARGET' macros are
    /// inlined here.
    fn make_reports(&mut self) -> Vec<Report> {
        let mut reports: Vec<Report> = Vec::with_capacity(NUM_REPORTS);

        let time = if self.opts.reportsolve != 0 {
            self.solve_time()
        } else {
            self.time()
        };
        let mb = crate::resources::current_resident_set_size() as f64 / (1u64 << 20) as f64;
        // ('REMAINING' in C++)
        let remaining =
            crate::util::percent(self.stats.vars_active as f64, self.stats.variables_original as f64);
        // ('TRAIL' in C++)
        let trail = crate::util::percent(*self.averages.current.trail.slow, self.max_var as f64);

        reports.push(Report::new("seconds", 2, 5, time));
        reports.push(Report::new("MB", 0, 2, mb));
        reports.push(Report::new("level", 0, 2, *self.averages.current.level));
        reports.push(Report::new("reductions", 0, 1, self.stats.reductions as f64));
        reports.push(Report::new("restarts", 0, 3, self.stats.restart as f64));
        reports.push(Report::new("rate", 0, 2, *self.averages.current.decisions));
        reports.push(Report::new("conflicts", 0, 4, self.stats.conflicts as f64));
        reports.push(Report::new("redundant", 0, 4, self.stats.clauses_now_red as f64));
        reports.push(Report::new(
            "size/glue",
            1,
            2,
            crate::util::relative(*self.averages.current.size, *self.averages.current.glue.slow),
        ));
        reports.push(Report::new("size", 0, 1, *self.averages.current.size));
        reports.push(Report::new("glue", 0, 1, *self.averages.current.glue.slow));
        let stable = self.stable as usize;
        reports.push(Report::new("tier1", 0, 1, self.tier1[stable] as f64));
        reports.push(Report::new("tier2", 0, 1, self.tier2[stable] as f64));
        reports.push(Report::new("trail", -1, 2, trail));
        reports.push(Report::new("irredundant", 0, 4, self.stats.clauses_now_irr as f64));
        reports.push(Report::new("variables", 0, 3, self.stats.vars_active as f64));
        reports.push(Report::new("remaining", -1, 2, remaining));

        assert!(reports.len() == NUM_REPORTS);
        reports
    }

    pub fn report(&mut self, type_: char, verbose_level: i32) {
        if self.opts.report == 0 {
            return;
        }
        if self.opts.quiet != 0 || verbose_level > self.opts.verbose {
            return;
        }
        if !self.reported {
            assert!(self.lim.report == 0);
            self.reported = true;
            crate::MSG!(
                "{}time measured in {} time {}{}",
                unsafe { crate::terminal::TOUT.magenta_code() },
                if self.opts.realtime != 0 {
                    "real"
                } else {
                    "process"
                },
                if self.opts.reportsolve != 0 {
                    "in solving"
                } else {
                    "since initialization"
                },
                unsafe { crate::terminal::TOUT.normal_code() }
            );
        }
        let mut reports = self.make_reports();
        let n = reports.len();
        if self.lim.report == 0 {
            // Print the column headers (only after the first report of a
            // solve call).
            self.print_prefix();
            println!();
            let mut pos = 4i32;
            for r in reports.iter_mut() {
                let len = r.buffer.len() as i32;
                r.pos = pos + (len + 1) / 2;
                pos += len + 1;
            }
            let max_line = (pos + 20) as usize;
            let nrows = 3usize;
            let mut line = vec![b' '; max_line];
            for start in 0..nrows {
                for b in line.iter_mut() {
                    *b = b' ';
                }
                let mut i = start;
                while i < n {
                    reports[i].print_header(&mut line);
                    i += nrows;
                }
                // Trim trailing spaces.
                let mut i = max_line - 1;
                while i > 1 && line[i - 1] == b' ' {
                    i -= 1;
                }
                self.print_prefix();
                unsafe { crate::terminal::TOUT.yellow(false) };
                use std::io::Write;
                let _ = std::io::stdout().write_all(&line[..i]);
                unsafe { crate::terminal::TOUT.normal() };
                println!();
            }
            self.print_prefix();
            println!();
            drop(line);
            self.lim.report = 19;
        } else {
            self.lim.report -= 1;
        }
        self.print_prefix();
        // Color the report type character ('switch (type)' in C++).
        unsafe {
            let tout = &crate::terminal::TOUT;
            match type_ {
                '[' | ']' => tout.magenta(true),
                's' | 'b' | 'c' => tout.green(false),
                'e' => tout.green(true),
                'p' | '2' | '3' | 'u' | 'v' | 'w' | 'x' | 'f' | '=' => tout.blue(false),
                't' => tout.cyan(false),
                'd' => tout.blue(true),
                'z' | '!' => tout.cyan(true),
                '-' => tout.normal(),
                '/' => tout.yellow(true),
                'a' | 'n' => tout.red(false),
                '0' | '1' | '?' | 'i' => tout.bold(),
                'L' | 'P' => {
                    tout.bold();
                    tout.underline();
                }
                '(' | ')' => {
                    tout.bold();
                    tout.yellow(false);
                }
                '{' | '}' => tout.normal(),
                _ => {}
            }
        }
        print!("{}", type_);
        unsafe {
            let tout = &crate::terminal::TOUT;
            if self.stable || type_ == ']' {
                tout.magenta(false);
            } else if self.preprocessing || type_ == ')' {
                tout.bold();
                tout.yellow(false);
            } else if type_ != 'L' && type_ != 'P' {
                tout.normal();
            }
        }
        {
            let mut out = String::new();
            for r in &reports {
                out.push(' ');
                out.push_str(&r.buffer);
            }
            print!("{}", out);
        }
        if self.stable || type_ == 'L' || type_ == 'P' || type_ == ']' {
            unsafe { crate::terminal::TOUT.normal() };
        }
        println!();
        use std::io::Write;
        let _ = std::io::stdout().flush();
    }

    /// ('init_report_limits' in legacy/src/internal.cpp)
    pub fn init_report_limits(&mut self) {
        self.reported = false;
        self.lim.report = 0;
        self.lim.recompute_tier = 5000;
    }

    /// ('report_solving' in legacy/src/internal.cpp)
    pub fn report_solving(&mut self, res: i32) {
        if res == 10 {
            self.report('1', 0);
        } else if res == 20 {
            self.report('0', 0);
        } else {
            self.report('?', 0);
        }
    }
}
