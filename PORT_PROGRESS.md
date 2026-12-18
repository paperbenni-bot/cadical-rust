# Rust Port Progress

## Status
- Goal: rewrite CaDiCaL (C++) in Rust.
- Strategy: port modules incrementally; track here.
- Build: Cargo crate at repo root; original C++ kept in `legacy/src`.

## Modules
- [x] utils (util, range, radix, random, message, terminal, file, format, logging, resources, profile, limit, signal, options, flags, stats, averages, ema)
- [x] data structures (clause, watch, bins, var, level, arena, phases, score, heap, queue)
- [x] core (internal + solver API implemented incl. `Internal::solve`; external layer merged into `Internal`; checker/proof/tracer implemented as APIs but proof tracing from the CLI is not wired yet)
- [x] search (propagate, decide, analyze, backtrack, minimize, shrink, restart, reduce, rephase updated to post-3.1.0 upstream)
- [x] preprocess (elim, elimfast, subsume, vivify, probe, decompose, cover, instantiate, ternary, transred, deduplicate, factor, gates, block, condition, lookahead, backbone, lucky, sweep(+citten), walk+ddfw, congruence gate extraction — congruence LRAT/proof production still stubbed)
- [x] apps (cadical CLI ported in `cadical.rs`; mobical ported in `mobical.rs` incl. trace replay and delta-debugging shrinker — mobical API tracing (`--trace`, CADICAL_API_TRACE) is implemented mobical-side and MOBICAL_MEMORY/MOBICAL_TERMINATE fuzzing as a documented subset (executor-allocation accounting; process-wide malloc interposition not ported); ipasir2 ported). Mobical's mock and replay external propagators are fully wired through `Solver::connect_external_propagator` (all nine `MF_*` forces, lemma/decision queues, replay action matching); upstream debug-only trail assertions can trip in debug builds identically to upstream. Mobical fork-based resource enforcement is implemented (MAP_SHARED stats, RLIMIT_CPU/AS in the child, parent wall-clock SIGTERM/SIGKILL deadline, upstream exit-code mapping 0-6; deviations documented in the file header). The Rust binary now provides its own `main` (`src/main.rs`, dispatching to cadical/mobical by program name) and the build needs no C/C++ at all (`build.rs` removed; citten ported to Rust in `src/kitten.rs`; `nm` shows no CaDiCaL C++ symbols in the binary). Differential check vs the C++ binary over `test/cnf` (85 files): 84 agree, 1 skipped (timeout); this exposed and fixed a `Solver::drop` crash on arena-resident clauses after GC (`free(): invalid pointer` on ph6/add64/add128/prime65537). Earlier, replaying `test/trace/reg*.trace` passed only 74/79 (`reg0048/0052/0056/0058/0060` failed the model check from model-extension bugs) — since fixed: (1) watch-list truncation on conflict break in `propagate` and 5 sibling propagators (truncate moved inside the `j != i` guard, as in legacy), (2) extension-stack pushes for weakened clauses were TODO no-ops in elim/block/decompose/sweep (now implemented; `Solver::new` eagerly allocates the external state), (3) restore now handles the new-format extension stacks (single + cube) with real clause finishing/reactivation; mobical trace replay is now 79/79 and regression tests were added (`test_replay_reg_traces_model_check` + solver-level repros)
- [x] library target: crate now builds `libcadical.a` (staticlib+rlib) exporting the ccadical/ipasir2/legacy ipasir C APIs plus the C++ `CaDiCaL::Solver` ABI (shim in `cppabi.rs` delegating to `ccadical_*`); upstream suites against the Rust build: `test/api` 18/18, `test/icnf` 6/6, `test/usage` 35/35. Rust unit tests via `cargo test` (318)
- [x] congruence eager rewriting: in-place gate rewriting ported with the named merge/unit producers implemented on top of simulation-verified derivations (producers superseded-by-simulation stubs resolved; remaining deviation is mechanism-level: reason-clause surgery replaced by keeping original defining clauses as the simulation pool)
- [x] performance vs upstream C++: after heap-comparator fix, accessor inlining, GC steal, clone elimination, radix skip-passes, fat LTO, clause flexible-array layout, header packing (56B→32B), accessor round 2 + prefetch, preprocessing clone elimination, and the adversarial breaker/optimizer loop (8 breaker + 7 optimizer rounds fixing walk/phase/ternary/vivify/elim/probe parity bugs), the latest 202-instance benchmark (`bench/results-final5.csv`, after the propagate watch-cursor rewrite that cut instructions by 9.4%) shows Rust at **0.938× geomean overall / 0.980× on the C++ ≥ 0.1s subset** vs C++ 3.1.0 (Rust faster), verdicts matching 201/202 (the one difference is a Rust win: php10 solved at 58.5s while C++ timed out), RSS geomean 0.73×, and SATLIB uf250/uuf250 at 0.988×/0.973×. With trajectories now bit-identical to C++, there is no trajectory luck in either direction — remaining variance is per-op cost within ±3% on sustained instances. PGO measured +0.32% (rejected); alternative allocators measured (mimalloc +0.15% with 3x RSS, jemalloc +0.80% with +31-50% RSS - rejected). Parallel DDFW portfolio implemented opt-in via `CADICAL_WALK_THREADS` with early exit (default serial; no benefit found on tested instances — documented in walk.rs). The loop converged: breaker rounds 7–8 found no fresh sustained outliers at larger scales.
- [x] correctness fuzzing (differential vs C++ oracle, independent proof checkers): final campaign on HEAD is clean — 1,018 random CNFs (k-SAT 2..6, planted, XOR-heavy, coloring, pigeonhole, Tseitin, edge cases, INCCNF) with 0 verdict mismatches / 0 invalid models / 0 asymmetric timeouts; 480 proofs (DRAT/LRAT × binary/text) independently validated; 200 online-check runs (`--check --checkproof=1/2`); 160 random option-toggle trials. Bugs found and fixed by the fuzzing loop: external-vs-internal `frozentab` conflation, watch table sized by `max_var` instead of reserved `vsize` (model divergence), re-entrant external notifications dropped during callbacks, stale literal level across external-reason learning (analyze/shrink), missing external-clause root units in LRAT chains, leaked subsume dummy clause, empty-clause proof-mode assert (upstream NDEBUG parity). Mobical random campaign: 60/61 propagator seeds, 41/41 default, 21/21 forces, 79/79 regression traces pass. cargo-fuzz targets added (`fuzz/`).
- [x] unsafe reduction (audit in /tmp/opencode/unsafe-audit/REPORT.md): `Vals` newtype owning the shifted value array; `#![forbid(unsafe_code)]` on 34 modules; terminal statics as atomics (`static mut` 3->0, `unsafe impl Send/Sync` 2->0, async-signal-safe handler); `Closure<'a>` lifetime-carrying reference (congruence 462->172 unsafe lines); `ClauseRef` newtype with safe accessors across core search (273->152) and all 20 preprocessing modules (1196->908); `WatchCursor` guard in propagation (49->16); `&self -> &mut` helpers removed (`mut_from_ref`). Behaviour verified identical (conflict counts, determinism, timing parity); ASan subsets clean. Also: typed `Reason` sentinels (pseudo-clause leak removed, `Var` stays 16B) and single-owner proof tracers with dead self-pointers removed (34 modules `forbid(unsafe_code)`, 0 `unsafe impl`, no `static mut` state). Unsafe lines ~2593 -> 1869 (-28%).
- [x] online proof checking (`Internal::check` with `Checker`/`LratChecker` ports connected via a FRAT-carrier feed at sync hooks; deviation documented in `internal.rs`); deferred `imports` activation (`Internal::imports`, `reserve_vars`, `declare_variable`, `activating_all_new_imported_literals` at the upstream propagate/decide/solve call sites)
- [x] Miri (UB checker) reach: `cfg(miri)` shims for rusage/pagesize/isatty; found and fixed 3 UB classes — clause literal provenance (`lit_ptr` stored with full-allocation provenance; 40B header, +1.3% on PHP(10,9)), trace-file mutation through `&self` (`UnsafeCell`), score-heap owner container-of pointer (`DerefMut` rebinding). Re-run: those tests are Miri-clean; suite 384/384 and full ASan clean.
- [ ] remaining: mobical malloc-interposition fuzzing (documented subset instead; MOBICAL_MEMORY/MOBICAL_TERMINATE fuzzing is implemented executor-side)

## Notes
- Use `unsafe`/raw pointers where needed to mirror C++.
- Track compile errors per module.
- **Adversarial optimization loop** (cadence): Breaker (find inputs/areas
  where Rust ≫ C++) → Optimizer (fix the diagnosed subsystem, oracle =
  C++ binary: verdicts, unit suite, mobical traces, proof validation,
  differential re-benchmark) → Breaker again on the new binary.
  Every ~3 iterations, insert a **maintainability/consolidation agent**
  instead of an optimizer turn: deduplicate private helper copies into
  canonical homes, remove stale TODO/deviation comments, dead-code and
  warning triage, mechanical cleanups — no behavior changes. Commit and
  push after every verified batch (`scripts/test-rust.sh` green).
  Current cycle: Breaker 1 done (walk trajectory divergence +
  elim-round spike); Optimizer 1 in progress; clause_lits consolidation
  cleanup in progress (counts as the pre-cycle-3 cleanup).
- C++ reference synced to upstream master `e4d9bd93` (post-3.1.0; previously
  3.0.1-era `c6073042`) in `legacy/src` (commit `7eb18053`), with `build.rs`
  switched from `kitten.c` to `citten.c`. Incorporating the 3.1.0 C++ changes
  into already-ported Rust modules is in progress, module by module (old C++
  for diffs: `git show c6073042:src/<file>`). Structural upstream changes:
  `kitten.{c,h}` renamed to `citten.{c,h}` (+`citterr.cpp`, prime-implicant
  API removed), `external_propagate.cpp` renamed to `extprop.cpp`,
  `walk_full_occs.cpp` deleted (successor is the new `ddfw.cpp`; `walk.cpp`
  rewritten), new modules
  `ddfw.cpp`, `exttoint.{cpp,hpp}`, `ipasir2.{cpp,h}`, `hash.hpp`,
  `hashmap.hpp`, `mstats.hpp`, `statistics.hpp`.
- Run the Rust unit tests with `scripts/test-rust.sh` (the crate itself is a
  binary which links the legacy C++ `main` through `build.rs`, so plain
  `cargo test` would run the C++ command line interface instead of the Rust
  test harness).

## Implemented (non-stubbed) implementations
- [x] citten (citten.c, the sweep/definition sub-solver): full port to pure Rust in `src/kitten.rs` (same public API as the FFI it replaced; bit-identical RNG/ticks/core semantics, differentially verified vs the C solver on 3200+ randomized instances); `build.rs` removed entirely — the crate now builds with zero C/C++ objects (`ldd` shows only libc/libm)
- [x] proof tracing (proof.cpp + tracers): `Solver::trace_proof`/`flush_proof_trace`/`close_proof_trace` with upstream format selection (VeriPB > FRAT > LRAT > IDRUP > LIDRUP > DRAT), all six tracer writers implemented (text+binary), CLI proof-file handling (`-` = stdout); DRAT proofs validated with an independent RAT checker on several UNSAT instances. Streamed proof calls were subsequently completed in analyze/clause/elim/elimfast/collect/deduplicate (incl. clause-id allocation alignment in `clause.rs::new_clause_with_id`), so LRAT proofs validate with an independent RUP/RAT checker on PHP up to (8,7) and random UNSAT instances; FRAT(1/2), LIDRUP/IDRUP validated, VeriPB shape-checked. Also fixed an inverted `debug_assert` in `propagate.rs` (upstream: `level != 0`) and `Signal::reset_alarm` (reinstall handler as upstream; a leftover `-t` alarm otherwise kills the test harness). Binary proof formats (DRAT/LRAT/LIDRUP/IDRUP/FRAT) and VeriPB (modes 1-4) were validated with independent Python decoders/checkers against both our output and upstream's; this exposed and fixed a LIDRUP binary signed-id encoding bug and a VeriPB `red`-dispatch deviation
- [x] cadical app (cadical.cpp `App::main`): full CLI port (argument parsing incl. all C++ error messages, banner/sections, DIMACS parser transcribed from `parse.cpp` incl. compressed input and INCCNF cubes, incremental cube loop, witness/status output, `-r` solution checking, `-o`/`-e` extraction, signal handling); `-h` output byte-identical to the C++ binary; unit tests added. Proof tracing is not implemented (proof argument is an honest error) since the tracer layer is stubbed
- [x] definition (definition.cpp): full `find_definition` port (export to the citten sub-solver with the pivot as exception literal, core-shrink iterations, gate extraction, one-sided-core DRAT/LRAT lemma callbacks with failed-literal propagation); unit tests added
- [x] congruence (congruence.cpp): `extract_gates` ported (binary/AND/XOR/ITE gate extraction incl. conditional-equivalence ITE extraction, closure merge with union-find representatives, unit/equivalence learning, `forward_subsume_matching_clauses`); gates are evaluated to a fixpoint instead of upstream's eager in-place rewriting (sound but incomplete — the eager-rewriting merge producers are stubbed and superseded by simulation-based derivations). LRAT production is implemented via regular-resolution simulation from gate defining clauses (representative compression chains, tmp clauses, merge/unit chains; merges that can't be derived within bounds are skipped in LRAT mode rather than learned unproven); pure-DRAT mode now also runs congruence (simulation derivations emitted as DRAT tmp-clause additions/deletions, validated end-to-end with an independent RAT checker). Unit tests added (incl. recorded-chain re-simulation verification)
- [x] stats/options/flags restructured to post-3.1.0 upstream: `stats.rs` rebuilt as 342 flat counters from `statistics.hpp` (old→new mapping table in the file) with all call sites updated (`ticks_search_*` + totals, `stable_phases_current/total`, `sweepings`, `sweep_bb_*`, `sweep_eq_*`, ...); `options.rs` synced (256→287 options: `glueassumptions`, `walkalgo`/`walkddfwstrat`/`walkbinarylimit`, lucky/var/factor options added; `factorunbump`/`restoreflush`/`reverse`/`walkfullocc` removed; range/default changes); `flags.rs` gained the `DECLARED` status (+ `mark_declared` in `internal.rs`, `glueassumptions` discount now implemented in `analyze.rs`)
- [x] external interface callbacks (cadical.hpp): `Terminator`, `Learner`, `FixedAssignmentListener`, and `ExternalPropagator` traits with `connect_*`/`disconnect_*` Solver methods, `add_observed_var`/`remove_observed_var`, terminator consultation in `terminated_asynchronously` (with `lim.terminate.check` caching), learner clause export, fixed-listener notification in `mark_fixed`, and the full external-propagation loop wired into `external_propagate.rs`; `ipasir2_set_terminate/set_export/set_fixed` now connect through these APIs. Learner export is reconstructed post-hoc in `analyze_wrapper` (backbone/direct-`analyze` units bypass it — documented deviation)
- [x] solver (solver.cpp/cadical.hpp, post-3.1.0): all ~47 public API methods implemented (state machine with upstream enum values, add/assume/solve/simplify/propagate/lookahead/constrain, options/limits/configuration, freeze/phase, statistics printing, `version()` = 3.1.0); the merged External layer is implemented as private `solver_*` helpers in the file (mapping, reserve/declare/internalize, add/assume translations, molten tracking). Also ported the missing `Internal::solve` entry points into `internal.rs` (CDCL loop with inprocessing, preprocessing, local-search rounds, finalize/reset, limits). Eager variable activation is used instead of deferred `imports` (no `imports` field/`DECLARED` status yet); API-trace/proof-trace/terminator/DIMACS-IO entry points not in the stub remain unported. Unit tests added (incl. brute-force-checked random 3-SAT). Note: `simplify`/solving with inprobing panics until `extract_gates` (congruence) is ported
- [x] vivify (vivify.cpp): full port (`vivify`, `vivify_round`, scheduling/prioritization, `vivify_clause` with subsume/shrinkable/implied/demote/instantiate branches, `vivify_deduce`/`vivify_analyze`, propagation/assignment helpers, LRAT chain building, comparators and refcount-based tier scheduling); helpers without a canonical home yet (`make_irredundant`, `strengthen_clause_and_remove_units`, `unwatch_clause`) are private `vivify_`-prefixed copies; unit tests added
- [x] ccadical (ccadical.cpp/h): full `ccadical_*` C API over `Solver` (35 exported functions incl. terminate/learn/learn2/fixed callbacks connected via the Solver connect APIs, proof tracing, options array); unit tests added
- [x] exttoint (exttoint.cpp/hpp, new upstream): `ExtToInt` struct (vector/hash hybrid literal mapping with the upstream hashing functors and compression) plus `Internal` bridge methods over the existing `e2i` field; standalone for now (no `ExtToInt` field in `Internal` yet, counters on the struct); unit tests added
- [x] ipasir2 (ipasir2.cpp/h, new upstream): the IPASIR2 C API (`#[no_mangle] extern "C"`) over an `Ipasir2Solver` wrapper around `Solver`, with header state machine/error codes enforced and the ccadical `Wrapper` callback helpers ported for future wiring; calls the (concurrently ported) `Solver` methods; unit tests added
- [x] extend (extend.cpp, post-3.1.0 format): implemented on `Internal` (following `restore.rs`): `push_clause_on_extension` (+id overload), `push_binary_clause_on_extension`, cube-stack creation/push/terminate/extend, `extend`, `traverse_cube_stack`, `traverse_witnesses_backward/forward` (`WitnessIterator`), `conclude_sat`; old stub names kept as delegating wrappers for the flat-format users (`restore`/`cover`/`condition`); the extra `clause_data`/`witness_data`/`vals` state lives in a lazily allocated `ExtendState` stored in `Internal.external` until `internal.rs` grows real fields; unit tests added
- [x] lucky (lucky.cpp): all stubbed methods implemented (`unlucky`, trivial sat/unsat tests, `lucky_fixed_test` forward/backward, discrepancy search, assumptions variant, random lucky assignment, `lucky_phases` schedule); unit tests added. Missing Rust stats/options fields (`lucky_*_zero`, `lucky_random`, `lim.lucky`, `luckylimitpercls` etc.) are dropped/constant-defaulted (see file header); the Horn functions removed upstream post-3.1.0 are retained per the old stub signatures and are not called by `lucky_phases`
- [x] block (block.cpp): all stubbed methods implemented (`is_blocked_clause` with move-to-front on occurrence lists and resolvent literals, `block_schedule`/`block_pure_literal`/`block_literal_with_one_negative_occ`/`block_candidates`/`block_impossible`/`block_literal_with_at_least_two_negative_occs`/`block_reschedule_clause`/`block_reschedule`/`block_literal`/`block`) with `BlockMoreOccsSize`/`Blocker` helpers (real heap schedule); unit tests added
- [x] condition (condition.cpp): all 12 stubbed methods implemented (`conditioning`, `condition`, `condition_round`, `condition_assign`/`condition_unassign`, conditional/autarky literal marking, candidate-clause marking) with `ConditionCounts`/`ConditionNext`/`LessConditioned` helpers; unit tests added
- [x] lookahead (lookahead.cpp): all stubbed methods implemented (`lookahead_populate_locc`, `lookahead_locc`, `most_occurring_literal`, probe generation/flush/next, `terminating_asked`, `lookahead_probing`, `generate_cubes`, `non_tautological_cube`) with `LiteralOcc`/`ProbeNegatedNoccsRank` helpers; unit tests added
- [x] walk (walk.cpp + ddfw.cpp, post-3.1.0): plain watched-literal walk rewritten upstream ported (`ClauseOrBinary`/`TaggedBinary`, `Walker`, `walk_round`/`walk_pick_clause`/`walk_pick_lit`/`walk_flip_lit`/`walk_save_minimum`); `walk_full_occs.cpp` was deleted upstream and its successor is the new `ddfw.cpp`, also ported (`WalkerDDFW`, `walk_ddfw`/`walk_ddfw_round`/`walk_ddfw_save_minimum`, weight transfer and sideways jumps); legacy `WalkerFO`/`walk_full_occs*` names kept as aliases in `walk.rs` and `src/walk_full_occs.rs` removed; unit tests added. Notes: `opts.walkalgo/walkddfwstrat/walkbinarylimit` not yet in Rust `Options` (defaults hardcoded: binary limit 31, strategy 4)
- [x] core search updated to post-3.1.0 upstream (audit vs `c6073042`): `propagate` (hard assert in `build_chain_for_units`, unused assert in `search_assign`), `decide` (unused skip in random decisions, new `satisfied()` formula, `check_var_stats` calls), `analyze` (tier-gated glue recomputation in `bump_clause`, external-reason branch fix, `fix_trail_levels` learns unit clauses on both paths, `lazy_external_up_out_of_order_clause` rename), `backtrack` (`notify_backtrack` moved after the unassign loop), `restart` (`lim.stabilize` restructure). Blocked on shared restructures (tracked TODOs in the files): `stats.rs` flattening/renames, `internal.rs` `imports`/`declare_variable`/`new_binary_since_dedup` fields, `flags.rs` `DECLARED` status, `options.rs` `glueassumptions` + `recomputetier` range, `clause.rs` `make_irredundant`, `phases.rs` `copy_phases`→`save_assigned_phases`
- [x] probe (probe.cpp): all stubbed methods implemented (`inprobing`, parent-reason accessors, `probehbr` LRAT chain handling, `probe_dominator`/`probe_dominator_lrat`, `hyper_binary_resolve`, `probe_assign`/`probe_assign_decision`/`probe_assign_unit`, `probe_lrat_for_units`, `probe_propagate`/`probe_propagate2`, `failed_literal`, `is_binary_clause`, `generate_probes`/`flush_probes`/`next_probe`, `probe`, `inprobe`); the `probe_negated_noccs_rank` comparator is ported as `ProbeNegatedNoccsRank`; helpers without a canonical home yet (`new_hyper_binary_resolved_clause`, `propfixed`/`parents` accessors) are private copies in the module; unit tests added
- [x] elim (elim.cpp): `compute_elim_score`, `ineliminating`, `elim_update_added_clause`, `elim_update_removed_lit`, `elim_update_removed_clause`, `elim_propagate`, `elim_on_the_fly_self_subsumption`, `resolve_clauses`, `elim_resolvents_are_bounded`, `elim_add_resolvents`, `mark_eliminated_clauses_as_garbage`, `try_to_eliminate_variable`, `elim_round`, `increase_elimination_bound`, `init_citten`/`reset_citten`, `elim`; canonical helpers that do not exist elsewhere yet (`mark_eliminated`, `new_resolved_irredundant_clause`, `mark_redundant_clauses_with_eliminated_variables_as_garbage`, `scale`) are private `elim_`-prefixed copies in the module (as in `elimfast.rs`); unit tests added; note `elim` calls the still-stubbed `block`
- [x] backbone (backbone.cpp): `backbone_lrat_for_units`, `backbone_propagate`/`backbone_propagate2`, `schedule_backbone_cands`, `keep_backbone_candidates`, `backbone_analyze`, `backbone_unit_reassign`/`backbone_unit_assign`, `backbone_assign_any`/`backbone_assign`/`backbone_decision`, `compute_backbone_round`, `compute_backbone`, `binary_clauses_backbone`; unit tests added
- [x] assume (assume.cpp): `assume`, `assume_analyze_literal`, `assume_analyze_reason`, `failing` (failing assumption analysis with unit/clashing/minimum-level cases and LRAT chains), `failed`, `conclude_unsat`, `reset_concluded`, `reset_assumptions`, `sort_and_reuse_assumptions`
- [x] constrain (constrain.cpp): `constrain` (duplicate/falsified literal removal, tautology and satisfaction detection, freezing of constraint literals), `failed_constraint`, `reset_constraint`; plus `freeze`/`melt`/`frozen` (from internal.hpp)
- [x] backward (backward.cpp): `elim_backward_clause` (subsumption, unit detection, LRAT chains, strengthening) and `elim_backward_clauses`; the shared `Eliminator` of 'elim.hpp' is now defined once in `elim.rs` (with `enqueue`/`dequeue` from 'backward.cpp')
- [x] solution (solution.cpp): `sol`, `check_solution_on_learned_clause`, `check_solution_on_shrunken_clause`, `check_no_solution_after_learning_empty_clause`, `check_solution_on_learned_unit_clause`; the solution is stored in `Internal` (`solution`, `solution_size`) since the Rust `External` has no state
- [x] transred (transred.cpp): transitive reduction of the binary implication graph (`transred`): candidate scan over binary non-hyper clauses, `sort_watches` (moved to `watch.rs`), BFS over the binary implication graph with mark/unmark based failed-literal detection, LRAT chain bookkeeping, unit assignment plus propagation on failed literals, `stats.transitive`/`stats.transredunits`, `report('t')`
- [x] restore (restore.cpp): `restore_clauses` (extension stack compaction, tainted witness detection, satisfied-clause flushing, restored clause re-internalization) plus helpers `restore_clause`, `internalize`, `mark_ext`/`unmark_ext`/`marked_ext`, `add_original_lit`, `finish_added_clause_with_id`; extension state (`extension`, `tainted`, `witness`, `ext_units`, `ext_flags`, `eclause`) added to `Internal`
- [x] flip (flip.cpp): `flip` (binary watch check, replacement watch search, trail/value update, ILB `changed_val` handling) and `flippable` (no replacement watch modification, blocking literal update)
- [x] stable/unstable (stable.cpp/unstable.cpp): profiling-mode wrappers delegating to `propagate`/`analyze`/`decide`
- [x] walk.rs and warmup.rs fully implemented (this pass)
- [x] external.rs and external_propagate.rs fully implemented (this pass)
- [x] propagate (search_assign/assignment_level/build_chain_for_*/propagate/propergate; needs `notify_decision`/`notify_assignments` (external_propagate) implemented)
- [x] decide (next_decision_variable_on_queue/next_decision_variable_with_best_score/start_random_sequence/next_random_decision/next_decision_variable/decide_phase/likely_phase/new_trail_level/satisfied/better_decision/decide; needs `notify_decision`/`ask_decision` (external_propagate) implemented; START/STOP profiling not ported)
- [x] analyze (learn_empty_clause/learn_unit_clause/bump_queue/bump_*variable*/bump_variables/recompute_glue/bump_clause/analyze_literal/analyze_reason/bump_also_reason_*/clear_*/new_driving_clause/otfs_find_backtrack_level/find_conflict_level/determine_actual_backtrack_level/eagerly_subsume_recently_learned_clauses/on_the_fly_strengthen/otfs_subsume_clause/otfs_strengthen_clause/update_decision_rate_average/fix_trail_levels/analyze/lazy_external_propagator_out_of_order_clause/iterate; calls `minimize_clause`/`shrink_and_minimize_clause` (implemented, see below), `backtrack`, `report`, `learn_external_reason_clause`, `recompute_tier`, `explain_external_propagations`; proof/external hooks left as guarded TODOs)
- [x] backtrack (unassign/update_target_and_best/backtrack/backtrack_without_updating_phases; chronological backtracking keeps out-of-order assigned literals on the trail and fixes their `v.trail`; resets `propagated`/`propagated2`/`no_conflict_until`/`propergated`, notifies external propagator, handles ILB `changed_val`; calls implemented `notify_backtrack`/`notify_assignments` (external_propagate) and `report` (only right after a rephase); unassigned-literal count only computed for LOG (macro args are unevaluated))
- [x] phases: `copy_phases` from phases.cpp (needed by backtrack; `save_assigned_phases`/`clear_phases`/`phase`/`unphase` still missing or stubbed)
- [x] minimize (minimize.cpp): recursive `minimize_literal` (removable/keep/poison flags, Don Knuth abort, early trail abort, depth limit, external reason learning), `minimize_clause` (trail sort, in-place compaction, LRAT `calculate_minimize_chain` over the reason graph, `minimize_chain` -> `lrat_chain`), `minimize_sort_clause` (as '(trail, lit)' rank pairs through `radix::msort`), `clear_minimized_literals`; calls still-stubbed `learn_external_reason_clause` (external propagators only) and `external->check_learned_clause` (guarded TODO); START/STOP profiling not ported
- [x] shrink (shrink.cpp): `reset_shrinkable`, `mark_shrinkable_as_removable`, `shrink_literal`, `shrunken_block_uip`, `shrunken_block_no_uip`, `push_literals_of_block`, `shrink_next`, `shrink_along_reason`, `shrink_block`, `minimize_and_shrink_block`, `shrink_and_minimize_clause` (descending '(level, trail)' sort, per-decision-level blocks, UIP shrinking or full minimization, final compaction with LRAT chains, `stats.shrunken`/`stats.minishrunken`); the C++ `std::vector` reverse iterators are replaced by forward indices (block = `clause[rend_block+1..=rbegin_block]`, `minimize_and_shrink_block` returns the forward index of the next block top); verified end-to-end with hand-built fixtures (UIP found, failed shrink with lower-level minimization abort, single-literal blocks, `minimize_clause` removal); calls still-stubbed `learn_external_reason_clause`; START/STOP profiling not ported
- [x] reap (reap.hpp/reap.cpp): full 33-bucket radix priority queue (`init`/`release`/`empty`/`size`/`push`/`pop`/`clear`); needed by `shrink` (`shrinkreap` option, default on); randomized sorted-order and duplicate-element tests passed
- [x] restart (restart.cpp): `stabilizing` (ticks-based stable/unstable phase switching with quadratic next interval via `inc.stabilize`, `swap_averages` around the switch, START/STOP profiling commented out), `restarting` (Glucose-style fast/slow glue EMA margin; during stabilization only through the reluctant doubling `triggered` signal), `reuse_trail` (VMTF `bumped` and EVSIDS `score_smaller` branches, trivial assumption/constraint levels, `stats.reused`/`reusedlevels`/`reusedstable`), `restart` (`backtrack(reuse_trail())`, new `lim.restart`, report 'R'); local `score_smaller_internal` mirrors the C++ `score_smaller` functor including the larger-index tie-break (kept separate from the deviating `analyze.rs` variant)
- [x] reduce (reduce.cpp): `reducing`/`flushing` limit predicates, `mark_clauses_to_be_flushed` (tier1/tier2 + `used`-count keeping, hyper/learned flush stats; note the original pre-decrement `used` value is used in the tier checks, as in C++), `mark_useless_redundant_clauses_as_garbage` (candidate stack, `reduce_less_useful` stable sort by descending glue then size, percent target with float-truncation clamp, `lim.keptsize`/`lim.keptglue` update, `stats.reduced`), `propagate_out_of_order_units` (chronological out-of-order root units, `backtrack(0)` + `propagate` + `learn_empty_clause`), `reduce` (C++ `goto DONE` mapped to a labeled block; reduce limit scaling for `reduceopt` 0/1/2, log-scaling for large irredundant numbers, flush interval increase by `flushfactor`, `last.reduce.conflicts`)
- [x] rephase (rephase.cpp): `rephasing` (incl. `rephase=2` stable-only mode using `stats.stabconflicts`), `rephase_original`/`rephase_inverted`/`rephase_flipping`/`rephase_random` (seeded `Random` + `stats.rephased.random`)/`rephase_best` (non-zero best phases only)/`rephase_walk` (`walk_full_occs` or `walk`), `rephase` (per-stable-mode `lim.rephased` counter; all seven schedule variants ported 1:1 incl. the `count == 0 -> rephase_original()` quirk of the last branch, `copy_phases` into `phases.target` + `target_assigned = 0`, new `lim.rephase`, `rephased` report flag, `shuffle_scores` in stable and `shuffle_queue` otherwise unless `!marked_failed || unsat_constraint`)
- [x] tier (tier.cpp): `recompute_tier` (tier1/tier2 glue limits recomputed from the bump/glue usage statistics of the current mode, `stats.tierecomputed`-based exponential scheduling of `lim.recompute_tier`, `tier1minglue`/`tier2minglue` lower bounds, `tier2 > tier1` fixup) and `print_tier_usage_statistics` (glue usage table for the focused and stable mode with the summarized middle range); the out-of-bounds read of the C++ code (`stats.used[stable][glue]` for `glue == size ()`) is mapped to zero; verified against a mechanically extracted copy of the original C++ code with 1900 randomized configurations (byte-identical output)
- [x] collect (collect.cpp): `clause_contains_fixed_literal`, `remove_falsified_literals` (incl. external-forgettable marking; `proof->flush_clause` left as guarded TODO since proof module is stubbed), `mark_satisfied_clauses_as_garbage`, `protect_reasons`/`unprotect_reasons`, `flush_occs`/`flush_watches`/`flush_all_occs_and_watches`, `update_reason_references`, `delete_garbage_clauses`, `copy_clause` (deep-copies Rust-owned literals vector), `copy_non_garbage_clauses` (all arenatype policies), `check_clause_stats`, `remove_garbage_binaries`, `arenaing`, `garbage_collection`; START/STOP profiling not ported.
- [x] proof (proof.cpp/proof.hpp) and tracer (tracer.hpp) fully implemented (this pass): Proof API (add/delete/weaken/strengthen/finalize/flush clauses, derived/assumption/constraint clauses, conclusion reporting, etc.) and Tracer base interface; no unimplemented!() remains.
- [x] report (report.cpp): `Report` formatting/padding, `make_reports` (17 columns), `report` (header printing, color switch, prefix/flush), `init_report_limits`, `report_solving`; START/STOP profiling not ported.
- helper functions ported because the three modules above call them: `init_averages`/`swap_averages` (averages.cpp, in averages.rs), `shuffle_queue` (queue.cpp, in queue.rs), `shuffle_scores` (score.cpp, in score.rs)
- smoke-tested with hand-built fixtures (scratch copy, not committed): averages swap, queue/score shuffling, all phase setters, `reducing`/`flushing`/`rephasing` predicates, `reuse_trail` VMTF branch, both reduce marking functions (tier keeping, `used` decrement, stable glue sort, target and kept-limit updates, hyper/reason flush semantics); the schedule drivers (`stabilizing` phase switch, `restart`, `rephase`, `reduce`, `propagate_out_of_order_units`) are literal translations verified by review only since they call the still-stubbed `report`/`collect`/`walk` functions
- helper inline methods in internal.rs (val/set_val/vidx/vlit/var/flags/watches/watch_literal/unit_id/cache_lines, pseudo reasons `decision_reason`/`external_reason`, link/bumped/score/set_score/use_scores/assumed/update_queue_unassigned, mark/marked/unmark of literals, mark_subsume/mark_ternary/mark_factor/mark_elim/mark_block/mark_removed/mark_fixed)
- clause.rs helpers from clause.cpp (mark/unmark clause literals, likely_to_be_kept_clause, mark_added, new_clause, new_learned_redundant_clause, promote_clause, promote_clause_glue_only, shrink_clause, mark_removed, mark_garbage)
- internal.rs: full `Reluctant` (reluctant.hpp) with enable/disable/tick/triggered
- stats.rs: `Stats::new` mirrors C++ constructor (used/bump_used sizing)
- decide.rs: new_trail_level
- internal.rs: `terminated_asynchronously`/`terminate` (async termination checks used by the simplifier modules)
- [x] deduplicate (deduplicate.cpp): `mark_duplicated_binary_clauses_as_garbage` (watch-list scan for duplicated binary clauses with in-place compaction of the watch lists, replacement of an earlier redundant duplicate by a later irredundant one, hyper unary resolution producing a root-level unit which is assigned and propagated afterwards, LRAT chain bookkeeping, `stats.deduplications`/`stats.deduplicated`/`stats.subsumed`/`stats.failed`/`stats.hyperunary`, `report('2')`) and `deduplicate_all_clauses` (in-place removal of duplicated clauses: garbage/non-garbage partition, sorting of the clause literals, stable sort by the `deduplicate_flush_smaller` functor, prefix based subsumption check, `stats.deduplicatedinit`/`stats.deduplicatedinitrounds`, `report('d')`); the helper functions `clear_watches`/`connect_watches` (watch.cpp) were added to `watch.rs`; START/STOP profiling not ported
- [x] sweep (sweep.cpp): all ~50 methods implemented, including the 'Sweeper' helper struct; the sweeping phase drives the 'kitten' sub-solver, which is called through a new FFI module `kitten.rs` (raw declarations of `legacy/src/kitten.h`); unit tests added. Updated for post-3.1.0 upstream: FFI now binds `citten_*` symbols (`#[link_name]`, Rust names kept), `kitten_ticks_limit_hit`→`citten_ticks_limit_hit`, `sweep_set_kitten_ticks_limit`→`sweep_set_citten_ticks_limit`, `sweep_backbone_candidate`→`sweep_bb_candidate`, new `sweep_check_counts`, `sweep_flip_and_implicant` removed, `sweep_update_noccs` gated on `can_sweep_clause`; the upstream stats field renames (`sweepings`, `sweep_bb_*`, `sweep_eq_*`, `ticks_sweep`, ...) are NOT yet applied to `src/stats.rs` (old names kept, mapping noted in `sweep.rs`)
- [x] elimfast (elimfast.cpp): `flush_elimfast_occs`, `elimfast_resolvents_are_bounded`, `elimfast_add_resolvents`, `try_to_fasteliminate_variable`, `elimfast_round`, `elimfast`; the 'ElimSchedule' heap of 'elim.hpp' was added to `Eliminator` in `elim.rs` together with the 'elim_more' comparator; the helpers whose C++ home is not ported yet ('new_resolved_irredundant_clause', 'mark_eliminated', 'mark_redundant_clauses_with_eliminated_variables_as_garbage') are private copies in `elimfast.rs`; unit tests added
- [x] factor (factor.cpp): all ~26 methods implemented, including the `Factoring`/`Quotient` helper structs (quotient scheduling, self-subsuming/dividing factoring, fresh extension variables) and the `factor` driver; unit tests added
- [x] gates (gates.cpp): all 17 methods implemented, namely `second_literal_in_binary_clause` (the second literal of a clause which becomes binary after the falsified literals are removed), `second_literal_in_binary_clause_lrat` (the same but ignoring garbage clauses), `find_binary_clause`, `mark_binary_literals`/`unmark_binary_literals` (marking of the literals of the binary clauses with the pivot; a hyper unary resolution producing a unit is propagated immediately together with its LRAT chain), `find_equivalence`, `find_and_gate`, `find_if_then_else`, `find_xor_gate` (enumeration of the sign patterns of even parity), `get_ternary_clause`/`match_ternary_clause`/`find_ternary_clause`, `get_clause`/`is_clause`/`find_clause`, `find_gate_clauses` (the driver) and `unmark_gate_clauses`; the 'GateType' enum of 'elim.hpp' is ported as a Rust enum in the same module (the 'gatetype' field of the 'Eliminator' remains an 'i32' as for the 'mode' field of the 'Internal'); `definition.rs` now uses the shared 'Eliminator' of 'elim.rs' and implements the trivial early exits of `find_definition` (the 'kitten' based extraction is not ported yet); the still-stubbed `elim_propagate`/`elim_update_removed_clause` of 'elim.rs' are called (as in 'backward.rs'); unit tests added
- [x] decompose (decompose.cpp): `decompose_analyze_binary_chain`, `decompose_analyze_binary_clauses`, `decompose_conflicting_scc_lrat`, `build_lrat_for_clause`, `clear_sign_marked_literals`, `decompose_round` (Tarjan's SCC algorithm over the binary implication graph, conflicting SCC detection, equivalent literal substitution) and `decompose` (the driver); the per-round state of the C++ locals is kept in a Rust `Decomposer` struct; the helpers `mark_substituted` (flags.cpp) and `new_clause_as` (clause.cpp) were added; unit tests added
- [x] cover (cover.cpp): `cover_push_extension`, `covered_literal_addition`, `asymmetric_literal_addition`, `cover_propagate_asymmetric`, `cover_propagate_covered`, `cover_clause`, `cover_round`, `cover` (the 'Coveror' helper struct is ported as a Rust struct); unit tests added
- [x] instantiate (instantiate.cpp): `collect_instantiation_candidates`, `inst_assign`, `inst_propagate`, `instantiate_candidate`, `instantiate` (the 'Instantiator'/'Candidate' helper structs are ported as Rust structs); unit tests added
- [x] ternary (ternary.cpp): `ternary_find_binary_clause`, `ternary_find_ternary_clause`, `hyper_ternary_resolve` (hyper binary resolution with the corresponding unit proof), `ternary_lit`/`ternary_idx` (the search for ternary resolvents), `ternary_round` (schedule of the ternary resolvents limited by 'steps'/'htrs') and `ternary` (the driver); the 'Ternary' helper class of the C++ file is ported as a Rust struct in the same module; START/STOP profiling not ported
- [x] subsume (subsume.cpp): `subsume_check` (forward subsumption/strengthening check of a candidate clause against a subsuming clause; the literals of the subsuming clause are rotated in place while they are checked, exactly as in C++), `subsume_clause` (garbage the subsumed clause, or turn a redundant subsuming clause into an irredundant one), `strengthen_clause` (external forgettable marking, proof strengthening, `mark_removed`, literal removal plus `shrink_clause`), `try_to_subsume_clause` (checks the binary clause lists 'bins' and the occurrence lists 'occs' of the candidate clause, uses the 'dummy_binary' clause to fake binary subsuming clauses), `subsume_round` (schedules candidate clauses by size using 'noccs', connects them in a one-watch scheme to 'occs'/'bins', sorts the literals of connected clauses with the 'subsume_less_noccs' functor, resets the 'subsume' flags of all variables when the round completed) and `subsume` (the driver which resets and reconnects the watches around the subsumption round and then runs 'transred'); the helpers `init_bins`/`reset_bins`/`bins` (bins.cpp) were added to `bins.rs`, `noccs`/`noccs_of` (occs.hpp) to `occs.rs` and `reset_subsume_bits` (var.cpp) to `var.rs`; START/STOP profiling not ported; the 'dummy_binary' clause is allocated lazily instead of in the constructor of 'Internal' and is not freed (as all other clauses of the not yet ported garbage collector)
- [x] decompose (decompose.cpp): `decompose_analyze_binary_chain`/`decompose_analyze_binary_clauses` (the chains of binary clauses which justify the substitution of a literal for LRAT proofs), `decompose_conflicting_scc_lrat`, `build_lrat_for_clause` (the LRAT chains of the derived equivalence clauses), `clear_sign_marked_literals` (together with the new `mark_decomposed`/`unmark_decomposed`/`marked_decomposed` helpers), `decompose_round` (Tarjan's algorithm for the strongly connected components of the binary implication graph, equivalent literal substitution, rewriting of the affected clauses, detection of new units and binary clauses, conflicting strongly connected components make the formula unsatisfiable) and `decompose` (the driver which runs up to 'decomposerounds' rounds); the state of a round (the 'dfs' and 'reprs' arrays, the 'dfs_chains' and the two working stacks) is bundled in the new 'Decomposer' struct, as the C++ keeps it in local variables of 'decompose_round'; `mark_substituted` was added to `internal.rs` and `new_clause_as` to `clause.rs`; START/STOP profiling not ported; the extension stack, tracer and proof hooks are guarded TODOs as in the other modules; verified against the original C++ implementation with a differential test on more than 800 randomly generated CNFs (identical output of the clauses and of the substituted variables, both in normal and in LRAT mode)

## Ported modules (this pass)
- [x] random
- [x] range
- [x] radix
- [x] queue
- [x] ema
- [x] averages
- [x] heap
- [x] bins
- [x] var
- [x] level
- [x] config
- [x] options
- [x] flags
- [x] stats
- [x] clause
- [x] watch
- [x] phases
- [x] score
- [x] arena
- [x] message
- [x] terminal
- [x] file
- [x] format
- [x] logging
- [x] resources
- [x] profile
- [x] limit
- [x] signal
- [x] internal
- [x] solver
- [x] assume
- [x] backbone
- [x] backtrack (implemented)
- [x] backward
- [x] block
- [x] collect
- [x] compact
- [x] condition
- [x] congruence
- [x] constrain
- [x] contract
- [x] cover
- [x] decompose
- [x] deduplicate
- [x] definition
- [x] delay
- [x] drattracer
- [x] elim
- [x] elimfast
- [x] external
- [x] factor
- [x] flip
- [x] frattracer
- [x] gates
- [x] instantiate
- [x] lookahead
- [x] lucky
- [x] minimize
- [x] occs
- [x] probe
- [x] reap
- [x] reduce
- [x] rephase
- [x] report
- [x] restore
- [x] shrink
- [x] stable
- [x] subsume
- [x] sweep
- [x] ternary
- [x] transred
- [x] unstable
- [x] idruptracer
- [x] lidruptracer
- [x] lratchecker
- [x] lrattracer
- [x] veripbtracer
- [x] vivify
- [x] walk
- [x] analyze
- [x] decide
- [x] external_propagate
- [x] extend
- [x] propagate (implemented)
- [x] restart
- [x] solution
- [x] tier
- [x] version
- [x] walk_full_occs
- [x] warmup
- [x] checker
- [x] parse
- [x] proof
- [x] tracer
