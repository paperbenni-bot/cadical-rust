// Ported from legacy/src/stats.hpp, legacy/src/stats.cpp and
// legacy/src/statistics.hpp (post-3.1.0 upstream).
//
// The post-3.1.0 upstream 'Stats' struct is flat: every counter in
// 'CADICAL_STATISTICS' (statistics.hpp, excluding the tracing-only
// 'api_*' counters, which this port has never carried) is a plain
// 'int64_t'/'Metric' field named exactly as upstream.  The pre-3.1.0
// nested layout used by the earlier Rust port is gone.
//
// Mapping table (pre-3.1.0 Rust nested/old name -> new flat name):
//   propagations.{cover,instantiate,probe,search,transred,vivify,backbone}
//     -> propagations_{cover,inst,probe,search,transred,vivify,backbone}
//        plus the new total 'propagations'
//   ticks.search[0]/[1]            -> ticks_search_unstable/ticks_search_stable
//   ticks.{backbone,factor,probe,sweep,ternary,vivify,walk}
//     -> ticks_{backbone,factor,probe,sweep,ternary,vivify,walk}
//        plus the new total 'ticks' and 'ticks_{elim,fastelim}'
//   ticks.walkflip                 -> ticks_walk_flip
//   ticks.walkflipbroken           -> ticks_walk_flip_broke
//   ticks.walkflipWL               -> ticks_walk_flip_wl
//   ticks.walkbreak                -> ticks_walk_break
//   ticks.walkpick                 -> ticks_walk_pick
//   ext_prop.ext_cb                -> up_cb
//   ext_prop.eprop_call            -> up_cb_prop
//   ext_prop.eprop_prop            -> up_cb_prop_assign
//   ext_prop.eprop_conf            -> up_cb_prop_clash
//   ext_prop.eprop_expl            -> up_cb_prop_explain
//   ext_prop.elearn_call           -> up_cb_add
//   ext_prop.elearned              -> up_learn
//   ext_prop.elearn_prop           -> up_learn_propagating
//   ext_prop.elearn_ooo            -> up_learn_out_of_order
//   ext_prop.elearn_elevate        -> up_learn_lazy_elevate/up_learn_elevating
//   ext_prop.elearn_unit           -> up_learn_unit
//   ext_prop.elearn_conf           -> up_learn_conflict
//   ext_prop.echeck_call           -> up_cb_check_model
//   mark.{block,elim,subsume,ternary,factor}
//     -> mark_{block,elim,subsume,ternary,factor}
//   current.{total,redundant,irredundant}
//     -> clauses_now_{total,red,irr}
//   added.{total,redundant,irredundant}
//     -> clauses{,_redundant,_irredundant}
//   cover.{count,asymmetric,blocked,total}
//     -> coverings/cover_asymmetric/cover_blocked/cover_total
//   lucky.tried                    -> lucky_tried
//   lucky.succeeded                -> lucky
//   lucky.{constant,forward,backward}.{one,zero}
//     -> lucky_{constant,forward,backward}_{one,zero}
//   lucky.horn.{positive,negative} -> removed upstream (no new field)
//   rephased.total                 -> rephased
//   rephased.{best,flipped,inverted,original,random,walk}
//     -> rephased_{best,flipped,inverted,original,random,walk}
//   warmup.{decision,dummydecision,conflicts,propagated,count}
//     -> walk_warmup_{decision,dummy,conflicts,propagate}
//        and walk_warmup (for count)
//   walk.count                     -> walk
//   walk.{broken,flips,improved}   -> walk_{broken,flips,improved}
//   walk.minimum                   -> walk_minimum (non-statistic field)
//   flush.{count,learned,hyper}    -> flushings/flush_learned/flush_hyper
//   learned.{literals,clauses}     -> learned_{literals,clauses}
//   garbage.{bytes,clauses,literals} -> garbage_{bytes,clauses,literals}
//   all.{fixed,eliminated,fasteliminated,substituted,pure}
//     -> vars_all_{fixed,elim,elim_fast,substituted,pure}
//   now.{fixed,eliminated,substituted,pure}
//     -> vars_now_{fixed,eliminated,substituted,pure}
//   otfs.{strengthened,subsumed}   -> otfs_{strengthened,subsumed}
//   randec.random_decisions        -> decision_random
//   randec.random_decision_phases  -> decision_random_phase
//   backbone.{rounds,units,phases,probes}
//     -> backbone_{rounds,units,phases,probes}
//   congruence.{gates,and_gates,ands,ite_gates,ites,xor_gates,xors,units,
//     congruent,rounds,unary_and,unaries,rewritten_ands,rewritten_xors,
//     rewritten_ites,simplified,simplified_ands,simplified_xors,
//     simplified_ites,subsumed,trivial_ite,unary_ites}
//     -> congruence_gates/congruence_gates_and/congruence_ands/
//        congruence_gates_ite/congruence_ites/congruence_gates_xor/
//        congruence_xors/congruence_units/congruent/congruence_rounds/
//        congruence_unary_and/congruence_unary/congruence_rw_ands/
//        congruence_rw_xors/congruence_rw_ites/congruence_simplified/
//        congruence_simp_ands/congruence_simp_xors/congruence_simp_ites/
//        congruence_subsumed/congruence_trite/congruence_unary_ite
//   condassinit/condcondinit/condautinit/condassvars (initial assignment)
//     -> condition_pre_assign/condition_pre_cond/condition_pre_autarky/
//        condition_active
//   condassrem/condcondrem/condautrem/condassirem (remaining assignment)
//     -> conditioned_assign/conditioned_cond/conditioned_autarky/
//        conditioned_initial
//   condcands                      -> condition_candidates
//   condprops                      -> condition_propagated
//   shuffled                       -> scores_shuffled
//   restarts/restartlevels/restartstable -> restart/restart_levels/restart_stable
//   stabphases                     -> stable_phases_current (reset per solve,
//        quadratic growth) + stable_phases_total (PHASE numbering)
//   stabconflicts                  -> stable_conflicts
//   rescored                       -> scores_rescored
//   reusedlevels/reusedstable      -> reused_levels/reused_stable
//   chrono                         -> conflicts_chrono
//   backtracks                     -> backtracked
//   improvedglue                   -> clause_improved_glue
//   promoted1/promoted2            -> clause_promoted_tier1/clause_promoted_tier2
//   bumped                         -> vars_bumped
//   recomputed                     -> clause_recompute_glue
//   searched                       -> decision_searched
//   hbrsizes/hbreds/hbrsubs        -> hbr_sizes/hbr_redundant/hbr_subsuming
//   instried/instrounds            -> instantiate_tried/instantiations
//   deduplicatedinit               -> deduplicate_init
//   deduplicatedinitrounds         -> deduplicate_rounds
//   eliminated_equi                -> eliminated_equivalent
//   eliminated_def                 -> eliminated_defs
//   definitions_checked            -> eliminate_def_check
//   definitions_extracted          -> eliminate_def_success
//   definition_units               -> eliminate_def_unit
//   definition_ticks               -> eliminate_def_ticks
//   factor                         -> factorings
//   factor_added                   -> factor_added_clauses
//   literals_factored              -> factor_added_literals
//   clauses_unfactored             -> factor_removed_red/factor_removed_irr (split)
//   literals_unfactored            -> factor_removed_lits
//   elimotfstr/elimotfsub          -> eliminate_otf_str/eliminate_otf_sub
//   subirr/subred                  -> subsumed_irredundant/subsumed_redundant
//   subtried                       -> subsume_tried
//   subchecks/subchecks2           -> subsume_checks/subsume_checks_binary
//   subsumerounds/subsumephases    -> subsume_rounds/subsume_phases
//   eagertried/eagersub            -> eager_subsumptions/eager_subsumed
//   elimres                        -> eliminate_resolved
//   elimrestried                   -> eliminate_tried_res
//   elimfastrounds                 -> eliminate_fast_rounds
//   elimrounds                     -> eliminations
//   elimphases/elimfastphases      -> eliminate_phases/eliminate_fast_phases
//   elimcompleted                  -> eliminate_complete
//   elimtried                      -> eliminate_tried
//   elimsubst                      -> eliminate_substituted
//   elimgates                      -> eliminate_gates
//   elimequivs                     -> eliminate_equivalence
//   elimands/elimites/elimxors     -> eliminate_and/eliminate_ite/eliminate_xor
//   elimbwsub/elimbwstr            -> eliminate_subsumed_bw/eliminate_strength_bw
//   ternres                        -> ternary_resolutions
//   htrs/htrs2/htrs3               -> ternary_htrs/ternary_htrs_binary/ternary_htrs_ternary
//   vivifiedirred/vivifiedtier1/vivifiedtier2/vivifiedtier3
//     -> vivified_irr/vivified_tier1/vivified_tier2/vivified_tier3
//        plus the new total 'vivified'
//   vivifychecks                   -> vivify_checks
//   vivifydecs                     -> vivify_decisions
//   vivifyflushed                  -> vivify_flushed
//   vivifyreused                   -> vivify_reused
//   vivifysched                    -> vivify_scheduled
//   vivifysubs                     -> vivify_subsumed
//   vivifysubred/vivifysubirr      -> vivify_subsumed_red/vivify_subsumed_irr
//   vivifystrs                     -> vivify_strength
//   vivifystrirr                   -> vivify_strength_irr
//   vivifystred1/2/3               -> vivify_strength_tier1/2/3
//   vivifyunits                    -> vivify_units
//   vivifyimplied                  -> vivify_implied
//   vivifyinst                     -> vivify_instantiated
//   vivifydemote                   -> vivify_demote
//   transreds                      -> transitive_rounds
//   transitive                     -> transitive_clauses
//   minishrunken                   -> shrunken_minimize
//   irrlits                        -> irredundant_literals
//   sweep                          -> sweepings
//   sweep_flip_backbone            -> sweep_bb_flip
//   sweep_fixed_backbone           -> sweep_bb_fixed
//   sweep_flipped_backbone         -> sweep_bb_flipped
//   sweep_solved_backbone          -> sweep_bb_solved
//   sweep_sat_backbone             -> sweep_bb_solved_sat
//   sweep_unsat_backbone           -> sweep_bb_solved_unsat
//   sweep_unknown_backbone         -> sweep_bb_solved_to
//   sweep_flip_equivalences        -> sweep_eq_flip
//   sweep_flipped_equivalences     -> sweep_eq_flipped
//   sweep_solved_equivalences      -> sweep_eq_solved
//   sweep_sat_equivalences         -> sweep_eq_solved_sat
//   sweep_unsat_equivalences       -> sweep_eq_solved_unsat
//   sweep_unknown_equivalences     -> sweep_eq_solved_to
//   sweep_equivalences             -> sweep_eq
//   sweep_sat                      -> sweep_solved_sat
//   sweep_unsat                    -> sweep_solved_unsat
//        (sweep_solved_to is the timeout/unknown counterpart)
//   units/binaries                 -> learned_units/learned_binaries
//   failed                         -> failed_literals
//   inprobesuccess                 -> inprobingsuccess
//   hyperunary                     -> deduplicate_unary
//   probefailed                    -> probe_failed_literals
//   transredunits                  -> transitive_units
//   blockres                       -> blocked_resolutions
//   blockcands                     -> blocked_candidates
//   blockpured                     -> blocked_pure_clauses
//   blockpurelits                  -> blocked_pure_literals
//   weakenedlen                    -> weakened_lengths
//   restored                       -> restored_clauses
//   restoredlits                   -> restored_literals
//   reactivated                    -> vars_reactivated
//   ilbtriggers/ilbsuccess         -> ilb_triggers/ilb_success
//   levelsreused/literalsreused/assumptionsreused
//     -> ilb_reuse_levels/ilb_reuse_literals/ilb_reuse_assumptions
//   tierecomputed                  -> recomputed_tiers
//   unused/active/inactive         -> vars_unused/vars_active/vars_inactive
//   reduced_sqrt/reduced_prct      -> removed upstream (never incremented)
//
// The non-statistic members of the C++ 'Stats' struct are kept apart
// from the counters below: 'time' (process/real start times),
// 'bump_used[2]', 'used[2]' (used clauses in focused mode),
// 'walk_minimum' and the 'internal' back-pointer.

#![forbid(unsafe_code)]

#[derive(Clone, Copy, Default)]
pub struct StatsTime {
    pub process: f64,
    pub real: f64,
}

#[derive(Default)]
pub struct Stats {
    pub backbone_phases: i64,
    pub backbone_probes: i64,
    pub backbone_rounds: i64,
    pub backbone_units: i64,
    pub backtracked: i64,
    pub blocked: i64,
    pub blocked_candidates: i64,
    pub blocked_pure_clauses: i64,
    pub blocked_pure_literals: i64,
    pub blocked_resolutions: i64,
    pub blockings: i64,
    pub clause_improved_glue: i64,
    pub clause_promoted_tier1: i64,
    pub clause_promoted_tier2: i64,
    pub clause_recompute_glue: i64,
    pub clauses: i64,
    pub clauses_irredundant: i64,
    pub clauses_now_irr: i64,
    pub clauses_now_red: i64,
    pub clauses_now_total: i64,
    pub clauses_redundant: i64,
    pub collected: i64,
    pub collections: i64,
    pub compacts: i64,
    pub condition_active: i64,
    pub condition_candidates: i64,
    pub conditioned: i64,
    pub conditioned_assign: i64,
    pub conditioned_autarky: i64,
    pub conditioned_cond: i64,
    pub conditioned_initial: i64,
    pub conditionings: i64,
    pub condition_pre_assign: i64,
    pub condition_pre_autarky: i64,
    pub condition_pre_cond: i64,
    pub condition_propagated: i64,
    pub conflicts: i64,
    pub conflicts_chrono: i64,
    pub congruence_ands: i64,
    pub congruence_dummy_ands: i64,
    pub congruence_gates: i64,
    pub congruence_gates_and: i64,
    pub congruence_gates_ite: i64,
    pub congruence_gates_xor: i64,
    pub congruence_ites: i64,
    pub congruence_rounds: i64,
    pub congruence_rw_ands: i64,
    pub congruence_rw_ites: i64,
    pub congruence_rw_xors: i64,
    pub congruence_simp_ands: i64,
    pub congruence_simp_ites: i64,
    pub congruence_simplified: i64,
    pub congruence_simp_xors: i64,
    pub congruence_subsumed: i64,
    pub congruence_trite: i64,
    pub congruence_unary: i64,
    pub congruence_unary_and: i64,
    pub congruence_unary_ite: i64,
    pub congruence_units: i64,
    pub congruence_xors: i64,
    pub congruent: i64,
    pub cover_asymmetric: i64,
    pub cover_blocked: i64,
    pub coverings: i64,
    pub cover_total: i64,
    pub decision_random: i64,
    pub decision_random_phase: i64,
    pub decisions: i64,
    pub decision_searched: i64,
    pub decompositions: i64,
    pub deduplicated: i64,
    pub deduplicate_init: i64,
    pub deduplicate_rounds: i64,
    pub deduplicate_unary: i64,
    pub deduplications: i64,
    pub eager_subsumed: i64,
    pub eager_subsumptions: i64,
    pub eliminate_and: i64,
    pub eliminate_complete: i64,
    pub eliminated: i64,
    pub eliminated_and: i64,
    pub eliminated_defs: i64,
    pub eliminate_def_check: i64,
    pub eliminate_def_success: i64,
    pub eliminate_def_ticks: i64,
    pub eliminate_def_unit: i64,
    pub eliminated_equivalent: i64,
    pub eliminated_ite: i64,
    pub eliminated_xor: i64,
    pub eliminate_equivalence: i64,
    pub eliminate_fast_phases: i64,
    pub eliminate_fast_rounds: i64,
    pub eliminate_gates: i64,
    pub eliminate_ite: i64,
    pub eliminate_otf_str: i64,
    pub eliminate_otf_sub: i64,
    pub eliminate_phases: i64,
    pub eliminate_resolved: i64,
    pub eliminate_strength_bw: i64,
    pub eliminate_substituted: i64,
    pub eliminate_subsumed_bw: i64,
    pub eliminate_tried: i64,
    pub eliminate_tried_res: i64,
    pub eliminate_xor: i64,
    pub eliminations: i64,
    pub extensions: i64,
    pub extended: i64,
    pub extend_clause_blocked: i64,
    pub extend_clause_read: i64,
    pub exttointchecked: i64,
    pub exttointswitched: i64,
    pub factor_added_clauses: i64,
    pub factor_added_literals: i64,
    pub factored: i64,
    pub factored_and: i64,
    pub factored_eliminated: i64,
    pub factored_ite: i64,
    pub factored_xor: i64,
    pub factorings: i64,
    pub factor_removed_irr: i64,
    pub factor_removed_lits: i64,
    pub factor_removed_red: i64,
    pub failed_literals: i64,
    pub flush_hyper: i64,
    pub flushings: i64,
    pub flush_learned: i64,
    pub garbage_bytes: i64,
    pub garbage_clauses: i64,
    pub garbage_literals: i64,
    pub hbr_redundant: i64,
    pub hbrs: i64,
    pub hbr_sizes: i64,
    pub hbr_subsuming: i64,
    pub ilb_reuse_assumptions: i64,
    pub ilb_reuse_levels: i64,
    pub ilb_reuse_literals: i64,
    pub ilb_success: i64,
    pub ilb_triggers: i64,
    pub incremental_decay: i64,
    pub inprobingphases: i64,
    pub inprobingsuccess: i64,
    pub instantiated: i64,
    pub instantiate_tried: i64,
    pub instantiations: i64,
    pub irredundant_literals: i64,
    pub learned_binaries: i64,
    pub learned_clauses: i64,
    pub learned_literals: i64,
    pub learned_units: i64,
    pub lucky: i64,
    pub lucky_backward_one: i64,
    pub lucky_backward_zero: i64,
    pub lucky_constant_one: i64,
    pub lucky_constant_zero: i64,
    pub lucky_forward_one: i64,
    pub lucky_forward_zero: i64,
    pub lucky_random: i64,
    pub lucky_tried: i64,
    pub lucky_units: i64,
    pub mark_block: i64,
    pub mark_elim: i64,
    pub mark_factor: i64,
    pub mark_subsume: i64,
    pub mark_ternary: i64,
    pub minimized: i64,
    pub otfs_strengthened: i64,
    pub otfs_subsumed: i64,
    pub preprocessings: i64,
    pub probed: i64,
    pub probe_failed_literals: i64,
    pub probingrounds: i64,
    pub propagations: i64,
    pub propagations_backbone: i64,
    pub propagations_cover: i64,
    pub propagations_inst: i64,
    pub propagations_probe: i64,
    pub propagations_search: i64,
    pub propagations_transred: i64,
    pub propagations_vivify: i64,
    pub recomputed_tiers: i64,
    pub reduced: i64,
    pub reductions: i64,
    pub rephased: i64,
    pub rephased_best: i64,
    pub rephased_flipped: i64,
    pub rephased_inverted: i64,
    pub rephased_original: i64,
    pub rephased_random: i64,
    pub rephased_walk: i64,
    pub restart: i64,
    pub restart_levels: i64,
    pub restart_stable: i64,
    pub restorations: i64,
    pub restored_clauses: i64,
    pub restored_literals: i64,
    pub restore_defrags: i64,
    pub reused: i64,
    pub reused_levels: i64,
    pub reused_stable: i64,
    pub scores_rescored: i64,
    pub scores_shuffled: i64,
    pub searches: i64,
    pub sections: i64,
    pub shrunken: i64,
    pub shrunken_minimize: i64,
    pub stable_conflicts: i64,
    pub stable_phases_current: i64,
    pub stable_phases_total: i64,
    pub strengthened: i64,
    pub subsume_checks: i64,
    pub subsume_checks_binary: i64,
    pub subsumed: i64,
    pub subsumed_irredundant: i64,
    pub subsumed_redundant: i64,
    pub subsume_phases: i64,
    pub subsume_rounds: i64,
    pub subsume_tried: i64,
    pub sweepings: i64,
    pub sweep_bb_fixed: i64,
    pub sweep_bb_flip: i64,
    pub sweep_bb_flipped: i64,
    pub sweep_bb_solved: i64,
    pub sweep_bb_solved_sat: i64,
    pub sweep_bb_solved_to: i64,
    pub sweep_bb_solved_unsat: i64,
    pub sweep_clauses: i64,
    pub sweep_completed: i64,
    pub sweep_depth: i64,
    pub sweep_environment: i64,
    pub sweep_eq: i64,
    pub sweep_eq_flip: i64,
    pub sweep_eq_flipped: i64,
    pub sweep_eq_solved: i64,
    pub sweep_eq_solved_sat: i64,
    pub sweep_eq_solved_to: i64,
    pub sweep_eq_solved_unsat: i64,
    pub sweep_solved: i64,
    pub sweep_solved_sat: i64,
    pub sweep_solved_to: i64,
    pub sweep_solved_unsat: i64,
    pub sweep_units: i64,
    pub sweep_variables: i64,
    pub ternary: i64,
    pub ternary_htrs: i64,
    pub ternary_htrs_binary: i64,
    pub ternary_htrs_ternary: i64,
    pub ternary_resolutions: i64,
    pub ticks: i64,
    pub ticks_backbone: i64,
    pub ticks_elim: i64,
    pub ticks_fastelim: i64,
    pub ticks_factor: i64,
    pub ticks_probe: i64,
    pub ticks_search_stable: i64,
    pub ticks_search_unstable: i64,
    pub ticks_sweep: i64,
    pub ticks_ternary: i64,
    pub ticks_vivify: i64,
    pub ticks_walk: i64,
    pub ticks_walk_break: i64,
    pub ticks_walk_flip: i64,
    pub ticks_walk_flip_broke: i64,
    pub ticks_walk_flip_wl: i64,
    pub ticks_walk_pick: i64,
    pub transitive_clauses: i64,
    pub transitive_rounds: i64,
    pub transitive_units: i64,
    pub up_cb: i64,
    pub up_cb_add: i64,
    pub up_cb_check_model: i64,
    pub up_cb_decide: i64,
    pub up_cb_decided: i64,
    pub up_cb_decide_force_bt: i64,
    pub up_cb_prop: i64,
    pub up_cb_prop_assign: i64,
    pub up_cb_prop_clash: i64,
    pub up_cb_prop_explain: i64,
    pub up_learn: i64,
    pub up_learn_conflict: i64,
    pub up_learn_elevating: i64,
    pub up_learn_empty: i64,
    pub up_learn_lazy_elevate: i64,
    pub up_learn_out_of_order: i64,
    pub up_learn_propagating: i64,
    pub up_learn_satisfied: i64,
    pub up_learn_unit: i64,
    pub variables_extension: i64,
    pub variables_original: i64,
    pub vars: i64,
    pub vars_active: i64,
    pub vars_all_elim: i64,
    pub vars_all_elim_fast: i64,
    pub vars_all_fixed: i64,
    pub vars_all_pure: i64,
    pub vars_all_substituted: i64,
    pub vars_bumped: i64,
    pub vars_declared: i64,
    pub vars_inactive: i64,
    pub vars_now_eliminated: i64,
    pub vars_now_fixed: i64,
    pub vars_now_pure: i64,
    pub vars_now_substituted: i64,
    pub vars_reactivated: i64,
    pub vars_unused: i64,
    pub vivifications: i64,
    pub vivified: i64,
    pub vivified_irr: i64,
    pub vivified_tier1: i64,
    pub vivified_tier2: i64,
    pub vivified_tier3: i64,
    pub vivify_checks: i64,
    pub vivify_decisions: i64,
    pub vivify_demote: i64,
    pub vivify_flushed: i64,
    pub vivify_implied: i64,
    pub vivify_instantiated: i64,
    pub vivify_reused: i64,
    pub vivify_scheduled: i64,
    pub vivify_strength: i64,
    pub vivify_strength_irr: i64,
    pub vivify_strength_tier1: i64,
    pub vivify_strength_tier2: i64,
    pub vivify_strength_tier3: i64,
    pub vivify_subsumed: i64,
    pub vivify_subsumed_irr: i64,
    pub vivify_subsumed_red: i64,
    pub vivify_units: i64,
    pub walk: i64,
    pub walk_broken: i64,
    pub walk_flips: i64,
    pub walk_flips_reducing: i64,
    pub walk_flips_sideways: i64,
    pub walk_flips_transfer: i64,
    pub walk_improved: i64,
    pub walk_warmup: i64,
    pub walk_warmup_conflicts: i64,
    pub walk_warmup_decision: i64,
    pub walk_warmup_dummy: i64,
    pub walk_warmup_propagate: i64,
    pub weakened: i64,
    pub weakened_cube_cls: i64,
    pub weakened_lengths: i64,
    pub time: StatsTime,
    pub bump_used: Vec<u64>,
    pub used: Vec<Vec<u64>>,
    pub walk_minimum: i64,
    pub internal: *mut crate::options::Internal,
}

impl Stats {
    pub fn new() -> Self {
        let mut stats = Self::default();
        // Constructor initialization from legacy/src/stats.cpp.
        stats.time.process = crate::resources::absolute_process_time();
        stats.time.real = crate::resources::absolute_real_time();
        stats.walk_minimum = i64::MAX;
        stats.used = vec![vec![0; 127], vec![0; 127]];
        stats.bump_used = vec![0, 0];
        stats
    }
}
