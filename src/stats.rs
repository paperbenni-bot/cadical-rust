#[derive(Clone, Copy, Default)]
pub struct StatsAnon0 {
    pub cover: i64,
    pub instantiate: i64,
    pub probe: i64,
    pub search: i64,
    pub transred: i64,
    pub vivify: i64,
    pub backbone: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon1 {
    pub search: [i64; 2],
    pub backbone: i64,
    pub factor: i64,
    pub probe: i64,
    pub sweep: i64,
    pub ternary: i64,
    pub vivify: i64,
    pub walk: i64,
    pub walkflip: i64,
    pub walkflipbroken: i64,
    pub walkflipWL: i64,
    pub walkbreak: i64,
    pub walkpick: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon2 {
    pub ext_cb: i64,
    pub eprop_call: i64,
    pub eprop_prop: i64,
    pub eprop_conf: i64,
    pub eprop_expl: i64,
    pub elearn_call: i64,
    pub elearned: i64,
    pub elearn_prop: i64,
    pub elearn_ooo: i64,
    pub elearn_elevate: i64,
    pub elearn_unit: i64,
    pub elearn_conf: i64,
    pub echeck_call: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon3 {
    pub block: i64,
    pub elim: i64,
    pub subsume: i64,
    pub ternary: i64,
    pub factor: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon4 {
    pub total: i64,
    pub redundant: i64,
    pub irredundant: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon5 {
    pub process: f64,
    pub real: f64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon6 {
    pub count: i64,
    pub asymmetric: i64,
    pub blocked: i64,
    pub total: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon7 {
    pub one: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon8 {
    pub positive: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon9 {
    pub tried: i64,
    pub succeeded: i64,
    pub constant: StatsAnon7,
    pub forward: StatsAnon7,
    pub backward: StatsAnon7,
    pub horn: StatsAnon8,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon10 {
    pub total: i64,
    pub best: i64,
    pub flipped: i64,
    pub inverted: i64,
    pub original: i64,
    pub random: i64,
    pub walk: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon11 {
    pub decision: i64,
    pub dummydecision: i64,
    pub conflicts: i64,
    pub propagated: i64,
    pub count: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon12 {
    pub count: i64,
    pub broken: i64,
    pub flips: i64,
    pub minimum: i64,
    pub improved: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon13 {
    pub count: i64,
    pub learned: i64,
    pub hyper: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon14 {
    pub literals: i64,
    pub clauses: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon15 {
    pub bytes: i64,
    pub clauses: i64,
    pub literals: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon16 {
    pub fixed: i64,
    pub eliminated: i64,
    pub fasteliminated: i64,
    pub substituted: i64,
    pub pure: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon17 {
    pub strengthened: i64,
    pub subsumed: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon18 {
    pub random_decisions: i64,
    pub random_decision_phases: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon19 {
    pub gates: i64,
    pub and_gates: i64,
    pub ands: i64,
    pub ite_gates: i64,
    pub ites: i64,
    pub xor_gates: i64,
    pub xors: i64,
    pub units: i64,
    pub congruent: i64,
    pub rounds: i64,
    pub unary_and: i64,
    pub unaries: i64,
    pub rewritten_ands: i64,
    pub rewritten_xors: i64,
    pub rewritten_ites: i64,
    pub simplified: i64,
    pub simplified_ands: i64,
    pub simplified_xors: i64,
    pub simplified_ites: i64,
    pub subsumed: i64,
    pub trivial_ite: i64,
    pub unary_ites: i64,
}


#[derive(Clone, Copy, Default)]
pub struct StatsAnon20 {
    pub rounds: i64,
    pub units: i64,
    pub phases: i64,
    pub probes: i64,
}


#[derive(Default)]
pub struct Stats {
    pub vars: i64,
    pub conflicts: i64,
    pub decisions: i64,
    pub searches: i64,
    pub propagations: StatsAnon0,
    pub ticks: StatsAnon1,
    pub ext_prop: StatsAnon2,
    pub condassinit: i64,
    pub condassirem: i64,
    pub condassrem: i64,
    pub condassvars: i64,
    pub condautinit: i64,
    pub condautrem: i64,
    pub condcands: i64,
    pub condcondinit: i64,
    pub condcondrem: i64,
    pub conditioned: i64,
    pub conditionings: i64,
    pub condprops: i64,
    pub mark: StatsAnon3,
    pub current: StatsAnon4,
    pub added: StatsAnon4,
    pub time: StatsAnon5,
    pub cover: StatsAnon6,
    pub lucky: StatsAnon9,
    pub rephased: StatsAnon10,
    pub warmup: StatsAnon11,
    pub walk: StatsAnon12,
    pub flush: StatsAnon13,
    pub compacts: i64,
    pub shuffled: i64,
    pub restarts: i64,
    pub restartlevels: i64,
    pub restartstable: i64,
    pub stabphases: i64,
    pub stabconflicts: i64,
    pub rescored: i64,
    pub reused: i64,
    pub reusedlevels: i64,
    pub reusedstable: i64,
    pub sections: i64,
    pub chrono: i64,
    pub backtracks: i64,
    pub improvedglue: i64,
    pub promoted1: i64,
    pub promoted2: i64,
    pub bumped: i64,
    pub recomputed: i64,
    pub searched: i64,
    pub reductions: i64,
    pub reduced: i64,
    pub reduced_sqrt: i64,
    pub reduced_prct: i64,
    pub collected: i64,
    pub collections: i64,
    pub hbrs: i64,
    pub hbrsizes: i64,
    pub hbreds: i64,
    pub hbrsubs: i64,
    pub instried: i64,
    pub instantiated: i64,
    pub instrounds: i64,
    pub subsumed: i64,
    pub deduplicated: i64,
    pub deduplicatedinit: i64,
    pub deduplicatedinitrounds: i64,
    pub deduplications: i64,
    pub strengthened: i64,
    pub eliminated_equi: i64,
    pub eliminated_and: i64,
    pub eliminated_ite: i64,
    pub eliminated_xor: i64,
    pub eliminated_def: i64,
    pub definitions_checked: i64,
    pub definitions_extracted: i64,
    pub definition_units: i64,
    pub definition_ticks: i64,
    pub factor: i64,
    pub factored: i64,
    pub factor_added: i64,
    pub variables_extension: i64,
    pub variables_original: i64,
    pub literals_factored: i64,
    pub clauses_unfactored: i64,
    pub literals_unfactored: i64,
    pub elimotfstr: i64,
    pub subirr: i64,
    pub subred: i64,
    pub subtried: i64,
    pub subchecks: i64,
    pub subchecks2: i64,
    pub elimotfsub: i64,
    pub subsumerounds: i64,
    pub subsumephases: i64,
    pub eagertried: i64,
    pub eagersub: i64,
    pub elimres: i64,
    pub elimrestried: i64,
    pub elimfastrounds: i64,
    pub elimrounds: i64,
    pub elimphases: i64,
    pub elimfastphases: i64,
    pub elimcompleted: i64,
    pub elimtried: i64,
    pub elimsubst: i64,
    pub elimgates: i64,
    pub elimequivs: i64,
    pub elimands: i64,
    pub elimites: i64,
    pub elimxors: i64,
    pub elimbwsub: i64,
    pub elimbwstr: i64,
    pub ternary: i64,
    pub ternres: i64,
    pub htrs: i64,
    pub htrs2: i64,
    pub htrs3: i64,
    pub decompositions: i64,
    pub vivifications: i64,
    pub vivifychecks: i64,
    pub vivifiedirred: i64,
    pub vivifiedtier1: i64,
    pub vivifiedtier2: i64,
    pub vivifiedtier3: i64,
    pub vivifydecs: i64,
    pub vivifyflushed: i64,
    pub vivifyreused: i64,
    pub vivifysched: i64,
    pub vivifysubs: i64,
    pub vivifysubred: i64,
    pub vivifysubirr: i64,
    pub vivifystrs: i64,
    pub vivifystrirr: i64,
    pub vivifystred1: i64,
    pub vivifystred2: i64,
    pub vivifystred3: i64,
    pub vivifyunits: i64,
    pub vivifyimplied: i64,
    pub vivifyinst: i64,
    pub vivifydemote: i64,
    pub transreds: i64,
    pub transitive: i64,
    pub learned: StatsAnon14,
    pub minimized: i64,
    pub shrunken: i64,
    pub minishrunken: i64,
    pub irrlits: i64,
    pub garbage: StatsAnon15,
    pub sweep_units: i64,
    pub sweep_flip_backbone: i64,
    pub sweep_fixed_backbone: i64,
    pub sweep_flipped_backbone: i64,
    pub sweep_solved_backbone: i64,
    pub sweep_sat_backbone: i64,
    pub sweep_unsat_backbone: i64,
    pub sweep_unknown_backbone: i64,
    pub sweep_flip_equivalences: i64,
    pub sweep_flipped_equivalences: i64,
    pub sweep_sat_equivalences: i64,
    pub sweep_unsat_equivalences: i64,
    pub sweep_unknown_equivalences: i64,
    pub sweep_solved_equivalences: i64,
    pub sweep_equivalences: i64,
    pub sweep_variables: i64,
    pub sweep_completed: i64,
    pub sweep_solved: i64,
    pub sweep_sat: i64,
    pub sweep_unsat: i64,
    pub sweep_depth: i64,
    pub sweep_environment: i64,
    pub sweep_clauses: i64,
    pub sweep: i64,
    pub units: i64,
    pub binaries: i64,
    pub inprobingphases: i64,
    pub probingrounds: i64,
    pub inprobesuccess: i64,
    pub probed: i64,
    pub failed: i64,
    pub hyperunary: i64,
    pub probefailed: i64,
    pub transredunits: i64,
    pub blockings: i64,
    pub blocked: i64,
    pub blockres: i64,
    pub blockcands: i64,
    pub blockpured: i64,
    pub blockpurelits: i64,
    pub extensions: i64,
    pub extended: i64,
    pub weakened: i64,
    pub weakenedlen: i64,
    pub restorations: i64,
    pub restored: i64,
    pub reactivated: i64,
    pub restoredlits: i64,
    pub preprocessings: i64,
    pub ilbtriggers: i64,
    pub ilbsuccess: i64,
    pub levelsreused: i64,
    pub literalsreused: i64,
    pub assumptionsreused: i64,
    pub tierecomputed: i64,
    pub all: StatsAnon16,
    pub now: StatsAnon16,
    pub otfs: StatsAnon17,
    pub unused: i64,
    pub active: i64,
    pub inactive: i64,
    pub incremental_decay: i64,
    pub randec: StatsAnon18,
    pub bump_used: Vec<u64>,
    pub used: Vec<Vec<u64>>,
    pub congruence: StatsAnon19,
    pub backbone: StatsAnon20,
    pub internal: *mut crate::options::Internal,
}

impl Stats {
    pub fn new() -> Self {
        let mut stats = Self::default();
        // Constructor initialization from legacy/src/stats.cpp.
        stats.time.process = crate::resources::absolute_process_time();
        stats.time.real = crate::resources::absolute_real_time();
        stats.walk.minimum = i64::MAX;
        stats.used = vec![vec![0; 127], vec![0; 127]];
        stats.bump_used = vec![0, 0];
        stats
    }
}
