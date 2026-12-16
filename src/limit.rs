// Ported from legacy/src/limit.hpp and limit.cpp

#![forbid(unsafe_code)]

#[derive(Clone, Copy, Default)]
pub struct LimitTerminate {
    pub check: i32,
    pub forced: i32,
}

#[derive(Clone, Copy)]
pub struct Limit {
    pub initialized: bool,

    pub conflicts: i64,
    pub decisions: i64,
    pub preprocessing: i64,
    pub localsearch: i64,
    pub ticks: i64,

    pub compact: i64,
    pub condition: i64,
    pub elim: i64,
    pub flush: i64,
    pub inprobe: i64,
    pub reduce: i64,
    pub rephase: i64,
    pub report: i64,
    pub restart: i64,
    pub stabilize: i64,
    pub incremental_decay: i64,
    pub random_decision: i64,

    pub keptsize: i32,
    pub keptglue: i32,
    pub recompute_tier: i64,

    pub rephased: [i64; 2],

    pub elimbound: i64,

    pub terminate: LimitTerminate,
}

impl Default for Limit {
    fn default() -> Self {
        Limit {
            initialized: false,
            conflicts: 0,
            decisions: 0,
            preprocessing: 0,
            localsearch: 0,
            ticks: 0,
            compact: 0,
            condition: 0,
            elim: 0,
            flush: 0,
            inprobe: 0,
            reduce: 0,
            rephase: 0,
            report: 0,
            restart: 0,
            stabilize: 0,
            incremental_decay: 0,
            random_decision: 0,
            keptsize: 0,
            keptglue: 0,
            recompute_tier: 0,
            rephased: [0, 0],
            elimbound: 0,
            terminate: LimitTerminate::default(),
        }
    }
}

impl Limit {
    pub fn new() -> Self {
        Limit::default()
    }
}

#[derive(Clone, Copy, Default)]
pub struct DelayBump {
    pub interval: i64,
    pub limit: i64,
    pub bypass: bool,
}

impl DelayBump {
    pub fn delay(&mut self) -> bool {
        if self.bypass {
            return false;
        }
        if self.limit != 0 {
            self.limit -= 1;
            return true;
        }
        false
    }

    pub fn bump_delay(&mut self) {
        if self.interval < i64::MAX {
            self.interval += 1;
        }
        self.limit = self.interval;
    }

    pub fn reduce_delay(&mut self) {
        if self.interval == 0 {
            return;
        }
        self.interval /= 2;
        self.limit = self.interval;
    }

    pub fn bypass_delay(&mut self) {
        self.bypass = true;
    }

    pub fn unbypass_delay(&mut self) {
        self.bypass = false;
    }
}

#[derive(Clone, Copy, Default)]
pub struct Delay {
    pub bumpreasons: DelayBump,
}

#[derive(Clone, Copy, Default)]
pub struct LastTransred {
    pub propagations: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastTicks {
    pub ticks: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastElim {
    pub fixed: i64,
    pub subsumephases: i64,
    pub marked: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastInprobe {
    pub reductions: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastConflicts {
    pub conflicts: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastTernary {
    pub ticks: i64,
    pub marked: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastCollect {
    pub fixed: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastFactor {
    pub marked: i64,
    pub ticks: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastStabilize {
    pub conflicts: i64,
    pub ticks: i64,
    pub rephased: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastIncremental {
    pub last_id: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastBackbone {
    pub ticks: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastProbe {
    pub ticks: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastSweep {
    pub ticks: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastVivify {
    pub ticks: i64,
}
#[derive(Clone, Copy, Default)]
pub struct LastWalk {
    pub ticks: i64,
}

#[derive(Clone, Copy, Default)]
pub struct Last {
    pub transred: LastTransred,
    pub backbone: LastTicks,
    pub probe: LastTicks,
    pub sweep: LastTicks,
    pub vivify: LastTicks,
    pub walk: LastTicks,
    pub elim: LastElim,
    pub inprobe: LastInprobe,
    pub reduce: LastConflicts,
    pub rephase: LastConflicts,
    pub ternary: LastTernary,
    pub collect: LastCollect,
    pub factor: LastFactor,
    pub stabilize: LastStabilize,
    pub incremental_decay: LastIncremental,
}

impl Last {
    pub fn new() -> Self {
        Last::default()
    }
}

#[derive(Clone, Copy)]
pub struct Inc {
    pub flush: i64,
    pub stabilize: i64,
    pub conflicts: i64,
    pub decisions: i64,
    pub ticks: i64,
    pub preprocessing: i64,
    pub localsearch: i64,
}

impl Default for Inc {
    fn default() -> Self {
        Inc {
            flush: 0,
            stabilize: 0,
            conflicts: -1,
            decisions: -1,
            ticks: -1,
            preprocessing: 0,
            localsearch: 0,
        }
    }
}

impl Inc {
    pub fn new() -> Self {
        Inc::default()
    }
}

pub fn scale(v: f64, ratio: f64) -> f64 {
    let factor = if ratio <= 2.0 {
        1.0
    } else {
        (ratio.ln()) / (2.0f64.ln())
    };
    let mut res = factor * v;
    if res < 1.0 {
        res = 1.0;
    }
    res
}

pub fn limit_terminate(lim: &mut Limit, l: i32) {
    if l <= 0 && lim.terminate.forced == 0 {
        // keep unbounded
    } else if l <= 0 {
        lim.terminate.forced = 0;
    } else {
        lim.terminate.forced = l;
    }
}

pub fn limit_conflicts(inc: &mut Inc, l: i32) {
    if l < 0 && inc.conflicts < 0 {
        // keep
    } else if l < 0 {
        inc.conflicts = -1;
    } else {
        inc.conflicts = l as i64;
    }
}

pub fn limit_decisions(inc: &mut Inc, l: i32) {
    if l < 0 && inc.decisions < 0 {
    } else if l < 0 {
        inc.decisions = -1;
    } else {
        inc.decisions = l as i64;
    }
}

pub fn limit_ticks(inc: &mut Inc, l: i64) {
    if l < 0 && inc.ticks < 0 {
    } else if l < 0 {
        inc.ticks = -1;
    } else {
        inc.ticks = l;
    }
}

pub fn limit_preprocessing(inc: &mut Inc, l: i32) {
    if l < 0 {
        // ignore
    } else if l == 0 {
        inc.preprocessing = 0;
    } else {
        inc.preprocessing = l as i64;
    }
}

pub fn limit_local_search(inc: &mut Inc, l: i32) {
    if l < 0 {
    } else if l == 0 {
        inc.localsearch = 0;
    } else {
        inc.localsearch = l as i64;
    }
}

pub fn is_valid_limit(name: &str) -> bool {
    matches!(
        name,
        "terminate" | "conflicts" | "decisions" | "preprocessing" | "localsearch" | "ticks"
    )
}

pub fn limit(lim: &mut Limit, inc: &mut Inc, name: &str, l: i32) -> bool {
    match name {
        "terminate" => {
            limit_terminate(lim, l);
            true
        }
        "conflicts" => {
            limit_conflicts(inc, l);
            true
        }
        "decisions" => {
            limit_decisions(inc, l);
            true
        }
        "preprocessing" => {
            limit_preprocessing(inc, l);
            true
        }
        "localsearch" => {
            limit_local_search(inc, l);
            true
        }
        "ticks" => {
            limit_ticks(inc, l as i64);
            true
        }
        _ => false,
    }
}

pub fn reset_limits(lim: &mut Limit, inc: &mut Inc) {
    limit_terminate(lim, 0);
    limit_conflicts(inc, -1);
    limit_decisions(inc, -1);
    limit_preprocessing(inc, 0);
    limit_local_search(inc, 0);
    limit_ticks(inc, -1);
}
