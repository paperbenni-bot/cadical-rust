// Ported from legacy/src/flags.hpp and legacy/src/flags.cpp

#![forbid(unsafe_code)]

use crate::internal::Internal;

#[derive(Clone, Copy)]
pub struct Flags {
    pub seen: bool,
    pub keep: bool,
    pub poison: bool,
    pub removable: bool,
    pub shrinkable: bool,
    pub added: bool,

    pub elim: bool,
    pub subsume: bool,
    pub ternary: bool,
    pub sweep: bool,
    pub blockable: bool,

    pub marked_signed: u8,
    pub factor: u8,

    pub block: u8,
    pub skip: u8,
    pub backbone1: bool,
    pub backbone0: bool,

    pub assumed: u8,
    pub failed: u8,

    pub factored_but_on_reconstruction_stack: bool,

    pub status: u8,
}

impl Default for Flags {
    fn default() -> Self {
        Flags {
            seen: false,
            keep: false,
            poison: false,
            removable: false,
            shrinkable: false,
            added: false,
            elim: true,
            subsume: true,
            ternary: true,
            sweep: false,
            blockable: false,
            marked_signed: 0,
            factor: 0,
            block: 3,
            skip: 0,
            backbone1: false,
            backbone0: false,
            assumed: 0,
            failed: 0,
            factored_but_on_reconstruction_stack: false,
            status: 0, // UNUSED
        }
    }
}

impl Flags {
    pub const UNUSED: u8 = 0;
    pub const DECLARED: u8 = 1;
    pub const ACTIVE: u8 = 2;
    pub const FIXED: u8 = 3;
    pub const ELIMINATED: u8 = 4;
    pub const SUBSTITUTED: u8 = 5;
    pub const PURE: u8 = 6;

    pub fn declared(&self) -> bool { self.status == Self::DECLARED }
    pub fn unused(&self) -> bool { self.status == Self::UNUSED }
    pub fn active(&self) -> bool { self.status == Self::ACTIVE }
    pub fn fixed(&self) -> bool { self.status == Self::FIXED }
    pub fn eliminated(&self) -> bool { self.status == Self::ELIMINATED }
    pub fn substituted(&self) -> bool { self.status == Self::SUBSTITUTED }
    pub fn pure(&self) -> bool { self.status == Self::PURE }

    pub fn copy(&self, dst: &mut Flags) {
        dst.elim = self.elim;
        dst.subsume = self.subsume;
        dst.ternary = self.ternary;
        dst.block = self.block;
        dst.sweep = self.sweep;
        dst.backbone0 = self.backbone0;
        dst.backbone1 = self.backbone1;
        dst.added = self.added;
        dst.factor = self.factor;
    }
}

impl Internal {
    /// Mark a variable as eliminated ('mark_eliminated' in
    /// 'legacy/src/flags.cpp').
    ///
    /// Deviation from upstream, as in the former private copies in
    /// 'elim.rs'/'elimfast.rs': the upstream `if (f.factored)
    /// stats.factored_eliminated++;` is omitted, since the Rust
    /// 'Flags' has no plain 'factored' bit (see 'solver.rs').
    pub fn mark_eliminated(&mut self, lit: i32) {
        {
            let f = self.flags_mut(lit);
            debug_assert!(f.active());
            f.status = Flags::ELIMINATED;
        }
        crate::LOG!("eliminated {}", lit.abs());
        self.stats.vars_all_elim += 1;
        self.stats.vars_now_eliminated += 1;
        self.stats.vars_inactive += 1;
        debug_assert!(self.stats.vars_active > 0);
        self.stats.vars_active -= 1;
        debug_assert!(!self.active(lit));
        debug_assert!(self.flags(lit).eliminated());
    }
}
