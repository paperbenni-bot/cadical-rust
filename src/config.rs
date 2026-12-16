// Ported from legacy/src/config.hpp and config.cpp

#![forbid(unsafe_code)]

use crate::options::Options;

pub struct Config;

impl Config {
    pub fn has(name: &str) -> bool {
        matches!(name, "default" | "plain" | "sat" | "unsat")
    }

    pub fn set(opts: &mut Options, name: &str) -> bool {
        if name == "default" {
            opts.reset_default_values();
            return true;
        }
        if name == "plain" {
            opts.disable_preprocessing();
            return true;
        }
        if name == "sat" {
            opts.set("elimeffort", 10);
            opts.set("stabilizeonly", 1);
            opts.set("subsumeeffort", 60);
            return true;
        }
        if name == "unsat" {
            opts.set("stabilize", 0);
            opts.set("walk", 0);
            return true;
        }
        false
    }

    pub fn usage() {
        println!("  {:<14} set default advanced internal options", "--default");
        println!("  {:<14} disable all internal preprocessing options", "--plain");
        println!("  {:<14} set internal options to target satisfiable instances", "--sat");
        println!("  {:<14} set internal options to target unsatisfiable instances", "--unsat");
    }

    pub fn begin() -> &'static [&'static str] {
        &["default", "plain", "sat", "unsat"]
    }

    pub fn end() -> &'static [&'static str] {
        &[]
    }
}
