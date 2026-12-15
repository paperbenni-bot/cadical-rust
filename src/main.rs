mod util;
mod options;
mod flags;
mod stats;
mod config;
mod random;
mod range;
mod radix;
mod queue;
mod ema;
mod averages;
mod heap;
mod internal;
mod solver;
mod bins;
mod var;
mod level;
mod clause;
mod watch;
mod phases;
mod score;
mod arena;
mod message;
mod terminal;
mod file;
mod format;
mod logging;
mod resources;
mod profile;
mod limit;
mod signal;
mod analyze;
mod assume;
mod backbone;
mod backtrack;
mod backward;
mod block;
mod collect;
mod compact;
mod condition;
mod congruence;
mod constrain;
mod contract;
mod cover;
mod decompose;
mod decide;
mod deduplicate;
mod definition;
mod delay;
mod drattracer;
mod elim;
mod elimfast;
mod external;
mod external_propagate;
mod extend;
mod factor;
mod flip;
mod frattracer;
mod gates;
mod instantiate;
mod kitten;
mod lookahead;
mod lucky;
mod minimize;
mod occs;
mod probe;
mod propagate;
mod reap;
mod reduce;
mod rephase;
mod restart;
mod report;
mod restore;
mod shrink;
mod solution;
mod stable;
mod subsume;
mod sweep;
mod ternary;
mod tier;
mod transred;
mod unstable;
mod idruptracer;
mod lidruptracer;
mod lratchecker;
mod lrattracer;
mod veripbtracer;
mod version;
mod vivify;
mod walk;
mod warmup;

mod checker;
mod parse;
mod proof;
mod tracer;
mod cadical;
mod mobical;
mod ccadical;
mod ipasir;
mod exttoint;
mod ipasir2;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let prog = args
        .first()
        .map(|a| {
            std::path::Path::new(a)
                .file_name()
                .map(|s| s.to_string_lossy().into_owned())
                .unwrap_or_default()
        })
        .unwrap_or_default();
    let code = if prog == "mobical" {
        mobical::mobical_main(args)
    } else {
        cadical::App::new().main(args)
    };
    std::process::exit(code);
}
