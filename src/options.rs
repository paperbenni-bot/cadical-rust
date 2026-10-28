// Ported from legacy/src/options.hpp and options.cpp

pub type Internal = crate::internal::Internal;

#[derive(Clone, Copy)]
pub struct Option {
    pub index: usize,
    pub name: &'static str,
    pub def: i32,
    pub lo: i32,
    pub hi: i32,
    pub optimizable: i32,
    pub preprocessing: bool,
    pub resettable: bool,
    pub description: &'static str,
}

pub const NUMBER_OF_OPTIONS: usize = 256;

pub static TABLE: [Option; NUMBER_OF_OPTIONS] = [
    Option { index: 0, name: "arena", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "allocate clauses in arena" },
    Option { index: 1, name: "arenacompact", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "keep clauses compact" },
    Option { index: 2, name: "arenasort", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "sort clauses in arena" },
    Option { index: 3, name: "arenatype", def: 3, lo: 1, hi: 3, optimizable: 0, preprocessing: false, resettable: true, description: "1=clause, 2=var, 3=queue" },
    Option { index: 4, name: "backbone", def: 1, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "binary clause backbone" },
    Option { index: 5, name: "backboneeffort", def: 20, lo: 0, hi: 100000, optimizable: 0, preprocessing: false, resettable: true, description: "binary effort in per mile" },
    Option { index: 6, name: "backbonemaxrounds", def: 1000, lo: 0, hi: 100000, optimizable: 0, preprocessing: false, resettable: true, description: "backbone rounds limit" },
    Option { index: 7, name: "backbonerounds", def: 100, lo: 0, hi: 100000, optimizable: 0, preprocessing: false, resettable: true, description: "backbone rounds limit" },
    Option { index: 8, name: "backbonethresh", def: 5, lo: 0, hi: 1000000000, optimizable: 1, preprocessing: false, resettable: true, description: "delay if ticks smaller thresh*clauses" },
    Option { index: 9, name: "binary", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "use binary proof format" },
    Option { index: 10, name: "block", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "blocked clause elimination" },
    Option { index: 11, name: "blockmaxclslim", def: 100000, lo: 1, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "maximum clause size" },
    Option { index: 12, name: "blockminclslim", def: 2, lo: 2, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "minimum clause size" },
    Option { index: 13, name: "blockocclim", def: 100, lo: 1, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "occurrence limit" },
    Option { index: 14, name: "bump", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "bump variables" },
    Option { index: 15, name: "bumpreason", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "bump reason literals too" },
    Option { index: 16, name: "bumpreasondepth", def: 1, lo: 1, hi: 3, optimizable: 0, preprocessing: false, resettable: true, description: "bump reason depth" },
    Option { index: 17, name: "bumpreasonlimit", def: 10, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "bump reason limit" },
    Option { index: 18, name: "bumpreasonrate", def: 100, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "bump reason decision rate" },
    Option { index: 19, name: "check", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: false, description: "enable internal checking" },
    Option { index: 20, name: "checkassumptions", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: false, description: "check assumptions satisfied" },
    Option { index: 21, name: "checkconstraint", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: false, description: "check constraint satisfied" },
    Option { index: 22, name: "checkfailed", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: false, description: "check failed literals form core" },
    Option { index: 23, name: "checkfrozen", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: false, description: "check all frozen semantics" },
    Option { index: 24, name: "checkproof", def: 3, lo: 0, hi: 3, optimizable: 0, preprocessing: false, resettable: false, description: "1=drat, 2=lrat, 3=both" },
    Option { index: 25, name: "checkwitness", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: false, description: "check witness internally" },
    Option { index: 26, name: "chrono", def: 1, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "chronological backtracking" },
    Option { index: 27, name: "chronoalways", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "force always chronological" },
    Option { index: 28, name: "chronolevelim", def: 100, lo: 0, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "chronological level limit" },
    Option { index: 29, name: "chronoreusetrail", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "reuse trail chronologically" },
    Option { index: 30, name: "compact", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "compact internal variables" },
    Option { index: 31, name: "compactint", def: 2000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "compacting interval" },
    Option { index: 32, name: "compactlim", def: 100, lo: 0, hi: 1000, optimizable: 0, preprocessing: false, resettable: true, description: "inactive limit per mille" },
    Option { index: 33, name: "compactmin", def: 100, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "minimum inactive limit" },
    Option { index: 34, name: "condition", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "globally blocked clause elim" },
    Option { index: 35, name: "conditioneffort", def: 100, lo: 1, hi: 100000, optimizable: 0, preprocessing: false, resettable: true, description: "relative efficiency per mille" },
    Option { index: 36, name: "conditionint", def: 10000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "initial conflict interval" },
    Option { index: 37, name: "conditionmaxeff", def: 10000000, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum condition efficiency" },
    Option { index: 38, name: "conditionmaxrat", def: 100, lo: 1, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum clause variable ratio" },
    Option { index: 39, name: "conditionmineff", def: 0, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "minimum condition efficiency" },
    Option { index: 40, name: "congruence", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "congruence closure" },
    Option { index: 41, name: "congruenceand", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "extract AND gates" },
    Option { index: 42, name: "congruenceandarity", def: 1000000, lo: 2, hi: 50000000, optimizable: 0, preprocessing: false, resettable: true, description: "AND gate arity limit" },
    Option { index: 43, name: "congruencebinaries", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "extract binary and strengthen ternary clauses" },
    Option { index: 44, name: "congruenceite", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "extract ITE gates" },
    Option { index: 45, name: "congruencexor", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "extract XOR gates" },
    Option { index: 46, name: "congruencexorarity", def: 4, lo: 2, hi: 31, optimizable: 0, preprocessing: false, resettable: true, description: "XOR gate arity limit" },
    Option { index: 47, name: "congruencexorcounts", def: 1, lo: 1, hi: 5000000, optimizable: 0, preprocessing: false, resettable: true, description: "XOR gate round" },
    Option { index: 48, name: "cover", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "covered clause elimination" },
    Option { index: 49, name: "covereffort", def: 4, lo: 1, hi: 100000, optimizable: 1, preprocessing: false, resettable: true, description: "relative efficiency per mille" },
    Option { index: 50, name: "covermaxclslim", def: 100000, lo: 1, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "maximum clause size" },
    Option { index: 51, name: "covermaxeff", def: 100000000, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum cover efficiency" },
    Option { index: 52, name: "coverminclslim", def: 2, lo: 2, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "minimum clause size" },
    Option { index: 53, name: "covermineff", def: 0, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "minimum cover efficiency" },
    Option { index: 54, name: "decompose", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "decompose BIG in SCCs and ELS" },
    Option { index: 55, name: "decomposerounds", def: 2, lo: 1, hi: 16, optimizable: 1, preprocessing: false, resettable: true, description: "number of decompose rounds" },
    Option { index: 56, name: "deduplicate", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "remove duplicated binaries" },
    Option { index: 57, name: "deduplicateallinit", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "remove duplicated clauses once before solving" },
    Option { index: 58, name: "eagersubsume", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "subsume recently learned" },
    Option { index: 59, name: "eagersubsumelim", def: 20, lo: 1, hi: 1000, optimizable: 0, preprocessing: false, resettable: true, description: "limit on subsumed candidates" },
    Option { index: 60, name: "elevate", def: 2, lo: -1, hi: 3, optimizable: 0, preprocessing: false, resettable: true, description: "elevate during clause addition" },
    Option { index: 61, name: "elim", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "bounded variable elimination" },
    Option { index: 62, name: "elimands", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "find AND gates" },
    Option { index: 63, name: "elimbackward", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "eager backward subsumption" },
    Option { index: 64, name: "elimboundmax", def: 16, lo: -1, hi: 2000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum elimination bound" },
    Option { index: 65, name: "elimboundmin", def: 0, lo: -1, hi: 2000000, optimizable: 0, preprocessing: false, resettable: true, description: "minimum elimination bound" },
    Option { index: 66, name: "elimclslim", def: 100, lo: 2, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "resolvent size limit" },
    Option { index: 67, name: "elimdef", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "mine definitions with kitten" },
    Option { index: 68, name: "elimdefcores", def: 1, lo: 1, hi: 100, optimizable: 0, preprocessing: false, resettable: true, description: "number of unsat cores" },
    Option { index: 69, name: "elimdefticks", def: 200000, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "kitten ticks limit" },
    Option { index: 70, name: "elimeffort", def: 1000, lo: 1, hi: 100000, optimizable: 1, preprocessing: false, resettable: true, description: "relative efficiency per mille" },
    Option { index: 71, name: "elimequivs", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "find equivalence gates" },
    Option { index: 72, name: "elimint", def: 2000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "elimination interval" },
    Option { index: 73, name: "elimites", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "find if-then-else gates" },
    Option { index: 74, name: "elimlimited", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "limit resolutions" },
    Option { index: 75, name: "elimmaxeff", def: 2000000000, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum elimination efficiency" },
    Option { index: 76, name: "elimmineff", def: 10000000, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "minimum elimination efficiency" },
    Option { index: 77, name: "elimocclim", def: 100, lo: 0, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "occurrence limit" },
    Option { index: 78, name: "elimprod", def: 1, lo: 0, hi: 10000, optimizable: 0, preprocessing: false, resettable: true, description: "elim score product weight" },
    Option { index: 79, name: "elimrounds", def: 2, lo: 1, hi: 512, optimizable: 1, preprocessing: false, resettable: true, description: "usual number of rounds" },
    Option { index: 80, name: "elimsubst", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "elimination by substitution" },
    Option { index: 81, name: "elimsum", def: 1, lo: 0, hi: 10000, optimizable: 0, preprocessing: false, resettable: true, description: "elimination score sum weight" },
    Option { index: 82, name: "elimxorlim", def: 5, lo: 2, hi: 27, optimizable: 1, preprocessing: false, resettable: true, description: "maximum XOR size" },
    Option { index: 83, name: "elimxors", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "find XOR gates" },
    Option { index: 84, name: "emadecisions", def: 100000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "window decision rate" },
    Option { index: 85, name: "emagluefast", def: 33, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "window fast glue" },
    Option { index: 86, name: "emaglueslow", def: 100000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "window slow glue" },
    Option { index: 87, name: "emajump", def: 100000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "window back-jump level" },
    Option { index: 88, name: "emalevel", def: 100000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "window back-track level" },
    Option { index: 89, name: "emasize", def: 100000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "window learned clause size" },
    Option { index: 90, name: "ematrailfast", def: 100, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "window fast trail" },
    Option { index: 91, name: "ematrailslow", def: 100000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "window slow trail" },
    Option { index: 92, name: "exteagerreasons", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "eagerly ask for all reasons (0: only when needed)" },
    Option { index: 93, name: "exteagerrecalc", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "after eagerly asking for reasons recalculate all levels (0: trust the external tool)" },
    Option { index: 94, name: "exttracecalls", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: false, description: "trace propagator call-backs when tracing API calls" },
    Option { index: 95, name: "factor", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "bounded variable addition" },
    Option { index: 96, name: "factorcandrounds", def: 2, lo: 0, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "candidates reduction rounds" },
    Option { index: 97, name: "factorcheck", def: 1, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "API checks that variables have been declared (1 = only with factor on, 2 = always)" },
    Option { index: 98, name: "factordelay", def: 4, lo: 0, hi: 12, optimizable: 0, preprocessing: false, resettable: true, description: "delay bounded variable addition between eliminations" },
    Option { index: 99, name: "factoreffort", def: 50, lo: 0, hi: 1000000, optimizable: 0, preprocessing: false, resettable: true, description: "relative effort per mille" },
    Option { index: 100, name: "factoriniticks", def: 300, lo: 1, hi: 1000000, optimizable: 0, preprocessing: false, resettable: true, description: "initial effort in millions" },
    Option { index: 101, name: "factorsize", def: 5, lo: 2, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "clause size limit" },
    Option { index: 102, name: "factorthresh", def: 7, lo: 0, hi: 100, optimizable: 1, preprocessing: false, resettable: true, description: "delay if ticks smaller thresh*clauses" },
    Option { index: 103, name: "factorunbump", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "extension variable with lowest importance [1: as in kissat]" },
    Option { index: 104, name: "fastelim", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "fast BVE during preprocessing" },
    Option { index: 105, name: "fastelimbound", def: 8, lo: 1, hi: 1000, optimizable: 1, preprocessing: false, resettable: true, description: "fast BVE bound during preprocessing" },
    Option { index: 106, name: "fastelimclslim", def: 100, lo: 2, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "fast BVE resolvent size limit" },
    Option { index: 107, name: "fastelimocclim", def: 100, lo: 1, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "fast BVE occurence limit during preprocessing" },
    Option { index: 108, name: "fastelimrounds", def: 4, lo: 1, hi: 512, optimizable: 1, preprocessing: false, resettable: true, description: "number of fastelim rounds" },
    Option { index: 109, name: "flush", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "flush redundant clauses" },
    Option { index: 110, name: "flushfactor", def: 3, lo: 1, hi: 1000, optimizable: 0, preprocessing: false, resettable: true, description: "interval increase" },
    Option { index: 111, name: "flushint", def: 100000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "initial limit" },
    Option { index: 112, name: "forcephase", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "always use initial phase" },
    Option { index: 113, name: "frat", def: 0, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "1=frat(lrat), 2=frat(drat)" },
    Option { index: 114, name: "idrup", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "incremental proof format" },
    Option { index: 115, name: "ilb", def: 0, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "ILB (incremental lazy backtrack) (0: no, 1: assumptions only, 2: everything)" },
    Option { index: 116, name: "incdecay", def: 1, lo: 0, hi: 4, optimizable: 0, preprocessing: false, resettable: true, description: "decay clauses when doing incremental clauses" },
    Option { index: 117, name: "incdecayint", def: 1000000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "decay interval when doing incremental clauses" },
    Option { index: 118, name: "inprobeint", def: 100, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "inprobing interval" },
    Option { index: 119, name: "inprobing", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "enable probe inprocessing" },
    Option { index: 120, name: "inprocessing", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "enable general inprocessing" },
    Option { index: 121, name: "instantiate", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "variable instantiation" },
    Option { index: 122, name: "instantiateclslim", def: 3, lo: 2, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "minimum clause size" },
    Option { index: 123, name: "instantiateocclim", def: 1, lo: 1, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "maximum occurrence limit" },
    Option { index: 124, name: "instantiateonce", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "instantiate each clause once" },
    Option { index: 125, name: "lidrup", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "linear incremental proof format" },
    Option { index: 126, name: "lrat", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "use LRAT proof format" },
    Option { index: 127, name: "lucky", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "lucky phases" },
    Option { index: 128, name: "luckyassumptions", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "lucky phases with assumptions" },
    Option { index: 129, name: "luckyearly", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "lucky phases before preprocessing" },
    Option { index: 130, name: "luckylate", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "lucky phases after preprocessing" },
    Option { index: 131, name: "minimize", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "minimize learned clauses" },
    Option { index: 132, name: "minimizedepth", def: 1000, lo: 0, hi: 1000, optimizable: 0, preprocessing: false, resettable: true, description: "minimization depth" },
    Option { index: 133, name: "minimizeticks", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "increment ticks in minimization" },
    Option { index: 134, name: "otfs", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "on-the-fly self subsumption" },
    Option { index: 135, name: "phase", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "initial phase" },
    Option { index: 136, name: "preprocessinit", def: 2000000, lo: 0, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "initial preprocessing base limit" },
    Option { index: 137, name: "preprocesslight", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "lightweight preprocessing" },
    Option { index: 138, name: "probe", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "failed literal probing" },
    Option { index: 139, name: "probeeffort", def: 8, lo: 1, hi: 100000, optimizable: 1, preprocessing: false, resettable: true, description: "relative efficiency per mille" },
    Option { index: 140, name: "probehbr", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "learn hyper binary clauses" },
    Option { index: 141, name: "probethresh", def: 0, lo: 0, hi: 100, optimizable: 1, preprocessing: false, resettable: true, description: "delay if ticks smaller thresh*clauses" },
    Option { index: 142, name: "profile", def: 2, lo: 0, hi: 4, optimizable: 0, preprocessing: false, resettable: false, description: "profiling level" },
    Option { index: 143, name: "quiet", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: false, description: "disable all messages" },
    Option { index: 144, name: "radixsortlim", def: 32, lo: 0, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "radix sort limit" },
    Option { index: 145, name: "randec", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "random decisions" },
    Option { index: 146, name: "randecfocused", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "random decisions in focused mode" },
    Option { index: 147, name: "randecinit", def: 1000, lo: 2, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "inital random decision interval" },
    Option { index: 148, name: "randecint", def: 500, lo: 0, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "random conflict length" },
    Option { index: 149, name: "randeclength", def: 10, lo: 1, hi: 1000000000, optimizable: 0, preprocessing: false, resettable: true, description: "length random decisions phases" },
    Option { index: 150, name: "randecstable", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "random decisions in stable mode" },
    Option { index: 151, name: "realtime", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: false, description: "real instead of process time" },
    Option { index: 152, name: "recomputetier", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "recompute tiers" },
    Option { index: 153, name: "reduce", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "reduce useless clauses" },
    Option { index: 154, name: "reduceinit", def: 300, lo: 1, hi: 1000000, optimizable: 0, preprocessing: false, resettable: true, description: "initial interval" },
    Option { index: 155, name: "reduceint", def: 25, lo: 2, hi: 1000000, optimizable: 0, preprocessing: false, resettable: true, description: "reduce interval" },
    Option { index: 156, name: "reduceopt", def: 1, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "0=prct,1=sqrt,2=max" },
    Option { index: 157, name: "reducetarget", def: 75, lo: 10, hi: 100, optimizable: 0, preprocessing: false, resettable: true, description: "reduce fraction in percent" },
    Option { index: 158, name: "reducetier1glue", def: 2, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "glue of kept learned clauses" },
    Option { index: 159, name: "reducetier2glue", def: 6, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "glue of tier two clauses" },
    Option { index: 160, name: "reluctant", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "stable reluctant doubling restarts" },
    Option { index: 161, name: "reluctantint", def: 1024, lo: 0, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "reluctant doubling period" },
    Option { index: 162, name: "reluctantmax", def: 1048576, lo: 0, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "maximum reluctant doubling period" },
    Option { index: 163, name: "rephase", def: 1, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "enable resetting phase (0=no,1=always,2=stable-only)" },
    Option { index: 164, name: "rephaseint", def: 1000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "rephase interval" },
    Option { index: 165, name: "report", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "enable reporting" },
    Option { index: 166, name: "reportall", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "report even if not successful" },
    Option { index: 167, name: "reportsolve", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "use solving not process time" },
    Option { index: 168, name: "restart", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "enable restarts" },
    Option { index: 169, name: "restartint", def: 2, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "restart interval" },
    Option { index: 170, name: "restartmarginfocused", def: 10, lo: 0, hi: 25, optimizable: 0, preprocessing: false, resettable: true, description: "focused slow fast margin in percent" },
    Option { index: 171, name: "restartmarginstable", def: 25, lo: 0, hi: 25, optimizable: 0, preprocessing: false, resettable: true, description: "stable slow fast margin in percent" },
    Option { index: 172, name: "restartreusetrail", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "enable trail reuse" },
    Option { index: 173, name: "restoreall", def: 0, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "restore all clauses (2=really)" },
    Option { index: 174, name: "restoreflush", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "remove satisfied clauses" },
    Option { index: 175, name: "reverse", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "reverse variable ordering" },
    Option { index: 176, name: "score", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "use EVSIDS scores" },
    Option { index: 177, name: "scorefactor", def: 950, lo: 500, hi: 1000, optimizable: 0, preprocessing: false, resettable: true, description: "score factor per mille" },
    Option { index: 178, name: "seed", def: 0, lo: 0, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "random seed" },
    Option { index: 179, name: "shrink", def: 3, lo: 0, hi: 3, optimizable: 0, preprocessing: false, resettable: true, description: "shrink conflict clause (1=binary-only,2=minimize-on-pulling,3=full)" },
    Option { index: 180, name: "shrinkreap", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "use a reap for shrinking" },
    Option { index: 181, name: "shuffle", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "shuffle variables" },
    Option { index: 182, name: "shufflequeue", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "shuffle variable queue" },
    Option { index: 183, name: "shufflerandom", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "not reverse but random" },
    Option { index: 184, name: "shufflescores", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "shuffle variable scores" },
    Option { index: 185, name: "stabilize", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "enable stabilizing phases" },
    Option { index: 186, name: "stabilizeinit", def: 1000, lo: 1, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "stabilizing interval" },
    Option { index: 187, name: "stabilizeonly", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "only stabilizing phases" },
    Option { index: 188, name: "stats", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "print all statistics at the end of the run" },
    Option { index: 189, name: "stubbornIOfocused", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "force phases to I/O in focused mode every once in a while (requires rephase==2)" },
    Option { index: 190, name: "subsume", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "enable clause subsumption" },
    Option { index: 191, name: "subsumebinlim", def: 10000, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "watch list length limit" },
    Option { index: 192, name: "subsumeclslim", def: 100, lo: 0, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "clause length limit" },
    Option { index: 193, name: "subsumeeffort", def: 1000, lo: 1, hi: 100000, optimizable: 1, preprocessing: false, resettable: true, description: "relative efficiency per mille" },
    Option { index: 194, name: "subsumelimited", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "limit subsumption checks" },
    Option { index: 195, name: "subsumemaxeff", def: 100000000, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum subsuming efficiency" },
    Option { index: 196, name: "subsumemineff", def: 0, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "minimum subsuming efficiency" },
    Option { index: 197, name: "subsumeocclim", def: 100, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "watch list length limit" },
    Option { index: 198, name: "subsumestr", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "subsume strengthen" },
    Option { index: 199, name: "sweep", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "enable SAT sweeping" },
    Option { index: 200, name: "sweepclauses", def: 1024, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "environment clauses" },
    Option { index: 201, name: "sweepcomplete", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "run SAT sweeping to completion" },
    Option { index: 202, name: "sweepcountbinary", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "count binaries to environment" },
    Option { index: 203, name: "sweepdepth", def: 2, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "environment depth" },
    Option { index: 204, name: "sweepeffort", def: 100, lo: 0, hi: 10000, optimizable: 0, preprocessing: false, resettable: true, description: "relative effort in ticks per mille" },
    Option { index: 205, name: "sweepfliprounds", def: 1, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "flipping rounds" },
    Option { index: 206, name: "sweepmaxclauses", def: 300000, lo: 2, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum environment clauses" },
    Option { index: 207, name: "sweepmaxdepth", def: 3, lo: 1, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum environment depth" },
    Option { index: 208, name: "sweepmaxvars", def: 8192, lo: 2, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum environment variables" },
    Option { index: 209, name: "sweeprand", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "randomize sweeping environment" },
    Option { index: 210, name: "sweepthresh", def: 5, lo: 0, hi: 100, optimizable: 1, preprocessing: false, resettable: true, description: "delay if ticks smaller thresh*clauses" },
    Option { index: 211, name: "sweepvars", def: 256, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "environment variables" },
    Option { index: 212, name: "target", def: 1, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "target phases (1=stable only)" },
    Option { index: 213, name: "terminateint", def: 10, lo: 0, hi: 10000, optimizable: 0, preprocessing: false, resettable: true, description: "termination check interval" },
    Option { index: 214, name: "ternary", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "hyper ternary resolution" },
    Option { index: 215, name: "ternaryeffort", def: 8, lo: 1, hi: 100000, optimizable: 1, preprocessing: false, resettable: true, description: "relative efficiency per mille" },
    Option { index: 216, name: "ternarymaxadd", def: 1000, lo: 0, hi: 10000, optimizable: 1, preprocessing: false, resettable: true, description: "max clauses added in percent" },
    Option { index: 217, name: "ternaryocclim", def: 100, lo: 1, hi: 2000000000, optimizable: 2, preprocessing: false, resettable: true, description: "ternary occurrence limit" },
    Option { index: 218, name: "ternaryrounds", def: 2, lo: 1, hi: 16, optimizable: 1, preprocessing: false, resettable: true, description: "maximum ternary rounds" },
    Option { index: 219, name: "ternarythresh", def: 6, lo: 0, hi: 100, optimizable: 1, preprocessing: false, resettable: true, description: "delay if ticks smaller thresh*clauses" },
    Option { index: 220, name: "tier1limit", def: 50, lo: 0, hi: 100, optimizable: 0, preprocessing: false, resettable: true, description: "limit of tier1 usage in percentage" },
    Option { index: 221, name: "tier1minglue", def: 0, lo: 0, hi: 100, optimizable: 0, preprocessing: false, resettable: true, description: "lowest tier1 limit" },
    Option { index: 222, name: "tier2limit", def: 90, lo: 0, hi: 100, optimizable: 0, preprocessing: false, resettable: true, description: "limit of tier2 usage in percentage" },
    Option { index: 223, name: "tier2minglue", def: 0, lo: 0, hi: 100, optimizable: 0, preprocessing: false, resettable: true, description: "lowest tier2 limit" },
    Option { index: 224, name: "transred", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "transitive reduction of BIG" },
    Option { index: 225, name: "transredeffort", def: 100, lo: 1, hi: 100000, optimizable: 1, preprocessing: false, resettable: true, description: "relative efficiency per mille" },
    Option { index: 226, name: "transredmaxeff", def: 100000000, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum efficiency" },
    Option { index: 227, name: "transredmineff", def: 0, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "minimum efficiency" },
    Option { index: 228, name: "verbose", def: 0, lo: 0, hi: 3, optimizable: 0, preprocessing: false, resettable: false, description: "more verbose messages" },
    Option { index: 229, name: "veripb", def: 0, lo: 0, hi: 4, optimizable: 0, preprocessing: false, resettable: true, description: "odd=check-deletions, >2 drat" },
    Option { index: 230, name: "vivify", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "vivification" },
    Option { index: 231, name: "vivifycalctier", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "recalculate tier limits" },
    Option { index: 232, name: "vivifydemote", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: true, resettable: true, description: "demote irredundant or delete directly" },
    Option { index: 233, name: "vivifyeffort", def: 50, lo: 0, hi: 100000, optimizable: 1, preprocessing: false, resettable: true, description: "overall efficiency per mille" },
    Option { index: 234, name: "vivifyflush", def: 1, lo: 0, hi: 1, optimizable: 1, preprocessing: false, resettable: true, description: "flush subsumed before vivification rounds" },
    Option { index: 235, name: "vivifyinst", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "instantiate last literal when vivify" },
    Option { index: 236, name: "vivifyirred", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "vivification of irredundant clauses" },
    Option { index: 237, name: "vivifyirredeff", def: 3, lo: 1, hi: 100, optimizable: 1, preprocessing: false, resettable: true, description: "irredundant efficiency per mille" },
    Option { index: 238, name: "vivifyonce", def: 0, lo: 0, hi: 2, optimizable: 0, preprocessing: false, resettable: true, description: "vivify once: 1=red, 2=red+irr" },
    Option { index: 239, name: "vivifyretry", def: 0, lo: 0, hi: 5, optimizable: 0, preprocessing: false, resettable: true, description: "re-vivify clause if vivify was successful" },
    Option { index: 240, name: "vivifyschedmax", def: 5000, lo: 10, hi: 2000000000, optimizable: 0, preprocessing: false, resettable: true, description: "maximum schedule size" },
    Option { index: 241, name: "vivifythresh", def: 20, lo: 0, hi: 100, optimizable: 1, preprocessing: false, resettable: true, description: "delay if ticks smaller thresh*clauses" },
    Option { index: 242, name: "vivifytier1", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "vivification tier1" },
    Option { index: 243, name: "vivifytier1eff", def: 4, lo: 0, hi: 100, optimizable: 1, preprocessing: false, resettable: true, description: "relative tier1 effort" },
    Option { index: 244, name: "vivifytier2", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "vivification tier2" },
    Option { index: 245, name: "vivifytier2eff", def: 2, lo: 1, hi: 100, optimizable: 1, preprocessing: false, resettable: true, description: "relative tier2 effort" },
    Option { index: 246, name: "vivifytier3", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "vivification tier3" },
    Option { index: 247, name: "vivifytier3eff", def: 1, lo: 1, hi: 100, optimizable: 1, preprocessing: false, resettable: true, description: "relative tier3 effort" },
    Option { index: 248, name: "walk", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "enable random walks" },
    Option { index: 249, name: "walkeffort", def: 80, lo: 1, hi: 100000, optimizable: 1, preprocessing: false, resettable: true, description: "relative efficiency per mille" },
    Option { index: 250, name: "walkfullocc", def: 0, lo: 0, hi: 1, optimizable: 1, preprocessing: false, resettable: true, description: "use Kissat's full occurrences instead of the single watched" },
    Option { index: 251, name: "walkmaxeff", def: 10000000, lo: 0, hi: 2000000000, optimizable: 1, preprocessing: false, resettable: true, description: "maximum efficiency (in 1e3 ticks)" },
    Option { index: 252, name: "walkmineff", def: 0, lo: 0, hi: 10000000, optimizable: 1, preprocessing: false, resettable: true, description: "minimum efficiency" },
    Option { index: 253, name: "walknonstable", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "walk in non-stabilizing phase" },
    Option { index: 254, name: "walkredundant", def: 0, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "walk redundant clauses too" },
    Option { index: 255, name: "warmup", def: 1, lo: 0, hi: 1, optimizable: 0, preprocessing: false, resettable: true, description: "warmup before walk using propagation" },
];

#[derive(Default)]
pub struct Options {
    pub internal: *mut Internal,
    pub arena: i32,
    pub arenacompact: i32,
    pub arenasort: i32,
    pub arenatype: i32,
    pub backbone: i32,
    pub backboneeffort: i32,
    pub backbonemaxrounds: i32,
    pub backbonerounds: i32,
    pub backbonethresh: i32,
    pub binary: i32,
    pub block: i32,
    pub blockmaxclslim: i32,
    pub blockminclslim: i32,
    pub blockocclim: i32,
    pub bump: i32,
    pub bumpreason: i32,
    pub bumpreasondepth: i32,
    pub bumpreasonlimit: i32,
    pub bumpreasonrate: i32,
    pub check: i32,
    pub checkassumptions: i32,
    pub checkconstraint: i32,
    pub checkfailed: i32,
    pub checkfrozen: i32,
    pub checkproof: i32,
    pub checkwitness: i32,
    pub chrono: i32,
    pub chronoalways: i32,
    pub chronolevelim: i32,
    pub chronoreusetrail: i32,
    pub compact: i32,
    pub compactint: i32,
    pub compactlim: i32,
    pub compactmin: i32,
    pub condition: i32,
    pub conditioneffort: i32,
    pub conditionint: i32,
    pub conditionmaxeff: i32,
    pub conditionmaxrat: i32,
    pub conditionmineff: i32,
    pub congruence: i32,
    pub congruenceand: i32,
    pub congruenceandarity: i32,
    pub congruencebinaries: i32,
    pub congruenceite: i32,
    pub congruencexor: i32,
    pub congruencexorarity: i32,
    pub congruencexorcounts: i32,
    pub cover: i32,
    pub covereffort: i32,
    pub covermaxclslim: i32,
    pub covermaxeff: i32,
    pub coverminclslim: i32,
    pub covermineff: i32,
    pub decompose: i32,
    pub decomposerounds: i32,
    pub deduplicate: i32,
    pub deduplicateallinit: i32,
    pub eagersubsume: i32,
    pub eagersubsumelim: i32,
    pub elevate: i32,
    pub elim: i32,
    pub elimands: i32,
    pub elimbackward: i32,
    pub elimboundmax: i32,
    pub elimboundmin: i32,
    pub elimclslim: i32,
    pub elimdef: i32,
    pub elimdefcores: i32,
    pub elimdefticks: i32,
    pub elimeffort: i32,
    pub elimequivs: i32,
    pub elimint: i32,
    pub elimites: i32,
    pub elimlimited: i32,
    pub elimmaxeff: i32,
    pub elimmineff: i32,
    pub elimocclim: i32,
    pub elimprod: i32,
    pub elimrounds: i32,
    pub elimsubst: i32,
    pub elimsum: i32,
    pub elimxorlim: i32,
    pub elimxors: i32,
    pub emadecisions: i32,
    pub emagluefast: i32,
    pub emaglueslow: i32,
    pub emajump: i32,
    pub emalevel: i32,
    pub emasize: i32,
    pub ematrailfast: i32,
    pub ematrailslow: i32,
    pub exteagerreasons: i32,
    pub exteagerrecalc: i32,
    pub exttracecalls: i32,
    pub factor: i32,
    pub factorcandrounds: i32,
    pub factorcheck: i32,
    pub factordelay: i32,
    pub factoreffort: i32,
    pub factoriniticks: i32,
    pub factorsize: i32,
    pub factorthresh: i32,
    pub factorunbump: i32,
    pub fastelim: i32,
    pub fastelimbound: i32,
    pub fastelimclslim: i32,
    pub fastelimocclim: i32,
    pub fastelimrounds: i32,
    pub flush: i32,
    pub flushfactor: i32,
    pub flushint: i32,
    pub forcephase: i32,
    pub frat: i32,
    pub idrup: i32,
    pub ilb: i32,
    pub incdecay: i32,
    pub incdecayint: i32,
    pub inprobeint: i32,
    pub inprobing: i32,
    pub inprocessing: i32,
    pub instantiate: i32,
    pub instantiateclslim: i32,
    pub instantiateocclim: i32,
    pub instantiateonce: i32,
    pub lidrup: i32,
    pub lrat: i32,
    pub lucky: i32,
    pub luckyassumptions: i32,
    pub luckyearly: i32,
    pub luckylate: i32,
    pub minimize: i32,
    pub minimizedepth: i32,
    pub minimizeticks: i32,
    pub otfs: i32,
    pub phase: i32,
    pub preprocessinit: i32,
    pub preprocesslight: i32,
    pub probe: i32,
    pub probeeffort: i32,
    pub probehbr: i32,
    pub probethresh: i32,
    pub profile: i32,
    pub quiet: i32,
    pub radixsortlim: i32,
    pub randec: i32,
    pub randecfocused: i32,
    pub randecinit: i32,
    pub randecint: i32,
    pub randeclength: i32,
    pub randecstable: i32,
    pub realtime: i32,
    pub recomputetier: i32,
    pub reduce: i32,
    pub reduceinit: i32,
    pub reduceint: i32,
    pub reduceopt: i32,
    pub reducetarget: i32,
    pub reducetier1glue: i32,
    pub reducetier2glue: i32,
    pub reluctant: i32,
    pub reluctantint: i32,
    pub reluctantmax: i32,
    pub rephase: i32,
    pub rephaseint: i32,
    pub report: i32,
    pub reportall: i32,
    pub reportsolve: i32,
    pub restart: i32,
    pub restartint: i32,
    pub restartmarginfocused: i32,
    pub restartmarginstable: i32,
    pub restartreusetrail: i32,
    pub restoreall: i32,
    pub restoreflush: i32,
    pub reverse: i32,
    pub score: i32,
    pub scorefactor: i32,
    pub seed: i32,
    pub shrink: i32,
    pub shrinkreap: i32,
    pub shuffle: i32,
    pub shufflequeue: i32,
    pub shufflerandom: i32,
    pub shufflescores: i32,
    pub stabilize: i32,
    pub stabilizeinit: i32,
    pub stabilizeonly: i32,
    pub stats: i32,
    pub stubbornIOfocused: i32,
    pub subsume: i32,
    pub subsumebinlim: i32,
    pub subsumeclslim: i32,
    pub subsumeeffort: i32,
    pub subsumelimited: i32,
    pub subsumemaxeff: i32,
    pub subsumemineff: i32,
    pub subsumeocclim: i32,
    pub subsumestr: i32,
    pub sweep: i32,
    pub sweepclauses: i32,
    pub sweepcomplete: i32,
    pub sweepcountbinary: i32,
    pub sweepdepth: i32,
    pub sweepeffort: i32,
    pub sweepfliprounds: i32,
    pub sweepmaxclauses: i32,
    pub sweepmaxdepth: i32,
    pub sweepmaxvars: i32,
    pub sweeprand: i32,
    pub sweepthresh: i32,
    pub sweepvars: i32,
    pub target: i32,
    pub terminateint: i32,
    pub ternary: i32,
    pub ternaryeffort: i32,
    pub ternarymaxadd: i32,
    pub ternaryocclim: i32,
    pub ternaryrounds: i32,
    pub ternarythresh: i32,
    pub tier1limit: i32,
    pub tier1minglue: i32,
    pub tier2limit: i32,
    pub tier2minglue: i32,
    pub transred: i32,
    pub transredeffort: i32,
    pub transredmaxeff: i32,
    pub transredmineff: i32,
    pub verbose: i32,
    pub veripb: i32,
    pub vivify: i32,
    pub vivifycalctier: i32,
    pub vivifydemote: i32,
    pub vivifyeffort: i32,
    pub vivifyflush: i32,
    pub vivifyinst: i32,
    pub vivifyirred: i32,
    pub vivifyirredeff: i32,
    pub vivifyonce: i32,
    pub vivifyretry: i32,
    pub vivifyschedmax: i32,
    pub vivifythresh: i32,
    pub vivifytier1: i32,
    pub vivifytier1eff: i32,
    pub vivifytier2: i32,
    pub vivifytier2eff: i32,
    pub vivifytier3: i32,
    pub vivifytier3eff: i32,
    pub walk: i32,
    pub walkeffort: i32,
    pub walkfullocc: i32,
    pub walkmaxeff: i32,
    pub walkmineff: i32,
    pub walknonstable: i32,
    pub walkredundant: i32,
    pub warmup: i32,
}

impl Options {
    pub fn new(internal: *mut Internal) -> Self {
        let mut o = Self::default();
        o.internal = internal;
        o.arena = 1;
        o.arenacompact = 1;
        o.arenasort = 1;
        o.arenatype = 3;
        o.backbone = 1;
        o.backboneeffort = 20;
        o.backbonemaxrounds = 1000;
        o.backbonerounds = 100;
        o.backbonethresh = 5;
        o.binary = 1;
        o.block = 0;
        o.blockmaxclslim = 100000;
        o.blockminclslim = 2;
        o.blockocclim = 100;
        o.bump = 1;
        o.bumpreason = 1;
        o.bumpreasondepth = 1;
        o.bumpreasonlimit = 10;
        o.bumpreasonrate = 100;
        o.check = 0;
        o.checkassumptions = 1;
        o.checkconstraint = 1;
        o.checkfailed = 1;
        o.checkfrozen = 0;
        o.checkproof = 3;
        o.checkwitness = 1;
        o.chrono = 1;
        o.chronoalways = 0;
        o.chronolevelim = 100;
        o.chronoreusetrail = 1;
        o.compact = 1;
        o.compactint = 2000;
        o.compactlim = 100;
        o.compactmin = 100;
        o.condition = 0;
        o.conditioneffort = 100;
        o.conditionint = 10000;
        o.conditionmaxeff = 10000000;
        o.conditionmaxrat = 100;
        o.conditionmineff = 0;
        o.congruence = 1;
        o.congruenceand = 1;
        o.congruenceandarity = 1000000;
        o.congruencebinaries = 1;
        o.congruenceite = 1;
        o.congruencexor = 1;
        o.congruencexorarity = 4;
        o.congruencexorcounts = 1;
        o.cover = 0;
        o.covereffort = 4;
        o.covermaxclslim = 100000;
        o.covermaxeff = 100000000;
        o.coverminclslim = 2;
        o.covermineff = 0;
        o.decompose = 1;
        o.decomposerounds = 2;
        o.deduplicate = 1;
        o.deduplicateallinit = 0;
        o.eagersubsume = 1;
        o.eagersubsumelim = 20;
        o.elevate = 2;
        o.elim = 1;
        o.elimands = 1;
        o.elimbackward = 1;
        o.elimboundmax = 16;
        o.elimboundmin = 0;
        o.elimclslim = 100;
        o.elimdef = 0;
        o.elimdefcores = 1;
        o.elimdefticks = 200000;
        o.elimeffort = 1000;
        o.elimequivs = 1;
        o.elimint = 2000;
        o.elimites = 1;
        o.elimlimited = 1;
        o.elimmaxeff = 2000000000;
        o.elimmineff = 10000000;
        o.elimocclim = 100;
        o.elimprod = 1;
        o.elimrounds = 2;
        o.elimsubst = 1;
        o.elimsum = 1;
        o.elimxorlim = 5;
        o.elimxors = 1;
        o.emadecisions = 100000;
        o.emagluefast = 33;
        o.emaglueslow = 100000;
        o.emajump = 100000;
        o.emalevel = 100000;
        o.emasize = 100000;
        o.ematrailfast = 100;
        o.ematrailslow = 100000;
        o.exteagerreasons = 0;
        o.exteagerrecalc = 1;
        o.exttracecalls = 0;
        o.factor = 0;
        o.factorcandrounds = 2;
        o.factorcheck = 1;
        o.factordelay = 4;
        o.factoreffort = 50;
        o.factoriniticks = 300;
        o.factorsize = 5;
        o.factorthresh = 7;
        o.factorunbump = 1;
        o.fastelim = 1;
        o.fastelimbound = 8;
        o.fastelimclslim = 100;
        o.fastelimocclim = 100;
        o.fastelimrounds = 4;
        o.flush = 0;
        o.flushfactor = 3;
        o.flushint = 100000;
        o.forcephase = 0;
        o.frat = 0;
        o.idrup = 0;
        o.ilb = 0;
        o.incdecay = 1;
        o.incdecayint = 1000000;
        o.inprobeint = 100;
        o.inprobing = 1;
        o.inprocessing = 1;
        o.instantiate = 0;
        o.instantiateclslim = 3;
        o.instantiateocclim = 1;
        o.instantiateonce = 1;
        o.lidrup = 0;
        o.lrat = 0;
        o.lucky = 1;
        o.luckyassumptions = 1;
        o.luckyearly = 1;
        o.luckylate = 1;
        o.minimize = 1;
        o.minimizedepth = 1000;
        o.minimizeticks = 1;
        o.otfs = 1;
        o.phase = 1;
        o.preprocessinit = 2000000;
        o.preprocesslight = 0;
        o.probe = 1;
        o.probeeffort = 8;
        o.probehbr = 1;
        o.probethresh = 0;
        o.profile = 2;
        o.quiet = 0;
        o.radixsortlim = 32;
        o.randec = 0;
        o.randecfocused = 1;
        o.randecinit = 1000;
        o.randecint = 500;
        o.randeclength = 10;
        o.randecstable = 0;
        o.realtime = 0;
        o.recomputetier = 1;
        o.reduce = 1;
        o.reduceinit = 300;
        o.reduceint = 25;
        o.reduceopt = 1;
        o.reducetarget = 75;
        o.reducetier1glue = 2;
        o.reducetier2glue = 6;
        o.reluctant = 1;
        o.reluctantint = 1024;
        o.reluctantmax = 1048576;
        o.rephase = 1;
        o.rephaseint = 1000;
        o.report = 0;
        o.reportall = 0;
        o.reportsolve = 0;
        o.restart = 1;
        o.restartint = 2;
        o.restartmarginfocused = 10;
        o.restartmarginstable = 25;
        o.restartreusetrail = 1;
        o.restoreall = 0;
        o.restoreflush = 0;
        o.reverse = 0;
        o.score = 1;
        o.scorefactor = 950;
        o.seed = 0;
        o.shrink = 3;
        o.shrinkreap = 1;
        o.shuffle = 0;
        o.shufflequeue = 1;
        o.shufflerandom = 0;
        o.shufflescores = 1;
        o.stabilize = 1;
        o.stabilizeinit = 1000;
        o.stabilizeonly = 0;
        o.stats = 0;
        o.stubbornIOfocused = 0;
        o.subsume = 1;
        o.subsumebinlim = 10000;
        o.subsumeclslim = 100;
        o.subsumeeffort = 1000;
        o.subsumelimited = 1;
        o.subsumemaxeff = 100000000;
        o.subsumemineff = 0;
        o.subsumeocclim = 100;
        o.subsumestr = 1;
        o.sweep = 1;
        o.sweepclauses = 1024;
        o.sweepcomplete = 0;
        o.sweepcountbinary = 1;
        o.sweepdepth = 2;
        o.sweepeffort = 100;
        o.sweepfliprounds = 1;
        o.sweepmaxclauses = 300000;
        o.sweepmaxdepth = 3;
        o.sweepmaxvars = 8192;
        o.sweeprand = 0;
        o.sweepthresh = 5;
        o.sweepvars = 256;
        o.target = 1;
        o.terminateint = 10;
        o.ternary = 1;
        o.ternaryeffort = 8;
        o.ternarymaxadd = 1000;
        o.ternaryocclim = 100;
        o.ternaryrounds = 2;
        o.ternarythresh = 6;
        o.tier1limit = 50;
        o.tier1minglue = 0;
        o.tier2limit = 90;
        o.tier2minglue = 0;
        o.transred = 1;
        o.transredeffort = 100;
        o.transredmaxeff = 100000000;
        o.transredmineff = 0;
        o.verbose = 0;
        o.veripb = 0;
        o.vivify = 1;
        o.vivifycalctier = 0;
        o.vivifydemote = 0;
        o.vivifyeffort = 50;
        o.vivifyflush = 1;
        o.vivifyinst = 1;
        o.vivifyirred = 1;
        o.vivifyirredeff = 3;
        o.vivifyonce = 0;
        o.vivifyretry = 0;
        o.vivifyschedmax = 5000;
        o.vivifythresh = 20;
        o.vivifytier1 = 1;
        o.vivifytier1eff = 4;
        o.vivifytier2 = 1;
        o.vivifytier2eff = 2;
        o.vivifytier3 = 1;
        o.vivifytier3eff = 1;
        o.walk = 1;
        o.walkeffort = 80;
        o.walkfullocc = 0;
        o.walkmaxeff = 10000000;
        o.walkmineff = 0;
        o.walknonstable = 1;
        o.walkredundant = 0;
        o.warmup = 1;
        o
    }

    pub fn has(name: &str) -> std::option::Option<&'static Option> {
        TABLE.iter().find(|o| o.name == name)
    }

    pub fn val(&mut self, idx: usize) -> &mut i32 {
        match idx {
            0 => &mut self.arena,
            1 => &mut self.arenacompact,
            2 => &mut self.arenasort,
            3 => &mut self.arenatype,
            4 => &mut self.backbone,
            5 => &mut self.backboneeffort,
            6 => &mut self.backbonemaxrounds,
            7 => &mut self.backbonerounds,
            8 => &mut self.backbonethresh,
            9 => &mut self.binary,
            10 => &mut self.block,
            11 => &mut self.blockmaxclslim,
            12 => &mut self.blockminclslim,
            13 => &mut self.blockocclim,
            14 => &mut self.bump,
            15 => &mut self.bumpreason,
            16 => &mut self.bumpreasondepth,
            17 => &mut self.bumpreasonlimit,
            18 => &mut self.bumpreasonrate,
            19 => &mut self.check,
            20 => &mut self.checkassumptions,
            21 => &mut self.checkconstraint,
            22 => &mut self.checkfailed,
            23 => &mut self.checkfrozen,
            24 => &mut self.checkproof,
            25 => &mut self.checkwitness,
            26 => &mut self.chrono,
            27 => &mut self.chronoalways,
            28 => &mut self.chronolevelim,
            29 => &mut self.chronoreusetrail,
            30 => &mut self.compact,
            31 => &mut self.compactint,
            32 => &mut self.compactlim,
            33 => &mut self.compactmin,
            34 => &mut self.condition,
            35 => &mut self.conditioneffort,
            36 => &mut self.conditionint,
            37 => &mut self.conditionmaxeff,
            38 => &mut self.conditionmaxrat,
            39 => &mut self.conditionmineff,
            40 => &mut self.congruence,
            41 => &mut self.congruenceand,
            42 => &mut self.congruenceandarity,
            43 => &mut self.congruencebinaries,
            44 => &mut self.congruenceite,
            45 => &mut self.congruencexor,
            46 => &mut self.congruencexorarity,
            47 => &mut self.congruencexorcounts,
            48 => &mut self.cover,
            49 => &mut self.covereffort,
            50 => &mut self.covermaxclslim,
            51 => &mut self.covermaxeff,
            52 => &mut self.coverminclslim,
            53 => &mut self.covermineff,
            54 => &mut self.decompose,
            55 => &mut self.decomposerounds,
            56 => &mut self.deduplicate,
            57 => &mut self.deduplicateallinit,
            58 => &mut self.eagersubsume,
            59 => &mut self.eagersubsumelim,
            60 => &mut self.elevate,
            61 => &mut self.elim,
            62 => &mut self.elimands,
            63 => &mut self.elimbackward,
            64 => &mut self.elimboundmax,
            65 => &mut self.elimboundmin,
            66 => &mut self.elimclslim,
            67 => &mut self.elimdef,
            68 => &mut self.elimdefcores,
            69 => &mut self.elimdefticks,
            70 => &mut self.elimeffort,
            71 => &mut self.elimequivs,
            72 => &mut self.elimint,
            73 => &mut self.elimites,
            74 => &mut self.elimlimited,
            75 => &mut self.elimmaxeff,
            76 => &mut self.elimmineff,
            77 => &mut self.elimocclim,
            78 => &mut self.elimprod,
            79 => &mut self.elimrounds,
            80 => &mut self.elimsubst,
            81 => &mut self.elimsum,
            82 => &mut self.elimxorlim,
            83 => &mut self.elimxors,
            84 => &mut self.emadecisions,
            85 => &mut self.emagluefast,
            86 => &mut self.emaglueslow,
            87 => &mut self.emajump,
            88 => &mut self.emalevel,
            89 => &mut self.emasize,
            90 => &mut self.ematrailfast,
            91 => &mut self.ematrailslow,
            92 => &mut self.exteagerreasons,
            93 => &mut self.exteagerrecalc,
            94 => &mut self.exttracecalls,
            95 => &mut self.factor,
            96 => &mut self.factorcandrounds,
            97 => &mut self.factorcheck,
            98 => &mut self.factordelay,
            99 => &mut self.factoreffort,
            100 => &mut self.factoriniticks,
            101 => &mut self.factorsize,
            102 => &mut self.factorthresh,
            103 => &mut self.factorunbump,
            104 => &mut self.fastelim,
            105 => &mut self.fastelimbound,
            106 => &mut self.fastelimclslim,
            107 => &mut self.fastelimocclim,
            108 => &mut self.fastelimrounds,
            109 => &mut self.flush,
            110 => &mut self.flushfactor,
            111 => &mut self.flushint,
            112 => &mut self.forcephase,
            113 => &mut self.frat,
            114 => &mut self.idrup,
            115 => &mut self.ilb,
            116 => &mut self.incdecay,
            117 => &mut self.incdecayint,
            118 => &mut self.inprobeint,
            119 => &mut self.inprobing,
            120 => &mut self.inprocessing,
            121 => &mut self.instantiate,
            122 => &mut self.instantiateclslim,
            123 => &mut self.instantiateocclim,
            124 => &mut self.instantiateonce,
            125 => &mut self.lidrup,
            126 => &mut self.lrat,
            127 => &mut self.lucky,
            128 => &mut self.luckyassumptions,
            129 => &mut self.luckyearly,
            130 => &mut self.luckylate,
            131 => &mut self.minimize,
            132 => &mut self.minimizedepth,
            133 => &mut self.minimizeticks,
            134 => &mut self.otfs,
            135 => &mut self.phase,
            136 => &mut self.preprocessinit,
            137 => &mut self.preprocesslight,
            138 => &mut self.probe,
            139 => &mut self.probeeffort,
            140 => &mut self.probehbr,
            141 => &mut self.probethresh,
            142 => &mut self.profile,
            143 => &mut self.quiet,
            144 => &mut self.radixsortlim,
            145 => &mut self.randec,
            146 => &mut self.randecfocused,
            147 => &mut self.randecinit,
            148 => &mut self.randecint,
            149 => &mut self.randeclength,
            150 => &mut self.randecstable,
            151 => &mut self.realtime,
            152 => &mut self.recomputetier,
            153 => &mut self.reduce,
            154 => &mut self.reduceinit,
            155 => &mut self.reduceint,
            156 => &mut self.reduceopt,
            157 => &mut self.reducetarget,
            158 => &mut self.reducetier1glue,
            159 => &mut self.reducetier2glue,
            160 => &mut self.reluctant,
            161 => &mut self.reluctantint,
            162 => &mut self.reluctantmax,
            163 => &mut self.rephase,
            164 => &mut self.rephaseint,
            165 => &mut self.report,
            166 => &mut self.reportall,
            167 => &mut self.reportsolve,
            168 => &mut self.restart,
            169 => &mut self.restartint,
            170 => &mut self.restartmarginfocused,
            171 => &mut self.restartmarginstable,
            172 => &mut self.restartreusetrail,
            173 => &mut self.restoreall,
            174 => &mut self.restoreflush,
            175 => &mut self.reverse,
            176 => &mut self.score,
            177 => &mut self.scorefactor,
            178 => &mut self.seed,
            179 => &mut self.shrink,
            180 => &mut self.shrinkreap,
            181 => &mut self.shuffle,
            182 => &mut self.shufflequeue,
            183 => &mut self.shufflerandom,
            184 => &mut self.shufflescores,
            185 => &mut self.stabilize,
            186 => &mut self.stabilizeinit,
            187 => &mut self.stabilizeonly,
            188 => &mut self.stats,
            189 => &mut self.stubbornIOfocused,
            190 => &mut self.subsume,
            191 => &mut self.subsumebinlim,
            192 => &mut self.subsumeclslim,
            193 => &mut self.subsumeeffort,
            194 => &mut self.subsumelimited,
            195 => &mut self.subsumemaxeff,
            196 => &mut self.subsumemineff,
            197 => &mut self.subsumeocclim,
            198 => &mut self.subsumestr,
            199 => &mut self.sweep,
            200 => &mut self.sweepclauses,
            201 => &mut self.sweepcomplete,
            202 => &mut self.sweepcountbinary,
            203 => &mut self.sweepdepth,
            204 => &mut self.sweepeffort,
            205 => &mut self.sweepfliprounds,
            206 => &mut self.sweepmaxclauses,
            207 => &mut self.sweepmaxdepth,
            208 => &mut self.sweepmaxvars,
            209 => &mut self.sweeprand,
            210 => &mut self.sweepthresh,
            211 => &mut self.sweepvars,
            212 => &mut self.target,
            213 => &mut self.terminateint,
            214 => &mut self.ternary,
            215 => &mut self.ternaryeffort,
            216 => &mut self.ternarymaxadd,
            217 => &mut self.ternaryocclim,
            218 => &mut self.ternaryrounds,
            219 => &mut self.ternarythresh,
            220 => &mut self.tier1limit,
            221 => &mut self.tier1minglue,
            222 => &mut self.tier2limit,
            223 => &mut self.tier2minglue,
            224 => &mut self.transred,
            225 => &mut self.transredeffort,
            226 => &mut self.transredmaxeff,
            227 => &mut self.transredmineff,
            228 => &mut self.verbose,
            229 => &mut self.veripb,
            230 => &mut self.vivify,
            231 => &mut self.vivifycalctier,
            232 => &mut self.vivifydemote,
            233 => &mut self.vivifyeffort,
            234 => &mut self.vivifyflush,
            235 => &mut self.vivifyinst,
            236 => &mut self.vivifyirred,
            237 => &mut self.vivifyirredeff,
            238 => &mut self.vivifyonce,
            239 => &mut self.vivifyretry,
            240 => &mut self.vivifyschedmax,
            241 => &mut self.vivifythresh,
            242 => &mut self.vivifytier1,
            243 => &mut self.vivifytier1eff,
            244 => &mut self.vivifytier2,
            245 => &mut self.vivifytier2eff,
            246 => &mut self.vivifytier3,
            247 => &mut self.vivifytier3eff,
            248 => &mut self.walk,
            249 => &mut self.walkeffort,
            250 => &mut self.walkfullocc,
            251 => &mut self.walkmaxeff,
            252 => &mut self.walkmineff,
            253 => &mut self.walknonstable,
            254 => &mut self.walkredundant,
            255 => &mut self.warmup,
            _ => panic!("invalid option index"),
        }
    }

    pub fn set_option(&mut self, o: &Option, new_val: i32) {
        let idx = o.index;
        let old = *self.val(idx);
        if old == new_val { return; }
        let mut nv = new_val;
        if nv < o.lo { nv = o.lo; }
        if nv > o.hi { nv = o.hi; }
        *self.val(idx) = nv;
    }

    pub fn set(&mut self, name: &str, val: i32) -> bool {
        if let Some(o) = Self::has(name) {
            let o = *o;
            self.set_option(&o, val);
            true
        } else { false }
    }

    pub fn get(&mut self, name: &str) -> i32 {
        if let Some(o) = Self::has(name) { *self.val(o.index) } else { 0 }
    }

    pub fn is_preprocessing_option(name: &str) -> bool {
        Self::has(name).map(|o| o.preprocessing).unwrap_or(false)
    }

    pub fn disable_preprocessing(&mut self) {
        for o in &TABLE {
            if o.preprocessing {
                let idx=o.index;
                let v = *self.val(idx);
                if v != 0 { *self.val(idx)=0; }
            }
        }
    }

    pub fn reset_default_values(&mut self) {
        for o in &TABLE {
            if o.resettable {
                let idx=o.index;
                let v = *self.val(idx);
                if v != o.def { *self.val(idx)=o.def; }
            }
        }
    }

    pub fn optimize(&mut self, val: i32) {
        if val < 0 { return; }
        let mut val = val;
        if val > 31 { val = 31; }
        let mut factor2: i64 = 1;
        for _ in 0..val { if factor2 <= i32::MAX as i64 { factor2 *= 2; } }
        let mut factor10: i64 = 1;
        for _ in 0..val { if factor10 <= i32::MAX as i64 { factor10 *= 10; } }
        for o in &TABLE {
            if o.optimizable == 0 { continue; }
            let factor1 = if o.optimizable == 1 { factor2 } else { factor10 };
            let new_val = factor1 * (o.def as i64);
            let new_val = if new_val > o.hi as i64 { o.hi as i64 } else { new_val };
            if new_val == o.def as i64 { continue; }
            *self.val(o.index) = new_val as i32;
        }
    }

    pub fn copy(&mut self, other: &mut Options) {
        for o in &TABLE {
            let idx = o.index;
            let v = { let r = self.val(idx); *r };
            if v != o.def { *other.val(idx) = v; }
        }
    }

    pub fn parse_long_option(arg: &str, name: &mut String, val: &mut i32) -> bool {
        if !arg.starts_with("--") { return false; }
        let has_no_prefix = arg.starts_with("--no-");
        let offset = if has_no_prefix { 5 } else { 2 };
        let rest = &arg[offset..];
        let (n, vpart) = if let Some(pos)=rest.find('=') { (&rest[..pos], Some(&rest[pos+1..])) } else { (rest, None) };
        if Self::has(n).is_none() { return false; }
        name.clear(); name.push_str(n);
        if vpart.is_none() { *val = if has_no_prefix { 0 } else { 1 }; }
        else {
            if !crate::util::parse_int_str(vpart.unwrap(), val) { return false; }
        }
        true
    }
}

impl Option {
    pub fn val<'a>(&self, opts: &'a mut Options) -> &'a mut i32 {
        opts.val(self.index)
    }
}

impl Options {
    pub fn print(&mut self) { }
    pub fn usage() { }
}
