#![allow(dead_code)]
// Ported from legacy/src/mobical.cpp (post-3.1.0 upstream): the model
// based tester ('mobical') for the CaDiCaL solver library.
//
// Mobical generates random sequences ('traces') of CaDiCaL API calls,
// executes them, and, if execution fails (assert / contract violation /
// crash in the C++ version, a caught panic or a model-checking failure
// here), shrinks the trace with grammar-aware delta debugging and writes
// the reduced trace out.  It can also replay a trace given on the command
// line (or generate one from a seed) and optionally shrink/write it.
//
// Faithfully ported here:
//  * the command line interface (all '--do-not-shrink-*', '--generate-*',
//    '--always/never-generate-*', '-L/-X/-F/-<phases>', size, replay and
//    combination checks of 'Mobical::main'), table-driven where C++
//    repeats one block per option;
//  * the trace format ('Reader::parse', including its state machine
//    CONFIG -> BEFORE -> DURING -> AFTER, implicit 'init', implicit
//    dump/stats/options insertion and '--enforce-contracts' checks) and
//    printing ('Trace::print');
//  * the 'Call' hierarchy as one struct with a 'CallType' tag, including
//    the 14-column classification table ('ALL_CALL_TYPE_CASES': basic,
//    lit, mock, replay, observe, after, process, before, matching,
//    config, extendmap, clausal, always, init);
//  * 'ExtendMap' (trace-variable -> external-variable mapping);
//  * in-process execution of traces against 'crate::solver::Solver',
//    including the C++ 'caught' guards (a call whose contract
//    preconditions do not hold is skipped and counted as caught unless
//    '--do-not-catch' is given, in which case it is attempted and a
//    solver assertion becomes a trace failure), fixed ('-F') option
//    forcing after 'init'/'configure', and incremental solving with
//    'add'/'assume'/'solve'/'simplify'/'propagate'/'lookahead'/'cubing';
//  * model checking: after every satisfying 'solve'-like call the
//    executor validates the solver model against all clauses tracked
//    since 'init' (the 'check' option in C++ does this internally);
//    pure DIMACS parsing / model checking / model & formula shrinking
//    helpers ('parse_dimacs', 'check_model', 'shrink_model',
//    'shrink_formula', 'solve_with_assumptions') are provided below;
//  * random trace generation ('Trace::generate' and its helpers,
//    consuming the same random draws as C++ where the Rust 'Random'
//    API allows, e.g. a local 'pick_log64');
//  * delta-debugging shrinking ('Trace::shrink' with segments,
//    phases/clauses/literals/basic/propagator/options, add-options,
//    disable, reduce-values and variable mapping).
//
// Documented deviations / not ported (no silent faking):
//  * Forked child execution with shared-memory statistics and enforced
//    resource limits IS implemented (Linux; see the fork section below
//    'Trace::fork_and_execute'): unless '--do-not-fork' is given (or a
//    trace is executed directly, as upstream does for a single trace
//    without output and for '--trace'), 'fork_and_execute' forks a
//    child that runs the trace with 'RLIMIT_CPU' (seconds) and
//    'RLIMIT_AS' (MB) applied, rusage-checking signal handlers and
//    stdout/stderr redirected to '/dev/null', while the parent polls
//    'wait4' and maps the outcome to the C++ codes (0 ok, 1 SIGABRT /
//    caught panic or model-check failure, 2 resource limit when
//    '--do-not-ignore-resource-limits' is given else 0, 3/4 bad/leak
//    allocation signals, 5 SIGTSTP termination, 6 other signals).
//    Statistics counters live in an anonymous 'MAP_SHARED' mapping
//    mirroring upstream 'struct Shared' (call-type executed/caught,
//    executed/solved/incremental/unsat/sat/memout/timeout/oom and the
//    solver statistics sums/counts); the child increments them in
//    place and the parent merges the delta of each fork into its own
//    counters (which 'print_statistics' prints, in simplified plain
//    form) after reaping the child.  Deviations from upstream:
//    (a) the parent additionally enforces a wall-clock deadline of
//    '--time' seconds (polling 'wait4(WNOHANG)', then SIGTERM, a 1s
//    grace period, then SIGKILL) on top of upstream's 'RLIMIT_CPU' +
//    child-handler mechanism (upstream's parent simply 'wait's);
//    (b) the child also handles SIGXCPU (upstream relies on its
//    default action plus rusage checks in handlers for other
//    signals) so the timeout/memout counter is recorded on a pure
//    CPU-limit kill, and the rusage classification is only applied
//    when the corresponding limit is non-zero (upstream compares
//    against a zero limit literally, which would always classify
//    as memout); (c) 'RLIMIT_CORE=0' is set in the child only
//    (upstream sets it in the parent; core dumps in the child are
//    suppressed either way); (d) the 'RLIMIT_AS' cap is floored at
//    the child's inherited virtual-memory size, because this Rust
//    process may be multi-threaded (test harness) whose pre-existing
//    mappings would otherwise instantly exhaust any small cap --
//    allocations beyond the inherited size are still capped;
//    (e) 'wait4' rusage is used to classify a SIGXCPU death with no
//    shared counter increment as memout (rss >= space limit) vs
//    timeout, and the shared struct carries two small extensions:
//    'executed_resets' (the Rust 'executed_calls' counter) and a
//    failure-message buffer plus result code (upstream's parent only
//    receives the exit status/signal).  The shared struct mirrors
//    the full upstream 'CADICAL_STATISTICS' table (all 342
//    non-'api_*' counters in upstream order; the 69 tracing-only
//    'api_*' counters of 'statistics.hpp' have no fields in the
//    Rust 'Stats' struct) plus scalar MOBICAL_MEMORY /
//    MOBICAL_TERMINATE records at the end.  The ten legacy
//    'get_statistic_value' alias sums are still maintained in the
//    local hash maps (derived from the full-name sums).  Forking is unavailable
//    off Linux or if the mapping fails, falling back to in-process
//    execution (no limits).  Forked executions are serialized with a
//    process-wide lock, as forking a multi-threaded process is only
//    safe if no other mobical fork is in flight.
//  * The external propagator machinery ('MockPropagator' and
//    'ReplayPropagator', 'connect'/'observe'/'lemma'/'force'/'decide',
//    the 'cb_*'/'notify_*' callbacks, 'force_backtrack', ...) IS
//    ported on top of 'Solver::connect_external_propagator' (see the
//    propagator section below 'execute_one' helpers): mock-mode
//    'lemma'/'force'/'decide' calls feed a 'MockPropagator' connected
//    (together with a fixed-assignment listener sharing its state) by
//    'connect' and dropped by 'disconnect', which propagates,
//    decides, adds external clauses and forces backtracks during
//    search exactly as upstream; replay mode
//    ('--do-not-mock-propagator') connects a 'ReplayPropagator' that
//    replays the recorded 'cb_*'/'notify_*' actions between
//    'connect' and 'disconnect'/'reset', executing intervening
//    recorded calls when its callback advances past them, as
//    upstream.  Deviations: (a) the propagators keep a raw
//    '*mut Solver' (and, for replay, raw pointers to the per
//    execution extend-map / tracked-clause / mobical / trace state)
//    to make the re-entrant solver calls upstream performs from
//    callbacks, which the Rust trait signatures do not pass in;
//    state is shared through 'Rc<RefCell<_>>' and never borrowed
//    across a solver call, so re-entrant callbacks see the same
//    intermediate state as in C++.  (b) Upstream 'fatal' exits in
//    'ReplayPropagator' become panics (a trace execution failure).
//    (c) A still-connected propagator at 'reset' is dropped with
//    the solver and the per-execution handles are cleared, so a
//    later 'connect' creates a fresh propagator where upstream
//    would report the stale global pointer as 'caught'.
//    (d) 'is_witness'/'current_val' have no 'Solver' counterparts
//    and are read from the merged 'Internal' fields upstream
//    'External' uses.  (e) Upstream debug-only assertions are
//    'debug_assert!' here.  (f) A 'cb_*'/'notify_*' call reached by
//    the main loop unconsumed is a no-op (upstream re-pushes it
//    with 'delay == false' and asserts in debug builds).
//    Propagator objects are created per trace execution (inside
//    the forked child for 'fork_and_execute'), never shared.
//  * 'MOBICAL_MEMORY' / 'MOBICAL_TERMINATE' fuzzing IS implemented
//    as a documented subset (upstream enables it at build time via
//    'configure --memory-fuzzing' = '-DMOBICAL_MEMORY'; this port
//    has no such build flag, so the equivalent runtime switches are
//    the environment variables 'MOBICAL_MEMORY' resp.
//    'MOBICAL_TERMINATE', parsed by 'parse_fuzz_env', default off
//    like a default upstream build; '--no-bad-alloc' /
//    '--no-leak-alloc' / '--no-terminator' still disable them).
//    'max_alloc'/'leak_alloc'/'terminate' calls are generated and
//    accepted in traces exactly as in the upstream fuzzing builds
//    (the reader rejects them when disabled, with the upstream
//    messages), and executed through the mobical-level state
//    machine in 'MemoryFuzzState': 'max_alloc' arms a byte budget
//    over the executor's own clause allocations, whose exhaustion
//    counts one 'oom', records the failing call index (plus a
//    'std::backtrace' stack) in the shared struct and ignores all
//    further calls except 'reset', exactly as upstream's caught
//    'bad_alloc' path; 'leak_alloc' tracks those allocations until
//    'reset' frees them (so no leak is ever reported by this
//    subset -- there are no false positives); 'terminate' is fully
//    implemented through 'Solver::connect_terminator' with the
//    upstream decrement-to-zero semantics.  NOT ported: upstream's
//    process-wide 'malloc'/'realloc'/'free' interposition hooks
//    (a 'preinit_array' + 'dlsym(RTLD_NEXT)' failing/leak-tracking
//    allocator).  Rust allocations cannot fail by returning null
//    (the allocation-failure handler aborts), so solver-internal
//    allocation failures cannot be injected soundly from within
//    'mobical.rs'; only allocations the mobical executor itself
//    makes (tracked clause literals, 4 bytes each as a proxy for
//    the solver's 'Vec<i32>' clause storage) are accounted.  A
//    crash after a forced failure still maps to codes 3/4/5 in
//    forked execution (child exit-code adjustment + shared
//    signal-call records), as upstream's SIGUSR1/SIGUSR2/SIGTSTP.
//  * API tracing ('--trace' and the environment variables) is
//    delegated to the 'Solver'-level facility in 'solver.rs'
//    ('trace_api_calls'/'CADICAL_API_TRACE'), as upstream: the
//    '--trace' output file is handed to the solver (a cloned
//    descriptor, so it survives 'init'/'reset' cycles) right
//    after 'init' executes ('Trace::execute(FILE *)' in C++,
//    after the untraced 'set log 1'), and that writer traces
//    'init' and every attempted solver call in the upstream
//    'TRACE' formats (with external literals after
//    extend-mapping, including the guarded solver calls the
//    executor and the extend-map make, as upstream).  The
//    'CADICAL_API_TRACE'/'CADICALAPITRACE' variables are opened
//    by the 'Solver' constructor with its single-instance guard,
//    as upstream (not by 'Mobical::new').  Propagator callbacks
//    are traced in the 'extprop.cpp' formats to the solver's
//    trace file when the solver option 'exttracecalls' is set
//    (its default).  Deviations: calls the mobical executor
//    itself catches (contract guards) are not traced (in the
//    upstream EXCEPTIONS build the 'TRACE' line would precede
//    the caught exception), and the executor-tracked
//    implementations of 'write_dimacs' / 'write_extension' /
//    'read_solution' emit their (and their nested 'traverse_*')
//    trace lines through the solver's trace writer instead of
//    calling the corresponding 'Solver' methods.  'dump' and
//    the 'traverse_*' / 'is_witness' calls use the 'Solver'
//    methods (with discarding mock iterators, as upstream's
//    Mock*Iterator).  'read_dimacs' is implemented on top of the
//    local DIMACS parser (upstream's 'read_dimacs' has its
//    'TRACE' commented out, so it produces no trace line of its
//    own; the clause additions it makes trace through the
//    solver), 'write_dimacs' writes the clauses tracked by the
//    executor, 'read_solution' parses a solution file and checks
//    it against the tracked clauses, and 'copy' uses
//    'Solver::copy'.
//  * Model checking is always on in the executor (C++ relies on the
//    solver's internal 'check' option for this).  Replaying
//    test/trace/reg*.trace through this port passes all 79 traces
//    (reg0048, reg0052, reg0056, reg0058 and reg0060 used to fail the
//    model check: a watch-list truncation bug in 'propagate' on
//    conflict breaks, and missing extension-stack pushes for clauses
//    weakened by elimination/decomposition/sweeping/blocking; both
//    are fixed, see the regression tests in 'solver.rs' and
//    'test_replay_reg_traces_model_check' below).
//  * Signal handling (Ctrl-C) IS implemented on top of
//    'crate::signal::Signal': 'Mobical::main' installs the mobical
//    as the 'Handler' (upstream 'Signal::set(this)' in
//    'Mobical::main') and re-raises a received SIGINT/SIGTERM
//    after printing statistics (upstream end-of-main).  The
//    handler records the signal and, outside random mode and
//    outside shrinking, marks a started-but-unfinished
//    single-trace run as failed and re-raises immediately
//    (upstream 'Mobical::catch_signal'); execution and shrinking
//    loops poll 'interrupted' and stop.  In forked children the
//    child signal handlers replace the mobical handler; the
//    parent kills a still-running child on SIGINT/SIGTERM
//    (upstream relies on the terminal sending the signal to the
//    whole foreground process group).
//  * 'Mobical::die' exits the process in C++; here errors are reported
//    on stderr and 'main' returns 1 ('--help'/'--version'/'--build'
//    still return 0), so the function is usable from tests.

// Original C++ usage text (two '%d' placeholders: default time and
// space limits), with the '#ifdef' alternatives resolved for the
// non-EXCEPTIONS, non-NTRACING build.
const USAGE: &str = r#"usage: mobical [ <option> ... ] [ <mode> ]

where '<option>' can be one of the following:

  --help    | -h    print this command line option summary and exit
  --version         print CaDiCaL's version number and exit
  --build           print build configuration

  -v | --verbose    increase verbosity
  -q | --quiet      be quiet (only print failing and reduced traces)

  --colors          force colors for both '<stdout>' and '<stderr>'
  --no-colors       disable colors if '<stderr>' is connected to terminal
  --no-terminal     assume '<stderr>' is not connected to terminal
  --no-seeds        do not print seeds in random mode
  --no-summary      force not to print detailed summary
  --summary         force to print detailed summary

  -<n>              specify the number of solving phases explicitly
  --time <seconds>  set time limit per trace (none=0, default=%d)
  --space <MB>      set space limit (none=0, default=%d)
  --no-bad-alloc    switch off failing memory allocations, monitor for crashes
  --no-leak-alloc   switch off tracking of memory allocations, monitor for memory leaks
  --no-terminator   switch off generation of termination requests, monitor for crashes

  --do-not-ignore-resource-limits consider out-of-time or memory as error

  --tiny            generate tiny formulas only
  --small           generate small formulas only
  --medium          generate medium sized formulas only
  --big             generate big formulas only
  --violate         generate contract violations (implies '--do-not-shrink-contracts')

Then '<mode>' is one of these

  <seed>            generate and execute trace for given 64-bit seed
  <seed>  <output>  generate trace, shrink and write it to file
  <input> <output>  read trace, shrink and write it to output file
  <input>           read and replay the specified input trace

In order to let the test execute '<r>' runs (starting from '<seed>') use:

  -L[ ]<r>          execute '<r>' runs
  -X[ ]<r>          execute '<r>' bugs

Fix solver options independent of the (generated) trace content:

  -F[ ]<option>     with '<option>' as in CaDiCaL but without '--' prefix

The output trace is not shrunken if it is not failing.  However, before
it is written it is executed, unless '--do-not-execute' is specified:

  --do-not-execute  just write to '<output>' without execution

In order to check memory issues or collect coverage you can force
execution within the main process, which however also means that the
model based tester aborts as soon a test fails

  --do-not-fork     execute all tests in main process directly

Enforce API contracts on parsing

  -f | --enforce[-contracts]

Replay and record traces more faithfully with the following options

  --replay                  '--do-not-mock-propagator', '--do-not-extend-map', 
                            and '--do-not-catch' (and --do-not-shrink-at-all)
  --do-not-mock-propagator  replay-propagator and '--do-not-shrink-at-all'
  --do-not-extend-map       trust variable names in trace
  --do-not-catch            do not catch basic API contract violations
  --trace                   trace calls to <output> instead of copying

To read from '<stdin>' use '-' as '<input>' and also '-' instead of
'<output>' to write to '<stdout>'.

As the library is compiled with logging support ('-DLOGGING')
one can force to add the 'set log 1' call to the trace with

  --log | -l        force low-level logging for detailed debugging

Implicitly add 'dump', 'stats' and 'options' calls to traces:

  --dump    | -d    force dumping the CNF before every 'solve'
  --stats   | -s    force printing statistics after every 'solve'
  --options | -o    force printing options

Implicitly add 'configure plain' after setting options:

  --plain | -p

Otherwise if no '<mode>' is specified the default is to generate random
traces internally until the execution of a trace fails, which means it
produces a non-zero exit code.  Then the trace is rerun and shrunken
through delta-debugging to produce a smaller trace.  The shrunken failing
trace is written as 'red-<seed>.trace' to the current working directory.

The following options disable certain parts of the shrinking algorithm:

  --do-not-shrink[-at-all]
  --do-not-add-options[-before-shrinking]
  --do-not-shrink-phases
  --do-not-shrink-clauses
  --do-not-shrink-literals
  --do-not-shrink-basic[-calls]
  --do-not-disable[-options]
  --do-not-reduce[[-option]-values]
  --do-not-shrink-variables
  --do-not-shrink-options
  --do-not-shrink-propagator

Disable grammar-aware shrinking (can lead to contract violations):  --do-not-shrink-contracts

The following options change certain parts of trace generation,
with '<r>' between 0-1000 the probability to generate these.
Prefixes 'always' and 'never' are shortcuts for '<r>' = 1000
and '<r>' = 0 respectively. The last bracket is the default.

  --[always-,never-]generate-options[]<r> [900]
  --[always-,never-]generate-resize[]<r> [10]
  --[always-,never-]generate-declare_one_more_variable[]<r> [10]
  --[always-,never-]generate-declare_more_variables[]<r> [10]
  --[always-,never-]generate-constraint[]<r> [50]
  --[always-,never-]generate-assume[]<r> [850]
  --[always-,never-]generate-values[]<r> [900]
  --[always-,never-]generate-flipped[]<r> [500]
  --[always-,never-]generate-frozen[]<r> [500]
  --[always-,never-]generate-failed[]<r> [950]
  --[always-,never-]generate-phase[]<r> [950]
  --[always-,never-]generate-conclude[]<r> [50]
  --[always-,never-]generate-freeze[]<r> [500]
  --[always-,never-]generate-melt[]<r> [950]
  --[always-,never-]generate-propagator[]<r> [100]
  --[always-,never-]generate-forces[]<r> [900]
  --[always-,never-]generate-implied[]<r> [500]
  --[always-,never-]generate-violate[]<r> [950]

The standard mode of using the model based tester is to start it in
random testing mode without '<input>', '<seed>' nor '<output>' option.
If a failing trace is found it will be shrunken and the resulting
trace written to the current working directory.  Then the model based
tester can be interrupted and then called again with the produced
failing trace as single argument.

This second invocation will execute the trace within the same process
and thus can directly be investigated with a symbolic debugger such
as 'gdb' or maybe first checked for memory issues with 'valgrind'
or recompilation with memory checking '-fsanitize=address'.
"#;

const DEFAULT_TIME_LIMIT: i64 = 10;
const DEFAULT_SPACE_LIMIT: i64 = 1024;

use crate::config::Config;
use crate::extend::WitnessIterator;
use crate::random::Random;
use crate::signal::{Handler, Signal};
use crate::solver::{ClauseIterator, ExternalPropagator, FixedAssignmentListener, Solver, State, Terminator};
use crate::terminal::Terminal;
use crate::util::{is_color_option, is_no_color_option, parse_int_str, percent};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::io::{Read, Write};
use std::path::Path;

/*------------------------------------------------------------------------*/
// Sizes and trace-generation options ('enum Size', 'struct Force',
// 'struct TraceGen' in C++).

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Size {
    NoSize = 0,
    Tiny = 5,
    Small = 10,
    Medium = 30,
    Big = 50,
}

impl Size {
    fn value(self) -> i32 {
        self as i32
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Force {
    pub size: Size,
    pub phases: i32,
    pub violate: bool,
    pub contracts: bool,
}

impl Default for Force {
    fn default() -> Self {
        Force { size: Size::NoSize, phases: -1, violate: false, contracts: false }
    }
}

/// Options to disable parts of shrinking / execution ('struct DoNot').
#[derive(Clone, Copy, Debug, Default)]
pub struct DoNot {
    pub add: bool,
    pub shrink_atall: bool,
    pub shrink_phases: bool,
    pub shrink_clauses: bool,
    pub shrink_lemmas: bool,
    pub shrink_literals: bool,
    pub shrink_basic: bool,
    pub shrink_options: bool,
    pub shrink_propagator: bool,
    pub shrink_contracts: bool,
    pub disable: bool,
    pub map: bool,
    pub reduce: bool,
    pub execute: bool,
    pub fork: bool,
    pub seeds: bool,
    pub extend_map: bool,
    pub mock_propagator: bool,
    pub ignore_resource_limits: bool,
    pub catching: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct TraceGen {
    pub generate_options: i32,
    pub generate_resize: i32,
    pub generate_declare_one_more_variable: i32,
    pub generate_declare_more_variables: i32,
    pub generate_constraint: i32,
    pub generate_assume: i32,
    pub generate_values: i32,
    pub generate_flipped: i32,
    pub generate_frozen: i32,
    pub generate_failed: i32,
    pub generate_phase: i32,
    pub generate_conclude: i32,
    pub generate_freeze: i32,
    pub generate_melt: i32,
    pub generate_propagator: i32,
    pub generate_forces: i32,
    pub generate_implied: i32,
    pub generate_violate: i32,
}

impl Default for TraceGen {
    fn default() -> Self {
        TraceGen {
            generate_options: 900,
            generate_resize: 10,
            generate_declare_one_more_variable: 10,
            generate_declare_more_variables: 10,
            generate_constraint: 50,
            generate_assume: 850,
            generate_values: 900,
            generate_flipped: 500,
            generate_frozen: 500,
            generate_failed: 950,
            generate_phase: 950,
            generate_conclude: 50,
            generate_freeze: 500,
            generate_melt: 950,
            generate_propagator: 100,
            generate_forces: 900,
            generate_implied: 500,
            generate_violate: 950,
        }
    }
}

impl TraceGen {
    /// Set a field by its '--generate-*' suffix (without '--generate'),
    /// as in the '--always-generate-*' handling of 'Mobical::main'.
    fn set_by_suffix(&mut self, suffix: &str, val: i32) -> bool {
        match suffix {
            "-options" => self.generate_options = val,
            "-resize" => self.generate_resize = val,
            "-declare-one-more-variable" => self.generate_declare_one_more_variable = val,
            "-declare-more-variables" => self.generate_declare_more_variables = val,
            "-constraint" => self.generate_constraint = val,
            "-assume" => self.generate_assume = val,
            "-values" => self.generate_values = val,
            "-flipped" => self.generate_flipped = val,
            "-frozen" => self.generate_frozen = val,
            "-failed" => self.generate_failed = val,
            "-phase" => self.generate_phase = val,
            "-conclude" => self.generate_conclude = val,
            "-freeze" => self.generate_freeze = val,
            "-melt" => self.generate_melt = val,
            "-propagator" => self.generate_propagator = val,
            "-forces" => self.generate_forces = val,
            "-implied" => self.generate_implied = val,
            "-violate" => self.generate_violate = val,
            _ => return false,
        }
        true
    }
}

const GENERATE_SUFFIXES: &[&str] = &[
    "-declare-one-more-variable",
    "-declare-more-variables",
    "-propagator",
    "-constraint",
    "-conclude",
    "-options",
    "-resize",
    "-assume",
    "-values",
    "-flipped",
    "-frozen",
    "-failed",
    "-phase",
    "-freeze",
    "-melt",
    "-forces",
    "-implied",
    "-violate",
];

/*------------------------------------------------------------------------*/
// Fixed solver options ('-F', class 'Mopts' in C++): a name/value list
// forced on the solver after 'init' and after every 'configure'.

#[derive(Clone, Debug, Default)]
pub struct Mopts {
    fixed: Vec<(String, i32)>,
}

impl Mopts {
    pub fn set(&mut self, name: &str, val: i32) {
        if let Some(e) = self.fixed.iter_mut().find(|(n, _)| n == name) {
            e.1 = val;
        } else {
            self.fixed.push((name.to_string(), val));
        }
    }
    pub fn get(&self, name: &str) -> i32 {
        self.fixed.iter().find(|(n, _)| n == name).map(|e| e.1).unwrap_or(0)
    }
    pub fn get_fixed(&self, name: &str) -> bool {
        self.fixed.iter().any(|(n, _)| n == name)
    }
    pub fn is_empty(&self) -> bool {
        self.fixed.is_empty()
    }
    pub fn iter(&self) -> impl Iterator<Item = &(String, i32)> {
        self.fixed.iter()
    }

    /// Parse '(-F[ ])<name>[=<val>]' / 'no-<name>' as in C++
    /// 'Mopts::parse_long_option'.  On success 'name'/'val' are set.
    pub fn parse_long_option(arg: &str, name: &mut String, val: &mut i32) -> bool {
        if arg.starts_with('-') {
            return false;
        }
        let (has_no, rest) = if let Some(r) = arg.strip_prefix("no-") {
            (true, r)
        } else {
            (false, arg)
        };
        let (n, vpart) = match rest.find('=') {
            Some(pos) => (&rest[..pos], Some(&rest[pos + 1..])),
            None => (rest, None),
        };
        if !Solver::is_valid_option(n) {
            return false;
        }
        name.clear();
        name.push_str(n);
        match vpart {
            None => *val = if has_no { 0 } else { 1 },
            Some(v) => {
                if !parse_int_str(v, val) {
                    return false;
                }
            }
        }
        true
    }
}

/*------------------------------------------------------------------------*/
// Call types and classification ('enum CallType' + 'ALL_CALL_TYPE_CASES').

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(usize)]
pub enum CallType {
    Init = 0,
    Reset,
    Set,
    Configure,
    PrintOptions,
    Vars,
    Active,
    Redundant,
    Irredundant,
    Resize,
    DeclareVars,
    Declare,
    Phase,
    UnPhase,
    Add,
    Assume,
    Constrain,
    ResetAssumptions,
    Solve,
    Simplify,
    Lookahead,
    Cubing,
    Propagate,
    Conclude,
    Val,
    Flip,
    Flippable,
    Failed,
    Fixed,
    Implied,
    Freeze,
    Frozen,
    Melt,
    Limit,
    Optimize,
    Dump,
    Stats,
    Connect,
    Disconnect,
    Observe,
    UnObserve,
    ResetObserved,
    IsDecision,
    IsWitness,
    Observed,
    ForceBacktrack,
    ForceUnassign,
    Lemma,
    Decide,
    Force,
    CbDecide,
    CbPropagate,
    CbHasClause,
    CbAddClause,
    CbAddReason,
    CbCheckModel,
    NotifyAssignment,
    NotifyBacktrack,
    NotifyLevel,
    TraceProof,
    FlushProofTrace,
    CloseProofTrace,
    // MOBICAL_MEMORY / MOBICAL_TERMINATE conditional types, kept at the
    // position the C++ preprocessor inserts them so traces containing
    // them parse (execution is a no-op, see the header comment).
    MaxAlloc,
    LeakAlloc,
    Terminate,
    TraverseClauses,
    TraverseConstraint,
    TraverseWitnessesBackward,
    TraverseWitnessesForward,
    ReadDimacs,
    ReadSolution,
    WriteDimacs,
    WriteExtension,
    Copy,
    InvalidType,
}

impl CallType {
    pub const COUNT: usize = CallType::InvalidType as usize;

    pub fn index(self) -> usize {
        self as usize
    }

    /// Upper-case name as in 'ct_to_str'.
    pub fn name(self) -> &'static str {
        match self {
            CallType::Init => "INIT",
            CallType::Reset => "RESET",
            CallType::Set => "SET",
            CallType::Configure => "CONFIGURE",
            CallType::PrintOptions => "PRINT_OPTIONS",
            CallType::Vars => "VARS",
            CallType::Active => "ACTIVE",
            CallType::Redundant => "REDUNDANT",
            CallType::Irredundant => "IRREDUNDANT",
            CallType::Resize => "RESIZE",
            CallType::DeclareVars => "DECLARE_VARS",
            CallType::Declare => "DECLARE",
            CallType::Phase => "PHASE",
            CallType::UnPhase => "UNPHASE",
            CallType::Add => "ADD",
            CallType::Assume => "ASSUME",
            CallType::Constrain => "CONSTRAIN",
            CallType::ResetAssumptions => "RESET_ASSUMPTIONS",
            CallType::Solve => "SOLVE",
            CallType::Simplify => "SIMPLIFY",
            CallType::Lookahead => "LOOKAHEAD",
            CallType::Cubing => "CUBING",
            CallType::Propagate => "PROPAGATE",
            CallType::Conclude => "CONCLUDE",
            CallType::Val => "VAL",
            CallType::Flip => "FLIP",
            CallType::Flippable => "FLIPPABLE",
            CallType::Failed => "FAILED",
            CallType::Fixed => "FIXED",
            CallType::Implied => "IMPLIED",
            CallType::Freeze => "FREEZE",
            CallType::Frozen => "FROZEN",
            CallType::Melt => "MELT",
            CallType::Limit => "LIMIT",
            CallType::Optimize => "OPTIMIZE",
            CallType::Dump => "DUMP",
            CallType::Stats => "STATS",
            CallType::Connect => "CONNECT",
            CallType::Disconnect => "DISCONNECT",
            CallType::Observe => "OBSERVE",
            CallType::UnObserve => "UNOBSERVE",
            CallType::ResetObserved => "RESET_OBSERVED",
            CallType::IsDecision => "IS_DECISION",
            CallType::IsWitness => "IS_WITNESS",
            CallType::Observed => "OBSERVED",
            CallType::ForceBacktrack => "FORCE_BACKTRACK",
            CallType::ForceUnassign => "FORCE_UNASSIGN",
            CallType::Lemma => "LEMMA",
            CallType::Decide => "DECIDE",
            CallType::Force => "FORCE",
            CallType::CbDecide => "CB_DECIDE",
            CallType::CbPropagate => "CB_PROPAGATE",
            CallType::CbHasClause => "CB_HAS_CLAUSE",
            CallType::CbAddClause => "CB_ADD_CLAUSE",
            CallType::CbAddReason => "CB_ADD_REASON",
            CallType::CbCheckModel => "CB_CHECK_MODEL",
            CallType::NotifyAssignment => "NOTIFY_ASSIGNMENT",
            CallType::NotifyBacktrack => "NOTIFY_BACKTRACK",
            CallType::NotifyLevel => "NOTIFY_LEVEL",
            CallType::TraceProof => "TRACEPROOF",
            CallType::FlushProofTrace => "FLUSHPROOFTRACE",
            CallType::CloseProofTrace => "CLOSEPROOFTRACE",
            CallType::MaxAlloc => "MAXALLOC",
            CallType::LeakAlloc => "LEAKALLOC",
            CallType::Terminate => "TERMINATE",
            CallType::TraverseClauses => "TRAVERSE_CLAUSES",
            CallType::TraverseConstraint => "TRAVERSE_CONSTRAINT",
            CallType::TraverseWitnessesBackward => "TRAVERSE_WITNESSES_BACKWARD",
            CallType::TraverseWitnessesForward => "TRAVERSE_WITNESSES_FORWARD",
            CallType::ReadDimacs => "READ_DIMACS",
            CallType::ReadSolution => "READ_SOLUTION",
            CallType::WriteDimacs => "WRITE_DIMACS",
            CallType::WriteExtension => "WRITE_EXTENSION",
            CallType::Copy => "COPY",
            CallType::InvalidType => "",
        }
    }

    /// Lower-case trace keyword.
    pub fn keyword(self) -> &'static str {
        match self {
            CallType::Init => "init",
            CallType::Reset => "reset",
            CallType::Set => "set",
            CallType::Configure => "configure",
            CallType::PrintOptions => "options",
            CallType::Vars => "vars",
            CallType::Active => "active",
            CallType::Redundant => "redundant",
            CallType::Irredundant => "irredundant",
            CallType::Resize => "resize",
            CallType::DeclareVars => "declare_vars",
            CallType::Declare => "declare_var",
            CallType::Phase => "phase",
            CallType::UnPhase => "unphase",
            CallType::Add => "add",
            CallType::Assume => "assume",
            CallType::Constrain => "constrain",
            CallType::ResetAssumptions => "reset_assumptions",
            CallType::Solve => "solve",
            CallType::Simplify => "simplify",
            CallType::Lookahead => "lookahead",
            CallType::Cubing => "generate_cubes",
            CallType::Propagate => "propagate_assumptions",
            CallType::Conclude => "conclude",
            CallType::Val => "val",
            CallType::Flip => "flip",
            CallType::Flippable => "flippable",
            CallType::Failed => "failed",
            CallType::Fixed => "fixed",
            CallType::Implied => "implied",
            CallType::Freeze => "freeze",
            CallType::Frozen => "frozen",
            CallType::Melt => "melt",
            CallType::Limit => "limit",
            CallType::Optimize => "optimize",
            CallType::Dump => "dump",
            CallType::Stats => "stats",
            CallType::Connect => "connect",
            CallType::Disconnect => "disconnect",
            CallType::Observe => "observe",
            CallType::UnObserve => "unobserve",
            CallType::ResetObserved => "reset_observed",
            CallType::IsDecision => "is_decision",
            CallType::IsWitness => "is_witness",
            CallType::Observed => "observed",
            CallType::ForceBacktrack => "force_backtrack",
            CallType::ForceUnassign => "force_unassign",
            CallType::Lemma => "lemma",
            CallType::Decide => "decide",
            CallType::Force => "force",
            CallType::CbDecide => "cb_decide",
            CallType::CbPropagate => "cb_propagate",
            CallType::CbHasClause => "cb_has_external_clause",
            CallType::CbAddClause => "cb_add_external_clause_lit",
            CallType::CbAddReason => "cb_add_reason_clause_lit",
            CallType::CbCheckModel => "cb_check_found_model",
            CallType::NotifyAssignment => "notify_assignment",
            CallType::NotifyBacktrack => "notify_backtrack",
            CallType::NotifyLevel => "notify_new_decision_level",
            CallType::TraceProof => "trace_proof",
            CallType::FlushProofTrace => "flush_proof_trace",
            CallType::CloseProofTrace => "close_proof_trace",
            CallType::MaxAlloc => "max_alloc",
            CallType::LeakAlloc => "leak_alloc",
            CallType::Terminate => "terminate",
            CallType::TraverseClauses => "traverse_clauses",
            CallType::TraverseConstraint => "traverse_constraint",
            CallType::TraverseWitnessesBackward => "traverse_witnesses_backward",
            CallType::TraverseWitnessesForward => "traverse_witnesses_forward",
            CallType::ReadDimacs => "read_dimacs",
            CallType::ReadSolution => "read_solution",
            CallType::WriteDimacs => "write_dimacs",
            CallType::WriteExtension => "write_extension",
            CallType::Copy => "copy",
            CallType::InvalidType => "",
        }
    }

    pub fn from_keyword(kw: &str) -> Option<CallType> {
        const ALL: &[CallType] = &[
            CallType::Init, CallType::Reset, CallType::Set, CallType::Configure,
            CallType::PrintOptions, CallType::Vars, CallType::Active,
            CallType::Redundant, CallType::Irredundant, CallType::Resize,
            CallType::DeclareVars, CallType::Declare, CallType::Phase,
            CallType::UnPhase, CallType::Add, CallType::Assume,
            CallType::Constrain, CallType::ResetAssumptions, CallType::Solve,
            CallType::Simplify, CallType::Lookahead, CallType::Cubing,
            CallType::Propagate, CallType::Conclude, CallType::Val,
            CallType::Flip, CallType::Flippable, CallType::Failed,
            CallType::Fixed, CallType::Implied, CallType::Freeze,
            CallType::Frozen, CallType::Melt, CallType::Limit,
            CallType::Optimize, CallType::Dump, CallType::Stats,
            CallType::Connect, CallType::Disconnect, CallType::Observe,
            CallType::UnObserve, CallType::ResetObserved, CallType::IsDecision,
            CallType::IsWitness, CallType::Observed, CallType::ForceBacktrack,
            CallType::ForceUnassign, CallType::Lemma, CallType::Decide,
            CallType::Force, CallType::CbDecide, CallType::CbPropagate,
            CallType::CbHasClause, CallType::CbAddClause, CallType::CbAddReason,
            CallType::CbCheckModel, CallType::NotifyAssignment,
            CallType::NotifyBacktrack, CallType::NotifyLevel,
            CallType::TraceProof, CallType::FlushProofTrace,
            CallType::CloseProofTrace, CallType::MaxAlloc, CallType::LeakAlloc,
            CallType::Terminate, CallType::TraverseClauses,
            CallType::TraverseConstraint, CallType::TraverseWitnessesBackward,
            CallType::TraverseWitnessesForward, CallType::ReadDimacs,
            CallType::ReadSolution, CallType::WriteDimacs,
            CallType::WriteExtension, CallType::Copy,
        ];
        ALL.iter().copied().find(|t| t.keyword() == kw)
    }

    /// The 14 classification columns of 'ALL_CALL_TYPE_CASES', in macro
    /// order: BASIC, LIT, MOCK, REPLAY, OBSERVE, AFTER, PROCESS, BEFORE,
    /// MATCHING, CONFIG, EXTENDMAP, CLAUSAL, ALWAYS, INIT.
    pub fn flags(self) -> CallFlags {
        #[rustfmt::skip]
        let f = |basic: u8, lit: u8, mock: u8, replay: u8, observe: u8,
                 after: u8, process: u8, before: u8, matching: u8,
                 config: u8, extendmap: u8, clausal: u8, always: u8, init: u8|
            CallFlags { basic: basic != 0, lit: lit != 0, mock: mock != 0, replay: replay != 0,
                        observe: observe != 0, after: after != 0, process: process != 0,
                        before: before != 0, matching: matching != 0, config: config != 0,
                        extendmap: extendmap != 0, clausal: clausal != 0, always: always != 0,
                        init: init != 0 };
        match self {
            CallType::Init => f(0,0,0,0,0,0,0,0,0,1,0,0,0,1),
            CallType::Reset => f(0,0,0,0,0,0,0,0,0,0,0,0,0,0),
            CallType::Set => f(0,0,0,0,0,0,0,0,0,1,0,0,0,0),
            CallType::Configure => f(1,0,0,0,0,0,0,0,0,1,0,0,0,0),
            CallType::PrintOptions => f(1,0,0,0,0,0,0,0,0,0,0,0,1,0),
            CallType::Vars | CallType::Active | CallType::Redundant
            | CallType::Irredundant | CallType::Resize | CallType::Declare
            | CallType::DeclareVars => f(1,0,0,0,0,0,0,0,0,0,0,0,1,0),
            CallType::Phase | CallType::UnPhase => f(1,1,0,0,0,0,0,0,0,0,1,0,1,0),
            CallType::Add => f(0,1,0,0,0,0,0,1,0,0,1,1,0,0),
            CallType::Assume => f(1,1,0,0,0,0,0,1,0,0,1,0,0,0),
            CallType::Constrain => f(0,1,0,0,0,0,0,1,0,0,1,1,0,0),
            CallType::ResetAssumptions => f(1,0,0,0,0,0,0,1,0,0,0,0,0,0),
            CallType::Solve | CallType::Simplify | CallType::Lookahead
            | CallType::Cubing | CallType::Propagate =>
                f(1,0,0,0,0,0,1,0,0,0,0,0,0,0),
            CallType::Conclude => f(1,0,0,0,0,1,0,0,0,0,0,0,0,0),
            CallType::Val | CallType::Flip | CallType::Flippable
            | CallType::Failed => f(1,1,0,0,0,1,0,0,0,0,0,0,0,0),
            CallType::Fixed => f(1,1,0,0,0,0,0,0,0,0,0,0,1,0),
            CallType::Implied => f(1,0,0,0,0,1,0,0,0,0,0,0,0,0),
            CallType::Freeze => f(1,1,0,0,0,0,0,0,0,0,1,0,1,0),
            CallType::Frozen | CallType::Melt => f(1,1,0,0,0,0,0,0,0,0,0,0,1,0),
            CallType::Limit | CallType::Optimize | CallType::Dump
            | CallType::Stats => f(1,0,0,0,0,0,0,0,0,0,0,0,1,0),
            CallType::Connect | CallType::Disconnect => f(0,0,0,0,0,0,0,1,1,0,0,0,0,0),
            CallType::Observe | CallType::UnObserve => f(1,1,0,0,1,0,0,0,0,0,0,0,1,0),
            CallType::ResetObserved => f(1,0,0,0,1,0,0,0,0,0,0,0,1,0),
            CallType::IsDecision | CallType::IsWitness | CallType::Observed =>
                f(1,0,0,0,0,0,0,0,0,0,0,0,1,0),
            CallType::ForceBacktrack => f(1,0,0,1,0,0,0,0,0,0,0,0,0,0),
            CallType::ForceUnassign => f(1,1,0,1,0,0,0,0,0,0,0,0,0,0),
            CallType::Lemma => f(0,1,1,0,0,0,0,0,0,0,0,1,0,0),
            CallType::Decide | CallType::Force => f(1,1,1,0,0,0,0,0,0,0,0,0,0,0),
            CallType::CbDecide | CallType::CbPropagate | CallType::CbHasClause
            | CallType::CbAddClause | CallType::CbAddReason
            | CallType::CbCheckModel | CallType::NotifyAssignment
            | CallType::NotifyBacktrack | CallType::NotifyLevel =>
                f(0,0,0,1,0,0,0,0,0,0,0,0,0,0),
            CallType::TraceProof => f(1,0,0,0,0,0,0,0,0,1,0,0,0,0),
            CallType::FlushProofTrace | CallType::CloseProofTrace =>
                f(1,0,0,0,0,0,0,0,0,0,0,0,0,0),
            CallType::MaxAlloc | CallType::LeakAlloc | CallType::Terminate =>
                f(1,0,0,0,0,0,0,0,0,1,0,0,0,1),
            CallType::TraverseClauses | CallType::TraverseConstraint
            | CallType::TraverseWitnessesBackward
            | CallType::TraverseWitnessesForward | CallType::ReadDimacs
            | CallType::ReadSolution | CallType::WriteDimacs
            | CallType::WriteExtension | CallType::Copy =>
                f(1,0,0,0,0,0,0,0,0,0,0,0,1,0),
            CallType::InvalidType => f(0,0,0,0,0,0,0,0,0,0,0,0,0,0),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct CallFlags {
    pub basic: bool,
    pub lit: bool,
    pub mock: bool,
    pub replay: bool,
    pub observe: bool,
    pub after: bool,
    pub process: bool,
    pub before: bool,
    pub matching: bool,
    pub config: bool,
    pub extendmap: bool,
    pub clausal: bool,
    pub always: bool,
    pub init: bool,
}

/// Mock propagator force types ('enum MockForceType'; indices 0..9 in
/// generated traces, 'LAST_MOCK_FORCE_TYPE == 9').
pub const MOCK_FORCE_COUNT: i32 = 9;
/// Lemma types ('enum LemmaType': LAZY, PROPAGATING, OBSERVING, EAGER).
pub const LEMMA_COUNT: i32 = 4;

/*------------------------------------------------------------------------*/
// One API call ('struct Call' and its subclasses unified).

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub typ: CallType,
    pub res: i64,
    /// Option name ('set'/'configure'/'limit') or file path.
    pub name: String,
    pub arg: i32,
    pub val: i32,
    pub large_val: i64,
    pub executed: bool,
    /// Lemma type ('lemma') or mock force type ('force').
    pub extra: i32,
    /// 'notify_assignment_batch' variant of a 'notify_assignment' call
    /// (same C++ CallType, different printed keyword).
    pub batch: bool,
}

impl Call {
    pub fn new(typ: CallType) -> Call {
        Call { typ, res: 0, name: String::new(), arg: 0, val: 0, large_val: 0, executed: false, extra: 0, batch: false }
    }
    pub fn with_arg(typ: CallType, arg: i32) -> Call {
        let mut c = Call::new(typ);
        c.arg = arg;
        c
    }
    pub fn with_res(typ: CallType, res: i64) -> Call {
        let mut c = Call::new(typ);
        c.res = res;
        c
    }
    pub fn with_name(typ: CallType, name: &str) -> Call {
        let mut c = Call::new(typ);
        c.name = name.to_string();
        c
    }
    pub fn with_arg_res(typ: CallType, arg: i32, res: i64) -> Call {
        let mut c = Call::with_arg(typ, arg);
        c.res = res;
        c
    }
    pub fn with_name_val(typ: CallType, name: &str, val: i32) -> Call {
        let mut c = Call::with_name(typ, name);
        c.val = val;
        c
    }

    // Named constructors mirroring the C++ subclasses.
    pub fn init() -> Call { Call::new(CallType::Init) }
    pub fn reset() -> Call { Call::new(CallType::Reset) }
    pub fn set(name: &str, val: i32) -> Call { Call::with_name_val(CallType::Set, name, val) }
    pub fn configure(name: &str) -> Call { Call::with_name(CallType::Configure, name) }
    pub fn add_lit(lit: i32) -> Call { Call::with_arg(CallType::Add, lit) }
    pub fn constrain_lit(lit: i32) -> Call { Call::with_arg(CallType::Constrain, lit) }
    pub fn assume_lit(lit: i32) -> Call { Call::with_arg(CallType::Assume, lit) }
    pub fn solve_res(res: i64) -> Call { Call::with_res(CallType::Solve, res) }
    pub fn simplify_call(rounds: i32, res: i64) -> Call { Call::with_arg_res(CallType::Simplify, rounds, res) }
    pub fn val_call(lit: i32, res: i64) -> Call { Call::with_arg_res(CallType::Val, lit, res) }

    pub fn keyword(&self) -> &'static str {
        self.typ.keyword()
    }

    pub fn basic_type(&self) -> bool { self.typ.flags().basic }
    pub fn lit_type(&self) -> bool { self.typ.flags().lit }
    pub fn mock_type(&self) -> bool { self.typ.flags().mock }
    pub fn replay_type(&self) -> bool { self.typ.flags().replay }
    pub fn observe_type(&self) -> bool { self.typ.flags().observe }
    pub fn propagator_type(&self) -> bool {
        self.replay_type() || self.mock_type() || self.observe_type()
    }
    pub fn during_type(&self) -> bool { self.propagator_type() }
    pub fn init_type(&self) -> bool { self.typ.flags().init }
    pub fn always_type(&self) -> bool { self.typ.flags().always }
    pub fn extendmap_type(&self) -> bool { self.typ.flags().extendmap }
    pub fn clausal_type(&self) -> bool { self.typ.flags().clausal }
    pub fn matching_type(&self) -> bool { self.typ.flags().matching }
    pub fn config_type(&self) -> bool { self.always_type() || self.typ.flags().config }
    pub fn before_type(&self) -> bool { self.always_type() || self.typ.flags().before }
    pub fn process_type(&self) -> bool { self.typ.flags().process }
    pub fn after_type(&self) -> bool { self.always_type() || self.typ.flags().after }

    /// Clone with 'executed' reset, as a fresh copy for re-execution.
    pub fn fresh_copy(&self) -> Call {
        let mut c = self.clone();
        c.executed = false;
        c
    }

    /// Trace line for this call ('Call::print' in C++).  `replay` selects
    /// the 'connect'/'disconnect' propagator name.
    pub fn to_line(&self, replay: bool) -> String {
        if self.typ == CallType::NotifyAssignment && self.batch {
            return format!("notify_assignment_batch {}", self.val);
        }
        let kw = self.keyword();
        match self.typ {
            CallType::Set => format!("set {} {}", self.name, self.val),
            CallType::Configure => format!("configure {}", self.name),
            CallType::Limit => format!("limit {} {}", self.name, self.large_val),
            CallType::Optimize | CallType::MaxAlloc | CallType::Terminate =>
                format!("{} {}", kw, self.val),
            CallType::Add | CallType::Constrain | CallType::Assume
            | CallType::Phase | CallType::UnPhase | CallType::Resize
            | CallType::DeclareVars | CallType::Observe | CallType::UnObserve
            | CallType::IsWitness | CallType::Observed | CallType::IsDecision
            | CallType::ForceBacktrack | CallType::ForceUnassign
            | CallType::Freeze | CallType::Melt | CallType::CbAddClause
            | CallType::CbPropagate | CallType::CbDecide
            | CallType::NotifyAssignment => format!("{} {}", kw, self.arg),
            CallType::Solve | CallType::Lookahead | CallType::Propagate =>
                format!("{} {}", kw, self.res),
            CallType::Simplify | CallType::Cubing =>
                format!("{} {} {}", kw, self.arg, self.res),
            CallType::Val | CallType::Flip | CallType::Flippable
            | CallType::Fixed | CallType::Failed | CallType::Frozen =>
                format!("{} {} {}", kw, self.arg, self.res),
            CallType::Lemma => {
                if self.arg != 0 {
                    format!("lemma {}", self.arg)
                } else {
                    format!("lemma 0 {} {}", self.extra, self.val)
                }
            }
            CallType::Force => format!("force {} {} {}", self.arg, self.extra, self.val),
            CallType::Decide => format!("decide {} {}", self.arg, self.val),
            CallType::CbHasClause => format!("{} {} {}", kw, self.res, self.val),
            CallType::CbAddReason => format!("{} {} {}", kw, self.arg, self.val),
            CallType::CbCheckModel => format!("{} {}", kw, self.res),
            CallType::NotifyBacktrack | CallType::NotifyLevel =>
                format!("{} {}", kw, self.val),
            CallType::Connect | CallType::Disconnect => format!(
                "{} {}",
                kw,
                if replay { "replay-propagator" } else { "mock-propagator" }
            ),
            CallType::TraceProof | CallType::ReadSolution | CallType::WriteExtension =>
                format!("{} {}", kw, self.name),
            CallType::ReadDimacs | CallType::WriteDimacs =>
                format!("{} {} {}", kw, self.name, self.arg),
            _ => kw.to_string(),
        }
    }
}

/*------------------------------------------------------------------------*/
// Variable mapping ('struct ExtendMap' in C++).

#[derive(Clone, Debug, Default)]
pub struct ExtendMap {
    pub factor_check: bool,
    pub map: Vec<i32>,
}

impl ExtendMap {
    pub fn new() -> ExtendMap {
        ExtendMap { factor_check: true, map: vec![0] }
    }

    pub fn extend_map_to(&mut self, arg: i32) {
        if self.map.is_empty() {
            self.map.push(0);
        }
        if arg == 0 {
            return;
        }
        let a = arg.unsigned_abs() as usize;
        if a < self.map.len() {
            return;
        }
        self.map.resize(a + 1, 0);
    }

    /// Mirror 'declare_more_variables' by `diff` without calling it.
    pub fn extend_map_by(&mut self, solver: &mut Solver, diff: i32) {
        debug_assert!(diff >= 0);
        if self.map.is_empty() {
            self.map.push(0);
        }
        if diff == 0 {
            return;
        }
        let max_var = solver.vars();
        self.map.reserve((max_var + diff) as usize);
        for i in 1..=diff {
            self.map.push(max_var + i);
        }
    }

    pub fn map_arg(&mut self, solver: &mut Solver, arg: i32, declare_new_var: bool) -> i32 {
        let abs_arg = arg.unsigned_abs() as i32;
        let sign = if arg > 0 { 1 } else { -1 };
        if abs_arg == 0 {
            return 0;
        }
        let map_size = self.map.len() as i32;
        let already = abs_arg < map_size && self.map[abs_arg as usize] != 0;
        if already {
            return self.map[abs_arg as usize] * sign;
        }
        if declare_new_var {
            self.extend_map_to(abs_arg);
            self.map[abs_arg as usize] = if self.factor_check {
                solver.declare_one_more_variable()
            } else {
                solver.vars() + 1
            };
            return self.map[abs_arg as usize] * sign;
        }
        let max_var = solver.vars();
        let diff = abs_arg + map_size + 1;
        sign * (max_var + diff)
    }
}

/*------------------------------------------------------------------------*/
// DIMACS / model helpers (pure parts).

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DimacsFormula {
    pub nvars: usize,
    pub clauses: Vec<Vec<i32>>,
}

/// Parse DIMACS CNF text.  Comments ('c ...') and the trailer ('% ...')
/// are ignored, clauses may span lines, and an optional 'p cnf' header
/// is validated (declared variable bounds and clause count).
pub fn parse_dimacs(text: &str) -> Result<DimacsFormula, String> {
    let mut declared_vars: Option<usize> = None;
    let mut declared_clauses: Option<usize> = None;
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    let mut current: Vec<i32> = Vec::new();
    let mut max_var = 0usize;
    for (ln, line) in text.lines().enumerate() {
        let mut toks = line.split_whitespace().peekable();
        match toks.peek() {
            None => continue,
            Some(&"c") | Some(&"%") => continue,
            Some(&"p") => {
                let rest: Vec<&str> = toks.collect();
                if rest.len() != 4 || rest[1] != "cnf" {
                    return Err(format!("{}: invalid 'p cnf' header", ln + 1));
                }
                declared_vars = Some(rest[2].parse::<usize>().map_err(|_| format!("{}: invalid header variable count", ln + 1))?);
                declared_clauses = Some(rest[3].parse::<usize>().map_err(|_| format!("{}: invalid header clause count", ln + 1))?);
                continue;
            }
            _ => {}
        }
        for tok in line.split_whitespace() {
            if tok == "%" {
                break;
            }
            let v: i32 = tok.parse().map_err(|_| format!("{}: invalid literal '{}'", ln + 1, tok))?;
            if v == i32::MIN {
                return Err(format!("{}: invalid literal '{}'", ln + 1, tok));
            }
            if v == 0 {
                clauses.push(std::mem::take(&mut current));
            } else {
                max_var = max_var.max(v.unsigned_abs() as usize);
                current.push(v);
            }
        }
    }
    if !current.is_empty() {
        return Err("unterminated clause at end of DIMACS input".to_string());
    }
    if let Some(nv) = declared_vars {
        if max_var > nv {
            return Err(format!("literal variable {} exceeds declared {} variables", max_var, nv));
        }
    }
    if let (Some(nc), true) = (declared_clauses, declared_clauses.map_or(false, |c| c != 0)) {
        if clauses.len() != nc {
            return Err(format!("expected {} clauses, got {}", nc, clauses.len()));
        }
    }
    Ok(DimacsFormula {
        nvars: declared_vars.unwrap_or(max_var),
        clauses,
    })
}

/// Index of the first clause falsified by `assignment` (indexed by
/// variable, element 0 unused; missing entries count as false), or
/// `None` if the assignment satisfies every clause.
pub fn check_model(clauses: &[Vec<i32>], assignment: &[bool]) -> Option<usize> {
    let val = |lit: i32| -> bool {
        let v = lit.unsigned_abs() as usize;
        let b = assignment.get(v).copied().unwrap_or(false);
        if lit < 0 { !b } else { b }
    };
    clauses.iter().position(|c| !c.iter().any(|&l| val(l)))
}

/// Whether `assignment` satisfies every clause.
pub fn model_satisfies(clauses: &[Vec<i32>], assignment: &[bool]) -> bool {
    check_model(clauses, assignment).is_none()
}

/// Assignment (signed literals, one per variable occurring in the
/// clauses) obtained from a satisfying model by greedily flipping
/// variables to false whenever all clauses stay satisfied.
pub fn shrink_model(clauses: &[Vec<i32>], assignment: &[bool]) -> Vec<i32> {
    let mut max_var = 0usize;
    for c in clauses {
        for &l in c {
            max_var = max_var.max(l.unsigned_abs() as usize);
        }
    }
    let mut a: Vec<bool> = (0..=max_var).map(|v| assignment.get(v).copied().unwrap_or(false)).collect();
    for v in 1..=max_var {
        if a[v] {
            a[v] = false;
            if !model_satisfies(clauses, &a) {
                a[v] = true;
            }
        }
    }
    (1..=max_var).map(|v| if a[v] { v as i32 } else { -(v as i32) }).collect()
}

/// Greedily remove clauses while `predicate` keeps holding (1-minimal
/// formula shrinking, as used by trace shrinking on clause level).
pub fn shrink_formula<F: FnMut(&[Vec<i32>]) -> bool>(
    clauses: &[Vec<i32>],
    predicate: &mut F,
) -> Vec<Vec<i32>> {
    let mut kept: Vec<Vec<i32>> = clauses.to_vec();
    let mut i = 0;
    while i < kept.len() {
        let mut trial = kept.clone();
        trial.remove(i);
        if predicate(&trial) {
            kept = trial;
        } else {
            i += 1;
        }
    }
    kept
}

/// Solve `clauses` under `assumptions` incrementally and model-check
/// the result.  Returns `(status, model)` with status 10/20/0 and, for
/// status 10, a signed-literal model over all variables occurring in
/// the clauses or assumptions.
pub fn solve_with_assumptions(clauses: &[Vec<i32>], assumptions: &[i32]) -> (i32, Vec<i32>) {
    let mut solver = Solver::new();
    let mut max_var = 0i32;
    for clause in clauses {
        for &l in clause {
            max_var = max_var.max(l.unsigned_abs() as i32);
        }
        solver.clause(clause);
    }
    for &a in assumptions {
        if a != 0 {
            max_var = max_var.max(a.unsigned_abs() as i32);
            solver.assume(a);
        }
    }
    let res = solver.solve();
    if res != 10 {
        return (res, Vec::new());
    }
    let mut model = Vec::new();
    let mut assignment = vec![false; max_var as usize + 1];
    for v in 1..=max_var {
        let lit = solver.val(v, true);
        assignment[v as usize] = lit > 0;
        model.push(lit);
    }
    debug_assert!(model_satisfies(clauses, &assignment));
    (res, model)
}

/*------------------------------------------------------------------------*/
// The trace ('class Trace' in C++): a sequence of calls plus the
// generation state.

#[derive(Clone, Debug, Default)]
pub struct Trace {
    pub id: i64,
    pub seed: u64,
    pub calls: Vec<Call>,
    /// Parser warnings collected while reading this trace.
    pub warnings: Vec<String>,
    in_connection: bool,
    observed_vars: Vec<i32>,
}

impl Trace {
    pub fn new(id: i64, seed: u64) -> Trace {
        Trace { id, seed, calls: Vec::new(), warnings: Vec::new(), in_connection: false, observed_vars: Vec::new() }
    }

    pub fn size(&self) -> usize {
        self.calls.len()
    }
    pub fn is_empty(&self) -> bool {
        self.calls.is_empty()
    }
    pub fn get(&self, i: usize) -> &Call {
        &self.calls[i]
    }

    pub fn vars(&self) -> i32 {
        let mut res = 0i32;
        for c in &self.calls {
            if c.lit_type() {
                res = res.max(c.arg.unsigned_abs() as i32);
            }
        }
        res
    }
    pub fn clauses(&self) -> i64 {
        self.calls.iter().filter(|c| c.clausal_type() && c.arg == 0).count() as i64
    }
    pub fn literals(&self) -> i64 {
        self.calls.iter().filter(|c| c.clausal_type() && c.arg != 0).count() as i64
    }
    pub fn phases(&self) -> i64 {
        let mut res = 0i64;
        let mut last = true;
        for c in &self.calls {
            if last
                && !matches!(c.typ, CallType::Val | CallType::Flip | CallType::Flippable | CallType::Failed | CallType::Frozen | CallType::Reset)
            {
                res += 1;
                last = false;
            }
            if c.process_type() {
                last = true;
            }
        }
        res
    }

    fn push(&mut self, c: Call) {
        self.calls.push(c);
    }

    /// 'push_back(random, call)': append and, in '--violate' mode,
    /// append a randomly violating call afterwards.
    fn push_rand(&mut self, random: &mut Random, mob: &Mobical, c: Call) {
        self.calls.push(c);
        if mob.force.violate {
            self.generate_violating(random, mob);
        }
    }

    pub fn first_option(&self) -> usize {
        for (i, c) in self.calls.iter().enumerate() {
            if c.typ == CallType::Set {
                return i;
            }
        }
        self.calls.len()
    }

    pub fn last_option(&self) -> usize {
        let mut i = 0;
        while i < self.calls.len() {
            let t = self.calls[i].typ;
            if t == CallType::Init || t == CallType::Set {
                i += 1;
            } else {
                break;
            }
        }
        i
    }

    fn find_option_by_prefix(&self, name: &str) -> Option<usize> {
        let last = self.last_option();
        let mut res: Option<usize> = None;
        for i in self.first_option()..last {
            let c = &self.calls[i];
            if let Some(r) = res {
                if self.calls[r].name.len() < c.name.len() {
                    continue;
                }
            }
            if name.starts_with(&c.name) {
                res = Some(i);
            }
        }
        res
    }

    fn find_option_by_name(&self, name: &str) -> Option<usize> {
        let last = self.last_option();
        let mut res = None;
        for i in self.first_option()..last {
            if self.calls[i].name == name {
                res = Some(i);
            }
        }
        res
    }

    /// Whether generating option `name` should be suppressed
    /// ('Trace::ignore_option').
    fn ignore_option(&self, name: &str, max_var: i32) -> bool {
        if name == "checkfrozen" || name == "terminateint" {
            return true;
        }
        if max_var > Size::Small.value() && name == "reduce" {
            return true;
        }
        if let Some(i) = self.find_option_by_prefix(name) {
            let c = &self.calls[i];
            if c.name.len() < name.len() && c.val == 0 {
                return true;
            }
        }
        false
    }

    fn option_high_value(name: &str, def: i32, hi: i32) -> i64 {
        match name {
            "walkmaxeff" | "walkmineff" => def as i64,
            "elimboundmax" | "elimboundmin" => 256,
            _ => hi as i64,
        }
    }

    /*-------------------------- printing --------------------------*/

    /// Trace text ('Trace::print'): seed/status header comments, then
    /// numbered calls.  `code` is 0 for ok, 1..6 for C++ failure kinds.
    pub fn to_text(&self, code: i32, replay: bool) -> String {
        self.to_text_with_records(code, replay, None)
    }

    /// 'Trace::print' with the MOBICAL_MEMORY / MOBICAL_TERMINATE
    /// annotations and backtrace footers (upstream prints a
    /// demangled C++ backtrace there; this subset prints the
    /// captured Rust backtrace, one '# ' line per frame line; the
    /// leak footer is unreachable in the subset as every tracked
    /// allocation is freed by 'reset', see the header comment).
    pub fn to_text_with_records(&self, code: i32, replay: bool, mob: Option<&Mobical>) -> String {
        let mut out = String::new();
        if self.seed != 0 {
            out.push_str(&format!("# seed: {}\n", self.seed));
        }
        match code {
            1 => out.push_str("# status: exited with error or assertion thrown (1 / SIGABRT)\n"),
            2 => out.push_str("# status: resource limit reached (2 / SIGXCPU)\n"),
            3 => out.push_str("# status: forced bad allocation lead to crash / assertion (3 / SIGUSR1)\n"),
            4 => out.push_str("# status: solver was destructed, but memory leaked (4 / SIGUSR2)\n"),
            5 => out.push_str("# status: termination request lead to crash / assertion (5 / SIGTSTP)\n"),
            6 => out.push_str("# status: unknown signal was raised (6)\n"),
            _ => {
                out.push_str("# ---------------------------------------------------------------\n");
                out.push_str(&format!("# status: ok, exited with code {}\n", code));
                out.push_str("#\n");
                for _ in 0..20 {
                    out.push_str("# WARNING: THIS TRACE PROBABLY HAS NOTHING TO DEBUG (SPURIOUS)\n");
                }
                out.push_str("#\n");
                out.push_str("# ---------------------------------------------------------------\n");
            }
        }
        let rec = |sel: fn(&Mobical) -> i64| mob.map(sel).unwrap_or(0);
        let bad_alloc_idx = rec(|m| m.bad_alloc_call_index);
        for (i, c) in self.calls.iter().enumerate() {
            let one_based = i as i64 + 1;
            if let Some(m) = mob {
                if m.leak_alloc_call_index != 0 && m.leak_alloc_call_index == one_based {
                    out.push_str("# V---------------------------------------------------------------------- leak alloc: leaked allocation\n");
                }
                if m.bad_alloc_call_index == one_based && one_based != 0 {
                    out.push_str("# V---------------------------------------------------------------------- bad alloc: failed allocation\n");
                }
                if m.bad_alloc_signal_call_index == one_based && one_based != 0 {
                    out.push_str("# V---------------------------------------------------------------------- bad alloc: crashed / assertion\n");
                }
                if m.terminate_call_index == one_based && one_based != 0 {
                    out.push_str("# V---------------------------------------------------------------------- terminate: termination requested\n");
                }
                if m.terminate_signal_call_index == one_based && one_based != 0 {
                    out.push_str("# V---------------------------------------------------------------------- terminate: crashed / assertion\n");
                }
            }
            out.push_str(&format!("{} {}", i, c.to_line(replay)));
            if bad_alloc_idx != 0 && bad_alloc_idx < one_based && c.typ != CallType::Reset {
                out.push_str(" # <----------- ignored");
            }
            out.push('\n');
        }
        if let Some(m) = mob {
            fn push_stack(out: &mut String, stack: &Option<String>) {
                if let Some(stack) = stack {
                    for line in stack.lines() {
                        out.push_str(&format!("# {}\n", line));
                    }
                }
            }
            if m.bad_alloc_call_index > 0 {
                out.push_str("# ---------------------------------------------------\n");
                out.push_str("# Memory was tried to be allocated here:\n");
                push_stack(&mut out, &m.memory_bad_alloc_stack);
                out.push_str("#\n");
            }
            if m.bad_alloc_signal_call_index > 0 {
                out.push_str("# ---------------------------------------------------\n");
                out.push_str("# A crash / assertion happened here:\n");
                push_stack(&mut out, &m.memory_bad_alloc_stack);
                out.push_str("#\n");
            }
            if m.terminate_call_index > 0 {
                out.push_str("# ---------------------------------------------------\n");
                out.push_str("# CaDiCal was tried to be terminated here:\n");
                push_stack(&mut out, &m.memory_terminate_stack);
                out.push_str("#\n");
            }
            if m.terminate_signal_call_index > 0 {
                out.push_str("# ---------------------------------------------------\n");
                out.push_str("# A crash / assertion happened here:\n");
                push_stack(&mut out, &m.memory_terminate_stack);
                out.push_str("#\n");
            }
        }
        out
    }

    pub fn write_path(&self, mob: &Mobical, path: &str, code: i32) -> Result<(), String> {
        let text = self.to_text_with_records(code, mob.donot.mock_propagator, Some(mob));
        if path == "-" {
            print!("{}", text);
            let _ = std::io::stdout().flush();
            Ok(())
        } else {
            std::fs::write(path, text).map_err(|e| format!("can not write '{}': {}", path, e))
        }
    }

    pub fn write_prefixed_seed(&self, mob: &Mobical, prefix: &str, code: i32) -> Result<String, String> {
        let path = format!("{}-{:020}.trace", prefix, self.seed);
        self.write_path(mob, &path, code)?;
        Ok(path)
    }

    /*-------------------------- generation --------------------------*/

    pub fn generate(&mut self, mob: &Mobical, id: i64, seed: u64) {
        self.id = id;
        self.seed = seed;
        self.calls.clear();
        self.in_connection = false;
        self.observed_vars.clear();
        let mut random = Random::from_seed(seed);

        // The MOBICAL_MEMORY / MOBICAL_TERMINATE draws of the C++
        // generator, in the same order; the calls are generated
        // only when the corresponding fuzzing is enabled (upstream
        // fuzzing builds; here the MOBICAL_MEMORY /
        // MOBICAL_TERMINATE environment, see the header).
        let mallocall = random.pick_int(0, 2);
        let mallocallsize = random.pick_log(100, 1_000_000);
        let leakallocall = random.pick_int(0, 2);
        let terminatecall = random.pick_int(0, 2);
        let terminatecallsize = random.pick_log(10, 10_000);

        if mob.bad_alloc && mallocall == 0 {
            let mut c = Call::new(CallType::MaxAlloc);
            c.val = mallocallsize as i32;
            self.push(c);
        }
        if mob.leak_alloc && leakallocall == 0 {
            self.push(Call::new(CallType::LeakAlloc));
        }
        if mob.terminator && terminatecall == 0 {
            let mut c = Call::new(CallType::Terminate);
            c.val = terminatecallsize as i32;
            self.push(c);
        }

        self.push(Call::init());

        let size = if mob.force.size != Size::NoSize {
            mob.force.size
        } else {
            match random.pick_int(1, 3) {
                1 => Size::Small,
                2 => Size::Medium,
                _ => Size::Big,
            }
        };

        self.generate_options(&mut random, mob, size);

        if mob.add_plain_after_options {
            self.push(Call::configure("plain"));
        }
        if mob.add_print_options {
            self.push(Call::new(CallType::PrintOptions));
        }

        let ncalls = if mob.force.phases < 0 { random.pick_int(1, 4) } else { mob.force.phases };
        let mut maxvars = 0i32;

        for _call in 0..ncalls {
            let range = match size {
                Size::Tiny => random.pick_int(1, Size::Tiny.value()),
                Size::Small => random.pick_int(1, Size::Small.value()),
                Size::Medium => random.pick_int(Size::Small.value() + 1, Size::Medium.value()),
                _ => random.pick_int(Size::Medium.value() + 1, Size::Big.value()),
            };
            let uniform = if random.generate_bool() {
                0
            } else {
                match size {
                    Size::Tiny | Size::NoSize => 0,
                    Size::Small => random.pick_int(3, 7),
                    Size::Medium => random.pick_int(3, 4),
                    Size::Big => random.pick_int(3, 3),
                }
            };
            let ratio = match uniform {
                4 => 9.931,
                5 => 21.117,
                6 => 43.37,
                7 => 87.79,
                _ => 4.267,
            };
            let nclauses = (range as f64 * ratio) as i32;
            let minvars = random.pick_int(1, maxvars + 1);
            maxvars = minvars + range;

            for _ in 0..nclauses {
                self.generate_queries(&mut random, mob);
                self.generate_resize(&mut random, mob, maxvars);
                self.generate_declare_more_variables(&mut random, mob);
                self.generate_declare_one_more_variable(&mut random, mob);
                self.generate_clause(&mut random, mob, minvars, maxvars, uniform);
            }

            self.generate_propagator(&mut random, mob, minvars, maxvars);
            self.generate_lemmas(&mut random, mob);
            self.generate_forces(&mut random, mob, minvars, maxvars);

            self.generate_constraint(&mut random, mob, minvars, maxvars, uniform);
            self.generate_assume(&mut random, mob, maxvars);
            self.generate_melt(&mut random, mob);
            self.generate_freeze(&mut random, mob, maxvars);
            self.generate_limits(&mut random, mob);
            self.generate_phase(&mut random, mob, maxvars);

            self.generate_process(&mut random, mob);

            self.generate_values(&mut random, mob, maxvars);
            self.generate_implied(&mut random, mob);
            if !self.in_connection {
                self.generate_flipped(&mut random, mob, maxvars);
            }
            self.generate_failed(&mut random, mob, maxvars);
            self.generate_conclude(&mut random, mob);
            self.generate_frozen(&mut random, mob, maxvars);
        }

        self.push(Call::reset());
    }

    fn generate_options(&mut self, random: &mut Random, mob: &Mobical, size: Size) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_options {
            return;
        }
        if random.generate_double() < 0.95 {
            self.push_rand(random, mob, Call::set("walk", 0));
        }
        if random.generate_double() < 0.8 {
            self.push_rand(random, mob, Call::set("check", 1));
        }
        if random.generate_double() < 0.1 {
            let configs = Config::begin();
            if !configs.is_empty() {
                let pos = random.pick_int(0, configs.len() as i32 - 1) as usize;
                self.push_rand(random, mob, Call::configure(configs[pos]));
            }
        }
        let fraction = random.generate_double();
        for o in crate::options::TABLE.iter() {
            if o.lo == o.hi {
                continue;
            }
            if matches!(o.name, "log" | "logpointer" | "verbose" | "quiet" | "check" | "walk") {
                continue;
            }
            if random.generate_double() < fraction {
                continue;
            }
            if self.ignore_option(o.name, size.value()) {
                continue;
            }
            let hi = Self::option_high_value(o.name, o.def, o.hi);
            let val = if (o.lo as i64) < hi {
                if random.generate_double() < 0.05 {
                    loop {
                        let v = random.pick_int(o.lo, hi as i32);
                        if v != o.def {
                            break v;
                        }
                    }
                } else {
                    let range = hi - o.lo as i64;
                    let mut log = 0i32;
                    while log < 30 && (1i64 << log) < range {
                        if random.generate_bool() {
                            break;
                        }
                        log += 1;
                    }
                    let range = if (1i64 << log) < range { 1i64 << log } else { range };
                    o.lo + random.pick_int(0, range as i32)
                }
            } else {
                o.lo
            };
            self.push_rand(random, mob, Call::set(o.name, val));
        }
        // Consume the log/logpointer/quiet/verbose draws of the C++
        // generator (LOGGING/QUIET conditional pushes are skipped).
        let _ = random.generate_bool();
        let _ = random.generate_bool();
        let _ = random.generate_bool();
        let _ = random.generate_bool();
    }

    fn generate_queries(&mut self, random: &mut Random, mob: &Mobical) {
        if random.generate_double() < 0.02 {
            self.push_rand(random, mob, Call::new(CallType::Vars));
        }
        if random.generate_double() < 0.02 {
            self.push_rand(random, mob, Call::new(CallType::Active));
        }
        if random.generate_double() < 0.02 {
            self.push_rand(random, mob, Call::new(CallType::Redundant));
        }
        if random.generate_double() < 0.02 {
            self.push_rand(random, mob, Call::new(CallType::Irredundant));
        }
    }

    fn generate_resize(&mut self, random: &mut Random, mob: &Mobical, max_var: i32) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_resize {
            return;
        }
        let new_max_var = random.pick_int(0, (1.1 * max_var as f64) as i32);
        self.push_rand(random, mob, Call::with_arg(CallType::Resize, new_max_var));
    }

    fn generate_declare_more_variables(&mut self, random: &mut Random, mob: &Mobical) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_declare_more_variables {
            return;
        }
        let n = random.pick_int(0, 100);
        self.push_rand(random, mob, Call::with_arg(CallType::DeclareVars, n));
    }

    fn generate_declare_one_more_variable(&mut self, random: &mut Random, mob: &Mobical) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_declare_one_more_variable {
            return;
        }
        self.push_rand(random, mob, Call::new(CallType::Declare));
    }

    fn generate_implied(&mut self, random: &mut Random, mob: &Mobical) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_implied {
            return;
        }
        self.push_rand(random, mob, Call::new(CallType::Implied));
    }

    fn generate_limits(&mut self, random: &mut Random, mob: &Mobical) {
        let limit = |trace: &mut Trace, random: &mut Random, name: &str, v: i64| {
            let mut c = Call::with_name(CallType::Limit, name);
            c.large_val = v;
            trace.push_rand(random, mob, c);
        };
        if random.generate_double() < 0.05 {
            let v = random.pick_log(0, 100_000) as i64;
            limit(self, random, "terminate", v);
        }
        if random.generate_double() < 0.05 {
            let v = random.pick_log(0, 10_000) as i64;
            limit(self, random, "conflicts", v);
        }
        if random.generate_double() < 0.05 {
            let v = random.pick_log(0, 10_000) as i64;
            limit(self, random, "decisions", v);
        }
        if random.generate_double() < 0.05 {
            let v = pick_log64(random, 0, 2 * i32::MAX as i64);
            limit(self, random, "ticks", v);
        }
        if random.generate_double() < 0.1 {
            let v = random.pick_int(0, 10) as i64;
            limit(self, random, "preprocessing", v);
        }
        if random.generate_double() < 0.05 {
            let v = random.pick_int(0, 1) as i64;
            limit(self, random, "localsearch", v);
        }
        if random.generate_double() < 0.02 {
            let v = random.pick_int(-31, 31);
            self.push_rand(random, mob, Call::with_name_val(CallType::Optimize, "", v));
        }
    }

    fn generate_clause(&mut self, random: &mut Random, mob: &Mobical, minvars: i32, maxvars: i32, uniform: i32) {
        let maxsize = maxvars - minvars + 1;
        let size = if uniform != 0 { uniform } else { pick_size(random, maxsize) };
        let mut clause: Vec<i32> = Vec::new();
        for _ in 0..size {
            let lit = pick_literal(random, minvars, maxvars, &clause);
            self.push_rand(random, mob, Call::add_lit(lit));
            clause.push(lit);
        }
        self.push_rand(random, mob, Call::add_lit(0));
    }

    fn generate_constraint(&mut self, random: &mut Random, mob: &Mobical, minvars: i32, maxvars: i32, uniform: i32) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_constraint {
            return;
        }
        let maxsize = maxvars - minvars + 1;
        let size = if uniform != 0 { uniform } else { pick_size(random, maxsize) };
        let mut clause: Vec<i32> = Vec::new();
        for _ in 0..size {
            let lit = pick_literal(random, minvars, maxvars, &clause);
            self.push_rand(random, mob, Call::constrain_lit(lit));
            clause.push(lit);
        }
        self.push_rand(random, mob, Call::constrain_lit(0));
        if random.generate_double() < 0.01 {
            return;
        }
        clause.clear();
        for _ in 0..size {
            let lit = pick_literal(random, minvars, maxvars, &clause);
            self.push_rand(random, mob, Call::constrain_lit(lit));
            clause.push(lit);
        }
        self.push_rand(random, mob, Call::constrain_lit(0));
    }

    fn generate_propagator(&mut self, random: &mut Random, mob: &Mobical, minvars: i32, maxvars: i32) {
        if !self.in_connection && random.pick_int(0, 999) >= mob.tracegen.generate_propagator {
            return;
        }
        if !self.in_connection {
            self.push_rand(random, mob, Call::new(CallType::Connect));
            self.in_connection = true;
        } else if random.generate_double() < 0.1 {
            self.observed_vars.clear();
            self.push_rand(random, mob, Call::new(CallType::Disconnect));
            self.in_connection = false;
            return;
        } else if random.generate_double() < 0.05 {
            self.observed_vars.clear();
            self.push_rand(random, mob, Call::new(CallType::Disconnect));
            self.push_rand(random, mob, Call::new(CallType::Connect));
        } else if random.generate_double() < 0.25 {
            let vars = std::mem::take(&mut self.observed_vars);
            let mut kept = Vec::new();
            for var in vars {
                if random.generate_double() < 0.1 {
                    self.push_rand(random, mob, Call::with_arg(CallType::UnObserve, var));
                } else {
                    kept.push(var);
                }
            }
            self.observed_vars = kept;
        } else if random.generate_double() < 0.05 {
            self.push_rand(random, mob, Call::new(CallType::ResetObserved));
        }
        if random.generate_double() < 0.03 {
            return;
        }
        let diff = maxvars - minvars;
        for idx in minvars..=maxvars {
            if random.generate_double() < 0.4 {
                continue;
            }
            let lit = if random.generate_bool() { -idx } else { idx };
            self.push_rand(random, mob, Call::with_arg(CallType::Observe, lit));
            self.observed_vars.push(lit.unsigned_abs() as i32);
        }
        for idx in (maxvars + 1)..=(maxvars + 2 * diff) {
            if random.generate_double() < 0.8 {
                continue;
            }
            let lit = if random.generate_bool() { -idx } else { idx };
            self.push_rand(random, mob, Call::with_arg(CallType::Observe, lit));
            self.observed_vars.push(lit.unsigned_abs() as i32);
        }
    }

    fn generate_forces(&mut self, random: &mut Random, mob: &Mobical, minvars: i32, maxvars: i32) {
        if !self.in_connection || random.pick_int(0, 999) >= mob.tracegen.generate_forces {
            return;
        }
        let diff = maxvars - minvars;
        for t in 0..MOCK_FORCE_COUNT {
            if random.generate_double() < 0.1 {
                continue;
            }
            for _ in 0..diff {
                if random.generate_double() < 0.1 {
                    break;
                }
                let idx = random.pick_int(minvars, maxvars);
                let lit = if random.generate_bool() { -idx } else { idx };
                let delay = random.pick_int(0, 50);
                let mut c = Call::with_arg(CallType::Force, lit);
                c.extra = t;
                c.val = delay;
                self.push_rand(random, mob, c);
            }
        }
    }

    fn generate_lemmas(&mut self, random: &mut Random, mob: &Mobical) {
        if !self.in_connection || self.observed_vars.is_empty() {
            return;
        }
        let ovars = self.observed_vars.len() as i32;
        if random.generate_double() >= 0.05 {
            let n = random.pick_int(50, 170);
            for _ in 0..n {
                let idx = random.pick_int(0, ovars - 1) as usize;
                let var = self.observed_vars[idx];
                let lit = if random.generate_bool() { -var } else { var };
                let delay = random.pick_int(0, 50);
                let mut c = Call::with_arg(CallType::Decide, lit);
                c.val = delay;
                self.push_rand(random, mob, c);
            }
        }
        if random.generate_double() >= 0.05 {
            let n = random.pick_int(30, 175);
            for _ in 0..n {
                let mut lemmatype = 3; // EAGER
                if random.generate_double() < 0.1 {
                    lemmatype = 0;
                }
                if random.generate_double() < 0.2 {
                    lemmatype = 2;
                }
                if random.generate_double() < 0.6 {
                    lemmatype = 1;
                }
                let delay = random.pick_int(0, 50);
                let count = pick_size(random, ovars);
                let mut picked = vec![false; ovars as usize];
                for _ in 0..count {
                    let mut idx;
                    loop {
                        idx = random.pick_int(0, ovars - 1) as usize;
                        if !picked[idx] {
                            break;
                        }
                    }
                    picked[idx] = true;
                    let var = self.observed_vars[idx];
                    let lit = if random.generate_bool() { -var } else { var };
                    let mut c = Call::with_arg(CallType::Lemma, lit);
                    c.extra = lemmatype;
                    self.push_rand(random, mob, c);
                }
                if random.generate_double() < 0.1 {
                    let idx = random.pick_int(0, ovars - 1) as usize;
                    let var = self.observed_vars[idx];
                    let lit = if random.generate_bool() { -var } else { var };
                    let mut c = Call::with_arg(CallType::Lemma, lit);
                    c.extra = lemmatype;
                    self.push_rand(random, mob, c);
                }
                let mut c = Call::with_arg(CallType::Lemma, 0);
                c.extra = lemmatype;
                c.val = delay;
                self.push_rand(random, mob, c);
            }
        }
    }

    fn generate_assume(&mut self, random: &mut Random, mob: &Mobical, vars: i32) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_assume {
            return;
        }
        let count = if random.generate_bool() { 1 } else { random.pick_int(1, vars + 1) };
        let max_vars = vars + 2;
        let mut picked = vec![false; max_vars as usize + 1];
        for _ in 0..count {
            let mut idx;
            loop {
                idx = random.pick_int(1, max_vars) as usize;
                if !picked[idx] {
                    break;
                }
            }
            picked[idx] = true;
            let lit = if random.generate_bool() { -(idx as i32) } else { idx as i32 };
            self.push_rand(random, mob, Call::assume_lit(lit));
        }
        if random.generate_double() < 0.01 {
            self.push_rand(random, mob, Call::new(CallType::ResetAssumptions));
        }
        if random.generate_double() < 0.1 {
            let idx = random.pick_int(1, max_vars);
            let lit = if random.generate_bool() { -idx } else { idx };
            self.push_rand(random, mob, Call::assume_lit(lit));
        }
    }

    fn extra_var(&self, random: &mut Random, vars: i32) -> (i32, i32) {
        let lo = vars + 1;
        let hi = (((vars as f64) * 1.5) as i32 + 1).max(lo);
        let idx = random.pick_int(lo, hi);
        let lit = if random.generate_bool() { -idx } else { idx };
        (idx, lit)
    }

    fn generate_values(&mut self, random: &mut Random, mob: &Mobical, vars: i32) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_values {
            return;
        }
        let fraction = random.generate_double();
        for idx in 1..=vars {
            if fraction < random.generate_double() {
                continue;
            }
            let lit = if random.generate_bool() { -idx } else { idx };
            let strict = random.generate_bool() as i64;
            self.push_rand(random, mob, Call::val_call(lit, strict));
        }
        if random.generate_double() < 0.1 {
            let (_, lit) = self.extra_var(random, vars);
            self.push_rand(random, mob, Call::val_call(lit, 1));
        }
    }

    fn generate_flipped(&mut self, random: &mut Random, mob: &Mobical, vars: i32) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_flipped {
            return;
        }
        let fraction = random.generate_double();
        for idx in 1..=vars {
            if fraction < random.generate_double() {
                continue;
            }
            let lit = if random.generate_bool() { -idx } else { idx };
            if random.generate_double() < 0.5 {
                self.push_rand(random, mob, Call::with_arg(CallType::Flippable, lit));
            } else {
                self.push_rand(random, mob, Call::with_arg(CallType::Flip, lit));
            }
        }
        if random.generate_double() < 0.1 {
            let (_, lit) = self.extra_var(random, vars);
            if random.generate_double() < 0.5 {
                self.push_rand(random, mob, Call::with_arg(CallType::Flippable, lit));
            } else {
                self.push_rand(random, mob, Call::with_arg(CallType::Flip, lit));
            }
        }
    }

    fn generate_failed(&mut self, random: &mut Random, mob: &Mobical, vars: i32) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_failed {
            return;
        }
        let fraction = random.generate_double();
        for idx in 1..=vars {
            if fraction < random.generate_double() {
                continue;
            }
            let lit = if random.generate_bool() { -idx } else { idx };
            self.push_rand(random, mob, Call::with_arg(CallType::Failed, lit));
        }
        if random.generate_double() < 0.05 {
            let (_, lit) = self.extra_var(random, vars);
            self.push_rand(random, mob, Call::with_arg(CallType::Failed, lit));
        }
    }

    fn generate_conclude(&mut self, random: &mut Random, mob: &Mobical) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_conclude {
            return;
        }
        self.push_rand(random, mob, Call::new(CallType::Conclude));
    }

    fn generate_frozen(&mut self, random: &mut Random, mob: &Mobical, vars: i32) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_frozen {
            return;
        }
        let fraction = random.generate_double();
        for idx in 1..=vars {
            if fraction < random.generate_double() {
                continue;
            }
            let lit = if random.generate_bool() { -idx } else { idx };
            self.push_rand(random, mob, Call::with_arg(CallType::Frozen, lit));
        }
        if random.generate_double() < 0.05 {
            let (_, lit) = self.extra_var(random, vars);
            self.push_rand(random, mob, Call::with_arg(CallType::Frozen, lit));
        }
    }

    fn generate_phase(&mut self, random: &mut Random, mob: &Mobical, vars: i32) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_phase {
            return;
        }
        let fraction = random.generate_double();
        for idx in 1..=vars {
            if fraction < random.generate_double() {
                continue;
            }
            let lit = if random.generate_bool() { -idx } else { idx };
            if random.generate_double() < 0.05 {
                self.push_rand(random, mob, Call::with_arg(CallType::UnPhase, lit));
            } else {
                self.push_rand(random, mob, Call::with_arg(CallType::Phase, lit));
            }
        }
        if random.generate_double() < 0.05 {
            let (_, lit) = self.extra_var(random, vars);
            if random.generate_double() < 0.05 {
                self.push_rand(random, mob, Call::with_arg(CallType::UnPhase, lit));
            } else {
                self.push_rand(random, mob, Call::with_arg(CallType::Phase, lit));
            }
        }
    }

    fn generate_melt(&mut self, random: &mut Random, mob: &Mobical) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_melt {
            return;
        }
        let m = self.vars();
        let mut candidates: Vec<i32> = Vec::new();
        if mob.force.violate {
            for i in 1..=m {
                candidates.push(i);
            }
        } else {
            let mut frozen = vec![0i64; m as usize + 1];
            for c in &self.calls {
                if c.typ == CallType::Melt {
                    let idx = c.arg.unsigned_abs() as usize;
                    if idx >= 1 && idx <= m as usize && frozen[idx] > 0 {
                        frozen[idx] -= 1;
                    }
                } else if c.typ == CallType::Freeze {
                    let idx = c.arg.unsigned_abs() as usize;
                    if idx >= 1 && idx <= m as usize {
                        frozen[idx] += 1;
                    }
                }
            }
            for i in 1..=m {
                if frozen[i as usize] != 0 {
                    candidates.push(i);
                }
            }
        }
        let fraction = random.generate_double() * 0.4;
        for idx in candidates {
            if random.generate_double() <= fraction {
                continue;
            }
            let lit = if random.generate_bool() { -idx } else { idx };
            self.push_rand(random, mob, Call::with_arg(CallType::Melt, lit));
        }
    }

    fn generate_freeze(&mut self, random: &mut Random, mob: &Mobical, vars: i32) {
        if random.pick_int(0, 999) >= mob.tracegen.generate_freeze {
            return;
        }
        let fraction = random.generate_double() * 0.5;
        for idx in 1..=vars {
            if random.generate_double() <= fraction {
                continue;
            }
            let lit = if random.generate_bool() { -idx } else { idx };
            self.push_rand(random, mob, Call::with_arg(CallType::Freeze, lit));
        }
    }

    fn generate_process(&mut self, random: &mut Random, mob: &Mobical) {
        if mob.add_dump_before_solve {
            self.push(Call::new(CallType::Dump));
        }
        let fraction = random.generate_double();
        if fraction < 0.6 {
            self.push_rand(random, mob, Call::solve_res(0));
        } else if fraction > 0.99 {
            let depth = random.pick_int(0, 10);
            let min_depth = random.pick_int(0, 10);
            self.push_rand(random, mob, Call::with_arg_res(CallType::Cubing, depth, min_depth as i64));
        } else if fraction > 0.9 {
            self.push_rand(random, mob, Call::with_res(CallType::Lookahead, 0));
        } else if fraction > 0.8 {
            self.push_rand(random, mob, Call::with_res(CallType::Propagate, 0));
        } else {
            let rounds = random.pick_int(0, 10);
            self.push_rand(random, mob, Call::simplify_call(rounds, 0));
        }
        if mob.add_stats_after_solve {
            self.push(Call::new(CallType::Stats));
        }
    }

    /// '--violate' mode: append one randomly chosen (often contract
    /// violating) call.  The fall-through structure of the C++ switch
    /// is preserved for the cases that generate nothing themselves.
    fn generate_violating(&mut self, random: &mut Random, mob: &Mobical) {
        debug_assert!(mob.force.violate);
        if random.pick_int(0, 999) >= mob.tracegen.generate_violate {
            return;
        }
        let picked = random.pick_int(0, CallType::InvalidType as i32 - 1);
        let typ = call_type_from_index(picked);
        let small = Size::Small.value();
        match typ {
            // C++ fall-through: INIT / RESET generate a SET call.
            CallType::Init | CallType::Reset | CallType::Set => {
                let n = crate::options::TABLE.len() as i32;
                let o = crate::options::TABLE[random.pick_int(0, n - 2) as usize];
                let v = self.violating_option_value(random, o.name, o.def, o.lo, o.hi);
                self.push(Call::set(o.name, v));
            }
            CallType::Configure => {
                let configs = Config::begin();
                let pos = random.pick_int(0, configs.len() as i32 - 1) as usize;
                self.push(Call::configure(configs[pos]));
            }
            CallType::PrintOptions => self.push(Call::new(CallType::PrintOptions)),
            CallType::Vars => self.push(Call::new(CallType::Vars)),
            CallType::Active => self.push(Call::new(CallType::Active)),
            CallType::Redundant => self.push(Call::new(CallType::Redundant)),
            CallType::Irredundant => self.push(Call::new(CallType::Irredundant)),
            CallType::Resize => self.push(Call::with_arg(CallType::Resize, random.pick_int(0, small))),
            CallType::Declare => self.push(Call::new(CallType::Declare)),
            CallType::DeclareVars => self.push(Call::with_arg(CallType::DeclareVars, random.pick_int(0, small))),
            CallType::Phase => self.push(Call::with_arg(CallType::Phase, random.pick_int(0, small))),
            CallType::UnPhase => self.push(Call::with_arg(CallType::UnPhase, random.pick_int(0, small))),
            CallType::Add => self.push(Call::add_lit(random.pick_int(0, small))),
            CallType::Assume => self.push(Call::assume_lit(random.pick_int(0, small))),
            CallType::Constrain => self.push(Call::constrain_lit(random.pick_int(0, small))),
            CallType::ResetAssumptions => self.push(Call::new(CallType::ResetAssumptions)),
            CallType::Solve => self.push(Call::solve_res(0)),
            CallType::Simplify => self.push(Call::simplify_call(random.pick_int(0, 10), 0)),
            CallType::Lookahead => self.push(Call::with_res(CallType::Lookahead, 0)),
            CallType::Cubing => {
                let d = random.pick_int(0, 10);
                let md = random.pick_int(0, 10);
                self.push(Call::with_arg_res(CallType::Cubing, d, md as i64));
            }
            CallType::Propagate => self.push(Call::with_res(CallType::Propagate, 0)),
            CallType::Val => self.push(Call::val_call(random.pick_int(0, small), 0)),
            CallType::Flip => self.push(Call::with_arg(CallType::Flip, random.pick_int(0, small))),
            CallType::Flippable => self.push(Call::with_arg(CallType::Flippable, random.pick_int(0, small))),
            CallType::Failed => self.push(Call::with_arg(CallType::Failed, random.pick_int(0, small))),
            CallType::Fixed => self.push(Call::with_arg(CallType::Fixed, random.pick_int(0, small))),
            CallType::Implied => self.push(Call::new(CallType::Implied)),
            CallType::Freeze => self.push(Call::with_arg(CallType::Freeze, random.pick_int(0, small))),
            CallType::Frozen => self.push(Call::with_arg(CallType::Frozen, random.pick_int(0, small))),
            CallType::Melt => self.push(Call::with_arg(CallType::Melt, random.pick_int(0, small))),
            CallType::Limit => {
                self.generate_limits(random, mob);
            }
            CallType::Optimize => self.push(Call::with_name_val(CallType::Optimize, "", random.pick_int(-31, 31))),
            CallType::Dump => self.push(Call::new(CallType::Dump)),
            CallType::Stats => self.push(Call::new(CallType::Stats)),
            CallType::Connect => self.push(Call::new(CallType::Connect)),
            CallType::Disconnect => self.push(Call::new(CallType::Disconnect)),
            CallType::Observe => self.push(Call::with_arg(CallType::Observe, random.pick_int(0, small))),
            CallType::UnObserve => self.push(Call::with_arg(CallType::UnObserve, random.pick_int(0, small))),
            CallType::ResetObserved => self.push(Call::new(CallType::ResetObserved)),
            CallType::IsDecision => self.push(Call::with_arg(CallType::IsDecision, random.pick_int(0, small))),
            CallType::IsWitness => self.push(Call::with_arg(CallType::IsWitness, random.pick_int(0, small))),
            CallType::Observed => self.push(Call::with_arg(CallType::Observed, random.pick_int(0, small))),
            CallType::ForceBacktrack => self.push(Call::with_arg(CallType::ForceBacktrack, random.pick_int(0, small))),
            CallType::ForceUnassign => self.push(Call::with_arg(CallType::ForceUnassign, random.pick_int(0, small))),
            CallType::Lemma => {
                let mut c = Call::with_arg(CallType::Lemma, random.pick_int(0, small));
                c.extra = random.pick_int(0, LEMMA_COUNT - 1);
                c.val = random.pick_int(0, 10);
                self.push(c);
            }
            CallType::Decide => {
                let mut c = Call::with_arg(CallType::Decide, random.pick_int(1, small));
                c.val = random.pick_int(0, 10);
                self.push(c);
            }
            CallType::Force => {
                let mut c = Call::with_arg(CallType::Force, random.pick_int(1, small));
                c.extra = random.pick_int(0, MOCK_FORCE_COUNT - 1);
                c.val = random.pick_int(0, 10);
                self.push(c);
            }
            // C++ fall-through: CB_*/NOTIFY_* generate CONCLUDE.
            CallType::CbDecide | CallType::CbPropagate | CallType::CbHasClause
            | CallType::CbAddClause | CallType::CbAddReason | CallType::CbCheckModel
            | CallType::NotifyAssignment | CallType::NotifyBacktrack
            | CallType::NotifyLevel => self.push(Call::new(CallType::Conclude)),
            CallType::Conclude => self.push(Call::new(CallType::Conclude)),
            CallType::TraceProof => self.push(Call::with_name(CallType::TraceProof, "/dev/null")),
            CallType::FlushProofTrace => self.push(Call::new(CallType::FlushProofTrace)),
            CallType::CloseProofTrace => self.push(Call::new(CallType::CloseProofTrace)),
            CallType::MaxAlloc | CallType::LeakAlloc | CallType::Terminate => {
                // C++ fall-through; not generated in this build.
            }
            CallType::TraverseClauses => self.push(Call::new(CallType::TraverseClauses)),
            CallType::TraverseConstraint => self.push(Call::new(CallType::TraverseConstraint)),
            CallType::TraverseWitnessesBackward => self.push(Call::new(CallType::TraverseWitnessesBackward)),
            CallType::TraverseWitnessesForward => self.push(Call::new(CallType::TraverseWitnessesForward)),
            // C++ fall-through: READ_DIMACS / READ_SOLUTION generate
            // WRITE_DIMACS.
            CallType::ReadDimacs | CallType::ReadSolution | CallType::WriteDimacs => {
                let mut c = Call::with_name(CallType::WriteDimacs, "/dev/null");
                c.arg = random.pick_int(0, small);
                self.push(c);
            }
            // C++ fall-through: COPY generates WRITE_EXTENSION.
            CallType::Copy | CallType::WriteExtension =>
                self.push(Call::with_name(CallType::WriteExtension, "/dev/null")),
            CallType::InvalidType => {}
        }
    }

    fn violating_option_value(&self, random: &mut Random, name: &str, def: i32, lo: i32, hi: i32) -> i32 {
        let hi = Self::option_high_value(name, def, hi);
        if (lo as i64) < hi {
            if random.generate_double() < 0.05 {
                loop {
                    let v = random.pick_int(lo, hi as i32);
                    if v != def {
                        return v;
                    }
                }
            }
            let range = hi - lo as i64;
            let mut log = 0i32;
            while log < 30 && (1i64 << log) < range {
                if random.generate_bool() {
                    break;
                }
                log += 1;
            }
            let range = if (1i64 << log) < range { 1i64 << log } else { range };
            lo + random.pick_int(0, range as i32)
        } else {
            lo
        }
    }

    /*-------------------------- execution --------------------------*/

    /// Execute this trace in-process, mutating call results.  Returns
    /// 0 on success and 1 on failure (a solver assertion/panic or a
    /// model-checking failure, recorded in `mob.failure_message`).
    pub fn execute(&mut self, mob: &mut Mobical) -> i32 {
        let self_ptr = self as *mut Trace;
        let mob_ptr = mob as *mut Mobical;
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
            (*self_ptr).execute_inner(&mut *mob_ptr)
        }));
        match res {
            Ok(code) => code,
            Err(_) => {
                mob.failure_message = Some("assertion/panic during trace execution".to_string());
                1
            }
        }
    }

    /// 'Trace::fork_and_execute' in C++: execute a fresh copy of this
    /// trace, in a forked child unless '--do-not-fork' (see the fork
    /// section below, 'fork_and_execute_impl').  Returns the C++
    /// result codes 0..6; with '--do-not-fork' (or where forking is
    /// unavailable) it executes in-process and returns 0/1.
    pub fn fork_and_execute(&self, mob: &mut Mobical) -> i32 {
        mob.executed_traces += 1;
        let mut tmp = Trace {
            id: self.id,
            seed: self.seed,
            calls: self.calls.iter().map(|c| c.fresh_copy()).collect(),
            warnings: Vec::new(),
            in_connection: false,
            observed_vars: Vec::new(),
        };
        #[cfg(target_os = "linux")]
        {
            if !mob.donot.fork && mob.shared_addr != 0 {
                return fork_and_execute_impl(&mut tmp, mob);
            }
        }
        tmp.execute(mob)
    }

    fn execute_inner(&mut self, mob: &mut Mobical) -> i32 {
        mob.failure_message = None;
        mob.note_shared_executed();
        let mut solver: Option<Solver> = None;
        let mut extendmap: Option<ExtendMap> = None;
        let mut tracked_clauses: Vec<Vec<i32>> = Vec::new();
        let mut current_clause: Vec<i32> = Vec::new();
        let mut first_process = true;
        // Per-execution propagator handles (created inside this
        // execution, hence inside the forked child when forking).
        let mut prop_state = PropExecState::default();

        for i in 0..self.calls.len() {
            if mob.interrupted || Signal::interrupted() {
                mob.interrupted = true;
                break;
            }
            // Take the call out by index through a fresh clone header:
            // execution mutates `self.calls[i].res`, so work on an
            // owned copy and write the result back.
            let mut call = self.calls[i].clone();
            // Upstream ('Trace::execute'): already executed calls
            // (e.g. consumed by the replay propagator during a
            // 'solve') are skipped.
            if call.executed {
                continue;
            }
            prop_state.fuzz.borrow_mut().current_call_index = (i + 1) as i64;
            // MOBICAL_MEMORY: after a forced allocation failure only
            // the 'reset' call (deallocation) is still executed.
            if prop_state.fuzz.borrow().bad_failed && call.typ != CallType::Reset {
                continue;
            }
            if call.typ == CallType::Reset {
                prop_state.fuzz.borrow_mut().deallocated = true;
            }
            if call.typ == CallType::Set && mob.mopts.get_fixed(&call.name) {
                call.executed = true;
                self.calls[i] = call;
                continue;
            }
            // 'execute_one' sets 'executed' on entry; mirror it in
            // the trace vector first so a replay propagator
            // advancing during this call (e.g. a 'solve') sees the
            // call as already executed, as with the shared C++
            // 'Call' objects.
            self.calls[i].executed = true;
            let res = execute_one(
                &mut call,
                &mut solver,
                &mut extendmap,
                mob,
                &mut tracked_clauses,
                &mut current_clause,
                &mut prop_state,
            );
            let executed_flag = call.executed;
            let _ = executed_flag;
            self.calls[i] = call.clone();
            if let Err(msg) = res {
                mob.failure_message = Some(msg);
                // MOBICAL_MEMORY / MOBICAL_TERMINATE: a crash after
                // a forced failure / termination request records
                // the signal call index (upstream child handler).
                let f = prop_state.fuzz.borrow();
                if f.bad_failed {
                    mob.bad_alloc_signal_call_index = f.current_call_index;
                    if let Some(p) = mob.shared_ptr() {
                        unsafe {
                            (*p).bad_alloc_signal_call_index = f.current_call_index;
                        }
                    }
                }
                if f.terminator.borrow().fired {
                    mob.terminate_signal_call_index = f.current_call_index;
                    if let Some(p) = mob.shared_ptr() {
                        unsafe {
                            (*p).terminate_signal_call_index = f.current_call_index;
                        }
                    }
                }
                return 1;
            }
            if call.typ == CallType::Connect && mob.donot.mock_propagator {
                // Upstream ('Trace::execute'): queue every following
                // call up to 'reset' (and, unless '--do-not-catch',
                // up to but excluding 'disconnect') as a replay
                // action; the main loop still executes them in
                // order unless the replay propagator consumes or
                // executes them first during a 'solve'.
                if let Some(rp) = prop_state.replay.clone() {
                    {
                        let mut inner = rp.borrow_mut();
                        if let Some(ctx) = inner.ctx.as_mut() {
                            ctx.trace = &mut self.calls as *mut Vec<Call>;
                        }
                    }
                    let mut actions = Vec::new();
                    for j in (i + 1)..self.calls.len() {
                        let t = self.calls[j].typ;
                        if t == CallType::Reset {
                            break;
                        }
                        if t == CallType::Disconnect && !mob.donot.catching {
                            break;
                        }
                        actions.push(j);
                    }
                    rp.borrow_mut().actions = actions;
                }
            }
            if mob.summary != 0 && call.typ == CallType::Reset {
                // Statistics of the finished solver were already
                // collected inside execute_one before dropping it.
                mob.note_executed_reset();
            }
            if call.process_type() {
                let incremental = !first_process;
                first_process = false;
                mob.note_solved(call.res, incremental);
            }
            if mob.verbose {
                eprintln!("c [mobical] executing call '{}'", call.to_line(mob.donot.mock_propagator));
            }
        }
        // Collect statistics for a solver that was never reset.
        if mob.summary != 0 {
            if let Some(s) = solver.as_ref() {
                mob.add_statistics(s);
            }
        }
        // A solver destroyed here (no 'reset' call) traces 'reset'
        // in its destructor, as upstream.
        if solver.is_some() && mob.api_tracing() {
            mob.trace_api("reset");
        }
        {
            let f = prop_state.fuzz.borrow();
            let cell = f.terminator.borrow();
            if cell.fired && mob.terminate_call_index == 0 {
                mob.terminate_call_index = cell.call_index;
            }
            if mob.memory_terminate_stack.is_none() {
                mob.memory_terminate_stack = cell.stack.clone();
            }
            if f.bad_failed && mob.bad_alloc_call_index == 0 {
                mob.bad_alloc_call_index = f.current_call_index;
            }
        }
        0
    }

    /*-------------------------- shrinking --------------------------*/

    fn fails(&self, mob: &mut Mobical, expected: i32) -> bool {
        self.fork_and_execute(mob) == expected
    }

    pub fn shrink(&mut self, mob: &mut Mobical, expected: i32) {
        #[derive(PartialEq, Clone, Copy)]
        enum Shrinking { None, Phases, Clauses, Literals, Propagator, Basic, Disable, Values }
        mob.shrinking = true;
        loop {
            let current_size = self.size();
            if current_size == 0 {
                break;
            }
            self.add_options(mob, expected);
            let mut l = Shrinking::None;
            let mut s;
            loop {
                s = false;
                if l != Shrinking::Phases && self.shrink_phases(mob, expected) {
                    s = true;
                    l = Shrinking::Phases;
                }
                if l != Shrinking::Propagator && self.shrink_propagator(mob, expected) {
                    s = true;
                    l = Shrinking::Propagator;
                }
                if l != Shrinking::Clauses && self.shrink_clauses(mob, expected) {
                    s = true;
                    l = Shrinking::Clauses;
                }
                if l != Shrinking::Literals && self.shrink_literals(mob, expected) {
                    s = true;
                    l = Shrinking::Literals;
                }
                if l != Shrinking::Basic && self.shrink_basic(mob, expected) {
                    s = true;
                    l = Shrinking::Basic;
                }
                if l != Shrinking::Disable && self.shrink_disable(mob, expected) {
                    s = true;
                    l = Shrinking::Disable;
                }
                if l != Shrinking::Values && self.reduce_values(mob, expected) {
                    s = true;
                    l = Shrinking::Values;
                }
                if !s {
                    break;
                }
            }
            self.map_variables(mob, expected);
            self.shrink_options(mob, expected);
            if !mob.interrupted {
                let _ = self.fork_and_execute(mob);
            }
            if current_size == self.size() {
                break;
            }
        }
        mob.shrinking = false;
    }

    /// Delta debugging over `segments` ('Trace::shrink_segments').
    /// Returns true if calls were removed.  A trial trace fails (has
    /// exit code `expected`) iff the removal is kept.
    fn shrink_segments(&mut self, mob: &mut Mobical, segments: &[(usize, usize)], expected: i32) -> bool {
        let n = segments.len();
        if n == 0 {
            return false;
        }
        let mut removed = vec![false; n];
        let mut granularity = n;
        let mut res = false;
        loop {
            let mut l = 0;
            while l < n {
                let r = (l + granularity).min(n);
                let saved: Vec<bool> = removed.clone();
                let mut flipped = 0usize;
                for x in removed.iter_mut().take(r).skip(l) {
                    if !*x {
                        *x = true;
                        flipped += 1;
                    }
                }
                if flipped > 0 {
                    let mut ignore = vec![false; self.size()];
                    for (si, &(lo, hi)) in segments.iter().enumerate() {
                        if !removed[si] {
                            continue;
                        }
                        for j in lo..hi.min(self.size()) {
                            if mob.donot.shrink_contracts || !self.calls[j].matching_type() {
                                ignore[j] = true;
                            }
                        }
                    }
                    let mut tmp = Trace::new(0, self.seed);
                    tmp.calls = self
                        .calls
                        .iter()
                        .zip(ignore.iter())
                        .filter(|(_, ig)| !**ig)
                        .map(|(c, _)| c.fresh_copy())
                        .collect();
                    if tmp.fails(mob, expected) {
                        res = true;
                    } else {
                        removed = saved;
                    }
                }
                if mob.interrupted {
                    break;
                }
                l = r;
            }
            if mob.interrupted || granularity == 1 {
                break;
            }
            granularity = (granularity + 1) / 2;
        }
        if res {
            let mut ignore = vec![false; self.size()];
            for (si, &(lo, hi)) in segments.iter().enumerate() {
                if !removed[si] {
                    continue;
                }
                for j in lo..hi.min(self.size()) {
                    if mob.donot.shrink_contracts || !self.calls[j].matching_type() {
                        ignore[j] = true;
                    }
                }
            }
            let mut j = 0;
            for i in 0..self.calls.len() {
                if !ignore[i] {
                    let c = self.calls[i].clone();
                    self.calls[j] = c;
                    j += 1;
                }
            }
            self.calls.truncate(j);
        }
        res
    }

    fn shrink_phases(&mut self, mob: &mut Mobical, expected: i32) -> bool {
        if mob.donot.shrink_phases || mob.donot.shrink_contracts || mob.interrupted {
            return false;
        }
        let mut l = 1usize;
        while l < self.size() && self.calls[l].config_type() {
            l += 1;
        }
        let mut segments: Vec<(usize, usize)> = Vec::new();
        while l < self.size() {
            let mut r = l;
            while r < self.size() && self.calls[r].before_type() {
                r += 1;
            }
            if r < self.size() && self.calls[r].process_type() {
                r += 1;
            }
            while r < self.size() && self.calls[r].during_type() {
                r += 1;
            }
            while r < self.size() && self.calls[r].after_type() {
                r += 1;
            }
            if l < r {
                segments.push((l, r));
            } else if r < self.size() && !self.calls[r].config_type() && !self.calls[r].matching_type() {
                segments.push((r, r + 1));
                r += 1;
            } else {
                r += 1;
            }
            l = r;
        }
        self.shrink_segments(mob, &segments, expected)
    }

    fn shrink_clauses(&mut self, mob: &mut Mobical, expected: i32) -> bool {
        if mob.donot.shrink_clauses || mob.donot.shrink_contracts || mob.interrupted {
            return false;
        }
        let mut segments: Vec<(usize, usize)> = Vec::new();
        let mut r = self.size();
        while r > 1 {
            let mut l = r - 1;
            // walk back to a clausal terminator (arg == 0)
            while l > 0 && (!self.calls[l].clausal_type() || self.calls[l].arg != 0) {
                l -= 1;
            }
            if l == 0 {
                break;
            }
            r = l + 1;
            let same = self.calls[l].typ;
            let mut k = l;
            while k > 0 {
                k -= 1;
                let c = &self.calls[k];
                if !(c.typ == same && c.arg != 0) {
                    break;
                }
                l = k;
            }
            segments.push((l, r));
            // continue before this clause; `r` is now l+1 in the C++
            // loop only after the inner walk, mirror by scanning from l
            r = l + 1;
            if r <= 1 {
                break;
            }
        }
        self.shrink_segments(mob, &segments, expected)
    }

    fn shrink_literals(&mut self, mob: &mut Mobical, expected: i32) -> bool {
        if mob.donot.shrink_literals || mob.donot.shrink_contracts || mob.interrupted {
            return false;
        }
        let mut segments = Vec::new();
        for l in (1..self.size()).rev() {
            let c = &self.calls[l];
            if c.clausal_type() && c.arg != 0 {
                segments.push((l, l + 1));
            }
        }
        self.shrink_segments(mob, &segments, expected)
    }

    fn shrink_propagator(&mut self, mob: &mut Mobical, expected: i32) -> bool {
        if mob.donot.shrink_propagator || mob.donot.shrink_contracts || mob.interrupted {
            return false;
        }
        // 1. remove all propagator-related calls
        let connected = self.calls.iter().filter(|c| c.typ == CallType::Connect).count();
        if connected == 0 {
            return false;
        }
        let trial: Vec<Call> = self
            .calls
            .iter()
            .filter(|c| !matches!(c.typ, CallType::Connect | CallType::Disconnect) && !c.propagator_type())
            .map(|c| c.fresh_copy())
            .collect();
        if trial.len() < self.size() {
            let mut tmp = Trace::new(0, self.seed);
            tmp.calls = trial;
            if tmp.fails(mob, expected) {
                self.calls = tmp.calls.iter().map(|c| c.fresh_copy()).collect();
                return true;
            }
        }
        // 2. remove each (disconnect, next connect) pair
        let mut reduced = false;
        let disconnects = self.calls.iter().filter(|c| c.typ == CallType::Disconnect).count();
        for d in 0..disconnects {
            let mut out: Vec<Call> = Vec::new();
            let mut seen_disconnect = 0usize;
            let mut remove_next_connect = false;
            for c in &self.calls {
                if c.typ == CallType::Disconnect && seen_disconnect == d {
                    seen_disconnect += 1;
                    remove_next_connect = true;
                    continue;
                }
                if c.typ == CallType::Disconnect {
                    seen_disconnect += 1;
                }
                if c.typ == CallType::Connect && remove_next_connect {
                    remove_next_connect = false;
                    continue;
                }
                out.push(c.fresh_copy());
            }
            let mut tmp = Trace::new(0, self.seed);
            tmp.calls = out;
            if tmp.fails(mob, expected) {
                self.calls = tmp.calls.iter().map(|c| c.fresh_copy()).collect();
                reduced = true;
            }
            if mob.interrupted {
                break;
            }
        }
        // 3. remove each (connect, next disconnect + inside) pair
        let connects = self.calls.iter().filter(|c| c.typ == CallType::Connect).count();
        for ci in 0..connects {
            let mut out: Vec<Call> = Vec::new();
            let mut seen_connect = 0usize;
            let mut remove_next_disconnect = false;
            for c in &self.calls {
                if c.typ == CallType::Connect && seen_connect == ci {
                    seen_connect += 1;
                    remove_next_disconnect = true;
                    continue;
                }
                if c.typ == CallType::Connect {
                    seen_connect += 1;
                }
                if c.typ == CallType::Disconnect && remove_next_disconnect {
                    remove_next_disconnect = false;
                    continue;
                }
                if c.propagator_type() && remove_next_disconnect {
                    continue;
                }
                out.push(c.fresh_copy());
            }
            let mut tmp = Trace::new(0, self.seed);
            tmp.calls = out;
            if tmp.fails(mob, expected) {
                self.calls = tmp.calls.iter().map(|c| c.fresh_copy()).collect();
                reduced = true;
            }
            if mob.interrupted {
                break;
            }
        }
        reduced
    }

    fn shrink_basic(&mut self, mob: &mut Mobical, expected: i32) -> bool {
        if mob.donot.shrink_basic || mob.interrupted {
            return false;
        }
        let mut first_init = None;
        for (i, c) in self.calls.iter().enumerate() {
            if c.typ == CallType::Init {
                first_init = Some(i);
                break;
            }
        }
        let first_init = match first_init {
            Some(i) => i,
            None => return false,
        };
        let mut segments = Vec::new();
        for l in (1..self.size()).rev() {
            if l == first_init {
                continue;
            }
            let c = &self.calls[l];
            if !mob.donot.shrink_contracts && !c.basic_type() {
                continue;
            }
            segments.push((l, l + 1));
        }
        self.shrink_segments(mob, &segments, expected)
    }

    fn add_options(&mut self, mob: &mut Mobical, expected: i32) {
        if mob.donot.add || self.is_empty() || mob.interrupted {
            return;
        }
        let max_var = self.vars();
        let mut extended: Vec<Call> = Vec::new();
        let mut i = 0;
        while i < self.size() {
            let c = self.calls[i].clone();
            extended.push(c.fresh_copy());
            i += 1;
            if c.typ == CallType::Init {
                break;
            }
        }
        while i < self.size() && self.calls[i].typ == CallType::Set {
            extended.push(self.calls[i].fresh_copy());
            i += 1;
        }
        let mut tmp = Trace::new(0, self.seed);
        tmp.calls = extended.clone();
        for o in crate::options::TABLE.iter() {
            if self.find_option_by_name(o.name).is_some() {
                continue;
            }
            if self.ignore_option(o.name, max_var) {
                continue;
            }
            if tmp.ignore_option(o.name, max_var) {
                continue;
            }
            extended.push(Call::set(o.name, o.def));
            tmp.calls.push(Call::set(o.name, o.def));
        }
        while i < self.size() {
            extended.push(self.calls[i].fresh_copy());
            i += 1;
        }
        let mut trial = Trace::new(0, self.seed);
        trial.calls = extended;
        if trial.fails(mob, expected) {
            self.calls = trial.calls.iter().map(|c| c.fresh_copy()).collect();
        }
    }

    fn shrink_disable(&mut self, mob: &mut Mobical, expected: i32) -> bool {
        if mob.donot.disable || mob.interrupted {
            return false;
        }
        let max_var = self.vars();
        let last = self.last_option();
        let mut candidates: Vec<usize> = Vec::new();
        let mut lower: Vec<i32> = Vec::new();
        let mut saved: Vec<i32> = Vec::new();
        for i in self.first_option()..last {
            let c = &self.calls[i];
            if c.typ != CallType::Set {
                continue;
            }
            if self.ignore_option(&c.name, max_var) {
                continue;
            }
            let o = match crate::options::Options::has(&c.name) {
                Some(o) => o,
                None => continue,
            };
            if c.val == o.lo {
                continue;
            }
            candidates.push(i);
            lower.push(o.lo);
            saved.push(c.val);
        }
        if candidates.is_empty() {
            return false;
        }
        let mut granularity = candidates.len();
        let mut res = false;
        loop {
            let n = candidates.len();
            let mut i = 0;
            while i < n {
                let mut reduce = false;
                for j in i..(i + granularity).min(n) {
                    let k = candidates[j];
                    saved[j] = self.calls[k].val;
                    let new_val = lower[j];
                    if self.calls[k].val == new_val {
                        continue;
                    }
                    self.calls[k].val = new_val;
                    reduce = true;
                }
                if reduce {
                    if self.fails(mob, expected) {
                        res = true;
                    } else {
                        for j in i..(i + granularity).min(n) {
                            let k = candidates[j];
                            self.calls[k].val = saved[j];
                        }
                    }
                }
                if mob.interrupted {
                    break;
                }
                i += granularity;
            }
            if mob.interrupted || granularity == 1 {
                break;
            }
            granularity = (granularity + 1) / 2;
        }
        res
    }

    fn reduce_values(&mut self, mob: &mut Mobical, expected: i32) -> bool {
        if mob.donot.reduce || mob.interrupted {
            return false;
        }
        let mut changed = false;
        let mut res = false;
        loop {
            if mob.interrupted {
                res = false;
                break;
            }
            if changed {
                res = true;
            }
            changed = false;
            for i in 0..self.size() {
                let (lo, hi, is_limit): (i64, i64, bool) = {
                    let c = &self.calls[i];
                    match c.typ {
                        CallType::Set => match crate::options::Options::has(&c.name) {
                            Some(o) => (o.lo as i64, o.hi as i64, false),
                            None => continue,
                        },
                        CallType::Limit => match c.name.as_str() {
                            "conflicts" | "decisions" => (-1, i32::MAX as i64, true),
                            "terminate" | "preprocessing" => (0, i32::MAX as i64, true),
                            "localsearch" => (0, c.large_val.max(0), true),
                            _ => continue,
                        },
                        CallType::Optimize => (-31, c.val as i64, false),
                        CallType::Decide | CallType::Lemma | CallType::Force => (0, c.val as i64, false),
                        _ => continue,
                    }
                };
                let get_val = |t: &Trace, i: usize| -> i64 {
                    if t.calls[i].typ == CallType::Limit { t.calls[i].large_val } else { t.calls[i].val as i64 }
                };
                let set_val = |t: &mut Trace, i: usize, v: i64| {
                    if is_limit {
                        t.calls[i].large_val = v;
                    } else {
                        t.calls[i].val = v as i32;
                    }
                };
                let cur = get_val(self, i);
                if cur == lo {
                    continue;
                }
                let old_val = cur;
                set_val(self, i, lo);
                let mut success = self.fails(mob, expected);
                if success {
                    changed = true;
                } else {
                    set_val(self, i, old_val);
                }
                if mob.interrupted {
                    break;
                }
                if success {
                    continue;
                }
                if get_val(self, i) > hi {
                    let old = get_val(self, i);
                    set_val(self, i, hi);
                    success = self.fails(mob, expected);
                    if success {
                        changed = true;
                    } else {
                        set_val(self, i, old);
                    }
                    if mob.interrupted || !success {
                        continue;
                    }
                }
                // binary search downwards from the current value
                let granularity = ((old_val - lo) + 1) / 2;
                if granularity <= 0 {
                    continue;
                }
                let mut new_val = get_val(self, i) - granularity;
                while new_val > lo {
                    let old = get_val(self, i);
                    set_val(self, i, new_val);
                    if self.fails(mob, expected) {
                        changed = true;
                    } else {
                        set_val(self, i, old);
                    }
                    if mob.interrupted {
                        break;
                    }
                    new_val -= granularity;
                }
            }
            if !changed {
                break;
            }
        }
        res
    }

    fn map_variables(&mut self, mob: &mut Mobical, expected: i32) {
        if mob.donot.map || mob.interrupted {
            return;
        }
        for with_gaps in 0..=1i32 {
            let mut variables: Vec<i64> = Vec::new();
            for c in &self.calls {
                if !c.lit_type() || c.arg == 0 || c.arg == i32::MIN {
                    continue;
                }
                let idx = c.arg.unsigned_abs() as usize;
                if variables.len() <= idx {
                    variables.resize(idx + 1, 0);
                }
                variables[idx] += 1;
            }
            let mut gaps = 0i32;
            let mut max_idx = 0i32;
            let mut skipped = false;
            let mut mapping: Vec<i32> = vec![0; variables.len()];
            for idx in 1..variables.len() {
                if variables[idx] == 0 {
                    if with_gaps == 1 && !skipped {
                        max_idx += 1;
                        skipped = true;
                    }
                    gaps += 1;
                } else {
                    max_idx += 1;
                    mapping[idx] = max_idx;
                    skipped = false;
                }
            }
            if gaps == 0 {
                return;
            }
            let mut mapped = Trace::new(0, self.seed);
            for c in &self.calls {
                let mut d = c.fresh_copy();
                if c.lit_type() && c.arg != 0 && c.arg != i32::MIN {
                    let new_lit = mapping[c.arg.unsigned_abs() as usize];
                    d.arg = if c.arg < 0 { -new_lit } else { new_lit };
                }
                mapped.push(d);
            }
            if mapped.fails(mob, expected) {
                self.calls = mapped.calls.iter().map(|c| c.fresh_copy()).collect();
                // C++ sets with_gaps = 2 to exit the loop after a
                // successful mapping in either pass.
                break;
            }
            if mob.interrupted {
                break;
            }
        }
    }

    fn shrink_options(&mut self, mob: &mut Mobical, expected: i32) {
        if mob.donot.shrink_options || mob.interrupted {
            return;
        }
        let mut segments = Vec::new();
        for i in 0..self.size() {
            if self.calls[i].typ == CallType::Set {
                segments.push((i, i + 1));
            }
        }
        let _ = self.shrink_segments(mob, &segments, expected);
    }
}

fn call_type_from_index(i: i32) -> CallType {
    match i {
        0 => CallType::Init,
        1 => CallType::Reset,
        2 => CallType::Set,
        3 => CallType::Configure,
        4 => CallType::PrintOptions,
        5 => CallType::Vars,
        6 => CallType::Active,
        7 => CallType::Redundant,
        8 => CallType::Irredundant,
        9 => CallType::Resize,
        10 => CallType::DeclareVars,
        11 => CallType::Declare,
        12 => CallType::Phase,
        13 => CallType::UnPhase,
        14 => CallType::Add,
        15 => CallType::Assume,
        16 => CallType::Constrain,
        17 => CallType::ResetAssumptions,
        18 => CallType::Solve,
        19 => CallType::Simplify,
        20 => CallType::Lookahead,
        21 => CallType::Cubing,
        22 => CallType::Propagate,
        23 => CallType::Conclude,
        24 => CallType::Val,
        25 => CallType::Flip,
        26 => CallType::Flippable,
        27 => CallType::Failed,
        28 => CallType::Fixed,
        29 => CallType::Implied,
        30 => CallType::Freeze,
        31 => CallType::Frozen,
        32 => CallType::Melt,
        33 => CallType::Limit,
        34 => CallType::Optimize,
        35 => CallType::Dump,
        36 => CallType::Stats,
        37 => CallType::Connect,
        38 => CallType::Disconnect,
        39 => CallType::Observe,
        40 => CallType::UnObserve,
        41 => CallType::ResetObserved,
        42 => CallType::IsDecision,
        43 => CallType::IsWitness,
        44 => CallType::Observed,
        45 => CallType::ForceBacktrack,
        46 => CallType::ForceUnassign,
        47 => CallType::Lemma,
        48 => CallType::Decide,
        49 => CallType::Force,
        50 => CallType::CbDecide,
        51 => CallType::CbPropagate,
        52 => CallType::CbHasClause,
        53 => CallType::CbAddClause,
        54 => CallType::CbAddReason,
        55 => CallType::CbCheckModel,
        56 => CallType::NotifyAssignment,
        57 => CallType::NotifyBacktrack,
        58 => CallType::NotifyLevel,
        59 => CallType::TraceProof,
        60 => CallType::FlushProofTrace,
        61 => CallType::CloseProofTrace,
        62 => CallType::MaxAlloc,
        63 => CallType::LeakAlloc,
        64 => CallType::TraverseClauses,
        65 => CallType::TraverseConstraint,
        66 => CallType::TraverseWitnessesBackward,
        67 => CallType::TraverseWitnessesForward,
        68 => CallType::ReadDimacs,
        69 => CallType::ReadSolution,
        70 => CallType::WriteDimacs,
        71 => CallType::WriteExtension,
        72 => CallType::Copy,
        73 => CallType::Terminate,
        _ => CallType::InvalidType,
    }
}

fn pick_size(random: &mut Random, vars: i32) -> i32 {
    let prop = random.generate_double();
    let mut res = if prop < 0.0001 {
        0
    } else if prop < 0.001 {
        1
    } else if prop < 0.01 {
        2
    } else if prop < 0.90 {
        3
    } else if prop < 0.95 {
        4
    } else {
        random.pick_int(5, 20)
    };
    if res > vars {
        res = vars;
    }
    res
}

fn pick_literal(random: &mut Random, minvars: i32, maxvars: i32, clause: &[i32]) -> i32 {
    loop {
        let idx = random.pick_int(minvars, maxvars);
        let prop = random.generate_double();
        let mut duplicated = false;
        if prop > 0.001 {
            for &l in clause {
                if l.unsigned_abs() as i32 == idx {
                    duplicated = true;
                    break;
                }
            }
            if duplicated {
                continue;
            }
        }
        return if random.generate_bool() { -idx } else { idx };
    }
}

/// 'Random::pick_log64' from legacy/src/random.hpp (the Rust port only
/// has the 32-bit variant).
fn pick_log64(random: &mut Random, l: i64, r: i64) -> i64 {
    debug_assert!(l <= r);
    let delta = (1i128 + r as i128 - l as i128) as u64;
    let mut log_delta: i64 = if delta == 0 { 64 } else { 0 };
    while log_delta < 64 && ((1u64 << log_delta) < delta) {
        log_delta += 1;
    }
    let log_res = random.pick_int(0, log_delta as i32);
    let mut tmp = random.generate() as u64;
    if log_res < 64 {
        tmp &= if log_res == 64 { u64::MAX } else { (1u64 << (log_res as u32)) - 1 };
    }
    if delta != 0 {
        tmp %= delta;
    }
    l + tmp as i64
}

/*------------------------------------------------------------------------*/
// Trace execution of a single call (the 'Call::execute' methods).

fn map_arg(mob: &Mobical, call: &Call, solver: &mut Solver, map: &mut ExtendMap, declare_new_var: bool) -> i32 {
    if mob.donot.extend_map || !call.lit_type() || call.arg == i32::MIN {
        return call.arg;
    }
    if call.extendmap_type() {
        map.extend_map_to(call.arg);
    }
    map.map_arg(solver, call.arg, declare_new_var)
}

fn caught(mob: &mut Mobical, call: &Call) {
    mob.note_call_caught(call.typ);
}

fn check_model_after_solve(
    solver: &mut Solver,
    clauses: &[Vec<i32>],
) -> Result<(), String> {
    if solver.status() != 10 {
        return Ok(());
    }
    for (ci, clause) in clauses.iter().enumerate() {
        // Read the model directly (untraced): upstream checks the
        // model through the solver's internal 'check' option, so
        // this executor-side check must not appear in API traces.
        let satisfied = clause.iter().any(|&lit| {
            let internal: &mut crate::internal::Internal =
                unsafe { &mut *solver.internal };
            if !internal.extended {
                internal.extend();
            }
            internal.conclude_sat();
            internal.ext_ival(lit) == lit
        });
        if !satisfied {
            return Err(format!("model falsifies clause {} {:?}", ci, clause));
        }
    }
    Ok(())
}

/*------------------------------------------------------------------------*/
// External propagators ('MockPropagator' / 'ReplayPropagator' in
// legacy/src/mobical.cpp).  The state lives in an
// 'Rc<RefCell<_>>' shared between the boxed trait object owned by
// the solver and the per-execution handle kept by the executor
// (so 'lemma'/'force'/'decide'/'observe' calls can feed it and
// 'connect'/'disconnect' can drop it).  The propagator also keeps
// a raw '*mut Solver': upstream callbacks call solver methods
// ('observed', 'add_observed_var', 'force_unassign', ...) which
// the Rust trait signatures do not pass in.  No state borrow is
// ever held across a solver call, because such a call can
// re-enter a propagator callback (e.g. 'add_observed_var' on a
// fixed variable notifies immediately, backtracking notifies
// 'notify_backtrack').

/// Lemma types ('enum LemmaType' in C++).
pub const LEMMA_LAZY: i32 = 0;
pub const LEMMA_PROPAGATING: i32 = 1;
pub const LEMMA_OBSERVING: i32 = 2;
pub const LEMMA_EAGER: i32 = 3;

/// Mock force types ('enum MockForceType' in C++).
pub const MF_NOTIFY_ASSIGNMENT: i32 = 0;
pub const MF_NOTIFY_NEW_DECISION_LEVEL: i32 = 1;
pub const MF_NOTIFY_BACKTRACK: i32 = 2;
pub const MF_CB_DECIDE: i32 = 3;
pub const MF_CB_PROPAGATE: i32 = 4;
pub const MF_CB_CHECK_FOUND_MODEL: i32 = 5;
pub const MF_CB_HAS_EXTERNAL_CLAUSE: i32 = 6;
pub const MF_CB_ADD_EXTERNAL_CLAUSE_LIT: i32 = 7;
pub const MF_CB_ADD_REASON_CLAUSE_LIT: i32 = 8;

struct PropExecState {
    mock: Option<Rc<RefCell<MockInner>>>,
    replay: Option<Rc<RefCell<ReplayInner>>>,
    /// MOBICAL_MEMORY / MOBICAL_TERMINATE execution state (see the
    /// header comment for the implemented subset).
    fuzz: Rc<RefCell<MemoryFuzzState>>,
}

impl Default for PropExecState {
    fn default() -> Self {
        PropExecState {
            mock: None,
            replay: None,
            fuzz: Rc::new(RefCell::new(MemoryFuzzState::default())),
        }
    }
}

/// Per-execution MOBICAL_MEMORY / MOBICAL_TERMINATE state
/// ('Trace::memory_bad_alloc' & friends / 'Trace::limit_terminate'
/// in C++, plus the current 1-based call index).
#[derive(Default)]
struct MemoryFuzzState {
    /// 'max_alloc' budget in bytes (0 = off), cumulative size counted.
    bad_alloc_limit: i64,
    bad_alloc_size: i64,
    bad_failed: bool,
    /// 'leak_alloc' tracking of executor allocations (call index,
    /// size); freed (cleared) by 'reset'.
    leak_tracking: bool,
    leak_allocs: Vec<(i64, i64)>,
    /// A 'reset' call has been executed (upstream 'deallocated').
    deallocated: bool,
    /// 1-based index of the call currently executing
    /// ('Trace::trace_call_index').
    current_call_index: i64,
    /// Terminator cell shared with the connected solver terminator.
    terminator: Rc<RefCell<TerminatorCell>>,
}

#[derive(Default)]
struct TerminatorCell {
    enabled: bool,
    remaining: i64,
    call_index: i64,
    fired: bool,
    stack: Option<String>,
}

/// 'Trace' as a 'Terminator' (upstream 'connect_terminator(this)'):
/// 'terminate()' decrements the remaining count of the
/// 'terminate' call and requests termination once it reaches 0.
struct MobicalTerminator {
    cell: Rc<RefCell<TerminatorCell>>,
    shared_addr: usize,
}

impl Terminator for MobicalTerminator {
    fn terminate(&mut self) -> bool {
        let mut cell = self.cell.borrow_mut();
        if !cell.enabled || cell.remaining == 0 {
            return false;
        }
        cell.remaining -= 1;
        if cell.remaining > 0 {
            return false;
        }
        cell.fired = true;
        if cell.stack.is_none() {
            cell.stack = Some(std::backtrace::Backtrace::force_capture().to_string());
        }
        if self.shared_addr != 0 {
            unsafe {
                let p = self.shared_addr as *mut SharedStats;
                (*p).terminate_call_index = cell.call_index;
            }
        }
        true
    }
}

/// Account `bytes` of executor allocation for the MOBICAL_MEMORY
/// subset: bad-alloc budget exhaustion (records the failing call,
/// increments 'oom', captures a stack) and leak tracking.
fn fuzz_account(mob: &mut Mobical, fuzz: &Rc<RefCell<MemoryFuzzState>>, bytes: i64) {
    if bytes <= 0 {
        return;
    }
    let mut f = fuzz.borrow_mut();
    if f.leak_tracking {
        let idx = f.current_call_index;
        f.leak_allocs.push((idx, bytes));
    }
    if f.bad_alloc_limit > 0 && !f.bad_failed {
        f.bad_alloc_size += bytes;
        if f.bad_alloc_size > f.bad_alloc_limit {
            f.bad_failed = true;
            let idx = f.current_call_index;
            mob.oom_count += 1;
            mob.bad_alloc_call_index = idx;
            mob.memory_bad_alloc_stack = Some(std::backtrace::Backtrace::force_capture().to_string());
            if let Some(p) = mob.shared_ptr() {
                unsafe {
                    (*p).oom += 1;
                    (*p).bad_alloc_call_index = idx;
                }
            }
        }
    }
}

/// Whether 'elit' is marked in the internal 'witness' map
/// ('External::marked' on the merged 'Internal').
fn ext_marked(witness: &[bool], elit: i32) -> bool {
    let a = elit.unsigned_abs() as usize;
    if a == 0 {
        return false;
    }
    let u = 2 * (a - 1) + (elit < 0) as usize;
    u < witness.len() && witness[u]
}

/// 'External::is_witness' (no 'Solver' counterpart in this port):
/// marked in 'witness' under either sign, bounded by 'ext_max_var'.
fn ext_is_witness(solver: &Solver, elit: i32) -> bool {
    if elit == 0 || elit == i32::MIN {
        return false;
    }
    let internal = unsafe { &*solver.internal };
    let eidx = elit.unsigned_abs() as i32;
    eidx <= internal.ext_max_var
        && (ext_marked(&internal.witness, elit) || ext_marked(&internal.witness, -elit))
}

/// 'External::current_val' (no 'Solver' counterpart): value of the
/// internalized literal, 0 if there is no mapping yet (upstream
/// internalizes first, which also yields 0 for a fresh variable).
fn ext_current_val(solver: &Solver, elit: i32) -> i8 {
    if elit == 0 || elit == i32::MIN {
        return 0;
    }
    let internal = unsafe { &*solver.internal };
    let eidx = elit.unsigned_abs() as usize;
    if eidx == 0 || eidx >= internal.e2i.len() {
        return 0;
    }
    let iu = internal.e2i[eidx];
    if iu == 0 {
        0
    } else {
        internal.val(if elit < 0 { -iu } else { iu })
    }
}

fn solver_level(solver: &Solver) -> i32 {
    unsafe { (*solver.internal).level }
}

fn solver_forced_backt_allowed(solver: &Solver) -> bool {
    unsafe { (*solver.internal).forced_backt_allowed }
}

fn solver_force_no_backtrack(solver: &Solver) -> bool {
    unsafe { (*solver.internal).force_no_backtrack }
}

/*------------------------------------------------------------------------*/
// 'MockPropagator' ('class MockPropagator' in C++).

struct ExternalLemma {
    id: usize,
    add_count: usize,
    size: usize,
    next: usize,
    delay: i32,
    typ: i32,
    forgettable: bool,
    #[allow(dead_code)]
    tainting: bool,
    propagation_reason: bool,
    literals: Vec<i32>,
}

impl ExternalLemma {
    fn next_lit(&mut self) -> i32 {
        if self.next < self.size {
            let lit = self.literals[self.next];
            self.next += 1;
            lit
        } else {
            self.next = 0;
            0
        }
    }
}

struct MockInner {
    donot_catching: bool,
    lemma_per_cb: usize,
    level: usize,
    external_lemmas: Vec<Option<ExternalLemma>>,
    external_decide: Vec<(i32, i64)>,
    external_forces: HashMap<i32, Vec<(i32, i64)>>,
    reason_map: HashMap<i32, usize>,
    level_map: HashMap<i32, usize>,
    observed_map: HashMap<i32, bool>,
    value_map: HashMap<i32, i8>,
    unnotified_propagations: Vec<i32>,
    unassigned_reasons: HashSet<i32>,
    add_lemma_idx: usize,
    external_decide_idx: usize,
    must_add_clause: bool,
    must_add_idx: usize,
    observed_trail: Vec<Vec<i32>>,
    added_lemma_count: usize,
    nof_clauses: usize,
    nof_decide: usize,
    clause: Vec<i32>,
    observed_fixed: Vec<i32>,
}

impl MockInner {
    fn new(donot_catching: bool) -> MockInner {
        MockInner {
            donot_catching,
            lemma_per_cb: 2,
            level: 0,
            external_lemmas: vec![None],
            external_decide: Vec::new(),
            external_forces: HashMap::new(),
            reason_map: HashMap::new(),
            level_map: HashMap::new(),
            observed_map: HashMap::new(),
            value_map: HashMap::new(),
            unnotified_propagations: Vec::new(),
            unassigned_reasons: HashSet::new(),
            add_lemma_idx: 1,
            external_decide_idx: 0,
            must_add_clause: false,
            must_add_idx: 0,
            observed_trail: vec![Vec::new()],
            added_lemma_count: 0,
            nof_clauses: 0,
            nof_decide: 0,
            clause: Vec::new(),
            observed_fixed: Vec::new(),
        }
    }

    fn reason_of(&self, lit: i32) -> usize {
        self.reason_map.get(&lit).copied().unwrap_or(0)
    }

    fn remove_reason(&mut self, lit: i32) {
        let reason_id = self.reason_of(lit);
        if reason_id == 0 {
            return;
        }
        debug_assert!(reason_id < self.external_lemmas.len());
        if let Some(Some(lemma)) = self.external_lemmas.get_mut(reason_id) {
            lemma.propagation_reason = false;
            lemma.forgettable = true;
        }
        self.reason_map.insert(lit, 0);
    }

    fn add_reason(&mut self, lit: i32, lemma_id: usize) {
        if self.reason_of(lit) != 0 {
            self.remove_reason(lit);
        }
        debug_assert!(self.reason_of(lit) == 0);
        if let Some(Some(lemma)) = self.external_lemmas.get_mut(lemma_id) {
            lemma.propagation_reason = true;
        }
        self.reason_map.insert(lit, lemma_id);
        self.unnotified_propagations.push(lit);
    }

    fn add_new_lemma(&mut self, forgettable: bool, typ: i32, delay: i32) -> usize {
        let literals = self.clause.clone();
        let id = self.external_lemmas.len();
        self.external_lemmas.push(Some(ExternalLemma {
            id,
            add_count: 0,
            size: literals.len(),
            next: 0,
            delay,
            typ,
            forgettable,
            tainting: true,
            propagation_reason: false,
            literals,
        }));
        id
    }

    fn push_decide_lit(&mut self, lit: i32, delay: i32) {
        debug_assert!(lit != i32::MIN);
        self.nof_decide += 1;
        self.external_decide.push((lit, delay as i64));
    }

    fn push_force(&mut self, lit: i32, typ: i32, delay: i32) {
        self.external_forces.entry(typ).or_default().push((lit, delay as i64));
    }

    fn push_lemma_lit(&mut self, lit: i32, typ: i32, delay: i32) {
        if lit != 0 {
            self.clause.push(lit);
        } else {
            self.nof_clauses += 1;
            self.add_new_lemma(true, typ, delay);
            self.clause.clear();
        }
    }
}

type MockShared = Rc<RefCell<MockInner>>;

fn mock_add_observed(shared: &MockShared, solver: &mut Solver, lit: i32) -> bool {
    if lit == 0 || lit == i32::MIN {
        return false;
    }
    {
        let inner = shared.borrow();
        if inner.observed_map.get(&(lit.unsigned_abs() as i32)).copied().unwrap_or(false) {
            return false;
        }
        debug_assert!(inner.donot_catching || inner.value_map.get(&lit).copied().unwrap_or(0) == 0);
    }
    if ext_is_witness(solver, lit) {
        return false;
    }
    {
        let inner = shared.borrow();
        debug_assert!(inner.donot_catching || !solver.observed(lit));
    }
    solver.add_observed_var(lit);
    shared.borrow_mut().observed_map.insert(lit.unsigned_abs() as i32, true);
    true
}

fn mock_remove_observed(shared: &MockShared, solver: &mut Solver, lit: i32) {
    let abs = lit.unsigned_abs() as i32;
    {
        let mut inner = shared.borrow_mut();
        if !inner.observed_map.get(&abs).copied().unwrap_or(false) {
            return;
        }
        inner.observed_map.remove(&abs);
        if let Some(pos) = inner.observed_fixed.iter().position(|&x| x == lit) {
            inner.observed_fixed.remove(pos);
        }
        let v = inner.value_map.get(&lit).copied().unwrap_or(0);
        if v != 0 {
            let unit = lit * v as i32;
            let lvl = inner.level_map.get(&lit).copied().unwrap_or(0);
            debug_assert!(inner.observed_trail.len() > lvl);
            if lvl < inner.observed_trail.len() {
                let pos = inner.observed_trail[lvl].iter().position(|&x| x == unit);
                debug_assert!(pos.is_some());
                if let Some(pos) = pos {
                    inner.observed_trail[lvl].remove(pos);
                }
            }
            inner.value_map.insert(lit, 0);
            inner.value_map.insert(-lit, 0);
            inner.remove_reason(lit);
        }
    }
    debug_assert!({
        let dc = shared.borrow().donot_catching;
        dc || lit == 0 || lit == i32::MIN || solver.observed(lit)
    });
    solver.remove_observed_var(lit);
}

fn mock_reset_observed(shared: &MockShared, solver: &mut Solver) {
    // Upstream calls the solver first (which may backtrack and
    // re-notify), then clears the propagator-side maps.
    solver.reset_observed_vars();
    let mut inner = shared.borrow_mut();
    let keys: Vec<i32> = inner
        .observed_map
        .iter()
        .filter(|(_, v)| **v)
        .map(|(k, _)| *k)
        .collect();
    for k in keys {
        inner.value_map.insert(k, 0);
        inner.value_map.insert(-k, 0);
        inner.remove_reason(k);
    }
    inner.observed_map.clear();
    for t in inner.observed_trail.iter_mut() {
        t.clear();
    }
    inner.observed_fixed.clear();
}

fn mock_check_trail(shared: &MockShared, solver: &Solver) {
    // Upstream body is debug-only ('#ifndef NDEBUG').
    #[cfg(debug_assertions)]
    {
        let pairs: Vec<(i32, i8, i8)> = {
            let inner = shared.borrow();
            inner
                .observed_map
                .iter()
                .filter(|(_, v)| **v)
                .map(|(k, _)| {
                    (
                        *k,
                        inner.value_map.get(k).copied().unwrap_or(0),
                        inner.value_map.get(&-*k).copied().unwrap_or(0),
                    )
                })
                .collect()
        };
        for (lit, vp, vn) in pairs {
            debug_assert_eq!(vp, ext_current_val(solver, lit));
            debug_assert_eq!(vn, ext_current_val(solver, -lit));
        }
    }
    #[cfg(not(debug_assertions))]
    {
        let _ = (shared, solver);
    }
}

fn mock_notify_fixed(shared: &MockShared, lit: i32) {
    let mut inner = shared.borrow_mut();
    debug_assert!(!inner.observed_fixed.contains(&lit));
    inner.observed_fixed.push(lit);
}

fn mock_collect_prev_fixed(shared: &MockShared, solver: &mut Solver) {
    // Upstream body is debug-only ('#ifndef NDEBUG').
    #[cfg(debug_assertions)]
    {
        let mut fixed: Vec<i32> = Vec::new();
        unsafe { (*solver.internal).get_all_fixed_literals(&mut fixed) };
        for lit in fixed {
            mock_notify_fixed(shared, lit);
        }
    }
    #[cfg(not(debug_assertions))]
    {
        let _ = (shared, solver);
    }
}

fn mock_get_force(shared: &MockShared, solver: &mut Solver, typ: i32) -> bool {
    let lit = {
        let mut inner = shared.borrow_mut();
        let v = match inner.external_forces.get_mut(&typ) {
            Some(v) if !v.is_empty() => v,
            _ => return false,
        };
        if v.last().unwrap().1 != 0 {
            v.last_mut().unwrap().1 -= 1;
            return false;
        }
        v.pop().unwrap().0
    };
    if typ == MF_CB_ADD_REASON_CLAUSE_LIT
        || typ == MF_NOTIFY_ASSIGNMENT
        || typ == MF_NOTIFY_BACKTRACK
        || typ == MF_NOTIFY_NEW_DECISION_LEVEL
    {
        return false;
    }
    if lit == 0 || lit == i32::MIN {
        return false;
    }
    if !solver.observed(lit) && ext_is_witness(solver, lit) {
        return false;
    }
    if !mock_add_observed(shared, solver, lit) {
        return false;
    }
    if typ != MF_CB_DECIDE && typ != MF_CB_CHECK_FOUND_MODEL {
        return true;
    }
    if ext_current_val(solver, lit) != 0 {
        solver.force_unassign(lit);
    }
    true
}

fn mock_cb_check_found_model(shared: &MockShared, solver: &mut Solver) -> bool {
    mock_check_trail(shared, solver);
    if mock_get_force(shared, solver, MF_CB_CHECK_FOUND_MODEL) {
        return false;
    }
    let n = shared.borrow().external_lemmas.len();
    for idx in 1..n {
        let (typ, literals, id) = {
            let inner = shared.borrow();
            match inner.external_lemmas.get(idx).and_then(|o| o.as_ref()) {
                None => continue,
                Some(l) => (l.typ, l.literals.clone(), l.id),
            }
        };
        let mut satisfied = false;
        let mut unobserved = 0i32;
        let mut level = 0usize;
        for &lit in &literals {
            if lit == 0 {
                continue;
            }
            if !solver.observed(lit) {
                unobserved = lit;
                continue;
            }
            let tmp = ext_current_val(solver, lit);
            if tmp > 0 {
                satisfied = true;
                break;
            }
            let lm = shared.borrow().level_map.get(&lit).copied().unwrap_or(0);
            if lm > level {
                level = lm;
            }
            debug_assert!(tmp < 0);
        }
        if unobserved != 0 && typ == LEMMA_OBSERVING && mock_add_observed(shared, solver, unobserved) {
            return false;
        }
        if unobserved != 0 {
            continue;
        }
        if !satisfied && typ == LEMMA_PROPAGATING && level != 0 {
            solver.force_backtrack(level as i32 - 1);
            return false;
        }
        if !satisfied {
            debug_assert!({
                let inner = shared.borrow();
                match inner.external_lemmas.get(idx).and_then(|o| o.as_ref()) {
                    Some(l) => l.add_count == 0 || l.forgettable,
                    None => true,
                }
            });
            let mut inner = shared.borrow_mut();
            inner.must_add_clause = true;
            inner.must_add_idx = id;
            return false;
        }
    }
    true
}

fn mock_cb_has_external_clause(shared: &MockShared, solver: &mut Solver, forgettable: &mut bool) -> bool {
    mock_get_force(shared, solver, MF_CB_HAS_EXTERNAL_CLAUSE);
    *forgettable = false;
    if shared.borrow().external_lemmas.len() == 1 {
        return false;
    }
    debug_assert!(shared.borrow().external_lemmas.len() > 1);
    {
        let mut inner = shared.borrow_mut();
        if inner.must_add_clause {
            inner.must_add_clause = false;
            inner.add_lemma_idx = inner.must_add_idx;
            let idx = inner.add_lemma_idx;
            *forgettable = inner.external_lemmas[idx].as_ref().unwrap().forgettable;
            inner.added_lemma_count += 1;
            return true;
        }
        if inner.added_lemma_count > inner.lemma_per_cb {
            inner.added_lemma_count = 0;
            return false;
        }
        while inner.add_lemma_idx < inner.external_lemmas.len() {
            let idx = inner.add_lemma_idx;
            let take = match inner.external_lemmas.get_mut(idx).and_then(|o| o.as_mut()) {
                Some(lemma) => {
                    debug_assert!(lemma.id == idx);
                    if lemma.add_count == 0
                        && !lemma.propagation_reason
                        && lemma.typ != LEMMA_PROPAGATING
                        && lemma.typ != LEMMA_LAZY
                    {
                        let old_delay = lemma.delay;
                        lemma.delay -= 1;
                        if old_delay == 0 {
                            lemma.delay = 0;
                            *forgettable = lemma.forgettable;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                None => {
                    debug_assert!(false, "null lemma");
                    false
                }
            };
            if take {
                inner.added_lemma_count += 1;
                return true;
            }
            inner.add_lemma_idx += 1;
        }
        if inner.add_lemma_idx >= inner.external_lemmas.len() {
            inner.add_lemma_idx = 1;
        }
    }
    false
}

fn mock_cb_add_external_clause_lit(shared: &MockShared, solver: &mut Solver) -> i32 {
    mock_get_force(shared, solver, MF_CB_ADD_EXTERNAL_CLAUSE_LIT);
    let (idx, typ) = {
        let inner = shared.borrow();
        let idx = inner.add_lemma_idx;
        let typ = inner.external_lemmas[idx].as_ref().unwrap().typ;
        (idx, typ)
    };
    loop {
        let lit = {
            let mut inner = shared.borrow_mut();
            inner.external_lemmas[idx].as_mut().unwrap().next_lit()
        };
        if lit == 0 {
            shared.borrow_mut().external_lemmas[idx].as_mut().unwrap().add_count += 1;
            return 0;
        }
        if solver.observed(lit) {
            return lit;
        }
        if typ == LEMMA_OBSERVING && mock_add_observed(shared, solver, lit) {
            debug_assert!(solver.observed(lit));
            return lit;
        }
        // Not observed (and not observing): skip this literal.
    }
}

fn mock_cb_decide(shared: &MockShared, solver: &mut Solver) -> i32 {
    mock_check_trail(shared, solver);
    if mock_get_force(shared, solver, MF_CB_DECIDE) {
        return 0;
    }
    {
        let mut inner = shared.borrow_mut();
        if !inner.unassigned_reasons.is_empty() {
            let pending: Vec<i32> = inner.unassigned_reasons.iter().copied().collect();
            for lit in pending {
                inner.remove_reason(lit);
            }
            inner.unassigned_reasons.clear();
        }
        if inner.external_decide.len() <= inner.external_decide_idx {
            return 0;
        }
        let pos = inner.external_decide_idx;
        if inner.external_decide[pos].1 != 0 {
            inner.external_decide[pos].1 -= 1;
            return 0;
        }
        inner.external_decide_idx += 1;
    }
    let lit = shared.borrow().external_decide[shared.borrow().external_decide_idx - 1].0;
    if lit == 0 || lit == i32::MIN {
        return 0;
    }
    if !solver.observed(lit) {
        if mock_add_observed(shared, solver, lit) {
            if ext_current_val(solver, lit) != 0 {
                return 0;
            }
            return lit;
        }
        return 0;
    }
    if ext_current_val(solver, lit) < 0 {
        if solver.force_unassign(lit) {
            return lit;
        }
        return 0;
    }
    debug_assert!(ext_current_val(solver, lit) >= 0);
    if ext_current_val(solver, lit) > 0 {
        return 0;
    }
    lit
}

fn mock_cb_propagate(shared: &MockShared, solver: &mut Solver) -> i32 {
    mock_check_trail(shared, solver);
    if mock_get_force(shared, solver, MF_CB_PROPAGATE) {
        return 0;
    }
    let n = shared.borrow().external_lemmas.len();
    if n <= 1 {
        return 0;
    }
    for idx in 1..n {
        let (typ, is_reason, literals) = {
            let inner = shared.borrow();
            match inner.external_lemmas.get(idx).and_then(|o| o.as_ref()) {
                None => continue,
                Some(l) => (l.typ, l.propagation_reason, l.literals.clone()),
            }
        };
        if typ != LEMMA_PROPAGATING || is_reason {
            continue;
        }
        let mut propagate: i32 = 0;
        let mut clash = false;
        let mut max_lit: i32 = 0;
        for &lit in &literals {
            if lit == 0 {
                continue;
            }
            if !solver.observed(lit) {
                clash = true;
                break;
            }
            let tmp = ext_current_val(solver, lit);
            if tmp > 0 {
                clash = true;
                break;
            } else if tmp < 0 {
                let lvl = shared.borrow().level_map.get(&(lit.unsigned_abs() as i32)).copied().unwrap_or(0);
                let max_lvl = if max_lit == 0 {
                    0
                } else {
                    shared.borrow().level_map.get(&(max_lit.unsigned_abs() as i32)).copied().unwrap_or(0)
                };
                if max_lit == 0 || lvl > max_lvl {
                    max_lit = lit;
                }
                continue;
            } else if propagate != 0 {
                clash = true;
                break;
            }
            propagate = lit;
        }
        if clash {
            continue;
        }
        if propagate == 0 {
            propagate = max_lit;
        }
        if propagate == 0 {
            continue;
        }
        {
            let mut inner = shared.borrow_mut();
            let lemma = inner.external_lemmas[idx].as_mut().unwrap();
            if lemma.delay != 0 {
                lemma.delay -= 1;
                continue;
            }
            inner.add_reason(propagate, idx);
        }
        return propagate;
    }
    0
}

fn mock_cb_add_reason_clause_lit(shared: &MockShared, solver: &mut Solver, plit: i32) -> i32 {
    if mock_get_force(shared, solver, MF_CB_ADD_REASON_CLAUSE_LIT) {
        debug_assert!(false, "force in cb_add_reason_clause_lit");
    }
    let reason_id = shared.borrow().reason_of(plit);
    debug_assert!(reason_id != 0);
    if reason_id == 0 {
        return 0;
    }
    debug_assert!({
        let inner = shared.borrow();
        inner
            .external_lemmas
            .get(reason_id)
            .and_then(|o| o.as_ref())
            .map(|l| l.typ == LEMMA_PROPAGATING)
            .unwrap_or(false)
    });
    loop {
        let lit = {
            let mut inner = shared.borrow_mut();
            inner.external_lemmas[reason_id].as_mut().unwrap().next_lit()
        };
        debug_assert!(lit == 0 || solver.observed(lit) || solver.fixed(lit) != 0);
        if lit != 0 && !solver.observed(lit) {
            continue;
        }
        if lit == 0 {
            let mut inner = shared.borrow_mut();
            inner.external_lemmas[reason_id].as_mut().unwrap().add_count += 1;
            inner.remove_reason(plit);
        }
        return lit;
    }
}

fn mock_notify_assignment(shared: &MockShared, solver: &mut Solver, lits: &[i32]) {
    {
        let mut inner = shared.borrow_mut();
        for &lit in lits {
            if let Some(back) = inner.observed_trail.last_mut() {
                back.push(lit);
            }
            let lvl = inner.level;
            inner.level_map.insert(lit.unsigned_abs() as i32, lvl);
            inner.value_map.insert(lit, 1);
            inner.value_map.insert(-lit, -1);
            inner.unassigned_reasons.remove(&lit);
        }
        inner.unnotified_propagations.clear();
    }
    for &lit in lits {
        debug_assert!(ext_current_val(solver, lit) > 0);
    }
    mock_get_force(shared, solver, MF_NOTIFY_ASSIGNMENT);
}

fn mock_notify_new_decision_level(shared: &MockShared, solver: &mut Solver) {
    {
        let mut inner = shared.borrow_mut();
        inner.level += 1;
        inner.observed_trail.push(Vec::new());
        debug_assert!(inner.level == inner.observed_trail.len() - 1);
    }
    mock_get_force(shared, solver, MF_NOTIFY_NEW_DECISION_LEVEL);
}

fn mock_notify_backtrack(shared: &MockShared, solver: &mut Solver, new_level: usize) {
    {
        let mut inner = shared.borrow_mut();
        debug_assert!(inner.observed_trail.len() > 1 || new_level == 0);
        debug_assert!(inner.observed_trail.len() == 1 || inner.observed_trail.len() >= new_level + 1);
        while inner.observed_trail.len() > new_level + 1 {
            let back = inner.observed_trail.last().unwrap().clone();
            for lit in back {
                inner.value_map.insert(lit, 0);
                inner.value_map.insert(-lit, 0);
                if inner.reason_of(lit) != 0 {
                    inner.unassigned_reasons.insert(lit);
                }
            }
            inner.observed_trail.pop();
        }
        inner.level = new_level;
        let unnotified = std::mem::take(&mut inner.unnotified_propagations);
        for lit in unnotified {
            inner.remove_reason(lit);
        }
    }
    mock_get_force(shared, solver, MF_NOTIFY_BACKTRACK);
}

struct MockPropagator {
    shared: MockShared,
    solver: *mut Solver,
    /// For API-trace callback recording ('extprop.cpp'); raw as
    /// the solver pointer above, valid during the execution that
    /// connected this propagator.
    mob: *mut Mobical,
}

impl MockPropagator {
    fn solver_mut(&mut self) -> &mut Solver {
        unsafe { &mut *self.solver }
    }
}

impl MockPropagator {
    /// Record a callback interaction line ('extprop.cpp'
    /// LOG_INTERACTION_* macros) if tracing with 'exttracecalls'.
    fn trace_ext(&mut self, line: String) {
        unsafe {
            let mob = &mut *self.mob;
            let solver: &Solver = &*self.solver;
            mob.trace_api_ext(solver, &line);
        }
    }
}

impl MockPropagator {
    /// The shared mock state, detached from `self` so that it can be
    /// passed alongside the `&mut Solver` returned by `solver_mut`
    /// (the two live in distinct fields; `Rc::clone` splits the borrow).
    fn shared_state(&self) -> MockShared {
        Rc::clone(&self.shared)
    }
}

impl ExternalPropagator for MockPropagator {
    fn notify_assignment(&mut self, lits: &[i32]) {
        let shared = self.shared_state();
        mock_notify_assignment(&shared, self.solver_mut(), lits);
        if !lits.is_empty() {
            self.trace_ext(format!("notify_assignment_batch {}", lits.len()));
        }
    }
    fn notify_new_decision_level(&mut self) {
        let shared = self.shared_state();
        mock_notify_new_decision_level(&shared, self.solver_mut());
        let level = shared.borrow().level;
        self.trace_ext(format!("notify_new_decision_level {}", level));
    }
    fn notify_backtrack(&mut self, new_level: usize) {
        let shared = self.shared_state();
        mock_notify_backtrack(&shared, self.solver_mut(), new_level);
        self.trace_ext(format!("notify_backtrack {}", new_level));
    }
    fn cb_check_found_model(&mut self, _model: &[i32]) -> bool {
        let shared = self.shared_state();
        let res = mock_cb_check_found_model(&shared, self.solver_mut());
        self.trace_ext(format!("cb_check_found_model {}", res as i32));
        res
    }
    fn cb_decide(&mut self) -> i32 {
        let shared = self.shared_state();
        let res = mock_cb_decide(&shared, self.solver_mut());
        self.trace_ext(format!("cb_decide {}", res));
        res
    }
    fn cb_propagate(&mut self) -> i32 {
        let shared = self.shared_state();
        let res = mock_cb_propagate(&shared, self.solver_mut());
        self.trace_ext(format!("cb_propagate {}", res));
        res
    }
    fn cb_add_reason_clause_lit(&mut self, propagated_lit: i32) -> i32 {
        let shared = self.shared_state();
        let res = mock_cb_add_reason_clause_lit(&shared, self.solver_mut(), propagated_lit);
        self.trace_ext(format!("cb_add_reason_clause_lit {} {}", propagated_lit, res));
        res
    }
    fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
        let shared = self.shared_state();
        let res = mock_cb_has_external_clause(&shared, self.solver_mut(), is_forgettable);
        self.trace_ext(format!("cb_has_external_clause {} {}", res as i32, *is_forgettable as i32));
        res
    }
    fn cb_add_external_clause_lit(&mut self) -> i32 {
        let shared = self.shared_state();
        let res = mock_cb_add_external_clause_lit(&shared, self.solver_mut());
        self.trace_ext(format!("cb_add_external_clause_lit {}", res));
        res
    }
}

struct MockFixedListener {
    shared: MockShared,
}

impl FixedAssignmentListener for MockFixedListener {
    fn notify_fixed_assignment(&mut self, lit: i32) {
        mock_notify_fixed(&self.shared, lit);
    }
}

/*------------------------------------------------------------------------*/
// 'ReplayPropagator' ('class ReplayPropagator' in C++).  The
// executor queues the trace indices between 'connect' and
// 'disconnect'/'reset' as actions; each callback advances to the
// next action of its own type, executing (with the full
// 'execute_one') any intervening not-yet-executed calls exactly
// as upstream 'c->execute(solver, extendmap)' does, and answers
// from the matched call.  Upstream 'fatal(...)' mismatches are
// panics here (deviation (b) in the header).

#[derive(Clone, Copy)]
struct ReplayCtx {
    solver_opt: *mut Option<Solver>,
    map_opt: *mut Option<ExtendMap>,
    mob: *mut Mobical,
    tracked: *mut Vec<Vec<i32>>,
    current: *mut Vec<i32>,
    prop: *mut PropExecState,
    trace: *mut Vec<Call>,
}

struct ReplayInner {
    actions: Vec<usize>,
    current: usize,
    ctx: Option<ReplayCtx>,
}

fn replay_exec_intervening(ctx: ReplayCtx, idx: usize, mut call: Call) {
    unsafe {
        (&mut *ctx.trace)[idx].executed = true;
    }
    let res = unsafe {
        execute_one(
            &mut call,
            &mut *ctx.solver_opt,
            &mut *ctx.map_opt,
            &mut *ctx.mob,
            &mut *ctx.tracked,
            &mut *ctx.current,
            &mut *ctx.prop,
        )
    };
    unsafe {
        (&mut *ctx.trace)[idx] = call;
    }
    if let Err(msg) = res {
        panic!("replay propagator: intervening call failed: {}", msg);
    }
}

struct ReplayPropagator {
    inner: Rc<RefCell<ReplayInner>>,
}

impl ReplayPropagator {
    fn next_matching(&self, target: CallType) -> Call {
        loop {
            enum Step {
                Done(Call),
                Skip,
                Exec(usize, Call, ReplayCtx),
            }
            let step = {
                let mut inner = self.inner.borrow_mut();
                let ctx = inner.ctx.expect("replay propagator without execution context");
                if inner.current >= inner.actions.len() {
                    panic!(
                        "out of actions {} in '{}'",
                        inner.current,
                        target.keyword()
                    );
                }
                let idx = inner.actions[inner.current];
                inner.current += 1;
                let call = unsafe { (&*ctx.trace)[idx].clone() };
                if call.typ == target {
                    unsafe {
                        (&mut *ctx.trace)[idx].executed = true;
                    }
                    Step::Done(call)
                } else if call.executed {
                    Step::Skip
                } else {
                    Step::Exec(idx, call, ctx)
                }
            };
            match step {
                Step::Done(c) => return c,
                Step::Skip => continue,
                Step::Exec(idx, call, ctx) => replay_exec_intervening(ctx, idx, call),
            }
        }
    }
}

impl ReplayPropagator {
    /// Record a callback interaction line ('extprop.cpp'
    /// LOG_INTERACTION_* macros) if tracing with 'exttracecalls'.
    fn trace_ext(&self, line: String) {
        let inner = self.inner.borrow();
        if let Some(ctx) = inner.ctx {
            unsafe {
                if let Some(solver) = &*ctx.solver_opt {
                    (*ctx.mob).trace_api_ext(solver, &line);
                }
            }
        }
    }
}

impl ExternalPropagator for ReplayPropagator {
    fn notify_assignment(&mut self, lits: &[i32]) {
        let c = self.next_matching(CallType::NotifyAssignment);
        if c.arg != 0 {
            debug_assert!(c.val == 0);
            if lits.len() != 1 {
                panic!("expected single assignment, not {}", lits.len());
            }
            if lits[0] != c.arg {
                panic!("expected {} does not match assignment {}", c.arg, lits[0]);
            }
        } else if c.val as usize != lits.len() {
            panic!("expected {} assignments, not {}", c.val, lits.len());
        }
        if !lits.is_empty() {
            self.trace_ext(format!("notify_assignment_batch {}", lits.len()));
        }
    }

    fn notify_new_decision_level(&mut self) {
        let c = self.next_matching(CallType::NotifyLevel);
        self.trace_ext(format!("notify_new_decision_level {}", c.val));
    }

    fn notify_backtrack(&mut self, new_level: usize) {
        let c = self.next_matching(CallType::NotifyBacktrack);
        if new_level as i64 != c.val as i64 {
            panic!("expected backtrack level {} does not match {}", c.val, new_level);
        }
        self.trace_ext(format!("notify_backtrack {}", new_level));
    }

    fn cb_check_found_model(&mut self, _model: &[i32]) -> bool {
        let c = self.next_matching(CallType::CbCheckModel);
        let res = c.res != 0;
        self.trace_ext(format!("cb_check_found_model {}", res as i32));
        res
    }

    fn cb_decide(&mut self) -> i32 {
        let res = self.next_matching(CallType::CbDecide).arg;
        self.trace_ext(format!("cb_decide {}", res));
        res
    }

    fn cb_propagate(&mut self) -> i32 {
        let res = self.next_matching(CallType::CbPropagate).arg;
        self.trace_ext(format!("cb_propagate {}", res));
        res
    }

    fn cb_add_reason_clause_lit(&mut self, propagated_lit: i32) -> i32 {
        let c = self.next_matching(CallType::CbAddReason);
        if c.arg != propagated_lit {
            panic!(
                "expected argument '{}' does not match 'cb_add_reason_clause_lit {}'",
                c.arg, propagated_lit
            );
        }
        let res = c.val;
        self.trace_ext(format!("cb_add_reason_clause_lit {} {}", propagated_lit, res));
        res
    }

    fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
        let c = self.next_matching(CallType::CbHasClause);
        *is_forgettable = c.val != 0;
        let res = c.res != 0;
        self.trace_ext(format!("cb_has_external_clause {} {}", res as i32, *is_forgettable as i32));
        res
    }

    fn cb_add_external_clause_lit(&mut self) -> i32 {
        let res = self.next_matching(CallType::CbAddClause).arg;
        self.trace_ext(format!("cb_add_external_clause_lit {}", res));
        res
    }
}

/*------------------------------------------------------------------------*/
// 'dump_cnf' / 'traverse_*' / 'write_extension' helpers: the Rust
// 'Solver' has no such public methods, so these mirror
// 'Internal::dump', 'Internal::traverse_clauses' /
// 'Internal::traverse_constraint' and 'Solver::traverse_*' /
// 'Solver::write_extension' (legacy/src/internal.cpp,
// legacy/src/solver.cpp) on the merged 'Internal' accessed through
// the public 'Solver::internal' pointer, with discarding mock
// iterators exactly as upstream's MockClauseIterator /
// MockWitnessIterator.

fn mobical_elit_internal(internal: &crate::internal::Internal, elit: i32) -> i32 {
    if elit == 0 || elit.unsigned_abs() as i32 > internal.ext_max_var {
        return 0;
    }
    let idx = elit.unsigned_abs() as usize;
    if idx >= internal.e2i.len() {
        0
    } else {
        internal.e2i[idx]
    }
}

fn mobical_elit_frozen(internal: &crate::internal::Internal, elit: i32) -> bool {
    // 'External::frozen': external counter only (see solver_frozen_elit).
    if elit == 0 || elit.unsigned_abs() as i32 > internal.ext_max_var {
        return false;
    }
    let eidx = elit.unsigned_abs() as usize;
    eidx < internal.ext_frozentab.len() && internal.ext_frozentab[eidx] > 0
}

fn mobical_elit_fixed(internal: &crate::internal::Internal, elit: i32) -> i32 {
    if elit == 0 || elit.unsigned_abs() as i32 > internal.ext_max_var {
        return 0;
    }
    let iunsigned = mobical_elit_internal(internal, elit);
    if iunsigned == 0 {
        return 0;
    }
    let ilit = if elit < 0 { -iunsigned } else { iunsigned };
    internal.fixed(ilit)
}

/// 'Internal::dump': header with the internal max var and the
/// count (fixed units + non-garbage clauses + assumptions), then
/// fixed units, clauses (internal literals), assumptions, all to
/// stdout.
fn dump_solver_cnf(solver: &Solver) {
    let internal: &crate::internal::Internal = unsafe { &*solver.internal };
    let mut out = String::new();
    let mut m = internal.assumptions.len() as i64;
    let mut fixed_units: Vec<i32> = Vec::new();
    for idx in 1..=internal.max_var {
        let tmp = internal.fixed(idx);
        if tmp != 0 {
            m += 1;
            fixed_units.push(if tmp < 0 { -idx } else { idx });
        }
    }
    let mut clause_lines: Vec<String> = Vec::new();
    for c in internal.clauses.clone() {
        let clause = unsafe { &*c };
        if clause.garbage() {
            continue;
        }
        m += 1;
        let mut line = String::new();
        for lit in clause.lits() {
            line.push_str(&format!("{} ", lit));
        }
        line.push_str("0\n");
        clause_lines.push(line);
    }
    out.push_str(&format!("p cnf {} {}\n", internal.max_var, m));
    for u in fixed_units {
        out.push_str(&format!("{} 0\n", u));
    }
    for l in clause_lines {
        out.push_str(&l);
    }
    for a in &internal.assumptions {
        out.push_str(&format!("{} 0\n", a));
    }
    print!("{}", out);
    let _ = std::io::stdout().flush();
}

/// 'Solver::traverse_clauses' with a discarding mock iterator:
/// frozen units first, then the irredundant internal clauses
/// (externalized, satisfied clauses skipped), as in
/// 'solver_collect_clauses' in solver.rs.
fn traverse_clauses_mock(solver: &Solver) {
    let internal: &crate::internal::Internal = unsafe { &*solver.internal };
    let mut clauses: Vec<Vec<i32>> = Vec::new();
    if internal.unsat {
        clauses.push(Vec::new());
    } else {
        for idx in 1..=internal.ext_max_var {
            if !mobical_elit_frozen(internal, idx) {
                continue;
            }
            let tmp = mobical_elit_fixed(internal, idx);
            if tmp == 0 {
                continue;
            }
            clauses.push(vec![if tmp < 0 { -idx } else { idx }]);
        }
        for c in internal.clauses.clone() {
            let clause = unsafe { &*c };
            if clause.garbage() || clause.redundant() {
                continue;
            }
            let mut satisfied = false;
            let mut eclause: Vec<i32> = Vec::new();
            for ilit in clause.lits() {
                let tmp = internal.fixed(*ilit);
                if tmp > 0 {
                    satisfied = true;
                    break;
                }
                if tmp < 0 {
                    continue;
                }
                if ((*ilit).unsigned_abs() as usize) < internal.i2e.len()
                    && internal.i2e[(*ilit).unsigned_abs() as usize] != 0
                {
                    eclause.push(internal.externalize(*ilit));
                }
            }
            if !satisfied {
                clauses.push(eclause);
            }
        }
    }
    // MockClauseIterator::clause returns true and discards.
    let total: usize = clauses.iter().map(|c| c.len()).sum();
    let _ = total;
}

/// 'Internal::traverse_constraint' with a discarding mock iterator.
fn traverse_constraint_mock(solver: &Solver) {
    let internal: &crate::internal::Internal = unsafe { &*solver.internal };
    if internal.constraint.is_empty() && !internal.unsat_constraint {
        return;
    }
    if internal.unsat {
        return; // the mock iterator accepts the empty clause
    }
    let mut eclause: Vec<i32> = Vec::new();
    let mut satisfied = false;
    for ilit in &internal.constraint {
        let tmp = internal.fixed(*ilit);
        if tmp > 0 {
            satisfied = true;
            break;
        }
        if tmp < 0 {
            continue;
        }
        eclause.push(internal.externalize(*ilit));
    }
    let _ = (eclause, satisfied);
}

/// Mock 'ClauseIterator' ('MockClauseIterator' in C++).
struct MockClauseSink {
    count: usize,
}

impl ClauseIterator for MockClauseSink {
    fn clause(&mut self, _clause: &[i32]) -> bool {
        self.count += 1;
        true
    }
}

/// Mock 'WitnessIterator' ('MockWitnessIterator' in C++).
struct MockWitnessSink {
    count: usize,
}

impl WitnessIterator for MockWitnessSink {
    fn witness(&mut self, clause: &[i32], witness: &[i32], _id: i64) -> bool {
        let _ = (clause.len(), witness.len());
        self.count += 1;
        true
    }
}

/// Non-frozen root units as witnesses ('External::
/// traverse_all_non_frozen_units_as_witnesses').
fn non_frozen_units_as_witnesses(
    internal: &crate::internal::Internal,
    sink: &mut dyn WitnessIterator,
) {
    if internal.unsat {
        return;
    }
    for idx in 1..=internal.ext_max_var {
        if mobical_elit_frozen(internal, idx) {
            continue;
        }
        let tmp = mobical_elit_fixed(internal, idx);
        if tmp == 0 {
            continue;
        }
        let unit = if tmp < 0 { -idx } else { idx };
        if !sink.witness(&[unit], &[unit], 0) {
            return;
        }
    }
}

/// 'Solver::traverse_witnesses_backward' / '_forward' with a
/// discarding mock iterator (units first for backward, last for
/// forward, as upstream).
fn traverse_witnesses_mock(solver: &mut Solver, forward: bool) {
    let ptr = solver.internal;
    let mut sink = MockWitnessSink { count: 0 };
    if forward {
        unsafe { &mut *ptr }.traverse_witnesses_forward(&mut sink);
        let internal: &crate::internal::Internal = unsafe { &*ptr };
        non_frozen_units_as_witnesses(internal, &mut sink);
    } else {
        {
            let internal: &crate::internal::Internal = unsafe { &*ptr };
            non_frozen_units_as_witnesses(internal, &mut sink);
        }
        unsafe { &mut *ptr }.traverse_witnesses_backward(&mut sink);
    }
    let _ = sink.count;
}

/// 'Solver::write_extension': non-frozen units, then the backward
/// witness traversal, written as 'clause 0 witness 0' lines
/// ('WitnessWriter' in legacy/src/solver.cpp).
fn write_extension_to_path(solver: &mut Solver, path: &str) -> Result<(), String> {
    struct ExtensionSink {
        text: String,
        wishes: usize,
    }
    impl ExtensionSink {
        fn write_entry(&mut self, clause: &[i32], witness: &[i32]) -> bool {
            for &lit in clause {
                self.text.push_str(&format!("{} ", lit));
            }
            self.text.push_str("0 ");
            for &lit in witness {
                self.text.push_str(&format!("{} ", lit));
            }
            self.text.push_str("0\n");
            self.wishes += 1;
            true
        }
    }
    impl WitnessIterator for ExtensionSink {
        fn witness(&mut self, clause: &[i32], witness: &[i32], _id: i64) -> bool {
            self.write_entry(clause, witness)
        }
    }
    let mut sink = ExtensionSink { text: String::new(), wishes: 0 };
    {
        let internal: &crate::internal::Internal = unsafe { &*solver.internal };
        if !internal.unsat {
            for idx in 1..=internal.ext_max_var {
                if mobical_elit_frozen(internal, idx) {
                    continue;
                }
                let tmp = mobical_elit_fixed(internal, idx);
                if tmp == 0 {
                    continue;
                }
                let unit = if tmp < 0 { -idx } else { idx };
                sink.write_entry(&[unit], &[unit]);
            }
        }
    }
    let ptr = solver.internal;
    let _ = unsafe { &mut *ptr }.traverse_witnesses_backward(&mut sink);
    let _ = sink.wishes;
    write_text_file(path, &sink.text)
}

fn execute_one(
    call: &mut Call,
    solver_opt: &mut Option<Solver>,
    map_opt: &mut Option<ExtendMap>,
    mob: &mut Mobical,
    tracked: &mut Vec<Vec<i32>>,
    current: &mut Vec<i32>,
    prop: &mut PropExecState,
) -> Result<(), String> {
    mob.note_call_executed(call.typ);
    call.executed = true;
    let catching = !mob.donot.catching;

    // Calls that do not need a live solver (bodies in the
    // `exec_*` handlers below).
    match call.typ {
        CallType::Init => {
            return exec_init(call, solver_opt, map_opt, mob, tracked, current, prop, catching);
        }
        CallType::Reset => {
            return exec_reset(solver_opt, map_opt, mob, tracked, current, prop);
        }
        CallType::MaxAlloc => {
            return exec_max_alloc(call, mob, prop, catching);
        }
        CallType::LeakAlloc => {
            return exec_leak_alloc(call, mob, prop, catching);
        }
        CallType::Terminate => {
            return exec_terminate(call, mob, prop, catching);
        }
        _ => {}
    }

    if solver_opt.is_none() || map_opt.is_none() {
        if catching {
            caught(mob, call);
            return Ok(());
        }
        return Err(format!("'{}' without 'init'", call.keyword()));
    }
    // Raw pointers for the replay propagator context (computed
    // before the mutable borrows below are taken).
    let solver_opt_ptr = solver_opt as *mut Option<Solver>;
    let map_opt_ptr = map_opt as *mut Option<ExtendMap>;
    let state = solver_opt.as_mut().unwrap().state();
    let ready = matches!(state, State::Configuring | State::Steady | State::Satisfied | State::Unsatisfied | State::Inconclusive);
    let valid_or_solving = ready
        || matches!(state, State::Adding | State::AddingConstraint | State::Solving);
    let mut ctx = ExecCtx {
        call,
        solver: solver_opt.as_mut().unwrap(),
        map: map_opt.as_mut().unwrap(),
        mob,
        tracked,
        current,
        prop,
        catching,
        ready,
        valid_or_solving,
        state,
        solver_opt_ptr,
        map_opt_ptr,
    };

    // Slim dispatch to the per-`CallType` `exec_*` handlers below
    // (bodies extracted verbatim, in the original order and with
    // the original guards/trace calls).  Trivial one-line arms
    // (options/optimize/getters, stats, dump, traverse sinks)
    // stay inline.
    match ctx.call.typ {
        CallType::Set => exec_set(&mut ctx),
        CallType::Configure => exec_configure(&mut ctx),
        CallType::PrintOptions => {
            ctx.solver.options();
            Ok(())
        }
        CallType::Limit => exec_limit(&mut ctx),
        CallType::Optimize => {
            ctx.mob.trace_api(&format!("optimize {}", ctx.call.val));
            ctx.solver.optimize(ctx.call.val);
            Ok(())
        }
        CallType::Vars => {
            ctx.mob.trace_api("vars");
            ctx.call.res = ctx.solver.vars() as i64;
            Ok(())
        }
        CallType::Active => {
            ctx.mob.trace_api("active");
            ctx.call.res = ctx.solver.active() as i64;
            Ok(())
        }
        CallType::Redundant => {
            ctx.mob.trace_api("redundant");
            ctx.call.res = ctx.solver.redundant();
            Ok(())
        }
        CallType::Irredundant => {
            ctx.mob.trace_api("irredundant");
            ctx.call.res = ctx.solver.irredundant();
            Ok(())
        }
        CallType::Resize => exec_resize(&mut ctx),
        CallType::DeclareVars => exec_declare_vars(&mut ctx),
        CallType::Declare => exec_declare(&mut ctx),
        CallType::Phase => exec_phase(&mut ctx),
        CallType::UnPhase => exec_unphase(&mut ctx),
        CallType::Add => exec_add(&mut ctx),
        CallType::Constrain => exec_constrain(&mut ctx),
        CallType::Assume => exec_assume(&mut ctx),
        CallType::ResetAssumptions => exec_reset_assumptions(&mut ctx),
        CallType::Solve => exec_solve(&mut ctx),
        CallType::Simplify => exec_simplify(&mut ctx),
        CallType::Propagate => exec_propagate(&mut ctx),
        CallType::Implied => exec_implied(&mut ctx),
        CallType::Lookahead => exec_lookahead(&mut ctx),
        CallType::Cubing => exec_cubing(&mut ctx),
        CallType::Val => exec_val(&mut ctx),
        CallType::Flip => exec_flip(&mut ctx),
        CallType::Flippable => exec_flippable(&mut ctx),
        CallType::Failed => exec_failed(&mut ctx),
        CallType::Fixed => exec_fixed(&mut ctx),
        CallType::Conclude => exec_conclude(&mut ctx),
        CallType::Freeze => exec_freeze(&mut ctx),
        CallType::Melt => exec_melt(&mut ctx),
        CallType::Frozen => exec_frozen(&mut ctx),
        CallType::Stats => {
            ctx.mob.trace_api("stats");
            ctx.solver.statistics();
            Ok(())
        }
        CallType::ReadDimacs => exec_read_dimacs(&mut ctx),
        CallType::WriteDimacs => exec_write_dimacs(&mut ctx),
        CallType::ReadSolution => exec_read_solution(&mut ctx),
        CallType::Copy => exec_copy(&mut ctx),
        CallType::Connect => exec_connect(&mut ctx),
        CallType::Disconnect => exec_disconnect(&mut ctx),
        CallType::Observe => exec_observe(&mut ctx),
        CallType::UnObserve => exec_unobserve(&mut ctx),
        CallType::ResetObserved => exec_reset_observed(&mut ctx),
        CallType::IsWitness => exec_is_witness(&mut ctx),
        CallType::Observed => exec_observed(&mut ctx),
        CallType::IsDecision => exec_is_decision(&mut ctx),
        CallType::ForceBacktrack => exec_force_backtrack(&mut ctx),
        CallType::ForceUnassign => exec_force_unassign(&mut ctx),
        CallType::Lemma => exec_lemma(&mut ctx),
        CallType::Decide => exec_decide(&mut ctx),
        CallType::Force => exec_force(&mut ctx),
        CallType::CbDecide | CallType::CbPropagate | CallType::CbHasClause
        | CallType::CbAddClause | CallType::CbAddReason | CallType::CbCheckModel
        | CallType::NotifyAssignment | CallType::NotifyBacktrack | CallType::NotifyLevel => exec_replay_cb(&mut ctx),
        CallType::Dump => {
            ctx.solver.dump_cnf();
            Ok(())
        }
        CallType::TraceProof => exec_trace_proof(&mut ctx),
        CallType::FlushProofTrace => exec_flush_proof_trace(&mut ctx),
        CallType::CloseProofTrace => exec_close_proof_trace(&mut ctx),
        CallType::TraverseClauses => {
            let mut sink = MockClauseSink { count: 0 };
            ctx.solver.traverse_clauses(&mut sink);
            Ok(())
        }
        CallType::TraverseConstraint => {
            let mut sink = MockClauseSink { count: 0 };
            ctx.solver.traverse_constraint(&mut sink);
            Ok(())
        }
        CallType::TraverseWitnessesBackward => {
            let mut sink = MockWitnessSink { count: 0 };
            ctx.solver.traverse_witnesses_backward(&mut sink);
            Ok(())
        }
        CallType::TraverseWitnessesForward => {
            let mut sink = MockWitnessSink { count: 0 };
            ctx.solver.traverse_witnesses_forward(&mut sink);
            Ok(())
        }
        CallType::WriteExtension => exec_write_extension(&mut ctx),
        _ => {
            // Init/Reset/memory calls handled above.
            caught(ctx.mob, ctx.call);
            Ok(())
        }
    }
}


/*========================================================================*/
// Per-`CallType` handlers extracted from `execute_one` (pure
// mechanical extraction: same order, guards and `trace_api`
// calls as the original match arms; in `exec_*` bodies `ctx.`
// prefixes the former `execute_one` locals, and the `valid_lit`
// closure became the `ExecCtx::valid_lit` method).

struct ExecCtx<'a> {
    call: &'a mut Call,
    solver: &'a mut Solver,
    map: &'a mut ExtendMap,
    mob: &'a mut Mobical,
    tracked: &'a mut Vec<Vec<i32>>,
    current: &'a mut Vec<i32>,
    prop: &'a mut PropExecState,
    catching: bool,
    ready: bool,
    valid_or_solving: bool,
    state: State,
    solver_opt_ptr: *mut Option<Solver>,
    map_opt_ptr: *mut Option<ExtendMap>,
}

impl ExecCtx<'_> {
    fn valid_lit(&self, lit: i32) -> bool {
        lit != 0 && lit != i32::MIN
    }
}


fn exec_init(
    call: &mut Call,
    solver_opt: &mut Option<Solver>,
    map_opt: &mut Option<ExtendMap>,
    mob: &mut Mobical,
    tracked: &mut Vec<Vec<i32>>,
    current: &mut Vec<i32>,
    prop: &mut PropExecState,
    catching: bool,
) -> Result<(), String> {
    if solver_opt.is_some() {
        if catching {
            caught(mob, call);
            return Ok(());
        }
        return Err("second 'init' call".to_string());
    }
    *solver_opt = Some(Solver::new());
    *map_opt = Some(ExtendMap::new());
    tracked.clear();
    current.clear();
    prop.fuzz.borrow_mut().leak_allocs.clear();
    if mob.add_set_log_to_true {
        if let Some(s) = solver_opt.as_mut() {
            let _ = s.set("log", 1);
        }
    }
    // Upstream enables tracing right after 'init' executes
    // ('Trace::execute(FILE *)': 'trace_api_calls' writes
    // the 'init' line), before the fixed options are
    // forced; the preceding 'set log 1' is not traced.
    // A cloned descriptor keeps the mobical file open
    // across later 'init'/'reset' cycles.
    if mob.trace_file.is_some() {
        if let Ok(file) = mob.trace_file.as_ref().unwrap().try_clone() {
            solver_opt.as_mut().unwrap().trace_api_calls_file(file);
        }
    }
    // MOBICAL_TERMINATE: connect the terminator (never
    // disconnected, as upstream).
    if mob.terminator {
        let cell = prop.fuzz.borrow().terminator.clone();
        solver_opt.as_mut().unwrap().connect_terminator(Box::new(MobicalTerminator {
            cell,
            shared_addr: mob.shared_addr,
        }));
    }
    apply_fixed_options(
        mob,
        solver_opt.as_mut().unwrap(),
        map_opt.as_mut().unwrap(),
    );
    return Ok(());
}

fn exec_reset(
    solver_opt: &mut Option<Solver>,
    map_opt: &mut Option<ExtendMap>,
    mob: &mut Mobical,
    tracked: &mut Vec<Vec<i32>>,
    current: &mut Vec<i32>,
    prop: &mut PropExecState,
) -> Result<(), String> {
    if mob.summary != 0 {
        if let Some(s) = solver_opt.as_ref() {
            mob.add_statistics(s);
        }
    }
    // The solver destructor traces 'reset' (upstream
    // 'Solver::~Solver') while the trace file is open.
    if solver_opt.is_some() {
        mob.trace_api("reset");
    }
    *solver_opt = None;
    *map_opt = None;
    // A propagator still connected at 'reset' is dropped
    // with the solver; clear the per-execution handles
    // (deviation (c) in the header comment).
    prop.mock = None;
    prop.replay = None;
    tracked.clear();
    current.clear();
    // MOBICAL_MEMORY subset: the executor allocations freed
    // here are exactly the tracked ones, so no leak remains.
    prop.fuzz.borrow_mut().leak_allocs.clear();
    return Ok(());
}

fn exec_max_alloc(
    call: &mut Call,
    mob: &mut Mobical,
    prop: &mut PropExecState,
    catching: bool,
) -> Result<(), String> {
    if catching && !mob.bad_alloc {
        caught(mob, call);
        return Ok(());
    }
    let mut f = prop.fuzz.borrow_mut();
    f.bad_alloc_limit = call.val as i64;
    f.bad_alloc_size = 0;
    f.bad_failed = false;
    return Ok(());
}

fn exec_leak_alloc(
    call: &mut Call,
    mob: &mut Mobical,
    prop: &mut PropExecState,
    catching: bool,
) -> Result<(), String> {
    if catching && !mob.leak_alloc {
        caught(mob, call);
        return Ok(());
    }
    let mut f = prop.fuzz.borrow_mut();
    f.leak_tracking = true;
    f.leak_allocs.clear();
    return Ok(());
}

fn exec_terminate(
    call: &mut Call,
    mob: &mut Mobical,
    prop: &mut PropExecState,
    catching: bool,
) -> Result<(), String> {
    if catching && !mob.terminator {
        caught(mob, call);
        return Ok(());
    }
    let f = prop.fuzz.borrow();
    let mut cell = f.terminator.borrow_mut();
    cell.enabled = true;
    cell.remaining = call.val as i64;
    cell.call_index = f.current_call_index;
    cell.fired = false;
    return Ok(());
}

fn exec_set(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && ctx.state != State::Configuring && !matches!(ctx.call.name.as_str(), "log" | "quiet" | "report" | "verbose") {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("set {} {}", ctx.call.name, ctx.call.val));
    if !ctx.solver.set(&ctx.call.name.clone(), ctx.call.val) {
        caught(ctx.mob, ctx.call);
    }
    if ctx.call.name == "factorcheck" {
        ctx.map.factor_check = ctx.call.val != 0;
    }
    Ok(())
}

fn exec_configure(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && ctx.state != State::Configuring {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("configure {}", ctx.call.name));
    if !ctx.solver.configure(&ctx.call.name.clone()) {
        caught(ctx.mob, ctx.call);
    }
    apply_fixed_options(ctx.mob, ctx.solver, ctx.map);
    Ok(())
}

fn exec_limit(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let ok = Solver::is_valid_limit(&ctx.call.name)
        && ctx.call.large_val >= i32::MIN as i64
        && ctx.call.large_val <= i32::MAX as i64;
    if ctx.catching && !ok {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    if ok {
        ctx.mob.trace_api(&format!("limit {} {}", ctx.call.name, ctx.call.large_val));
        ctx.solver.limit(&ctx.call.name.clone(), ctx.call.large_val as i32);
    }
    Ok(())
}

fn exec_resize(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.call.arg >= 0 {
        ctx.map.extend_map_to(ctx.call.arg);
        ctx.mob.trace_api(&format!("resize {}", ctx.call.arg));
        ctx.solver.resize(ctx.call.arg);
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
    }
    Ok(())
}

fn exec_declare_vars(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.call.arg >= 0 {
        if !ctx.mob.donot.extend_map {
            ctx.map.extend_map_by(ctx.solver, ctx.call.arg);
        }
        ctx.mob.trace_api(&format!("declare_vars {}", ctx.call.arg));
        ctx.solver.declare_more_variables(ctx.call.arg);
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
    }
    Ok(())
}

fn exec_declare(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if !ctx.mob.donot.extend_map {
        ctx.map.extend_map_by(ctx.solver, 1);
    }
    ctx.mob.trace_api("declare_var");
    ctx.solver.declare_one_more_variable();
    Ok(())
}

fn exec_phase(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if ctx.valid_lit(lit) || ctx.catching {
        if ctx.valid_lit(lit) {
            ctx.mob.trace_api(&format!("phase {}", lit));
            ctx.solver.phase(lit);
        }
    }
    Ok(())
}

fn exec_unphase(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
    if ctx.valid_lit(lit) {
        ctx.mob.trace_api(&format!("unphase {}", lit));
        ctx.solver.unphase(lit);
    }
    Ok(())
}

fn exec_add(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if lit != 0 {
        ctx.current.push(lit);
    } else {
        ctx.tracked.push(std::mem::take(ctx.current));
    }
    if lit == i32::MIN && ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("add {}", lit));
    let bytes = if lit != 0 {
        4
    } else {
        ctx.tracked.last().map(|c| 4 * c.len() as i64 + 8).unwrap_or(8)
    };
    ctx.solver.add(lit);
    fuzz_account(ctx.mob, &ctx.prop.fuzz, bytes);
    Ok(())
}

fn exec_constrain(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if lit == i32::MIN && ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("constrain {}", lit));
    ctx.solver.constrain(lit);
    if lit != 0 {
        fuzz_account(ctx.mob, &ctx.prop.fuzz, 4);
    }
    Ok(())
}

fn exec_assume(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if !ctx.valid_lit(lit) {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("invalid assumption literal".to_string());
    }
    if ctx.catching && !ctx.ready {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("assume {}", lit));
    ctx.solver.assume(lit);
    Ok(())
}

fn exec_reset_assumptions(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !ctx.ready {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api("reset_assumptions");
    ctx.solver.reset_assumptions();
    Ok(())
}

fn exec_solve(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !ctx.ready {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api("solve");
    ctx.call.res = ctx.solver.solve() as i64;
    check_model_after_solve(ctx.solver, ctx.tracked)?;
    Ok(())
}

fn exec_simplify(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !ctx.ready {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("simplify {}", ctx.call.arg));
    ctx.call.res = ctx.solver.simplify(ctx.call.arg) as i64;
    check_model_after_solve(ctx.solver, ctx.tracked)?;
    Ok(())
}

fn exec_propagate(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !ctx.ready {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api("propagate_assumptions");
    // C++ discards the result of 'propagate'.
    let _ = ctx.solver.propagate();
    check_model_after_solve(ctx.solver, ctx.tracked)?;
    Ok(())
}

fn exec_implied(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !matches!(ctx.state, State::Satisfied | State::Inconclusive) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    let mut entrailed: Vec<i32> = Vec::new();
    ctx.mob.trace_api("implied");
    ctx.solver.implied(&mut entrailed);
    Ok(())
}

fn exec_lookahead(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && matches!(ctx.state, State::Satisfied | State::Unsatisfied) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api("lookahead");
    ctx.call.res = ctx.solver.lookahead() as i64;
    check_model_after_solve(ctx.solver, ctx.tracked)?;
    Ok(())
}

fn exec_cubing(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && matches!(ctx.state, State::Satisfied | State::Unsatisfied) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    // 'res' holds the min depth (C++ bug-compatible).
    ctx.mob.trace_api(&format!("generate_cubes {} {}", ctx.call.arg, ctx.call.res as i32));
    let _ = ctx.solver.generate_cubes(ctx.call.arg, ctx.call.res as i32);
    check_model_after_solve(ctx.solver, ctx.tracked)?;
    Ok(())
}

fn exec_val(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
    if ctx.catching && (ctx.state != State::Satisfied || !ctx.valid_lit(lit)) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("val {} 1", lit));
    ctx.call.res = ctx.solver.val(lit, true) as i64;
    Ok(())
}

fn exec_flip(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
    if ctx.catching && (ctx.state != State::Satisfied || !ctx.valid_lit(lit)) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("flip {}", lit));
    ctx.call.res = ctx.solver.flip(lit) as i64;
    Ok(())
}

fn exec_flippable(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
    if ctx.catching && (ctx.state != State::Satisfied || !ctx.valid_lit(lit)) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("flippable {}", lit));
    ctx.call.res = ctx.solver.flippable(lit) as i64;
    Ok(())
}

fn exec_failed(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
    if ctx.catching && (ctx.state != State::Unsatisfied || !ctx.valid_lit(lit)) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("failed {}", lit));
    ctx.call.res = ctx.solver.failed(lit) as i64;
    Ok(())
}

fn exec_fixed(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
    if !ctx.valid_lit(lit) {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("invalid literal for 'fixed'".to_string());
    }
    ctx.mob.trace_api(&format!("fixed {}", lit));
    ctx.call.res = ctx.solver.fixed(lit) as i64;
    Ok(())
}

fn exec_conclude(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !matches!(ctx.state, State::Satisfied | State::Unsatisfied | State::Inconclusive) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api("conclude");
    ctx.solver.conclude();
    Ok(())
}

fn exec_freeze(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if ctx.catching && (!ctx.ready || !ctx.valid_lit(lit)) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("freeze {}", lit));
    ctx.solver.freeze(lit);
    Ok(())
}

fn exec_melt(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if !ctx.valid_lit(lit) || (ctx.catching && !ctx.solver.frozen(lit)) {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api(&format!("melt {}", lit));
    ctx.solver.melt(lit);
    Ok(())
}

fn exec_frozen(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
    if !ctx.valid_lit(lit) {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("invalid literal for 'frozen'".to_string());
    }
    ctx.mob.trace_api(&format!("frozen {}", lit));
    ctx.call.res = ctx.solver.frozen(lit) as i64;
    Ok(())
}

fn exec_read_dimacs(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let path = ctx.call.name.clone();
    let text = match read_text_file(&path) {
        Ok(t) => t,
        Err(e) => {
            if ctx.catching {
                caught(ctx.mob, ctx.call);
                return Ok(());
            }
            return Err(format!("'read_dimacs {}': {}", path, e));
        }
    };
    let formula = match parse_dimacs(&text) {
        Ok(f) => f,
        Err(e) => {
            if ctx.catching {
                caught(ctx.mob, ctx.call);
                return Ok(());
            }
            return Err(format!("'read_dimacs {}': {}", path, e));
        }
    };
    for clause in &formula.clauses {
        for &lit in clause {
            if !ctx.mob.donot.extend_map {
                ctx.map.extend_map_to(lit);
            }
            let m = if ctx.mob.donot.extend_map { lit } else { ctx.map.map_arg(ctx.solver, lit, true) };
            ctx.current.push(m);
            ctx.solver.add(m);
            fuzz_account(ctx.mob, &ctx.prop.fuzz, 4);
        }
        ctx.tracked.push(std::mem::take(ctx.current));
        ctx.solver.add(0);
    }
    Ok(())
}

fn exec_write_dimacs(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    // The executor-tracked implementation below does not
    // call 'Solver::write_dimacs'; emit its trace lines
    // (and the two nested 'traverse_clauses' lines) through
    // the solver's trace writer.
    ctx.solver.trace_api_call(&format!("write_dimacs {} {}", ctx.call.name, ctx.call.arg));
    ctx.solver.trace_api_call("traverse_clauses");
    ctx.solver.trace_api_call("traverse_clauses");
    let path = ctx.call.name.clone();
    let mut out = String::new();
    let ext_max_var = unsafe { (*ctx.solver.internal).ext_max_var };
    let nv = (ext_max_var.max(ctx.call.arg)).max(0) as usize;
    out.push_str(&format!("p cnf {} {}\n", nv, ctx.tracked.len()));
    for clause in ctx.tracked.iter() {
        for &l in clause {
            out.push_str(&format!("{} ", l));
        }
        out.push_str("0\n");
    }
    if let Err(e) = write_text_file(&path, &out) {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err(format!("'write_dimacs {}': {}", path, e));
    }
    Ok(())
}

fn exec_read_solution(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    ctx.solver.trace_api_call(&format!("read_solution {}", ctx.call.name));
    let path = ctx.call.name.clone();
    let text = match read_text_file(&path) {
        Ok(t) => t,
        Err(e) => {
            if ctx.catching {
                caught(ctx.mob, ctx.call);
                return Ok(());
            }
            return Err(format!("'read_solution {}': {}", path, e));
        }
    };
    let model = parse_solution_text(&text);
    let mut max_var = 0usize;
    for c in ctx.tracked.iter() {
        for &l in c {
            max_var = max_var.max(l.unsigned_abs() as usize);
        }
    }
    let mut assignment = vec![false; max_var + 1];
    for &l in &model {
        let v = l.unsigned_abs() as usize;
        if v >= assignment.len() {
            assignment.resize(v + 1, false);
        }
        assignment[v] = l > 0;
    }
    if !ctx.tracked.is_empty() {
        if let Some(ci) = check_model(ctx.tracked, &assignment) {
            return Err(format!("solution falsifies clause {} {:?}", ci, ctx.tracked[ci]));
        }
    }
    Ok(())
}

fn exec_copy(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !ctx.ready {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    ctx.mob.trace_api("copy");
    ctx.mob.trace_api("traverse_clauses");
    ctx.mob.trace_api("traverse_witnesses_forward");
    let mut other = Solver::new();
    ctx.solver.copy(&mut other);
    Ok(())
}

fn exec_connect(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !ctx.ready {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    if ctx.solver.propagator_connected() || ctx.prop.mock.is_some() || ctx.prop.replay.is_some() {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("can not connect more than one propagator".to_string());
    }
    if ctx.mob.donot.mock_propagator {
        // Renamed from `ctx` (as in the original arm) so it does
        // not shadow the `ExecCtx` parameter of this handler.
        let replay_ctx = ReplayCtx {
            solver_opt: ctx.solver_opt_ptr,
            map_opt: ctx.map_opt_ptr,
            mob: ctx.mob as *mut Mobical,
            tracked: ctx.tracked as *mut Vec<Vec<i32>>,
            current: ctx.current as *mut Vec<i32>,
            prop: ctx.prop as *mut PropExecState,
            trace: std::ptr::null_mut(),
        };
        let inner = Rc::new(RefCell::new(ReplayInner { actions: Vec::new(), current: 0, ctx: Some(replay_ctx) }));
        ctx.mob.trace_api("connect_external_propagator");
        ctx.solver.connect_external_propagator(Box::new(ReplayPropagator { inner: inner.clone() }));
        ctx.prop.replay = Some(inner);
    } else {
        let shared: MockShared = Rc::new(RefCell::new(MockInner::new(ctx.mob.donot.catching)));
        let solver_ptr = ctx.solver as *mut Solver;
        ctx.mob.trace_api("connect_external_propagator");
        ctx.solver.connect_external_propagator(Box::new(MockPropagator { shared: shared.clone(), solver: solver_ptr, mob: ctx.mob as *mut Mobical }));
        ctx.mob.trace_api("connect_fixed_listener");
        ctx.solver.connect_fixed_listener(Box::new(MockFixedListener { shared: shared.clone() }));
        mock_collect_prev_fixed(&shared, ctx.solver);
        ctx.prop.mock = Some(shared);
    }
    Ok(())
}

fn exec_disconnect(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !ctx.ready {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    if ctx.mob.donot.mock_propagator {
        if ctx.solver.propagator_connected() && ctx.prop.replay.is_some() {
            ctx.mob.trace_api("disconnect_external_propagator");
            ctx.solver.disconnect_external_propagator();
            ctx.prop.replay = None;
        } else if !ctx.catching {
            return Err("can not disconnect propagator without a connected propagator".to_string());
        }
    } else if ctx.solver.propagator_connected() && ctx.prop.mock.is_some() {
        ctx.mob.trace_api("disconnect_fixed_listener");
        ctx.solver.disconnect_fixed_listener();
        ctx.mob.trace_api("disconnect_external_propagator");
        ctx.solver.disconnect_external_propagator();
        ctx.prop.mock = None;
    } else if !ctx.catching {
        return Err("can not disconnect propagator without a connected propagator".to_string());
    }
    Ok(())
}

fn exec_observe(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if !ctx.valid_lit(lit) || (ctx.catching && !ctx.valid_or_solving) {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("invalid literal for 'observe'".to_string());
    }
    if ctx.mob.donot.mock_propagator {
        if ctx.catching && !ctx.solver.propagator_connected() {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        ctx.mob.trace_api(&format!("observe {}", lit));
        ctx.solver.add_observed_var(lit);
    } else if ctx.solver.propagator_connected() {
        match ctx.prop.mock.clone() {
            Some(shared) => {
                ctx.mob.trace_api(&format!("observe {}", lit));
                mock_add_observed(&shared, ctx.solver, lit);
            }
            None => {
                if ctx.catching {
                    caught(ctx.mob, ctx.call);
                    return Ok(());
                }
                return Err("'observe' without mock propagator".to_string());
            }
        }
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    } else {
        return Err("can not observe variables without a connected propagator".to_string());
    }
    Ok(())
}

fn exec_unobserve(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if !ctx.valid_lit(lit) || (ctx.catching && !ctx.valid_or_solving) {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("invalid literal for 'unobserve'".to_string());
    }
    if ctx.mob.donot.mock_propagator {
        if ctx.catching && !ctx.solver.propagator_connected() {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        ctx.mob.trace_api(&format!("unobserve {}", lit));
        ctx.solver.remove_observed_var(lit);
    } else if ctx.solver.propagator_connected() {
        match ctx.prop.mock.clone() {
            Some(shared) => {
                ctx.mob.trace_api(&format!("unobserve {}", lit));
                mock_remove_observed(&shared, ctx.solver, lit);
            }
            None => {
                if ctx.catching {
                    caught(ctx.mob, ctx.call);
                    return Ok(());
                }
                return Err("'unobserve' without mock propagator".to_string());
            }
        }
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    } else {
        return Err("can not unobserve variables without a connected propagator".to_string());
    }
    Ok(())
}

fn exec_reset_observed(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && !ctx.valid_or_solving {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    if ctx.mob.donot.mock_propagator {
        if ctx.catching && !ctx.solver.propagator_connected() {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        ctx.mob.trace_api("reset_observed");
        ctx.solver.reset_observed_vars();
    } else if ctx.solver.propagator_connected() {
        match ctx.prop.mock.clone() {
            Some(shared) => {
                ctx.mob.trace_api("reset_observed");
                mock_reset_observed(&shared, ctx.solver);
            }
            None => {
                if ctx.catching {
                    caught(ctx.mob, ctx.call);
                    return Ok(());
                }
                return Err("'reset_observed' without mock propagator".to_string());
            }
        }
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    } else {
        return Err("can not reset observed variables without a connected propagator".to_string());
    }
    Ok(())
}

fn exec_is_witness(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if !ctx.valid_lit(lit) || (ctx.catching && !ctx.valid_or_solving) {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("invalid literal for 'is_witness'".to_string());
    }
    ctx.call.res = ctx.solver.is_witness(lit) as i64;
    Ok(())
}

fn exec_observed(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if !ctx.valid_lit(lit) || (ctx.catching && !ctx.valid_or_solving) {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("invalid literal for 'observed'".to_string());
    }
    ctx.mob.trace_api(&format!("observed {}", lit));
    ctx.call.res = ctx.solver.observed(lit) as i64;
    Ok(())
}

fn exec_is_decision(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    if !ctx.valid_lit(lit) || (ctx.catching && !ctx.valid_or_solving) {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("invalid literal for 'is_decision'".to_string());
    }
    ctx.mob.trace_api(&format!("is_decision {}", lit));
    ctx.call.res = ctx.solver.is_decision(lit) as i64;
    Ok(())
}

fn exec_force_backtrack(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    // 'arg' is a decision level (not a literal, unmapped).
    let lvl = ctx.call.arg;
    let allowed = ctx.state == State::Solving
        && ctx.solver.propagator_connected()
        && lvl >= 0
        && lvl < solver_level(ctx.solver)
        && solver_forced_backt_allowed(ctx.solver);
    if allowed {
        ctx.mob.trace_api(&format!("force_backtrack {}", lvl));
        ctx.solver.force_backtrack(lvl);
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    } else {
        return Err("force_backtrack not allowed in this state".to_string());
    }
    Ok(())
}

fn exec_force_unassign(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, true);
    let allowed = ctx.state == State::Solving
        && ctx.valid_lit(lit)
        && ctx.solver.propagator_connected()
        && !solver_force_no_backtrack(ctx.solver)
        && ctx.solver.observed(lit);
    if allowed {
        ctx.mob.trace_api(&format!("force_unassign {}", lit));
        ctx.call.res = ctx.solver.force_unassign(lit) as i64;
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    } else {
        return Err("force_unassign not allowed in this state".to_string());
    }
    Ok(())
}

fn exec_lemma(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if !ctx.mob.donot.mock_propagator && ctx.solver.propagator_connected() {
        match ctx.prop.mock.clone() {
            Some(shared) => {
                let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
                shared.borrow_mut().push_lemma_lit(lit, ctx.call.extra, ctx.call.val);
            }
            None => caught(ctx.mob, ctx.call),
        }
    } else {
        caught(ctx.mob, ctx.call);
    }
    Ok(())
}

fn exec_decide(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if !ctx.mob.donot.mock_propagator && ctx.solver.propagator_connected() {
        match ctx.prop.mock.clone() {
            Some(shared) => {
                let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
                shared.borrow_mut().push_decide_lit(lit, ctx.call.val);
            }
            None => caught(ctx.mob, ctx.call),
        }
    } else {
        caught(ctx.mob, ctx.call);
    }
    Ok(())
}

fn exec_force(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if !ctx.mob.donot.mock_propagator && ctx.solver.propagator_connected() {
        match ctx.prop.mock.clone() {
            Some(shared) => {
                let lit = map_arg(ctx.mob, ctx.call, ctx.solver, ctx.map, false);
                shared.borrow_mut().push_force(lit, ctx.call.extra, ctx.call.val);
            }
            None => caught(ctx.mob, ctx.call),
        }
    } else {
        caught(ctx.mob, ctx.call);
    }
    Ok(())
}

fn exec_replay_cb(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    // Replay actions: queued at 'connect' and consumed by
    // the replay propagator during search.  Reached by the
    // main loop only when unconsumed (deviation (f)).
    if ctx.prop.replay.is_some() && ctx.solver.propagator_connected() {
        // nothing to do here
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    } else {
        return Err(format!("'{}' without replay propagator", ctx.call.keyword()));
    }
    Ok(())
}

fn exec_trace_proof(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.catching && ctx.state != State::Configuring {
        caught(ctx.mob, ctx.call);
        return Ok(());
    }
    if ctx.state != State::Configuring {
        return Err("can only start proof tracing right after initialization".to_string());
    }
    if ctx.solver.proof_trace_open() {
        if ctx.catching {
            caught(ctx.mob, ctx.call);
            return Ok(());
        }
        return Err("proof trace already open".to_string());
    }
    ctx.mob.trace_api(&format!("trace_proof {}", ctx.call.name));
    // Upstream ignores the false-on-open-failure result
    // (it connects a null-file tracer); the Rust solver
    // connects nothing, and flush/close below then take
    // the caught path.
    let _ = ctx.solver.trace_proof(&ctx.call.name.clone());
    Ok(())
}

fn exec_flush_proof_trace(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.solver.proof_trace_open() {
        ctx.mob.trace_api("flush_proof_trace");
        ctx.solver.flush_proof_trace(false);
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    } else {
        return Err("proof is not traced".to_string());
    }
    Ok(())
}

fn exec_close_proof_trace(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    if ctx.solver.proof_trace_open() {
        ctx.mob.trace_api("close_proof_trace");
        ctx.solver.close_proof_trace(false);
    } else if ctx.catching {
        caught(ctx.mob, ctx.call);
        return Ok(());
    } else {
        return Err("proof is not traced".to_string());
    }
    Ok(())
}

fn exec_write_extension(ctx: &mut ExecCtx<'_>) -> Result<(), String> {
    ctx.solver.trace_api_call(&format!("write_extension {}", ctx.call.name));
    ctx.solver.trace_api_call("traverse_witnesses_backward");
    match write_extension_to_path(ctx.solver, &ctx.call.name.clone()) {
        Ok(()) => {}
        Err(e) => {
            if ctx.catching {
                caught(ctx.mob, ctx.call);
                return Ok(());
            }
            return Err(format!("'write_extension {}': {}", ctx.call.name, e));
        }
    }
    Ok(())
}

fn apply_fixed_options(mob: &mut Mobical, solver: &mut Solver, map: &mut ExtendMap) {
    let fixed: Vec<(String, i32)> = mob.mopts.fixed.clone();
    for (name, val) in &fixed {
        if mob.verbose {
            eprintln!("c [mobical] forcing option 'set {} {}'", name, val);
        }
        // `set` only works in the configuring state; after init /
        // configure we are (still) there, so this cannot panic.
        if solver.state() == State::Configuring {
            mob.trace_api(&format!("set {} {}", name, val));
            solver.set(name, *val);
        }
        if name == "factorcheck" {
            map.factor_check = *val != 0;
        }
    }
}

fn read_text_file(path: &str) -> Result<String, String> {
    if path == "-" {
        let mut s = String::new();
        std::io::stdin().read_to_string(&mut s).map_err(|e| e.to_string())?;
        Ok(s)
    } else {
        std::fs::read_to_string(path).map_err(|e| e.to_string())
    }
}

fn write_text_file(path: &str, text: &str) -> Result<(), String> {
    if path == "-" {
        print!("{}", text);
        std::io::stdout().flush().map_err(|e| e.to_string())
    } else {
        std::fs::write(path, text).map_err(|e| e.to_string())
    }
}

/// Parse a solution file (integers, optionally 'v'-prefixed lines,
/// terminated by 0) into signed literals.
pub fn parse_solution_text(text: &str) -> Vec<i32> {
    let mut out = Vec::new();
    for tok in text.split(|c: char| c.is_whitespace()) {
        if tok.is_empty() || tok == "v" || tok == "s" {
            continue;
        }
        if let Ok(v) = tok.parse::<i32>() {
            if v == 0 {
                break;
            }
            out.push(v);
        }
    }
    out
}

/*------------------------------------------------------------------------*/
// Trace reading ('class Reader' + 'Reader::parse').

#[derive(Clone, Copy, PartialEq, Eq)]
enum ReaderState {
    InitState,
    Config,
    Before,
    During,
    After,
    Always,
    ResetState,
}

fn is_valid_char(ch: char) -> bool {
    ch == ' '
        || ch == '-'
        || ('a'..='z').contains(&ch)
        || ('0'..='9').contains(&ch)
        || matches!(ch, '_' | '/' | '.' | 'A'..='Z')
}

fn parse_i32_arg(s: &str) -> Option<i32> {
    let mut v = 0i32;
    if parse_int_str(s, &mut v) { Some(v) } else { None }
}

fn parse_i64_arg(s: &str) -> Option<i64> {
    if let Ok(v) = s.parse::<i64>() {
        Some(v)
    } else if let Ok(v) = s.parse::<f64>() {
        if v >= i64::MIN as f64 && v <= i64::MAX as f64 {
            Some(v as i64)
        } else {
            None
        }
    } else {
        None
    }
}

/// Parse a trace from text.  Mirrors 'Reader::parse': comments and an
/// optional leading line number are allowed, arguments are checked per
/// keyword, the CONFIG/BEFORE/DURING/AFTER structure is enforced when
/// `mob.force.contracts` (`-f`) is set, a missing initial 'init' is
/// inserted, calls after 'reset' are skipped, and the mobical
/// dump/stats/options insertions are applied.
pub fn parse_trace_str(text: &str, mob: &mut Mobical) -> Result<Trace, String> {
    let mut trace = Trace::new(0, 0);
    let enforce = mob.force.contracts;
    let mut state = ReaderState::InitState;
    let mut adding: Option<CallType> = None;
    let mut prev: Option<Call> = None;
    let mut before_trigger: Option<Call> = None;
    let mut connected = false;
    let mut solved = 0i64;

    let err = |msg: String, lineno: usize| -> String { format!("parse error: <trace>:{}: {}", lineno, msg) };

    for (idx, raw_line) in text.lines().enumerate() {
        let lineno = idx + 1;
        // strip trailing comment (' # ...') and whole-line comments
        let line = match raw_line.find('#') {
            Some(0) => continue,
            Some(pos) if pos == 0 || raw_line[..pos].ends_with(' ') => &raw_line[..pos],
            _ => raw_line,
        };
        let line = line.trim_end();
        if line.is_empty() {
            continue;
        }
        for ch in line.chars() {
            if !is_valid_char(ch) {
                return Err(err(format!("invalid character '{}'", ch), lineno));
            }
        }
        if line.len() >= 78 {
            return Err(err("line too large".to_string(), lineno));
        }
        let mut rest = line;
        // optional leading line number
        if rest.as_bytes()[0].is_ascii_digit() {
            let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
            if end == rest.len() {
                return Err(err("incomplete line with only line number".to_string(), lineno));
            }
            if !rest[end..].starts_with(' ') {
                return Err(err("expected space after line number".to_string(), lineno));
            }
            rest = rest[end + 1..].trim_start_matches(' ');
            if rest.is_empty() {
                continue;
            }
        }
        let mut parts = rest.split(' ');
        let keyword = parts.next().unwrap_or("");
        let args: Vec<&str> = parts.collect();
        if keyword.is_empty() || !(keyword.as_bytes()[0].is_ascii_lowercase()) {
            return Err(err("expected keyword to start with lower case letter".to_string(), lineno));
        }
        if args.iter().any(|a| a.is_empty()) {
            return Err(err("empty argument (repeated space)".to_string(), lineno));
        }
        let first = args.first().copied();
        let second = args.get(1).copied();
        let third = args.get(2).copied();
        if args.len() > 3 {
            return Err(err(format!("unexpected space after third argument '{}'", args[3]), lineno));
        }

        let need_first = |kw: &str| -> Result<&str, String> {
            match first {
                Some(f) => Ok(f),
                None => Err(err(format!("argument to '{}' missing", kw), lineno)),
            }
        };
        let int_arg = |s: Option<&str>, kw: &str| -> Result<i32, String> {
            match s {
                Some(v) => parse_i32_arg(v).ok_or_else(|| err(format!("invalid argument '{}' to '{}'", v, kw), lineno)),
                None => Err(err(format!("argument to '{}' missing", kw), lineno)),
            }
        };
        let no_extra = |kw: &str, extra: Option<&str>| -> Result<(), String> {
            match extra {
                Some(e) => Err(err(format!("additional argument '{}' to '{}'", e, kw), lineno)),
                None => Ok(()),
            }
        };
        let warn_invalid_lit = |lit: i32, kw: &str, mob: &mut Mobical, trace: &mut Trace| -> Result<(), String> {
            if lit == i32::MIN {
                if enforce {
                    return Err(err(format!("invalid literal '{}' as argument to '{}'", lit, kw), lineno));
                }
                let msg = format!("invalid literal '{}' as argument to '{}'", lit, kw);
                mob.warning(&msg);
                trace.warnings.push(msg);
            }
            Ok(())
        };

        let c: Option<Call>;
        let mut third_argument = false;
        match keyword {
            "init" => {
                no_extra("init", first)?;
                c = Some(Call::init());
            }
            "set" => {
                let name = need_first("set")?.to_string();
                if !Solver::is_valid_option(&name) {
                    if name == "log" {
                        let msg = "ignoring non-existing option name 'log' (compiled without '-DLOGGING')".to_string();
                        mob.warning(&msg);
                        trace.warnings.push(msg);
                    } else if enforce {
                        return Err(err(format!("non-existing option name '{}'", name), lineno));
                    } else {
                        let msg = format!("non-existing option name '{}'", name);
                        mob.warning(&msg);
                        trace.warnings.push(msg);
                    }
                }
                let v = int_arg(second, "set")?;
                c = Some(Call::set(&name, v));
            }
            "configure" => {
                let name = need_first("configure")?.to_string();
                if !Solver::is_valid_configuration(&name) {
                    if enforce {
                        return Err(err(format!("non-existing configuration '{}'", name), lineno));
                    }
                    let msg = format!("non-existing configuration '{}'", name);
                    mob.warning(&msg);
                    trace.warnings.push(msg);
                }
                no_extra("configure", second)?;
                c = Some(Call::configure(&name));
            }
            "options" => { no_extra("options", first)?; c = Some(Call::new(CallType::PrintOptions)); }
            "limit" => {
                let name = need_first("limit")?.to_string();
                let v = match second {
                    Some(s) => parse_i64_arg(s).ok_or_else(|| err(format!("invalid second argument '{}' to 'limit'", s), lineno))?,
                    None => return Err(err("second argument to 'limit' missing".to_string(), lineno)),
                };
                let mut call = Call::with_name(CallType::Limit, &name);
                call.large_val = v;
                c = Some(call);
            }
            "optimize" => {
                let v = int_arg(first, "optimize")?;
                if !(-31..=31).contains(&v) {
                    return Err(err(format!("invalid argument '{}' to 'optimize'", v), lineno));
                }
                c = Some(Call::with_name_val(CallType::Optimize, "", v));
            }
            "vars" => { no_extra("vars", first)?; c = Some(Call::new(CallType::Vars)); }
            "active" => { no_extra("active", first)?; c = Some(Call::new(CallType::Active)); }
            "redundant" => { no_extra("redundant", first)?; c = Some(Call::new(CallType::Redundant)); }
            "irredundant" => { no_extra("irredundant", first)?; c = Some(Call::new(CallType::Irredundant)); }
            "resize" => {
                let v = int_arg(first, "resize")?;
                no_extra("resize", second)?;
                c = Some(Call::with_arg(CallType::Resize, v));
            }
            "declare_vars" => {
                let v = int_arg(first, "declare_vars")?;
                c = Some(Call::with_arg(CallType::DeclareVars, v));
            }
            "phase" => {
                let v = int_arg(first, "phase")?;
                no_extra("phase", second)?;
                c = Some(Call::with_arg(CallType::Phase, v));
            }
            "unphase" => {
                let v = int_arg(first, "unphase")?;
                no_extra("unphase", second)?;
                c = Some(Call::with_arg(CallType::UnPhase, v));
            }
            "add" => {
                let lit = int_arg(first, "add")?;
                no_extra("add", second)?;
                warn_invalid_lit(lit, "add", mob, &mut trace)?;
                adding = if lit != 0 { Some(CallType::Add) } else { None };
                c = Some(Call::add_lit(lit));
            }
            "constrain" => {
                let lit = int_arg(first, "constrain")?;
                no_extra("constrain", second)?;
                warn_invalid_lit(lit, "constrain", mob, &mut trace)?;
                adding = if lit != 0 { Some(CallType::Constrain) } else { None };
                c = Some(Call::constrain_lit(lit));
            }
            "connect" => c = Some(Call::new(CallType::Connect)),
            "disconnect" => c = Some(Call::new(CallType::Disconnect)),
            "connect_fixed_listener" | "disconnect_fixed_listener"
            | "connect_proof_tracer" | "disconnect_proof_tracer"
            | "connect_learner" | "disconnect_learner" => {
                if enforce {
                    return Err(err(format!("'{}' not supported", keyword), lineno));
                }
                let msg = format!("ignoring '{}'", keyword);
                mob.warning(&msg);
                trace.warnings.push(msg);
                continue;
            }
            "connect_external_propagator" => {
                if !mob.donot.mock_propagator {
                    return Err(err("cannot execute 'connect_external_propagator' without '--do-not-mock-propagator'".to_string(), lineno));
                }
                c = Some(Call::new(CallType::Connect));
            }
            "disconnect_external_propagator" => {
                if !mob.donot.mock_propagator {
                    return Err(err("cannot execute 'disconnect_external_propagator' without '--do-not-mock-propagator'".to_string(), lineno));
                }
                c = Some(Call::new(CallType::Disconnect));
            }
            "declare_var" => {
                no_extra("declare_var", first)?;
                c = Some(Call::new(CallType::Declare));
            }
            "observed" | "is_witness" | "observe" | "unobserve" => {
                let lit = int_arg(first, keyword)?;
                if lit == 0 || lit == i32::MIN {
                    if enforce {
                        return Err(err(format!("invalid argument '{}' to '{}'", lit, keyword), lineno));
                    }
                    let msg = format!("invalid argument '{}' to '{}'", lit, keyword);
                    mob.warning(&msg);
                    trace.warnings.push(msg);
                }
                no_extra(keyword, second)?;
                let typ = CallType::from_keyword(keyword).unwrap();
                c = Some(Call::with_arg(typ, lit));
            }
            "lemma" => {
                let lit = int_arg(first, "lemma")?;
                if lit != 0 {
                    no_extra("lemma", second)?;
                }
                warn_invalid_lit(lit, "lemma", mob, &mut trace)?;
                adding = if lit != 0 { Some(CallType::Lemma) } else { None };
                let mut tmpt = 0i32; // LAZY
                if let Some(s) = second {
                    let tmp = parse_i32_arg(s).ok_or_else(|| err(format!("invalid argument '{}' to 'lemma {}'", s, lit), lineno))?;
                    if tmp < 0 || tmp >= LEMMA_COUNT {
                        return Err(err(format!("invalid argument '{}' to 'lemma {}'", s, lit), lineno));
                    }
                    tmpt = tmp;
                }
                let mut v = 0i32;
                if let Some(s) = third {
                    v = parse_i32_arg(s).ok_or_else(|| err(format!("invalid argument '{}' to 'lemma'", s), lineno))?;
                }
                if mob.donot.mock_propagator {
                    return Err(err("cannot execute 'lemma' with '--do-not-mock-propagator'".to_string(), lineno));
                }
                let mut call = Call::with_arg(CallType::Lemma, lit);
                call.extra = tmpt;
                call.val = v;
                c = Some(call);
                third_argument = true;
            }
            "force" => {
                let lit = int_arg(first, "force")?;
                warn_invalid_lit(lit, "force", mob, &mut trace)?;
                let tmp = match second {
                    Some(s) => parse_i32_arg(s).ok_or_else(|| err(format!("invalid second argument '{}' to 'force {}'", s, lit), lineno))?,
                    None => return Err(err(format!("second argument to 'force {}' missing", lit), lineno)),
                };
                if tmp < 0 || tmp >= MOCK_FORCE_COUNT {
                    return Err(err(format!("invalid argument '{}' to 'force {}'", tmp, lit), lineno));
                }
                let v = match third {
                    Some(s) => parse_i32_arg(s).ok_or_else(|| err(format!("invalid argument '{}' to 'force {} {}'", s, lit, tmp), lineno))?,
                    None => return Err(err(format!("third argument to 'force {} {}' missing", lit, tmp), lineno)),
                };
                if mob.donot.mock_propagator {
                    return Err(err("cannot execute 'force' with '--do-not-mock-propagator'".to_string(), lineno));
                }
                let mut call = Call::with_arg(CallType::Force, lit);
                call.extra = tmp;
                call.val = v;
                c = Some(call);
                third_argument = true;
            }
            "decide" => {
                let lit = int_arg(first, "decide")?;
                warn_invalid_lit(lit, "decide", mob, &mut trace)?;
                let v = int_arg(second, "decide")?;
                if mob.donot.mock_propagator {
                    return Err(err("cannot execute 'decide' with '--do-not-mock-propagator'".to_string(), lineno));
                }
                let mut call = Call::with_arg(CallType::Decide, lit);
                call.val = v;
                c = Some(call);
            }
            "notify_assignment" => {
                let lit = int_arg(first, "notify_assignment")?;
                warn_invalid_lit(lit, "notify_assignment", mob, &mut trace)?;
                no_extra("notify_assignment", second)?;
                if !mob.donot.mock_propagator {
                    return Err(err("cannot execute 'notify_assignment' without '--do-not-mock-propagator'".to_string(), lineno));
                }
                c = Some(Call::with_arg(CallType::NotifyAssignment, lit));
            }
            "notify_assignment_batch" => {
                let v = int_arg(first, "notify_assignment_batch")?;
                if v <= 0 {
                    return Err(err(format!("invalid value '{}' as argument to 'notify_assignment_batch'", v), lineno));
                }
                no_extra("notify_assignment_batch", second)?;
                if !mob.donot.mock_propagator {
                    return Err(err("cannot execute 'notify_assignment_batch' without '--do-not-mock-propagator'".to_string(), lineno));
                }
                let mut call = Call::new(CallType::NotifyAssignment);
                call.batch = true;
                call.val = v;
                c = Some(call);
            }
            "notify_backtrack" => {
                let v = int_arg(first, "notify_backtrack")?;
                if v < 0 {
                    return Err(err(format!("invalid level '{}' as argument to 'notify_backtrack'", v), lineno));
                }
                no_extra("notify_backtrack", second)?;
                if !mob.donot.mock_propagator {
                    return Err(err("cannot execute 'notify_backtrack' without '--do-not-mock-propagator'".to_string(), lineno));
                }
                let mut call = Call::new(CallType::NotifyBacktrack);
                call.val = v;
                c = Some(call);
            }
            "notify_new_decision_level" => {
                let v = int_arg(first, "notify_new_decision_level")?;
                if v < 0 {
                    return Err(err(format!("invalid level '{}' as argument to 'notify_new_decision_level'", v), lineno));
                }
                no_extra("notify_new_decision_level", second)?;
                if !mob.donot.mock_propagator {
                    return Err(err("cannot execute 'notify_new_decision_level' without '--do-not-mock-propagator'".to_string(), lineno));
                }
                let mut call = Call::new(CallType::NotifyLevel);
                call.val = v;
                c = Some(call);
            }
            "cb_propagate" | "cb_decide" | "cb_add_external_clause_lit" => {
                let lit = int_arg(first, keyword)?;
                warn_invalid_lit(lit, keyword, mob, &mut trace)?;
                no_extra(keyword, second)?;
                if !mob.donot.mock_propagator {
                    return Err(err(format!("cannot execute '{}' without '--do-not-mock-propagator'", keyword), lineno));
                }
                let typ = CallType::from_keyword(keyword).unwrap();
                c = Some(Call::with_arg(typ, lit));
            }
            "is_decision" | "force_unassign" => {
                let lit = int_arg(first, keyword)?;
                warn_invalid_lit(lit, keyword, mob, &mut trace)?;
                no_extra(keyword, second)?;
                let typ = if keyword == "is_decision" { CallType::IsDecision } else { CallType::ForceUnassign };
                c = Some(Call::with_arg(typ, lit));
            }
            "force_backtrack" => {
                let lit = int_arg(first, "force_backtrack")?;
                if lit < 0 {
                    if enforce {
                        return Err(err(format!("invalid literal '{}' as argument to 'force_backtrack'", lit), lineno));
                    }
                    let msg = format!("invalid literal '{}' as argument to 'force_backtrack'", lit);
                    mob.warning(&msg);
                    trace.warnings.push(msg);
                }
                no_extra("force_backtrack", second)?;
                c = Some(Call::with_arg(CallType::ForceBacktrack, lit));
            }
            "cb_add_reason_clause_lit" => {
                let lit = int_arg(first, "cb_add_reason_clause_lit")?;
                warn_invalid_lit(lit, "cb_add_reason_clause_lit", mob, &mut trace)?;
                let v = match second {
                    Some(s) => parse_i32_arg(s).ok_or_else(|| err(format!("invalid second argument '{}' to 'cb_add_reason_clause_lit'", s), lineno))?,
                    None => return Err(err(format!("second argument to 'cb_add_reason_clause_lit {}' missing", lit), lineno)),
                };
                if !mob.donot.mock_propagator {
                    return Err(err("cannot execute 'cb_add_reason_clause_lit' without '--do-not-mock-propagator'".to_string(), lineno));
                }
                let mut call = Call::with_arg(CallType::CbAddReason, lit);
                call.val = v;
                c = Some(call);
            }
            "cb_has_external_clause" => {
                let lit = int_arg(first, "cb_has_external_clause")?;
                if lit != 0 && lit != 1 {
                    if enforce {
                        return Err(err(format!("invalid value '{}' as argument to 'cb_has_external_clause'", lit), lineno));
                    }
                    let msg = format!("invalid value '{}' as argument to 'cb_has_external_clause'", lit);
                    mob.warning(&msg);
                    trace.warnings.push(msg);
                }
                let v = int_arg(second, "cb_has_external_clause")?;
                if !mob.donot.mock_propagator {
                    return Err(err("cannot execute 'cb_has_external_clause' without '--do-not-mock-propagator'".to_string(), lineno));
                }
                let mut call = Call::with_res(CallType::CbHasClause, lit as i64);
                call.val = v;
                c = Some(call);
            }
            "cb_check_found_model" => {
                let v = int_arg(first, "cb_check_found_model")?;
                if v != 0 && v != 1 {
                    if enforce {
                        return Err(err(format!("invalid value '{}' as argument to 'cb_check_found_model'", v), lineno));
                    }
                    let msg = format!("invalid value '{}' as argument to 'cb_check_found_model'", v);
                    mob.warning(&msg);
                    trace.warnings.push(msg);
                }
                no_extra("cb_check_found_model", second)?;
                if !mob.donot.mock_propagator {
                    return Err(err("cannot execute 'cb_check_found_model' without '--do-not-mock-propagator'".to_string(), lineno));
                }
                c = Some(Call::with_res(CallType::CbCheckModel, v as i64));
            }
            "assume" => {
                let lit = int_arg(first, "assume")?;
                no_extra("assume", second)?;
                if lit == 0 || lit == i32::MIN {
                    if enforce {
                        return Err(err(format!("invalid literal '{}' as argument to 'assume'", lit), lineno));
                    }
                    let msg = format!("invalid literal '{}' as argument to 'assume'", lit);
                    mob.warning(&msg);
                    trace.warnings.push(msg);
                }
                c = Some(Call::assume_lit(lit));
            }
            "solve" => {
                if let Some(f) = first {
                    let v = parse_i32_arg(f).ok_or_else(|| err(format!("invalid argument '{}' to 'solve'", f), lineno))?;
                    if v != 0 && v != 10 && v != 20 {
                        return Err(err(format!("invalid result argument '{}' to 'solve'", v), lineno));
                    }
                    c = Some(Call::solve_res(v as i64));
                } else {
                    c = Some(Call::solve_res(0));
                }
                solved += 1;
            }
            "simplify" => {
                let rounds = int_arg(first, "simplify")?;
                if rounds < 0 {
                    return Err(err(format!("invalid argument '{}' to 'simplify'", rounds), lineno));
                }
                let mut res = 0i64;
                if let Some(s) = second {
                    let tmp = parse_i32_arg(s).ok_or_else(|| err(format!("invalid second argument '{}' to 'simplify'", s), lineno))?;
                    if tmp != 0 && tmp != 10 && tmp != 20 {
                        return Err(err(format!("invalid second argument '{}' to 'solve'", tmp), lineno));
                    }
                    res = tmp as i64;
                }
                c = Some(Call::simplify_call(rounds, res));
                solved += 1;
            }
            "lookahead" => {
                if let Some(f) = first {
                    let v = parse_i32_arg(f).ok_or_else(|| err(format!("invalid argument '{}' to 'lookahead'", f), lineno))?;
                    c = Some(Call::with_res(CallType::Lookahead, v as i64));
                } else {
                    c = Some(Call::with_res(CallType::Lookahead, 0));
                }
                solved += 1;
            }
            "generate_cubes" => {
                let depth = int_arg(first, "generate_cubes")?;
                let min_depth = int_arg(second, "generate_cubes")?;
                c = Some(Call::with_arg_res(CallType::Cubing, depth, min_depth as i64));
                solved += 1;
            }
            "val" | "flip" | "flippable" | "fixed" | "failed" => {
                let lit = int_arg(first, keyword)?;
                if lit == 0 || lit == i32::MIN {
                    if enforce {
                        return Err(err(format!("invalid literal '{}' as argument to '{}'", lit, keyword), lineno));
                    }
                    let msg = format!("invalid literal '{}' as argument to '{}'", lit, keyword);
                    mob.warning(&msg);
                    trace.warnings.push(msg);
                }
                let mut res_v = 0i32;
                if let Some(s) = second {
                    res_v = parse_i32_arg(s).ok_or_else(|| err(format!("invalid second argument '{}' to '{}'", s, keyword), lineno))?;
                    let allowed: &[i32] = match keyword {
                        "val" | "fixed" => &[-1, 0, 1],
                        "failed" => &[0, -1],
                        _ => &[0, 1],
                    };
                    if !allowed.contains(&res_v) {
                        return Err(err(format!("invalid result argument '{}' to '{}'", res_v, keyword), lineno));
                    }
                }
                let typ = CallType::from_keyword(keyword).unwrap();
                c = Some(Call::with_arg_res(typ, lit, res_v as i64));
            }
            "conclude" => {
                no_extra("conclude", first)?;
                c = Some(Call::new(CallType::Conclude));
            }
            "freeze" | "melt" => {
                let lit = int_arg(first, keyword)?;
                if lit == 0 || lit == i32::MIN {
                    if enforce {
                        return Err(err(format!("invalid literal {} as argument to '{}'", lit, keyword), lineno));
                    }
                    let msg = format!("invalid literal {} as argument to '{}'", lit, keyword);
                    mob.warning(&msg);
                    trace.warnings.push(msg);
                }
                no_extra(keyword, second)?;
                let typ = if keyword == "freeze" { CallType::Freeze } else { CallType::Melt };
                c = Some(Call::with_arg(typ, lit));
            }
            "frozen" => {
                let lit = int_arg(first, "frozen")?;
                let mut res_v = 0i32;
                if let Some(s) = second {
                    res_v = parse_i32_arg(s).ok_or_else(|| err(format!("invalid second argument '{}' to 'frozen'", s), lineno))?;
                    if res_v != 0 && res_v != 1 {
                        return Err(err(format!("invalid result argument '{}' to 'frozen'", res_v), lineno));
                    }
                }
                c = Some(Call::with_arg_res(CallType::Frozen, lit, res_v as i64));
            }
            "dump" => { no_extra("dump", first)?; c = Some(Call::new(CallType::Dump)); }
            "stats" => { no_extra("stats", first)?; c = Some(Call::new(CallType::Stats)); }
            "resource" => {
                no_extra("resource", first)?;
                let msg = "ignoring 'resource' call".to_string();
                mob.warning(&msg);
                trace.warnings.push(msg);
                continue;
            }
            "reset" => { no_extra("reset", first)?; c = Some(Call::reset()); }
            "traverse_clauses" => { no_extra("traverse_clauses", first)?; c = Some(Call::new(CallType::TraverseClauses)); }
            "traverse_constraint" => { no_extra("traverse_constraint", first)?; c = Some(Call::new(CallType::TraverseConstraint)); }
            "traverse_witnesses_forward" => { no_extra("traverse_witnesses_forward", first)?; c = Some(Call::new(CallType::TraverseWitnessesForward)); }
            "traverse_witnesses_backward" => { no_extra("traverse_witnesses_backward", first)?; c = Some(Call::new(CallType::TraverseWitnessesBackward)); }
            "write_dimacs" => {
                let path = need_first("write_dimacs")?.to_string();
                let v = int_arg(second, "write_dimacs")?;
                warn_invalid_lit(v, "write_dimacs", mob, &mut trace)?;
                let mut call = Call::with_name(CallType::WriteDimacs, &path);
                call.arg = v;
                c = Some(call);
            }
            "read_dimacs" => {
                let path = need_first("read_dimacs")?.to_string();
                let v = int_arg(second, "read_dimacs")?;
                if v != 0 && v != 1 {
                    if enforce {
                        return Err(err(format!("non-boolean second argument '{}' to 'read_dimacs'", v), lineno));
                    }
                    let msg = format!("non-boolean second argument '{}' to 'read_dimacs'", v);
                    mob.warning(&msg);
                    trace.warnings.push(msg);
                }
                let mut call = Call::with_name(CallType::ReadDimacs, &path);
                call.arg = v;
                c = Some(call);
            }
            "write_extension" => {
                let path = need_first("write_extension")?.to_string();
                no_extra("write_extension", second)?;
                c = Some(Call::with_name(CallType::WriteExtension, &path));
            }
            "read_solution" => {
                let path = need_first("read_solution")?.to_string();
                no_extra("read_solution", second)?;
                c = Some(Call::with_name(CallType::ReadSolution, &path));
            }
            "copy" => { no_extra("copy", first)?; c = Some(Call::new(CallType::Copy)); }
            "trace_proof" => {
                let path = need_first("trace_proof")?.to_string();
                no_extra("trace_proof", second)?;
                c = Some(Call::with_name(CallType::TraceProof, &path));
            }
            "flush_proof_trace" => { no_extra("flush_proof_trace", first)?; c = Some(Call::new(CallType::FlushProofTrace)); }
            "close_proof_trace" => { no_extra("close_proof_trace", first)?; c = Some(Call::new(CallType::CloseProofTrace)); }
            "max_alloc" => {
                if !mob.bad_alloc {
                    return Err(err("Trace contains a 'max_alloc' call (run without '--no-bad-alloc')".to_string(), lineno));
                }
                let v = int_arg(first, "max_alloc")?;
                c = Some(Call::with_name_val(CallType::MaxAlloc, "", v));
            }
            "leak_alloc" => {
                if !mob.leak_alloc {
                    return Err(err("Trace contains a 'leak_alloc' call (run without '--no-leak-alloc')".to_string(), lineno));
                }
                c = Some(Call::new(CallType::LeakAlloc));
            }
            "terminate" => {
                if !mob.terminator {
                    return Err(err("Trace contains a 'terminate' call (run without '--no-terminate')".to_string(), lineno));
                }
                let v = int_arg(first, "terminate")?;
                c = Some(Call::with_name_val(CallType::Terminate, "", v));
            }
            "propagate_assumptions" => {
                if let Some(f) = first {
                    let v = parse_i32_arg(f).ok_or_else(|| err(format!("invalid first argument '{}' to 'propagate_assumptions'", f), lineno))?;
                    if v != 0 && v != 10 && v != 20 {
                        return Err(err(format!("invalid result argument '{}' to 'propagate_assumptions'", v), lineno));
                    }
                    c = Some(Call::with_res(CallType::Propagate, v as i64));
                } else {
                    c = Some(Call::with_res(CallType::Propagate, 0));
                }
                no_extra("propagate_assumptions", second)?;
            }
            "implied" => { no_extra("implied", first)?; c = Some(Call::new(CallType::Implied)); }
            "reset_assumptions" => { no_extra("reset_assumptions", first)?; c = Some(Call::new(CallType::ResetAssumptions)); }
            "reset_observed" => { no_extra("reset_observed", first)?; c = Some(Call::new(CallType::ResetObserved)); }
            _ => {
                if enforce {
                    return Err(err(format!("invalid keyword '{}'", keyword), lineno));
                }
                let msg = format!("ignoring invalid keyword '{}'", keyword);
                mob.warning(&msg);
                trace.warnings.push(msg);
                continue;
            }
        }
        let call = match c {
            Some(c) => c,
            None => continue,
        };
        if third.is_some() && !third_argument {
            return Err(err(format!("invalid third argument '{}' to '{}'", third.unwrap(), keyword), lineno));
        }

        // Structural checks ('Reader::parse' state machine).
        if state == ReaderState::InitState && !call.init_type() {
            if enforce {
                return Err(err("first call has to be an 'init', 'max_alloc', 'leak_alloc' or 'terminate' call".to_string(), lineno));
            }
            let msg = "first call is not 'init', implicitly adding".to_string();
            mob.warning(&msg);
            trace.warnings.push(msg);
            trace.push(Call::init());
            state = ReaderState::Config;
        }
        if state == ReaderState::ResetState {
            if enforce {
                return Err(err(format!("'{}' after 'reset'", call.keyword()), lineno));
            }
            let msg = format!("skipping '{}' after 'reset'", call.keyword());
            mob.warning(&msg);
            trace.warnings.push(msg);
            continue;
        }
        if enforce {
            if let Some(ad) = adding {
                if call.typ != ad && call.typ != CallType::Reset {
                    let bad = if ad == CallType::Add {
                        !matches!(call.typ, CallType::Resize | CallType::Vars | CallType::DeclareVars | CallType::Declare)
                    } else if ad == CallType::Constrain {
                        call.typ != CallType::Fixed
                    } else {
                        false
                    };
                    if bad {
                        let ptxt = prev.as_ref().map(|p| format!("{} {}", p.keyword(), p.arg)).unwrap_or_default();
                        return Err(err(format!("'{}' after '{}' without '{} 0'", call.keyword(), ptxt, ptxt.rsplit(' ').last().unwrap_or("")), lineno));
                    }
                }
            }
        }

        let mut new_state = state;
        match call.typ {
            CallType::Init => {
                if enforce && state != ReaderState::InitState {
                    return Err(err("invalid second 'init' call".to_string(), lineno));
                }
                new_state = ReaderState::Config;
            }
            CallType::Set | CallType::Configure => {
                if enforce && solved == 0 && state == ReaderState::Before {
                    let bt = before_trigger.as_ref().map(|b| format!("{} {}", b.keyword(), b.arg)).unwrap_or_default();
                    return Err(err(format!("'{}' can only be called after 'init' before '{}'", call.keyword(), bt), lineno));
                } else if enforce && state != ReaderState::Config {
                    return Err(err(format!("'{}' can only be called right after 'init'", call.keyword()), lineno));
                }
            }
            CallType::Add | CallType::Assume => {
                if state != ReaderState::Before {
                    before_trigger = Some(call.clone());
                }
                new_state = ReaderState::Before;
            }
            CallType::Lemma | CallType::Force | CallType::Decide => {
                if enforce && !connected {
                    return Err(err(format!("'{}' can only be called after 'connect'", call.keyword()), lineno));
                }
            }
            CallType::Observe | CallType::UnObserve | CallType::ResetObserved => {
                if enforce && !connected {
                    return Err(err(format!("'{}' can only be called after 'connect'", call.keyword()), lineno));
                }
                new_state = ReaderState::Always;
            }
            CallType::Val | CallType::Flip | CallType::Flippable | CallType::Failed | CallType::Conclude => {
                if enforce && solved == 0 && matches!(state, ReaderState::Config | ReaderState::Before) {
                    return Err(err(format!("'{}' can only be called after 'solve'", call.keyword()), lineno));
                }
                if enforce && solved > 0 && state == ReaderState::Before {
                    let bt = before_trigger.as_ref().map(|b| format!("{} {}", b.keyword(), b.arg)).unwrap_or_default();
                    return Err(err(format!("'{}' only valid after last 'solve' and before '{}'", call.keyword(), bt), lineno));
                }
                new_state = ReaderState::After;
            }
            CallType::Disconnect => {
                if enforce && !connected {
                    return Err(err("'disconnect' can only be called after 'connect'".to_string(), lineno));
                }
                connected = false;
                new_state = ReaderState::Always;
            }
            CallType::Connect => {
                if enforce && connected {
                    return Err(err("call 'disconnect' before call 'connect' again".to_string(), lineno));
                }
                connected = true;
                new_state = ReaderState::Always;
            }
            CallType::Solve | CallType::Simplify | CallType::Lookahead | CallType::Cubing | CallType::Propagate => {
                new_state = ReaderState::During;
            }
            CallType::Reset => {
                new_state = ReaderState::ResetState;
            }
            _ => {}
        }

        if mob.add_print_options && state == ReaderState::Config && new_state != ReaderState::Config {
            trace.push(Call::new(CallType::PrintOptions));
        }
        state = new_state;
        prev = Some(call.clone());
        if mob.add_dump_before_solve && call.process_type() {
            trace.push(Call::new(CallType::Dump));
        }
        trace.push(call.clone());
        if mob.add_stats_after_solve && call.process_type() {
            trace.push(Call::new(CallType::Stats));
        }
    }
    if adding.is_some() && enforce {
        let pt = prev.as_ref().map(|p| format!("{} {}", p.keyword(), p.arg)).unwrap_or_default();
        let kw = prev.as_ref().map(|p| p.keyword()).unwrap_or("");
        return Err(err(format!("EOF after '{}' without '{} 0'", pt, kw), text.lines().count().max(1)));
    }
    Ok(trace)
}

/*------------------------------------------------------------------------*/
// Forked child execution with shared-memory statistics and resource
// limits (upstream 'struct Shared', 'Trace::fork_and_execute',
// 'Trace::child_signal_handler' and the 'Mobical' constructor's
// 'mmap').  Linux only; elsewhere 'fork_and_execute' falls back to
// in-process execution.  See the header comment for the deviations.

/// Solver statistic names summed into the summary / shared struct:
/// the full upstream 'CADICAL_STATISTICS' table of
/// 'statistics.hpp' in upstream order, excluding the 69
/// tracing-only 'api_*' counters (the Rust 'Stats' struct has no
/// 'api_*' fields; cf. stats.rs header).  Every name has a
/// same-named 'i64' field in the Rust 'Stats' struct (verified
/// against src/stats.rs: 342 fields, the only extra being the
/// non-statistic 'walk_minimum').
pub const STAT_NAMES: [&str; 342] = [
    "backbone_phases", "backbone_probes", "backbone_rounds", "backbone_units", "backtracked", "blocked",
    "blocked_candidates", "blocked_pure_clauses", "blocked_pure_literals", "blocked_resolutions", "blockings", "clause_improved_glue",
    "clause_promoted_tier1", "clause_promoted_tier2", "clause_recompute_glue", "clauses", "clauses_irredundant", "clauses_now_irr",
    "clauses_now_red", "clauses_now_total", "clauses_redundant", "collected", "collections", "compacts",
    "condition_active", "condition_candidates", "conditioned", "conditioned_assign", "conditioned_autarky", "conditioned_cond",
    "conditioned_initial", "conditionings", "condition_pre_assign", "condition_pre_autarky", "condition_pre_cond", "condition_propagated",
    "conflicts", "conflicts_chrono", "congruence_ands", "congruence_dummy_ands", "congruence_gates", "congruence_gates_and",
    "congruence_gates_ite", "congruence_gates_xor", "congruence_ites", "congruence_rounds", "congruence_rw_ands", "congruence_rw_ites",
    "congruence_rw_xors", "congruence_simp_ands", "congruence_simp_ites", "congruence_simplified", "congruence_simp_xors", "congruence_subsumed",
    "congruence_trite", "congruence_unary", "congruence_unary_and", "congruence_unary_ite", "congruence_units", "congruence_xors",
    "congruent", "cover_asymmetric", "cover_blocked", "coverings", "cover_total", "decision_random",
    "decision_random_phase", "decisions", "decision_searched", "decompositions", "deduplicated", "deduplicate_init",
    "deduplicate_rounds", "deduplicate_unary", "deduplications", "eager_subsumed", "eager_subsumptions", "eliminate_and",
    "eliminate_complete", "eliminated", "eliminated_and", "eliminated_defs", "eliminate_def_check", "eliminate_def_success",
    "eliminate_def_ticks", "eliminate_def_unit", "eliminated_equivalent", "eliminated_ite", "eliminated_xor", "eliminate_equivalence",
    "eliminate_fast_phases", "eliminate_fast_rounds", "eliminate_gates", "eliminate_ite", "eliminate_otf_str", "eliminate_otf_sub",
    "eliminate_phases", "eliminate_resolved", "eliminate_strength_bw", "eliminate_substituted", "eliminate_subsumed_bw", "eliminate_tried",
    "eliminate_tried_res", "eliminate_xor", "eliminations", "extensions", "extended", "extend_clause_blocked",
    "extend_clause_read", "exttointchecked", "exttointswitched", "factor_added_clauses", "factor_added_literals", "factored",
    "factored_and", "factored_eliminated", "factored_ite", "factored_xor", "factorings", "factor_removed_irr",
    "factor_removed_lits", "factor_removed_red", "failed_literals", "flush_hyper", "flushings", "flush_learned",
    "garbage_bytes", "garbage_clauses", "garbage_literals", "hbr_redundant", "hbrs", "hbr_sizes",
    "hbr_subsuming", "ilb_reuse_assumptions", "ilb_reuse_levels", "ilb_reuse_literals", "ilb_success", "ilb_triggers",
    "incremental_decay", "inprobingphases", "inprobingsuccess", "instantiated", "instantiate_tried", "instantiations",
    "irredundant_literals", "learned_binaries", "learned_clauses", "learned_literals", "learned_units", "lucky",
    "lucky_backward_one", "lucky_backward_zero", "lucky_constant_one", "lucky_constant_zero", "lucky_forward_one", "lucky_forward_zero",
    "lucky_random", "lucky_tried", "lucky_units", "mark_block", "mark_elim", "mark_factor",
    "mark_subsume", "mark_ternary", "minimized", "otfs_strengthened", "otfs_subsumed", "preprocessings",
    "probed", "probe_failed_literals", "probingrounds", "propagations", "propagations_backbone", "propagations_cover",
    "propagations_inst", "propagations_probe", "propagations_search", "propagations_transred", "propagations_vivify", "recomputed_tiers",
    "reduced", "reductions", "rephased", "rephased_best", "rephased_flipped", "rephased_inverted",
    "rephased_original", "rephased_random", "rephased_walk", "restart", "restart_levels", "restart_stable",
    "restorations", "restored_clauses", "restored_literals", "restore_defrags", "reused", "reused_levels",
    "reused_stable", "scores_rescored", "scores_shuffled", "searches", "sections", "shrunken",
    "shrunken_minimize", "stable_conflicts", "stable_phases_current", "stable_phases_total", "strengthened", "subsume_checks",
    "subsume_checks_binary", "subsumed", "subsumed_irredundant", "subsumed_redundant", "subsume_phases", "subsume_rounds",
    "subsume_tried", "sweepings", "sweep_bb_fixed", "sweep_bb_flip", "sweep_bb_flipped", "sweep_bb_solved",
    "sweep_bb_solved_sat", "sweep_bb_solved_to", "sweep_bb_solved_unsat", "sweep_clauses", "sweep_completed", "sweep_depth",
    "sweep_environment", "sweep_eq", "sweep_eq_flip", "sweep_eq_flipped", "sweep_eq_solved", "sweep_eq_solved_sat",
    "sweep_eq_solved_to", "sweep_eq_solved_unsat", "sweep_solved", "sweep_solved_sat", "sweep_solved_to", "sweep_solved_unsat",
    "sweep_units", "sweep_variables", "ternary", "ternary_htrs", "ternary_htrs_binary", "ternary_htrs_ternary",
    "ternary_resolutions", "ticks", "ticks_backbone", "ticks_elim", "ticks_fastelim", "ticks_factor",
    "ticks_probe", "ticks_search_stable", "ticks_search_unstable", "ticks_sweep", "ticks_ternary", "ticks_vivify",
    "ticks_walk", "ticks_walk_break", "ticks_walk_flip", "ticks_walk_flip_broke", "ticks_walk_flip_wl", "ticks_walk_pick",
    "transitive_clauses", "transitive_rounds", "transitive_units", "up_cb", "up_cb_add", "up_cb_check_model",
    "up_cb_decide", "up_cb_decided", "up_cb_decide_force_bt", "up_cb_prop", "up_cb_prop_assign", "up_cb_prop_clash",
    "up_cb_prop_explain", "up_learn", "up_learn_conflict", "up_learn_elevating", "up_learn_empty", "up_learn_lazy_elevate",
    "up_learn_out_of_order", "up_learn_propagating", "up_learn_satisfied", "up_learn_unit", "variables_extension", "variables_original",
    "vars", "vars_active", "vars_all_elim", "vars_all_elim_fast", "vars_all_fixed", "vars_all_pure",
    "vars_all_substituted", "vars_bumped", "vars_declared", "vars_inactive", "vars_now_eliminated", "vars_now_fixed",
    "vars_now_pure", "vars_now_substituted", "vars_reactivated", "vars_unused", "vivifications", "vivified",
    "vivified_irr", "vivified_tier1", "vivified_tier2", "vivified_tier3", "vivify_checks", "vivify_decisions",
    "vivify_demote", "vivify_flushed", "vivify_implied", "vivify_instantiated", "vivify_reused", "vivify_scheduled",
    "vivify_strength", "vivify_strength_irr", "vivify_strength_tier1", "vivify_strength_tier2", "vivify_strength_tier3", "vivify_subsumed",
    "vivify_subsumed_irr", "vivify_subsumed_red", "vivify_units", "walk", "walk_broken", "walk_flips",
    "walk_flips_reducing", "walk_flips_sideways", "walk_flips_transfer", "walk_improved", "walk_warmup", "walk_warmup_conflicts",
    "walk_warmup_decision", "walk_warmup_dummy", "walk_warmup_propagate", "weakened", "weakened_cube_cls", "weakened_lengths",
];

/// The ten legacy alias sums of the earlier port (the names
/// 'Solver::get_statistic_value' accepts), still maintained in
/// the local hash maps from the full-name sums (see
/// 'refresh_legacy_stat_aliases').
pub const LEGACY_STAT_NAMES: [&str; 10] = [
    "conflicts",
    "decisions",
    "ticks",
    "propagations",
    "clauses",
    "redundant",
    "irredundant",
    "fixed",
    "eliminated",
    "substituted",
];

/// The value of solver statistic `name` ('Mobical::add_statistics'
/// in C++ reads 'solver->internal->stats.NAME' for every
/// 'CADICAL_STATISTICS' entry; here through the public
/// 'Solver::internal' pointer, as 'solver.rs' has no full-table
/// accessor).  Unknown names yield 0.
// Declarative `name -> stats field` table: every statistic name
// is identical to its `Statistics` field name (verified against
// the hand-written match this replaces: all 342 `STAT_NAMES`
// entries, in the same order), so one identifier list generates
// both the match keys (via `stringify!`) and the field accesses.
// A misspelled field fails to compile, and the test-only
// `STAT_FIELD_IDENTS` lets the unit test assert that this table
// and `STAT_NAMES` still agree element-for-element.
macro_rules! stat_fields {
    ($($field:ident),+ $(,)?) => {
        fn solver_statistic_field_value(solver: &Solver, name: &str) -> i64 {
            if solver.internal.is_null() {
                return 0;
            }
            let internal: &crate::internal::Internal = unsafe { &*solver.internal };
            match name {
                $(stringify!($field) => internal.stats.$field,)+
                _ => 0,
            }
        }

        #[cfg(test)]
        const STAT_FIELD_IDENTS: &[&str] = &[$(stringify!($field)),+];
    };
}

stat_fields!(
    backbone_phases, backbone_probes, backbone_rounds, backbone_units, backtracked, blocked,
    blocked_candidates, blocked_pure_clauses, blocked_pure_literals, blocked_resolutions, blockings, clause_improved_glue,
    clause_promoted_tier1, clause_promoted_tier2, clause_recompute_glue, clauses, clauses_irredundant, clauses_now_irr,
    clauses_now_red, clauses_now_total, clauses_redundant, collected, collections, compacts,
    condition_active, condition_candidates, conditioned, conditioned_assign, conditioned_autarky, conditioned_cond,
    conditioned_initial, conditionings, condition_pre_assign, condition_pre_autarky, condition_pre_cond, condition_propagated,
    conflicts, conflicts_chrono, congruence_ands, congruence_dummy_ands, congruence_gates, congruence_gates_and,
    congruence_gates_ite, congruence_gates_xor, congruence_ites, congruence_rounds, congruence_rw_ands, congruence_rw_ites,
    congruence_rw_xors, congruence_simp_ands, congruence_simp_ites, congruence_simplified, congruence_simp_xors, congruence_subsumed,
    congruence_trite, congruence_unary, congruence_unary_and, congruence_unary_ite, congruence_units, congruence_xors,
    congruent, cover_asymmetric, cover_blocked, coverings, cover_total, decision_random,
    decision_random_phase, decisions, decision_searched, decompositions, deduplicated, deduplicate_init,
    deduplicate_rounds, deduplicate_unary, deduplications, eager_subsumed, eager_subsumptions, eliminate_and,
    eliminate_complete, eliminated, eliminated_and, eliminated_defs, eliminate_def_check, eliminate_def_success,
    eliminate_def_ticks, eliminate_def_unit, eliminated_equivalent, eliminated_ite, eliminated_xor, eliminate_equivalence,
    eliminate_fast_phases, eliminate_fast_rounds, eliminate_gates, eliminate_ite, eliminate_otf_str, eliminate_otf_sub,
    eliminate_phases, eliminate_resolved, eliminate_strength_bw, eliminate_substituted, eliminate_subsumed_bw, eliminate_tried,
    eliminate_tried_res, eliminate_xor, eliminations, extensions, extended, extend_clause_blocked,
    extend_clause_read, exttointchecked, exttointswitched, factor_added_clauses, factor_added_literals, factored,
    factored_and, factored_eliminated, factored_ite, factored_xor, factorings, factor_removed_irr,
    factor_removed_lits, factor_removed_red, failed_literals, flush_hyper, flushings, flush_learned,
    garbage_bytes, garbage_clauses, garbage_literals, hbr_redundant, hbrs, hbr_sizes,
    hbr_subsuming, ilb_reuse_assumptions, ilb_reuse_levels, ilb_reuse_literals, ilb_success, ilb_triggers,
    incremental_decay, inprobingphases, inprobingsuccess, instantiated, instantiate_tried, instantiations,
    irredundant_literals, learned_binaries, learned_clauses, learned_literals, learned_units, lucky,
    lucky_backward_one, lucky_backward_zero, lucky_constant_one, lucky_constant_zero, lucky_forward_one, lucky_forward_zero,
    lucky_random, lucky_tried, lucky_units, mark_block, mark_elim, mark_factor,
    mark_subsume, mark_ternary, minimized, otfs_strengthened, otfs_subsumed, preprocessings,
    probed, probe_failed_literals, probingrounds, propagations, propagations_backbone, propagations_cover,
    propagations_inst, propagations_probe, propagations_search, propagations_transred, propagations_vivify, recomputed_tiers,
    reduced, reductions, rephased, rephased_best, rephased_flipped, rephased_inverted,
    rephased_original, rephased_random, rephased_walk, restart, restart_levels, restart_stable,
    restorations, restored_clauses, restored_literals, restore_defrags, reused, reused_levels,
    reused_stable, scores_rescored, scores_shuffled, searches, sections, shrunken,
    shrunken_minimize, stable_conflicts, stable_phases_current, stable_phases_total, strengthened, subsume_checks,
    subsume_checks_binary, subsumed, subsumed_irredundant, subsumed_redundant, subsume_phases, subsume_rounds,
    subsume_tried, sweepings, sweep_bb_fixed, sweep_bb_flip, sweep_bb_flipped, sweep_bb_solved,
    sweep_bb_solved_sat, sweep_bb_solved_to, sweep_bb_solved_unsat, sweep_clauses, sweep_completed, sweep_depth,
    sweep_environment, sweep_eq, sweep_eq_flip, sweep_eq_flipped, sweep_eq_solved, sweep_eq_solved_sat,
    sweep_eq_solved_to, sweep_eq_solved_unsat, sweep_solved, sweep_solved_sat, sweep_solved_to, sweep_solved_unsat,
    sweep_units, sweep_variables, ternary, ternary_htrs, ternary_htrs_binary, ternary_htrs_ternary,
    ternary_resolutions, ticks, ticks_backbone, ticks_elim, ticks_fastelim, ticks_factor,
    ticks_probe, ticks_search_stable, ticks_search_unstable, ticks_sweep, ticks_ternary, ticks_vivify,
    ticks_walk, ticks_walk_break, ticks_walk_flip, ticks_walk_flip_broke, ticks_walk_flip_wl, ticks_walk_pick,
    transitive_clauses, transitive_rounds, transitive_units, up_cb, up_cb_add, up_cb_check_model,
    up_cb_decide, up_cb_decided, up_cb_decide_force_bt, up_cb_prop, up_cb_prop_assign, up_cb_prop_clash,
    up_cb_prop_explain, up_learn, up_learn_conflict, up_learn_elevating, up_learn_empty, up_learn_lazy_elevate,
    up_learn_out_of_order, up_learn_propagating, up_learn_satisfied, up_learn_unit, variables_extension, variables_original,
    vars, vars_active, vars_all_elim, vars_all_elim_fast, vars_all_fixed, vars_all_pure,
    vars_all_substituted, vars_bumped, vars_declared, vars_inactive, vars_now_eliminated, vars_now_fixed,
    vars_now_pure, vars_now_substituted, vars_reactivated, vars_unused, vivifications, vivified,
    vivified_irr, vivified_tier1, vivified_tier2, vivified_tier3, vivify_checks, vivify_decisions,
    vivify_demote, vivify_flushed, vivify_implied, vivify_instantiated, vivify_reused, vivify_scheduled,
    vivify_strength, vivify_strength_irr, vivify_strength_tier1, vivify_strength_tier2, vivify_strength_tier3, vivify_subsumed,
    vivify_subsumed_irr, vivify_subsumed_red, vivify_units, walk, walk_broken, walk_flips,
    walk_flips_reducing, walk_flips_sideways, walk_flips_transfer, walk_improved, walk_warmup, walk_warmup_conflicts,
    walk_warmup_decision, walk_warmup_dummy, walk_warmup_propagate, weakened, weakened_cube_cls, weakened_lengths,
);

/// Shared statistics layout, mirroring upstream 'struct Shared'
/// (with the full 'CADICAL_STATISTICS' sums/counts, scalar
/// MOBICAL_MEMORY / MOBICAL_TERMINATE records instead of the
/// upstream backtrace/leak arrays, and the extension fields
/// 'executed_resets', 'result' and the failure-message buffer
/// documented in the header).
#[repr(C)]
#[derive(Clone, Copy)]
pub struct SharedStats {
    pub call_type_executed: [i64; CallType::COUNT],
    pub call_type_caught: [i64; CallType::COUNT],
    pub executed: i64,
    pub solved: i64,
    pub incremental: i64,
    pub unsat: i64,
    pub sat: i64,
    pub memout: i64,
    pub timeout: i64,
    pub oom: i64,
    pub stats_sum: [i64; STAT_NAMES.len()],
    pub stats_count: [i64; STAT_NAMES.len()],
    /// Extension: Rust 'executed_calls' counter mirror.
    pub executed_resets: i64,
    /// Extension: child 'execute' result code (0/1), 0 while running.
    pub result: i64,
    /// Extension: NUL-terminated child failure message (<=255 bytes).
    pub failure_message: [u8; 256],
    /// MOBICAL_MEMORY subset records (upstream 'Shared::bad_alloc').
    pub bad_alloc_call_index: i64,
    pub bad_alloc_signal_call_index: i64,
    pub leak_alloc_call_index: i64,
    pub leak_alloc_count: i64,
    /// MOBICAL_TERMINATE subset records (upstream
    /// 'Shared::limit_terminate').
    pub terminate_call_index: i64,
    pub terminate_signal_call_index: i64,
}

impl SharedStats {
    fn zeroed() -> SharedStats {
        SharedStats {
            call_type_executed: [0; CallType::COUNT],
            call_type_caught: [0; CallType::COUNT],
            executed: 0,
            solved: 0,
            incremental: 0,
            unsat: 0,
            sat: 0,
            memout: 0,
            timeout: 0,
            oom: 0,
            stats_sum: [0; STAT_NAMES.len()],
            stats_count: [0; STAT_NAMES.len()],
            executed_resets: 0,
            result: 0,
            failure_message: [0; 256],
            bad_alloc_call_index: 0,
            bad_alloc_signal_call_index: 0,
            leak_alloc_call_index: 0,
            leak_alloc_count: 0,
            terminate_call_index: 0,
            terminate_signal_call_index: 0,
        }
    }
}

#[cfg(target_os = "linux")]
mod fork_ffi {
    use std::os::raw::{c_char, c_int, c_ulonglong, c_void};

    pub const PROT_READ: c_int = 1;
    pub const PROT_WRITE: c_int = 2;
    pub const MAP_SHARED: c_int = 1;
    pub const MAP_ANONYMOUS: c_int = 0x20;
    pub const RLIMIT_CPU: c_int = 0;
    pub const RLIMIT_CORE: c_int = 4;
    pub const RLIMIT_AS: c_int = 9;
    pub const RUSAGE_SELF: c_int = 0;
    pub const WNOHANG: c_int = 1;
    pub const WUNTRACED: c_int = 2;
    pub const O_RDONLY: c_int = 0;
    pub const O_WRONLY: c_int = 1;
    pub const SIGINT: c_int = 2;
    pub const SIGABRT: c_int = 6;
    pub const SIGBUS: c_int = 7;
    pub const SIGKILL: c_int = 9;
    pub const SIGUSR1: c_int = 10;
    pub const SIGSEGV: c_int = 11;
    pub const SIGUSR2: c_int = 12;
    pub const SIGTERM: c_int = 15;
    pub const SIGTSTP: c_int = 20;
    pub const SIGXCPU: c_int = 24;
    pub const SIG_DFL: usize = 0;

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct RLimit {
        pub rlim_cur: c_ulonglong,
        pub rlim_max: c_ulonglong,
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct Timeval {
        pub tv_sec: i64,
        pub tv_usec: i64,
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    pub struct Rusage {
        pub ru_utime: Timeval,
        pub ru_stime: Timeval,
        pub ru_maxrss: i64,
        pub ru_ixrss: i64,
        pub ru_idrss: i64,
        pub ru_isrss: i64,
        pub ru_minflt: i64,
        pub ru_majflt: i64,
        pub ru_nswap: i64,
        pub ru_inblock: i64,
        pub ru_oublock: i64,
        pub ru_msgsnd: i64,
        pub ru_msgrcv: i64,
        pub ru_nsignals: i64,
        pub ru_nvcsw: i64,
        pub ru_nivcsw: i64,
    }

    impl Rusage {
        pub fn zeroed() -> Rusage {
            Rusage {
                ru_utime: Timeval { tv_sec: 0, tv_usec: 0 },
                ru_stime: Timeval { tv_sec: 0, tv_usec: 0 },
                ru_maxrss: 0,
                ru_ixrss: 0,
                ru_idrss: 0,
                ru_isrss: 0,
                ru_minflt: 0,
                ru_majflt: 0,
                ru_nswap: 0,
                ru_inblock: 0,
                ru_oublock: 0,
                ru_msgsnd: 0,
                ru_msgrcv: 0,
                ru_nsignals: 0,
                ru_nvcsw: 0,
                ru_nivcsw: 0,
            }
        }
        pub fn cpu_seconds(&self) -> f64 {
            self.ru_utime.tv_sec as f64 + 1e-6 * self.ru_utime.tv_usec as f64
                + self.ru_stime.tv_sec as f64
                + 1e-6 * self.ru_stime.tv_usec as f64
        }
    }

    extern "C" {
        pub fn fork() -> c_int;
        pub fn wait4(
            pid: c_int,
            status: *mut c_int,
            options: c_int,
            rusage: *mut Rusage,
        ) -> c_int;
        pub fn kill(pid: c_int, sig: c_int) -> c_int;
        pub fn _exit(status: c_int) -> !;
        pub fn mmap(
            addr: *mut c_void,
            length: usize,
            prot: c_int,
            flags: c_int,
            fd: c_int,
            offset: i64,
        ) -> *mut c_void;
        pub fn munmap(addr: *mut c_void, length: usize) -> c_int;
        pub fn getrlimit(resource: c_int, rlim: *mut RLimit) -> c_int;
        pub fn setrlimit(resource: c_int, rlim: *const RLimit) -> c_int;
        // '*mut u8' to match the existing declaration in
        // 'resources.rs' (avoids a clashing-extern warning); callers
        // cast their 'Rusage' pointer.
        pub fn getrusage(who: c_int, usage: *mut u8) -> c_int;
        pub fn signal(sig: c_int, handler: usize) -> usize;
        pub fn raise(sig: c_int) -> c_int;
        pub fn dup(oldfd: c_int) -> c_int;
        pub fn dup2(oldfd: c_int, newfd: c_int) -> c_int;
        pub fn close(fd: c_int) -> c_int;
        // 'open' is variadic in C and its symbol is used by std with
        // a different signature; on 64-bit Linux 'open64' is the same.
        #[link_name = "open64"]
        pub fn open(path: *const c_char, flags: c_int) -> c_int;
        pub fn read(fd: c_int, buf: *mut c_void, count: usize) -> isize;
    }
}

/// Create the zeroed anonymous shared mapping (upstream 'Mobical'
/// constructor); 0 if unavailable.
fn create_shared_mapping() -> usize {
    #[cfg(target_os = "linux")]
    {
        use fork_ffi::*;
        let size = std::mem::size_of::<SharedStats>();
        let ptr = unsafe {
            mmap(
                std::ptr::null_mut(),
                size,
                PROT_READ | PROT_WRITE,
                MAP_SHARED | MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if ptr as isize == -1 {
            0
        } else {
            unsafe {
                std::ptr::write_bytes(ptr as *mut u8, 0, size);
            }
            ptr as usize
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        0
    }
}

fn destroy_shared_mapping(addr: usize) {
    #[cfg(target_os = "linux")]
    {
        if addr != 0 {
            unsafe {
                fork_ffi::munmap(
                    addr as *mut std::os::raw::c_void,
                    std::mem::size_of::<SharedStats>(),
                );
            }
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = addr;
    }
}

impl Drop for Mobical {
    fn drop(&mut self) {
        destroy_shared_mapping(self.shared_addr);
        self.shared_addr = 0;
    }
}

/// Serialize forked executions process-wide (a forked child of a
/// multi-threaded process must not race other mobical forks).
#[cfg(target_os = "linux")]
static FORK_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Child-handler state (set before fork / in the child; inherited).
#[cfg(target_os = "linux")]
static CHILD_SHARED_ADDR: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);
#[cfg(target_os = "linux")]
static CHILD_TIME_LIMIT: std::sync::atomic::AtomicI64 =
    std::sync::atomic::AtomicI64::new(0);
#[cfg(target_os = "linux")]
static CHILD_SPACE_LIMIT: std::sync::atomic::AtomicI64 =
    std::sync::atomic::AtomicI64::new(0);

/// Child signal handler, mirroring upstream 'child_signal_handler':
/// classify by rusage (memout takes precedence, as upstream), bump
/// the shared counter, reset the handler and re-raise as SIGXCPU, or
/// re-raise the original signal.  The MOBICAL_MEMORY /
/// MOBICAL_TERMINATE branches are not ported (see header).  Only
/// async-signal-safe calls are used (getrusage, signal, raise).
#[cfg(target_os = "linux")]
extern "C" fn child_signal_handler(sig: std::os::raw::c_int) {
    use fork_ffi::*;
    use std::sync::atomic::Ordering::Relaxed;
    let mut out_sig = sig;
    let shared_addr = CHILD_SHARED_ADDR.load(Relaxed);
    let space_limit = CHILD_SPACE_LIMIT.load(Relaxed);
    let time_limit = CHILD_TIME_LIMIT.load(Relaxed);
    unsafe {
        let mut u = Rusage::zeroed();
        if getrusage(RUSAGE_SELF, &mut u as *mut Rusage as *mut u8) == 0 {
            if space_limit > 0 && (u.ru_maxrss >> 10) >= space_limit {
                // ru_maxrss is in KiB on Linux (upstream non-Apple).
                if shared_addr != 0 {
                    let p = shared_addr as *mut SharedStats;
                    let f = std::ptr::addr_of_mut!((*p).memout);
                    std::ptr::write_volatile(f, std::ptr::read_volatile(f) + 1);
                }
                out_sig = SIGXCPU;
            } else if time_limit > 0 && u.cpu_seconds() >= time_limit as f64 {
                if shared_addr != 0 {
                    let p = shared_addr as *mut SharedStats;
                    let f = std::ptr::addr_of_mut!((*p).timeout);
                    std::ptr::write_volatile(f, std::ptr::read_volatile(f) + 1);
                }
                out_sig = SIGXCPU;
            }
        }
        signal(out_sig, SIG_DFL);
        raise(out_sig);
    }
}

/// Install the child handlers for upstream's SIGNALS list plus
/// SIGXCPU (documented deviation).
#[cfg(target_os = "linux")]
fn install_child_signal_handlers() {
    use fork_ffi::*;
    let handler = child_signal_handler as *const () as usize;
    for sig in [
        SIGINT, SIGSEGV, SIGABRT, SIGBUS, SIGTERM, SIGUSR1, SIGUSR2, SIGTSTP,
        SIGXCPU,
    ] {
        unsafe {
            signal(sig, handler);
        }
    }
}

/// Current virtual-memory size from '/proc/self/status' (stack
/// buffer only, no allocation); 0 if unavailable.
#[cfg(target_os = "linux")]
fn current_vm_size_bytes() -> u64 {
    use fork_ffi::*;
    unsafe {
        let path = b"/proc/self/status\0".as_ptr() as *const std::os::raw::c_char;
        let fd = open(path, O_RDONLY);
        if fd < 0 {
            return 0;
        }
        let mut buf = [0u8; 4096];
        let n = read(fd, buf.as_mut_ptr() as *mut std::os::raw::c_void, buf.len());
        close(fd);
        if n <= 0 {
            return 0;
        }
        let text = &buf[..n as usize];
        let needle: &[u8] = b"VmSize:";
        if let Some(pos) = text.windows(needle.len()).position(|w| w == needle) {
            let mut rest = &text[pos + needle.len()..];
            while !rest.is_empty() && (rest[0] == b' ' || rest[0] == b'\t') {
                rest = &rest[1..];
            }
            let mut kb: u64 = 0;
            let mut any = false;
            for &b in rest.iter() {
                if b.is_ascii_digit() {
                    kb = kb.saturating_mul(10).saturating_add((b - b'0') as u64);
                    any = true;
                } else {
                    break;
                }
            }
            if any {
                return kb.saturating_mul(1024);
            }
        }
        0
    }
}

/// Apply upstream child resource limits: RLIMIT_CPU (time_limit
/// seconds, soft only), RLIMIT_AS (space_limit MiB, floored at the
/// inherited VmSize -- see header) and RLIMIT_CORE=0.
#[cfg(target_os = "linux")]
fn apply_child_rlimits(time_limit: i64, space_limit: i64) {
    use fork_ffi::*;
    unsafe {
        let core = RLimit { rlim_cur: 0, rlim_max: 0 };
        setrlimit(RLIMIT_CORE, &core);
        if time_limit > 0 {
            let mut rl = RLimit { rlim_cur: 0, rlim_max: 0 };
            if getrlimit(RLIMIT_CPU, &mut rl) == 0 {
                rl.rlim_cur = time_limit as u64;
                setrlimit(RLIMIT_CPU, &rl);
            }
        }
        if space_limit > 0 {
            let mut rl = RLimit { rlim_cur: 0, rlim_max: 0 };
            if getrlimit(RLIMIT_AS, &mut rl) == 0 {
                let mut bytes = (space_limit as u64) << 20;
                let cur = current_vm_size_bytes();
                if bytes < cur {
                    bytes = cur;
                }
                rl.rlim_cur = bytes;
                setrlimit(RLIMIT_AS, &rl);
            }
        }
    }
}

/// Write the child's failure message into the shared buffer.
fn shared_write_failure_message(p: *mut SharedStats, msg: &str) {
    let bytes = msg.as_bytes();
    let mut n = bytes.len().min(255);
    while n > 0 && std::str::from_utf8(&bytes[..n]).is_err() {
        n -= 1;
    }
    unsafe {
        std::ptr::write_bytes(
            std::ptr::addr_of_mut!((*p).failure_message).cast::<u8>(),
            0,
            256,
        );
        std::ptr::copy_nonoverlapping(
            bytes.as_ptr(),
            std::ptr::addr_of_mut!((*p).failure_message).cast::<u8>(),
            n,
        );
    }
}

/// Read a NUL-terminated string from a fixed shared buffer.
fn shared_read_failure_message(buf: &[u8; 256]) -> String {
    let end = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
    String::from_utf8_lossy(&buf[..end]).into_owned()
}

/// Merge the shared-counter delta since `before` into `mob`'s local
/// counters.  Returns (memout_delta, timeout_delta).
fn merge_shared_delta(mob: &mut Mobical, before: &SharedStats) -> (i64, i64) {
    let p = match mob.shared_ptr() {
        Some(p) => p,
        None => return (0, 0),
    };
    let after = unsafe { *p };
    for t in 0..CallType::COUNT {
        mob.call_executed[t] += after.call_type_executed[t] - before.call_type_executed[t];
        mob.call_caught[t] += after.call_type_caught[t] - before.call_type_caught[t];
    }
    mob.solved_count += after.solved - before.solved;
    mob.incremental_count += after.incremental - before.incremental;
    mob.unsat_count += after.unsat - before.unsat;
    mob.sat_count += after.sat - before.sat;
    let memout_delta = after.memout - before.memout;
    let timeout_delta = after.timeout - before.timeout;
    mob.memout_count += memout_delta;
    mob.timeout_count += timeout_delta;
    mob.oom_count += after.oom - before.oom;
    mob.executed_calls += after.executed_resets - before.executed_resets;
    for (idx, name) in STAT_NAMES.iter().enumerate() {
        *mob.stats_sum.entry(name.to_string()).or_insert(0) +=
            after.stats_sum[idx] - before.stats_sum[idx];
        let dc = after.stats_count[idx] - before.stats_count[idx];
        if dc != 0 {
            *mob.stats_count.entry(name.to_string()).or_insert(0) += dc;
        }
    }
    if after.result != 0 {
        let msg = shared_read_failure_message(&after.failure_message);
        if !msg.is_empty() {
            mob.failure_message = Some(msg);
        }
    }
    if after.bad_alloc_call_index != 0 {
        mob.bad_alloc_call_index = after.bad_alloc_call_index;
    }
    if after.bad_alloc_signal_call_index != 0 {
        mob.bad_alloc_signal_call_index = after.bad_alloc_signal_call_index;
    }
    if after.leak_alloc_call_index != 0 {
        mob.leak_alloc_call_index = after.leak_alloc_call_index;
        mob.leak_alloc_count = after.leak_alloc_count;
    }
    if after.terminate_call_index != 0 {
        mob.terminate_call_index = after.terminate_call_index;
    }
    if after.terminate_signal_call_index != 0 {
        mob.terminate_signal_call_index = after.terminate_signal_call_index;
    }
    mob.refresh_legacy_stat_aliases();
    (memout_delta, timeout_delta)
}

/// Increment a shared memout/timeout counter and the local mirror
/// (used by the parent when it classifies a resource death itself).
fn bump_resource_counter(mob: &mut Mobical, memout: bool) {
    if memout {
        mob.memout_count += 1;
    } else {
        mob.timeout_count += 1;
    }
    if let Some(p) = mob.shared_ptr() {
        unsafe {
            if memout {
                (*p).memout += 1;
            } else {
                (*p).timeout += 1;
            }
        }
    }
}

/// Fork, run `tmp` in the child, wait with timeout enforcement and
/// return the upstream result code (see header).  Falls back to
/// in-process execution only if 'fork' itself fails.
#[cfg(target_os = "linux")]
fn fork_and_execute_impl(tmp: &mut Trace, mob: &mut Mobical) -> i32 {
    use fork_ffi::*;
    use std::sync::atomic::Ordering::Relaxed;
    use std::time::{Duration, Instant};

    let shared_ptr = match mob.shared_ptr() {
        Some(p) => p,
        None => return tmp.execute(mob),
    };
    let _lock_guard = match FORK_LOCK.lock() {
        Ok(g) => g,
        Err(poisoned) => poisoned.into_inner(),
    };

    // Snapshot (and clear per-run extension fields) before the fork.
    unsafe {
        (*shared_ptr).result = 0;
        std::ptr::write_bytes(
            std::ptr::addr_of_mut!((*shared_ptr).failure_message).cast::<u8>(),
            0,
            256,
        );
    }
    let before: SharedStats = unsafe { *shared_ptr };

    CHILD_SHARED_ADDR.store(mob.shared_addr, Relaxed);
    CHILD_TIME_LIMIT.store(mob.time_limit, Relaxed);
    CHILD_SPACE_LIMIT.store(mob.space_limit, Relaxed);

    // Flush Rust stdio in the parent so the child inherits empty
    // buffers (upstream 'cerr << flush' before fork).
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().flush();

    let child = unsafe { fork() };
    if child < 0 {
        // Fork failed: fall back to in-process execution.
        return tmp.execute(mob);
    }

    if child == 0 {
        // ---- child: never returns to Rust test/app code ----
        CHILD_SHARED_ADDR.store(mob.shared_addr, Relaxed);
        CHILD_TIME_LIMIT.store(mob.time_limit, Relaxed);
        CHILD_SPACE_LIMIT.store(mob.space_limit, Relaxed);
        apply_child_rlimits(mob.time_limit, mob.space_limit);
        Signal::reset();
        install_child_signal_handlers();
        let (saved_out, saved_err, null_fd) = unsafe {
            let so = dup(1);
            let se = dup(2);
            let path = b"/dev/null\0".as_ptr() as *const std::os::raw::c_char;
            let nf = open(path, O_WRONLY);
            if nf >= 0 {
                dup2(nf, 1);
                dup2(nf, 2);
            }
            (so, se, nf)
        };
        let mut code = tmp.execute(mob);
        // MOBICAL_MEMORY / MOBICAL_TERMINATE: a crash after a
        // forced failure / termination request exits with the
        // upstream custom codes 3 (SIGUSR1) / 5 (SIGTSTP).
        if code != 0 && mob.bad_alloc_signal_call_index != 0 {
            code = 3;
        } else if code != 0 && mob.terminate_signal_call_index != 0 {
            code = 5;
        }
        unsafe {
            let p = mob.shared_addr as *mut SharedStats;
            if mob.shared_addr != 0 {
                (*p).result = code as i64;
                if code != 0 {
                    if let Some(msg) = mob.failure_message.clone() {
                        shared_write_failure_message(p, &msg);
                    }
                }
            }
            if saved_out >= 0 {
                dup2(saved_out, 1);
                close(saved_out);
            }
            if saved_err >= 0 {
                dup2(saved_err, 2);
                close(saved_err);
            }
            if null_fd >= 0 {
                close(null_fd);
            }
            // _exit (not exit): no destructors / Rust buffer flush in
            // the duplicated child image.
            _exit(code);
        }
    }

    // ---- parent ----
    let start = Instant::now();
    let deadline: Option<Instant> = if mob.time_limit > 0 {
        Some(start + Duration::from_secs(mob.time_limit as u64))
    } else {
        None
    };
    let mut timed_out = false;
    let mut term_sent_at: Option<Instant> = None;
    let mut kill_sent = false;
    let mut status: i32 = 0;
    let mut rusage = Rusage::zeroed();
    let mut reaped = false;
    let mut stopped_code: Option<i32> = None; // upstream SIGTSTP -> 5

    loop {
        let mut st: i32 = 0;
        let mut ru = Rusage::zeroed();
        let other = unsafe { wait4(child, &mut st, WNOHANG | WUNTRACED, &mut ru) };
        if other == child {
            if (st & 0xff) == 0x7f {
                // Stopped.  Upstream handles SIGTSTP (terminate):
                // SIGKILL it, reap it, result 5.
                let stopsig = (st >> 8) & 0xff;
                if stopsig == SIGTSTP {
                    unsafe {
                        kill(child, SIGKILL);
                        let mut st2: i32 = 0;
                        wait4(child, &mut st2, 0, std::ptr::null_mut());
                    }
                    stopped_code = Some(5);
                    reaped = true;
                    status = st;
                    rusage = ru;
                    break;
                }
                // Any other stop: kill and reap too, classify below
                // as an other-signal death (6 via the stop signal).
                unsafe {
                    kill(child, SIGKILL);
                    let mut st2: i32 = 0;
                    wait4(child, &mut st2, 0, std::ptr::null_mut());
                }
                stopped_code = Some(6);
                reaped = true;
                status = st;
                rusage = ru;
                break;
            }
            status = st;
            rusage = ru;
            reaped = true;
            break;
        } else if other == 0 {
            let now = Instant::now();
            if !timed_out && term_sent_at.is_none() {
                if Signal::interrupted() {
                    // Ctrl-C reached the parent: terminate the
                    // child (upstream relies on the signal going
                    // to the whole foreground process group).
                    unsafe {
                        kill(child, SIGTERM);
                    }
                    term_sent_at = Some(now);
                } else if let Some(dl) = deadline {
                    if now >= dl {
                        timed_out = true;
                        unsafe {
                            kill(child, SIGTERM);
                        }
                        term_sent_at = Some(now);
                    }
                }
            }
            if term_sent_at.is_some() && !kill_sent {
                if let Some(t0) = term_sent_at {
                    if now.duration_since(t0) >= Duration::from_secs(1) {
                        kill_sent = true;
                        unsafe {
                            kill(child, SIGKILL);
                        }
                    }
                }
            }
            if kill_sent && term_sent_at.map_or(false, |t0| {
                now.duration_since(t0) >= Duration::from_secs(6)
            }) {
                // SIGKILL could not be reaped within grace: give up
                // waiting (should not happen) and classify as failed.
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        } else {
            // wait4 error: EINTR -> retry, ECHILD -> child gone.
            let err = std::io::Error::last_os_error();
            if err.raw_os_error() == Some(10) {
                // ECHILD
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    }
    let (memout_delta, timeout_delta) = merge_shared_delta(mob, &before);

    // Upstream parent mapping of the wait status to a result code.
    let code: i32;
    let mut resource_memout: Option<bool> = None; // Some(true)=memout
    if let Some(sc) = stopped_code {
        code = sc;
        if sc == 5 {
            mob.failure_message = Some(
                "child stopped by SIGTSTP (termination request)".to_string(),
            );
        }
    } else if (status & 0x7f) == 0 {
        // Exited (or never reaped: upstream res=0 for other!=child).
        code = if reaped { (status >> 8) & 0xff } else { 0 };
    } else if (status & 0x7f) != 0x7f {
        // Signaled.
        let termsig = status & 0x7f;
        if timed_out && (termsig == SIGTERM || termsig == SIGKILL) {
            code = if mob.donot.ignore_resource_limits { 2 } else { 0 };
            resource_memout = Some(false);
        } else if termsig == SIGABRT {
            code = 1;
        } else if termsig == SIGXCPU {
            code = if mob.donot.ignore_resource_limits { 2 } else { 0 };
            resource_memout = Some(
                mob.space_limit > 0 && (rusage.ru_maxrss >> 10) >= mob.space_limit,
            );
        } else if termsig == SIGUSR1 {
            code = 3;
        } else if termsig == SIGUSR2 {
            code = 4;
        } else {
            code = 6;
        }
    } else {
        code = 0;
    }

    if code == 2 || resource_memout.is_some() {
        // Resource termination (code 0 when limits are ignored).
        let is_memout = match resource_memout {
            Some(m) => m,
            None => false,
        };
        if memout_delta == 0 && timeout_delta == 0 {
            // The child handler did not record the counter (pure
            // SIGXCPU / SIGTERM / SIGKILL death): classify here.
            bump_resource_counter(mob, is_memout);
        }
        if code != 0 {
            mob.failure_message = Some(if is_memout || memout_delta > 0 {
                format!(
                    "out of memory in forked child (space limit {} MB)",
                    mob.space_limit
                )
            } else {
                format!(
                    "out of time in forked child (time limit {} seconds)",
                    mob.time_limit
                )
            });
        }
    } else if code == 1 {
        if mob.failure_message.is_none() {
            if (status & 0x7f) == SIGABRT {
                mob.failure_message =
                    Some("assertion/panic (SIGABRT) in forked child".to_string());
            } else {
                mob.failure_message =
                    Some("assertion/panic during trace execution in forked child".to_string());
            }
        }
    } else if code != 0 {
        mob.failure_message = Some(format!(
            "forked child terminated abnormally (status {}, code {})",
            status, code
        ));
    }
    code
}

/*------------------------------------------------------------------------*/
// The mobical application ('class Mobical').

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    None = 0,
    Random = 1,
    Seed = 2,
    Input = 4,
    Output = 8,
}

pub struct Mobical {
    pub mode_bits: i32,
    pub donot: DoNot,
    pub force: Force,
    pub mopts: Mopts,
    pub tracegen: TraceGen,
    pub verbose: bool,
    pub quiet: bool,
    pub add_print_options: bool,
    pub add_set_log_to_true: bool,
    pub add_dump_before_solve: bool,
    pub add_stats_after_solve: bool,
    pub add_plain_after_options: bool,
    pub shrinking: bool,
    pub running: bool,
    pub summary: i32,
    pub time_limit: i64,
    pub space_limit: i64,
    pub bad_alloc: bool,
    pub leak_alloc: bool,
    pub terminator: bool,
    pub terminal: Terminal,
    // statistics (the C++ 'Shared' struct / static Trace counters)
    pub call_executed: Vec<i64>,
    pub call_caught: Vec<i64>,
    pub executed_calls: i64,
    pub solved_count: i64,
    pub incremental_count: i64,
    pub sat_count: i64,
    pub unsat_count: i64,
    pub memout_count: i64,
    pub timeout_count: i64,
    pub oom_count: i64,
    pub stats_sum: HashMap<String, i64>,
    pub stats_count: HashMap<String, i64>,
    pub generated_traces: i64,
    pub executed_traces: i64,
    pub failed_traces: i64,
    pub ok_traces: i64,
    pub traces: i64,
    pub spurious: i64,
    pub interrupted: bool,
    pub failure_message: Option<String>,
    pub warnings: Vec<String>,
    /// Address of the anonymous 'MAP_SHARED' statistics mapping
    /// (upstream 'Shared *shared'), 0 if unavailable.  Owned by this
    /// 'Mobical' and unmapped on drop.
    pub shared_addr: usize,
    /// API trace output ('Solver::trace_api_calls' in upstream):
    /// the '--trace' file, handed (cloned) to the solver at
    /// 'init', which then records every attempted solver API call
    /// in the upstream 'TRACE' formats.  The
    /// 'CADICAL_API_TRACE' environment variable is handled by the
    /// 'Solver' constructor instead.
    pub trace_file: Option<std::fs::File>,
    /// MOBICAL_MEMORY records (upstream 'Shared::bad_alloc' /
    /// 'Shared::leak_alloc' scalars of the implemented subset).
    pub bad_alloc_call_index: i64,
    pub bad_alloc_signal_call_index: i64,
    pub leak_alloc_call_index: i64,
    pub leak_alloc_count: i64,
    pub memory_bad_alloc_stack: Option<String>,
    /// MOBICAL_TERMINATE records (upstream
    /// 'Shared::limit_terminate' scalars).
    pub terminate_call_index: i64,
    pub terminate_signal_call_index: i64,
    pub memory_terminate_stack: Option<String>,
}

/// Parse a MOBICAL_MEMORY / MOBICAL_TERMINATE fuzzing switch: the
/// upstream fuzzing builds are compile-time ('-DMOBICAL_MEMORY' via
/// 'configure --memory-fuzzing'); this port uses the environment
/// variable of the same name instead.  Enabled iff set to a
/// non-empty value other than '0'/'false'/'no'/'off'.
pub fn parse_fuzz_env(v: Option<&str>) -> bool {
    match v {
        None => false,
        Some(s) => {
            let t = s.trim();
            !t.is_empty()
                && t != "0"
                && !t.eq_ignore_ascii_case("false")
                && !t.eq_ignore_ascii_case("no")
                && !t.eq_ignore_ascii_case("off")
        }
    }
}

/// The upstream 'CADICAL_API_TRACE' (fallback
/// 'CADICALAPITRACE') environment variable of 'Solver::Solver',
/// as a pure function of the two values (present-but-empty is
/// kept: upstream would fail to open it).
pub fn parse_api_trace_env(primary: Option<&str>, fallback: Option<&str>) -> Option<String> {
    primary.or(fallback).map(|s| s.to_string())
}

/// Open the API trace file named by the environment (upstream
/// opens it with 'w' in the 'Solver' constructor); 'None' if
/// unset or not openable.
fn api_trace_env_file() -> Option<std::fs::File> {
    let path = parse_api_trace_env(
        std::env::var("CADICAL_API_TRACE").ok().as_deref(),
        std::env::var("CADICALAPITRACE").ok().as_deref(),
    )?;
    std::fs::File::create(&path).ok()
}

impl Handler for Mobical {
    /// 'Mobical::catch_signal' (upstream 'Handler' interface): record
    /// the signal; outside random mode and outside shrinking the
    /// single-trace run counts as failed if it produced no result
    /// yet, handlers are reset and the signal re-raised.
    fn catch_signal(&mut self, sig: i32) {
        Signal::set_received(sig);
        self.interrupted = true;
        if !self.has_mode(Mode::Random) && !self.shrinking {
            if self.executed_traces > 0 && self.failed_traces == 0 && self.ok_traces == 0 {
                debug_assert!(
                    self.has_mode(Mode::Input) || self.has_mode(Mode::Seed),
                    "signal in unexpected mode {}",
                    self.mode_bits
                );
                self.failed_traces = 1;
            }
            Signal::reset();
            extern "C" {
                fn raise(sig: i32) -> i32;
            }
            unsafe {
                raise(sig);
            }
        }
    }
}

impl Mobical {
    pub fn new() -> Mobical {
        Mobical {
            mode_bits: 0,
            donot: DoNot::default(),
            force: Force::default(),
            mopts: Mopts::default(),
            tracegen: TraceGen::default(),
            verbose: false,
            quiet: false,
            add_print_options: false,
            add_set_log_to_true: false,
            add_dump_before_solve: false,
            add_stats_after_solve: false,
            add_plain_after_options: false,
            shrinking: false,
            running: false,
            summary: -1,
            time_limit: DEFAULT_TIME_LIMIT,
            space_limit: DEFAULT_SPACE_LIMIT,
            // Upstream fuzzing builds default these to true (only
            // compiled with '-DMOBICAL_MEMORY' /
            // '-DMOBICAL_TERMINATE'); the port defaults to a
            // non-fuzzing build unless the environment enables it.
            bad_alloc: parse_fuzz_env(std::env::var("MOBICAL_MEMORY").ok().as_deref()),
            leak_alloc: parse_fuzz_env(std::env::var("MOBICAL_MEMORY").ok().as_deref()),
            terminator: parse_fuzz_env(std::env::var("MOBICAL_TERMINATE").ok().as_deref()),
            terminal: Terminal::new(2),
            call_executed: vec![0; CallType::COUNT],
            call_caught: vec![0; CallType::COUNT],
            executed_calls: 0,
            solved_count: 0,
            incremental_count: 0,
            sat_count: 0,
            unsat_count: 0,
            memout_count: 0,
            timeout_count: 0,
            oom_count: 0,
            stats_sum: HashMap::new(),
            stats_count: HashMap::new(),
            generated_traces: 0,
            executed_traces: 0,
            failed_traces: 0,
            ok_traces: 0,
            traces: 0,
            spurious: 0,
            interrupted: false,
            failure_message: None,
            warnings: Vec::new(),
            shared_addr: create_shared_mapping(),
            // Upstream opens the 'CADICAL_API_TRACE' file in the
            // 'Solver' constructor (single-instance guard); this
            // file is only the '--trace' output, set in 'main'
            // and handed (cloned) to the solver at 'init'.
            trace_file: None,
            bad_alloc_call_index: 0,
            bad_alloc_signal_call_index: 0,
            leak_alloc_call_index: 0,
            leak_alloc_count: 0,
            memory_bad_alloc_stack: None,
            terminate_call_index: 0,
            terminate_signal_call_index: 0,
            memory_terminate_stack: None,
        }
    }

    fn mode(&self) -> i32 {
        self.mode_bits
    }
    fn has_mode(&self, m: Mode) -> bool {
        self.mode_bits & (m as i32) != 0
    }

    pub fn check_mode_valid(&self) -> bool {
        let m = self.mode_bits;
        m & 15 != 0
            && !(self.has_mode(Mode::Random) && self.has_mode(Mode::Seed))
            && !(self.has_mode(Mode::Random) && self.has_mode(Mode::Input))
            && !(self.has_mode(Mode::Random) && self.has_mode(Mode::Output))
            && (!self.has_mode(Mode::Output) || self.has_mode(Mode::Seed) || self.has_mode(Mode::Input))
            && !(self.has_mode(Mode::Seed) && self.has_mode(Mode::Input))
    }

    pub fn prefix_string(&self) -> String {
        if self.terminal.colors() {
            "\x1b[34mm \x1b[0m".to_string()
        } else {
            "m ".to_string()
        }
    }

    fn prefix(&self) {
        if !self.quiet {
            eprint!("{}", self.prefix_string());
            let _ = std::io::stderr().flush();
        }
    }

    pub fn warning(&mut self, msg: &str) {
        self.warnings.push(msg.to_string());
        if !self.quiet {
            eprintln!("mobical: warning: {}", msg);
        }
    }

    pub fn is_unsigned_str(s: &str) -> bool {
        !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
    }

    /// Parse a 64-bit seed ('Mobical::parse_seed'); `None` on overflow.
    pub fn parse_seed(s: &str) -> Option<u64> {
        if !Mobical::is_unsigned_str(s) {
            return None;
        }
        let mut res: u64 = 0;
        for b in s.bytes() {
            let digit = (b - b'0') as u64;
            if res > u64::MAX / 10 {
                return None;
            }
            res *= 10;
            if u64::MAX - digit < res {
                return None;
            }
            res += digit;
        }
        Some(res)
    }

    /// Record one API trace line.  Delegated to the 'Solver'-level
    /// tracing in 'solver.rs' (the solver traces every call it
    /// receives itself), so this is a no-op: recording here as
    /// well would double-record.  Calls that do not go through a
    /// 'Solver' method traced upstream (the executor-tracked
    /// 'write_dimacs'/'write_extension'/'read_solution') write
    /// their lines through 'Solver::trace_api_call' directly.
    fn trace_api(&mut self, _line: &str) {}

    /// Record a propagator-callback trace line ('extprop.cpp'):
    /// only if the solver option 'exttracecalls' is set (upstream
    /// checks it for every callback interaction), to the solver's
    /// trace file (upstream copies 'trace_api_file' to the
    /// external layer on 'connect_external_propagator').
    fn trace_api_ext(&mut self, solver: &Solver, line: &str) {
        if solver.get("exttracecalls") != 0 {
            solver.trace_api_call(line);
        }
    }

    fn api_tracing(&self) -> bool {
        self.trace_file.is_some()
    }

    /// Pointer to the shared statistics mapping, if any.
    fn shared_ptr(&self) -> Option<*mut SharedStats> {
        if self.shared_addr == 0 {
            None
        } else {
            Some(self.shared_addr as *mut SharedStats)
        }
    }

    /// Increment the executed-call counter (locally and in shared
    /// memory, so a forked child reports it to the parent).
    fn note_call_executed(&mut self, typ: CallType) {
        let idx = typ.index();
        if idx < self.call_executed.len() {
            self.call_executed[idx] += 1;
        }
        if let Some(p) = self.shared_ptr() {
            // SAFETY: mapping owned by this Mobical, valid for its life.
            unsafe { (*p).call_type_executed[idx] += 1 };
        }
    }

    /// Increment the caught-call counter (locally and shared).
    fn note_call_caught(&mut self, typ: CallType) {
        let idx = typ.index();
        if idx < self.call_caught.len() {
            self.call_caught[idx] += 1;
        }
        if let Some(p) = self.shared_ptr() {
            unsafe { (*p).call_type_caught[idx] += 1 };
        }
    }

    /// Record a 'solve'-like call outcome (locally and shared).
    fn note_solved(&mut self, res: i64, incremental: bool) {
        self.solved_count += 1;
        if incremental {
            self.incremental_count += 1;
        }
        if res == 10 {
            self.sat_count += 1;
        }
        if res == 20 {
            self.unsat_count += 1;
        }
        if let Some(p) = self.shared_ptr() {
            unsafe {
                (*p).solved += 1;
                if incremental {
                    (*p).incremental += 1;
                }
                if res == 10 {
                    (*p).sat += 1;
                }
                if res == 20 {
                    (*p).unsat += 1;
                }
            }
        }
    }

    /// Upstream 'shared->executed++' at the start of 'Trace::execute'
    /// (shared only; 'executed_traces' is incremented by the caller).
    fn note_shared_executed(&mut self) {
        if let Some(p) = self.shared_ptr() {
            unsafe { (*p).executed += 1 };
        }
    }

    /// The Rust-only 'executed_calls' counter (reset calls), mirrored
    /// into the shared 'executed_resets' extension field.
    fn note_executed_reset(&mut self) {
        self.executed_calls += 1;
        if let Some(p) = self.shared_ptr() {
            unsafe { (*p).executed_resets += 1 };
        }
    }

    /// Recompute the ten legacy 'get_statistic_value' alias sums
    /// from the full-name sums (aliases: 'ticks' =
    /// ticks_search_unstable + ticks_search_stable, 'propagations'
    /// = propagations_search, 'clauses' = clauses_now_total,
    /// 'redundant' = clauses_now_red, 'irredundant' =
    /// clauses_now_irr, 'fixed' = vars_all_fixed, 'eliminated' =
    /// vars_all_elim + vars_all_elim_fast, 'substituted' =
    /// vars_all_substituted; 'conflicts'/'decisions' are their own
    /// full fields).
    fn refresh_legacy_stat_aliases(&mut self) {
        let get = |this: &Mobical, n: &str| this.stats_sum.get(n).copied().unwrap_or(0);
        let ticks = get(self, "ticks_search_unstable") + get(self, "ticks_search_stable");
        let eliminated = get(self, "vars_all_elim") + get(self, "vars_all_elim_fast");
        let aliases: [(&str, i64); 10] = [
            ("conflicts", get(self, "conflicts")),
            ("decisions", get(self, "decisions")),
            ("ticks", ticks),
            ("propagations", get(self, "propagations_search")),
            ("clauses", get(self, "clauses_now_total")),
            ("redundant", get(self, "clauses_now_red")),
            ("irredundant", get(self, "clauses_now_irr")),
            ("fixed", get(self, "vars_all_fixed")),
            ("eliminated", eliminated),
            ("substituted", get(self, "vars_all_substituted")),
        ];
        for (name, v) in aliases {
            self.stats_sum.insert(name.to_string(), v);
        }
    }

    pub fn add_statistics(&mut self, solver: &Solver) {
        for (idx, name) in STAT_NAMES.iter().enumerate() {
            let v = solver_statistic_field_value(solver, name);
            *self.stats_sum.entry(name.to_string()).or_insert(0) += v;
            if v != 0 {
                *self.stats_count.entry(name.to_string()).or_insert(0) += 1;
            }
            if let Some(p) = self.shared_ptr() {
                unsafe {
                    (*p).stats_sum[idx] += v;
                    if v != 0 {
                        (*p).stats_count[idx] += 1;
                    }
                }
            }
        }
        self.refresh_legacy_stat_aliases();
    }

    fn rounded_percent(a: i64, b: i64) -> i64 {
        (0.5 + percent(a as f64, b as f64)) as i64
    }

    pub fn hline(&self) {
        if !self.quiet {
            eprintln!("{}--------------------------------------------------------------------------------------------", self.prefix_string());
        }
    }

    pub fn empty_line(&self) {
        if !self.quiet {
            eprintln!("{}", self.prefix_string());
        }
    }

    pub fn summarize(&self, trace: &Trace, _bright: bool) {
        eprint!(
            "{:>5} {:>4} {:>5} {:>3}",
            trace.size(),
            trace.vars(),
            trace.clauses(),
            trace.phases()
        );
    }

    pub fn print_statistics(&self) {
        if !self.quiet {
            self.hline();
        }
        let summary = self.summary == 1 || (self.summary == -1 && self.failed_traces == 0);
        if summary && self.executed_traces > 0 {
            eprintln!("{}--- [ summary ] -------------------------------------------------------------", self.prefix_string());
            // Upstream 'print_stat' for every 'CADICAL_STATISTICS'
            // entry (plain layout, no colors): name padded so the
            // primary sum ends near column 55, then the count and
            // the percentage of executed traces (upstream's
            // secondary is 'shared->executed'; here
            // 'executed_traces' counts the same executions).
            for name in STAT_NAMES {
                let primary = self.stats_sum.get(name).copied().unwrap_or(0);
                let inc = self.stats_count.get(name).copied().unwrap_or(0);
                let relative = Mobical::rounded_percent(inc, self.executed_traces);
                let p_len = primary.to_string().len();
                let i_len = inc.to_string().len();
                let r_len = relative.to_string().len();
                let offset1 = 55usize.saturating_sub(name.len()).saturating_sub(p_len);
                let offset2 = 10usize.saturating_sub(i_len);
                let offset3 = 4usize.saturating_sub(r_len);
                eprintln!(
                    "{}{}:{}{} {}{} {}{}%",
                    self.prefix_string(),
                    name,
                    " ".repeat(offset1),
                    primary,
                    " ".repeat(offset2),
                    inc,
                    " ".repeat(offset3),
                    relative
                );
            }
            eprintln!("{}--- [ calls ] ---------------------------------------------------------------", self.prefix_string());
            for t in 0..CallType::COUNT {
                let prim = self.call_executed[t];
                if prim == 0 && !self.verbose {
                    continue;
                }
                let caught = self.call_caught[t];
                let caught_pct = percent((prim - caught) as f64, prim as f64);
                eprintln!(
                    "{}{}: {} executed, {} caught ({:.0}%)",
                    self.prefix_string(),
                    call_type_from_index(t as i32).name(),
                    prim,
                    caught,
                    caught_pct
                );
            }
        }
        eprintln!(
            "{}generated {} traces: {} ok {}%, {} failed {}%, {} executed",
            self.prefix_string(),
            self.generated_traces,
            self.ok_traces,
            Mobical::rounded_percent(self.ok_traces, self.generated_traces),
            self.failed_traces,
            Mobical::rounded_percent(self.failed_traces, self.generated_traces),
            self.executed_traces
        );
        eprintln!(
            "{}solved {}: {} sat {}%, {} unsat {}%, {} incremental {}%, {} oom {}%",
            self.prefix_string(),
            self.solved_count,
            self.sat_count,
            Mobical::rounded_percent(self.sat_count, self.solved_count),
            self.unsat_count,
            Mobical::rounded_percent(self.unsat_count, self.solved_count),
            self.incremental_count,
            Mobical::rounded_percent(self.incremental_count, self.solved_count),
            self.oom_count,
            Mobical::rounded_percent(self.oom_count, self.solved_count)
        );
        if self.memout_count != 0 || self.timeout_count != 0 {
            eprintln!(
                "{}out-of-time {}, out-of-memory {}",
                self.prefix_string(),
                self.timeout_count,
                self.memout_count
            );
        }
        if self.spurious != 0 {
            eprintln!(
                "{}generated {} spurious traces {}%",
                self.prefix_string(),
                self.spurious,
                Mobical::rounded_percent(self.spurious, self.traces)
            );
        }
    }

    /// 'Mobical::main'.  `args` is the argument vector without (or,
    /// for compatibility, with) the program name; see `mobical_main`.
    pub fn main(&mut self, args: Vec<String>) -> i32 {
        let argv = strip_program_name(args);
        // Upstream 'Signal::set(this)' before executing traces;
        // installed here so every exit path ('die' included)
        // resets and re-raises below.
        Signal::set(self as *mut dyn Handler);
        let result = self.main_inner(&argv);
        let sig = Signal::received();
        let reraise = Signal::interrupted();
        Signal::reset();
        if reraise && result.is_ok() {
            if (self.terminal.connected && self.has_mode(Mode::Random))
                || self.shrinking
                || self.running
            {
                eprintln!();
            }
            extern "C" {
                fn raise(sig: i32) -> i32;
            }
            unsafe {
                raise(sig);
            }
        }
        match result {
            Ok(code) => code,
            Err(msg) => {
                eprintln!("mobical: error: {}", msg);
                1
            }
        }
    }

    fn main_inner(&mut self, argv: &[String]) -> Result<i32, String> {
        // Colour pre-pass (as in C++).
        for a in argv {
            if is_color_option(a) {
                self.terminal.force_colors();
            } else if is_no_color_option(a) {
                self.terminal.force_no_colors();
            } else if a == "--no-terminal" {
                self.terminal.disable();
            }
        }

        let mut seed_str: Option<String> = None;
        let mut input_path: Option<String> = None;
        let mut output_path: Option<String> = None;
        let mut limit: i64 = -1;
        let mut bug_limit: i64 = -1;
        let mut tracing = false;

        macro_rules! die {
            ($msg:expr) => {
                return Err($msg.to_string())
            };
        }

        let mut i = 0usize;
        while i < argv.len() {
            let arg = argv[i].clone();
            if arg == "-h" || arg == "--help" {
                print_usage();
                return Ok(0);
            } else if arg == "--version" {
                println!("{}", Solver::version());
                return Ok(0);
            } else if arg == "--build" {
                Solver::build();
                return Ok(0);
            } else if arg == "-v" || arg == "--verbose" {
                self.verbose = true;
            } else if arg == "-q" || arg == "--quiet" {
                self.terminal.disable();
                self.quiet = true;
            } else if is_color_option(&arg) || is_no_color_option(&arg) {
                // handled in the pre-pass
            } else if arg == "--no-terminal" {
                // handled in the pre-pass
            } else if arg == "--do-not-execute" {
                self.donot.execute = true;
            } else if arg == "--do-not-fork" {
                self.donot.fork = true;
            } else if arg == "-f" || arg == "--enforce" || arg == "--enforce-contracts" {
                self.force.contracts = true;
            } else if arg == "--no-seeds" {
                self.donot.seeds = true;
            } else if arg == "--no-summary" {
                self.summary = 0;
            } else if arg == "--summary" {
                self.summary = 1;
            } else if arg == "--replay" {
                self.donot.extend_map = true;
                self.donot.mock_propagator = true;
                self.donot.catching = true;
                self.donot.shrink_atall = true;
            } else if arg == "--trace" {
                tracing = true;
                self.donot.shrink_atall = true;
            } else if arg == "--do-not-catch" {
                self.donot.catching = true;
            } else if arg == "--do-not-extend-map" {
                self.donot.extend_map = true;
            } else if arg == "--do-not-mock-propagator" {
                self.donot.shrink_atall = true;
                self.donot.mock_propagator = true;
            } else if arg == "--do-not-shrink" || arg == "--do-not-shrink-at-all" {
                self.donot.shrink_atall = true;
            } else if arg == "--do-not-add-options" || arg == "--do-not-add-options-before-shrinking" {
                self.donot.add = true;
            } else if arg == "--do-not-shrink-contracts" {
                self.donot.shrink_contracts = true;
            } else if arg == "--do-not-shrink-phases" {
                self.donot.shrink_phases = true;
            } else if arg == "--do-not-shrink-clauses" {
                self.donot.shrink_clauses = true;
            } else if arg == "--do-not-shrink-lemmas" {
                self.donot.shrink_lemmas = true;
            } else if arg == "--do-not-shrink-propagator" {
                self.donot.shrink_propagator = true;
            } else if arg == "--do-not-shrink-literals" {
                self.donot.shrink_literals = true;
            } else if arg == "--do-not-shrink-basic" || arg == "--do-not-shrink-basic-calls" {
                self.donot.shrink_basic = true;
            } else if arg == "--do-not-shrink-options" {
                self.donot.shrink_options = true;
            } else if arg == "--do-not-disable" || arg == "--do-not-disable-options" {
                self.donot.disable = true;
            } else if arg == "--do-not-shrink-variables" {
                self.donot.map = true;
            } else if arg == "--do-not-reduce" || arg == "--do-not-reduce-values" || arg == "--do-not-reduce-option-values" {
                self.donot.reduce = true;
            } else if arg == "--tiny" {
                self.force.size = Size::Tiny;
            } else if arg == "--small" {
                self.force.size = Size::Small;
            } else if arg == "--medium" {
                self.force.size = Size::Medium;
            } else if arg == "--big" {
                self.force.size = Size::Big;
            } else if arg == "--violate" {
                self.force.violate = true;
                self.donot.shrink_contracts = true;
            } else if arg == "-l" || arg == "--log" {
                self.add_set_log_to_true = true;
            } else if arg == "-d" || arg == "--dump" {
                self.add_dump_before_solve = true;
            } else if arg == "-s" || arg == "--stats" {
                self.add_stats_after_solve = true;
            } else if arg == "-o" || arg == "--options" {
                self.add_print_options = true;
            } else if arg == "-p" || arg == "--plain" {
                self.add_plain_after_options = true;
            } else if arg == "--no-bad-alloc" {
                self.bad_alloc = false;
            } else if arg == "--no-leak-alloc" {
                self.leak_alloc = false;
            } else if arg == "--no-terminator" {
                self.terminator = false;
            } else if arg == "--do-not-ignore-resource-limits" {
                self.donot.ignore_resource_limits = true;
            } else if let Some(rest) = arg.strip_prefix("--always") {
                let ok = rest
                    .strip_prefix("-generate")
                    .map(|s| self.tracegen.set_by_suffix(s, 1000))
                    .unwrap_or(false);
                if !ok {
                    die!(format!("invalid argument '{}' (try '-h')", arg));
                }
            } else if let Some(rest) = arg.strip_prefix("--never") {
                let ok = rest
                    .strip_prefix("-generate")
                    .map(|s| self.tracegen.set_by_suffix(s, 0))
                    .unwrap_or(false);
                if !ok {
                    die!(format!("invalid argument '{}' (try '-h')", arg));
                }
            } else if arg.starts_with("--generate") {
                let mut handled = false;
                for suffix in GENERATE_SUFFIXES {
                    let prefix = format!("--generate{}", suffix);
                    if arg == prefix {
                        handled = true;
                        i += 1;
                        if i >= argv.len() {
                            die!(format!("argument to '{}' missing (try '-h')", prefix));
                        }
                        if !Mobical::is_unsigned_str(&argv[i]) {
                            die!(format!("invalid argument '{}' to '{}' (try '-h')", argv[i], prefix));
                        }
                        let v: i64 = argv[i].parse().unwrap_or(-1);
                        if !(0..=1000).contains(&v) {
                            die!(format!("argument value '{}' to '{}' out of bounds (expected [0-1000])", v, prefix));
                        }
                        self.tracegen.set_by_suffix(suffix, v as i32);
                        break;
                    } else if let Some(rest) = arg.strip_prefix(&prefix) {
                        handled = true;
                        if !Mobical::is_unsigned_str(rest) {
                            die!(format!("invalid argument '{}' to '{}' (try '-h')", rest, prefix));
                        }
                        let v: i64 = rest.parse().unwrap_or(-1);
                        if !(0..=1000).contains(&v) {
                            die!(format!("argument value '{}' to '{}' out of bounds (expected [0-1000])", v, prefix));
                        }
                        self.tracegen.set_by_suffix(suffix, v as i32);
                        break;
                    }
                }
                if !handled {
                    die!(format!("invalid argument '{}' (try '-h')", arg));
                }
            } else if arg == "-L" {
                if limit >= 0 {
                    die!("multiple '-L' options (try '-h')");
                }
                i += 1;
                if i >= argv.len() {
                    die!("argument to '-L' missing (try '-h')");
                }
                if !Mobical::is_unsigned_str(&argv[i]) {
                    die!(format!("invalid argument '{}' to '-L' (try '-h')", argv[i]));
                }
                limit = argv[i].parse().unwrap_or(-1);
                if limit < 0 {
                    die!(format!("invalid argument '{}' to '-L' (try '-h')", argv[i]));
                }
            } else if let Some(rest) = arg.strip_prefix("-L") {
                if limit >= 0 {
                    die!("multiple '-L' options (try '-h')");
                }
                if !Mobical::is_unsigned_str(rest) {
                    die!(format!("invalid argument in '{}' (try '-h')", arg));
                }
                limit = rest.parse().unwrap_or(-1);
                if limit < 0 {
                    die!(format!("invalid argument in '{}' (try '-h')", arg));
                }
            } else if arg == "-X" {
                if bug_limit >= 0 {
                    die!("multiple '-X' options (try '-h')");
                }
                i += 1;
                if i >= argv.len() {
                    die!("argument to '-X' missing (try '-h')");
                }
                if !Mobical::is_unsigned_str(&argv[i]) {
                    die!(format!("invalid argument '{}' to '-X' (try '-h')", argv[i]));
                }
                bug_limit = argv[i].parse().unwrap_or(-1);
                if bug_limit < 0 {
                    die!(format!("invalid argument '{}' to '-X' (try '-h')", argv[i]));
                }
            } else if let Some(rest) = arg.strip_prefix("-X") {
                if bug_limit >= 0 {
                    die!("multiple '-X' options (try '-h')");
                }
                if !Mobical::is_unsigned_str(rest) {
                    die!(format!("invalid argument in '{}' (try '-h')", arg));
                }
                bug_limit = rest.parse().unwrap_or(-1);
                if bug_limit < 0 {
                    die!(format!("invalid argument in '{}' (try '-h')", arg));
                }
            } else if arg == "-F" {
                i += 1;
                if i >= argv.len() {
                    die!("argument to '-F' missing (try '-h')");
                }
                let mut name = String::new();
                let mut val = 0i32;
                if !Mopts::parse_long_option(&argv[i], &mut name, &mut val) {
                    die!(format!("invalid argument '{}' to '-F' (try '-h')", argv[i]));
                }
                self.mopts.set(&name, val);
            } else if let Some(rest) = arg.strip_prefix("-F") {
                let mut name = String::new();
                let mut val = 0i32;
                if !Mopts::parse_long_option(rest, &mut name, &mut val) {
                    die!(format!("invalid argument '{}' to '-F' (try '-h')", arg));
                }
                self.mopts.set(&name, val);
            } else if arg == "--time" {
                i += 1;
                if i >= argv.len() {
                    die!("argument to '--time' missing (try '-h')");
                }
                if !Mobical::is_unsigned_str(&argv[i]) {
                    die!(format!("invalid argument '{}' to '--time' (try '-h')", argv[i]));
                }
                let v: i64 = argv[i].parse().unwrap_or(-1);
                if v < 0 || v > 1_000_000_000 {
                    die!(format!("invalid argument '{}' to '--time' (try '-h')", argv[i]));
                }
                self.time_limit = v;
            } else if arg == "--space" {
                i += 1;
                if i >= argv.len() {
                    die!("argument to '--space' missing (try '-h')");
                }
                if !Mobical::is_unsigned_str(&argv[i]) {
                    die!(format!("invalid argument '{}' to '--space' (try '-h')", argv[i]));
                }
                let v: i64 = argv[i].parse().unwrap_or(-1);
                if v < 0 || v > 1_000_000_000 {
                    die!(format!("invalid argument '{}' to '--space' (try '-h')", argv[i]));
                }
                self.space_limit = v;
            } else if arg.starts_with('-') && arg.len() > 1 && Mobical::is_unsigned_str(&arg[1..]) {
                let v: i32 = arg[1..].parse().unwrap_or(-1);
                if v < 0 {
                    die!(format!("invalid number of phases '{}'", arg));
                }
                self.force.phases = v;
            } else if arg.starts_with('-') && arg.len() > 1 {
                die!(format!("invalid option '{}' (try '-h')", arg));
            } else if Mobical::is_unsigned_str(&arg) {
                if let Some(s) = &seed_str {
                    die!(format!("can not handle multiple seeds '{}' and '{}' (try '-h')", s, arg));
                }
                if let Some(inp) = &input_path {
                    die!(format!("can not combine input trace '{}' and seed '{}' (try '-h')", inp, arg));
                }
                seed_str = Some(arg.clone());
            } else if output_path.is_some() {
                die!(format!(
                    "too many trace files specified: '{}', '{}' and '{}' (try '-h')",
                    input_path.clone().unwrap_or_default(),
                    output_path.clone().unwrap_or_default(),
                    arg
                ));
            } else if input_path.is_some() {
                if let Some(s) = &seed_str {
                    die!(format!("seed '{}' with two output files '{}' and '{}'", s, input_path.clone().unwrap(), arg));
                }
                let inp = input_path.clone().unwrap();
                if inp != "-" && inp == arg {
                    die!(format!("input '{}' and output '{}' are the same", inp, arg));
                }
                output_path = Some(arg.clone());
            } else {
                if seed_str.is_none() && arg != "-" && !file_exists(&arg) {
                    die!(format!("can not access input trace '{}' (try '-h')", arg));
                }
                input_path = Some(arg.clone());
            }
            i += 1;
        }

        // '<seed> <output>' was collected as input+seed: swap.
        if input_path.is_some() && seed_str.is_some() {
            output_path = input_path.take();
        }
        if let Some(out) = &output_path {
            if out != "-" && !file_writable(out) {
                die!(format!("can not write output trace '{}' (try '-h')", out));
            }
        }

        // Illegal combinations.
        if input_path.is_some() && self.donot.seeds {
            die!(format!("can not use '--no-seeds' while specifying input '{}' explicitly", input_path.clone().unwrap()));
        }
        if input_path.is_some() && limit >= 0 {
            die!(format!("can not combine '-L' and input '{}'", input_path.clone().unwrap()));
        }
        if output_path.is_some() && limit >= 0 {
            die!(format!("can not combine '-L' and output '{}'", output_path.clone().unwrap()));
        }
        if input_path.is_some() && bug_limit >= 0 {
            die!(format!("can not combine '-X' and input '{}'", input_path.clone().unwrap()));
        }
        if output_path.is_some() && bug_limit >= 0 {
            die!(format!("can not combine '-X' and output '{}'", output_path.clone().unwrap()));
        }
        if input_path.is_some() && self.force.violate {
            die!(format!("can not combine '--violate' and input '{}'", input_path.clone().unwrap()));
        }
        if output_path.is_none() && self.donot.execute {
            die!("can not use '--do-no-execute' without '<output>'");
        }
        if tracing && output_path.is_none() {
            die!("can only use '--tracing' with '<output>'");
        }
        if tracing && self.donot.execute {
            die!("can not combine '--tracing' with '--do-not-execute'");
        }
        if input_path.is_none() && self.force.contracts {
            die!("can not use '--enforce-contracts' without '<input>'");
        }
        if input_path.is_none() && self.donot.mock_propagator {
            die!("can not use '--do-not-mock-propagator' without <input>");
        }
        if input_path.is_none() && self.donot.extend_map {
            die!("can not use '--do-not-extend-map' without <input>");
        }

        // Mode.
        if limit >= 0 {
            self.mode_bits = Mode::Random as i32;
        } else {
            let mut mode = 0i32;
            if seed_str.is_none() && input_path.is_none() {
                mode = Mode::Random as i32;
            }
            if seed_str.is_some() {
                mode |= Mode::Seed as i32;
            }
            if input_path.is_some() {
                mode |= Mode::Input as i32;
            }
            if output_path.is_some() {
                mode |= Mode::Output as i32;
            }
            self.mode_bits = mode;
        }
        debug_assert!(self.check_mode_valid());
        if self.summary == -1 && !self.has_mode(Mode::Random) {
            self.summary = 0;
        }
        if self.summary == -1 && self.quiet {
            self.summary = 0;
        }

        if !self.quiet {
            self.prefix();
            eprintln!("Model Based Tester for the CaDiCaL SAT Solver Library");
            self.prefix();
            eprintln!("CaDiCaL - Copyright (c) 2016-2026 Armin Biere, University of Freiburg");
            self.prefix();
            eprintln!("Armin Biere");
            self.prefix();
            eprintln!("University of Freiburg");
            self.empty_line();
            Solver::build();
            self.empty_line();
            self.prefix();
            if self.donot.fork {
                eprintln!("not using any time limit due to '--do-not-fork'");
            } else if self.time_limit == DEFAULT_TIME_LIMIT {
                eprintln!("using default time limit of {} seconds", self.time_limit);
            } else if self.time_limit != 0 {
                eprintln!("using explicitly specified time limit of {} seconds", self.time_limit);
            } else {
                eprintln!("explicitly using no time limit");
            }
            self.prefix();
            if self.donot.fork {
                eprintln!("not using any space limit due to '--do-not-fork'");
            } else if self.space_limit == DEFAULT_SPACE_LIMIT {
                eprintln!("using default space limit of {} MB", self.space_limit);
            } else if self.space_limit != 0 {
                eprintln!("using explicitly specified space limit of {} MB", self.space_limit);
            } else {
                eprintln!("explicitly using no space limit");
            }
            if self.add_plain_after_options {
                self.prefix();
                eprintln!("generating only plain instances (--plain)");
            }
            if self.has_mode(Mode::Random) {
                self.prefix();
                if limit >= 0 {
                    eprint!("randomly generating {} traces", limit);
                    if bug_limit >= 0 {
                        eprint!(" or until {} failed", bug_limit);
                    }
                    eprintln!();
                } else {
                    eprint!("randomly generating traces");
                    if bug_limit >= 0 {
                        eprint!(" until {} failed", bug_limit);
                    }
                    eprintln!();
                }
                self.empty_line();
            }
            if self.has_mode(Mode::Seed) {
                self.prefix();
                eprintln!("generating single trace from seed '{}'", seed_str.clone().unwrap_or_default());
            }
            if self.has_mode(Mode::Input) {
                self.prefix();
                eprintln!("reading single trace from input '{}'", input_path.clone().unwrap_or_default());
            }
            if self.has_mode(Mode::Output) {
                self.prefix();
                eprintln!(
                    "{} {} trace to output '{}'",
                    if tracing { "tracing" } else { "writing" },
                    if self.donot.shrink_atall { "original" } else { "shrunken" },
                    output_path.clone().unwrap_or_default()
                );
            }
        }

        let mut res = 0i32;
        if self.has_mode(Mode::Seed) || self.has_mode(Mode::Input) {
            if !self.quiet {
                self.prefix();
                eprint!("{:>58}", "");
                eprint!("calls vars clauses");
                eprintln!();
                self.hline();
            }
            let mut trace: Trace;
            if let Some(seed_s) = &seed_str {
                let seed = match Mobical::parse_seed(seed_s) {
                    Some(s) => s,
                    None => return Err(format!("invalid seed '{}'", seed_s)),
                };
                if self.quiet {
                    eprintln!("seed: {:020}", seed);
                } else {
                    self.prefix();
                    eprint!("seed:       {:020}                   ", seed);
                }
                self.generated_traces += 1;
                trace = Trace::new(0, seed);
                trace.generate(self, 0, seed);
            } else {
                let inp = input_path.clone().unwrap();
                let text = read_text_file(&inp).map_err(|e| format!("can not read '{}': {}", inp, e))?;
                trace = parse_trace_str(&text, self).map_err(|e| e.replace("<trace>", &inp))?;
                if !self.quiet {
                    self.prefix();
                    eprint!("input:      {:<44}", inp);
                }
            }
            if !self.quiet {
                eprint!(" ");
                self.summarize(&trace, false);
                eprintln!();
            }

            if tracing {
                // Upstream: execute directly (no fork, no shrink)
                // with the solver tracing API calls to <output>
                // ('Trace::execute(FILE *)' hands the file to the
                // solver at 'init'; see the header).
                let out = output_path.clone().unwrap_or_default();
                let file = std::fs::File::create(&out)
                    .map_err(|e| format!("could not open '{}': {}", out, e))?;
                self.trace_file = Some(file);
                self.executed_traces += 1;
                res = trace.execute(self);
                self.trace_file = None;
                if res == 0 {
                    self.ok_traces += 1;
                } else {
                    self.failed_traces += 1;
                }
            } else if output_path.is_some() {
                let out = output_path.clone().unwrap();
                if !self.donot.execute {
                    res = trace.fork_and_execute(self);
                    if res != 0 {
                        let res2 = trace.fork_and_execute(self);
                        if res2 == 0 {
                            self.spurious += 1;
                            res = 0;
                        }
                    }
                    if res != 0 {
                        if !self.donot.shrink_atall {
                            self.failed_traces += 1;
                            trace.shrink(self, res);
                        } else {
                            self.failed_traces += 1;
                        }
                    } else {
                        self.ok_traces += 1;
                    }
                }
                if !self.quiet {
                    self.prefix();
                    eprint!("output:     ");
                }
                trace.write_path(self, &out, res)?;
                if !self.quiet {
                    let shown = if out == "-" { "<stdout>".to_string() } else { out.clone() };
                    eprint!("{:<44}", shown);
                    eprint!(" ");
                    self.summarize(&trace, false);
                    eprintln!();
                }
            } else {
                self.executed_traces += 1;
                res = trace.execute(self);
                if res != 0 {
                    self.failed_traces += 1;
                } else {
                    self.ok_traces += 1;
                }
            }
        } else {
            // Random mode.
            let mut random = Random::new();
            if limit < 0 {
                limit = i64::MAX;
            }
            if bug_limit < 0 {
                bug_limit = i64::MAX;
            }
            if let Some(seed_s) = &seed_str {
                let seed = match Mobical::parse_seed(seed_s) {
                    Some(s) => s,
                    None => return Err(format!("invalid seed '{}'", seed_s)),
                };
                random = Random::from_seed(seed);
            }
            if self.quiet {
                eprintln!("seed: {:020}", random.seed());
            } else {
                self.prefix();
                eprintln!("start seed {}", random.seed());
                self.empty_line();
                self.prefix();
                eprint!("count         seed/buggy/reducing/reduced");
                eprint!("calls vars clauses");
                eprintln!();
                self.hline();
            }

            let mut count = 1i64;
            while count <= limit {
                if self.failed_traces >= bug_limit {
                    break;
                }
                if self.interrupted {
                    break;
                }
                self.traces = count;
                if !self.quiet && !self.donot.seeds {
                    self.prefix();
                    eprint!(" {:<15} {:020}", count, random.seed());
                }
                let seed = random.seed();
                let mut trace = Trace::new(count, seed);
                self.generated_traces += 1;
                trace.generate(self, count, seed);
                if !self.quiet && !self.donot.seeds {
                    eprint!("                     ");
                    self.summarize(&trace, false);
                    eprintln!();
                }
                self.running = true;
                res = trace.fork_and_execute(self);
                if res != 0 {
                    let res2 = trace.fork_and_execute(self);
                    if res2 == 0 {
                        self.spurious += 1;
                        res = 0;
                    }
                }
                if res != 0 {
                    self.failed_traces += 1;
                } else {
                    self.ok_traces += 1;
                }
                if res != 0 {
                    if !self.quiet {
                        self.prefix();
                        eprint!(" {:<11} ", count);
                    }
                    match trace.write_prefixed_seed(self, "bug", res) {
                        Ok(p) => {
                            if !self.quiet {
                                eprint!("{}", p);
                            }
                        }
                        Err(e) => return Err(e),
                    }
                    if self.quiet {
                        eprintln!();
                    } else {
                        eprint!("               ");
                        self.summarize(&trace, false);
                        eprintln!();
                    }
                    self.running = false;
                    if !self.donot.shrink_atall {
                        trace.shrink(self, res);
                    }
                    if !self.quiet {
                        self.prefix();
                        eprint!(" {:<11} ", count);
                    }
                    match trace.write_prefixed_seed(self, "red", res) {
                        Ok(p) => {
                            if !self.quiet {
                                eprint!("{}", p);
                            }
                        }
                        Err(e) => return Err(e),
                    }
                    if self.quiet {
                        eprintln!();
                    } else {
                        eprint!("               ");
                        self.summarize(&trace, true);
                        eprintln!();
                    }
                }
                random.next();
                count += 1;
            }
            self.traces = count - 1;
        }

        self.print_statistics();
        let _ = res;
        Ok(if self.failed_traces > 0 { 1 } else { 0 })
    }
}

impl Default for Mobical {
    fn default() -> Self {
        Mobical::new()
    }
}

fn strip_program_name(args: Vec<String>) -> Vec<String> {
    if args.len() > 1 {
        let first = &args[0];
        let base = first.rsplit('/').next().unwrap_or(first);
        let looks_like_program = !first.starts_with('-')
            && !Mobical::is_unsigned_str(first)
            && (base == "mobical"
                || base == "mobical.exe"
                || base == "cadical"
                || base == "cadical.exe"
                || base.contains("mobical"));
        if looks_like_program {
            return args[1..].to_vec();
        }
    }
    args
}

fn print_usage() {
    let text = USAGE
        .replacen("%d", &DEFAULT_TIME_LIMIT.to_string(), 1)
        .replacen("%d", &DEFAULT_SPACE_LIMIT.to_string(), 1);
    print!("{}", text);
}

fn file_exists(path: &str) -> bool {
    Path::new(path).is_file()
}

fn file_writable(path: &str) -> bool {
    let p = Path::new(path);
    if let Ok(md) = std::fs::metadata(p) {
        return md.is_file() && !md.permissions().readonly();
    }
    match p.parent() {
        None => true,
        Some(parent) if parent.as_os_str().is_empty() => true,
        Some(parent) => std::fs::metadata(parent).map(|m| m.is_dir()).unwrap_or(false),
    }
}

/// Entry point mirroring the C++ `main`: `mobical [options] [mode]`.
/// Accepts the argument vector with or without a leading program name.
pub fn mobical_main(args: Vec<String>) -> i32 {
    let mut mobical = Mobical::new();
    mobical.main(args)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn quiet_mobical() -> Mobical {
        let mut m = Mobical::new();
        m.quiet = true;
        m.summary = 0;
        m
    }

    #[test]
    fn test_replay_reg_traces_model_check() {
        // Regression test: these mobical regression traces used to
        // fail the model check (a SAT solve whose model falsified a
        // tracked clause).  Root causes were a watch-list truncation
        // bug in 'propagate' on conflict breaks (reg0048) and
        // missing extension-stack pushes for clauses weakened by
        // elimination/decomposition/sweeping/blocking (the others);
        // see 'test_propagate_conflict_keeps_remaining_watches' and
        // 'test_elim_extension_assigns_eliminated_variable' in
        // 'solver.rs'.
        for name in ["reg0048", "reg0052", "reg0056", "reg0058", "reg0060"] {
            // Locate the trace file: 'scripts/test-rust.sh' runs the
            // tests in a temporary copy of the crate (with
            // 'CADICAL_ROOT' pointing at this repository), while a
            // plain 'cargo test' runs in the repository root.
            let mut candidates: Vec<std::path::PathBuf> = Vec::new();
            if let Ok(root) = std::env::var("CADICAL_ROOT") {
                candidates.push(std::path::PathBuf::from(root).join(format!("test/trace/{}.trace", name)));
            }
            candidates.push(std::path::PathBuf::from(format!("test/trace/{}.trace", name)));
            if let Ok(exe) = std::env::current_exe() {
                let mut dir = exe.parent().map(|p| p.to_path_buf());
                for _ in 0..6 {
                    match dir {
                        Some(ref d) => {
                            candidates.push(d.join(format!("test/trace/{}.trace", name)));
                            dir = d.parent().map(|p| p.to_path_buf());
                        }
                        None => break,
                    }
                }
            }
            let path = candidates
                .iter()
                .find(|p| p.is_file())
                .unwrap_or_else(|| panic!("trace file for {} not found in {:?}", name, candidates));
            let text = std::fs::read_to_string(path)
                .unwrap_or_else(|e| panic!("reading {}: {}", path.display(), e));
            let mut mob = quiet_mobical();
            let mut trace = parse_trace_str(&text, &mut mob)
                .unwrap_or_else(|e| panic!("parsing {}.trace: {}", name, e));
            mob.executed_traces += 1;
            let code = trace.execute(&mut mob);
            assert_eq!(code, 0, "{} failed: {:?}", name, mob.failure_message);
        }
    }

    #[test]
    fn test_unsigned_and_seed() {
        assert!(Mobical::is_unsigned_str("123"));
        assert!(Mobical::is_unsigned_str("0"));
        assert!(!Mobical::is_unsigned_str(""));
        assert!(!Mobical::is_unsigned_str("-1"));
        assert!(!Mobical::is_unsigned_str("12a"));
        assert_eq!(Mobical::parse_seed("42"), Some(42));
        assert_eq!(Mobical::parse_seed("18446744073709551615"), Some(u64::MAX));
        assert_eq!(Mobical::parse_seed("18446744073709551616"), None);
        assert_eq!(Mobical::parse_seed("x"), None);
    }

    #[test]
    fn test_mopts_parse_long_option() {
        let mut name = String::new();
        let mut val = 0;
        assert!(Mopts::parse_long_option("elim=0", &mut name, &mut val));
        assert_eq!((name.as_str(), val), ("elim", 0));
        assert!(Mopts::parse_long_option("no-elim", &mut name, &mut val));
        assert_eq!((name.as_str(), val), ("elim", 0));
        assert!(Mopts::parse_long_option("elim", &mut name, &mut val));
        assert_eq!(val, 1);
        assert!(!Mopts::parse_long_option("--elim", &mut name, &mut val));
        assert!(!Mopts::parse_long_option("nosuchoption", &mut name, &mut val));
    }

    #[test]
    fn test_call_classification() {
        // spot-check the ALL_CALL_TYPE_CASES table
        let add = Call::add_lit(1);
        assert!(add.lit_type() && add.clausal_type() && add.before_type() && add.extendmap_type());
        assert!(!add.basic_type() && !add.process_type());
        let solve = Call::solve_res(0);
        assert!(solve.process_type() && solve.basic_type());
        assert!(!solve.before_type() && !solve.after_type());
        let val = Call::val_call(1, 0);
        assert!(val.after_type() && val.lit_type() && !val.before_type());
        let set = Call::set("elim", 0);
        assert!(set.config_type() && !set.always_type());
        let always = Call::new(CallType::Vars);
        assert!(always.always_type() && always.before_type() && always.after_type());
    }

    #[test]
    fn test_extend_map() {
        let mut solver = Solver::new();
        let mut map = ExtendMap::new();
        assert_eq!(map.map_arg(&mut solver, 0, true), 0);
        assert_eq!(map.map_arg(&mut solver, 3, true), solver.vars());
        let first = map.map[3];
        assert_eq!(map.map_arg(&mut solver, -3, true), -first);
        // already mapped stays stable
        assert_eq!(map.map_arg(&mut solver, 3, true), first);
        map.extend_map_by(&mut solver, 2);
        assert!(map.map.len() >= 3);
    }

    #[test]
    fn test_parse_dimacs_and_check_model() {
        let f = parse_dimacs("c comment\np cnf 2 2\n1 2 0\n-1 0\n").unwrap();
        assert_eq!(f.nvars, 2);
        assert_eq!(f.clauses, vec![vec![1, 2], vec![-1]]);
        assert!(model_satisfies(&f.clauses, &[false, false, true]));
        assert_eq!(check_model(&f.clauses, &[false, true, true]), Some(1));
        // no header, clause spanning lines
        let f2 = parse_dimacs("1\n2 0\n-1 0\n").unwrap();
        assert_eq!(f2.clauses, vec![vec![1, 2], vec![-1]]);
        // errors
        assert!(parse_dimacs("p cnf 1 1\n5 0\n").is_err());
        assert!(parse_dimacs("p cnf 2 2\n1 0\n").is_err());
        assert!(parse_dimacs("1 2\n").is_err());
    }

    #[test]
    fn test_shrink_model_and_formula() {
        let clauses = vec![vec![1, 2], vec![-1, 2]];
        // model {1,2}=true shrinks to {2} only (1=false, 2=true)
        let shrunk = shrink_model(&clauses, &[false, true, true]);
        assert_eq!(shrunk, vec![-1, 2]);
        assert!(model_satisfies(&clauses, &{
            let mut a = vec![false, false, false];
            for l in &shrunk {
                a[l.unsigned_abs() as usize] = *l > 0;
            }
            a
        }));
        // formula shrinking keeps an unsatisfiable core
        let core = vec![vec![1], vec![-1], vec![1, 2], vec![-2, 3]];
        let mut pred = |cs: &[Vec<i32>]| solve_with_assumptions(cs, &[]).0 == 20;
        let min = shrink_formula(&core, &mut pred);
        assert_eq!(min, vec![vec![1], vec![-1]]);
    }

    #[test]
    fn test_solve_with_assumptions() {
        let clauses = vec![vec![1, 2], vec![-1, 2], vec![1, -2]];
        // assume 1: satisfied by 1=true, 2=true
        let (res, model) = solve_with_assumptions(&clauses, &[1]);
        assert_eq!(res, 10);
        let mut a = vec![false; 3];
        for l in &model {
            a[l.unsigned_abs() as usize] = *l > 0;
        }
        assert!(model_satisfies(&clauses, &a));
        assert!(a[1]);
        // assume -1 on [(1 2) (-1 2)]: forces 2=true, 1=false works
        let clauses_b = vec![vec![1, 2], vec![-1, 2]];
        let (res, model) = solve_with_assumptions(&clauses_b, &[-1]);
        assert_eq!(res, 10);
        let mut a = vec![false; 3];
        for l in &model {
            a[l.unsigned_abs() as usize] = *l > 0;
        }
        assert!(model_satisfies(&clauses_b, &a));
        assert!(!a[1] && a[2]);
        // contradictory unit + assumption is unsat
        let (res, _) = solve_with_assumptions(&[vec![-1], vec![1, 2]], &[1]);
        assert_eq!(res, 20);
    }

    #[test]
    fn test_parse_trace_roundtrip_and_execute() {
        let text = "\
# seed: 7
0 init
1 set check 1
2 add 1
3 add 2
4 add 0
5 add -1
6 add 2
7 add 0
8 add -1
9 add -2
10 add 0
11 solve 10
12 val 2 0
13 reset
";
        let mut mob = quiet_mobical();
        let mut trace = parse_trace_str(text, &mut mob).unwrap();
        assert_eq!(trace.size(), 14);
        assert_eq!(trace.vars(), 2);
        assert_eq!(trace.clauses(), 3);
        // print + reparse (val result of executed trace is +/-lit, so
        // roundtrip the unexecuted lines, which use 0/1 results)
        let printed = trace.to_text(0, false);
        assert!(printed.contains("0 init"));
        assert!(printed.contains("10 add 0"));
        let mut mob2 = quiet_mobical();
        let trace2 = parse_trace_str(&printed, &mut mob2).unwrap();
        assert_eq!(trace2.size(), trace.size());

        mob.executed_traces += 1;
        let code = trace.execute(&mut mob);
        assert_eq!(code, 0, "failure: {:?}", mob.failure_message);
        let solve = trace.calls.iter().find(|c| c.typ == CallType::Solve).unwrap();
        assert_eq!(solve.res, 10);
        let val = trace.calls.iter().find(|c| c.typ == CallType::Val).unwrap();
        assert_eq!(val.res, 2); // var 2 is true in the only model
    }

    #[test]
    fn test_parse_trace_errors_and_enforce() {
        let mut mob = quiet_mobical();
        assert!(parse_trace_str("0 init\n1 add\n", &mut mob).is_err());
        assert!(parse_trace_str("0 init\n1 set nosuchoption 1\n", &mut mob).is_err() == false); // warning only
        let mut mob = quiet_mobical();
        mob.force.contracts = true;
        assert!(parse_trace_str("0 init\n1 set nosuchoption 1\n", &mut mob).is_err());
        // implicitly adding 'init'
        let mut mob = quiet_mobical();
        let trace = parse_trace_str("0 add 1\n1 add 0\n2 solve 10\n", &mut mob).unwrap();
        assert_eq!(trace.calls[0].typ, CallType::Init);
    }

    #[test]
    fn test_execute_assumptions_and_failed() {
        let text = "\
0 init
1 add 1
2 add 2
3 add 0
4 add -1
5 add 2
6 add 0
7 add -1
8 add -2
9 add 0
10 assume 1
11 solve 20
12 failed 1 0
13 failed 2 0
14 reset_assumptions
15 assume -1
16 solve 10
17 reset
";
        let mut mob = quiet_mobical();
        let mut trace = parse_trace_str(text, &mut mob).unwrap();
        mob.executed_traces += 1;
        assert_eq!(trace.execute(&mut mob), 0, "{:?}", mob.failure_message);
        let failed: Vec<i64> = trace
            .calls
            .iter()
            .filter(|c| c.typ == CallType::Failed)
            .map(|c| c.res)
            .collect();
        assert_eq!(failed, vec![1, 0]);
    }

    #[test]
    fn test_generate_deterministic_and_executes() {
        let mut mob = quiet_mobical();
        conclude_generate_options_off(&mut mob);
        mob.force.size = Size::Tiny;
        mob.force.phases = 1;
        let mut t1 = Trace::new(0, 42);
        t1.generate(&mob, 0, 42);
        let mut t2 = Trace::new(0, 42);
        t2.generate(&mob, 0, 42);
        assert_eq!(t1.calls.len(), t2.calls.len());
        for (a, b) in t1.calls.iter().zip(t2.calls.iter()) {
            assert_eq!(a.to_line(false), b.to_line(false));
        }
        assert_eq!(t1.calls.first().unwrap().typ, CallType::Init);
        assert_eq!(t1.calls.last().unwrap().typ, CallType::Reset);
        // different seed (almost surely) differs
        let mut t3 = Trace::new(0, 43);
        t3.generate(&mob, 0, 43);
        assert_ne!(
            t1.calls.iter().map(|c| c.to_line(false)).collect::<Vec<_>>(),
            t3.calls.iter().map(|c| c.to_line(false)).collect::<Vec<_>>()
        );
        // executes without failure
        let code = t1.fork_and_execute(&mut mob);
        assert_eq!(code, 0, "generated trace failed: {:?}", mob.failure_message);
    }

    fn conclude_generate_options_off(mob: &mut Mobical) {
        mob.tracegen.generate_options = 0;
        mob.tracegen.generate_walk_off();
    }

    #[test]
    fn test_shrink_failing_trace() {
        // With '--do-not-catch', a 'val' before any 'solve' is a
        // contract violation and fails; unrelated clauses must be
        // shrinkable away while the failing call is retained.
        let text = "\
0 init
1 add 1
2 add 0
3 add 2
4 add -3
5 add 0
6 add 3
7 add 0
8 val 1 0
";
        let mut mob = quiet_mobical();
        mob.donot.catching = true;
        // keep the test fast/deterministic: skip the add-all-options,
        // disable and reduce passes (covered by the other shrinkers)
        mob.donot.add = true;
        mob.donot.disable = true;
        mob.donot.reduce = true;
        let mut trace = parse_trace_str(text, &mut mob).unwrap();
        let expected = trace.fork_and_execute(&mut mob);
        assert_eq!(expected, 1, "precondition: trace must fail, got ok");
        let before = trace.size();
        trace.shrink(&mut mob, expected);
        assert!(trace.size() < before, "expected shrinking, {} -> {}", before, trace.size());
        assert_eq!(trace.fork_and_execute(&mut mob), expected);
        assert!(trace.calls.iter().any(|c| c.typ == CallType::Val));
        assert_eq!(trace.calls.first().unwrap().typ, CallType::Init);
    }

    #[test]
    fn test_mobical_main_help_and_seed_mode() {
        assert_eq!(mobical_main(vec!["--help".to_string()]), 0);
        assert_eq!(mobical_main(vec!["mobical".to_string(), "--version".to_string()]), 0);
        // seed mode with --do-not-fork style quiet run: generate + execute
        let code = mobical_main(vec![
            "mobical".to_string(),
            "-q".to_string(),
            "--tiny".to_string(),
            "--never-generate-options".to_string(),
            "-1".to_string(),
            "42".to_string(),
        ]);
        assert_eq!(code, 0);
        // '--always-generate-*' parsing (zero random traces to run)
        assert_eq!(
            mobical_main(vec![
                "--always-generate-declare-one-more-variable".to_string(),
                "-L0".to_string(),
            ]),
            0
        );
        // invalid option
        assert_eq!(mobical_main(vec!["--nosuchoption".to_string()]), 1);
    }

    #[test]
    fn test_fork_execute_replay_and_shared_stats() {
        // Normal trace replay under fork mode ('--do-not-fork' is
        // off, default limits): child runs it, parent merges the
        // shared-memory counters (including solver statistics).
        let text = "\
0 init
1 set check 1
2 add 1
3 add 2
4 add 0
5 add -1
6 add 2
7 add 0
8 add -1
9 add -2
10 add 0
11 solve 10
12 val 2 0
13 reset
";
        let mut mob = quiet_mobical();
        mob.summary = 1; // enable solver-statistics collection
        let mut trace = parse_trace_str(text, &mut mob).unwrap();
        let code = trace.fork_and_execute(&mut mob);
        assert_eq!(code, 0, "fork replay failed: {:?}", mob.failure_message);
        assert_eq!(mob.executed_traces, 1);
        assert_eq!(mob.solved_count, 1, "shared solved counter not merged");
        assert_eq!(mob.sat_count, 1);
        assert!(
            mob.call_executed[CallType::Solve.index()] >= 1,
            "shared call counters not merged"
        );
        assert!(
            mob.stats_sum.values().any(|&v| v > 0),
            "no solver statistics merged from child: {:?}",
            mob.stats_sum
        );
        assert_eq!(mob.timeout_count, 0);
        assert_eq!(mob.memout_count, 0);
    }

    #[test]
    fn test_fork_time_limit_kills_hanging_trace() {
        // Pigeonhole PHP(40 holes, 41 pigeons) is far beyond a 1s
        // budget for CDCL search; the forked child must be killed by
        // the --time limit (parent wall clock and/or RLIMIT_CPU),
        // reported as code 2 with '--do-not-ignore-resource-limits'
        // and as code 0 (timeout counter still bumped) without it.
        fn pigeonhole(holes: i32, pigeons: i32) -> Trace {
            let var = |p: i32, h: i32| p * holes + h + 1;
            let mut trace = Trace::new(0, 0);
            trace.calls.push(Call::init());
            for p in 0..pigeons {
                for h in 0..holes {
                    trace.calls.push(Call::add_lit(var(p, h)));
                }
                trace.calls.push(Call::add_lit(0));
            }
            for h in 0..holes {
                for p1 in 0..pigeons {
                    for p2 in (p1 + 1)..pigeons {
                        trace.calls.push(Call::add_lit(-var(p1, h)));
                        trace.calls.push(Call::add_lit(-var(p2, h)));
                        trace.calls.push(Call::add_lit(0));
                    }
                }
            }
            trace.calls.push(Call::solve_res(20));
            trace.calls.push(Call::reset());
            trace
        }

        let trace = pigeonhole(40, 41);
        for (ignore_limits, expected_code) in [(true, 2), (false, 0)] {
            let mut mob = quiet_mobical();
            mob.time_limit = 1;
            mob.space_limit = 0;
            mob.donot.ignore_resource_limits = ignore_limits;
            let t0 = std::time::Instant::now();
            let code = trace.fork_and_execute(&mut mob);
            let elapsed = t0.elapsed();
            assert_eq!(
                code, expected_code,
                "time-limited forked trace: code {} != {} (failure: {:?})",
                code, expected_code, mob.failure_message
            );
            assert!(
                mob.timeout_count >= 1,
                "timeout counter not recorded (memout={}): {:?}",
                mob.memout_count, mob.failure_message
            );
            assert!(
                elapsed < std::time::Duration::from_secs(9),
                "time limit did not bound execution: {:?}",
                elapsed
            );
        }
    }

    #[test]
    fn test_fork_space_limit_reports_memout() {
        // 'resize 4000000' forces large per-variable allocations in
        // the child; with a 1 MiB space limit they must fail and be
        // reported as memout (code 2 when resource limits are not
        // ignored).
        let mut trace = Trace::new(0, 0);
        trace.calls.push(Call::init());
        trace.calls.push(Call::with_arg(CallType::Resize, 4_000_000));
        trace.calls.push(Call::reset());
        let mut mob = quiet_mobical();
        mob.time_limit = 0;
        mob.space_limit = 1;
        mob.donot.ignore_resource_limits = true;
        let t0 = std::time::Instant::now();
        let code = trace.fork_and_execute(&mut mob);
        assert_eq!(
            code, 2,
            "space-limited forked trace: expected memout code 2, got {} ({:?}, timeout={})",
            code, mob.failure_message, mob.timeout_count
        );
        assert!(
            mob.memout_count >= 1,
            "memout counter not recorded: {:?}",
            mob.failure_message
        );
        assert!(
            t0.elapsed() < std::time::Duration::from_secs(9),
            "space-limited trace was not bounded"
        );
    }

    #[test]
    fn test_do_not_fork_stays_in_process() {
        // '--do-not-fork': no child, no limits -- a fast trace runs
        // in-process even with a (would-be-too-small) time limit.
        let text = "\
0 init
1 add 1
2 add 0
3 add -1
4 add 0
5 solve 20
6 reset
";
        let mut mob = quiet_mobical();
        mob.donot.fork = true;
        mob.time_limit = 1;
        mob.space_limit = 1;
        let mut trace = parse_trace_str(text, &mut mob).unwrap();
        assert_eq!(trace.fork_and_execute(&mut mob), 0);
        assert_eq!(mob.timeout_count, 0);
        assert_eq!(mob.memout_count, 0);
    }

    #[test]
    fn test_mobical_mock_propagator_propagates_lemma() {
        // A PROPAGATING mock lemma (-1 2) must propagate 2 under
        // the assumption 1, against the forced phase -2 (control:
        // without the lemma, 2 stays false and 3 satisfies the
        // clause).
        let with_mock = "\
0 init
1 configure plain
2 set lucky 0
3 set walk 0
4 add -1
5 add 2
6 add 3
7 add 0
8 connect
9 observe 1
10 observe 2
11 observe 3
12 lemma -1
13 lemma 2
14 lemma 0 1 0
15 phase -2
16 assume 1
17 solve 10
18 val 2 0
19 disconnect
20 reset
";
        let mut mob = quiet_mobical();
        let mut trace = parse_trace_str(with_mock, &mut mob).unwrap();
        assert_eq!(trace.execute(&mut mob), 0, "mock trace failed: {:?}", mob.failure_message);
        let solve = trace.calls.iter().find(|c| c.typ == CallType::Solve).unwrap();
        assert_eq!(solve.res, 10);
        let val = trace.calls.iter().find(|c| c.typ == CallType::Val).unwrap();
        assert_eq!(val.res, 2, "mock propagation of 2 did not happen");

        // Fork mode: the propagator must be created inside the
        // forked child execution (per-execution state).
        let mut mob = quiet_mobical();
        mob.summary = 1;
        let mut trace = parse_trace_str(with_mock, &mut mob).unwrap();
        assert_eq!(trace.fork_and_execute(&mut mob), 0, "forked mock trace failed: {:?}", mob.failure_message);
        assert_eq!(mob.sat_count, 1);

        let control = "\
0 init
1 configure plain
2 set lucky 0
3 set walk 0
4 add -1
5 add 2
6 add 3
7 add 0
8 phase -2
9 assume 1
10 solve 10
11 val 2 0
12 reset
";
        let mut mob = quiet_mobical();
        let mut trace = parse_trace_str(control, &mut mob).unwrap();
        assert_eq!(trace.execute(&mut mob), 0, "control trace failed: {:?}", mob.failure_message);
        let val = trace.calls.iter().find(|c| c.typ == CallType::Val).unwrap();
        assert_eq!(val.res, -2, "control unexpectedly propagated 2");
    }

    #[test]
    fn test_mobical_mock_propagator_eager_lemma_unsat() {
        // An EAGER mock lemma (-1) is added as an external clause
        // during search and makes the unit clause (1) unsatisfiable.
        let with_mock = "\
0 init
1 configure plain
2 set lucky 0
3 set walk 0
4 add 1
5 add 0
6 connect
7 observe 1
8 lemma -1
9 lemma 0 3 0
10 solve 20
11 disconnect
12 reset
";
        let mut mob = quiet_mobical();
        let mut trace = parse_trace_str(with_mock, &mut mob).unwrap();
        assert_eq!(trace.execute(&mut mob), 0, "mock trace failed: {:?}", mob.failure_message);
        let solve = trace.calls.iter().find(|c| c.typ == CallType::Solve).unwrap();
        assert_eq!(solve.res, 20, "eager mock lemma (-1) was not added");

        let control = "\
0 init
1 configure plain
2 set lucky 0
3 set walk 0
4 add 1
5 add 0
6 connect
7 observe 1
8 solve 10
9 disconnect
10 reset
";
        let mut mob = quiet_mobical();
        let mut trace = parse_trace_str(control, &mut mob).unwrap();
        assert_eq!(trace.execute(&mut mob), 0, "control trace failed: {:?}", mob.failure_message);
        let solve = trace.calls.iter().find(|c| c.typ == CallType::Solve).unwrap();
        assert_eq!(solve.res, 10);
    }

    /// Recording propagator for the replay round-trip test: the
    /// rule "1 true propagates 2" with reason [-1, 2] (as the toy
    /// propagator in 'solver.rs'), logging every callback as a
    /// trace line.
    struct ReplayRecorder {
        events: Rc<RefCell<Vec<String>>>,
        trail: Vec<Vec<i32>>,
        reason_idx: usize,
    }

    impl ReplayRecorder {
        fn value(&self, elit: i32) -> Option<bool> {
            for level in &self.trail {
                for &lit in level {
                    if lit == elit {
                        return Some(true);
                    }
                    if lit == -elit {
                        return Some(false);
                    }
                }
            }
            None
        }
    }

    impl ExternalPropagator for ReplayRecorder {
        fn notify_assignment(&mut self, lits: &[i32]) {
            if lits.len() == 1 {
                self.events.borrow_mut().push(format!("notify_assignment {}", lits[0]));
            } else {
                self.events.borrow_mut().push(format!("notify_assignment_batch {}", lits.len()));
            }
            self.trail.last_mut().unwrap().extend_from_slice(lits);
        }
        fn notify_new_decision_level(&mut self) {
            self.events.borrow_mut().push(format!("notify_new_decision_level {}", self.trail.len()));
            self.trail.push(Vec::new());
        }
        fn notify_backtrack(&mut self, new_level: usize) {
            self.events.borrow_mut().push(format!("notify_backtrack {}", new_level));
            while self.trail.len() > new_level + 1 {
                self.trail.pop();
            }
        }
        fn cb_check_found_model(&mut self, model: &[i32]) -> bool {
            let res = !(model.contains(&1) && !model.contains(&2));
            self.events.borrow_mut().push(format!("cb_check_found_model {}", res as i32));
            res
        }
        fn cb_decide(&mut self) -> i32 {
            self.events.borrow_mut().push("cb_decide 0".to_string());
            0
        }
        fn cb_propagate(&mut self) -> i32 {
            let lit = if self.value(1) == Some(true) && self.value(2) != Some(true) { 2 } else { 0 };
            self.events.borrow_mut().push(format!("cb_propagate {}", lit));
            lit
        }
        fn cb_add_reason_clause_lit(&mut self, propagated_lit: i32) -> i32 {
            let reason = [-1, 2];
            let lit = if self.reason_idx < reason.len() {
                let lit = reason[self.reason_idx];
                self.reason_idx += 1;
                lit
            } else {
                self.reason_idx = 0;
                0
            };
            self.events.borrow_mut().push(format!("cb_add_reason_clause_lit {} {}", propagated_lit, lit));
            lit
        }
        fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
            self.events.borrow_mut().push("cb_has_external_clause 0 0".to_string());
            *is_forgettable = false;
            false
        }
        fn cb_add_external_clause_lit(&mut self) -> i32 {
            self.events.borrow_mut().push("cb_add_external_clause_lit 0".to_string());
            0
        }
    }

    #[test]
    fn test_mobical_replay_propagator_round_trip() {
        // Round-trip: record the interactions of a propagator
        // driving a plain solver run as trace lines, then replay
        // them through 'ReplayPropagator' ('--replay' settings:
        // do-not-mock-propagator, do-not-extend-map, do-not-catch)
        // and require the same result and full consumption of the
        // recorded actions.
        let events = Rc::new(RefCell::new(Vec::new()));
        let mut solver = Solver::new();
        assert!(solver.configure("plain"));
        assert!(solver.set("lucky", 0));
        assert!(solver.set("walk", 0));
        for lit in [-1, 2, 3] {
            solver.add(lit);
        }
        solver.add(0);
        solver.connect_external_propagator(Box::new(ReplayRecorder {
            events: events.clone(),
            trail: vec![Vec::new()],
            reason_idx: 0,
        }));
        solver.add_observed_var(1);
        solver.add_observed_var(2);
        solver.add_observed_var(3);
        solver.phase(-2);
        solver.assume(1);
        assert_eq!(solver.solve(), 10);
        assert_eq!(solver.val(2, true), 2);
        // Disconnecting resets the observed variables, which
        // backtracks and notifies once more; record that too, as
        // an API-traced run would.
        solver.disconnect_external_propagator();
        let recorded = events.borrow().clone();
        assert!(
            recorded.iter().any(|e| e == "cb_propagate 2"),
            "recording has no external propagation: {:?}",
            recorded
        );

        let mut lines: Vec<String> = [
            "init", "configure plain", "set lucky 0", "set walk 0",
            "add -1", "add 2", "add 3", "add 0",
            "connect", "observe 1", "observe 2", "observe 3",
            "phase -2", "assume 1", "solve 10",
        ]
        .iter()
        .map(|s| s.to_string())
        .collect();
        lines.extend(recorded.iter().cloned());
        lines.push("val 2 0".to_string());
        lines.push("disconnect".to_string());
        lines.push("reset".to_string());
        let text = lines
            .iter()
            .enumerate()
            .map(|(i, l)| format!("{} {}", i, l))
            .collect::<Vec<_>>()
            .join("\n")
            + "\n";

        let mut mob = quiet_mobical();
        mob.donot.mock_propagator = true;
        mob.donot.extend_map = true;
        mob.donot.catching = true;
        let mut trace = parse_trace_str(&text, &mut mob).unwrap();
        assert_eq!(trace.execute(&mut mob), 0, "replay trace failed: {:?}\n{}", mob.failure_message, text);
        let solve = trace.calls.iter().find(|c| c.typ == CallType::Solve).unwrap();
        assert_eq!(solve.res, 10);
        let val = trace.calls.iter().find(|c| c.typ == CallType::Val).unwrap();
        assert_eq!(val.res, 2, "replayed propagation of 2 did not happen");
        for c in &trace.calls {
            if matches!(
                c.typ,
                CallType::CbDecide | CallType::CbPropagate | CallType::CbHasClause
                    | CallType::CbAddClause | CallType::CbAddReason | CallType::CbCheckModel
                    | CallType::NotifyAssignment | CallType::NotifyBacktrack | CallType::NotifyLevel
            ) {
                assert!(c.executed, "replay action '{}' not consumed", c.to_line(true));
            }
        }
    }

    #[test]
    fn test_mobical_propagator_nested_force_backtrack_trace() {
        // Regression test for the external-propagator re-entrancy bug
        // found by fuzzing (seed 200000): 'cb_check_found_model' forced
        // a backtrack, and the nested 'notify_backtrack' was dropped
        // because the propagator was taken out of the solver for the
        // duration of the callback.  The mock's level then drifted and
        // the next forced backtrack tripped the level assertion.  C++
        // delivers the notification re-entrantly through its raw
        // propagator pointer; the Rust port queues it and delivers it
        // right after the callback returns.
        let text = "\
# seed: 200000
# status: exited with error or assertion thrown (1 / SIGABRT)
0 init
1 set phase 0
2 connect mock-propagator
3 observe -1
4 lemma 1
5 lemma 0 1 7
6 solve 0
";
        let mut mob = quiet_mobical();
        let mut trace = parse_trace_str(text, &mut mob).unwrap();
        assert_eq!(
            trace.execute(&mut mob),
            0,
            "propagator trace failed: {:?}",
            mob.failure_message
        );
        let solve = trace.calls.iter().find(|c| c.typ == CallType::Solve).unwrap();
        assert_eq!(solve.res, 10, "expected SAT after the forced backtrack");
    }

    #[test]
    fn test_mobical_propagator_external_reason_fuzz_traces() {
        // Regression tests for external-propagator correctness bugs found
        // by fuzzing the propagator mode against the C++ oracle.  Every
        // trace below used to fail and now replays cleanly:
        //
        //  - 200000 / 100009: 'analyze_literal' cached a literal's level
        //    before learning its external reason clause.  Learning can
        //    elevate that literal (or fix it at level 0) through
        //    'handle_external_clause', so the cached level no longer
        //    matched the trail scan in 'analyze' and a decision literal
        //    was eventually used as a UIP (null reason).
        //  - 200014: the same stale-level root cause, surfaced while a
        //    propagator callback forced a backtrack: 'unassign' was
        //    asked to unassign a literal that was already falsified.
        //  - 200021: an external clause simplified by a root-level unit
        //    got an LRAT chain without that unit, because the
        //    'External::add' unit bookkeeping was missing from the port.
        //    The online checker then rejected the derived clause.
        let traces: &[(&str, i64, &str)] = &[
            (
                "200000",
                10,
                r#"# status: exited with error or assertion thrown (1 / SIGABRT)
0 init
1 add -4
2 add -7
3 add 0
4 connect mock-propagator
5 observe -1
6 observe 2
7 observe -3
8 observe -5
9 observe -6
10 observe 7
11 observe 8
12 lemma -8
13 lemma -5
14 lemma 0 1 5
15 lemma -3
16 lemma 7
17 lemma 0 1 4
18 lemma -1
19 lemma -7
20 lemma 0 1 0
21 solve 0"#,
            ),
            (
                "100009",
                10,
                r#"# status: exited with error or assertion thrown (1 / SIGABRT)
0 init
1 add -18
2 add 24
3 add 0
4 add -14
5 add -1
6 add 0
7 add 20
8 add -6
9 add 0
10 add -17
11 add 22
12 add 0
13 add -2
14 add -10
15 add 0
16 add -25
17 add 11
18 add 0
19 add 8
20 add 0
21 add 12
22 add -4
23 add 0
24 declare_var
25 add -28
26 add 8
27 add 0
28 add -3
29 add 14
30 add 0
31 add 24
32 add 20
33 add 0
34 add 28
35 add -11
36 add 0
37 add 1
38 add -20
39 add -28
40 add 0
41 add 22
42 add 0
43 add 11
44 add -4
45 add 0
46 add -11
47 add 17
48 add 0
49 connect mock-propagator
50 observe 4
51 observe 15
52 observe 17
53 observe -24
54 observe -27
55 lemma 15
56 lemma 0 3 0
57 lemma -24
58 lemma -17
59 lemma 0 3 0
60 lemma -27
61 lemma 4
62 lemma 0 1 49
63 solve 0"#,
            ),
            (
                "200014",
                20,
                r#"9 add -2
10 add 10
11 add -3
12 add 0
18 add -1
19 add 7
20 add 5
21 add 0
22 add -7
23 add 10
24 add 2
25 add 0
27 add -8
28 add -1
29 add -5
30 add 0
31 add 4
32 add -7
33 add 9
34 add 0
49 add -9
50 add -1
51 add -5
52 add 0
53 add 4
54 add 2
55 add -3
56 add 0
57 add 8
58 add 3
59 add 7
60 add 0
61 add 2
62 add 3
63 add 6
64 add 0
70 add 3
71 add -1
72 add -2
73 add 0
87 add 10
88 add 9
89 add -3
90 add 0
115 add -4
116 add -9
117 add -3
118 add 0
120 add -1
121 add -10
122 add -4
123 add 0
133 add -6
134 add 1
135 add 3
136 add 0
137 add -10
138 add 7
139 add -5
140 add 0
145 add 1
146 add 3
147 add -2
148 add 0
162 connect mock-propagator
164 observe -5
167 observe 11
656 limit preprocessing 5
2264 add -13
2265 add -12
2266 add 14
2267 add 16
2268 add -10
2269 add -11
2270 add 0
2660 add -11
2661 add 17
2662 add 15
2663 add 14
2664 add -12
2665 add 13
2666 add 0
2888 add 19
2889 add -16
2890 add -13
2956 add -16
2957 add 17
2958 add 0
3122 add 14
3123 add 15
3124 add -19
3125 add -16
3126 add -13
3127 add -12
3128 add 0
3449 observe -12
3452 observe -17
3456 observe 29
3540 lemma 11
3543 lemma 0 3 3
3621 lemma 12
3622 lemma 0 1 2
3945 lemma -17
3947 lemma 5
3948 lemma 0 1 7
4085 lemma 29
4088 lemma 0 3 4
4217 assume -14
4218 assume 1
4219 assume 6
4220 assume 21
4221 assume 20
4222 assume -15
4223 assume 2
4224 assume -13
4230 assume 16
4253 solve 0"#,
            ),
            (
                "200021",
                20,
                r#"2 set check 1
21 set compactint 1
23 set compactmin 1
191 add 4
192 add 0
193 add -2
194 add 3
200 add 0
202 add -2
203 add -3
208 add 0
209 connect mock-propagator
436 lemma 1
437 lemma 0 1 39
438 lemma 2
440 lemma -1
441 lemma 0 2 9
968 solve 0"#,
            ),
        ];
        for &(name, expected, text) in traces {
            let mut mob = quiet_mobical();
            let mut trace = parse_trace_str(text, &mut mob)
                .unwrap_or_else(|e| panic!("parsing fuzz trace {}: {}", name, e));
            let code = trace.execute(&mut mob);
            assert_eq!(
                code, 0,
                "fuzz trace {} failed: {:?}",
                name, mob.failure_message
            );
            let solve = trace.calls.iter().find(|c| c.typ == CallType::Solve).unwrap();
            assert_eq!(solve.res, expected, "unexpected result for fuzz trace {}", name);
        }
    }

    /// Propagator forcing a backtrack from inside
    /// 'cb_check_found_model' and recording the nested
    /// 'notify_backtrack' delivery.
    struct NestedForcePropagator {
        solver: *mut Solver,
        forced: bool,
        pending: bool,
        backtracks: Rc<RefCell<Vec<usize>>>,
    }

    impl ExternalPropagator for NestedForcePropagator {
        fn notify_assignment(&mut self, _lits: &[i32]) {}
        fn notify_new_decision_level(&mut self) {}
        fn notify_backtrack(&mut self, new_level: usize) {
            if self.pending {
                self.pending = false;
                self.backtracks.borrow_mut().push(new_level);
            }
        }
        fn cb_check_found_model(&mut self, _model: &[i32]) -> bool {
            let level = unsafe { (*(*self.solver).internal).level };
            if !self.forced && level > 0 {
                self.forced = true;
                self.pending = true;
                unsafe { (*self.solver).force_backtrack(0) };
            }
            true
        }
        fn cb_has_external_clause(&mut self, is_forgettable: &mut bool) -> bool {
            *is_forgettable = false;
            false
        }
        fn cb_add_external_clause_lit(&mut self) -> i32 {
            0
        }
    }

    #[test]
    fn test_nested_force_backtrack_notified_exactly_once() {
        let backtracks = Rc::new(RefCell::new(Vec::new()));
        let mut solver = Solver::new();
        assert!(solver.configure("plain"));
        let solver_ptr: *mut Solver = &mut solver;
        solver.connect_external_propagator(Box::new(NestedForcePropagator {
            solver: solver_ptr,
            forced: false,
            pending: false,
            backtracks: backtracks.clone(),
        }));
        solver.add(1);
        solver.add(2);
        solver.add(0);
        solver.add(-1);
        solver.add(2);
        solver.add(0);
        assert_eq!(solver.solve(), 10);
        assert_eq!(
            &*backtracks.borrow(),
            &[0usize],
            "nested notify_backtrack must reach the propagator exactly once"
        );
    }

    fn temp_path(tag: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("mobical-test-{}-{}", std::process::id(), tag))
    }

    #[test]
    fn test_api_trace_records_calls() {
        // '--trace' recording: the solver writes the upstream
        // 'TRACE' lines (init on trace enable, reset on solver
        // destruction, external literals after mapping), including
        // the 'declare_var' calls the extend-map's 'map_arg' makes
        // when it declares a new variable, as upstream.
        let text = "\
0 init
1 set check 1
2 add 1
3 add 0
4 add -1
5 add 2
6 add 0
7 solve 10
8 val 1 1
9 dump
10 stats
11 reset
";
        let path = temp_path("api-trace.trace");
        let _ = std::fs::remove_file(&path);
        let mut mob = quiet_mobical();
        mob.trace_file = Some(std::fs::File::create(&path).unwrap());
        let mut trace = parse_trace_str(text, &mut mob).unwrap();
        assert_eq!(trace.execute(&mut mob), 0, "traced execution failed: {:?}", mob.failure_message);
        mob.trace_file = None;
        let traced = std::fs::read_to_string(&path).unwrap();
        let _ = std::fs::remove_file(&path);
        let lines: Vec<&str> = traced.lines().collect();
        assert_eq!(
            lines,
            ["init", "set check 1", "declare_var", "add 1", "add 0", "add -1", "declare_var", "add 2", "add 0", "solve", "val 1 1", "dump", "stats", "reset"]
        );
        // The traced file replays through the mobical reader.
        let mut mob2 = quiet_mobical();
        let mut trace2 = parse_trace_str(&traced, &mut mob2).unwrap();
        assert_eq!(trace2.execute(&mut mob2), 0, "replaying API trace failed: {:?}", mob2.failure_message);
    }

    #[test]
    fn test_api_trace_main_mode() {
        // '--trace <input> <output>': output is the API trace of
        // the executed input trace, not a numbered mobical copy.
        let input = temp_path("api-trace-input.trace");
        let output = temp_path("api-trace-output.trace");
        std::fs::write(&input, "0 init\n1 add 1\n2 add 0\n3 solve 10\n4 reset\n").unwrap();
        let mut mob = Mobical::new();
        let code = mob.main(vec![
            "-q".to_string(),
            "--trace".to_string(),
            input.to_str().unwrap().to_string(),
            output.to_str().unwrap().to_string(),
        ]);
        assert_eq!(code, 0);
        assert!(mob.trace_file.is_none());
        let traced = std::fs::read_to_string(&output).unwrap();
        let _ = std::fs::remove_file(&input);
        let _ = std::fs::remove_file(&output);
        assert!(traced.starts_with("init\n"), "no init line: {:?}", traced);
        assert!(traced.contains("\nadd 1\n"), "no add line: {:?}", traced);
        assert!(traced.contains("\nsolve\n"), "no solve line: {:?}", traced);
        assert!(traced.ends_with("reset\n"), "no reset line: {:?}", traced);
        assert!(!traced.contains("# status"), "looks like a mobical copy: {:?}", traced);
    }

    #[test]
    fn test_dump_traverse_proof_and_extension_execute() {
        // dump / traverse_* / write_extension / trace_proof /
        // flush / close execute against the solver (upstream
        // Mock iterators discard; the files are really written).
        let proof = temp_path("proof.drat");
        let ext = temp_path("extension.txt");
        let _ = std::fs::remove_file(&proof);
        let _ = std::fs::remove_file(&ext);
        let text = format!(
            "\
0 init
1 trace_proof {}
2 add 1
3 add 2
4 add 0
5 add 1
6 add -2
7 add 0
8 add -1
9 add 2
10 add 0
11 add -1
12 add -2
13 add 0
14 solve 20
15 dump
16 traverse_clauses
17 traverse_constraint
18 traverse_witnesses_backward
19 traverse_witnesses_forward
20 write_extension {}
21 flush_proof_trace
22 close_proof_trace
23 reset
",
            proof.display(),
            ext.display()
        );
        let mut mob = quiet_mobical();
        let mut trace = parse_trace_str(&text, &mut mob).unwrap();
        assert_eq!(trace.execute(&mut mob), 0, "execution failed: {:?}", mob.failure_message);
        assert!(proof.is_file(), "proof file not created");
        assert!(ext.is_file(), "extension file not created");
        let _ = std::fs::remove_file(&proof);
        let _ = std::fs::remove_file(&ext);
    }

    #[test]
    fn test_mobical_memory_env_and_generation() {
        assert!(!parse_fuzz_env(None));
        assert!(parse_fuzz_env(Some("1")));
        assert!(parse_fuzz_env(Some("yes")));
        assert!(!parse_fuzz_env(Some("")));
        assert!(!parse_fuzz_env(Some("0")));
        assert!(!parse_fuzz_env(Some("false")));
        assert_eq!(parse_api_trace_env(Some("a"), Some("b")), Some("a".to_string()));
        assert_eq!(parse_api_trace_env(None, Some("b")), Some("b".to_string()));
        assert_eq!(parse_api_trace_env(None, None), None);

        // Generation is gated by the fuzzing switches.
        let mut mob = quiet_mobical();
        mob.bad_alloc = true;
        mob.leak_alloc = true;
        mob.terminator = true;
        let (mut found_max, mut found_term) = (false, false);
        for seed in 0..64u64 {
            let mut t = Trace::new(0, seed);
            t.generate(&mob, 0, seed);
            if t.calls.iter().any(|c| c.typ == CallType::MaxAlloc) {
                found_max = true;
            }
            if t.calls.iter().any(|c| c.typ == CallType::Terminate) {
                found_term = true;
            }
            if found_max && found_term {
                break;
            }
        }
        assert!(found_max, "no max_alloc generated in 64 seeds");
        assert!(found_term, "no terminate generated in 64 seeds");

        let mut mob2 = quiet_mobical();
        mob2.bad_alloc = false;
        mob2.leak_alloc = false;
        mob2.terminator = false;
        for seed in 0..16u64 {
            let mut t = Trace::new(0, seed);
            t.generate(&mob2, 0, seed);
            assert!(
                !t.calls.iter().any(|c| matches!(
                    c.typ,
                    CallType::MaxAlloc | CallType::LeakAlloc | CallType::Terminate
                )),
                "fuzzing call generated while disabled (seed {})",
                seed
            );
        }

        // Reader gating with the upstream messages.
        let mut mob3 = quiet_mobical();
        mob3.bad_alloc = false;
        let err = parse_trace_str("0 max_alloc 5\n1 init\n2 reset\n", &mut mob3).unwrap_err();
        assert!(err.contains("'max_alloc'"), "unexpected error: {}", err);
        mob3.bad_alloc = true;
        assert!(parse_trace_str("0 max_alloc 5\n1 init\n2 reset\n", &mut mob3).is_ok());
    }

    #[test]
    fn test_mobical_memory_bad_alloc_and_terminate_execute() {
        // A 1-byte budget fails on the first tracked allocation:
        // 'oom' is counted, later calls except 'reset' are ignored.
        let mut trace = Trace::new(0, 0);
        let mut max = Call::new(CallType::MaxAlloc);
        max.val = 1;
        trace.calls.push(max);
        trace.calls.push(Call::init());
        trace.calls.push(Call::add_lit(1));
        trace.calls.push(Call::add_lit(0));
        trace.calls.push(Call::add_lit(-1));
        trace.calls.push(Call::add_lit(0));
        trace.calls.push(Call::solve_res(20));
        trace.calls.push(Call::reset());
        let mut mob = quiet_mobical();
        mob.bad_alloc = true;
        assert_eq!(trace.execute(&mut mob), 0, "bad-alloc trace failed: {:?}", mob.failure_message);
        assert!(mob.oom_count >= 1, "oom not counted");
        assert!(mob.bad_alloc_call_index >= 1, "bad alloc call not recorded");
        let solve = trace.calls.iter().find(|c| c.typ == CallType::Solve).unwrap();
        assert!(!solve.executed, "solve after bad alloc must be ignored");
        let reset = trace.calls.iter().find(|c| c.typ == CallType::Reset).unwrap();
        assert!(reset.executed, "reset after bad alloc must run");

        // leak_alloc: tracked allocations are freed by reset, so
        // the subset reports no leak (no false positives).
        let mut trace2 = Trace::new(0, 0);
        trace2.calls.push(Call::new(CallType::LeakAlloc));
        trace2.calls.push(Call::init());
        trace2.calls.push(Call::add_lit(1));
        trace2.calls.push(Call::add_lit(0));
        trace2.calls.push(Call::solve_res(10));
        trace2.calls.push(Call::reset());
        let mut mob2 = quiet_mobical();
        mob2.leak_alloc = true;
        assert_eq!(trace2.execute(&mut mob2), 0, "leak trace failed: {:?}", mob2.failure_message);
        assert_eq!(mob2.leak_alloc_call_index, 0);
        assert_eq!(mob2.oom_count, 0);

        // The terminator callback itself: decrement to zero, fire
        // once, then stay quiet (upstream 'Trace::terminate').
        let cell = Rc::new(RefCell::new(TerminatorCell {
            enabled: true,
            remaining: 2,
            call_index: 7,
            fired: false,
            stack: None,
        }));
        let mut term = MobicalTerminator { cell: cell.clone(), shared_addr: 0 };
        assert!(!term.terminate());
        assert!(term.terminate());
        assert!(!term.terminate());
        assert!(cell.borrow().fired);
        assert_eq!(cell.borrow().call_index, 7);

        // A 'terminate' call in a trace executes (the solver may
        // or may not poll it before finishing this tiny formula).
        let mut trace3 = Trace::new(0, 0);
        let mut term_call = Call::new(CallType::Terminate);
        term_call.val = 1;
        trace3.calls.push(term_call);
        trace3.calls.push(Call::init());
        trace3.calls.push(Call::add_lit(1));
        trace3.calls.push(Call::add_lit(0));
        trace3.calls.push(Call::solve_res(10));
        trace3.calls.push(Call::reset());
        let mut mob3 = quiet_mobical();
        mob3.terminator = true;
        assert_eq!(trace3.execute(&mut mob3), 0, "terminate trace failed: {:?}", mob3.failure_message);
    }

    #[test]
    fn test_shared_stats_full_table() {
        assert_eq!(STAT_NAMES.len(), 342);
        assert!(STAT_NAMES.contains(&"conflicts"));
        assert!(STAT_NAMES.contains(&"walk"));
        assert!(STAT_NAMES.contains(&"clauses_now_total"));
        assert!(!STAT_NAMES.iter().any(|n| n.starts_with("api_")));

        // In-process: every full-name sum key is present.
        let mut solver = Solver::new();
        solver.add(1);
        solver.add(0);
        assert_eq!(solver.solve(), 10);
        let mut mob = quiet_mobical();
        mob.add_statistics(&solver);
        assert!(mob.stats_sum.contains_key("walk"), "full table not summed: {:?}", mob.stats_sum.keys().take(5).collect::<Vec<_>>());
        assert!(mob.stats_sum.get("vars").copied().unwrap_or(0) >= 1);
        // Legacy aliases are derived from the full sums.
        assert_eq!(mob.stats_sum["redundant"], mob.stats_sum["clauses_now_red"]);
        assert_eq!(
            mob.stats_sum["ticks"],
            mob.stats_sum["ticks_search_unstable"] + mob.stats_sum["ticks_search_stable"]
        );
        assert_eq!(
            mob.stats_sum["eliminated"],
            mob.stats_sum["vars_all_elim"] + mob.stats_sum["vars_all_elim_fast"]
        );

        // Fork mode: full-field sums are merged from the child.
        // Pigeonhole (5 pigeons, 4 holes) with lucky phases disabled
        // so the child actually makes CDCL decisions worth merging.
        let mut lines: Vec<String> = vec!["init".to_string(), "set lucky 0".to_string()];
        let var = |p: i32, h: i32| p * 4 + h + 1;
        for p in 0..5 {
            for h in 0..4 {
                lines.push(format!("add {}", var(p, h)));
            }
            lines.push("add 0".to_string());
        }
        for h in 0..4 {
            for p in 0..5 {
                for q in (p + 1)..5 {
                    lines.push(format!("add {}", -var(p, h)));
                    lines.push(format!("add {}", -var(q, h)));
                    lines.push("add 0".to_string());
                }
            }
        }
        lines.push("solve 20".to_string());
        lines.push("reset".to_string());
        let text: Vec<String> = lines.iter().enumerate().map(|(i, l)| format!("{} {}", i, l)).collect();
        let text = text.join("\n");
        let mut mob2 = quiet_mobical();
        mob2.summary = 1;
        let mut trace = parse_trace_str(&text, &mut mob2).unwrap();
        assert_eq!(trace.fork_and_execute(&mut mob2), 0, "fork failed: {:?}", mob2.failure_message);
        assert!(mob2.stats_sum.get("decisions").copied().unwrap_or(0) > 0, "decisions not merged from child");
        assert!(mob2.stats_sum.contains_key("searches"), "searches missing after fork merge");
        assert_eq!(mob2.stats_sum["clauses"], mob2.stats_sum["clauses_now_total"]);
    }

    #[test]
    fn test_signal_handler_interrupted() {
        // Random mode: the handler records the signal without
        // re-raising; the executor then stops at the next call.
        let mut mob = quiet_mobical();
        mob.mode_bits = Mode::Random as i32;
        mob.shrinking = false;
        mob.catch_signal(2);
        assert!(mob.interrupted);
        assert_eq!(Signal::received(), 2);
        assert!(Signal::interrupted());
        Signal::reset();
        assert!(!Signal::interrupted());

        Signal::set_received(15);
        let mut trace = Trace::new(0, 0);
        trace.calls.push(Call::init());
        trace.calls.push(Call::add_lit(1));
        let mut mob2 = quiet_mobical();
        assert_eq!(trace.execute(&mut mob2), 0);
        assert!(mob2.interrupted, "executor did not sync the signal state");
        assert_eq!(mob2.call_executed[CallType::Init.index()], 0, "calls ran after signal");
        Signal::reset();
    }

    #[test]
    fn test_mode_valid() {
        let mut m = Mobical::new();
        m.mode_bits = Mode::Random as i32;
        assert!(m.check_mode_valid());
        m.mode_bits = (Mode::Seed as i32) | (Mode::Output as i32);
        assert!(m.check_mode_valid());
        m.mode_bits = (Mode::Random as i32) | (Mode::Seed as i32);
        assert!(!m.check_mode_valid());
        m.mode_bits = 0;
        assert!(!m.check_mode_valid());
    }

    #[test]
    fn test_solver_statistic_field_value_parity() {
        // The macro table and STAT_NAMES agree element-for-element
        // (342 entries), and every table identifier is a real
        // Statistics field (compile-time checked by the macro).
        assert_eq!(STAT_FIELD_IDENTS, STAT_NAMES);
        let mut solver = Solver::new();
        unsafe {
            let internal = &mut *solver.internal;
            internal.stats.backbone_phases = 11;
            internal.stats.conflicts = 22;
            internal.stats.decisions = 33;
            internal.stats.weakened_lengths = 44;
        }
        // Spot checks at the boundaries of the table.
        assert_eq!(solver_statistic_field_value(&solver, "backbone_phases"), 11);
        assert_eq!(solver_statistic_field_value(&solver, "weakened_lengths"), 44);
        // Parity with `Solver::get_statistic_value` for the two
        // legacy names that map identically to a single field
        // (the other legacy aliases are sums/other fields there,
        // so they intentionally do not compare equal here).
        assert_eq!(solver_statistic_field_value(&solver, "conflicts"), 22);
        assert_eq!(solver_statistic_field_value(&solver, "decisions"), 33);
        assert_eq!(
            solver_statistic_field_value(&solver, "conflicts"),
            solver.get_statistic_value("conflicts")
        );
        assert_eq!(
            solver_statistic_field_value(&solver, "decisions"),
            solver.get_statistic_value("decisions")
        );
        // Every STAT_NAMES entry resolves without panicking, and
        // unknown names yield 0.
        for name in STAT_NAMES {
            let _ = solver_statistic_field_value(&solver, name);
        }
        assert_eq!(solver_statistic_field_value(&solver, "nosuchstat"), 0);
    }
}

impl TraceGen {
    fn generate_walk_off(&mut self) {
        // helper for tests: keep generated traces small/fast by also
        // disabling propagator generation
        self.generate_propagator = 0;
    }

}
