# Rust Port Progress

## Status
- Goal: rewrite CaDiCaL (C++) in Rust.
- Strategy: port modules incrementally; track here.
- Build: Cargo crate at repo root; original C++ kept in `legacy/src`.

## Modules
- [ ] utils (util, range, radix, random, message, terminal, file, format, logging, resources, profile, limit, signal, options, flags, stats, averages, ema)
- [ ] data structures (clause, watch, bins, var, level, arena, phases, score, heap, queue)
- [ ] core (internal, solver, external, checker, proof, tracer*)
- [ ] search (propagate, decide, analyze, backtrack, minimize, shrink, etc.)
- [ ] preprocess (elim, subsume, vivify, probe, etc.)
- [ ] apps (cadical CLI, mobical, ipasir/ccadical)
- [ ] tests

## Notes
- Use `unsafe`/raw pointers where needed to mirror C++.
- Track compile errors per module.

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
- [x] backtrack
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
