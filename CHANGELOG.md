# Changelog

All notable changes to **MoonSMT** will be documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.1.0] - 2026-11-25

### Added
- **`src/arith`**: Arbitrary-precision `BigInt` helpers, normalized `Rational`, infinitesimal `DeltaRational (r + k·ε)`, sparse `LinearExpr` with integer GCD divisibility checks, and exact rational `Interval` arithmetic with integer tightening.
- **`src/ast`**: Multi-sorted SMT-LIB 2.6 `Sort` & `Expr` AST, hash-consed `TermArena` DAG sharing, multi-theory algebraic/BV/array constant folding simplifier, `Value`, `FuncInterp`, and `Model`.
- **`src/smtlib`**: Span-tracking SMT-LIB 2.6 lexer, S-expression parser, stateful sort/type elaborator (`let`, `define-fun`, `push`/`pop`, indexed BV ops, `:named` annotations), and canonical round-trip pretty printer.
- **`src/sat`**: Industrial CDCL SAT core featuring Two-Watched Literals (2WL), VSIDS binary heap with geometric decay, 1-UIP conflict analysis with recursive self-subsuming clause minimization, LBD glue tracking, phase saving, Luby restarts, scoped `push`/`pop`, assumption UNSAT core extraction, and standard DIMACS `.cnf` parser/serializer/solver.
- **`src/clausify`**: Polarity-aware Tseitin CNF encoder, non-boolean `ite`/`abs`/`div`/`mod` lifting, and bidirectional theory atom registry.
- **`src/euf`**: Proof-producing Nieuwenhuis–Oliveras Congruence Closure with explicit proof forest, minimal conflict explanation, and finite function model synthesis.
- **`src/lra`**: Dutertre–de Moura General Dual Simplex with exact rationals, strict inequalities via `DeltaRational`, Bland's anti-cycling rule, and minimal infeasible-row conflict extraction.
- **`src/lia`**: Linear Integer & Mixed-Integer Arithmetic solver (`QF_LIA`/`QF_LIRA`) combining integer tightening, GCD divisibility pruning, Gomory fractional cuts, and Branch-and-Bound.
- **`src/bv`**: Arbitrary-width `QF_BV` bit-blasting engine supporting full bitwise ops, modular arithmetic, restoring unsigned/signed division and remainder (with SMT-LIB 2.6 total div-by-zero semantics), logarithmic barrel shifts, structural ops, and comparators.
- **`src/arrays`**: Lazy McCarthy Read-over-Write axioms, array congruence, Skolem extensionality witnesses, and finite array model construction (`QF_AX`/`QF_ALIA`/`QF_ABV`).
- **`src/combine`**: Unified CDCL(T) + Delayed Theory Combination (Nelson–Oppen) engine for combined logics (`QF_UFLIA`, `QF_UFLRA`, `QF_AUFLIA`, `QF_AUFBV`).
- **`src/omt`**: Optimization Modulo Theories (`maximize`/`minimize`) for `Int`, `BitVec`, and `Real` objectives plus lexicographic multi-objective optimization.
- **`src/validator`**: Independent trusted multi-theory AST model validator guaranteeing zero unsound `sat` answers.
- **`src/dsl` & root facade**: Fluent type-safe embedded MoonBit builder API (`snozzz/moonsmt`).
- **`src/session`**: Stateful SMT-LIB 2.6 script execution engine with OMT and UNSAT core support.
- **`src/verify`**: Bounded imperative contract verifier (`requires`/`ensures`/`assert`, `if/else`, early `return`, bounded `while`, `int`/`i32`/`u32`/`i8`/`u8`/`bool`) with concrete counterexample traces.
- **`src/bench`, `src/cmd/main`, `src/wasm_bridge`, `web/`, `examples/`**: N-Queens, 9×9 Sudoku, Graph Coloring, Job-Shop Scheduling OMT, multi-target CLI showcase, runnable `.smt2` examples, and zero-dependency interactive browser playground.
- **Verification & CI**: 59 test suites (including brute-force `QF_LIA` differential oracles, `QF_BV` algebraic identity proofs, DIMACS & SMT-LIB round-trip tests) passing identically on `wasm-gc` (274 KB release binary), `native`, and `js` with `--deny-warn`.

### Fixed
- `src/verify`: Path-sensitive early-`return` guard tracking so assertions and subsequent return statements after conditional early returns respect exact control-flow reachability.
