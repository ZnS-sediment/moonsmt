# Changelog

All notable changes to **MoonSMT** will be documented in this file.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Planned / In Progress
- `src/arith`: Exact `BigInt`-backed `Rational` and `DeltaRational` arithmetic engine
- `src/ast`: Multi-sorted AST, hash-consing helpers, simplifier, and model representation
- `src/smtlib`: Full SMT-LIB 2.6 lexer, S-expression parser, typechecker, and pretty printer
- `src/sat`: Industrial CDCL SAT core (2WL, VSIDS, 1-UIP, clause minimization, Luby restarts, assumptions, UNSAT core)
- `src/clausify`: Polarity-aware Tseitin CNF clausifier & theory atom registry
- `src/euf`: Proof-producing Nieuwenhuis–Oliveras Congruence Closure
- `src/lra`: Dutertre–de Moura exact Dual Simplex with Bland's anti-cycling rule
- `src/lia`: Linear Integer Arithmetic (GCD cuts, Gomory cuts, Branch-and-Bound)
- `src/bv`: Arbitrary-width fixed-size Bit-Vector bit-blasting (`QF_BV`)
- `src/arrays`: Lazy McCarthy Array axioms and extensionality (`QF_AX` / `QF_ALIA`)
- `src/combine`: CDCL(T) + Delayed Theory Combination (Nelson–Oppen) orchestrator
- `src/omt`: Optimization Modulo Theories (`minimize` / `maximize`)
- `src/validator`: Independent trusted AST model validator
- `src/dsl`: Ergonomic type-safe MoonBit embedded solver API
- `src/verify`: Bounded imperative contract verifier (Weakest Precondition -> VC -> counterexample)
- `src/session`: Full SMT-LIB 2.6 script execution engine
- `src/bench`: Classic SMT-LIB conformance & benchmark problem generators
- `src/wasm_bridge` & `web/`: Multi-target JS/WasmGC interactive browser playground
- `src/cmd/main`: Native/JS CLI runner
