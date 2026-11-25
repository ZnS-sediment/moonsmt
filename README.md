# MoonSMT

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Language: Pure MoonBit](https://img.shields.io/badge/Language-Pure%20MoonBit-6366f1.svg)](https://www.moonbitlang.com/)
[![Targets: WasmGC | Native | JS](https://img.shields.io/badge/Targets-WasmGC%20%7C%20Native%20%7C%20JS-22d3ee.svg)](ARCHITECTURE.md)
[![WasmGC Size: ~274 KB](https://img.shields.io/badge/WasmGC%20Binary-~274%20KB-34d399.svg)](#benchmarks--footprint)

[中文文档 (Chinese README)](README_CN.md) · [Architecture Deep-Dive](ARCHITECTURE.md) · [One-Page Proposal](PROPOSAL.md) · [Changelog](CHANGELOG.md)

**MoonSMT** is an industrial-grade, zero-dependency, pure-MoonBit **CDCL(T) SMT-LIB 2.6 Solver, Optimization Modulo Theories (OMT) Engine, and Bounded Program Verifier** compiling cleanly to **WasmGC (~274 KB)**, **Native**, and **JavaScript ESM**.

---

## Why MoonSMT?

MoonBit 1.0 champions AI-native software synthesis and built-in formal verification (`moon prove`). Today, however, SMT verification relies on heavy external C++/OCaml binaries such as Z3 or CVC5 (often 30+ MB when compiled to WebAssembly), preventing lightweight verification inside browsers, Cloud IDEs, edge workers, and AI agent sandboxes.

**MoonSMT** fills this foundational gap natively in MoonBit:
- **Zero C/C++ FFI**: 100% pure MoonBit across 18 modular packages.
- **100x Smaller Wasm Footprint**: ~274 KB release WasmGC binary vs. 30+ MB Emscripten C++ builds.
- **Always-On Soundness Verification**: Every `sat` model is independently verified against the unsimplified original AST by a decoupled trusted evaluator (`src/validator`).
- **Real-World Applications Out of the Box**: Standard SMT-LIB 2.6 script runner, DIMACS CNF solver, fluent embedded MoonBit DSL, contract-based **Bounded Program Verifier** (automatically catching bugs like the famous 32-bit binary-search midpoint overflow `(lo + hi) / 2`), and a zero-dependency interactive browser playground.

---

## Supported Logics & Capabilities

| Component / Logic | Package | Core Algorithms |
| :--- | :--- | :--- |
| **Exact Arithmetic** | `src/arith` | `BigInt`-backed normalized `Rational`, infinitesimal `DeltaRational (r + k·ε)`, sparse `LinearExpr`, exact `Interval` |
| **Multi-Sorted AST** | `src/ast` | Hash-consed `TermArena` DAG, algebraic/BV/array constant folding & simplifier, `Model`, `FuncInterp` |
| **SMT-LIB 2.6 Frontend** | `src/smtlib`, `src/session` | Span-tracking lexer, S-expr parser, sort/type checker, `let`/`define-fun`, `:named` cores, `push`/`pop`, canonical round-trip printer |
| **CDCL SAT + DIMACS** | `src/sat`, `src/clausify` | Two-Watched Literals (2WL), VSIDS binary heap, 1-UIP + recursive clause minimization, LBD glue tracking, phase saving, Luby restarts, assumption UNSAT cores, DIMACS `.cnf` parser/solver |
| **QF_UF (EUF)** | `src/euf` | Proof-producing Nieuwenhuis–Oliveras Congruence Closure with explicit proof forest & minimal conflict explanation |
| **QF_LRA** | `src/lra` | Dutertre–de Moura General Dual Simplex, exact rationals, strict `<`/`>` via `DeltaRational`, Bland's anti-cycling rule |
| **QF_LIA / QF_LIRA** | `src/lia` | Integer bound tightening, GCD divisibility cuts, Gomory fractional cutting planes, Branch-and-Bound |
| **QF_BV** | `src/bv` | Arbitrary-width bit-blasting: full arithmetic, restoring `bvudiv`/`bvurem`/`bvsdiv`/`bvsrem` (total div-by-zero spec), barrel shifts, `concat`/`extract`/`zero_extend`/`sign_extend`, signed & unsigned comparisons |
| **QF_AX / QF_ALIA / QF_ABV** | `src/arrays` | Lazy McCarthy Read-over-Write axioms + Skolem extensionality witnesses + finite array model extraction |
| **Theory Combination** | `src/combine` | CDCL(T) + Delayed Theory Combination (Nelson–Oppen equality sharing for `QF_UFLIA`, `QF_UFLRA`, `QF_AUFLIA`, `QF_AUFBV`) |
| **Optimization (OMT)** | `src/omt` | Exact `minimize`/`maximize` over `Int`, `BitVec`, and `Real` + lexicographic multi-objective optimization |
| **Soundness Oracle** | `src/validator` | Independent reference evaluator checking every assertion on extracted models across all theories |
| **Bounded Program Verifier** | `src/verify` | Imperative contract language (`requires`/`ensures`/`assert`, `if/else`, early `return`, bounded `while`, `int`/`i32`/`u32`/`i8`/`u8`/`bool`) -> path-sensitive symbolic execution -> proof or exact counterexample |
| **DSL, CLI & Browser UI** | `src/dsl`, `src/bench`, `src/wasm_bridge`, `src/cmd/main`, `web/` | Fluent MoonBit API, N-Queens, 9×9 Sudoku, Graph Coloring, Job-Shop OMT, ESM browser playground |

---

## Quick Start

### 1. Run Tests Across All 3 Backends (WasmGC, Native, JS)

```bash
moon check --deny-warn
moon test --target wasm-gc
moon test --target native
moon test --target js
```

### 2. Run the Multi-Target CLI Showcase

```bash
moon run src/cmd/main --target native
# Or via WasmGC / JS:
moon run src/cmd/main --target wasm-gc
moon run src/cmd/main --target js
```

Sample output:
```text
[1] 8-Queens (CDCL SAT Core):
SAT (N=8) COLS=0,4,7,5,2,6,1,3

[2] 9x9 Sudoku (CDCL SAT Core):
SAT GRID=534678912672195348198342567859761423426853791713924856961537284287419635345286179

[3] Job-Shop Scheduling Min-Makespan (QF_LIA + OMT):
  Optimal makespan = 9 | start times = [4, 0, 7, 4]

[4] Bounded Program Verifier (32-bit Binary Search Midpoint):
COUNTEREXAMPLE FOUND in `midpoint_buggy`
Violated obligation: postcondition #1
Concrete failing inputs:
  lo = 1073741822 (#x3ffffffe)
  hi = 2113929217 (#x7e000001)
Computed return value: -553648128 (#xdf000000)

[5] Nelson-Oppen Combined Theories (QF_UFLIA):
  Result: unsat (expected: unsat)
```

### 3. Launch the Interactive Browser Playground

```bash
./scripts/build_web.sh
python3 -m http.server 8080 -d web
# Open http://localhost:8080 in your browser!
```

The playground runs 100% locally in the browser using pure MoonBit compiled to JavaScript ESM — featuring an **SMT-LIB 2.6 Console**, **Bounded Program Verifier**, and **Visual N-Queens / Sudoku Solvers**.

---

## Embedding MoonSMT in MoonBit Projects

### Option A: SMT-LIB 2.6 Script Execution

```moonbit
let result = @moonsmt.run_smt2(
  #|(set-logic QF_LIA)
  #|(declare-const a Int)
  #|(declare-const b Int)
  #|(assert (>= a 0))
  #|(assert (>= b 0))
  #|(assert (<= (+ (* 2 a) (* 3 b)) 17))
  #|(assert (<= (+ a b) 7))
  #|(maximize (+ (* 5 a) (* 8 b)))
  #|(check-sat)
  #|(get-value (a b))
)
// Output:
// sat
// ; optimal objective = 45
// ((a 1) (b 5))
```

### Option B: Type-Safe Fluent DSL (`@dsl`)

```moonbit
let s = @dsl.Solver::new()
let x = @dsl.int_var("x")
let y = @dsl.int_var("y")
s.assert_true(x.add(y).eq(@dsl.int_const(10)))
s.assert_true(x.lt(y))
match s.check() {
  @ast.SolveResult::Sat => println(s.model().unwrap().to_smtlib())
  _ => ()
}
```

### Option C: Bounded Program Contract Verifier (`@verify`)

```moonbit
let report = @moonsmt.verify_program(
  #|fn midpoint_buggy(lo: i32, hi: i32) -> i32
  #|  requires lo >= 0
  #|  requires lo <= hi
  #|  ensures result >= lo && result <= hi
  #|{
  #|  let sum: i32 = lo + hi;
  #|  let mid: i32 = sum / 2;
  #|  return mid;
  #|}
).format_report()
```

---

## Benchmarks & Footprint

| Metric | Measured Result |
| :--- | :--- |
| **Pure MoonBit Source** | 13,500+ LOC across 18 acyclic packages (`--deny-warn` clean) |
| **Release WasmGC Binary** | **274 KB** (`src/cmd/main/main.wasm`) |
| **Release JS ESM Bundle** | **1.2 MB** (`web/moonsmt_bundle.js`, zero external deps) |
| **Cross-Target Verification** | 100% tests pass identically on `wasm-gc`, `native`, and `js` |
| **Differential Soundness** | Verified against brute-force `QF_LIA` enumeration oracles, 8-bit `QF_BV` algebraic identities, and always-on independent `ModelValidator` |

---

## Algorithmic References & Open-Source Attribution

MoonSMT is an original pure-MoonBit implementation built from scratch for **MoonBit Hackathon 2026**, inspired by standard peer-reviewed formal methods literature:
- **CDCL SAT**: Eén & Sörensson (MiniSat), Audemard & Simon (Glucose LBD), Luby et al. (restarts).
- **Congruence Closure**: Nieuwenhuis & Oliveras, *Proof-Producing Congruence Closure* (RTA 2005).
- **Dual Simplex for SMT**: Dutertre & de Moura, *A Fast Linear-Arithmetic Solver for DPLL(T)* (CAV 2006).
- **Theory Combination**: Nelson & Oppen (1979); Bozzano et al., *Delayed Theory Combination* (CADE 2005).
- **SMT-LIB 2.6 Standard**: Barrett, Fontaine, Tinelli, *The SMT-LIB Standard Version 2.6*.

## License

Licensed under the **Apache License 2.0** — see [LICENSE](LICENSE).
