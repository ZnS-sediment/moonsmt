# MoonSMT Architecture & Algorithmic Design

This document details the engineering boundaries, core algorithms, mathematical invariants, and verification strategy of **MoonSMT**.

## 1. Layered Package Dependency Graph

MoonSMT is strictly stratified into acyclic, single-responsibility pure-MoonBit packages (zero C/C++ FFI, 100% portable across Native, WasmGC, and JavaScript):

```mermaid
flowchart TD
    arith["src/arith — BigInt Rational & DeltaRational"]
    ast["src/ast — Sorts, Terms, Formulas, Rewriter, Model"]
    smtlib["src/smtlib — SMT-LIB 2.6 Lexer, Parser, Typechecker, Printer"]
    sat["src/sat — CDCL SAT (2WL, VSIDS, 1-UIP, Luby, Assumptions, Core)"]
    clausify["src/clausify — Polarity Tseitin Encoder & Atom Registry"]
    euf["src/euf — Proof-Producing Congruence Closure"]
    lra["src/lra — Dutertre-de Moura Exact Dual Simplex"]
    lia["src/lia — Branch-and-Bound + GCD & Gomory Cuts"]
    bv["src/bv — Arbitrary-Width Bit-Blasting (QF_BV)"]
    arrays["src/arrays — Lazy McCarthy Array Axioms + Extensionality"]
    combine["src/combine — CDCL(T) + Delayed Theory Combination"]
    omt["src/omt — Optimization Modulo Theories (min/max)"]
    validator["src/validator — Independent Trusted AST Model Validator"]
    dsl["src/dsl — Type-Safe MoonBit Builder API"]
    verify["src/verify — Bounded Program Verifier (WP VC Generator)"]
    session["src/session — Stateful SMT-LIB 2.6 Script Runner"]
    bench["src/bench — Benchmarks & Conformance Problem Generators"]
    bridge["src/wasm_bridge — JS / WasmGC Browser Bridge"]
    cli["src/cmd/main — CLI & Demo Runner"]

    arith --> ast
    ast --> smtlib
    ast --> clausify
    sat --> clausify
    ast --> euf
    arith --> lra
    ast --> lra
    lra --> lia
    arith --> lia
    sat --> bv
    ast --> bv
    ast --> arrays
    clausify --> combine
    sat --> combine
    euf --> combine
    lra --> combine
    lia --> combine
    bv --> combine
    arrays --> combine
    combine --> omt
    ast --> validator
    combine --> dsl
    omt --> dsl
    validator --> dsl
    dsl --> verify
    smtlib --> session
    combine --> session
    omt --> session
    validator --> session
    session --> bench
    dsl --> bench
    verify --> bench
    session --> bridge
    verify --> bridge
    bench --> bridge
    session --> cli
    verify --> cli
    bench --> cli
```

## 2. Core Algorithmic Invariants

### 2.1 Exact Arithmetic (`src/arith`)
- **`Rational`**: Normalized pair `(num: BigInt, den: BigInt)` with invariant `den > 0` and `gcd(|num|, den) == 1`. Zero floating-point drift or 64-bit overflow anywhere in Simplex or Gomory cut computation.
- **`DeltaRational`**: Represents `r + k · ε` where `ε > 0` is an infinitesimal smaller than any positive rational. Strict inequality `x < c` becomes non-strict `x <= c - ε`, and `x > c` becomes `x >= c + ε`. When extracting a concrete rational model, `ε` is instantiated to a strictly positive rational strictly smaller than `min_i { (u_i - l_i) / (k_l - k_u) }` across all active constraints, guaranteeing exact satisfaction of every strict and non-strict inequality simultaneously.

### 2.2 Industrial CDCL SAT Core (`src/sat`)
- **Two-Watched Literals (2WL)**: O(1) amortized propagation without touching satisfied clauses on backtrack.
- **1-UIP Conflict Analysis**: Resolves the conflicting clause along the implication graph in reverse trail order until only a single literal from the current decision level remains (First Unique Implication Point), ensuring an asserting learned clause.
- **Recursive Self-Subsuming Clause Minimization**: Shrinks learned clauses by checking whether antecedent literals are already implied by other literals in the learned clause.
- **VSIDS with Geometric Decay + Phase Saving + Luby Restarts**: Standard modern CDCL heuristics tuned for structured verification and bit-blasted formulas.
- **Incremental Solving & UNSAT Cores**: Assumption literals enable zero-cost `check-sat-assuming`, scope markers for `push`/`pop`, and failing-assumption extraction for minimal UNSAT cores.

### 2.3 Theory Solvers
1. **EUF (`src/euf`)**: Implements Nieuwenhuis–Oliveras proof-producing Congruence Closure. Every union records a directed proof edge `(u, v, reason)` in an explicit proof forest so `explain(a, b)` returns the exact minimal set of input equalities and congruence steps justifying `a = b`, enabling tight CDCL(T) conflict clauses.
2. **LRA (`src/lra`)**: Implements Dutertre–de Moura General Dual Simplex:
   - Maintains invariant `x_i = Σ_{j ∈ N} a_{ij} x_j` for every basic variable `x_i` and `l_j <= β(x_j) <= u_j` for every non-basic variable `x_j`.
   - Violated basic variable bounds trigger Bland's rule pivot selection (lowest index), guaranteeing termination without cycling.
   - Infeasible rows directly yield a minimal conflicting bound set `C` (either all lower bounds with positive coeff + upper bounds with negative coeff, or vice versa).
3. **LIA (`src/lia`)**: Extends LRA with:
   - Exact integer bound tightening (`ceil` on lower bounds, `floor` on upper bounds);
   - GCD divisibility infeasibility checks (`gcd(a_1, ..., a_n) ∤ b`);
   - Gomory fractional cutting planes extracted directly from non-integer basic Simplex rows;
   - Best-first Branch-and-Bound splitting on fractional integer variables (`x <= floor(v)` vs `x >= ceil(v)`).
4. **QF_BV (`src/bv`)**: Arbitrary-width bit-blasting into the CDCL SAT core using Tseitin gates (`and`, `or`, `xor`, `mux`, full-adder chains), supporting signed/unsigned arithmetic, restoring division/remainder with SMT-LIB 2.6 total division-by-zero semantics (`bvudiv(x, 0) = ~0`, `bvurem(x, 0) = x`), barrel shifters, bit extraction, concatenation, and zero/sign extension.
5. **Arrays (`src/arrays`)**: Lazy instantiation of McCarthy's read-over-write axioms (`i = j => select(store(a, i, v), j) = v` and `i != j => select(store(a, i, v), j) = select(a, j)`) plus extensionality witnesses (`a != b => select(a, k) != select(b, k)`), avoiding eager quadratic blowup.

### 2.4 Nelson–Oppen & CDCL(T) Orchestration (`src/combine`)
- Runs an eager-preprocessing + lazy CDCL(T) loop:
  1. SAT finds a full boolean assignment to propositional structure & theory atoms.
  2. Each active theory solver checks consistency of its asserted literals and returns either a minimal theory conflict clause (blocking lemma) or a partial model.
  3. **Delayed Theory Combination (DTC)** checks interface equalities among shared variables across EUF, LRA/LIA, BV, and Arrays: whenever two theories disagree on an equality `x = y` between shared terms, a splitting lemma `(x = y) ∨ (x != y)` or equality-implied conflict clause is added to the SAT core until a globally consistent model is reached or `UNSAT` is proven.
  4. Before returning `SAT`, the unified model is optionally validated by `src/validator`.

### 2.5 Trusted Model Validator (`src/validator`)
- Completely decoupled from `sat`, `euf`, `lra`, `lia`, `bv`, `arrays`, and `combine`.
- Evaluates the original unsimplified SMT-LIB assertions directly against the extracted `Model` using reference semantics for Booleans, unbounded `BigInt`, exact `Rational`, fixed-width `BitVec`, finite-map `Array`, and function tables.
- Acts as an always-on soundness oracle during tests and runtime verification (`:validate-models true`).

### 2.6 Bounded Program Verifier (`src/verify`)
- Parses a clean imperative contract language (`fn`, `let`, `if/else`, `while` with bounded unrolling, `requires`, `ensures`, `assert`, both mathematical `Int` and fixed-width `Int32`/`UInt32` bit-vector semantics).
- Converts programs to Passive/SSA form and computes exact Verification Conditions via Weakest Precondition calculus (`WP`), checking `¬(requires => WP(body, ensures))` in MoonSMT.
- `UNSAT` mathematically proves the postcondition and all assertions hold for **all** inputs; `SAT` yields a concrete, validator-checked counterexample trace!
