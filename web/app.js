// MoonSMT Browser Playground Controller
// Loads pure MoonBit JS build output (`./moonsmt_bundle.js` or built target)

const SMT2_PRESETS = {
  bv_midpoint: `; Classic 32-bit signed integer overflow bug in Binary Search!
; Can (lo + hi) / 2 overflow when 0 <= lo <= hi <= 2^31 - 1?
(set-logic QF_BV)
(declare-const lo (_ BitVec 32))
(declare-const hi (_ BitVec 32))
(assert (bvsle #x00000000 lo))
(assert (bvsle lo hi))
; Check if (lo + hi) wraps around into a negative 32-bit signed integer:
(assert (bvslt (bvadd lo hi) #x00000000))
(check-sat)
(get-model)
`,
  lra_simplex: `; Exact Dutertre-de Moura Dual Simplex with strict inequalities (<)
; Uses exact arbitrary-precision BigInt Rationals + infinitesimal DeltaRational
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(declare-const z Real)
(assert (> (+ (* 2 x) y) 5))
(assert (< (+ x (* 3 y)) 10))
(assert (= z (+ x y)))
(assert (>= x 0))
(assert (>= y 0))
(check-sat)
(get-model)
(get-value (x y z))
`,
  lia_knapsack: `; Mixed-Integer Linear Optimization (OMT) over QF_LIA
; Maximize profit 5*a + 8*b subject to weight & budget limits
(set-logic QF_LIA)
(declare-const a Int)
(declare-const b Int)
(assert (>= a 0))
(assert (>= b 0))
(assert (<= (+ (* 2 a) (* 3 b)) 17))
(assert (<= (+ a b) 7))
(maximize (+ (* 5 a) (* 8 b)))
(check-sat)
(get-model)
`,
  euf_congruence: `; Proof-producing Congruence Closure (QF_UF) + UNSAT Core
(set-logic QF_UF)
(set-option :produce-unsat-cores true)
(declare-sort U 0)
(declare-fun f (U) U)
(declare-const a U)
(declare-const b U)
(declare-const c U)
(assert (! (= a b) :named eq_ab))
(assert (! (= (f (f a)) c) :named eq_ffa_c))
(assert (! (not (= (f (f b)) c)) :named neq_ffb_c))
(assert (! (= (f c) (f c)) :named trivial_eq))
(check-sat)
(get-unsat-core)
`,
  arrays_swap: `; Extensional Array Theory (QF_ALIA): Verify array swap involution
(set-logic QF_ALIA)
(declare-const arr (Array Int Int))
(declare-const i Int)
(declare-const j Int)
(define-fun swapped () (Array Int Int)
  (store (store arr i (select arr j)) j (select arr i)))
(define-fun swapped_twice () (Array Int Int)
  (store (store swapped i (select swapped j)) j (select swapped i)))
; Try to find a counterexample where swapping twice != original array:
(assert (not (= swapped_twice arr)))
(check-sat)
`,
  combined_no: `; Nelson-Oppen / Delayed Theory Combination (QF_UFLIA)
; Combines uninterpreted functions with linear integer arithmetic
(set-logic QF_UFLIA)
(declare-fun f (Int) Int)
(declare-const x Int)
(declare-const y Int)
(assert (<= x y))
(assert (<= y (+ x 0)))
(assert (= (f x) 42))
(assert (not (= (f y) 42)))
(check-sat)
`,
};

const VERIFY_PRESETS = {
  midpoint_bug: `// 32-bit signed binary search midpoint — contains famous overflow bug!
fn midpoint_buggy(lo: i32, hi: i32) -> i32
  requires lo >= 0
  requires lo <= hi
  ensures result >= lo && result <= hi
{
  let sum: i32 = lo + hi;
  let mid: i32 = sum / 2;
  return mid;
}
`,
  midpoint_safe: `// Overflow-free 32-bit binary search midpoint
fn midpoint_safe(lo: i32, hi: i32) -> i32
  requires lo >= 0
  requires lo <= hi
  ensures result >= lo && result <= hi
{
  let diff: i32 = hi - lo;
  let half: i32 = diff / 2;
  let mid: i32 = lo + half;
  return mid;
}
`,
  abs_spec: `// Mathematical Int absolute value contract verification
fn abs_val(x: int) -> int
  ensures result >= 0
  ensures result == x || result == -x
{
  let mut r: int = x;
  if x < 0 {
    r = -x;
  }
  return r;
}
`,
  clamp_spec: `// Clamp value x into [lo, hi]
fn clamp(x: int, lo: int, hi: int) -> int
  requires lo <= hi
  ensures result >= lo && result <= hi
{
  let mut r: int = x;
  if r < lo {
    r = lo;
  } else {
    if r > hi {
      r = hi;
    }
  }
  return r;
}
`,
  max3_bug: `// Subtle bug: forgets to compare against c when a >= b!
fn max3_buggy(a: int, b: int, c: int) -> int
  ensures result >= a && result >= b && result >= c
{
  let mut m: int = a;
  if b > m {
    m = b;
    if c > m {
      m = c;
    }
  }
  return m;
}
`,
};

const SAMPLE_SUDOKU =
  "530070000" +
  "600195000" +
  "098000060" +
  "800060003" +
  "400803001" +
  "700020006" +
  "060000280" +
  "000419005" +
  "000080079";

let engine = null;

async function initEngine() {
  try {
    engine = await import("./moonsmt_bundle.js");
    const ver = engine.version ? engine.version() : "MoonSMT 0.1.0";
    document.getElementById("engine-version").textContent = ver;
  } catch (err) {
    document.getElementById("engine-version").textContent =
      "Build JS bundle first (see README)";
    console.warn("MoonSMT bundle load warning:", err);
  }
}

function setupTabs() {
  const buttons = document.querySelectorAll(".tab-btn");
  buttons.forEach((btn) => {
    btn.addEventListener("click", () => {
      buttons.forEach((b) => b.classList.remove("active"));
      document.querySelectorAll(".panel").forEach((p) => p.classList.remove("active"));
      btn.classList.add("active");
      document.getElementById("panel-" + btn.dataset.tab).classList.add("active");
    });
  });
}

function renderSudoku(given, solved) {
  const board = document.getElementById("sudoku-board");
  board.innerHTML = "";
  for (let i = 0; i < 81; i++) {
    const cell = document.createElement("div");
    cell.className = "board-cell";
    const g = given[i];
    const s = solved ? solved[i] : g;
    if (g !== "0" && g !== ".") {
      cell.classList.add("given");
      cell.textContent = g;
    } else if (s && s !== "0" && s !== ".") {
      cell.classList.add("solved");
      cell.textContent = s;
    } else {
      cell.textContent = "";
    }
    board.appendChild(cell);
  }
}

function renderQueens(n, cols) {
  const board = document.getElementById("nqueens-board");
  board.style.gridTemplateColumns = `repeat(${n}, 1fr)`;
  board.innerHTML = "";
  for (let r = 0; r < n; r++) {
    for (let c = 0; c < n; c++) {
      const cell = document.createElement("div");
      cell.className = "board-cell";
      if (cols && cols[r] === c) {
        cell.classList.add("queen");
        cell.textContent = "♛";
      }
      board.appendChild(cell);
    }
  }
}

window.addEventListener("DOMContentLoaded", async () => {
  setupTabs();
  const smt2Input = document.getElementById("smt2-input");
  const smt2Preset = document.getElementById("smt2-preset");
  smt2Input.value = SMT2_PRESETS[smt2Preset.value];
  smt2Preset.addEventListener("change", () => {
    smt2Input.value = SMT2_PRESETS[smt2Preset.value];
  });

  const verifyInput = document.getElementById("verify-input");
  const verifyPreset = document.getElementById("verify-preset");
  verifyInput.value = VERIFY_PRESETS[verifyPreset.value];
  verifyPreset.addEventListener("change", () => {
    verifyInput.value = VERIFY_PRESETS[verifyPreset.value];
  });

  renderQueens(8, null);
  renderSudoku(SAMPLE_SUDOKU, null);

  await initEngine();

  document.getElementById("run-smt2").addEventListener("click", () => {
    if (!engine) return;
    const t0 = performance.now();
    const out = engine.run_smt2(smt2Input.value);
    const dt = (performance.now() - t0).toFixed(2);
    document.getElementById("smt2-output").textContent = out;
    document.getElementById("smt2-status").textContent = "Completed";
    document.getElementById("smt2-status").className = "status-ok";
    document.getElementById("smt2-time").textContent = `${dt} ms`;
  });

  document.getElementById("run-verify").addEventListener("click", () => {
    if (!engine) return;
    const t0 = performance.now();
    const out = engine.verify_program(verifyInput.value);
    const dt = (performance.now() - t0).toFixed(2);
    document.getElementById("verify-output").textContent = out;
    const ok = out.includes("VERIFIED");
    document.getElementById("verify-status").textContent = ok ? "PROVEN SAFE" : "COUNTEREXAMPLE FOUND";
    document.getElementById("verify-status").className = ok ? "status-ok" : "status-err";
    document.getElementById("verify-time").textContent = `${dt} ms`;
  });

  document.getElementById("run-nqueens").addEventListener("click", () => {
    if (!engine) return;
    const n = parseInt(document.getElementById("nqueens-n").value, 10) || 8;
    const t0 = performance.now();
    const res = engine.solve_nqueens(n);
    const dt = (performance.now() - t0).toFixed(2);
    document.getElementById("nqueens-output").textContent = `${res}\nSolved in ${dt} ms`;
    const m = res.match(/COLS=([0-9,]+)/);
    if (m) {
      renderQueens(n, m[1].split(",").map((x) => parseInt(x, 10)));
    }
  });

  document.getElementById("run-sudoku").addEventListener("click", () => {
    if (!engine) return;
    const t0 = performance.now();
    const res = engine.solve_sudoku(SAMPLE_SUDOKU);
    const dt = (performance.now() - t0).toFixed(2);
    document.getElementById("sudoku-output").textContent = `${res}\nSolved in ${dt} ms`;
    const m = res.match(/GRID=([0-9]{81})/);
    if (m) {
      renderSudoku(SAMPLE_SUDOKU, m[1]);
    }
  });
});
