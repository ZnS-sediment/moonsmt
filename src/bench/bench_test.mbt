///|
test "bench N-Queens(8), N-Queens(3) UNSAT, and 9x9 Sudoku verified" {
  assert_eq(@bench.solve_nqueens(3), None)
  let q8 = @bench.solve_nqueens(8).unwrap()
  assert_eq(q8.length(), 8)
  for r1 in 0..<8 {
    for r2 in (r1 + 1)..<8 {
      assert_not_eq(q8[r1], q8[r2])
      let dc = if q8[r1] > q8[r2] { q8[r1] - q8[r2] } else { q8[r2] - q8[r1] }
      assert_not_eq(dc, r2 - r1)
    }
  }
  let puzzle = "530070000600195000098000060800060003400803001700020006060000280000419005000080079"
  let sol = @bench.solve_sudoku(puzzle).unwrap()
  assert_eq(sol.length(), 81)
  // Verify every row contains digits 1..9 exactly once
  let cs = sol.to_array()
  for r in 0..<9 {
    let seen : Set[Char] = Set([])
    for c in 0..<9 {
      seen.insert(cs[r * 9 + c])
    }
    assert_eq(seen.length(), 9)
  }
}

///|
test "bench graph coloring (K4 needs 4 colors) and job-shop OMT makespan" {
  let k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  assert_eq(@bench.solve_graph_coloring(4, k4_edges, 3), None)
  let c4 = @bench.solve_graph_coloring(4, k4_edges, 4).unwrap()
  for e in k4_edges {
    assert_not_eq(c4[e.0], c4[e.1])
  }
  // Job-shop: durations [3, 4, 2, 5], precedence 0->2, conflicts (0,1), (1,3)
  // Job 1 (4) + Job 3 (5) share machine -> min 9; Job 0 (3) conflicts with 1 -> if 1 at [0,4), 0 at [4,7), 2 at [7,9), 3 at [4,9) => optimal makespan = 9!
  let (ms, starts) = @bench.optimize_job_schedule([3, 4, 2, 5], [(0, 2)], [
    (0, 1),
    (1, 3),
  ]).unwrap()
  assert_eq(ms, 9)
  assert_eq(starts.length(), 4)
}
