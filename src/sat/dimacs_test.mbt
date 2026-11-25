///|
test "DIMACS CNF parser, serializer round-trip, and SAT/UNSAT solving" {
  let sat_cnf =
    #|c Simple 3-SAT benchmark
    #|p cnf 4 5
    #|1 2 0
    #|-1 3 0
    #|-2 3 0
    #|-3 4 0
    #|-4 1 0
  let parsed = @sat.parse_dimacs(sat_cnf)
  assert_eq(parsed.num_vars, 4)
  assert_eq(parsed.clauses.length(), 5)
  let serialized = parsed.to_dimacs()
  assert_eq(@sat.parse_dimacs(serialized), parsed)
  let (res, model) = @sat.solve_dimacs(sat_cnf)
  assert_eq(res, @sat.SatResult::Sat)
  // Verify model satisfies every single clause!
  for cl in parsed.clauses {
    let mut satisfied = false
    for lit in cl {
      let val = model[lit.var_id()]
      if (lit.is_neg() && !val) || (!lit.is_neg() && val) {
        satisfied = true
        break
      }
    }
    assert_true(satisfied)
  }
  // Unsatisfiable 2-SAT cycle
  let unsat_cnf =
    #|p cnf 2 4
    #|1 2 0
    #|1 -2 0
    #|-1 2 0
    #|-1 -2 0
  let (res2, _) = @sat.solve_dimacs(unsat_cnf)
  assert_eq(res2, @sat.SatResult::Unsat)
}
