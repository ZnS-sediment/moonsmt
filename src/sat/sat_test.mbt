///|
test "basic unit propagation and contradiction" {
  let s = @sat.SatSolver::new()
  let a = s.new_var()
  let b = s.new_var()
  let c = s.new_var()
  assert_true(s.add_clause([@sat.Lit::pos(a)]))
  assert_true(s.add_clause([@sat.Lit::neg(a), @sat.Lit::pos(b)]))
  assert_true(s.add_clause([@sat.Lit::neg(b), @sat.Lit::pos(c)]))
  assert_eq(s.solve(), @sat.SatResult::Sat)
  assert_true(s.model_value(a))
  assert_true(s.model_value(b))
  assert_true(s.model_value(c))
  assert_false(s.add_clause([@sat.Lit::neg(c)]))
  assert_eq(s.solve(), @sat.SatResult::Unsat)
}

///|
test "pigeonhole principle PHP(5, 4) is UNSAT" {
  // 5 pigeons, 4 holes: x_{i,j} = pigeon i in hole j
  let pigeons = 5
  let holes = 4
  let s = @sat.SatSolver::new()
  let vars : Array[Array[Int32]] = []
  for _ in 0..<pigeons {
    let row : Array[Int32] = []
    for _ in 0..<holes {
      row.push(s.new_var())
    }
    vars.push(row)
  }
  // Every pigeon is in at least one hole
  for i in 0..<pigeons {
    let cl : Array[@sat.Lit] = []
    for j in 0..<holes {
      cl.push(@sat.Lit::pos(vars[i][j]))
    }
    assert_true(s.add_clause(cl))
  }
  // No two pigeons share a hole
  for j in 0..<holes {
    for i1 in 0..<pigeons {
      for i2 in (i1 + 1)..<pigeons {
        assert_true(
          s.add_clause([@sat.Lit::neg(vars[i1][j]), @sat.Lit::neg(vars[i2][j])]),
        )
      }
    }
  }
  assert_eq(s.solve(), @sat.SatResult::Unsat)
  assert_true(s.get_stats().conflicts > 0)
}

///|
test "8-Queens SAT and full solution verification" {
  let n = 8
  let s = @sat.SatSolver::new()
  let q : Array[Array[Int32]] = []
  for _ in 0..<n {
    let row : Array[Int32] = []
    for _ in 0..<n {
      row.push(s.new_var())
    }
    q.push(row)
  }
  // At least one queen per row & at most one per row
  for r in 0..<n {
    let row_cl : Array[@sat.Lit] = []
    for c in 0..<n {
      row_cl.push(@sat.Lit::pos(q[r][c]))
    }
    assert_true(s.add_clause(row_cl))
    for c1 in 0..<n {
      for c2 in (c1 + 1)..<n {
        assert_true(
          s.add_clause([@sat.Lit::neg(q[r][c1]), @sat.Lit::neg(q[r][c2])]),
        )
      }
    }
  }
  // At most one queen per column & diagonal
  for r1 in 0..<n {
    for r2 in (r1 + 1)..<n {
      for c1 in 0..<n {
        assert_true(
          s.add_clause([@sat.Lit::neg(q[r1][c1]), @sat.Lit::neg(q[r2][c1])]),
        )
        let d = r2 - r1
        if c1 + d < n {
          assert_true(
            s.add_clause([
              @sat.Lit::neg(q[r1][c1]),
              @sat.Lit::neg(q[r2][c1 + d]),
            ]),
          )
        }
        if c1 - d >= 0 {
          assert_true(
            s.add_clause([
              @sat.Lit::neg(q[r1][c1]),
              @sat.Lit::neg(q[r2][c1 - d]),
            ]),
          )
        }
      }
    }
  }
  assert_eq(s.solve(), @sat.SatResult::Sat)
  // Verify exact non-attacking queen placement
  let cols : Array[Int32] = []
  for r in 0..<n {
    let mut found = -1
    for c in 0..<n {
      if s.model_value(q[r][c]) {
        assert_eq(found, -1)
        found = c
      }
    }
    assert_true(found >= 0)
    cols.push(found)
  }
  for r1 in 0..<n {
    for r2 in (r1 + 1)..<n {
      assert_not_eq(cols[r1], cols[r2])
      let dc = if cols[r1] > cols[r2] {
        cols[r1] - cols[r2]
      } else {
        cols[r2] - cols[r1]
      }
      assert_not_eq(dc, r2 - r1)
    }
  }
}

///|
test "incremental push/pop scopes and assumption unsat core" {
  let s = @sat.SatSolver::new()
  let a = s.new_var()
  let b = s.new_var()
  let c = s.new_var()
  let d = s.new_var()
  // Base: (a => b) /\ (b => ~a)  ==> ~a
  assert_true(s.add_clause([@sat.Lit::neg(a), @sat.Lit::pos(b)]))
  assert_true(s.add_clause([@sat.Lit::neg(b), @sat.Lit::neg(a)]))
  assert_eq(s.solve(), @sat.SatResult::Sat)
  assert_false(s.model_value(a))
  // Scope 1: assert a -> UNSAT
  s.push()
  let _ = s.add_clause([@sat.Lit::pos(a)])
  assert_eq(s.solve(), @sat.SatResult::Unsat)
  // Pop back -> SAT again!
  s.pop()
  assert_eq(s.solve(), @sat.SatResult::Sat)
  // Assumption solving with irrelevant assumptions c, d
  let res = s.solve_with_assumptions([
    @sat.Lit::pos(c),
    @sat.Lit::pos(a),
    @sat.Lit::pos(d),
  ])
  assert_eq(res, @sat.SatResult::Unsat)
  let core = s.unsat_core()
  assert_true(core.length() >= 1)
  assert_true(
    core.contains(@sat.Lit::neg(a)) || core.contains(@sat.Lit::pos(a)),
  )
}
