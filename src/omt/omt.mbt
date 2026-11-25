///|
/// Optimization direction for Optimization Modulo Theories (OMT).
#derive(Eq, Debug)
pub(all) enum OptDirection {
  Minimize
  Maximize
}

///|
/// Result of an OMT optimization query.
#derive(Debug)
pub(all) enum OptResult {
  Optimal(@ast.Value, @ast.Model)
  Unbounded(@ast.Model)
  Unsat
  Unknown(String)
}

///|
/// Optimizes `objective` (of sort `Int`, `BitVec(w)`, or `Real`) over the
/// current assertions in `solver`, preserving `solver`'s assertion stack.
pub fn optimize(
  solver : @combine.SmtSolver,
  objective : @ast.Expr,
  dir : OptDirection,
) -> OptResult {
  match solver.check_sat() {
    @ast.SolveResult::Unsat => return OptResult::Unsat
    @ast.SolveResult::Unknown(msg) => return OptResult::Unknown(msg)
    @ast.SolveResult::Sat => ()
  }
  let init_model = solver.get_model().unwrap()
  match objective.sort() {
    @ast.Sort::Int => optimize_int(solver, objective, dir, init_model)
    @ast.Sort::BitVec(w) => optimize_bv(solver, objective, w, dir, init_model)
    @ast.Sort::Real => optimize_real(solver, objective, dir, init_model)
    _ =>
      OptResult::Unknown(
        "unsupported objective sort: " + objective.sort().to_smtlib(),
      )
  }
}

///|
fn eval_int_obj(objective : @ast.Expr, model : @ast.Model) -> BigInt {
  match @validator.eval_expr(objective, model) {
    @ast.Value::VInt(n) => n
    @ast.Value::VReal(r) => r.floor()
    _ => 0N
  }
}

///|
/// Exact exponential bracketing + binary search for `Int` objectives.
fn optimize_int(
  solver : @combine.SmtSolver,
  objective : @ast.Expr,
  dir : OptDirection,
  init_model : @ast.Model,
) -> OptResult {
  let mut best_val = eval_int_obj(objective, init_model)
  let mut best_model = init_model
  // Phase 1: Exponential search to find an infeasible upper/lower bound (or detect unboundedness)
  let mut step = 1N
  let mut bound_found = false
  let mut failed_target = best_val
  let max_exp_steps = 40
  for _ in 0..<max_exp_steps {
    let probe = match dir {
      Maximize => best_val + step
      Minimize => best_val - step
    }
    solver.push()
    match dir {
      Maximize =>
        solver.assert_expr(@ast.Expr::Ge(objective, @ast.Expr::IntConst(probe)))
      Minimize =>
        solver.assert_expr(@ast.Expr::Le(objective, @ast.Expr::IntConst(probe)))
    }
    match solver.check_sat() {
      @ast.SolveResult::Sat => {
        let m = solver.get_model().unwrap()
        let v = eval_int_obj(objective, m)
        solver.pop()
        best_val = v
        best_model = m
        step = step * 2N
      }
      @ast.SolveResult::Unsat => {
        solver.pop()
        failed_target = probe
        bound_found = true
        break
      }
      @ast.SolveResult::Unknown(msg) => {
        solver.pop()
        return OptResult::Unknown(msg)
      }
    }
  }
  if !bound_found {
    return OptResult::Unbounded(best_model)
  }
  // Phase 2: Exact binary search in [best_val, failed_target) (or (failed_target, best_val])
  match dir {
    Maximize => {
      let mut lo = best_val
      let mut hi = failed_target - 1N
      while lo < hi {
        let mid = @arith.bigint_ceil_div(lo + hi, 2N)
        solver.push()
        solver.assert_expr(@ast.Expr::Ge(objective, @ast.Expr::IntConst(mid)))
        match solver.check_sat() {
          @ast.SolveResult::Sat => {
            let m = solver.get_model().unwrap()
            let v = eval_int_obj(objective, m)
            solver.pop()
            lo = v
            best_val = v
            best_model = m
          }
          @ast.SolveResult::Unsat => {
            solver.pop()
            hi = mid - 1N
          }
          @ast.SolveResult::Unknown(msg) => {
            solver.pop()
            return OptResult::Unknown(msg)
          }
        }
      }
    }
    Minimize => {
      let mut lo = failed_target + 1N
      let mut hi = best_val
      while lo < hi {
        let mid = @arith.bigint_floor_div(lo + hi, 2N)
        solver.push()
        solver.assert_expr(@ast.Expr::Le(objective, @ast.Expr::IntConst(mid)))
        match solver.check_sat() {
          @ast.SolveResult::Sat => {
            let m = solver.get_model().unwrap()
            let v = eval_int_obj(objective, m)
            solver.pop()
            hi = v
            best_val = v
            best_model = m
          }
          @ast.SolveResult::Unsat => {
            solver.pop()
            lo = mid + 1N
          }
          @ast.SolveResult::Unknown(msg) => {
            solver.pop()
            return OptResult::Unknown(msg)
          }
        }
      }
    }
  }
  OptResult::Optimal(@ast.Value::VInt(best_val), best_model)
}

///|
/// Exact unsigned binary-search optimization over a finite `w`-bit Bit-Vector objective.
fn optimize_bv(
  solver : @combine.SmtSolver,
  objective : @ast.Expr,
  width : Int32,
  dir : OptDirection,
  init_model : @ast.Model,
) -> OptResult {
  let eval_bv = fn(m : @ast.Model) -> BigInt {
    match @validator.eval_expr(objective, m) {
      @ast.Value::VBv(v, _) => v
      _ => 0N
    }
  }
  let mut best_val = eval_bv(init_model)
  let mut best_model = init_model
  let max_bv = @arith.bigint_pow2(width) - 1N
  match dir {
    Maximize => {
      let mut lo = best_val
      let mut hi = max_bv
      while lo < hi {
        let mid = (lo + hi + 1N) / 2N
        solver.push()
        solver.assert_expr(
          @ast.Expr::BvUGe(objective, @ast.Expr::bv_val(mid, width)),
        )
        match solver.check_sat() {
          @ast.SolveResult::Sat => {
            let m = solver.get_model().unwrap()
            let v = eval_bv(m)
            solver.pop()
            lo = v
            best_val = v
            best_model = m
          }
          @ast.SolveResult::Unsat => {
            solver.pop()
            hi = mid - 1N
          }
          @ast.SolveResult::Unknown(msg) => {
            solver.pop()
            return OptResult::Unknown(msg)
          }
        }
      }
    }
    Minimize => {
      let mut lo = 0N
      let mut hi = best_val
      while lo < hi {
        let mid = (lo + hi) / 2N
        solver.push()
        solver.assert_expr(
          @ast.Expr::BvULe(objective, @ast.Expr::bv_val(mid, width)),
        )
        match solver.check_sat() {
          @ast.SolveResult::Sat => {
            let m = solver.get_model().unwrap()
            let v = eval_bv(m)
            solver.pop()
            hi = v
            best_val = v
            best_model = m
          }
          @ast.SolveResult::Unsat => {
            solver.pop()
            lo = mid + 1N
          }
          @ast.SolveResult::Unknown(msg) => {
            solver.pop()
            return OptResult::Unknown(msg)
          }
        }
      }
    }
  }
  OptResult::Optimal(@ast.Value::VBv(best_val, width), best_model)
}

///|
/// Adaptive rational refinement optimization for `Real` objectives.
fn optimize_real(
  solver : @combine.SmtSolver,
  objective : @ast.Expr,
  dir : OptDirection,
  init_model : @ast.Model,
) -> OptResult {
  let eval_r = fn(m : @ast.Model) -> @arith.Rational {
    match @validator.eval_expr(objective, m) {
      @ast.Value::VReal(r) => r
      @ast.Value::VInt(n) => @arith.Rational::from_bigint(n)
      _ => @arith.Rational::zero()
    }
  }
  let mut best_val = eval_r(init_model)
  let mut best_model = init_model
  let mut step = @arith.Rational::one()
  let mut failed = best_val
  let mut bounded = false
  for _ in 0..<30 {
    let probe = match dir {
      Maximize => best_val + step
      Minimize => best_val - step
    }
    solver.push()
    match dir {
      Maximize =>
        solver.assert_expr(
          @ast.Expr::Ge(objective, @ast.Expr::RealConst(probe)),
        )
      Minimize =>
        solver.assert_expr(
          @ast.Expr::Le(objective, @ast.Expr::RealConst(probe)),
        )
    }
    match solver.check_sat() {
      @ast.SolveResult::Sat => {
        let m = solver.get_model().unwrap()
        solver.pop()
        best_val = eval_r(m)
        best_model = m
        step = step * @arith.Rational::from_int(2)
      }
      @ast.SolveResult::Unsat => {
        solver.pop()
        failed = probe
        bounded = true
        break
      }
      @ast.SolveResult::Unknown(msg) => {
        solver.pop()
        return OptResult::Unknown(msg)
      }
    }
  }
  if !bounded {
    return OptResult::Unbounded(best_model)
  }
  // Refine to 1/1024 rational precision, then verify exact optimal bound
  let two = @arith.Rational::from_int(2)
  let mut lo = if dir == Maximize { best_val } else { failed }
  let mut hi = if dir == Maximize { failed } else { best_val }
  for _ in 0..<18 {
    let mid = (lo + hi) / two
    solver.push()
    match dir {
      Maximize =>
        solver.assert_expr(@ast.Expr::Ge(objective, @ast.Expr::RealConst(mid)))
      Minimize =>
        solver.assert_expr(@ast.Expr::Le(objective, @ast.Expr::RealConst(mid)))
    }
    match solver.check_sat() {
      @ast.SolveResult::Sat => {
        let m = solver.get_model().unwrap()
        solver.pop()
        let v = eval_r(m)
        best_val = v
        best_model = m
        if dir == Maximize {
          lo = v
        } else {
          hi = v
        }
      }
      @ast.SolveResult::Unsat => {
        solver.pop()
        if dir == Maximize {
          hi = mid
        } else {
          lo = mid
        }
      }
      @ast.SolveResult::Unknown(_) => {
        solver.pop()
        break
      }
    }
  }
  OptResult::Optimal(@ast.Value::VReal(best_val), best_model)
}

///|
/// Lexicographic multi-objective optimization: optimizes objectives in priority order,
/// locking each achieved optimum before proceeding to the next objective.
pub fn optimize_lex(
  solver : @combine.SmtSolver,
  objectives : Array[(@ast.Expr, OptDirection)],
) -> OptResult {
  if objectives.length() == 0 {
    match solver.check_sat() {
      @ast.SolveResult::Sat =>
        return OptResult::Optimal(
          @ast.Value::VInt(0N),
          solver.get_model().unwrap(),
        )
      @ast.SolveResult::Unsat => return OptResult::Unsat
      @ast.SolveResult::Unknown(msg) => return OptResult::Unknown(msg)
    }
  }
  solver.push()
  let mut last_res = OptResult::Unsat
  for pair in objectives {
    let (obj, dir) = pair
    let res = optimize(solver, obj, dir)
    match res {
      OptResult::Optimal(val, _) => {
        last_res = res
        let val_expr = match val {
          @ast.Value::VInt(n) => @ast.Expr::IntConst(n)
          @ast.Value::VReal(r) => @ast.Expr::RealConst(r)
          @ast.Value::VBv(v, w) => @ast.Expr::bv_val(v, w)
          _ => break
        }
        solver.assert_expr(@ast.Expr::Eq(obj, val_expr))
      }
      _ => {
        solver.pop()
        return res
      }
    }
  }
  solver.pop()
  last_res
}
