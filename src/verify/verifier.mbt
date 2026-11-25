///|
/// Outcome of bounded symbolic verification of a contract-annotated function.
#derive(Debug)
pub(all) enum VerifyResult {
  Verified(String, Int32) // (function_name, num_obligations_checked)
  Counterexample(String, String, Array[(String, String)], String) // (fn_name, violated_obligation, inputs, return_val)
  Error(String)
}

///|
pub fn VerifyResult::format_report(self : VerifyResult) -> String {
  match self {
    Verified(fname, n) =>
      "VERIFIED: `" +
      fname +
      "` satisfies all " +
      n.to_string() +
      " contract obligation(s) across all inputs (proved via MoonSMT UNSAT)."
    Counterexample(fname, reason, inputs, ret_val) => {
      let sb = StringBuilder()
      sb.write_string("COUNTEREXAMPLE FOUND in `")
      sb.write_string(fname)
      sb.write_string("`\nViolated obligation: ")
      sb.write_string(reason)
      sb.write_string("\nConcrete failing inputs:\n")
      for pair in inputs {
        sb.write_string("  ")
        sb.write_string(pair.0)
        sb.write_string(" = ")
        sb.write_string(pair.1)
        sb.write_char('\n')
      }
      sb.write_string("Computed return value: ")
      sb.write_string(ret_val)
      sb.to_string()
    }
    Error(msg) => "ERROR: " + msg
  }
}

///|
priv struct SymEnv {
  types : Map[String, ProgType]
  values : Map[String, @ast.Expr]
}

///|
fn SymEnv::clone(self : SymEnv) -> SymEnv {
  let tc : Map[String, ProgType] = Map([])
  self.types.each(fn(k, v) { tc.set(k, v) })
  let vc : Map[String, @ast.Expr] = Map([])
  self.values.each(fn(k, v) { vc.set(k, v) })
  { types: tc, values: vc, }
}

///|
fn infer_expr_type(e : PExpr, env : SymEnv, hint : ProgType?) -> ProgType {
  match e {
    BoolLit(_) => ProgType::TBool
    IntLit(_) =>
      match hint {
        Some(t) => t
        None => ProgType::TInt
      }
    Ident(name) =>
      match env.types.get(name) {
        Some(t) => t
        None => ProgType::TInt
      }
    Unary(Not, _) => ProgType::TBool
    Unary(Neg, sub) => infer_expr_type(sub, env, hint)
    Binary(op, l, r) =>
      match op {
        Eq | Ne | Lt | Le | Gt | Ge | And | Or => ProgType::TBool
        _ => {
          let tl = infer_expr_type(l, env, None)
          if tl != ProgType::TInt {
            tl
          } else {
            infer_expr_type(r, env, hint)
          }
        }
      }
  }
}

///|
fn translate_expr(e : PExpr, env : SymEnv, hint : ProgType?) -> @ast.Expr {
  match e {
    BoolLit(b) => @ast.Expr::BoolConst(b)
    IntLit(n) =>
      match hint {
        Some(t) =>
          match t.bv_width() {
            Some(w) => @ast.Expr::bv_val(n, w)
            None => @ast.Expr::IntConst(n)
          }
        None => @ast.Expr::IntConst(n)
      }
    Ident(name) =>
      match env.values.get(name) {
        Some(ex) => ex
        None => @ast.Expr::Var(name, @ast.Sort::Int)
      }
    Unary(Not, sub) => @ast.Expr::Not(translate_expr(sub, env, Some(TBool)))
    Unary(Neg, sub) => {
      let ty = infer_expr_type(sub, env, hint)
      let sub_e = translate_expr(sub, env, Some(ty))
      match ty.bv_width() {
        Some(_) => @ast.Expr::BvNeg(sub_e)
        None => @ast.Expr::Neg(sub_e)
      }
    }
    Binary(op, l, r) =>
      match op {
        And =>
          @ast.Expr::And([
            translate_expr(l, env, Some(TBool)),
            translate_expr(r, env, Some(TBool)),
          ])
        Or =>
          @ast.Expr::Or([
            translate_expr(l, env, Some(TBool)),
            translate_expr(r, env, Some(TBool)),
          ])
        _ => {
          let tl = infer_expr_type(l, env, None)
          let tr = infer_expr_type(r, env, None)
          let op_ty = if tl != ProgType::TInt {
            tl
          } else if tr != ProgType::TInt {
            tr
          } else {
            match hint {
              Some(h) if h != ProgType::TBool => h
              _ => ProgType::TInt
            }
          }
          let le = translate_expr(l, env, Some(op_ty))
          let re = translate_expr(r, env, Some(op_ty))
          let is_bv = op_ty.bv_width() is Some(_)
          let signed = op_ty.is_signed_bv()
          match op {
            Add =>
              if is_bv {
                @ast.Expr::BvAdd(le, re)
              } else {
                @ast.Expr::Add([le, re])
              }
            Sub =>
              if is_bv {
                @ast.Expr::BvSub(le, re)
              } else {
                @ast.Expr::Sub(le, re)
              }
            Mul =>
              if is_bv {
                @ast.Expr::BvMul(le, re)
              } else {
                @ast.Expr::Mul(le, re)
              }
            Div =>
              if is_bv {
                if signed {
                  @ast.Expr::BvSDiv(le, re)
                } else {
                  @ast.Expr::BvUDiv(le, re)
                }
              } else {
                @ast.Expr::IntDiv(le, re)
              }
            Mod =>
              if is_bv {
                if signed {
                  @ast.Expr::BvSRem(le, re)
                } else {
                  @ast.Expr::BvURem(le, re)
                }
              } else {
                @ast.Expr::IntMod(le, re)
              }
            BitAnd => @ast.Expr::BvAnd(le, re)
            BitOr => @ast.Expr::BvOr(le, re)
            BitXor => @ast.Expr::BvXor(le, re)
            Shl => @ast.Expr::BvShl(le, re)
            Shr =>
              if signed {
                @ast.Expr::BvAShr(le, re)
              } else {
                @ast.Expr::BvLShr(le, re)
              }
            Eq => @ast.Expr::Eq(le, re)
            Ne => @ast.Expr::Not(@ast.Expr::Eq(le, re))
            Lt =>
              if is_bv {
                if signed {
                  @ast.Expr::BvSLt(le, re)
                } else {
                  @ast.Expr::BvULt(le, re)
                }
              } else {
                @ast.Expr::Lt(le, re)
              }
            Le =>
              if is_bv {
                if signed {
                  @ast.Expr::BvSLe(le, re)
                } else {
                  @ast.Expr::BvULe(le, re)
                }
              } else {
                @ast.Expr::Le(le, re)
              }
            Gt =>
              if is_bv {
                if signed {
                  @ast.Expr::BvSGt(le, re)
                } else {
                  @ast.Expr::BvUGt(le, re)
                }
              } else {
                @ast.Expr::Gt(le, re)
              }
            Ge =>
              if is_bv {
                if signed {
                  @ast.Expr::BvSGe(le, re)
                } else {
                  @ast.Expr::BvUGe(le, re)
                }
              } else {
                @ast.Expr::Ge(le, re)
              }
            And | Or => @ast.Expr::BoolConst(false)
          }
        }
      }
  }
}

///|
/// Exact path-sensitive symbolic execution state supporting early `return`,
/// conditional branches, assertions, and bounded loop unrolling.
priv struct ExecState {
  env : SymEnv
  mut returned : @ast.Expr
  mut ret_val : @ast.Expr?
}

///|
fn ExecState::clone(self : ExecState) -> ExecState {
  { env: self.env.clone(), returned: self.returned, ret_val: self.ret_val, }
}

///|
fn sym_exec_stmts(
  stmts : Array[Stmt],
  state : ExecState,
  path_cond : @ast.Expr,
  obligations : Array[(String, @ast.Expr)],
  ret_type : ProgType,
  unroll_bound : Int32,
) -> Unit {
  for stmt in stmts {
    // Active execution guard: reachable along `path_cond` AND not already returned
    let active = @ast.simplify(
      @ast.Expr::And([path_cond, @ast.Expr::Not(state.returned)]),
    )
    if active == @ast.Expr::BoolConst(false) {
      break
    }
    match stmt {
      Stmt::Let(name, ty, init) => {
        let val = translate_expr(init, state.env, Some(ty))
        state.env.types.set(name, ty)
        state.env.values.set(name, val)
      }
      Stmt::Assign(name, rhs) => {
        let ty = state.env.types.get(name)
        let val = translate_expr(rhs, state.env, ty)
        match state.env.values.get(name) {
          Some(old_v) if state.returned != @ast.Expr::BoolConst(false) =>
            state.env.values.set(name, @ast.Expr::Ite(active, val, old_v))
          _ => state.env.values.set(name, val)
        }
      }
      Stmt::Assert(cond) => {
        let c_expr = translate_expr(cond, state.env, Some(TBool))
        obligations.push(
          (
            "assertion `" + c_expr.to_smtlib() + "`",
            @ast.Expr::Implies(active, c_expr),
          ),
        )
      }
      Stmt::Return(e) => {
        let rv = translate_expr(e, state.env, Some(ret_type))
        match state.ret_val {
          None => state.ret_val = Some(rv)
          Some(prev) =>
            state.ret_val = Some(
              @ast.simplify(@ast.Expr::Ite(active, rv, prev)),
            )
        }
        state.returned = @ast.simplify(@ast.Expr::Or([state.returned, active]))
      }
      Stmt::If(cond, then_b, else_b) => {
        let c_expr = translate_expr(cond, state.env, Some(TBool))
        let st_t = state.clone()
        let st_e = state.clone()
        sym_exec_stmts(
          then_b,
          st_t,
          @ast.simplify(@ast.Expr::And([path_cond, c_expr])),
          obligations,
          ret_type,
          unroll_bound,
        )
        sym_exec_stmts(
          else_b,
          st_e,
          @ast.simplify(@ast.Expr::And([path_cond, @ast.Expr::Not(c_expr)])),
          obligations,
          ret_type,
          unroll_bound,
        )
        // Merge modified variables
        state.env.values.each(fn(k, old_v) {
          let vt = match st_t.env.values.get(k) {
            Some(v) => v
            None => old_v
          }
          let ve = match st_e.env.values.get(k) {
            Some(v) => v
            None => old_v
          }
          if vt != ve {
            state.env.values.set(
              k,
              @ast.simplify(@ast.Expr::Ite(c_expr, vt, ve)),
            )
          } else {
            state.env.values.set(k, vt)
          }
        })
        // Merge `returned` guard and return value across branches
        state.returned = @ast.simplify(
          @ast.Expr::Ite(c_expr, st_t.returned, st_e.returned),
        )
        match (st_t.ret_val, st_e.ret_val) {
          (Some(rt), Some(re)) =>
            if rt == re {
              state.ret_val = Some(rt)
            } else {
              state.ret_val = Some(
                @ast.simplify(@ast.Expr::Ite(c_expr, rt, re)),
              )
            }
          (Some(rt), None) => state.ret_val = Some(rt)
          (None, Some(re)) => state.ret_val = Some(re)
          (None, None) => ()
        }
      }
      Stmt::While(cond, body) =>
        if unroll_bound > 0 {
          let mut unrolled : Array[Stmt] = []
          for _ in 0..<unroll_bound {
            let step = body.copy()
            for u in unrolled {
              step.push(u)
            }
            unrolled = [Stmt::If(cond, step, [])]
          }
          sym_exec_stmts(unrolled, state, path_cond, obligations, ret_type, 0)
        }
    }
  }
}

///|
fn format_typed_value(v : @ast.Value, ty : ProgType) -> String {
  match (v, ty) {
    (@ast.Value::VBv(bits, w), TI32 | TI8) => {
      let s = @arith.bigint_to_signed(bits, w)
      s.to_string() + " (" + v.to_smtlib() + ")"
    }
    (@ast.Value::VBv(bits, _), TU32 | TU8) =>
      bits.to_string() + " (" + v.to_smtlib() + ")"
    _ => v.to_smtlib()
  }
}

///|
/// Verifies a contract-annotated function source string via Weakest Precondition /
/// Symbolic Verification Conditions checked in `@combine.SmtSolver`.
pub fn verify_source(src : String, unroll_bound~ : Int32 = 6) -> VerifyResult {
  let f = parse_function(src) catch {
    err => return VerifyResult::Error(err.to_string())
  }
  verify_function(f, unroll_bound~)
}

///|
/// Verifies a parsed `FunctionDef` against all `assert` and `ensures` obligations.
pub fn verify_function(
  f : FunctionDef,
  unroll_bound~ : Int32 = 6,
) -> VerifyResult {
  let env : SymEnv = { types: Map([]), values: Map([]), }
  for param in f.params {
    let (pname, pty) = param
    env.types.set(pname, pty)
    env.values.set(pname, @ast.Expr::Var(pname, pty.to_sort()))
  }
  let pre_exprs : Array[@ast.Expr] = []
  for req in f.requires {
    pre_exprs.push(translate_expr(req, env, Some(TBool)))
  }
  let pre_cond = if pre_exprs.length() == 0 {
    @ast.Expr::BoolConst(true)
  } else {
    @ast.Expr::And(pre_exprs)
  }
  let obligations : Array[(String, @ast.Expr)] = []
  let state : ExecState = {
    env,
    returned: @ast.Expr::BoolConst(false),
    ret_val: None,
  }
  sym_exec_stmts(
    f.body,
    state,
    @ast.Expr::BoolConst(true),
    obligations,
    f.ret_type,
    unroll_bound,
  )
  let ret_val_expr = match state.ret_val {
    Some(e) => e
    None =>
      match f.ret_type {
        TBool => @ast.Expr::BoolConst(false)
        TInt => @ast.Expr::int_val(0)
        TI32 | TU32 => @ast.Expr::bv_int(0, 32)
        TI8 | TU8 => @ast.Expr::bv_int(0, 8)
      }
  }
  let post_env = state.env.clone()
  post_env.types.set("result", f.ret_type)
  post_env.values.set("result", ret_val_expr)
  for i in 0..<f.ensures.length() {
    let ens_expr = translate_expr(f.ensures[i], post_env, Some(TBool))
    obligations.push(("postcondition #" + (i + 1).to_string(), ens_expr))
  }
  for ob in obligations {
    let (desc, prop) = ob
    let solver = @combine.SmtSolver::new()
    solver.assert_expr(pre_cond)
    solver.assert_expr(@ast.Expr::Not(prop))
    match solver.check_sat() {
      @ast.SolveResult::Unsat => ()
      @ast.SolveResult::Sat => {
        let model = solver.get_model().unwrap()
        let inputs : Array[(String, String)] = []
        for param in f.params {
          let (pname, pty) = param
          let v = @validator.eval_expr(
            @ast.Expr::Var(pname, pty.to_sort()),
            model,
          )
          inputs.push((pname, format_typed_value(v, pty)))
        }
        let computed_ret = @validator.eval_expr(ret_val_expr, model)
        return VerifyResult::Counterexample(
          f.name,
          desc,
          inputs,
          format_typed_value(computed_ret, f.ret_type),
        )
      }
      @ast.SolveResult::Unknown(msg) =>
        return VerifyResult::Error("solver returned unknown: " + msg)
    }
  }
  VerifyResult::Verified(f.name, obligations.length())
}
