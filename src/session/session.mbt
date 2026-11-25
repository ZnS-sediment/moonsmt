///|
/// Stateful SMT-LIB 2.6 Script Execution Engine with OMT support.
///
/// Executes full `.smt2` scripts command-by-command, maintaining declaration
/// scopes (`push`/`pop`), optimization objectives (`maximize`/`minimize`),
/// last model, UNSAT cores, and formatted SMT-LIB 2.6 responses.
pub struct Session {
  priv elab : @smtlib.Elaborator
  priv solver : @combine.SmtSolver
  priv objectives : Array[(@ast.Expr, @omt.OptDirection)]
  priv obj_scope_marks : Array[Int32]
  priv mut last_model : @ast.Model?
  priv mut last_result : @ast.SolveResult?
  priv last_opt_summary : Array[String]
}

///|
pub fn Session::last_solve_result(self : Session) -> @ast.SolveResult? {
  self.last_result
}

///|
pub fn Session::opt_summary(self : Session) -> Array[String] {
  self.last_opt_summary.copy()
}

///|
pub fn Session::new() -> Session {
  {
    elab: @smtlib.Elaborator::new(),
    solver: @combine.SmtSolver::new(),
    objectives: [],
    obj_scope_marks: [],
    last_model: None,
    last_result: None,
    last_opt_summary: [],
  }
}

///|
pub fn Session::reset(self : Session) -> Unit {
  self.elab.reset()
  self.solver.reset()
  self.objectives.clear()
  self.obj_scope_marks.clear()
  self.last_model = None
  self.last_result = None
  self.last_opt_summary.clear()
}

///|
/// Executes a single elaborated `@smtlib.Command`, returning optional output line(s).
pub fn Session::exec_command(self : Session, cmd : @smtlib.Command) -> String? {
  match cmd {
    @smtlib.Command::SetLogic(_) | @smtlib.Command::SetInfo(_, _) => None
    @smtlib.Command::SetOption(key, val) => {
      if key == "produce-unsat-cores" {
        self.solver.set_produce_unsat_cores(val == "true")
      } else if key == "validate-models" {
        self.solver.set_validate_models(val == "true")
      }
      None
    }
    @smtlib.Command::DeclareSort(_, _)
    | @smtlib.Command::DefineSort(_, _, _)
    | @smtlib.Command::DeclareConst(_, _)
    | @smtlib.Command::DeclareFun(_, _, _)
    | @smtlib.Command::DefineFun(_, _, _, _) => None
    @smtlib.Command::Assert(expr, name) => {
      self.solver.assert_expr(expr, name~)
      None
    }
    @smtlib.Command::Push(n) => {
      for _ in 0..<n {
        self.solver.push()
        self.obj_scope_marks.push(self.objectives.length())
      }
      None
    }
    @smtlib.Command::Pop(n) => {
      for _ in 0..<n {
        self.solver.pop()
        match self.obj_scope_marks.pop() {
          Some(mark) => self.objectives.truncate(mark)
          None => ()
        }
      }
      None
    }
    @smtlib.Command::Maximize(e) => {
      self.objectives.push((e, @omt.OptDirection::Maximize))
      None
    }
    @smtlib.Command::Minimize(e) => {
      self.objectives.push((e, @omt.OptDirection::Minimize))
      None
    }
    @smtlib.Command::CheckSat => {
      self.last_opt_summary.clear()
      if self.objectives.length() > 0 {
        match @omt.optimize_lex(self.solver, self.objectives) {
          @omt.OptResult::Optimal(val, model) => {
            self.last_result = Some(@ast.SolveResult::Sat)
            self.last_model = Some(model)
            self.last_opt_summary.push(
              "; optimal objective = " + val.to_smtlib(),
            )
            Some("sat\n; optimal objective = " + val.to_smtlib())
          }
          @omt.OptResult::Unbounded(model) => {
            self.last_result = Some(@ast.SolveResult::Sat)
            self.last_model = Some(model)
            Some("sat\n; objective unbounded")
          }
          @omt.OptResult::Unsat => {
            self.last_result = Some(@ast.SolveResult::Unsat)
            self.last_model = None
            Some("unsat")
          }
          @omt.OptResult::Unknown(reason) => {
            self.last_result = Some(@ast.SolveResult::Unknown(reason))
            self.last_model = None
            Some("unknown ; " + reason)
          }
        }
      } else {
        let res = self.solver.check_sat()
        self.last_result = Some(res)
        self.last_model = self.solver.get_model()
        Some(res.to_string())
      }
    }
    @smtlib.Command::CheckSatAssuming(assumps) => {
      let res = self.solver.check_sat_assuming(assumps)
      self.last_result = Some(res)
      self.last_model = self.solver.get_model()
      Some(res.to_string())
    }
    @smtlib.Command::GetModel =>
      match self.last_model {
        Some(m) => Some(m.to_smtlib())
        None => Some("(error \"model is not available\")")
      }
    @smtlib.Command::GetValue(terms) =>
      match self.last_model {
        Some(m) => {
          let sb = StringBuilder()
          sb.write_char('(')
          for i in 0..<terms.length() {
            if i > 0 {
              sb.write_char(' ')
            }
            let val = @validator.eval_expr(terms[i], m)
            sb.write_char('(')
            sb.write_string(terms[i].to_smtlib())
            sb.write_char(' ')
            sb.write_string(val.to_smtlib())
            sb.write_char(')')
          }
          sb.write_char(')')
          Some(sb.to_string())
        }
        None => Some("(error \"model is not available\")")
      }
    @smtlib.Command::GetUnsatCore => {
      let core = self.solver.get_unsat_core()
      let sb = StringBuilder()
      sb.write_char('(')
      for i in 0..<core.length() {
        if i > 0 {
          sb.write_char(' ')
        }
        sb.write_string(core[i])
      }
      sb.write_char(')')
      Some(sb.to_string())
    }
    @smtlib.Command::GetAssertions => {
      let asrts = self.solver.get_assertions()
      let sb = StringBuilder()
      sb.write_char('(')
      for i in 0..<asrts.length() {
        if i > 0 {
          sb.write_char('\n')
        }
        sb.write_string(asrts[i].to_smtlib())
      }
      sb.write_char(')')
      Some(sb.to_string())
    }
    @smtlib.Command::Echo(msg) => Some("\"" + msg + "\"")
    @smtlib.Command::Reset => {
      self.reset()
      None
    }
    @smtlib.Command::ResetAssertions => {
      self.solver.reset()
      self.objectives.clear()
      self.obj_scope_marks.clear()
      self.last_model = None
      None
    }
    @smtlib.Command::Exit => None
  }
}

///|
/// Parses and executes an entire SMT-LIB 2.6 script, returning concatenated
/// solver output lines (or formatted error diagnostic).
pub fn Session::run_script(self : Session, script : String) -> String {
  let outputs : Array[String] = []
  let sexprs = @smtlib.parse_sexprs(script) catch {
    err => return "(error \"" + err.to_string() + "\")"
  }
  for s in sexprs {
    let cmd = self.elab.elab_command(s) catch {
      err => return "(error \"" + err.to_string() + "\")"
    }
    if cmd == @smtlib.Command::Exit {
      break
    }
    match self.exec_command(cmd) {
      Some(out) => outputs.push(out)
      None => ()
    }
  }
  let sb = StringBuilder()
  for i in 0..<outputs.length() {
    if i > 0 {
      sb.write_char('\n')
    }
    sb.write_string(outputs[i])
  }
  sb.to_string()
}

///|
/// Convenience one-shot helper executing an SMT-LIB 2.6 script in a fresh session.
pub fn run_smt2(script : String) -> String {
  Session::new().run_script(script)
}
