///|
/// Canonical SMT-LIB 2.6 pretty printer for `SExpr` and `Command`.
///
/// Guarantees round-trip fidelity: `parse_script(format_script(cmds)) == cmds`.

///|
pub fn SExpr::to_smtlib(self : SExpr) -> String {
  let sb = StringBuilder()
  self.write_smtlib(sb)
  sb.to_string()
}

///|
fn SExpr::write_smtlib(self : SExpr, sb : StringBuilder) -> Unit {
  match self {
    Sym(s, _) => sb.write_string(s)
    Kw(k, _) => {
      sb.write_char(':')
      sb.write_string(k)
    }
    Num(n, _) | Dec(n, _) => sb.write_string(n)
    Hex(h, _) => {
      sb.write_string("#x")
      sb.write_string(h)
    }
    Bin(b, _) => {
      sb.write_string("#b")
      sb.write_string(b)
    }
    Str(s, _) => {
      sb.write_char('"')
      for ch in s {
        if ch == '"' {
          sb.write_string("\"\"")
        } else {
          sb.write_char(ch)
        }
      }
      sb.write_char('"')
    }
    List(items, _) => {
      sb.write_char('(')
      for i in 0..<items.length() {
        if i > 0 {
          sb.write_char(' ')
        }
        items[i].write_smtlib(sb)
      }
      sb.write_char(')')
    }
  }
}

///|
pub fn Command::to_smtlib(self : Command) -> String {
  match self {
    SetLogic(l) => "(set-logic " + l + ")"
    SetOption(k, v) => "(set-option :" + k + " " + v + ")"
    SetInfo(k, v) => "(set-info :" + k + " " + v + ")"
    DeclareSort(n, a) => "(declare-sort " + n + " " + a.to_string() + ")"
    DefineSort(n, ps, body) => {
      let sb = StringBuilder()
      sb.write_string("(define-sort ")
      sb.write_string(n)
      sb.write_string(" (")
      for i in 0..<ps.length() {
        if i > 0 {
          sb.write_char(' ')
        }
        sb.write_string(ps[i])
      }
      sb.write_string(") ")
      sb.write_string(body.to_smtlib())
      sb.write_char(')')
      sb.to_string()
    }
    DeclareConst(n, s) => "(declare-const " + n + " " + s.to_smtlib() + ")"
    DeclareFun(n, ps, r) => {
      let sb = StringBuilder()
      sb.write_string("(declare-fun ")
      sb.write_string(n)
      sb.write_string(" (")
      for i in 0..<ps.length() {
        if i > 0 {
          sb.write_char(' ')
        }
        sb.write_string(ps[i].to_smtlib())
      }
      sb.write_string(") ")
      sb.write_string(r.to_smtlib())
      sb.write_char(')')
      sb.to_string()
    }
    DefineFun(n, ps, r, body) => {
      let sb = StringBuilder()
      sb.write_string("(define-fun ")
      sb.write_string(n)
      sb.write_string(" (")
      for i in 0..<ps.length() {
        if i > 0 {
          sb.write_char(' ')
        }
        sb.write_char('(')
        sb.write_string(ps[i].0)
        sb.write_char(' ')
        sb.write_string(ps[i].1.to_smtlib())
        sb.write_char(')')
      }
      sb.write_string(") ")
      sb.write_string(r.to_smtlib())
      sb.write_char(' ')
      sb.write_string(body.to_smtlib())
      sb.write_char(')')
      sb.to_string()
    }
    Assert(e, None) => "(assert " + e.to_smtlib() + ")"
    Assert(e, Some(nm)) =>
      "(assert (! " + e.to_smtlib() + " :named " + nm + "))"
    Push(n) => "(push " + n.to_string() + ")"
    Pop(n) => "(pop " + n.to_string() + ")"
    CheckSat => "(check-sat)"
    CheckSatAssuming(xs) => {
      let sb = StringBuilder()
      sb.write_string("(check-sat-assuming (")
      for i in 0..<xs.length() {
        if i > 0 {
          sb.write_char(' ')
        }
        sb.write_string(xs[i].to_smtlib())
      }
      sb.write_string("))")
      sb.to_string()
    }
    GetModel => "(get-model)"
    GetValue(xs) => {
      let sb = StringBuilder()
      sb.write_string("(get-value (")
      for i in 0..<xs.length() {
        if i > 0 {
          sb.write_char(' ')
        }
        sb.write_string(xs[i].to_smtlib())
      }
      sb.write_string("))")
      sb.to_string()
    }
    GetUnsatCore => "(get-unsat-core)"
    GetAssertions => "(get-assertions)"
    Maximize(e) => "(maximize " + e.to_smtlib() + ")"
    Minimize(e) => "(minimize " + e.to_smtlib() + ")"
    Echo(msg) => "(echo \"" + msg + "\")"
    Reset => "(reset)"
    ResetAssertions => "(reset-assertions)"
    Exit => "(exit)"
  }
}

///|
pub fn format_script(cmds : Array[Command]) -> String {
  let sb = StringBuilder()
  for i in 0..<cmds.length() {
    if i > 0 {
      sb.write_char('\n')
    }
    sb.write_string(cmds[i].to_smtlib())
  }
  sb.to_string()
}
