///|
/// Concrete semantic values produced in satisfying models.
#derive(Eq, Debug)
pub(all) enum Value {
  VBool(Bool)
  VInt(BigInt)
  VReal(@arith.Rational)
  VBv(BigInt, Int32) // unsigned value in [0, 2^width - 1], width
  VUninterp(String, Int32) // (sort_name, domain_element_id)
  VArray(Sort, Sort, Array[(Value, Value)], Value) // (idx_sort, elem_sort, entries, default)
}

///|
pub fn Value::sort(self : Value) -> Sort {
  match self {
    VBool(_) => Sort::Bool
    VInt(_) => Sort::Int
    VReal(_) => Sort::Real
    VBv(_, w) => Sort::BitVec(w)
    VUninterp(s, _) => Sort::Uninterpreted(s)
    VArray(idx, elem, _, _) => Sort::Array(idx, elem)
  }
}

///|
pub fn Value::default_for_sort(s : Sort) -> Value {
  match s {
    Bool => VBool(false)
    Int => VInt(0N)
    Real => VReal(@arith.Rational::zero())
    BitVec(w) => VBv(0N, w)
    Uninterpreted(name) => VUninterp(name, 0)
    Array(idx, elem) => VArray(idx, elem, [], Value::default_for_sort(elem))
  }
}

///|
pub fn Value::to_smtlib(self : Value) -> String {
  match self {
    VBool(true) => "true"
    VBool(false) => "false"
    VInt(n) =>
      if n < 0N {
        "(- " + (-n).to_string() + ")"
      } else {
        n.to_string()
      }
    VReal(r) => r.to_smtlib()
    VBv(v, w) => format_bv_literal(v, w)
    VUninterp(s, id) => s + "!val!" + id.to_string()
    VArray(idx_s, elem_s, entries, default_val) => {
      let arr_s = Sort::Array(idx_s, elem_s)
      let mut acc = "((as const " +
        arr_s.to_smtlib() +
        ") " +
        default_val.to_smtlib() +
        ")"
      for pair in entries {
        let (k, v) = pair
        acc = "(store " + acc + " " + k.to_smtlib() + " " + v.to_smtlib() + ")"
      }
      acc
    }
  }
}

///|
pub impl Show for Value with fn output(self : Value, logger : &Logger) -> Unit {
  logger.write_string(self.to_smtlib())
}

///|
pub fn Value::to_string(self : Value) -> String {
  self.to_smtlib()
}

///|
/// Finite partial-table interpretation of an uninterpreted function.
#derive(Eq, Debug)
pub struct FuncInterp {
  param_sorts : Array[Sort]
  ret_sort : Sort
  entries : Array[(Array[Value], Value)]
  default_val : Value
}

///|
pub fn FuncInterp::new(
  param_sorts : Array[Sort],
  ret_sort : Sort,
  entries : Array[(Array[Value], Value)],
  default_val : Value,
) -> FuncInterp {
  { param_sorts, ret_sort, entries, default_val, }
}

///|
pub fn FuncInterp::eval(self : FuncInterp, args : Array[Value]) -> Value {
  for entry in self.entries {
    let (k, v) = entry
    if k == args {
      return v
    }
  }
  self.default_val
}

///|
pub fn FuncInterp::to_smtlib(self : FuncInterp, name : String) -> String {
  let sb = StringBuilder()
  sb.write_string("  (define-fun ")
  sb.write_string(name)
  sb.write_string(" (")
  for i in 0..<self.param_sorts.length() {
    if i > 0 {
      sb.write_char(' ')
    }
    sb.write_string("(x!")
    sb.write_string(i.to_string())
    sb.write_char(' ')
    sb.write_string(self.param_sorts[i].to_smtlib())
    sb.write_char(')')
  }
  sb.write_string(") ")
  sb.write_string(self.ret_sort.to_smtlib())
  sb.write_char('\n')
  let mut body = self.default_val.to_smtlib()
  let mut idx = self.entries.length()
  while idx > 0 {
    idx -= 1
    let (args, res) = self.entries[idx]
    let cond = if args.length() == 1 {
      "(= x!0 " + args[0].to_smtlib() + ")"
    } else {
      let c_sb = StringBuilder()
      c_sb.write_string("(and")
      for j in 0..<args.length() {
        c_sb.write_string(" (= x!")
        c_sb.write_string(j.to_string())
        c_sb.write_char(' ')
        c_sb.write_string(args[j].to_smtlib())
        c_sb.write_char(')')
      }
      c_sb.write_char(')')
      c_sb.to_string()
    }
    body = "(ite " + cond + " " + res.to_smtlib() + " " + body + ")"
  }
  sb.write_string("    ")
  sb.write_string(body)
  sb.write_string(")")
  sb.to_string()
}

///|
/// Satisfying model mapping constants and uninterpreted functions to concrete values.
#derive(Debug)
pub struct Model {
  consts : Map[String, Value]
  funcs : Map[String, FuncInterp]
}

///|
pub fn Model::empty() -> Model {
  { consts: Map([]), funcs: Map([]), }
}

///|
pub fn Model::set_const(self : Model, name : String, value : Value) -> Unit {
  self.consts.set(name, value)
}

///|
pub fn Model::get_const(self : Model, name : String) -> Value? {
  self.consts.get(name)
}

///|
pub fn Model::set_func(
  self : Model,
  name : String,
  interp : FuncInterp,
) -> Unit {
  self.funcs.set(name, interp)
}

///|
pub fn Model::get_func(self : Model, name : String) -> FuncInterp? {
  self.funcs.get(name)
}

///|
/// Formats the model in canonical SMT-LIB 2.6 `(model ...)` syntax.
pub fn Model::to_smtlib(self : Model) -> String {
  let sb = StringBuilder()
  sb.write_string("(\n")
  let const_names : Array[String] = []
  self.consts.each(fn(k, _v) { const_names.push(k) })
  const_names.sort()
  for name in const_names {
    match self.consts.get(name) {
      Some(val) => {
        sb.write_string("  (define-fun ")
        sb.write_string(name)
        sb.write_string(" () ")
        sb.write_string(val.sort().to_smtlib())
        sb.write_char(' ')
        sb.write_string(val.to_smtlib())
        sb.write_string(")\n")
      }
      None => ()
    }
  }
  let func_names : Array[String] = []
  self.funcs.each(fn(k, _v) { func_names.push(k) })
  func_names.sort()
  for name in func_names {
    match self.funcs.get(name) {
      Some(interp) => {
        sb.write_string(interp.to_smtlib(name))
        sb.write_char('\n')
      }
      None => ()
    }
  }
  sb.write_char(')')
  sb.to_string()
}

///|
pub impl Show for Model with fn output(self : Model, logger : &Logger) -> Unit {
  logger.write_string(self.to_smtlib())
}

///|
pub fn Model::to_string(self : Model) -> String {
  self.to_smtlib()
}

///|
/// Outcome of an SMT satisfiability query.
#derive(Eq, Debug)
pub(all) enum SolveResult {
  Sat
  Unsat
  Unknown(String)
}

///|
pub impl Show for SolveResult with fn output(
  self : SolveResult,
  logger : &Logger,
) -> Unit {
  match self {
    Sat => logger.write_string("sat")
    Unsat => logger.write_string("unsat")
    Unknown(reason) => {
      logger.write_string("unknown")
      if reason.length() > 0 {
        logger.write_string(" (")
        logger.write_string(reason)
        logger.write_char(')')
      }
    }
  }
}

///|
pub fn SolveResult::to_string(self : SolveResult) -> String {
  Show::to_string(self)
}
