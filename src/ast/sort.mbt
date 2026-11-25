///|
/// Multi-sorted SMT-LIB 2.6 type system.
#derive(Eq, Hash, Debug)
pub(all) enum Sort {
  Bool
  Int
  Real
  BitVec(Int32)
  Array(Sort, Sort)
  Uninterpreted(String)
}

///|
pub fn Sort::is_numeric(self : Sort) -> Bool {
  match self {
    Int | Real => true
    _ => false
  }
}

///|
pub fn Sort::is_bv(self : Sort) -> Bool {
  match self {
    BitVec(_) => true
    _ => false
  }
}

///|
pub fn Sort::bv_width(self : Sort) -> Int32? {
  match self {
    BitVec(w) => Some(w)
    _ => None
  }
}

///|
pub fn Sort::to_smtlib(self : Sort) -> String {
  match self {
    Bool => "Bool"
    Int => "Int"
    Real => "Real"
    BitVec(w) => "(_ BitVec " + w.to_string() + ")"
    Array(idx, elem) =>
      "(Array " + idx.to_smtlib() + " " + elem.to_smtlib() + ")"
    Uninterpreted(name) => name
  }
}

///|
pub impl Show for Sort with fn output(self : Sort, logger : &Logger) -> Unit {
  logger.write_string(self.to_smtlib())
}

///|
pub fn Sort::to_string(self : Sort) -> String {
  self.to_smtlib()
}

///|
/// Uninterpreted function signature declaration.
#derive(Eq, Hash, Debug)
pub(all) struct FuncDecl {
  name : String
  params : Array[Sort]
  ret : Sort
}

///|
pub fn FuncDecl::new(
  name : String,
  params : Array[Sort],
  ret : Sort,
) -> FuncDecl {
  { name, params, ret, }
}
