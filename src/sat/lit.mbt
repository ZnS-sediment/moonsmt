///|
/// Compact integer-encoded propositional literal (`code = 2 * var + sign`).
///
/// Positive literal of variable `v` has `code = 2 * v`;
/// Negated literal `~v` has `code = 2 * v + 1`.
#derive(Eq, Hash, Debug)
pub struct Lit {
  code : Int32
}

///|
pub fn Lit::pos(var_id : Int32) -> Lit {
  { code: var_id << 1, }
}

///|
pub fn Lit::neg(var_id : Int32) -> Lit {
  { code: (var_id << 1) | 1, }
}

///|
pub fn Lit::from_var(var_id : Int32, negated : Bool) -> Lit {
  if negated {
    Lit::neg(var_id)
  } else {
    Lit::pos(var_id)
  }
}

///|
pub fn Lit::var_id(self : Lit) -> Int32 {
  self.code >> 1
}

///|
pub fn Lit::is_neg(self : Lit) -> Bool {
  (self.code & 1) == 1
}

///|
pub fn Lit::not_lit(self : Lit) -> Lit {
  { code: self.code ^ 1, }
}

///|
pub impl Show for Lit with fn output(self : Lit, logger : &Logger) -> Unit {
  if self.is_neg() {
    logger.write_char('~')
  }
  logger.write_char('x')
  logger.write_string(self.var_id().to_string())
}

///|
pub fn Lit::to_string(self : Lit) -> String {
  Show::to_string(self)
}

///|
/// Three-valued boolean assignment state for SAT variables.
#derive(Eq, Debug)
pub(all) enum LBool {
  True
  False
  Undef
}

///|
/// Result of a propositional CDCL search.
#derive(Eq, Debug)
pub(all) enum SatResult {
  Sat
  Unsat
}

///|
/// Solver performance counters exposed for profiling and benchmarking.
#derive(Eq, Debug)
pub(all) struct SatStats {
  mut decisions : Int32
  mut propagations : Int32
  mut conflicts : Int32
  mut restarts : Int32
  mut learned_clauses : Int32
  mut glue_clauses : Int32
}

///|
pub fn SatStats::new() -> SatStats {
  {
    decisions: 0,
    propagations: 0,
    conflicts: 0,
    restarts: 0,
    learned_clauses: 0,
    glue_clauses: 0,
  }
}

///|
priv struct Clause {
  lits : Array[Lit]
  learnt : Bool
  mut lbd : Int32
}
