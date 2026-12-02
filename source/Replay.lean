import Lean.Replay

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let project ← importModules #[{module := `ArithmeticAdditive}] {} 0
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut excluded := 0
  for (name, info) in project.constants.toList do
    unless base.contains name do
      if let .axiomInfo _ := info then
        throw <| IO.userError s!"Unexpected project axiom {name}"
      if info.isUnsafe || info.isPartial then
        excluded := excluded + 1
      else
        decls := decls.insert name info
  let checked ← Environment.replay decls base
  for name in [`ArithmeticAdditive.scaled_value, `ArithmeticAdditive.arithmetic_value,
               `ArithmeticAdditive.zero_iff_options, `ArithmeticAdditive.figure17,
               `ArithmeticAdditive.zero_decomposition, `ArithmeticAdditive.index_injective,
               `ArithmeticAdditive.zero_iff_index, `ArithmeticAdditive.interior_period_iff,
               `ArithmeticAdditive.period_basis] do
    unless checked.contains name do throw <| IO.userError s!"Missing {name}"
  IO.println s!"Kernel replay: {decls.size} safe, total declarations; {excluded} unsafe/partial declarations skipped."
  IO.println "Fresh base: Init and Std. Project axioms: 0. All nine designated theorems present."
