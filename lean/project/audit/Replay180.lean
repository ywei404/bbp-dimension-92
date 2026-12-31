import Lean
import Lean.Replay

/-! Replay only the new supplementary declarations on top of the
verified earlier environment. This is an audit utility, never imported
by a proof. Use the same Lean toolchain that created the object files. -/
open Lean

/-! Audit the transitive kernel dependencies of the new proof. -/
def dependencies180 (env : Lean.Kernel.Environment) (entry : Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut todo : List Name := [entry]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throw (IO.userError s!"Missing declaration {n}")
      for dep in ci.getUsedConstantsAsSet do
        if !seen.contains dep then todo := dep :: todo
  return seen

def audit180 (env : Lean.Kernel.Environment) : IO Unit := do
  let chain ← dependencies180 env `BBP.I180.cubic_difference
  let required := [`BBP.I180.selected_values, `BBP.I180.select180, `BBP.I180.lattice180,
    `BBP.Pent.certificate34, `BBP.I180.productG, `BBP.I180.G_interval, `BBP.I180.T_intervals,
    `BBP.I180.tailG, `BBP.I180.tailT, `BBP.I180.evalG180, `BBP.I180.evalT180,
    `BBP.I180.finiteChecks, `BBP.I180.pair_eval, `BBP.I180.pi_bounds,
    `BBP.I180.machin, `BBP.I180.real_bound, `BBP.I180.pair_bound]
  let forbidden := [`BBP.Abel.exact_values, `BBP.Abel.printed_enclosures,
    `BBP.Abel.first_moment, `BBP.Abel.third_moment, `BBP.Abel.real_moment,
    `BBP.Abel.exp_moment, `BBP.Abel.select_integer, `BBP.Abel.lattice,
    `BBP.Evaluations.Nine.both9, `BBP.Evaluations.d9_sum, `BBP.Evaluations.d10_sum,
    `sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat]
  for n in required do
    unless chain.contains n do throw <| IO.userError s!"Missing dependency {n}"
    IO.println s!"USES {n}"
  for n in forbidden do
    if chain.contains n then throw <| IO.userError s!"Forbidden dependency {n}"
    IO.println s!"EXCLUDES {n}"
  let bounds ← dependencies180 env `BBP.I180.T_intervals
  for n in [`BBP.I180.selected_values, `BBP.I180.lattice180, `BBP.Pent.certificate34] do
    if bounds.contains n then throw <| IO.userError s!"Unexpected dependency of the interval {n}"
  IO.println "PASS independent interval proof"

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Pass the module names in import order.")
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `BBPFinal}, {module := `Mathlib}] {} fun env => do
    let mut base := env.toKernelEnv
    let mut total := 0
    for arg in args do
      let path ← findOLean arg.toName
      let sections ← readModuleDataParts #[path]
      if h : 0 < sections.size then
        let data := sections[0].1
        let mut fresh : Std.HashMap Name ConstantInfo := {}
        for key in data.constNames, value in data.constants do
          if value.isUnsafe || value.isPartial then continue
          if let .axiomInfo _ := value then
            throw <| IO.userError s!"Unexpected axiom {key}"
          fresh := fresh.insert key value
        base ← base.replay fresh
        total := total + fresh.size
        IO.println s!"PASS {arg} {fresh.size}"
      else
        throw <| IO.userError s!"No module data for {arg}"
    IO.println s!"Kernel replay passed for {args.length} modules and {total} constant entries."
    audit180 base
