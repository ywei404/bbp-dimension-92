import Lean
import Lean.Replay

/-! Replay only the new supplementary declarations on top of the
verified earlier environment. This is an audit utility, never imported
by a proof. Use the same Lean toolchain that created the object files. -/
open Lean

unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Pass the module names in import order.")
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `BBPPeriod}, {module := `Mathlib}] {} fun env => do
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
