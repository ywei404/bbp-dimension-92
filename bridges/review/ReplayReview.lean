import Lean
import Lean.Replay

open Lean
unsafe def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Pass the module names in import order.")
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `I180All}] {} fun env => do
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


    let names : List Name := [`BBP.Prime13.GenLocal.local_chain_bound,
      `BBP.Prime13.GenLocal.paper_maximal_product,
      `BBP.Prime13.GenLocal.paper_local_test,
      `BBP.GridEstimate.inversion,
      `BBP.GridEstimate.parseval,
      `BBP.GridEstimate.support,
      `BBP.GridEstimate.multiplicities,
      `BBP.GridEstimate.estimate,
      `BBP.Prime13.retained_constants,
      `BBP.Prime13.paper_fourier,
      `BBP.Prime13.endpoint_form,
      `BBP.Upper.QReduction.positive_apply,
      `BBP.Upper.QReduction.monic_local,
      `BBP.Upper.QReduction.paper_nullity,
      `BBP.Upper.QReduction.fermat_quotient,
      `BBP.Upper.QReduction.logarithm_coefficients,
      `BBP.Upper.QReduction.action_exists,
      `BBP.LocalTable.catalan,
      `BBP.LocalTable.clausen,
      `BBP.LocalTable.traces_2,
      `BBP.LocalTable.row2_1_even,
      `BBP.LocalTable.row2_1_odd,
      `BBP.LocalTable.row2_2_even,
      `BBP.LocalTable.row2_2_odd,
      `BBP.LocalTable.row2_3_even,
      `BBP.LocalTable.row2_3_odd,
      `BBP.LocalTable.row2_4_even,
      `BBP.LocalTable.row2_4_odd,
      `BBP.LocalTable.row2_5_even,
      `BBP.LocalTable.row2_5_odd,
      `BBP.LocalTable.row2_6_even,
      `BBP.LocalTable.row2_6_odd,
      `BBP.LocalTable.row2_7_even,
      `BBP.LocalTable.row2_7_odd,
      `BBP.LocalTable.traces_3,
      `BBP.LocalTable.row3_1_even,
      `BBP.LocalTable.row3_1_odd,
      `BBP.LocalTable.row3_2_even,
      `BBP.LocalTable.row3_2_odd,
      `BBP.LocalTable.traces_32,
      `BBP.LocalTable.row32_1_even,
      `BBP.LocalTable.row32_1_odd,
      `BBP.LocalTable.row32_2_even,
      `BBP.LocalTable.row32_2_odd,
      `BBP.LocalTable.traces_43,
      `BBP.LocalTable.row43_1_even,
      `BBP.LocalTable.row43_1_odd,
      `BBP.LocalTable.trace_identity,
      `BBP.LocalTable.local_expansion,
      `BBP.LocalTable.analytic,
      `BBP.LocalTable.enumerates,
      `BBP.LocalTable.even_projection,
      `BBP.LocalTable.odd_projection,
      `BBP.LocalTable.good_o2_1,
      `BBP.LocalTable.good_o2_2,
      `BBP.LocalTable.good_o2_3,
      `BBP.LocalTable.good_o2_4,
      `BBP.LocalTable.good_o2_5,
      `BBP.LocalTable.good_o2_6,
      `BBP.LocalTable.good_o2_7,
      `BBP.LocalTable.good_o3_1,
      `BBP.LocalTable.good_o3_2,
      `BBP.LocalTable.good_o3_3,
      `BBP.LocalTable.good_o32_1,
      `BBP.LocalTable.good_o32_2,
      `BBP.LocalTable.good_o43_1,
      `BBP.LocalTable.good_o43_2,
      `BBP.LocalTable.value_row2_1_even,
      `BBP.LocalTable.value_row2_1_odd,
      `BBP.LocalTable.value_row2_2_even,
      `BBP.LocalTable.value_row2_2_odd,
      `BBP.LocalTable.value_row2_3_even,
      `BBP.LocalTable.value_row2_3_odd,
      `BBP.LocalTable.value_row2_4_even,
      `BBP.LocalTable.value_row2_4_odd,
      `BBP.LocalTable.value_row2_5_even,
      `BBP.LocalTable.value_row2_5_odd,
      `BBP.LocalTable.value_row2_6_even,
      `BBP.LocalTable.value_row2_6_odd,
      `BBP.LocalTable.value_row2_7_even,
      `BBP.LocalTable.value_row2_7_odd,
      `BBP.LocalTable.value_row3_1_even,
      `BBP.LocalTable.value_row3_1_odd,
      `BBP.LocalTable.value_row3_2_even,
      `BBP.LocalTable.value_row3_2_odd,
      `BBP.LocalTable.value_row32_1_even,
      `BBP.LocalTable.value_row32_1_odd,
      `BBP.LocalTable.value_row32_2_even,
      `BBP.LocalTable.value_row32_2_odd,
      `BBP.LocalTable.value_row43_1_even,
      `BBP.LocalTable.value_row43_1_odd,
      `BBP.LogIntegrals.paper_arguments,
      `BBP.LogIntegrals.full_block,
      `BBP.LogIntegrals.complex_identity,
      `BBP.LogIntegrals.integral_Z8,
      `BBP.LogIntegrals.integral_ZR,
      `BBP.LogIntegrals.integral_ZI,
      `BBP.Period.tests_and_classification,
      `BBP.Period.smooth_and_split,
      `BBP.Period.Family.via_relative_models,
      `BBP.Period.Family.via_preprint,
      `BBP.Prime13.canonical_grid_check,
      `BBP.Prime13.canonical_support_check,
      `BBP.Prime13.orbit_one,
      `BBP.Prime13.orbit_four,
      `BBP.Prime13.orbit_six,
      `BBP.Prime13.orbit_twelve,
      `BBP.Prime13.orbit_twenty,
      `BBP.Prime13.realized_small_iff,
      `BBP.Upper.QReduction.radicand_spec,
      `BBP.Upper.QReduction.character_lift,
      `BBP.Upper.QReduction.prescribed_action,
      `BBP.Upper.QReduction.kronecker_nullity]
    for name in names do
      let some (.thmInfo _) := base.find? name | throw (IO.userError s!"Missing theorem {name}")
    IO.println s!"PASS recovered {names.length} theorems"
