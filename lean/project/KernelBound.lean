import SharpConclusion
import KernelModel

/-! # Applying the verified modular rank eleven certificate -/

noncomputable section
namespace BBP.SmallKernel
open Module Polynomial Finset BBP.Transform BBP.Prime13 BBP.Prime13.Small.Orbit
open BBP.Upper BBP.Upper.Mod BBP.Upper.Endpoint BBP.Upper.Sheets
open BBP.Upper.QReduction BBP.Upper.QReduction.Projections
set_option maxHeartbeats 480000
set_option maxRecDepth 16384

private theorem grid_mem : (⟨1,60,24,small21⟩ : Small.Orbit.Grid) ∈ support21 := by
  exact List.mem_cons_self

private theorem dim_via_cert (c : Cert) (hc : c ∈ family21)
    (hu : c.U = 2) (hv : c.V = 1) (hh : c.h = 1) (he : c.E = 60)
    (hq : c.q = 1009) (hd : c.D = 24) (hr : c.r = 11) :
    finrank ℚ admissible ≤ 13 := by
  let hp : Fact (Nat.Prime c.q) := ⟨by rw [hq]; norm_num⟩
  have hs : (⟨c.h,c.E,c.D,small21⟩ : Small.Orbit.Grid) ∈ support21 := by
    rw [hh,he,hd]
    exact grid_mem
  obtain ⟨Q,hQ,_⟩ := image21 _ hs
  obtain ⟨⟨J,hJ⟩,ρ,ζ,hζ,hρ,hA⟩ :=
    equations21 matches21 c hc hu hv hp small21 hs Q hQ (degree21 _ hs hQ).2
  have hm := modular_bound (piAlg.comap (model c.E c.h c.D ρ ζ Q))
    (c.projected (reduction c.q (normalizedQ small21 Q))) (c.rank_le (checks21 c hc) _ J hJ) hA
  change X^(2*c.E) - C (((2:ℚ)/1)^c.E) = G small21 * Q at hQ
  rw [he] at hQ
  rw [he,hh] at hζ
  rw [hh] at hρ
  rw [he,hh,hd,hr] at hm
  exact dim_via_model grid_mem hQ hζ hρ hm

theorem dim_admissible : finrank ℚ admissible ≤ 13 := by
  exact dim_via_cert (family21[0]'(by decide +kernel)) (List.getElem_mem _)
    rfl rfl rfl rfl rfl rfl rfl

#print axioms dim_admissible
end BBP.SmallKernel
end
