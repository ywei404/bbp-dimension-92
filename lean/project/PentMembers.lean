import PentConclusion
import AbelOk

namespace BBP.Pent
open Complex BBP.Abel
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem members {u : ℂ} (hu : u^3 = 2) (L : Logs) (h : encompasses u L) :
    let x := 1/u
    ok L x ∧ ok L (-x) ∧ ok L (-x^2) ∧ ok L ((1+I)*x^2) ∧ ok L ((1-I)*x^2) ∧
      ok L (-(1+I)/2*x) ∧ ok L (-(1-I)/2*x) := by
  have hall (s : Seed) (hs : s ∈ seeds) : ok L (V.ev u I s.a.pt) := by
    have he := List.all_eq_true.mp seed_checks s hs
    have hc := Seed.cube hu I_sq he
    simp only [Seed.check,Bool.and_eq_true] at he
    have avail : Available u L s.nodes := fun v hv =>
      available hu _ L h v (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨s,hs,hv⟩)))
    have h₁ := avail s.a.pt (by simp [Seed.nodes]) he.1.1.2 I (.inl rfl)
    have h₂ := (avail s.b.pt (by simp [Seed.nodes]) he.1.2 I (.inl rfl)).2
    rw [hc] at h₂
    exact ⟨h₁.1,h₁.2,h₂⟩
  have hn : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
  have e₁ : u^2/2 = 1/u := by field_simp; exact hu
  have e₂ : u/2 = (1/u)^2 := by field_simp; exact hu
  have a₁ : V.ev u I ⟨0,0,1,0,0,0,2⟩ = 1/u := by
    simpa [V.ev] using e₁
  have a₂ : V.ev u I ⟨0,0,-1,0,0,0,2⟩ = -(1/u) := by
    rw [← e₁]
    norm_num [V.ev]; ring
  have a₃ : V.ev u I ⟨0,-1,0,0,0,0,2⟩ = -(1/u)^2 := by
    rw [← e₂]
    norm_num [V.ev]; ring
  have a₄ : V.ev u I ⟨0,1,0,0,1,0,2⟩ = (1+I)*(1/u)^2 := by
    rw [← e₂]
    norm_num [V.ev]; ring
  have a₅ : V.ev u I ⟨0,0,-1,0,0,-1,4⟩ = -(1+I)*(1/u)/2 := by
    rw [← e₁]
    norm_num [V.ev]; ring
  have a₆ : V.ev u I ⟨0,1,0,0,-1,0,2⟩ = (1-I)*(1/u)^2 := by
    rw [← e₂]
    norm_num [V.ev]; ring
  have a₇ : V.ev u I ⟨0,0,-1,0,0,1,4⟩ = -(1-I)*(1/u)/2 := by
    rw [← e₁]
    norm_num [V.ev]; ring
  simp only [seeds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true,a₁,a₂,a₃,a₄,a₅,a₆,a₇] at hall
  dsimp only
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  tauto

#print axioms members
end BBP.Pent
