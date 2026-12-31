import LogGridOdd

/-! # The two Galois actions on the odd rows -/
noncomputable section
namespace BBP.LogGrid
open BBP.Prime13 BBP.Analytic
open scoped ComplexConjugate
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
variable {h a N j : ℕ} {ρ : ℝ} {z : ℂ}

private theorem neg_sqrt_two (hz : IsPrimitiveRoot z 240)
    (he : ρ^(2*2) = 1/2) (γ : RadAut) (hg : γ z = z^11) :
    γ ((ρ:ℂ)^2) = -((ρ:ℂ)^2) := by
  let u := z^30
  have hu : u^8 = 1 := by rw [show u = z^30 from rfl,← pow_mul];exact hz.pow_eq_one
  have hu4 : u^4 = -1 := by
    have hx : (u^4)^2 = (1:ℂ)^2 := by rw [← pow_mul,hu,one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h|h
    · change (z^30)^4 = 1 at h
      rw [← pow_mul] at h
      have hm := hz.dvd_of_pow_eq_one _ h
      norm_num at hm
    exact h
  have h3 : γ u = u^3 := by
    unfold u
    rw [map_pow,hg,← pow_mul,Nat.mul_comm 11 30,pow_mul]
    change u^11 = u^3
    rw [show 11 = 8+3 by rfl,pow_add,hu,one_mul]
  have h9 : (u^3)^3 = u := by
    rw [← pow_mul,show 3*3 = 8+1 by rfl,pow_add,hu,pow_one,one_mul]
  have hg' : γ (u-u^3) = -(u-u^3) := by
    rw [map_sub,map_pow γ u 3,h3,h9]
    ring
  have hh : (ρ:ℂ)^4 = 1/2 := by
    have he' := congrArg Complex.ofReal he
    push_cast at he'
    exact he'
  have hq : (2*(ρ:ℂ)^2)^2 = (u-u^3)^2 := by
    linear_combination 4*hh + (2-u^2)*hu4
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with e|e
  · have hh' := congrArg γ e
    rw [map_mul,map_ofNat,hg',← e] at hh'
    linear_combination hh'/2
  · have hh' := congrArg γ e
    rw [map_mul,map_ofNat,map_neg,hg',← e] at hh'
    linear_combination hh'/2

def sign (h a j : ℕ) : ℝ := if a=1 then 1 else (-1)^((j-1)/h)

theorem choose_sigma (ha : a=1 ∨ (h=2 ∧ a=11))
    (hz : IsPrimitiveRoot z (120*h)) (he : ρ^(2*h) = 1/2) :
    ∃ γ : RadAut, γ z = z^a ∧ ∀ j : ℕ, (j:ZMod h) = 1 →
      γ ((ρ:ℂ)⁻¹^(j-1)) = (sign h a j:ℂ) * (ρ:ℂ)⁻¹^(j-1) := by
  rcases ha with rfl|⟨rfl,rfl⟩
  · exact ⟨AlgEquiv.refl,by simp,fun j _ => by simp [sign]⟩
  obtain ⟨γ,hg⟩ := BBP.Plane.OrbitFactor.root_transport (by decide) hz
    (hz.pow_of_coprime 11 (by decide))
  have hρ := neg_sqrt_two hz he γ hg
  refine ⟨γ,hg,?_⟩
  intro j hj
  have hj' : j % 2 = 1 := by
    have heq := (ZMod.natCast_eq_natCast_iff j 1 2).mp (by simpa using hj)
    exact heq
  generalize hk : (j-1)/2 = k
  have hjk : j-1 = 2*k := by omega
  rw [hjk,pow_mul,inv_pow,map_pow,map_inv₀,hρ,← neg_inv,← neg_one_mul,mul_pow]
  simp only [sign,show ¬(11:ℕ)=1 by decide,ite_false,hjk,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  push_cast
  rfl

theorem conj_root (hn : 0 < N) (hz : IsPrimitiveRoot z N) : conj z = z⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hn.ne']
  norm_num

#print axioms choose_sigma
end BBP.LogGrid
end
