import ForceSeries

/-! # The degree argument for the ten factor orbits in Section 6.1

At a primitive 24th root ζ the conjugates of S ζ^k are obtained by
multiplying the exponent by a unit and adding 12 when the quadratic
radical changes sign. We count distinct exponents before evaluating
them at ζ. -/

noncomputable section
namespace BBP.Forced
open Polynomial BBP.Upper.Frob
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def unitExponents : Finset ℕ := {1,5,7,11,13,17,19,23}

def phase24 (U V k u : ℕ) :=
  (u*k + if signZ U V u = 1 then 0 else 12) % 24

def conjugates24 (U V k : ℕ) := unitExponents.image (phase24 U V k)

variable {z s : ℂ} {U V k : ℕ}

theorem half_turn (hz : IsPrimitiveRoot z 24) : z^12 = -1 := by
  have h : (z^12)^2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  exact (sq_eq_one_iff.mp h).resolve_left
    (hz.pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem cyclo_relation (hz : IsPrimitiveRoot z 24) : z^8 - z^4 + 1 = 0 := by
  have hn : z^4+1 ≠ 0 := by
    intro he
    have e : z^4 = -1 := eq_neg_of_add_eq_zero_left he
    apply hz.pow_ne_one_of_pos_of_lt (l:=8) (by decide) (by decide)
    rw [show 8 = 4 * 2 by decide,pow_mul,e]
    norm_num
  apply (mul_eq_zero.mp (show (z^8-z^4+1)*(z^4+1)=0 by
    linear_combination half_turn hz)).resolve_right hn

theorem lift_phase (hz : IsPrimitiveRoot z 24)
    (hS : s^2 = ((U:ℚ)/V:ℚ)) (hl : fourRadices U V)
    {j : ℕ} (hj : j ∈ conjugates24 U V k) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (s*z^k) = s*z^j := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hj
  have hc : ∀ u ∈ unitExponents, Nat.Coprime u (24*24) := by decide +kernel
  obtain ⟨σ,hσ,hσ'⟩ := quadratic_lift (by decide : 0 < 24) (hc u hu) hl z s hz.pow_eq_one hS
  have hp (n : ℕ) : z^(n%24) = z^n := by
    rw [hz.eq_orderOf]
    exact pow_mod_orderOf z n
  refine ⟨σ,?_⟩
  rw [map_mul,map_pow,hσ,hσ',phase24,hp,pow_add,pow_mul]
  have hsg : signZ U V u = 1 ∨ signZ U V u = -1 := by
    unfold signZ
    split_ifs <;> decide
  rcases hsg with h|h <;> simp [h,half_turn hz]

theorem degree_from_orbit (hz : IsPrimitiveRoot z 24)
    (hS : s^2 = ((U:ℚ)/V:ℚ)) (hs : s ≠ 0) (hl : fourRadices U V)
    (hint : IsIntegral ℚ (s*z^k)) :
    (conjugates24 U V k).card ≤ (minpoly ℚ (s*z^k)).natDegree := by
  classical
  let P := (minpoly ℚ (s*z^k)).map (algebraMap ℚ ℂ)
  have hP : P.Monic := (minpoly.monic hint).map _
  let E := conjugates24 U V k
  let A := fun j : ℕ => s * z^j
  have lt (j) (hj : j ∈ E) : j < 24 := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hj
    exact Nat.mod_lt _ (by decide)
  have inj : Set.InjOn A E := fun a ha b hb he =>
    hz.pow_inj (lt _ ha) (lt _ hb) (mul_left_cancel₀ hs he)
  have sub : E.image A ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨σ,hσ⟩ := lift_phase hz hS hl hj
    rw [Multiset.mem_toFinset,mem_roots hP.ne_zero]
    change eval (s*z^j) ((minpoly ℚ (s*z^k)).map (algebraMap ℚ ℂ)) = 0
    rw [eval_map_algebraMap,← hσ,aeval_algHom_apply,minpoly.aeval,map_zero]
  calc
    _ = (E.image A).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card sub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' _
    _ = _ := natDegree_map _

/-- A monic polynomial attaining the orbit lower bound is the minimal
polynomial. Its divisibility follows by raising the chosen root to 24. -/
theorem orbit_factor {f : ℚ[X]} (hz : IsPrimitiveRoot z 24)
    (hS : s^2 = ((U:ℚ)/V:ℚ)) (hs : s ≠ 0) (hl : fourRadices U V)
    (hm : f.Monic) (hroot : aeval (s*z^k) f = 0)
    (hc : f.natDegree ≤ (conjugates24 U V k).card) :
    Irreducible f ∧ f ∣ X^24 - C (((U:ℚ)/V)^12) := by
  have hint : IsIntegral ℚ (s*z^k) := ⟨f,hm,hroot⟩
  have he := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm
    (minpoly.dvd ℚ _ hroot) (hc.trans (degree_from_orbit hz hS hs hl hint))
  rw [he]
  refine ⟨minpoly.irreducible hint,minpoly.dvd ℚ _ ?_⟩
  rw [map_sub,map_pow,aeval_X,aeval_C,mul_pow,← pow_mul,Nat.mul_comm k 24,
    pow_mul,hz.pow_eq_one,one_pow,mul_one,show 24 = 2*12 by decide,pow_mul,hS]
  simp

theorem monic_degree {p : ℚ[X]} {n : ℕ} (h : p.degree < (n : WithBot ℕ)) :
    (X^n+p).Monic ∧ (X^n+p).natDegree = n := by
  have hd : (X^n+p).degree = (n : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact h), degree_X_pow]
  exact ⟨monic_X_pow_add h,natDegree_eq_of_degree_eq_some hd⟩

#print axioms cyclo_relation
#print axioms lift_phase
#print axioms degree_from_orbit
#print axioms orbit_factor

end BBP.Forced
end
