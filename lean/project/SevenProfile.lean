import LogGridMaps

/-! # Re-encoding a transported Fourier profile on residue one
All input rows at a fixed residue use the same field automorphism and
the same nonzero scalar. The construction therefore keeps linear
dependence and independence of the original coefficient rows. -/
noncomputable section
namespace BBP.Second.Transport
open BBP.Prime13 BBP.Prime13.Rank BBP.Upper BBP.SmallKernel BBP.Transform
open BBP.Coordinates Finset
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

variable {h r N : ℕ} {z : ℂ} {ρ : ℝ}

private def encode (h : ℕ) (v : ℕ → ℚ) (k : ℕ) : ℚ :=
  if h ∣ k-1 then -((120*h:ℕ):ℚ) * v ((k-1)/h) else 0

private theorem encode_residue (h : ℕ) (v : ℕ → ℚ) :
    OnResidue h (120*h) 1 (encode h v) := by
  intro j hj _ hn
  have hd : h ∣ j-1 := by
    by_contra e
    exact hn (ite_eq_right e)
  obtain ⟨i,hi⟩ := hd
  rw [show j = 1+h*i by omega]
  simp

private theorem encode_weight (hh : 0 < h) (v : ℕ → ℚ) (t z : ℂ) (i : ℕ) :
    rawWeight (120*h) (encode h v) (t*z^i) =
      t⁻¹ * (∑ j ∈ range 120, (t⁻¹^h)^j * (v j:ℂ) * ((z^(apart h j))^i)⁻¹) := by
  let S := (Icc 1 (120*h)).filter (fun k => h ∣ k-1)
  have cut : rawWeight (120*h) (encode h v) (t*z^i) =
      ∑ k ∈ S, ((-(encode h v k / ((120*h:ℕ):ℚ)):ℚ):ℂ) * (t*z^i)⁻¹^k := by
    symm
    apply sum_subset (filter_subset _ _)
    intro j hj hj'
    have hn : ¬ h ∣ j-1 := fun e => hj' (mem_filter.mpr ⟨hj,e⟩)
    simp [encode,hn]
  rw [cut,mul_sum]
  symm
  apply sum_bij (fun j _ => apart h j)
  · intro j hj
    have hl := Nat.mul_le_mul_left h (show j+1 ≤ 120 from mem_range.mp hj)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm h 120] at hl
    refine mem_filter.mpr ⟨mem_Icc.mpr ?_,?_⟩
    · unfold apart
      omega
    · simp [apart]
  · intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel e)
  · intro k hk
    obtain ⟨hk,⟨j,hj⟩⟩ := mem_filter.mp hk
    obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
    refine ⟨j,mem_range.mpr ?_,show 1+h*j=k by omega⟩
    exact (Nat.mul_lt_mul_left hh).mp (by rw [Nat.mul_comm h 120]; omega)
  · intro j _
    have h₁ : encode h v (apart h j) = -((120*h:ℕ):ℚ) * v j := by
      simp [encode,apart,Nat.mul_div_cancel_left _ hh]
    have h₂ : -(encode h v (apart h j) / ((120*h:ℕ):ℚ)) = v j := by
      rw [h₁]
      have hn : ((120*h:ℕ):ℚ) ≠ 0 := by positivity
      field_simp
    rw [h₂,mul_inv,mul_pow,inv_pow (z^i),← pow_mul z i (apart h j),
      Nat.mul_comm i (apart h j),pow_mul z (apart h j) i]
    rw [apart,pow_add,pow_one,pow_mul]
    ring

theorem simultaneous (hh : 0 < h) (hr : r.Coprime h)
    (hz : IsPrimitiveRoot z (120*h)) (ht : (ρ:ℂ)⁻¹^(2*h) = ((2:ℚ):ℂ)) :
    ∃ (γ : RadAut) (q : ℂ), q ≠ 0 ∧ ∀ A : ℕ → ℚ, OnResidue h (120*h) r A →
      ∃ C : ℕ → ℚ, OnResidue h (120*h) 1 C ∧ ∀ i : ℕ,
        rawWeight (120*h) C (ρ*z^i) = q*γ (rawWeight (120*h) A (ρ*z^i)) := by
  have hn : 0 < 120*h := by positivity
  have h0 : (ρ:ℂ)⁻¹ ≠ 0 := by
    intro e
    rw [e,zero_pow (by positivity)] at ht
    norm_num at ht
  obtain ⟨γ,hg⟩ := normalize_residue hh (by decide : 0 < 120) hr hz
  have : NeZero (120*h) := ⟨hn.ne'⟩
  obtain ⟨l,_,hl⟩ := hz.eq_pow_of_pow_eq_one
    (show (γ.symm z)^(120*h) = 1 by rw [← _root_.map_pow,hz.pow_eq_one,map_one])
  have hl' : γ (z^l) = z := by rw [hl,γ.apply_symm_apply]
  let b := γ ((ρ:ℂ)⁻¹^l)
  have hb : b ≠ 0 := (map_ne_zero_iff γ γ.injective).mpr (pow_ne_zero _ h0)
  refine ⟨γ,(ρ:ℂ)⁻¹/b,div_ne_zero h0 hb,?_⟩
  intro A hA
  choose v hv using rational_profile (E:=60) (c:=2) hh (by decide) hz γ hl' ht (by norm_num) A
  refine ⟨encode h v,encode_residue h v,?_⟩
  intro i
  rw [encode_weight hh,profile hh (by decide) hz hA γ hg (ρ:ℂ) i]
  have he : ∀ j : ℕ, amp (120*h) h A (ρ:ℂ) z γ j = b * ((ρ:ℂ)⁻¹^h)^j * (v j:ℂ) := hv
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [he]
  field_simp

#print axioms simultaneous
end BBP.Second.Transport
end
