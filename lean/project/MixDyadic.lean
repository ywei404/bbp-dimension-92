import MixDet

/-! ## Exhaustion of the three dyadic columns -/
namespace BBP.Mix
open BBP.Transform

theorem tri_period (a b c : ℚ) : Period (tri a b c) 24 4096 := by
  have h₁ : Period (dil 2 (seq 0)) 24 4096 := by
    rw [show (4096:ℚ) = 64^2 by norm_num]
    exact ((seq_period 0).dilate (by decide : 0 < 2)).iterate 2
  have h₂ : Period (seq 1) 24 4096 := by
    rw [show (4096:ℚ) = 16^3 by norm_num]
    exact (seq_period 1).iterate 3
  have h₃ : Period (seq 5) 24 4096 := by
    rw [show (4096:ℚ) = (-64)^2 by norm_num]
    exact (seq_period 5).iterate 2
  exact ((h₁.scale a).add (h₂.scale b)).add (h₃.scale c)

private theorem even_shift {B : ℚ} {N : ℕ} (h : B^24 = 4096^N) :
    ∃ k : ℕ, N = 2*k ∧ (B = 2^k ∨ B = -(2^k)) := by
  have sq : B^2 = 2^N := by
    apply (pow_left_inj₀ (sq_nonneg B) (by positivity) (by decide : (12:ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm N 12, pow_mul (2:ℚ) 12 N]
    norm_num
    exact h
  have hp := congrArg (padicValRat 2) sq
  rw [padicValRat.pow, padicValRat.pow, show padicValRat 2 2 = 1 from
    padicValRat.self (by decide : 1 < (2:ℕ))] at hp
  have hk : 2 ∣ N := by omega
  obtain ⟨k,rfl⟩ := hk
  refine ⟨k,rfl,sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
  rw [sq,Nat.mul_comm 2 k,pow_mul]

theorem dyadic_lift {N : ℕ} {B a b c : ℚ} (hn : 0 < N)
    (ha : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (h : Period (tri a b c) N B) :
    ∃ i : Row, Lifts (len i) (base i) N B := by
  have hp := tri_period a b c
  obtain ⟨k,rfl,hk⟩ := even_shift (h.cross (tri_active ha) hp)
  obtain ⟨s,hB⟩ : ∃ s : Bool, B = if s then -(2^k) else 2^k := by
    rcases hk with he|he
    · exact ⟨false,he⟩
    · exact ⟨true,he⟩
  let r : Fin 12 := ⟨k%12, Nat.mod_lt k (by decide)⟩
  have rem := h.rem hp (by decide)
  have he : (2*k)%24 = 2*r.val := Nat.mul_mod_mul_left 2 k 12
  have he' : (2*k)/24 = k/12 := Nat.mul_div_mul_left k 12 (by decide)
  have hs : B / 4096^(k/12) = residue r s := by
    have heq : (2:ℚ)^k / 4096^(k/12) = 2^(k%12) := by
      rw [div_eq_iff (by positivity), show (4096:ℚ) = 2^12 by norm_num,
        ← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [hB]
    cases s <;> simp only [residue, r, Bool.false_eq_true, ite_false, ite_true, neg_div, heq]
  rw [he, he', hs] at rem
  rcases signed_test ha r s rem with ⟨h4,rfl⟩|h6
  · change 4 ∣ k % 12 at h4
    obtain ⟨l,hl⟩ : 4 ∣ k := by omega
    change B = 2^k at hB
    refine ⟨1,l,1,by omega,by decide,?_,?_⟩
    · change B = 16^l
      rw [hB,hl,pow_mul]
      norm_num
    · change 2*k = l*1*8
      omega
  · change k%12 = 6 at h6
    let l := 2*(k/12)+1
    have hl : k = 6*l := by dsimp [l]; omega
    have eq : (2:ℚ)^k = 64^l := by rw [hl,pow_mul]; norm_num
    have hp' : 0 < l := by omega
    cases s
    · refine ⟨0,l,2,hp',by decide,?_,?_⟩
      · change B = 64^l
        exact hB.trans eq
      · change 2*k = l*2*6
        omega
    · refine ⟨5,l,1,hp',by decide,?_,?_⟩
      · change B = -(2^k) at hB
        change B = (-64)^l
        rw [hB, eq,(show Odd l from ⟨k/12,rfl⟩).neg_pow]
      · change 2*k = l*1*12
        omega

#print axioms dyadic_lift
end BBP.Mix
