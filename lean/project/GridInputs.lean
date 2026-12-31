import Kernel
import GridProjection
import GridReduce

/-! # The support of shorter inputs on the dyadic grid

Every projected input has period 120 with the corresponding dyadic
scale. If 2b does not divide N, all active indices are multiples
of some prime divisor of 120. -/

noncomputable section
namespace BBP.Grid
open BBP.Formal94
set_option maxHeartbeats 155000
set_option maxRecDepth 16384

theorem short_grid {M : ℕ} {p : Assertion} (h : p ∈ shorter M) :
    pos p.1 = 0 ∨ ∃ (b N : ℕ) (B : ℚ), 0 < b ∧ 0 < N ∧ N < M ∧ |B| = 2^b ∧
      Mix.Period (pos p.1) (2*b) B ∧
      (∀ j : ℕ, 0 < j → pos p.1 j ≠ 0 → 2*b ∣ N*j) ∧
      Mix.Period (pos p.1) 120 ((2:ℚ)^60) ∧
      SmallKernel.arr (pos p.1) ∈ SmallKernel.admissible := by
  obtain ⟨c,b,B,N,A,_,hb,_,he,hn,hm,heq,ha,hs⟩ := h
  rw [heq]
  by_cases hc : c = 2
  · subst c
    have hp := pos_period (A:=A) (B:=B) hb hn
    refine Or.inr ⟨b,N,B,hb,hn,hm,he,hp,pos_support hb hn,?_⟩
    refine reduce120 hb _ ?_ (pos_sum hb hn he hs ha)
    have ht := hp.iterate 60
    have hpow : |B|^60 = B^60 := by
      rw [show (60:ℕ) = 2*30 by decide,pow_mul,sq_abs,pow_mul]
    rw [← hpow,he,← pow_mul,Nat.mul_comm b 60,pow_mul,
      show 60*(2*b) = 120*b by ring] at ht
    exact ht
  exact Or.inl (pos_other hc)

/-- Combining necessary index divisibilities by taking their gcd. -/
private theorem gcd_closure {m N i j : ℕ} (hi : m ∣ N*i) (hj : m ∣ N*j) :
    m ∣ N * Nat.gcd i j := by
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd hi hj

private theorem small_divisor {d : ℕ} (hd : d ∣ 120) (h2 : ¬ 2 ∣ d) (h3 : ¬ 3 ∣ d)
    (h5 : ¬ 5 ∣ d) : d = 1 := by
  have hc2 : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr h2
  have hc3 : Nat.Coprime 3 d := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h3
  have hc5 : Nat.Coprime 5 d := (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5
  have hc : Nat.Coprime 120 d := ((hc2.pow_left 3).mul_left hc3).mul_left hc5
  exact (Nat.gcd_eq_right hd).symm.trans hc.gcd_eq_one

theorem sparse_or_full {b N : ℕ} {C : ℕ → ℚ}
    (hs : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b ∣ N*j)
    (hp : Mix.Period C 120 ((2:ℚ)^60)) :
    (2*b ∣ N) ∨ ∃ p : ℕ, (p=2 ∨ p=3 ∨ p=5) ∧
      ∀ j : ℕ, 0 < j → ¬ p ∣ j → C j = 0 := by
  by_cases h2 : ∀ j : ℕ, 0 < j → ¬ 2 ∣ j → C j = 0
  · exact Or.inr ⟨2,Or.inl rfl,h2⟩
  by_cases h3 : ∀ j : ℕ, 0 < j → ¬ 3 ∣ j → C j = 0
  · exact Or.inr ⟨3,Or.inr (Or.inl rfl),h3⟩
  by_cases h5 : ∀ j : ℕ, 0 < j → ¬ 5 ∣ j → C j = 0
  · exact Or.inr ⟨5,Or.inr (Or.inr rfl),h5⟩
  left
  push Not at h2 h3 h5
  obtain ⟨i,hi,hi2,hci⟩ := h2
  obtain ⟨j,hj,hj3,hcj⟩ := h3
  obtain ⟨k,hk,hk5,hck⟩ := h5
  have hI := hs i hi hci
  have hJ := hs j hj hcj
  have hK := hs k hk hck
  have hT := hs (i+120) (by omega) (by rw [hp i hi]; exact div_ne_zero hci (by norm_num))
  rw [Nat.mul_add] at hT
  have hP := (Nat.dvd_add_right hI).mp hT
  let d := Nat.gcd 120 (Nat.gcd i (Nat.gcd j k))
  have hd : d ∣ 120 := Nat.gcd_dvd_left _ _
  have hd' : d ∣ Nat.gcd i (Nat.gcd j k) := Nat.gcd_dvd_right _ _
  have hd'' := hd'.trans (Nat.gcd_dvd_right _ _)
  have he : d = 1 := small_divisor hd
    (fun h => hi2 (h.trans (hd'.trans (Nat.gcd_dvd_left _ _))))
    (fun h => hj3 (h.trans (hd''.trans (Nat.gcd_dvd_left _ _))))
    (fun h => hk5 (h.trans (hd''.trans (Nat.gcd_dvd_right _ _))))
  have h : 2*b ∣ N*d := gcd_closure hP (gcd_closure hI (gcd_closure hJ hK))
  rwa [he,Nat.mul_one] at h

#print axioms short_grid
#print axioms sparse_or_full
end BBP.Grid
end
