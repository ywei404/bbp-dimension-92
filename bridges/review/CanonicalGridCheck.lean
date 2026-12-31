import GridEstimate

/-! Check the normalization in Lemma 14 on the original grid, including h = 1. -/
noncomputable section
namespace BBP.Prime13
open Finset BBP.GridEstimate

private theorem index_eq {k l n : ℕ} (h : k % n = l % n)
    (hk : 1 ≤ k) (hk' : k ≤ n) (hl : 1 ≤ l) (hl' : l ≤ n) : k = l := by
  rcases hk'.eq_or_lt with rfl | a
  · rw [Nat.mod_self] at h
    rcases hl'.eq_or_lt with rfl | b
    · rfl
    · rw [Nat.mod_eq_of_lt b] at h
      omega
  · rw [Nat.mod_eq_of_lt a] at h
    rcases hl'.eq_or_lt with rfl | b
    · rw [Nat.mod_self] at h
      omega
    · rwa [Nat.mod_eq_of_lt b] at h

theorem canonical_grid_check {M h : ℕ} (hm : 0 < M) (hh : 0 < h)
    {z : ℂ} (hz : IsPrimitiveRoot z (M*h)) (A : ℕ → ℚ) (ρ : ℝ)
    {j : ℕ} (hj : j < M) :
    grid M h (M*h) A ρ z j =
      (-(ρ:ℂ)^(1%h)*(ρ:ℂ)⁻¹) * ((A (1+h*j):ℂ) * ((ρ:ℂ)⁻¹^h)^j) := by
  have hn := Nat.mul_pos hm hh
  have hl : 1+h*j ≤ M*h := by
    rw [Nat.mul_comm M h]
    exact (Nat.add_comm 1 _).le.trans (Nat.mul_lt_mul_of_pos_left hj hh)
  have hp : z^(1+h*j) = z^((1+h*j)%(M*h)) := by
    conv => lhs; rw [← Nat.mod_add_div (1+h*j) (M*h), pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  unfold grid
  rw [hp, Spectrum.eval hn hz _ (Nat.mod_lt _ hn)]
  rw [Finset.sum_eq_single_of_mem (1+h*j) (mem_Icc.mpr ⟨by omega,hl⟩)]
  · rw [ite_eq_left rfl, pow_add, pow_one, pow_mul]
    have hC : ((M*h:ℕ):ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    push_cast at hC
    field_simp
  · intro k hk hne
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    exact ite_eq_right (fun e => hne (index_eq e.symm hk1 hk2 (by omega) hl))

theorem canonical_support_check {M h : ℕ} (hm : 0 < M) (hh : 0 < h)
    {z : ℂ} (hz : IsPrimitiveRoot z (M*h)) (A : ℕ → ℚ) {ρ : ℝ} (hp : 0 < ρ) :
    ((∃ j < M, grid M h (M*h) A ρ z j ≠ 0) ↔ ∃ j < M, (A (1+h*j):ℂ) ≠ 0) ∧
    ∀ k, dft M (z^h) (grid M h (M*h) A ρ z) k ≠ 0 ↔
      ∑ j ∈ range M, (A (1+h*j):ℂ) * (((ρ:ℂ)⁻¹^h) * (z^h)^k)^j ≠ 0 := by
  have hρ : (ρ:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact endpoint_form _ (fun j => (A (1+h*j):ℂ))
    (-(ρ:ℂ)^(1%h)*(ρ:ℂ)⁻¹) ((ρ:ℂ)⁻¹^h) (z^h)
    (by simp [hρ]) (by simp [hρ]) (fun _ hj => canonical_grid_check hm hh hz A ρ hj)

end BBP.Prime13
#print axioms BBP.Prime13.canonical_grid_check
#print axioms BBP.Prime13.canonical_support_check
