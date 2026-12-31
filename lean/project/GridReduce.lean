import KernelArray
import MixPeriod

/-!
# Compression of any dyadic integral-grid input to length 120

A zero multiplier is allowed. In this case we temporarily add a known
period-four representative of π and subtract it again after compression.
No assumption on the target beyond algebraicity is required.
-/
noncomputable section
namespace BBP.Grid
open BBP.Prime13 BBP.Mix BBP.SmallKernel BBP.Transform Finset

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

theorem period_pack {N : ℕ} (hn : 0 < N) (B : ℚ) (C : ℕ → ℚ) :
    Period (pack B N C) N B := by
  intro j hj
  simp only [pack,show j+N-1 = j-1+N by omega,
    Nat.add_div_right _ hn,Nat.add_mod_right,pow_succ,div_eq_mul_inv]
  ring

theorem period_eq_pack {N : ℕ} {B : ℚ} {C : ℕ → ℚ} (_hn : 0 < N)
    (hp : Period C N B) (j : ℕ) (hj : 0 < j) :
    C j = pack B N C j := by
  have h := hp.iterate ((j-1)/N) ((j-1)%N+1) (by omega)
  rw [show (j-1)%N + 1 + (j-1)/N*N = j by
    rw [Nat.mul_comm ((j-1)/N) N]
    have := Nat.mod_add_div (j-1) N
    omega] at h
  rw [h,pack,div_eq_mul_inv,inv_pow,mul_comm]

theorem period_sum {k N : ℕ} {B : ℚ} {C : ℕ → ℚ} {x : ℝ} (hk : 0 < k)
    (hn : 0 < N) (hp : Period C N B) (hs : HasSum (term 1 B N C) x) :
    HasSum (term 1 (B^k) (N*k) C) x := by
  rw [Nat.mul_comm N k]
  apply (pack_sum hk hn hs).congr_fun
  intro n
  unfold term
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [← period_eq_pack hn hp j (mem_Icc.mp hj).1]

private theorem covered60 (s : Slice 2 1) (h : s.h = 1) : s.Covers 60 := by
  obtain ⟨e,he,hc⟩ := Small.covered (.inl ⟨rfl,rfl⟩) s
  have chk : (Small.grids 2 1).all (fun p => decide (p.1 = 1 → p.2 = 60)) = true := by
    decide +kernel
  have hu : s.h = 1 → e = 60 := of_decide_eq_true (List.all_eq_true.mp chk _ he)
  rw [hu h] at hc
  exact hc

private theorem nonzero {b : ℕ} (hb : 0 < b) (C : ℕ → ℚ)
    (hp : Period C (120*b) (((2:ℚ)^60)^b))
    {y : ℝ} (hy : IsAlgebraic ℚ y) (h0 : y ≠ 0)
    (hs : HasSum (term 1 (((2:ℚ)^60)^b) (120*b) C) (y*Real.pi)) :
    Period C 120 ((2:ℚ)^60) := by
  have hN : 2*(60*b)*1 = 120*b := by omega
  let s : Slice 2 1 := {
    h := 1, r := 1, M := 60*b, D := ((2:ℚ)^60)^b, A := C, y := y
    hv := by decide, hu := by decide, hc := by decide
    hp := by
      apply BBP.Upper.small_primitive
      · norm_num
      · left; decide +kernel
    hh := by decide, hcop := by decide, hm := by omega
    heven := ⟨30*b, by omega⟩
    hd := by rw [pow_mul]; norm_num
    hA := by intro j hj hle ha; exact Subsingleton.elim _ _
    hy := hy, hy0 := h0, hs := by rw [hN]; exact hs }
  have hc := covered60 s rfl
  have he : ∀ i ∈ Icc 1 (120*b), C i = pack ((2:ℚ)^60) 120 C i := by
    intro i hi
    apply Slice.active_pack (by omega : 0 < 120*b) (by decide : 0 < 120)
      (by omega) s.base_gt _ hi
    intro x hx hnx
    have ha : s.Active x := by
      change ActiveFibre.hits (((2:ℚ)^60)^b) (2*(60*b)*1) C x
      rw [hN]
      exact ⟨hx,hnx⟩
    have h := s.phase_eq (hc x ha)
    change ((x^1)^2)^60 = (((1:ℕ):ℂ)/((2:ℕ):ℂ))^60 at h
    rw [pow_one,← pow_mul,Nat.cast_one,Nat.cast_ofNat,one_div,inv_pow] at h
    rw [Rat.cast_pow, Rat.cast_ofNat]
    exact h
  have hk := (period_pack (by decide : 0 < 120) ((2:ℚ)^60) C).iterate b
  rw [Nat.mul_comm b 120] at hk
  have allj (j : ℕ) (hj : 0 < j) : C j = pack ((2:ℚ)^60) 120 C j := by
    have hl : 0 < 120*b := by omega
    calc
      C j = pack (((2:ℚ)^60)^b) (120*b) C j := period_eq_pack hl hp j hj
      _ = pack (((2:ℚ)^60)^b) (120*b) (pack ((2:ℚ)^60) 120 C) j := by
        simp only [pack]
        rw [he _ (mem_Icc.mpr ⟨by omega, Nat.mod_lt (j-1) hl⟩)]
        rfl
      _ = pack ((2:ℚ)^60) 120 C j := (period_eq_pack hl hk j hj).symm
  intro j hj
  rw [allj (j+120) (by omega), allj j hj]
  exact period_pack (by decide) _ _ j hj

/-- The zero target is treated by adding a reference solution. -/
theorem reduce120 {b : ℕ} (hb : 0 < b) (C : ℕ → ℚ)
    (hp : Period C (120*b) (((2:ℚ)^60)^b))
    (hs : ∃ y : ℝ, IsAlgebraic ℚ y ∧ HasSum (term 1 (((2:ℚ)^60)^b) (120*b) C) (y*Real.pi)) :
    Period C 120 ((2:ℚ)^60) ∧ arr C ∈ admissible := by
  obtain ⟨y,hy,hcy⟩ := hs
  have hc : Period C 120 ((2:ℚ)^60) := by
    by_cases h0 : y = 0
    · subst y
      let R := pack (-4) 4 (BBP.Formal94.num 1)
      have hr : Period R 120 ((2:ℚ)^60) := by
        rw [show (2:ℚ)^60 = (-4)^30 by norm_num]
        exact (period_pack (by decide : 0 < 4) (-4) (BBP.Formal94.num 1)).iterate 30
      have hr' := hr.iterate b
      rw [Nat.mul_comm b 120] at hr'
      have hx : HasSum (term 1 ((2:ℚ)^60) 120 R) (1*Real.pi) :=
        (value_iff (by norm_num)).mp ref_value
      have he := period_sum hb (by decide) hr hx
      have ha : HasSum (term 1 (((2:ℚ)^60)^b) (120*b) (C+R)) (1*Real.pi) := by
        have ht := hcy.add he
        rw [zero_mul,zero_add] at ht
        apply ht.congr_fun
        intro n
        simp only [term,Pi.add_apply,Rat.cast_add,add_div,sum_add_distrib,mul_add]
      have h := nonzero hb (C+R) (hp.add hr') isAlgebraic_one one_ne_zero ha
      intro j hj
      have hn := h j hj
      rw [Pi.add_apply,Pi.add_apply,hr _ hj,add_div] at hn
      exact add_right_cancel hn
    · exact nonzero hb C hp hy h0 hcy
  refine ⟨hc,(mem_admissible_iff C).mpr ⟨y,hy,?_⟩⟩
  have hv := value_sum (N:=120) (B:=(2:ℚ)^60) (by norm_num) C
  have hv' := period_sum hb (by decide) hc hv
  rw [← hv'.unique hcy]
  exact hv

#print axioms period_eq_pack
#print axioms period_sum
#print axioms reduce120
end BBP.Grid
end
