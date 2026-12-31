import Kernel
import MixPeriod

/-!
# Rational tests on the common 120-grid

The odd entries in the paper's two length-twenty tests have a common
factor √2, removed here. At length eight it suffices to keep a sparse
representative of the functional on the thirteen-dimensional space.
Each dual identity below is checked on all thirteen generators by kernel
reduction, then extended by linearity. The arguments apply to arbitrary
rational inputs, without a search bound on the base.
-/
noncomputable section
namespace BBP.Grid
open BBP.SmallKernel BBP.Mix
set_option maxHeartbeats 6400000
set_option maxRecDepth 20000

abbrev Dual := (Fin 120 → ℚ) →ₗ[ℚ] ℚ

def atJ (j : ℕ) : Dual := LinearMap.proj (⟨(j-1)%120,Nat.mod_lt _ (by decide)⟩ : Fin 120)

theorem atJ_arr (C : ℕ → ℚ) (j : ℕ) (hj : 0 < j) (h : j ≤ 120) :
    atJ j (arr C) = C j := by
  change C ((j-1)%120+1) = _
  rw [Nat.mod_eq_of_lt (by omega),Nat.sub_add_cancel hj]

def test8 : Dual :=
  (15:ℚ) • (atJ 1 - (4:ℚ) • atJ 4 + (8:ℚ) • atJ 7 -
    (64:ℚ) • atJ 13 + (256:ℚ) • atJ 16 - (512:ℚ) • atJ 19)
def testL : Dual := (4096:ℚ) • atJ 25 - atJ 1
def testR : Dual := (128:ℚ) • atJ 15 - (524288:ℚ) • atJ 39

def combination (N : ℕ) (D : ℚ) : List (ℕ × ℚ) → Dual
  | [] => 0
  | (j,a)::t => a • (atJ j - D • atJ (j+N)) + combination N D t

theorem test_zero {T : Dual} {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (N : ℕ) (D : ℚ) (s : List (ℕ × ℚ))
    (check : ∀ i : Fin 13, T (vec i) = combination N D s (vec i))
    (hv : ∀ w ∈ s, (atJ w.1 - D • atJ (w.1+N)) (arr C) = 0) :
    T (arr C) = 0 := by
  have hi : admissible ≤ (T - combination N D s).ker := by
    rw [← span_all]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (check i))
  have he := LinearMap.mem_ker.mp (hi hc)
  rw [LinearMap.sub_apply,sub_eq_zero] at he
  rw [he]
  clear he hi check
  induction s with
  | nil => rfl
  | cons w t ih =>
    obtain ⟨j,a⟩ := w
    have hj := hv (j,a) (by simp)
    simp only [combination,LinearMap.add_apply,LinearMap.smul_apply]
    change (atJ j - D • atJ (j+N)) (arr C) = 0 at hj
    rw [hj,smul_zero,zero_add]
    exact ih fun w hw => hv w (List.mem_cons_of_mem _ hw)

theorem test_period {T : Dual} {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    {N : ℕ} {D : ℚ} (hp : Period C N D) (hd : D ≠ 0) (s : List (ℕ × ℚ))
    (check : ∀ i : Fin 13, T (vec i) = combination N D s (vec i))
    (hr : ∀ w ∈ s, 0 < w.1 ∧ w.1 + N ≤ 120) :
    T (arr C) = 0 := by
  apply test_zero hc N D s check
  intro w hw
  obtain ⟨hj,hn⟩ := hr w hw
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    atJ_arr _ _ hj (by omega),atJ_arr _ _ (by omega) hn,hp w.1 hj,
    mul_div_cancel₀ _ hd,sub_self]

theorem test_sparse {T : Dual} {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    {p : ℕ} (hp : ∀ j : ℕ, 0 < j → ¬ p ∣ j → C j = 0) (s : List (ℕ × ℚ))
    (check : ∀ i : Fin 13, T (vec i) = combination 0 0 s (vec i))
    (hr : ∀ w ∈ s, 0 < w.1 ∧ w.1 ≤ 120 ∧ ¬ p ∣ w.1) :
    T (arr C) = 0 := by
  apply test_zero hc 0 0 s check
  intro w hw
  obtain ⟨hj,hn,hd⟩ := hr w hw
  rw [zero_smul,sub_zero,atJ_arr _ _ hj hn,hp _ hj hd]

end BBP.Grid
end
