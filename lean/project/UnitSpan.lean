import SevenDyadicSpan
import CubicAttain
import LogGridSpan
/-! All rational logarithmic zero rows at radical order one. -/
noncomputable section
namespace BBP.Second
open BBP.Mix BBP.LogGrid BBP.SmallKernel BBP.Transform BBP.Prime13 BBP.Upper Module Real
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

def HasOddSpan : Prop :=
  ∃ G J : ℝ, ∀ P : Submodule ℚ ℝ, G ∈ P → J ∈ P →
    (∃ x ∈ P, HasSum (term 2 (-1024) 20 zi) x) ∧
    (∃ x ∈ P, HasSum (term 2 4096 24 extra3) x) ∧
    (∃ x ∈ P, HasSum (term 2 4096 24 extra4) x) ∧
    (∃ x ∈ P, HasSum (term 2 (3^12) 24 t3) x) ∧
    (∃ x ∈ P, HasSum (term 2 ((3/2)^12) 24 t32) x)

variable {P : Submodule ℚ ℝ} {N : ℕ} {B a b : ℚ} {A C D : ℕ → ℚ} {x y z : ℝ}
private theorem inside (hy : y ∈ P) (hz : z ∈ P)
    (hA : array N A = a • array N C + b • array N D)
    (hC : HasSum (term 2 B N C) y) (hD : HasSum (term 2 B N D) z)
    (hs : HasSum (term 2 B N A) x) : x ∈ P := by
  have sc {F : ℕ → ℚ} {v : ℝ} (q : ℚ) (h : HasSum (term 2 B N F) v) :
      HasSum (term 2 B N (q • F)) (q • v) := by
    rw [Rat.smul_def]
    apply (h.mul_left (q:ℝ)).congr_fun
    intro n
    simp only [term,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_div_assoc,← Finset.mul_sum]
    ring
  have h : HasSum (term 2 B N (a • C + b • D)) (a • y + b • z) := by
    apply ((sc a hC).add (sc b hD)).congr_fun
    intro n
    simp only [term,Pi.add_apply,Rat.cast_add,add_div,Finset.sum_add_distrib,mul_add]
  have he : ∀ i : Fin N, A (i.val+1) = (a • C + b • D : ℕ → ℚ) (i.val+1) :=
    fun i => congrFun hA i
  rw [hs.unique (term_congr h he)]
  exact P.add_mem (P.smul_mem a hy) (P.smul_mem b hz)

theorem unit_bound (hodd : HasOddSpan) :
    ∃ P : Submodule ℚ ℝ, Estimate P 3 ∧
      ∀ {U V : ℕ} {A : ℕ → ℚ} {x : ℝ}, Small.Listed U V →
        HasSum (term 1 (((U:ℚ)/V)^Small.period U) (2*Small.period U) A) 0 →
        HasSum (term 2 (((U:ℚ)/V)^Small.period U) (2*Small.period U) A) x → x ∈ P := by
  classical
  obtain ⟨G,J,h⟩ := hodd
  let S : Finset ℝ := {π^2,G,J}
  let P := Submodule.span ℚ (↑S : Set ℝ)
  have hpi : π^2 ∈ P := Submodule.subset_span (by simp [S])
  obtain ⟨ho,ho',ho'',ht,ht'⟩ := h P (Submodule.subset_span (by simp [S]))
    (Submodule.subset_span (by simp [S]))
  refine ⟨P,⟨Module.Finite.span_of_finite ℚ (Finset.finite_toSet S),?_⟩,?_⟩
  · have hc := finrank_span_le_card (R:=ℚ) (↑S : Set ℝ)
    rw [show (↑S : Set ℝ).toFinset = S by ext; simp] at hc
    refine hc.trans ?_
    unfold S
    exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (by simp)))
  intro U V A x hl hz hs
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show (↑(2:ℕ):ℚ)/↑(1:ℕ) = 2 by norm_num] at hz hs
    exact Seven.dyadic_span hpi ⟨ho,ho',ho''⟩ hz hs
  · rw [show (↑(3:ℕ):ℚ)/↑(1:ℕ) = 3 by norm_num] at hz hs
    obtain ⟨a,b,he⟩ := span31 A hz
    obtain ⟨y,hy,hT⟩ := ht
    have hd : HasSum (term 2 (3^12) 24 (pack 729 12 d3)) (π^2) := by
      rw [show (3:ℚ)^12=729^2 by norm_num,show 24=2*12 by decide,
        funext (pack_term 2 729 (by decide : 0 < 12) d3 2)]
      exact group_hasSum (by decide) BBP.Evaluations.d3_sum
    exact inside hpi hy he hd hT hs
  · rw [show (↑(3:ℕ):ℚ)/↑(2:ℕ) = 3/2 by norm_num] at hz hs
    obtain ⟨a,b,he⟩ := span32 A hz
    obtain ⟨y,hy,hT⟩ := ht'
    have hd : HasSum (term 2 ((3/2)^12) 24 d5) (π^2) := by
      rw [show (3/2:ℚ)^12 = 531441/4096 by norm_num]
      exact BBP.Evaluations.d5_sum
    exact inside hpi hy he hd hT hs
  rw [show (↑(4:ℕ):ℚ)/↑(3:ℕ) = 4/3 by norm_num] at hz hs
  obtain ⟨a,he⟩ := span43 A hz
  have hd : HasSum (term 2 ((4/3)^6) 12 d4) (π^2) := by
    rw [show (4/3:ℚ)^6 = 4096/729 by norm_num]
    exact BBP.Evaluations.d4_sum
  exact inside (a:=a) (b:=0) hpi hpi (by rw [zero_smul,add_zero];exact he) hd hd hs

#print axioms unit_bound
end BBP.Second
end
