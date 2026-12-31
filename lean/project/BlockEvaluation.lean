import Three
import Thirteen

/-! Passage from the coordinate test to the original block sum. -/
noncomputable section
namespace BBP.Second
open BBP.Transform BBP.Grid BBP.Evaluations
open Real
set_option maxHeartbeats 500000

theorem Cert.evaluate {A : ℕ → ℚ} {N : ℕ} {B : ℚ} {x : ℝ} (hn : 0 < N) (hb : 1 < |B|)
    (h : Cert (fun n => (pack B N A n:ℂ)) (x:ℂ)) :
    HasSum (term 2 B N A) (x*π^2) := by
  have hB : (B:ℝ) ≠ 0 := by
    exact_mod_cast (show B ≠ 0 from fun e => by rw [e,abs_zero] at hb; norm_num at hb)
  let c (j : ℕ) : ℝ := if j=0 then (B:ℝ) * (pack B N A N:ℝ) else (pack B N A j:ℝ)
  refine seriesBlock (c:=c) hn (by decide) ?_ ?_ ?_
  · rw [← Complex.hasSum_ofReal,Complex.ofReal_mul,Complex.ofReal_pow]
    refine h.sum.congr_fun ?_
    intro j
    by_cases e : j=0
    · simp [e]
    simp [c,e]
  · intro j
    by_cases e : j=0
    · simp [e,c,hn.ne',hB]
    rw [show c (j+N)=(pack B N A (j+N):ℝ) from ite_eq_right (by omega),
      show c j=(pack B N A j:ℝ) from ite_eq_right e,period_pack hn B A j (by omega)]
    simp [div_eq_mul_inv,mul_comm]
  · intro j hj
    have hpos := (Finset.mem_Icc.mp hj).1
    have hpack := pack_at B N A 0 j hj
    simpa [c,show j ≠ 0 by omega] using congrArg (fun r : ℚ => (r:ℝ)) hpack

theorem both_sums {N : ℕ} {B : ℚ} {x : ℝ} (h : Represents x N B) :
    ∃ A : ℕ → ℚ, HasSum (term 1 B N A) 0 ∧ HasSum (term 2 B N A) (x*π^2) ∧
      Cert (fun n => (pack B N A n:ℂ)) (x:ℂ) := by
  obtain ⟨hn,hb,A,hz,hc⟩ := h
  exact ⟨A,hz,hc.evaluate hn hb,hc⟩

theorem value_mem {x : ℝ} (hx : x ∈ multipliers) : x*π^2 ∈ zeroValues := by
  obtain ⟨N,B,h⟩ := hx
  obtain ⟨A,hz,hv,_⟩ := both_sums h
  exact Submodule.subset_span ⟨N,B,A,h.1,h.2.1,hz,hv⟩

#print axioms Cert.evaluate
#print axioms both_sums
#print axioms value_mem
end BBP.Second
end

