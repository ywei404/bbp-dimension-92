import BBPSecond
/-! From the numerical degree-two sum to the complex dilogarithm coordinates.
The same block also supplies the logarithmic sum in degree one. -/
noncomputable section
namespace BBP.Period
open BBP.Second BBP.Prime13 BBP.Transform BBP.Grid BBP.Evaluations
open Finset
set_option maxHeartbeats 950000

variable {N : ℕ} {B : ℚ} {z r : ℂ} {x : ℝ} {A : ℕ → ℚ}

theorem rat_alg (q : ℚ) : IsAlgebraic ℚ (q:ℂ) :=
  ⟨Polynomial.X - Polynomial.C q, (Polynomial.monic_X_sub_C q).ne_zero, by simp⟩

theorem node_alg (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (hr : r^N = (B:ℂ)⁻¹) (j : Fin N) : IsAlgebraic ℚ (nodes N r z j) := by
  apply IsAlgebraic.of_pow hn
  rw [nodes,mul_pow,← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow,mul_one,hr]
  exact (rat_alg B).inv

theorem weight_alg (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (hr : r^N = (B:ℂ)⁻¹) (A : ℕ → ℚ) (j : Fin N) :
    IsAlgebraic ℚ (weights N A r z j) := by
  let K : Subfield ℂ := {
    carrier := {x | IsAlgebraic ℚ x}
    zero_mem' := isAlgebraic_zero
    one_mem' := isAlgebraic_one
    add_mem' := fun ha hb => IsAlgebraic.add ha hb
    neg_mem' := fun ha => IsAlgebraic.neg ha
    mul_mem' := fun ha hb => IsAlgebraic.mul ha hb
    inv_mem' := fun _ ha => IsAlgebraic.inv ha }
  change weights N A r z j ∈ K
  apply K.sum_mem
  intro k _
  have h : IsAlgebraic ℚ ((A k:ℂ)/(N:ℂ)) := by
    simpa using rat_alg (A k/N)
  exact h.mul ((node_alg hn hz hr j).inv.pow _)

theorem logarithmic (hn : 0 < N) (hb : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (hr : r^N = (B:ℂ)⁻¹) (A : ℕ → ℚ) :
    HasSum (fun n => (term 1 B N A n:ℂ))
      (∑ j, weights N A r z j * (-Complex.log (1 - nodes N r z j))) := by
  have he (j : Fin N) : weights N A r z j = -rawWeight N A (r*z^j.val) := by
    unfold weights nodes rawWeight
    rw [← sum_neg_distrib]
    simp
  simpa only [he, nodes, neg_mul_neg] using raw_hasSum hn hb hz hr A

theorem unpacked_target (hn : 0 < N) (hb : 1 < |B|) {y : ℂ}
    (h : HasSum (fun n : ℕ => (pack B N A n:ℂ)/(n:ℂ)^2) y)
    (hs : HasSum (term 2 B N A) x) : y = (x:ℂ) := by
  have hc : HasSum (fun n : ℕ => ((↑(pack B N A n) / (n:ℝ)^2 : ℝ):ℂ)) y := by
    simpa only [Complex.ofReal_div,Complex.ofReal_ratCast,Complex.ofReal_pow,Complex.ofReal_natCast] using h
  have hreal : HasSum (fun n : ℕ => (pack B N A n:ℝ)/(n:ℝ)^2) y.re :=
    Complex.reCLM.hasSum hc
  have he := hc.unique (Complex.hasSum_ofReal.mpr hreal)
  have hg : HasSum (term 2 B N A) y.re := by
    have hB : (B:ℝ) ≠ 0 := by
      exact_mod_cast (show B ≠ 0 from fun e => by rw [e,abs_zero] at hb; norm_num at hb)
    let c (j : ℕ) : ℝ := if j=0 then (B:ℝ) * (pack B N A N:ℝ) else (pack B N A j:ℝ)
    refine seriesBlock (c:=c) hn (by decide) ?_ ?_ ?_
    · refine hreal.congr_fun ?_
      intro j
      by_cases e : j=0 <;> simp [e,c]
    · intro j
      by_cases e : j=0
      · simp [e,c,hn.ne',hB]
      rw [show c (j+N)=(pack B N A (j+N):ℝ) from ite_eq_right (by omega),
        show c j=(pack B N A j:ℝ) from ite_eq_right e,period_pack hn B A j (by omega)]
      simp [div_eq_mul_inv,mul_comm]
    · intro j hj
      have hpos := (Finset.mem_Icc.mp hj).1
      have hpack := pack_at B N A 0 j hj
      simpa [c,show j ≠ 0 by omega] using congrArg (fun q : ℚ => (q:ℝ)) hpack
  exact he.trans (congrArg Complex.ofReal (hg.unique hs))

theorem numerical (hn : 0 < N) (hb : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (hr : r^N = (B:ℂ)⁻¹) (hs : HasSum (term 2 B N A) (x*Real.pi^2)) :
    ∑ j, weights N A r z j * li2 (nodes N r z j) = (x:ℂ)*(Real.pi:ℂ)^2 := by
  have h := hasSum_sum (s:=univ) fun j (_ : j ∈ (univ : Finset (Fin N))) =>
    (BBP.Bloch.closed_sum ((grid_inside hn hb hz hr).2 j.val).le).mul_left (weights N A r z j)
  simp only [← mul_div_assoc,← Finset.sum_div] at h
  rw [← Complex.ofReal_pow,← Complex.ofReal_mul]
  refine unpacked_target hn hb (h.congr_fun ?_) hs
  intro n
  by_cases h0 : n = 0
  · simp [h0]
  rw [spectral_block hn hb hz hr n (by omega)]
  rfl

#print axioms weight_alg
#print axioms logarithmic
#print axioms numerical
end BBP.Period
end

