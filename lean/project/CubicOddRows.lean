import CubicBloch
import LogGridSums

/-! # The odd rows after cancellation of the common logarithmic radius -/
noncomputable section
namespace BBP.Bloch
open BBP.Evaluations BBP.Transform BBP.SmallKernel BBP.LogGrid Real
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def contribution (t : Atom) : ℝ :=
  ((val t.w * li2 (val t.z)).re - R (val t.z)*t.result)/(t.m:ℝ)

def oddValue : List Atom → ℝ
  | [] => 0
  | t::ts => contribution t + oddValue ts

private theorem one_atom {N : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|)
    {t : Atom} (ht : Atom.fits N B t = true) :
    HasSum (fun j : ℕ => (val (t.coeff j)).re / (j : ℝ)^2)
      (contribution t - Real.log |(B:ℝ)|/(N:ℝ) * t.result) := by
  obtain ⟨hm,hd,hp⟩ := of_decide_eq_true ht
  have he := congrArg val hp
  rw [power_val,rat_val,Rat.cast_inv] at he
  have he' : ‖val t.z‖^(N/t.m) = |(B:ℝ)|⁻¹ := by
    rw [← norm_pow,he,norm_inv,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  have hn : ‖val t.z‖ < 1 := by
    by_contra! hh
    have h : ‖val t.z‖^(N/t.m) < 1 := by rw [he']; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hB)
    exact h.not_ge (one_le_pow₀ hh)
  have hr : R (val t.z)*(N:ℝ) = -Real.log |(B:ℝ)| * (t.m:ℝ) := by
    have g := congrArg Real.log he'
    rw [Real.log_pow,Real.log_inv] at g
    conv_lhs => rhs; rw [← Nat.div_mul_cancel hd,Nat.cast_mul]
    unfold R
    linear_combination (t.m:ℝ)*g
  rw [show contribution t - Real.log |(B:ℝ)|/(N:ℝ)*t.result =
      (val t.w * li2 (val t.z)).re/(t.m:ℝ) by
        unfold contribution
        field_simp
        linear_combination -t.result*hr]
  have h := ((li2_sum hn).mul_left (val t.w)).map Complex.reCLM.toLinearMap Complex.reCLM.continuous
  have hs := (BBP.Evaluations.injectDegree (s:=2) (k:=t.m)
    (a:=fun j => (val t.w*(val t.z)^j).re/(t.m:ℝ)) hm
    (y:=(val t.w*li2 (val t.z)).re/(t.m:ℝ)) (by
      refine (h.div_const (t.m:ℝ)).congr_fun ?_
      intro n
      change _ = (val t.w * (val t.z ^ n / (n:ℂ)^2)).re/(t.m:ℝ)
      rw [← mul_div_assoc,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re]
      ring))
  refine hs.congr_fun ?_
  intro j
  rw [atom_value]
  split
  · simp only [← Complex.ofReal_natCast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    have ha : (t.m:ℝ) ≠ 0 := by positivity
    congr 1
    field_simp
  simp

private theorem all_atoms {N : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|)
    {ts : List Atom} (h : ts.all (Atom.fits N B) = true) :
    HasSum (fun j : ℕ => (val (total ts j)).re / (j : ℝ)^2)
      (oddValue ts - Real.log |(B:ℝ)|/(N:ℝ)*answer ts) := by
  induction ts with
  | nil => simp [oddValue,total,rat_val,answer,hasSum_zero]
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp h
    rw [oddValue,answer,mul_add,add_sub_add_comm]
    refine ((one_atom hN hB ht).add (ih hs)).congr_fun ?_
    intro j
    rw [total,plus_val,Complex.add_re,add_div]

theorem odd_block {N : ℕ} {B : ℚ} {A : ℕ → ℚ} {ts : List Atom}
    (hN : 0 < N) (hB : 1 < |B|) (ht : ts.all (Atom.fits N B) = true)
    (ha : agrees A ts N = true) (hz : HasSum (term 1 B N A) 0) :
    HasSum (term 2 B N A) (oddValue ts) := by
  have h := all_atoms hN hB ht
  rw [(log_block hN hB ht ha).unique hz,mul_zero,sub_zero] at h
  apply BBP.Evaluations.seriesBlock (c := fun j => (val (total ts j)).re) hN
    (by decide) h (total_valid hN hB ht).2
  intro j hj
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
  have e := of_decide_eq_true (List.all_eq_true.mp ha (j-1) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel lo] at e
  simp [val,e.1,e.2]

theorem contribution_im (m : ℕ) (k : ℚ) (x : K) :
    contribution ⟨m,imWt k,x⟩ = (k:ℝ)*D (val x)/m := by
  rw [contribution,atom_im,D]
  simp only [lg,argPt,Complex.mul_re]
  have h : (val (imWt k)).re = 0 := by simp [imWt,val]
  have h' : (val (imWt k)).im = -(k:ℝ) := by simp [imWt,val]
  rw [h,h']
  ring

theorem contribution_rad (m : ℕ) (k : ℚ) (x : K) :
    contribution ⟨m,radWt k,x⟩ = (k:ℝ)*√3*D (val x)/m := by
  rw [contribution,atom_rad,D]
  simp only [lg,argPt,Complex.mul_re]
  have h : (val (radWt k)).re = 0 := by simp [radWt,val]
  have h' : (val (radWt k)).im = -(k:ℝ)*√3 := by simp [radWt,val]
  rw [h,h']
  ring

theorem odd_zi : HasSum (term 2 (-1024) 20 zi) (oddValue si) :=
  odd_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel) zi_sum

theorem odd_extra3 : HasSum (term 2 4096 24 extra3) (oddValue ss3) :=
  odd_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel) extra3_sum

theorem odd_extra4 : HasSum (term 2 4096 24 extra4) (oddValue ss4) :=
  odd_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel) extra4_sum

theorem odd_t3 : HasSum (term 2 (3^12) 24 t3) (oddValue odd3) :=
  odd_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel) t3_sum

theorem odd_t32 : HasSum (term 2 ((3/2)^12) 24 t32) (oddValue odd32) :=
  odd_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel) t32_sum

#print axioms odd_block
#print axioms odd_zi
#print axioms odd_extra3
#print axioms odd_extra4
#print axioms odd_t3
#print axioms odd_t32
end BBP.Bloch
end
