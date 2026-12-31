import ShortBranch

/-! # Exact evaluations of the seven zero series and the sixth-root companion -/
noncomputable section
namespace BBP.SmallKernel
open BBP.Transform Real
set_option maxHeartbeats 2500000

lemma atom_rat (m : ℕ) (k : ℚ) (x : K) :
    Atom.result ⟨m,rat k,x⟩ = -(k:ℝ)*(lg x).re := by
  simp [Atom.result,rat_val,lg,argPt,Complex.mul_re]

lemma atom_im (m : ℕ) (k : ℚ) (x : K) :
    Atom.result ⟨m,imWt k,x⟩ = -(k:ℝ)*(lg x).im := by
  change (val (imWt k) * -lg x).re = _
  simp [val,imWt,Complex.mul_re]

lemma atom_rad (m : ℕ) (k : ℚ) (x : K) :
    Atom.result ⟨m,radWt k,x⟩ = -(k:ℝ)*√3*(lg x).im := by
  change (val (radWt k) * -lg x).re = _
  simp [val,radWt,Complex.mul_re]

theorem z8_sum : HasSum (term 1 16 8 z8) 0 := by
  convert z8_raw using 1
  simp only [s8,answer,atom_rat]
  simp only [show rat (1/2) = half from rfl]
  norm_num
  linarith [gauss_log]
#print axioms z8_sum

theorem zr_sum : HasSum (term 1 (-1024) 20 zr) 0 := by
  convert zr_raw using 1
  simp only [sr,answer,atom_rat]
  norm_num
  have a := congrArg Complex.re bell_log
  simp only [two_mul, Complex.add_re,Complex.sub_re] at a
  linarith [gauss_log]
#print axioms zr_sum

theorem zi_sum : HasSum (term 1 (-1024) 20 zi) 0 := by
  convert zi_raw using 1
  simp only [si,answer,atom_im]
  norm_num
  have a := congrArg Complex.im bell_log
  simp only [two_mul,Complex.add_im,Complex.sub_im,l_real] at a
  linarith
#print axioms zi_sum

theorem root3_sum : HasSum (term 1 4096 24 root3) (√3 * π) := by
  convert root3_raw using 1
  simp only [s3,answer,atom_rad]
  norm_num
  rw [sixth_arg]
  ring
#print axioms root3_sum

theorem extra1_sum : HasSum (term 1 4096 24 extra1) 0 := by
  convert extra1_raw using 1
  simp only [ss1,answer,atom_rat]
  simp only [show rat (1/2) = half from rfl,show rat (-1/2) = mh from rfl]
  norm_num
  linarith [sixth_log]
#print axioms extra1_sum

theorem extra2_sum : HasSum (term 1 4096 24 extra2) 0 := by
  convert extra2_raw using 1
  simp only [ss2,answer,atom_rat]
  simp only [show rat (1/2) = half from rfl]
  norm_num
  have a := congrArg Complex.re twelfth_log.1
  rw [Complex.add_re] at a
  linarith
#print axioms extra2_sum

theorem extra3_sum : HasSum (term 1 4096 24 extra3) 0 := by
  convert extra3_raw using 1
  simp only [ss3,answer,atom_im]
  norm_num
  have a := congrArg Complex.im twelfth_log.1
  rw [Complex.add_im,l_real] at a
  linarith
#print axioms extra3_sum

theorem extra4_sum : HasSum (term 1 4096 24 extra4) 0 := by
  convert extra4_raw using 1
  simp only [ss4,answer,atom_rad]
  norm_num
  have a := congrArg Complex.im twelfth_log.1
  rw [Complex.add_im,l_real,twelfth_log.2] at a
  rw [twelfth_log.2,show (lg R).im = -(lg X).im by linarith]
  ring
#print axioms extra4_sum

end BBP.SmallKernel
end
