import ShortCert

/-! # Principal branches for the three zero relations and their companions -/
noncomputable section
namespace BBP.SmallKernel
open BBP.Zero BBP.Transform Real
open scoped ComplexConjugate

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

def argPt (x : K) := 1-val x
def lg (x : K) := Complex.log (argPt x)
def half := rat (1/2)
def mh := rat (-1/2)

lemma lg_conj (x : K) (h : 0 < (argPt x).re) :
    Complex.log (conj (argPt x)) = conj (lg x) :=
  Complex.log_conj _ (Complex.arg_lt_pi_iff.mpr (Or.inl h.le)).ne

lemma l_real : (lg half).im = 0 := by
  have h : argPt half = ((1/2 : ℝ):ℂ) := by
    apply Complex.ext <;> norm_num [argPt,half,rat_val]
  rw [lg,h,← Complex.ofReal_log (by norm_num),Complex.ofReal_im]

lemma gauss_log : 2*(lg Z).re = (lg half).re := by
  have hp : 0 < (argPt Z).re := by norm_num [argPt,val,Z]
  have e := combine hp (show 0 < (conj (argPt Z)).re by simpa using hp)
  have a : argPt Z * conj (argPt Z) = argPt half := by
    apply Complex.ext <;> norm_num [argPt,val,Z,half,rat,Complex.mul_re,Complex.mul_im]
  rw [a,lg_conj Z hp] at e
  have c := congrArg Complex.re e
  change (lg Z).re + (lg Z).re = (lg half).re at c
  linarith

lemma bell_log : 2*lg Zsq - lg Zneg5 = lg Z - lg half := by
  have hp : 0 < (argPt Zsq).re := by norm_num [argPt,val,Zsq]
  have hq : 0 < (argPt Z).re := by norm_num [argPt,val,Z]
  have hr : 0 < (argPt half).re := by norm_num [argPt,val,half,rat]
  have hv : 0 < (argPt Zsq * argPt Zsq).re := by
    norm_num [argPt,val,Zsq,Complex.mul_re]
  have e := combine hp hp
  have f := combine hr hv
  have g := combine hq (show 0 < (argPt Zneg5).re by norm_num [argPt,val,Zneg5])
  have u : argPt half * (argPt Zsq * argPt Zsq) = argPt Z * argPt Zneg5 := by
    apply Complex.ext <;> norm_num [argPt,val,half,rat,Zsq,Z,Zneg5,Complex.mul_re,Complex.mul_im]
  rw [u, ← g, ← e] at f
  unfold lg
  linear_combination f

lemma sixth_log : 2*(lg X).re = (lg half).re + (lg mh).re := by
  have hs : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < (argPt X).re := by norm_num [argPt,val,X]
  have e := combine hp (show 0 < (conj (argPt X)).re by simpa using hp)
  have f := combine (show 0 < (argPt half).re by norm_num [argPt,val,half,rat])
    (show 0 < (argPt mh).re by norm_num [argPt,val,mh,rat])
  have eq : argPt X * conj (argPt X) = argPt half * argPt mh := by
    apply Complex.ext <;> norm_num [argPt,val,X,half,mh,rat,Complex.mul_re,Complex.mul_im] <;>
      nlinarith
  rw [eq, ← f,lg_conj X hp] at e
  have c := congrArg Complex.re e
  change (lg X).re + (lg X).re = (lg half).re + (lg mh).re at c
  linarith

lemma sixth_arg : (lg X).im = π/6 := by
  have hp : 0 < (argPt X).re := by norm_num [argPt,val,X]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  obtain ⟨ha,hb⟩ := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp))
  have e : (argPt X).im / (argPt X).re = 1/√3 := by
    norm_num [argPt,val,X]
    field_simp
    nlinarith
  rw [lg,Complex.log_im,← Real.arctan_tan ha hb,Complex.tan_arg,e,← Real.tan_pi_div_six]
  exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

lemma twelfth_log : lg P + lg R = lg half ∧ (lg P).im = (lg X).im := by
  have hs : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 < (argPt P).re := by
    norm_num [argPt,val,P]
    nlinarith [sq_nonneg (√3-2)]
  have hr : 0 < (argPt R).re := by
    norm_num [argPt,val,R]
    linarith [Real.sqrt_nonneg 3]
  have hx : 0 < (argPt X).re := by norm_num [argPt,val,X]
  constructor
  · have e : argPt P * argPt R = argPt half := by
      apply Complex.ext <;> norm_num [argPt,val,P,R,half,rat,Complex.mul_re,Complex.mul_im] <;>
        nlinarith
    rw [lg,lg,lg,combine hp hr,e]
  · have e : argPt P * conj (argPt X) = argPt X * conj (argPt P) := by
      apply Complex.ext <;> norm_num [argPt,val,P,X,Complex.mul_re,Complex.mul_im] <;> nlinarith
    have a := same_angle hp hx e
    rw [lg_conj P hp,lg_conj X hx] at a
    have c := congrArg Complex.im a
    change (lg P).im - -(lg P).im = (lg X).im - -(lg X).im at c
    linarith

#print axioms gauss_log
#print axioms bell_log
#print axioms sixth_log
#print axioms sixth_arg
#print axioms twelfth_log
end BBP.SmallKernel
end
