import LogGridRows

/-! # Exact evaluations on the three smaller radices -/
noncomputable section
namespace BBP.LogGrid
open BBP.SmallKernel BBP.Transform BBP.Mix BBP.Zero
open scoped ComplexConjugate
set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

private lemma norm_eq (x y z : K) (hp : 0 < (argPt x).re)
    (hq : 0 < (argPt y).re) (hr : 0 < (argPt z).re)
    (he : (argPt x * conj (argPt x)) * (argPt y * conj (argPt y)) =
        argPt z * conj (argPt z)) :
    (lg x).re + (lg y).re = (lg z).re := by
  have pp (a : K) (p : 0 < (argPt a).re) : 0 < (argPt a * conj (argPt a)).re := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (argPt a).im]
  have nn (a : K) (p : 0 < (argPt a).re) :
      (Complex.log (argPt a * conj (argPt a))).re = 2*(lg a).re := by
    have hh := combine p (show 0 < (conj (argPt a)).re by simpa using p)
    rw [← hh,Complex.add_re,lg_conj a p,Complex.conj_re,two_mul]
    rfl
  have hh := congrArg Complex.re (combine (pp x hp) (pp y hq))
  rw [he,Complex.add_re,nn x hp,nn y hq,nn z hr] at hh
  linarith

private lemma im_eq (x y : K) (hp : 0 < (argPt x).re) (hq : 0 < (argPt y).re)
    (he : argPt x * conj (argPt y) = argPt y * conj (argPt x)) :
    (lg x).im = (lg y).im := by
  have h := same_angle hp hq he
  rw [lg_conj y hq,lg_conj x hp] at h
  have c := congrArg Complex.im h
  change (lg x).im - -(lg x).im = (lg y).im - -(lg y).im at c
  linarith

private theorem r3 : (lg y1).re + (lg y2).re = (lg (rat (1/3))).re := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp : (Real.sqrt 3)^4 = 9 := by rw [show 4 = 2*2 by rfl,pow_mul,hs]; norm_num
  apply norm_eq <;> try norm_num [argPt,val,y1,y2,rat]
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im] <;> ring_nf
  rw [hs,hp]
  norm_num
  exact Or.inr trivial

private theorem r4 : (lg y3).re + (lg y3).re = (lg (rat (3/4))).re := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp : (Real.sqrt 3)^4 = 9 := by rw [show 4 = 2*2 by rfl,pow_mul,hs]; norm_num
  apply norm_eq <;> norm_num [argPt,val,y3,rat]
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im] <;> ring_nf
  rw [hs,hp]
  norm_num

private lemma q1_pos : 0 < (argPt q1).re := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  norm_num [argPt,val,q1]
  nlinarith [sq_nonneg (Real.sqrt 3-2)]

private lemma q2_pos : 0 < (argPt q2).re := by
  norm_num [argPt,val,q2]
  linarith [Real.sqrt_nonneg 3]

private theorem r5 : (lg q1).re + (lg q2).re = (lg (rat (2/3))).re := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp : (Real.sqrt 3)^4 = 9 := by rw [show 4 = 2*2 by rfl,pow_mul,hs]; norm_num
  apply norm_eq _ _ _ q1_pos q2_pos (by norm_num [argPt,val,rat])
  apply Complex.ext <;>
    norm_num [argPt,val,q1,q2,rat,Complex.mul_re,Complex.mul_im] <;>
    ring_nf
  rw [hs,hp]
  norm_num

theorem t3_sum : HasSum (term 1 ((3:ℚ)^12) 24 t3) 0 := by
  have he : (lg y1).im = (lg y2).im := by
    apply im_eq <;> norm_num [argPt,val,y1,y2]
    apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im] <;> ring
  convert odd3_sum using 1
  simp only [odd3,answer,atom_rad,he]
  norm_num

theorem t32_sum : HasSum (term 1 (((3:ℚ)/2)^12) 24 t32) 0 := by
  have he : (lg q1).im = (lg q2).im := by
    apply im_eq _ _ q1_pos q2_pos
    apply Complex.ext <;> norm_num [argPt,val,q1,q2,Complex.mul_re,Complex.mul_im] <;> ring
  convert odd32_sum using 1
  simp only [odd32,answer,atom_rad,he]
  norm_num

def pair3 : List Atom := [⟨1,rat 36,y1⟩,⟨1,rat 36,y2⟩,⟨2,rat (-36),rat (1/3)⟩]
def pair4 : List Atom := [⟨1,rat 18,y3⟩,⟨2,rat (-9),rat (3/4)⟩]
def pair5 : List Atom := [⟨1,rat 16,q1⟩,⟨1,rat 16,q2⟩,⟨2,rat (-16),rat (2/3)⟩]

theorem d3_zero : HasSum (term 1 (3^12) 24 (pack 729 12 d3)) 0 := by
  have a : answer pair3 = 0 := by
    simp only [pair3,answer,atom_rat]
    norm_num
    linarith [r3]
  rw [← a]
  exact log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem d4_zero : HasSum (term 1 ((4/3)^6) 12 d4) 0 := by
  have a : answer pair4 = 0 := by
    simp only [pair4,answer,atom_rat]
    norm_num
    linarith [r4]
  rw [← a]
  exact log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem d5_zero : HasSum (term 1 ((3/2)^12) 24 d5) 0 := by
  have a : answer pair5 = 0 := by
    simp only [pair5,answer,atom_rat]
    norm_num
    linarith [r5]
  rw [← a]
  exact log_block (by decide) (by norm_num) (by decide +kernel) (by decide +kernel)

#print axioms d3_zero
#print axioms d4_zero
#print axioms d5_zero
#print axioms t3_sum
#print axioms t32_sum
end BBP.LogGrid
end
