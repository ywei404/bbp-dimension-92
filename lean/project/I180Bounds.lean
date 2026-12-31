import I180Evaluation
import I180Transfer
import I180Tail

/-! The printed error tests, reduced to rational arithmetic. The
intervals are obtained before the lattice or its integer is used. -/
noncomputable section
namespace BBP.I180
open Complex BBP.Abel BBP.Evaluations.Cube
open scoped Real
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem finiteChecks :
    testG g1 g2 ∧ testT t0 t1 t2 false 28 ∧ testT t0 t1 t2 true (-14) := by
  decide +kernel

lemma inv_im_zero {x : ℂ} : (1/x).im = 0 ↔ x.im = 0 := by
  have hs {z : ℂ} (h : z.im = 0) : (1/z).im = 0 := by
    rw [one_div,Complex.inv_im,h]
    simp
  exact ⟨fun h => by simpa only [one_div_one_div] using hs h,hs⟩

/-- The imaginary interval used to choose the logarithm. -/
theorem G_interval {x : ℂ} (hx : x^3 = 1/2) : |(G 1 x).im| < 1/1000 := by
  by_cases h : x.im = 0
  · have hr : (x.re:ℂ) = x := by apply Complex.ext <;> simp [h]
    have he : x.re^3 = 1/2 := by
      apply Complex.ofReal_injective
      rw [ofReal_pow,hr,hx]
      norm_num
    rw [← hr, realG he]
    norm_num
  have hs := (pair_bound g0 g1 g2 (root_inv hx) (mt inv_im_zero.mp h)).2
  rw [← evalG180 hx] at hs
  exact transferG finiteChecks.1 hs (tailG hx)

/-- Both strict rational enclosures, distinguished by the embedding. -/
theorem T_intervals {x : ℂ} (hx : x^3 = 1/2) :
    (x.im = 0 → |(orbitT x).re / π^2 - 28| < 1/1000) ∧
    (x.im ≠ 0 → |(orbitT x).re / π^2 - (-14)| < 1/1000) := by
  constructor
  · intro h
    have hs := real_bound t0 t1 t2 (root_inv hx) (inv_im_zero.mpr h)
    rw [← evalT180 hx] at hs
    simpa only [Rat.cast_ofNat] using transferT finiteChecks.2.1 hs (tailT hx)
  · intro h
    have hs := (pair_bound t0 t1 t2 (root_inv hx) (mt inv_im_zero.mp h)).1
    rw [← evalT180 hx] at hs
    simpa only [Rat.cast_neg, Rat.cast_ofNat] using transferT finiteChecks.2.2 hs (tailT hx)

#print axioms finiteChecks
#print axioms G_interval
#print axioms T_intervals
end BBP.I180
end
