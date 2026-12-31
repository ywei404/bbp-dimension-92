import I180Bounds
import I180Product
import I180Select

/-! The interval proof of the cubic orbit values. The 180-term test
fixes the logarithmic branch before the 34 five-term relations are used
to select the integer in the real enclosure. -/
noncomputable section
namespace BBP.I180
open Complex BBP.Abel BBP.Evaluations.Cube BBP.Evaluations.Nine
open scoped Real
set_option maxHeartbeats 2000000

theorem branch_zero {x : ℂ} (hx : x^3 = 1/2) : (G 1 x).im = 0 :=
  im_zero180 (fun _ h => productG h) (fun _ h => G_interval h) hx

theorem orbit_lattice {x : ℂ} (hx : x^3 = 1/2) :
    ∃ n : ℤ, orbitT x = n*((π:ℂ)^2/96) :=
  lattice180 (fun _ h => productG h) (fun _ h => G_interval h) hx

private lemma pair_cubes {q : ℝ} (hq3 : q^3 = 1/2) :
    (q:ℂ)^3 = 1/2 ∧ ((q:ℂ)*w)^3 = 1/2 ∧ ((q:ℂ)*w^2)^3 = 1/2 := by
  have h : (q:ℂ)^3 = 1/2 := by rw [← ofReal_pow,hq3]; norm_num
  refine ⟨h,?_,?_⟩
  · rw [mul_pow,h,w3,mul_one]
  · rw [mul_pow,h,← pow_mul,show 2*3=3*2 by decide,pow_mul,w3,one_pow,mul_one]

/-- All three intervals in the final column of the table. -/
theorem three_intervals {q : ℝ} (hq : 0 < q) (hq3 : q^3 = 1/2) :
    |(orbitT q).re / π^2 - 28| < 1/1000 ∧
    |(orbitT (q*w)).re / π^2 - (-14)| < 1/1000 ∧
    |(orbitT (q*w^2)).re / π^2 - (-14)| < 1/1000 := by
  obtain ⟨h₀,h₁,h₂⟩ := pair_cubes hq3
  have hw : w.im ≠ 0 := by
    change Real.sqrt 3 / 2 ≠ 0
    positivity
  have hq₁ : ((q:ℂ)*w).im ≠ 0 := by
    rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
    exact mul_ne_zero hq.ne' hw
  have hq₂ : ((q:ℂ)*w^2).im ≠ 0 := by
    rw [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,w2,conj_im]
    exact mul_ne_zero hq.ne' (neg_ne_zero.mpr hw)
  exact ⟨(T_intervals h₀).1 (ofReal_im _), (T_intervals h₁).2 hq₁,
    (T_intervals h₂).2 hq₂⟩

/-- Integer selection, with no input from the trace evaluation of H. -/
theorem selected_values {q : ℝ} (hq : 0 < q) (hq3 : q^3 = 1/2) :
    orbitT q = 28*(π:ℂ)^2 ∧ orbitT (q*w) = -14*(π:ℂ)^2 ∧
    orbitT (q*w^2) = -14*(π:ℂ)^2 := by
  obtain ⟨h₀,h₁,h₂⟩ := pair_cubes hq3
  obtain ⟨b₀,b₁,b₂⟩ := three_intervals hq hq3
  have pick := @select180 (fun _ h => productG h) (fun _ h => G_interval h)
  refine ⟨?_,?_,?_⟩
  · simpa using pick h₀ 28 (by simpa using b₀)
  · simpa using pick h₁ (-14) (by simpa using b₁)
  · simpa using pick h₂ (-14) (by simpa using b₂)

/-- The central difference of Section 16.2 recovered from Section 18.3. -/
theorem cubic_difference {q : ℝ} (hq : 0 < q) (hq3 : q^3 = 1/2) :
    H9 (q*w) = H9 (q*w^2) ∧ H9 q - H9 (q*w) = 14*(π:ℂ)^2/3 := by
  obtain ⟨h₀,h₁,h₂⟩ := pair_cubes hq3
  obtain ⟨b₀,b₁,b₂⟩ := selected_values hq hq3
  unfold orbitT at b₀ b₁ b₂
  rw [Cstar_eq (h₁.trans h₀.symm)] at b₁
  rw [Cstar_eq (h₂.trans h₀.symm)] at b₂
  constructor
  · linear_combination b₁/9 - b₂/9
  · linear_combination b₀/9 - b₁/9

#print axioms branch_zero
#print axioms orbit_lattice
#print axioms three_intervals
#print axioms selected_values
#print axioms cubic_difference
end BBP.I180
end
