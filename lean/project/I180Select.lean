import I180Defs
import AbelLattice

/-! # Selecting the integral multiple from the two enclosures
In each embedding the bound on the imaginary part determines the
principal logarithm in the product identity. The logarithmic trace
then gives the third moment. Both corrections in the signed certificate
cancel, leaving a lattice in which the final interval contains one point. -/
noncomputable section
namespace BBP.I180
open Complex BBP.Abel BBP.Pent BBP.Evaluations BBP.Evaluations.Nine BBP.Evaluations.Cube
open scoped Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

section
variable (hp : ∀ y : ℂ, y^3 = 1/2 → exp (G 1 y) = 2^52/3^36)
         (hb : ∀ y : ℂ, y^3 = 1/2 → |(G 1 y).im| < 1/1000)
include hp hb

/-- The interval in the middle column fixes the logarithmic branch. -/
theorem principal180 {x : ℂ} (hx : x^3 = 1/2) :
    G 1 x = log (2^52/3^36) := by
  obtain ⟨lo,hi⟩ := abs_lt.mp (hb x hx)
  have left : -π < (G 1 x).im := by linarith [Real.pi_gt_three]
  have right : (G 1 x).im ≤ π := by linarith [Real.pi_gt_three]
  rw [← hp x hx, Complex.log_exp left right]

theorem im_zero180 {x : ℂ} (hx : x^3 = 1/2) : (G 1 x).im = 0 := by
  have h : log (2^52/3^36) = ↑(Real.log (2^52/3^36)) := by
    rw [ofReal_log (by positivity)]
    push_cast
    rfl
  rw [principal180 hp hb hx,h,ofReal_im]

theorem third180 {x : ℂ} (hx : x^3 = 1/2) : G 3 x = 3*G 1 x := by
  have h₁ : (x*w)^3 = 1/2 := by rw [mul_pow,w3,mul_one,hx]
  have h₂ : (x*w^2)^3 = 1/2 := by
    rw [mul_pow, ← pow_mul,show 2*3 = 3*2 by decide,pow_mul,w3,one_pow,mul_one,hx]
  rw [← log_trace hx,principal180 hp hb hx,principal180 hp hb h₁,principal180 hp hb h₂]
  ring

private theorem split180 {x : ℂ} {L : Logs} (h : SevenOK L x) (hx : x^3 = 1/2) :
    splitG L 3 x = 3*splitG L 1 x := by
  have h₁ := (moment_pair h (.inl rfl)).times 3
  have h₃ := moment_pair h (.inr rfl)
  rw [← h₃.eq,third180 hp hb hx]
  simpa using h₁.eq

theorem cancellation180 {L : Logs} {x : ℂ} (h : SevenOK L x) (hx : x^3 = 1/2) :
    sevenC x (fun z => L.s z * correction L z) = 0 := by
  rw [logs_weighted h hx]
  have e : weighted (correction L) x =
      9*G 1 x-3*G 3 x-(9*splitG L 1 x-3*splitG L 3 x)/2 := by
    unfold correction
    simpa only [G,splitG,pow_one] using weighted_linear x
      (fun z => log (1-z)) (fun z => log (1-z^3))
      (fun z => L.s (1-z)) (fun z => L.s (1-z^3))
  rw [e,third180 hp hb hx,split180 hp hb h hx]
  ring

private lemma compress180 {x : ℂ} {L : Logs} (h : SevenOK L x) (hx : x^3 = 1/2) :
    sevenC x (compress L) = orbitT x := by
  have he := cancellation180 hp hb h hx
  unfold sevenC at he
  unfold sevenC compress orbitT H9 Cstar
  linear_combination he

/-- Passage from the signed certificate to the lattice without dividing
in the additive period quotient. -/
theorem lattice180 {x : ℂ} (hx : x^3 = 1/2) :
    ∃ n : ℤ, orbitT x = n*((π:ℂ)^2/96) := by
  have hu : (1/x)^3 = 2 := by rw [div_pow,one_pow,hx];norm_num
  obtain ⟨_,_,L,h,_,hc⟩ := certificate34 hu
  have hm := members hu L h
  rw [one_div_one_div] at hc
  dsimp only at hm
  rw [one_div_one_div] at hm
  have hs : SevenOK L x := hm
  rw [compress_seven hs hx,compress180 hp hb hs hx,← map_zsmul] at hc
  have he := (QuotientAddGroup.eq_zero_iff _).mp
    (show (↑((4:ℤ) • orbitT x) : Q) = 0 from hc)
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp he
  refine ⟨n,?_⟩
  rw [zsmul_eq_mul,zsmul_eq_mul] at hn
  push_cast at hn
  linear_combination -hn/4

/-- The final interval fixes the integer multiple. -/
theorem select180 {x : ℂ} (hx : x^3 = 1/2) (p : ℤ)
    (h : |(orbitT x).re / π^2 - p| < 1/1000) :
    orbitT x = p*(π:ℂ)^2 := by
  obtain ⟨n,hn⟩ := lattice180 hp hb hx
  have he : (orbitT x).re / π^2 = (n:ℝ)/96 := by
    rw [hn,show (n:ℂ)*((π:ℂ)^2/96) = Complex.ofReal ((n:ℝ)*(π^2/96)) by simp,ofReal_re]
    have := Real.pi_ne_zero
    field_simp
  rw [he] at h
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  have hl' : 96*p-1 < n := by
    exact_mod_cast (show 96*(p:ℝ)-1 < n by linarith)
  have hr' : n < 96*p+1 := by
    exact_mod_cast (show (n:ℝ) < 96*p+1 by linarith)
  rw [hn, show n = 96*p by omega]
  push_cast
  ring

end
#print axioms principal180
#print axioms im_zero180
#print axioms third180
#print axioms cancellation180
#print axioms lattice180
#print axioms select180
end BBP.I180
end
