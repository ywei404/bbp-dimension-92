import AbelWeights
import PentMembers

/-! Passage from the signed table to the lattice in Section 18.
No division in the additive period quotient is used. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations BBP.Evaluations.Nine BBP.Pent
open scoped Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def compress (L : Logs) (z : ℂ) := 9*li2 z - li2 (z^3) + L.s z * correction L z

lemma compress_one {L : Logs} {z : ℂ} (h : L.G z) (hz : ‖z‖ < 1) :
    (9:ℤ) • R L z - R L (z^3) = q (compress L z) := by
  have ht : ‖z^3‖ < 1 := by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  rw [R,R,F_inner hz.le,F_inner ht.le,(L.power h 3).2,← map_zsmul,← map_sub]
  congr 1
  unfold compress correction
  rw [zsmul_eq_mul]
  push_cast
  ring

lemma seven_q (x : ℂ) (f : ℂ → ℂ) :
    seven x (fun z => q (f z)) = q (sevenC x f) := by
  unfold seven sevenC
  rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div]
  simp only [← map_zsmul,← map_add]
  apply congrArg q
  simp only [zsmul_eq_mul]
  push_cast
  ring

lemma compress_seven {x : ℂ} {L : Logs} (h : SevenOK L x) (hx : x^3 = 1/2) :
    seven x (fun a => (9:ℤ) • R L a - R L (a^3)) = q (sevenC x (compress L)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  have hb := insideX x hx
  have hn : ‖-x^2‖ < 1 := by
    rw [norm_neg,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hb (by decide)
  obtain ⟨a,b⟩ := small_pair hx small_a
  obtain ⟨c,d⟩ := small_pair hx small_b
  rw [← seven_q,seven,seven,← div_mul_eq_mul_div,← div_mul_eq_mul_div]
  simp only [compress_one h1.1 hb, compress_one h2.1 (by simpa using hb),
    compress_one h3.1 hn, compress_one h4.1 a, compress_one h5.1 c,
    compress_one h6.1 b, compress_one h7.1 d]

lemma compress_value {x : ℂ} {L : Logs} (h : SevenOK L x) (hx : x^3 = 1/2) :
    sevenC x (compress L) = orbitT x := by
  have he := cancellation h hx
  unfold sevenC at he
  unfold sevenC compress orbitT H9 Cstar
  linear_combination he

theorem lattice {x : ℂ} (hx : x^3 = 1/2) :
    ∃ n : ℤ, orbitT x = n*((π:ℂ)^2/96) := by
  have hu : (1/x)^3 = 2 := by rw [div_pow,one_pow,hx];norm_num
  obtain ⟨_,_,L,h,_,hc⟩ := certificate34 hu
  have hm := members hu L h
  rw [one_div_one_div] at hc
  dsimp only at hm
  rw [one_div_one_div] at hm
  have hs : SevenOK L x := hm
  rw [compress_seven hs hx,compress_value hs hx,← map_zsmul] at hc
  have he := (QuotientAddGroup.eq_zero_iff _).mp
    (show (↑((4:ℤ) • orbitT x) : Q) = 0 from hc)
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp he
  refine ⟨n,?_⟩
  rw [zsmul_eq_mul,zsmul_eq_mul] at hn
  push_cast at hn
  linear_combination -hn/4


/-- Branch selection uses only the real enclosure once the lattice is known. -/
theorem select_integer {x : ℂ} (hx : x^3 = 1/2) (p : ℤ)
    (h : |(orbitT x).re / π^2 - p| < 1/1000) :
    orbitT x = p*(π:ℂ)^2 := by
  obtain ⟨n,hn⟩ := lattice hx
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

/-- The stated enclosures also follow from the independent trace proof. -/
theorem printed_enclosures {q : ℝ} (hq : 0 < q) (hq3 : q^3 = 1/2) :
    |(orbitT q).re / π^2 - 28| < 1/1000 ∧
    |(orbitT (q*BBP.Evaluations.Cube.w)).re / π^2 - (-14)| < 1/1000 ∧
    |(orbitT (q*BBP.Evaluations.Cube.w^2)).re / π^2 - (-14)| < 1/1000 := by
  obtain ⟨h1,h2,h3⟩ := exact_values hq hq3
  have h (n : ℝ) : |((n:ℂ)*(π:ℂ)^2).re / π^2 - n| < 1/1000 := by
    rw [← ofReal_pow,← ofReal_mul,ofReal_re,mul_div_cancel_right₀ _ (pow_ne_zero 2 Real.pi_ne_zero)]
    norm_num
  rw [h1,h2,h3]
  exact ⟨by simpa using h 28,by simpa using h (-14),by simpa using h (-14)⟩

#print axioms select_integer
#print axioms printed_enclosures
#print axioms compress_value
#print axioms lattice
end BBP.Abel
end
