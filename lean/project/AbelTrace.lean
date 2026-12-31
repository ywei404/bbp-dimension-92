import AbelDefs

/-! The trace of the cubic orbit. Unlike the two nontrivial characters,
the trivial projection is obtained directly from the multiplication law. -/
noncomputable section
namespace BBP.Abel
open BBP.Angle BBP.Evaluations BBP.Evaluations.Cube BBP.Evaluations.Nine Complex
open scoped Real
set_option maxHeartbeats 1500000

lemma selector (n : ℕ) :
    1 + w^n + (w^2)^n = if 3 ∣ n then 3 else 0 := by
  have hm : w^n = w^(n%3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, w3, one_pow, mul_one]
  rw [← pow_mul w 2 n, Nat.mul_comm 2 n, pow_mul, hm]
  simp only [Nat.dvd_iff_mod_eq_zero]
  have hs : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
  rcases hs with h | h | h
  · norm_num [h]
  · norm_num [h]
    linear_combination wsum
  · norm_num [h]
    linear_combination wsum + w*w3

lemma distribute {z : ℂ} (hz : ‖z‖ < 1) :
    li2 z + li2 (z*w) + li2 (z*w^2) = li2 (z^3)/3 := by
  have h1 : ‖z*w‖ < 1 := by simpa only [norm_mul,wnorm,mul_one] using hz
  have h2 : ‖z*w^2‖ < 1 := by simpa only [norm_mul,norm_pow,wnorm,one_pow,mul_one] using hz
  have h3 : ‖z^3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hs := ((li2_sum hz).add (li2_sum h1)).add (li2_sum h2)
  apply hs.unique
  refine ((atom_dilog (m:=3) (by decide) h3).div_const (3:ℂ)).congr_fun ?_
  intro n
  simp only [mul_pow,← add_div]
  rw [show z^n + z^n*w^n + z^n*(w^2)^n = (1 + w^n + (w^2)^n)*z^n by ring,selector,atom]
  by_cases h : 3 ∣ n
  · rw [ite_eq_left h,ite_eq_left h,← pow_mul,Nat.mul_div_cancel' h]
    push_cast
    ring
  simp [h]

lemma small_pair {x a : ℂ} (hx : x^3 = 1/2) (ha : ‖a‖^2 = 2) :
    ‖a*x^2‖ < 1 ∧ ‖-a/2*x‖ < 1 := by
  have h3 : ‖x‖^3 = 1/2 := by rw [← norm_pow,hx]; norm_num
  have h := insideX x hx
  constructor
  · have he : ‖a*x^2‖^2 = ‖x‖ := by
      rw [norm_mul,norm_pow,mul_pow,ha]
      linear_combination 2*‖x‖*h3
    nlinarith
  have he : ‖-a/2*x‖^2 = ‖x‖^2/2 := by
    rw [norm_mul,norm_div,norm_neg,mul_pow,div_pow,ha]
    norm_num
    ring
  nlinarith [norm_nonneg x]

lemma small_a : ‖(1+I:ℂ)‖^2 = 2 := by norm_num [Complex.sq_norm,normSq_apply]
lemma small_b : ‖(1-I:ℂ)‖^2 = 2 := by norm_num [Complex.sq_norm,normSq_apply]

def Cstar (x : ℂ) : ℂ :=
  -26*li2 (x^3) - 54*li2 ((-x)^3) - 14*li2 ((-x^2)^3) +
    16*(li2 (((1+I)*x^2)^3) + li2 (((1-I)*x^2)^3)) +
    4*(li2 ((-(1+I)/2*x)^3) + li2 ((-(1-I)/2*x)^3))

def orbitT (x : ℂ) := 9*H9 x-Cstar x

lemma Cstar_eq {x y : ℂ} (he : x^3 = y^3) : Cstar x = Cstar y := by
  have e : (x^2)^3 = (y^2)^3 := by
    rw [← pow_mul,← pow_mul,show 2*3=3*2 by decide,pow_mul,pow_mul,he]
  have neg3 (z : ℂ) : (-z)^3 = -(z^3) := by ring
  simp only [Cstar,mul_pow,neg3,he,e]

lemma sq_orbit {x a : ℂ} (h : ‖a*x^2‖ < 1) :
    li2 (a*x^2) + li2 (a*(x*w)^2) + li2 (a*(x*w^2)^2) = li2 ((a*x^2)^3)/3 := by
  have hw : (w^2)^2 = w := by linear_combination w*w3
  rw [mul_pow,mul_pow,hw,← mul_assoc,← mul_assoc,add_right_comm]
  exact distribute h

lemma lin_orbit {x a : ℂ} (h : ‖a*x‖ < 1) :
    li2 (a*x) + li2 (a*(x*w)) + li2 (a*(x*w^2)) = li2 ((a*x)^3)/3 := by
  rw [← mul_assoc,← mul_assoc]
  exact distribute h

theorem cubic_trace {x : ℂ} (hx : x^3 = 1/2) :
    H9 x + H9 (x*w) + H9 (x*w^2) = Cstar x/3 := by
  have h := insideX x hx
  have h1 := distribute h
  have h2 := lin_orbit (x:=x) (a:=-1) (by simpa using h)
  have h3 := sq_orbit (x:=x) (a:=-1) (by simpa using pow_lt_one₀ (norm_nonneg x) h (by decide : 2 ≠ 0))
  simp only [neg_one_mul] at h2 h3
  have ha := small_pair hx small_a
  have hb := small_pair hx small_b
  unfold H9 Cstar
  linear_combination -26*h1 -54*h2 -14*h3 +
    16*sq_orbit ha.1 +16*sq_orbit hb.1 +4*lin_orbit ha.2 +4*lin_orbit hb.2

theorem exact_values {q : ℝ} (hq : 0 < q) (hq3 : q^3 = 1/2) :
    orbitT q = 28*(π:ℂ)^2 ∧ orbitT (q*w) = -14*(π:ℂ)^2 ∧
    orbitT (q*w^2) = -14*(π:ℂ)^2 := by
  have hc : (q:ℂ)^3 = 1/2 := by rw [← ofReal_pow,hq3];norm_num
  have hp : ((q:ℂ)*w)^3 = (q:ℂ)^3 := by rw [mul_pow,w3,mul_one]
  have hm : ((q:ℂ)*w^2)^3 = (q:ℂ)^3 := by
    rw [mul_pow, ← pow_mul, show 2*3 = 3*2 by decide, pow_mul, w3, one_pow, mul_one]
  have ht := cubic_trace hc
  obtain ⟨he,hd⟩ := both9 hq hq3
  unfold orbitT
  rw [Cstar_eq hp,Cstar_eq hm]
  refine ⟨?_,?_,?_⟩
  · linear_combination 3*ht + 6*hd + 3*he
  · linear_combination 3*ht - 3*hd + 3*he
  · linear_combination 3*ht - 3*hd - 6*he

#print axioms distribute
#print axioms cubic_trace
#print axioms exact_values
end BBP.Abel
end
