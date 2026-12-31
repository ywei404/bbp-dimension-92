import AbelFirst

/-! Triplication of the principal logarithms by power series.
This computes G₃ with no branch uncertainty. -/
noncomputable section
namespace BBP.Abel
open BBP.Angle BBP.Evaluations BBP.Evaluations.Cube BBP.Evaluations.Nine Complex
set_option maxHeartbeats 1500000

def lg (z : ℂ) := log (1-z)

theorem distribute_log {z : ℂ} (hz : ‖z‖ < 1) :
    lg z + lg (z*w) + lg (z*w^2) = lg (z^3) := by
  have h1 : ‖z*w‖ < 1 := by simpa only [norm_mul,wnorm,mul_one] using hz
  have h2 : ‖z*w^2‖ < 1 := by simpa only [norm_mul,norm_pow,wnorm,one_pow,mul_one] using hz
  have h3 : ‖z^3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hs := ((hasSum_taylorSeries_neg_log hz).add
    (hasSum_taylorSeries_neg_log h1)).add (hasSum_taylorSeries_neg_log h2)
  have hv := (atom_log (m:=3) (by decide) h3).div_const (3:ℂ)
  have he : -log (1-z) + -log (1-z*w) + -log (1-z*w^2) =
      -(3:ℂ)*log (1-z^3)/3 := by
    apply hs.unique
    push_cast at hv
    refine hv.congr_fun ?_
    intro n
    simp only [mul_pow,← add_div]
    rw [show z^n + z^n*w^n + z^n*(w^2)^n = (1 + w^n + (w^2)^n)*z^n by ring,selector,atom]
    by_cases h : 3 ∣ n
    · rw [ite_eq_left h,ite_eq_left h,← pow_mul,Nat.mul_div_cancel' h]
      push_cast
      ring
    simp [h]
  unfold lg
  linear_combination -he

lemma sq_logs {x a : ℂ} (h : ‖a*x^2‖ < 1) :
    lg (a*x^2) + lg (a*(x*w)^2) + lg (a*(x*w^2)^2) = lg ((a*x^2)^3) := by
  have hw : (w^2)^2 = w := by linear_combination w*w3
  rw [mul_pow,mul_pow,hw,← mul_assoc,← mul_assoc,add_right_comm]
  exact distribute_log h

lemma lin_logs {x a : ℂ} (h : ‖a*x‖ < 1) :
    lg (a*x) + lg (a*(x*w)) + lg (a*(x*w^2)) = lg ((a*x)^3) := by
  rw [← mul_assoc,← mul_assoc]
  exact distribute_log h

theorem log_trace {x : ℂ} (hx : x^3 = 1/2) :
    G 1 x + G 1 (x*w) + G 1 (x*w^2) = G 3 x := by
  have h := insideX x hx
  have h1 := distribute_log h
  have h2 := lin_logs (x:=x) (a:=-1) (by simpa using h)
  have h3 := sq_logs (x:=x) (a:=-1) (by simpa using pow_lt_one₀ (norm_nonneg x) h (by decide : 2 ≠ 0))
  simp only [neg_one_mul] at h2 h3
  have ha := small_pair hx small_a
  have hb := small_pair hx small_b
  have h4 := sq_logs ha.1
  have h5 := sq_logs hb.1
  have h6 := lin_logs ha.2
  have h7 := lin_logs hb.2
  unfold lg at h1 h2 h3 h4 h5 h6 h7
  simp only [G,weighted,pow_one]
  linear_combination -52*h1 -108*h2 -56*h3 + 16*h4 +16*h5 +20*h6 +20*h7

theorem third_moment {x : ℂ} (hx : x^3 = 1/2) : G 3 x = 3*G 1 x := by
  have hp : (x*w)^3 = 1/2 := by rw [mul_pow,w3,mul_one,hx]
  have hm : (x*w^2)^3 = 1/2 := by
    rw [mul_pow, ← pow_mul,show 2*3 = 3*2 by decide,pow_mul,w3,one_pow,mul_one,hx]
  rw [← log_trace hx,first_moment hx,first_moment hp,first_moment hm]
  ring

theorem exp_third_moment {x : ℂ} (hx : x^3 = 1/2) :
    exp (G 3 x) = (2^52 / 3^36)^3 := by
  rw [third_moment hx, show (3:ℂ) = ((3:ℕ):ℂ) by norm_num, exp_natCast_mul,exp_moment hx]
  norm_num

#print axioms distribute_log
#print axioms third_moment
#print axioms exp_third_moment
end BBP.Abel
end
