import AbelTrace

/-! The principal logarithmic moment in every cubic embedding. The
derivative series fixes its logarithm exactly, including the imaginary part. -/
noncomputable section
namespace BBP.Abel
open BBP.Angle BBP.Evaluations BBP.Evaluations.Cube BBP.Evaluations.Nine Complex
open scoped Real
set_option maxHeartbeats 1600000

def weighted (f : ℂ → ℂ) (x : ℂ) :=
  -52*f x - 108*f (-x) - 56*f (-x^2) +
    16*(f ((1+I)*x^2) + f ((1-I)*x^2)) +
    20*(f (-(1+I)/2*x) + f (-(1-I)/2*x))

def G (k : ℕ) (x : ℂ) := weighted (fun z => log (1-z^k)) x

theorem first_moment {x : ℂ} (hx : x^3 = 1/2) : G 1 x = -logMoment := by
  have h := insideX x hx
  have ha := small_pair hx small_a
  have hb := small_pair hx small_b
  have h₂ : ‖-x^2‖ < 1 := by
    rw [norm_neg,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  have s₁ := ((atom_log (m:=2) (by decide) h).mul_left (-26:ℂ)).sub
    ((atom_log (m:=2) (by decide) (show ‖-x‖ < 1 by simpa using h)).mul_left (54:ℂ))
  have s₂ := s₁.sub ((atom_log (m:=4) (by decide) h₂).mul_left (14:ℂ))
  have s₃ := ((atom_log (m:=1) (by decide) ha.1).add
    (atom_log (m:=1) (by decide) hb.1)).mul_left (16:ℂ)
  have s₄ := ((atom_log (m:=5) (by decide) ha.2).add
    (atom_log (m:=5) (by decide) hb.2)).mul_left (4:ℂ)
  have hs := (s₂.add s₃).add s₄
  have hr := (K_log hx).unique (hs.congr_fun (g:=fun n : ℕ => K x n / (n:ℂ)) (by
    intro n
    unfold K
    ring))
  rw [hr]
  simp only [G,weighted,pow_one]
  push_cast
  ring

theorem real_moment {x : ℂ} (hx : x^3 = 1/2) : (G 1 x).im = 0 := by
  have h (a b : ℝ) (h : 0 ≤ a / b) : log ((a : ℂ)/b) = ↑(Real.log (a/b)) := by
    rw [ofReal_log h,ofReal_div]
  have ha := h 3 4 (by norm_num)
  have hb := h 3 8 (by norm_num)
  push_cast at ha hb
  rw [first_moment hx,logMoment,ha,hb]
  norm_num [mul_im]

theorem exp_moment {x : ℂ} (hx : x^3 = 1/2) : exp (G 1 x) = 2^52 / 3^36 := by
  rw [first_moment hx, logMoment,neg_sub,exp_sub,
    show (20:ℂ) = ((20:ℕ):ℂ) by norm_num, show (56:ℂ) = ((56:ℕ):ℂ) by norm_num,
    exp_natCast_mul,exp_natCast_mul,exp_log (by norm_num : (3:ℂ)/8 ≠ 0),
    exp_log (by norm_num : (3:ℂ)/4 ≠ 0)]
  norm_num

#print axioms first_moment
#print axioms real_moment
#print axioms exp_moment
end BBP.Abel
end
