import CubicAtoms

/-! # The logarithmic moment is constant on the cubic orbit -/
noncomputable section
namespace BBP.Angle
open BBP.Second BBP.Evaluations BBP.Evaluations.Nine Complex
set_option maxHeartbeats 3000000

private theorem small_pair {x a : ℂ} (hx : x^3 = 1/2) (ha : ‖a‖^2 = 2) :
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

private theorem small_a : ‖(1+I:ℂ)‖^2 = 2 := by norm_num [Complex.sq_norm,normSq_apply]
private theorem small_b : ‖(1-I:ℂ)‖^2 = 2 := by norm_num [Complex.sq_norm,normSq_apply]

private theorem log_square {x : ℂ} (hx : ‖x‖ < 1) :
    log (1-x) + log (1+x) = log (1-x^2) := by
  have h := abs_lt.mp ((Complex.abs_re_le_norm x).trans_lt hx)
  rw [BBP.Zero.combine (by simp; linarith) (by simp; linarith)]
  congr 1
  ring

private theorem log_correction {x : ℂ} (hx : x^3 = 1/2) :
    log (1+x^2) =
      (log (1+(1+I)*x^2) + log (1+(1-I)*x^2)) +
      (log (1-(1+I)*x^2) + log (1-(1-I)*x^2)) := by
  have hp := log_square (small_pair hx small_a).1
  have hm := log_square (small_pair hx small_b).1
  have hi := log_square (x:=I*x) (by simpa using insideX x hx)
  have h₁ : ((1+I)*x^2)^2 = I*x := by
    linear_combination 2*I*x*hx + x^4 * Complex.I_sq
  have h₂ : ((1-I)*x^2)^2 = -(I*x) := by
    linear_combination -2*I*x*hx + x^4 * Complex.I_sq
  rw [h₁] at hp
  rw [h₂,sub_neg_eq_add] at hm
  rw [mul_pow,Complex.I_sq,neg_one_mul,sub_neg_eq_add] at hi
  linear_combination -hp-hm-hi

def logMoment : ℂ := 56*log (3/4)-20*log (3/8)

private theorem log_value {x : ℂ} (hx : x^3 = 1/2) :
    52*log (1-x)+108*log (1+x)+56*log (1+x^2) -
      16*(log (1-(1+I)*x^2) + log (1-(1-I)*x^2)) -
      20*(log (1+(1+I)/2*x) + log (1+(1-I)/2*x)) = logMoment := by
  have h : x^3 = (⟨1/2,0⟩:ℂ) := by rw [hx]; apply Complex.ext <;> norm_num
  obtain ⟨h₁,h₂⟩ := BBP.Zero.Cube.log_rows h
  have ha : BBP.Zero.Cube.a = 1+I := by apply Complex.ext <;> norm_num [BBP.Zero.Cube.a]
  have hb : BBP.Zero.Cube.b = 1-I := by apply Complex.ext <;> norm_num [BBP.Zero.Cube.b]
  have hc : BBP.Zero.Cube.c = (1+I)/2 := by apply Complex.ext <;> norm_num [BBP.Zero.Cube.c]
  have hd : BBP.Zero.Cube.d = (1-I)/2 := by apply Complex.ext <;> norm_num [BBP.Zero.Cube.d]
  simp only [BBP.Zero.Cube.P,BBP.Zero.Cube.Q,BBP.Zero.Cube.A,BBP.Zero.Cube.D,ha,hb,hc,hd] at h₁ h₂
  unfold logMoment
  rw [log_correction hx]
  linear_combination 56*h₁ - 20*h₂ - 60*log_square (insideX x hx)

theorem K_dilog {x : ℂ} (hx : x^3 = 1/2) :
    HasSum (fun n : ℕ => K x n / (n:ℂ)^2) (H9 x) := by
  have h := insideX x hx
  have ha := small_pair hx small_a
  have hb := small_pair hx small_b
  have h₂ : ‖-x^2‖ < 1 := by
    rw [norm_neg,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h (by decide)
  have s₁ := ((atom_dilog (m:=2) (by decide) h).mul_left (-26:ℂ)).sub
    ((atom_dilog (m:=2) (by decide) (show ‖-x‖ < 1 by simpa using h)).mul_left (54:ℂ))
  have s₂ := s₁.sub ((atom_dilog (m:=4) (by decide) h₂).mul_left (14:ℂ))
  have s₃ := ((atom_dilog (m:=1) (by decide) ha.1).add
    (atom_dilog (m:=1) (by decide) hb.1)).mul_left (16:ℂ)
  have s₄ := ((atom_dilog (m:=5) (by decide) ha.2).add
    (atom_dilog (m:=5) (by decide) hb.2)).mul_left (4:ℂ)
  have hs := (s₂.add s₃).add s₄
  refine hs.congr_fun ?_
  intro n
  unfold K
  ring

theorem K_log {x : ℂ} (hx : x^3 = 1/2) :
    HasSum (fun n : ℕ => K x n / (n:ℂ)) logMoment := by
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
  rw [← log_value hx]
  convert hs.congr_fun (g:=fun n : ℕ => K x n / (n:ℂ)) ?_ using 1
  · norm_num [neg_div,neg_mul]
    ring
  intro n
  unfold K
  ring

#print axioms K_dilog
#print axioms K_log
end BBP.Angle
end
