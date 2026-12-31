import CubicAttain

/-! # The common angular coefficients at rational offsets -/
noncomputable section
namespace BBP.Angle
open BBP.Transform BBP.Evaluations Real
open BBP.Dimension (u)
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

def t : ℝ := (2:ℝ)^(-1/6:ℝ)
def weight (s j : ℕ) : ℝ := if j%3 = (2*s)%3 then u^s * t^j else 0
def p (j : ℕ) : ℝ := (6 - if 5 ∣ j then 15 else 0) * sin (j*(π/4))
def correction (j : ℕ) : ℚ :=
  if 2 ∣ j then 4 * (([-136,28,-24,28] : List ℚ)[(j/2)%4]?).getD 0 else 0
def d (j : ℕ) : ℝ := (32 + if 5 ∣ j then 200 else 0) * cos (j*(π/4)) + correction j

theorem t_pos : 0 < t := by unfold t; positivity
theorem t6 : t^6 = 1/2 := by
  unfold t
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem lt_one : t < 1 := by
  by_contra! h
  have := one_le_pow₀ h (n:=6)
  linarith [t6]

theorem t3 : t^3 = √2/2 := by
  have ht := t_pos
  have h := t6
  have hs := Real.sqrt_nonneg 2
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hm : (t^3 - √2/2)*(t^3 + √2/2) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (by positivity))

theorem ut : u*t^2 = 1 := by
  unfold t u
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  norm_num

def sn (j : ℕ) : ℚ := (([0,1,1,1,0,-1,-1,-1] : List ℚ)[j%8]?).getD 0
def cn (j : ℕ) : ℚ := (([1,1,0,-1,-1,-1,0,1] : List ℚ)[j%8]?).getD 0
def parity (j : ℕ) := t^(3*(j%2))

theorem trig (j : ℕ) :
    sin (j*(π/4)) = parity j * sn j ∧ cos (j*(π/4)) = parity j * cn j := by
  induction j with
  | zero => norm_num [parity,sn,cn]
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,sin_add,cos_add,ih.1,ih.2,
      Real.sin_pi_div_four,Real.cos_pi_div_four]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have he : (j+1)%8 = (j%8 + 1)%8 := by omega
    have hf : (j+1)%2 = (j%8 + 1)%2 := by omega
    have hg : j%2 = j%8%2 := by omega
    unfold parity sn cn
    rw [he,hf,hg]
    generalize hm : j%8 = m
    have hm' : m < 8 := by omega
    interval_cases m <;> norm_num [t3] <;> nlinarith

def wp (s j : ℕ) : ℚ :=
  if j%3 = (2*s)%3 then (1/2)^((j + 3*(j%2) - 2*s)/6) else 0

theorem wparity {s : ℕ} (hs : s=1 ∨ s=2) (j : ℕ) :
    weight s j * parity j = wp s j := by
  unfold weight parity wp
  split
  · have hn : j+3*(j%2) = 2*s + 6*((j+3*(j%2)-2*s)/6) := by
      rcases hs with rfl|rfl <;> omega
    rw [mul_assoc,← pow_add,hn,pow_add,pow_mul,pow_mul t 6,t6,
      ← mul_assoc,← mul_pow,ut,one_pow,one_mul]
    push_cast
    congr 1
    omega
  · simp

def pRat (s j : ℕ) : ℚ := wp s j * ((6 - if 5 ∣ j then 15 else 0) * sn j)
def dRat (s j : ℕ) : ℚ :=
  wp s j * ((32 + if 5 ∣ j then 200 else 0) * cn j + correction j)

theorem weighted {s : ℕ} (hs : s=1 ∨ s=2) (j : ℕ) :
    weight s j * p j = pRat s j ∧ weight s j * d j = dRat s j := by
  have e : parity j * (correction j:ℝ) = correction j := by
    by_cases h : 2 ∣ j
    · simp [parity,Nat.mod_eq_zero_of_dvd h]
    simp [correction,h]
  unfold p d pRat dRat
  rw [(trig j).1,(trig j).2]
  simp only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,apply_ite Rat.cast,
    Rat.cast_ofNat,Rat.cast_zero,← wparity hs]
  constructor
  · ring
  rw [mul_add,mul_add (weight s j * parity j),mul_assoc (weight s j) (parity j) (correction j:ℝ),e]
  ring

theorem coefficient_table :
    (∀ i : Fin 60, pRat 1 (i.val+1) = A21 (i.val+1) ∧ pRat 2 (i.val+1) = A22 (i.val+1)) ∧
    (∀ i : Fin 120, dRat 1 (i.val+1) = 14/9 * coefD9 (i.val+1) ∧
                    dRat 2 (i.val+1) = 14/9 * coefD10 (i.val+1)) := by
  decide +kernel

#print axioms trig
#print axioms weighted
#print axioms coefficient_table
end BBP.Angle
end
