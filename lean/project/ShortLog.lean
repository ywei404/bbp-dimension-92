import ShortRows

/-! # Exact checks on logarithmic arrays over the field ℚ(√3,i) -/
namespace BBP.SmallKernel
open Real BBP.Transform

set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

structure K where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

def rat (x : ℚ) : K := ⟨x,0,0,0⟩

def plus (x y : K) : K := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def prod (x y : K) : K :=
  ⟨x.a*y.a + 3*x.b*y.b - x.c*y.c - 3*x.d*y.d,
   x.a*y.b+x.b*y.a-x.c*y.d-x.d*y.c,
   x.a*y.c+3*x.b*y.d+x.c*y.a+3*x.d*y.b,
   x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩

def powerK (x : K) : ℕ → K
  | 0 => rat 1
  | n+1 => prod (powerK x n) x

noncomputable def val (x : K) : ℂ :=
  ⟨(x.a:ℝ) + x.b*√3, (x.c:ℝ) + x.d*√3⟩

theorem rat_val (x : ℚ) : val (rat x) = x := by
  apply Complex.ext <;> simp [val,rat]

theorem plus_val (x y : K) : val (plus x y) = val x + val y := by
  apply Complex.ext <;> simp [plus,val] <;> ring

theorem prod_val (x y : K) : val (prod x y) = val x * val y := by
  have h : (√3)^2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [prod,val,Complex.mul_re,Complex.mul_im] <;>
    ring_nf <;> rw [h]

theorem power_val (x : K) (n : ℕ) : val (powerK x n) = val x ^ n := by
  induction n with
  | zero => simp [powerK,rat_val]
  | succ n ih => rw [powerK,prod_val,ih,pow_succ]

structure Atom where
  m : ℕ
  w : K
  z : K

def Atom.coeff (t : Atom) (j : ℕ) : K :=
  if t.m ∣ j then prod (rat t.m) (prod t.w (powerK t.z (j/t.m))) else rat 0

def Atom.fits (N : ℕ) (B : ℚ) (t : Atom) : Bool :=
  decide (0 < t.m ∧ t.m ∣ N ∧ powerK t.z (N/t.m) = rat B⁻¹)

noncomputable def Atom.result (t : Atom) : ℝ :=
  (val t.w * -Complex.log (1-val t.z)).re

def total : List Atom → ℕ → K
  | [],_ => rat 0
  | t::ts,j => plus (t.coeff j) (total ts j)

noncomputable def answer : List Atom → ℝ
  | [] => 0
  | t::ts => t.result + answer ts

theorem atom_value (t : Atom) (j : ℕ) :
    val (t.coeff j) =
      if t.m ∣ j then (t.m : ℂ) * (val t.w * (val t.z)^(j/t.m)) else 0 := by
  unfold Atom.coeff
  split <;> simp only [prod_val,rat_val,power_val,Rat.cast_natCast,Rat.cast_zero]

theorem atom_valid {N : ℕ} {B : ℚ} (_hN : 0 < N) (hB : 1 < |B|)
    {t : Atom} (ht : Atom.fits N B t = true) :
    HasSum (fun j : ℕ => (val (t.coeff j)).re / (j : ℝ)^1) t.result ∧
    ∀ j : ℕ, (val (t.coeff (j+N))).re = (B:ℝ)⁻¹ * (val (t.coeff j)).re := by
  obtain ⟨hm,hd,hp⟩ := of_decide_eq_true ht
  have he := congrArg val hp
  rw [power_val,rat_val,Rat.cast_inv] at he
  have hn : ‖val t.z‖ < 1 := by
    have e : ‖val t.z‖^(N/t.m) < 1 := by
      rw [← norm_pow,he,norm_inv,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hB)
    by_contra! hh
    exact e.not_ge (one_le_pow₀ hh)
  constructor
  · have inj : Function.Injective (fun k : ℕ => t.m*k) :=
      fun i j e => Nat.eq_of_mul_eq_mul_left hm e
    refine (inj.hasSum_iff ?_).mp ?_
    · intro j hj
      have h : ¬t.m ∣ j := by rintro ⟨a,rfl⟩; exact hj ⟨a,rfl⟩
      simp [atom_value, h]
    have a := (Complex.hasSum_taylorSeries_neg_log hn).mul_left (val t.w)
    refine (a.map Complex.reCLM.toLinearMap Complex.reCLM.continuous).congr_fun ?_
    intro k
    have h : (t.m:ℝ) ≠ 0 := by positivity
    change (val (t.coeff (t.m*k))).re / ((t.m*k : ℕ) : ℝ)^1 = (val t.w * (val t.z^k/(k:ℂ))).re
    simp only [atom_value, ite_eq_left (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hm, pow_one, Nat.cast_mul, ← mul_div_assoc, ← Complex.ofReal_natCast,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.div_ofReal_re]
    rw [mul_div_mul_left _ _ h]
  · intro j
    rw [atom_value, atom_value]
    by_cases hj : t.m ∣ j
    · rw [ite_eq_left (dvd_add hj hd), ite_eq_left hj,
        Nat.add_div_of_dvd_right hj, pow_add, he]
      rw [← Complex.ofReal_ratCast, ← Complex.ofReal_inv, ← mul_assoc, ← mul_assoc,
        Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,mul_comm, mul_assoc]
    · have hn' : ¬t.m ∣ j+N := fun e => hj (by simpa using Nat.dvd_sub e hd)
      simp [hn',hj]

theorem total_valid {N : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|)
    {ts : List Atom} (h : ts.all (Atom.fits N B) = true) :
    HasSum (fun j : ℕ => (val (total ts j)).re / (j : ℝ)^1) (answer ts) ∧
    ∀ j : ℕ, (val (total ts (j+N))).re = (B:ℝ)⁻¹ * (val (total ts j)).re := by
  induction ts with
  | nil => simp [total,rat_val,answer,hasSum_zero]
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨a,b⟩ := atom_valid hN hB ht
    obtain ⟨c,d⟩ := ih hs
    constructor
    · refine (a.add c).congr_fun ?_
      intro j
      rw [total,plus_val,Complex.add_re,add_div]
    · intro j
      simp only [total, plus_val,Complex.add_re,b,d,mul_add]

def agrees (A : ℕ → ℚ) (ts : List Atom) (N : ℕ) : Bool :=
  (List.range N).all fun j =>
    let x := total ts (j+1)
    decide (x.a = A (j+1) ∧ x.b = 0)

theorem log_block {N : ℕ} {B : ℚ} {A : ℕ → ℚ} {ts : List Atom}
    (hN : 0 < N) (hB : 1 < |B|) (ht : ts.all (Atom.fits N B) = true)
    (ha : agrees A ts N = true) :
    HasSum (term 1 B N A) (answer ts) := by
  obtain ⟨a,b⟩ := total_valid hN hB ht
  apply BBP.Evaluations.seriesBlock (c := fun j => (val (total ts j)).re) hN (by decide) a b
  intro j hj
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
  have e := of_decide_eq_true (List.all_eq_true.mp ha (j-1) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel lo] at e
  simp [val,e.1,e.2]

#print axioms log_block
end BBP.SmallKernel
