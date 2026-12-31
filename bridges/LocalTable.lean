import I180All

/-! # Proposition 30. Rational orbit traces and the twelve local vectors.

Coefficients are for N times the sum. Each orbit stores its monic polynomial
in descending order (leading one omitted), and one period of power traces.
The checks below use Newton's equations and the order-d recurrence across
the period boundary. All linear combinations use the original short rows.
-/
noncomputable section
namespace BBP.LocalTable
open BBP.Transform BBP.SmallKernel BBP.LogGrid BBP.Bloch Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def c₂ (θ : ℝ) := ∑' n : ℕ, Real.sin (n*θ) / (n:ℝ)^2

private theorem circle (θ : ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    (he : Complex.exp ((θ:ℂ)*Complex.I) = z) : c₂ θ = D z := by
  rw [← unit_value hz]
  unfold c₂
  apply HasSum.tsum_eq
  refine ((closed_sum hz.le).map Complex.imCLM.toLinearMap Complex.imCLM.continuous).congr_fun ?_
  intro n
  change _ = (z^n/(n:ℂ)^2).im
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_im,
    ← he,← Complex.exp_natCast_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.exp_mul_I]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.add_im, Complex.ofReal_im,
    Complex.mul_I_im,Complex.ofReal_re,zero_add]

theorem catalan : G = c₂ (π/2) := by
  symm
  apply circle _ Complex.norm_I
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp

theorem clausen : J = √3 * c₂ (π/3) := by
  unfold J H
  rw [circle _ lam_norm]
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  apply Complex.ext <;> norm_num [lam, Real.cos_pi_div_three, Real.sin_pi_div_three]

structure Orbit where
  p : List ℚ
  t : List ℚ

def moment (c : ℚ) (o : Orbit) (k : ℤ) : ℚ :=
  (o.t[(k % (o.t.length:ℤ)).toNat]?).getD 0 * (c^(o.t.length/2)) ^ (k / (o.t.length:ℤ))

def valid (c : ℚ) (o : Orbit) : Bool :=
  let d := o.p.length
  let L := o.t.length
  decide (0 < d ∧ d ≤ L ∧ L % 2 = 0 ∧ moment c o 0 = d) &&
  (List.range (L+d)).all fun i =>
    let k := i+1
    decide (moment c o k + ((List.range d).map fun r =>
      (o.p[r]?).getD 0 * (if r < i then moment c o ((i-r:ℕ):ℤ)
        else if r = i then (k:ℚ) else 0)).sum = 0)

abbrev LocalRow := List (Orbit × ℤ × ℚ)

def project (c : ℚ) (a : LocalRow) (sign : ℚ) (j : ℕ) : ℚ :=
  (a.map fun ⟨o,k,x⟩ => x * (moment c o (k-j) +
    sign * c^k * moment c o (-k-j)) / 2).sum

abbrev Sum (N : ℕ) (c : ℚ) (A : ℕ → ℚ) (x : ℝ) :=
  HasSum (term 2 (c^(N/2)) N A) x

private theorem transport {N : ℕ} {c : ℚ} {A B : ℕ → ℚ} {x : ℝ}
    (he : (List.range N).all (fun i => decide (A (i+1) = B (i+1))) = true)
    (h : Sum N c B x) : Sum N c A x := by
  apply h.congr_fun
  intro n
  unfold term
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
  have hh := of_decide_eq_true (List.all_eq_true.mp he (j-1) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel lo] at hh
  rw [hh]

private theorem liftRow {N L k : ℕ} {c D : ℚ} {A : ℕ → ℚ} {x : ℝ}
    (h : HasSum (term 2 D L A) x) (hL : 0 < L) (hk : 0 < k)
    (he : N = k*L) (hb : c^(N/2) = D^k) : Sum N c (pack D L A) x := by
  unfold Sum
  rw [hb,he,funext (pack_term 2 D hL A k)]
  exact group_hasSum hk h

private theorem combine {N : ℕ} {c : ℚ} {A B : ℕ → ℚ} {x y : ℝ}
    (h : Sum N c A x) (g : Sum N c B y) : Sum N c (fun j => A j + B j) (x+y) := by
  apply (h.add g).congr_fun
  intro n
  simp [term,add_div,Finset.sum_add_distrib,mul_add]

private theorem times (q : ℚ) {N : ℕ} {c : ℚ} {A : ℕ → ℚ} {x : ℝ}
    (h : Sum N c A x) : Sum N c (fun j => q*A j) ((q:ℝ)*x) := by
  apply (h.mul_left (q:ℝ)).congr_fun
  intro n
  simp only [term,Rat.cast_mul,mul_div_assoc,← Finset.mul_sum]
  ring

private theorem blank (N : ℕ) (c : ℚ) : Sum N c (fun _ => 0) 0 := by
  apply (hasSum_zero (α:=ℝ) (β:=ℕ)).congr_fun
  intro n
  simp [term]

def o2_1 : Orbit := ⟨[0,-2],[2,0]⟩

def o2_2 : Orbit := ⟨[0,2],[2,0,-4,0]⟩

def o2_3 : Orbit := ⟨[-2,2],[2,2,0,-4,-8,-8,0,16]⟩

def o2_4 : Orbit := ⟨[2,2],[2,-2,0,4,-8,8,0,-16]⟩

def o2_5 : Orbit := ⟨[0,-2,0,4],[4,0,4,0,-8,0,-32,0,-32,0,64,0]⟩

def o2_6 : Orbit := ⟨[-2,2,-4,4],[4,2,0,8,8,-8,0,16,-32,-64,0,-64,-256,-128,0,-512,-512,512,0,-1024,2048,4096,0,4096]⟩

def o2_7 : Orbit := ⟨[-2,2,0,-4,0,8,-16,16],[8,2,0,-4,8,32,0,16,-32,32,0,-64,128,-128,0,-1024,-512,512,0,-1024,-8192,-2048,0,4096,-8192,-32768,0,-16384,32768,-32768,0,65536,-131072,131072,0,1048576,524288,-524288,0,1048576]⟩

theorem traces_2 : [o2_1,o2_2,o2_3,o2_4,o2_5,o2_6,o2_7].all (valid (2)) = true := by decide +kernel

private theorem use_z8 : Sum 120 (2) (pack (16) 8 z8) (1/32 * π^2) :=
  liftRow (k:=15) BBP.Seven.z8_sum (by decide) (by decide) (by decide) (by norm_num)

private theorem use_zr : Sum 120 (2) (pack (-1024) 20 zr) (3/80 * π^2) :=
  liftRow (k:=6) BBP.Seven.zr_sum (by decide) (by decide) (by decide) (by norm_num)

private theorem use_zi : Sum 120 (2) (pack (-1024) 20 zi) (-(1/5)*G) :=
  liftRow (k:=6) (by have h := odd_zi; rw [si_value] at h; exact h) (by decide) (by decide) (by decide) (by norm_num)

private theorem use_extra1 : Sum 120 (2) (pack (4096) 24 extra1) (1/72 * π^2) :=
  liftRow (k:=5) BBP.Seven.extra1_sum (by decide) (by decide) (by decide) (by norm_num)

private theorem use_extra2 : Sum 120 (2) (pack (4096) 24 extra2) (1/36 * π^2) :=
  liftRow (k:=5) BBP.Seven.extra2_sum (by decide) (by decide) (by decide) (by norm_num)

private theorem use_extra3 : Sum 120 (2) (pack (4096) 24 extra3) (1/3*G) :=
  liftRow (k:=5) (by have h := odd_extra3; rw [ss3_value] at h; exact h) (by decide) (by decide) (by decide) (by norm_num)

private theorem use_extra4 : Sum 120 (2) (pack (4096) 24 extra4) (-(5/12)*J) :=
  liftRow (k:=5) (by have h := odd_extra4; rw [ss4_value] at h; exact h) (by decide) (by decide) (by decide) (by norm_num)

def row2_1 : LocalRow := [(o2_1,0,-1), (o2_3,0,1)]

theorem row2_1_even : Sum 120 (2) (project (2) row2_1 1) ((1/16) * π^2) := by
  have h := (times (2) use_z8)
  convert transport (A:=project (2) row2_1 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row2_1_odd : Sum 120 (2) (project (2) row2_1 (-1)) (0) := by
  have h := (blank 120 (2))
  convert transport (A:=project (2) row2_1 (-1)) (by decide +kernel) h using 1

def row2_2 : LocalRow := [(o2_1,0,-1), (o2_2,0,-1), (o2_5,0,1)]

theorem row2_2_even : Sum 120 (2) (project (2) row2_2 1) ((1/72) * π^2) := by
  have h := (times (1) use_extra1)
  convert transport (A:=project (2) row2_2 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row2_2_odd : Sum 120 (2) (project (2) row2_2 (-1)) (0) := by
  have h := (blank 120 (2))
  convert transport (A:=project (2) row2_2 (-1)) (by decide +kernel) h using 1

def row2_3 : LocalRow := [(o2_1,0,-2), (o2_6,0,1)]

theorem row2_3_even : Sum 120 (2) (project (2) row2_3 1) ((1/18) * π^2) := by
  have h := (times (2) use_extra2)
  convert transport (A:=project (2) row2_3 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row2_3_odd : Sum 120 (2) (project (2) row2_3 (-1)) (0) := by
  have h := (blank 120 (2))
  convert transport (A:=project (2) row2_3 (-1)) (by decide +kernel) h using 1

def row2_4 : LocalRow := [(o2_2,0,-2), (o2_5,2,2), (o2_6,1,-2), (o2_6,2,1)]

theorem row2_4_even : Sum 120 (2) (project (2) row2_4 1) ((-1/36) * π^2) := by
  have h := (combine (times (2) use_extra1) (times (-2) use_extra2))
  convert transport (A:=project (2) row2_4 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row2_4_odd : Sum 120 (2) (project (2) row2_4 (-1)) ((-4/3) * G + (-5/6) * J) := by
  have h := (combine (times (-4) use_extra3) (times (2) use_extra4))
  convert transport (A:=project (2) row2_4 (-1)) (by decide +kernel) h using 1
  push_cast
  ring

def row2_5 : LocalRow := [(o2_1,0,-4), (o2_6,3,1)]

theorem row2_5_even : Sum 120 (2) (project (2) row2_5 1) ((1/9) * π^2) := by
  have h := (times (4) use_extra2)
  convert transport (A:=project (2) row2_5 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row2_5_odd : Sum 120 (2) (project (2) row2_5 (-1)) ((-4/3) * G) := by
  have h := (times (-4) use_extra3)
  convert transport (A:=project (2) row2_5 (-1)) (by decide +kernel) h using 1
  push_cast
  ring

def row2_6 : LocalRow := [(o2_1,0,-3), (o2_4,0,-1), (o2_7,0,1)]

theorem row2_6_even : Sum 120 (2) (project (2) row2_6 1) ((9/80) * π^2) := by
  have h := (combine (times (6) use_z8) (times (-2) use_zr))
  convert transport (A:=project (2) row2_6 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row2_6_odd : Sum 120 (2) (project (2) row2_6 (-1)) (0) := by
  have h := (blank 120 (2))
  convert transport (A:=project (2) row2_6 (-1)) (by decide +kernel) h using 1

def row2_7 : LocalRow := [(o2_1,0,-8), (o2_3,1,-4), (o2_4,1,4), (o2_7,5,1)]

theorem row2_7_even : Sum 120 (2) (project (2) row2_7 1) ((1/5) * π^2) := by
  have h := (combine (times (16) use_z8) (times (-8) use_zr))
  convert transport (A:=project (2) row2_7 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row2_7_odd : Sum 120 (2) (project (2) row2_7 (-1)) ((8/5) * G) := by
  have h := (times (-8) use_zi)
  convert transport (A:=project (2) row2_7 (-1)) (by decide +kernel) h using 1
  push_cast
  ring

def o3_1 : Orbit := ⟨[0,-3],[2,0]⟩

def o3_2 : Orbit := ⟨[0,3],[2,0,-6,0]⟩

def o3_3 : Orbit := ⟨[-3,3],[2,3,3,0,-9,-27,-54,-81,-81,0,243,729]⟩

theorem traces_3 : [o3_1,o3_2,o3_3].all (valid (3)) = true := by decide +kernel

private theorem use_d3 : Sum 24 (3) (pack (729) 12 BBP.Evaluations.coefD3) (π^2) :=
  liftRow (k:=2) BBP.Evaluations.d3_sum (by decide) (by decide) (by decide) (by norm_num)

private theorem use_t3 : Sum 24 (3) (pack (3^12) 24 t3) (1/6*J) :=
  liftRow (k:=1) (by have h := odd_t3; rw [odd3_value] at h; exact h) (by decide) (by decide) (by decide) (by norm_num)

def row3_1 : LocalRow := [(o3_1,0,2), (o3_2,0,-1), (o3_3,0,-1)]

theorem row3_1_even : Sum 24 (3) (project (3) row3_1 1) ((-1/18) * π^2) := by
  have h := (times (-1/18) use_d3)
  convert transport (A:=project (3) row3_1 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row3_1_odd : Sum 24 (3) (project (3) row3_1 (-1)) (0) := by
  have h := (blank 24 (3))
  convert transport (A:=project (3) row3_1 (-1)) (by decide +kernel) h using 1

def row3_2 : LocalRow := [(o3_2,1,1), (o3_3,0,3), (o3_3,1,-2)]

theorem row3_2_even : Sum 24 (3) (project (3) row3_2 1) (0) := by
  have h := (blank 24 (3))
  convert transport (A:=project (3) row3_2 1) (by decide +kernel) h using 1

theorem row3_2_odd : Sum 24 (3) (project (3) row3_2 (-1)) ((1/3) * J) := by
  have h := (times (2) use_t3)
  convert transport (A:=project (3) row3_2 (-1)) (by decide +kernel) h using 1
  push_cast
  ring

def o32_1 : Orbit := ⟨[0,-3/2],[2,0]⟩

def o32_2 : Orbit := ⟨[-3,9/2,-9/2,9/4],[4,3,0,0,9/2,27/4,0,-81/8,-81/8,0,0,-729/32,-729/16,-2187/64,0,0,-6561/128,-19683/256,0,59049/512,59049/512,0,0,531441/2048]⟩

theorem traces_32 : [o32_1,o32_2].all (valid (3/2)) = true := by decide +kernel

private theorem use_d5 : Sum 24 (3/2) (pack (531441/4096) 24 BBP.Evaluations.coefD5) (π^2) :=
  liftRow (k:=1) BBP.Evaluations.d5_sum (by decide) (by decide) (by decide) (by norm_num)

private theorem use_t32 : Sum 24 (3/2) (pack ((3/2)^12) 24 t32) (-(5/12)*J) :=
  liftRow (k:=1) (by have h := odd_t32; rw [odd32_value] at h; exact h) (by decide) (by decide) (by decide) (by norm_num)

def row32_1 : LocalRow := [(o32_1,0,-2), (o32_2,0,1)]

theorem row32_1_even : Sum 24 (3/2) (project (3/2) row32_1 1) ((1/8) * π^2) := by
  have h := (times (1/8) use_d5)
  convert transport (A:=project (3/2) row32_1 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row32_1_odd : Sum 24 (3/2) (project (3/2) row32_1 (-1)) (0) := by
  have h := (blank 24 (3/2))
  convert transport (A:=project (3/2) row32_1 (-1)) (by decide +kernel) h using 1

def row32_2 : LocalRow := [(o32_2,2,1), (o32_2,-2,-9/4), (o32_2,1,-1), (o32_2,-1,3/2)]

theorem row32_2_even : Sum 24 (3/2) (project (3/2) row32_2 1) (0) := by
  have h := (blank 24 (3/2))
  convert transport (A:=project (3/2) row32_2 1) (by decide +kernel) h using 1

theorem row32_2_odd : Sum 24 (3/2) (project (3/2) row32_2 (-1)) ((-5/12) * J) := by
  have h := (times (1) use_t32)
  convert transport (A:=project (3/2) row32_2 (-1)) (by decide +kernel) h using 1
  push_cast
  ring

def o43_1 : Orbit := ⟨[0,-4/3],[2,0]⟩

def o43_2 : Orbit := ⟨[-2,4/3],[2,2,4/3,0,-16/9,-32/9,-128/27,-128/27,-256/81,0,1024/243,2048/243]⟩

theorem traces_43 : [o43_1,o43_2].all (valid (4/3)) = true := by decide +kernel

private theorem use_d4 : Sum 12 (4/3) (pack (4096/729) 12 BBP.Evaluations.coefD4) (π^2) :=
  liftRow (k:=1) BBP.Evaluations.d4_sum (by decide) (by decide) (by decide) (by norm_num)

def row43_1 : LocalRow := [(o43_1,0,-1), (o43_2,0,1)]

theorem row43_1_even : Sum 12 (4/3) (project (4/3) row43_1 1) ((1/9) * π^2) := by
  have h := (times (1/9) use_d4)
  convert transport (A:=project (4/3) row43_1 1) (by decide +kernel) h using 1
  push_cast
  ring

theorem row43_1_odd : Sum 12 (4/3) (project (4/3) row43_1 (-1)) (0) := by
  have h := (blank 12 (4/3))
  convert transport (A:=project (4/3) row43_1 (-1)) (by decide +kernel) h using 1

open Finset
open scoped ComplexConjugate

def horner : List ℚ → ℂ → ℂ
  | [], _ => 0
  | x::xs, z => (x:ℂ) + z * horner xs z

def orbitTest (o : Orbit) (x : ℂ) := horner (1::o.p) x

/-- The inverse roots are selected algebraically by the reciprocal factor. -/
def Selects (c : ℚ) (o : Orbit) : Prop :=
  ∀ x : ℂ, (c:ℂ)^(o.t.length/2) * x^o.t.length = 1 →
    horner o.t x = if orbitTest o x = 0 then (o.t.length:ℂ) else 0

private theorem eval_horner (t : List ℚ) (x : ℂ) :
    horner t x = ∑ n ∈ range t.length, ((t[n]?).getD 0:ℚ) * x^n := by
  induction t with
  | nil => simp [horner]
  | cons a t ih =>
    rw [horner,ih,List.length_cons,sum_range_succ',mul_sum]
    simp [pow_succ,mul_comm,mul_assoc,add_comm]

def omegaL (o : Orbit) : ℂ := Complex.exp (2*Real.pi*Complex.I/(o.t.length:ℂ))
def radius (c : ℚ) : ℂ := (Real.sqrt (c:ℝ):ℂ)
def beta (c : ℚ) (o : Orbit) (j : ℕ) := radius c * (omegaL o)^j

structure Good (c : ℚ) (N : ℕ) (o : Orbit) : Prop where
  pos : 0 < o.t.length
  even : Even o.t.length
  dvd : o.t.length ∣ N
  sel : Selects c o
  factor : ∀ x : ℂ, orbitTest o x = 0 → (c:ℂ)^(o.t.length/2) * x^o.t.length = 1

variable {N : ℕ} {o : Orbit} {c : ℚ}

private theorem primitive (ho : Good c N o) :
    IsPrimitiveRoot (omegaL o) o.t.length :=
  Complex.isPrimitiveRoot_exp _ ho.pos.ne'

private theorem radius_sq (hc : 1 < c) : radius c ^ 2 = (c:ℂ) := by
  have h : 1 < (c:ℝ) := by exact_mod_cast hc
  rw [radius,← Complex.ofReal_pow,Real.sq_sqrt (by linarith),Complex.ofReal_ratCast]

private theorem root_pow (ho : Good c N o) (hc : 1 < c) (j : ℕ) :
    beta c o j ^ o.t.length = (c:ℂ)^(o.t.length/2) := by
  rw [beta,mul_pow,← pow_mul,Nat.mul_comm j _,pow_mul,(primitive ho).pow_eq_one,one_pow,mul_one,
    ← radius_sq hc,← pow_mul,Nat.mul_div_cancel' ho.even.two_dvd]

private theorem root_norm (ho : Good c N o) (hc : 1 < c) (j : ℕ) :
    ‖beta c o j‖^2 = (c:ℝ) := by
  have h : 1 < (c:ℝ) := by exact_mod_cast hc
  have hn : ‖omegaL o‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) ho.pos.ne').mp
    rw [← norm_pow,(primitive ho).pow_eq_one,norm_one]
  rw [beta,norm_mul,norm_pow,hn,one_pow,mul_one,radius,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by linarith)]

private theorem root_big (ho : Good c N o) (hc : 1 < c) (j : ℕ) :
    1 < ‖beta c o j‖ := by
  have h : 1 < (c:ℝ) := by exact_mod_cast hc
  nlinarith [root_norm ho hc j,norm_nonneg (beta c o j)]

private theorem root_ne (ho : Good c N o) (hc : 1 < c) (j : ℕ) :
    beta c o j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (root_big ho hc j))

def indicator (c : ℚ) (o : Orbit) (j : ℕ) : ℂ :=
  if orbitTest o (beta c o j)⁻¹ = 0 then 1 else 0

private theorem fourier_indicator (ho : Good c N o) (hc : 1 < c) (j : ℕ) :
    ∑ n ∈ range o.t.length, ((o.t[n]?).getD 0 : ℚ) * ((beta c o j)⁻¹)^n =
      (o.t.length:ℂ)*indicator c o j := by
  rw [← eval_horner,ho.sel]
  · unfold indicator
    split <;> simp
  · rw [← root_pow ho hc j, inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (root_ne ho hc j))]

private theorem initial_moment (ho : Good c N o) (hc : 1 < c) {m : ℕ}
    (hm : m < o.t.length) :
    ∑ j ∈ range o.t.length, indicator c o j * (beta c o j)^m =
      (((o.t[m]?).getD 0:ℚ):ℂ) := by
  have hr : radius c ≠ 0 := (mul_ne_zero_iff.mp (root_ne ho hc 0)).1
  have hz := primitive ho
  have hω := hz.ne_zero ho.pos.ne'
  have aux (n j : ℕ) :
      ((beta c o j)⁻¹)^n * (beta c o j)^m =
      (radius c ^ m / radius c ^ n) * (omegaL o ^ m / omegaL o ^ n)^j := by
    simp only [beta,inv_pow,mul_pow,div_eq_mul_inv,
      ← pow_mul, Nat.mul_comm j n, Nat.mul_comm j m]
    ring
  apply mul_left_cancel₀ (show (o.t.length:ℂ) ≠ 0 by exact_mod_cast ho.pos.ne')
  rw [mul_sum]
  simp only [← mul_assoc,← fourier_indicator ho hc,sum_mul]
  simp only [mul_assoc,aux]
  rw [sum_comm]
  simp only [← mul_sum,BBP.Analytic.orthogonality ho.pos hz,Nat.mod_eq_of_lt hm]
  rw [sum_eq_single_of_mem m (mem_range.mpr hm)]
  · rw [Nat.mod_eq_of_lt hm,ite_eq_left rfl,div_self (pow_ne_zero _ hr)]
    ring
  · intro i hi him
    simp [Nat.mod_eq_of_lt (mem_range.mp hi),Ne.symm him]

theorem trace_identity (ho : Good c N o) (hc : 1 < c) (k : ℤ) :
    ∑ j ∈ range o.t.length, indicator c o j * beta c o j ^ k =
      (moment c o k:ℂ) := by
  let L := (o.t.length:ℤ)
  let m := (k%L).toNat
  have hL : 0 < L := by unfold L; exact_mod_cast ho.pos
  have hm : m < o.t.length := by
    have he := Int.emod_lt_of_pos k hL
    unfold m L at *
    omega
  have hk : (m:ℤ) + L * (k/L) = k := by
    rw [show (m:ℤ) = k%L from Int.toNat_of_nonneg (Int.emod_nonneg k hL.ne')]
    exact Int.emod_add_mul_ediv k L
  have he (j : ℕ) : beta c o j ^ k =
      beta c o j ^ m * ((c:ℂ)^(o.t.length/2)) ^ (k/L) := by
    conv_lhs => rw [← hk,zpow_add₀ (root_ne ho hc j),zpow_natCast,zpow_mul]
    unfold L
    rw [zpow_natCast,root_pow ho hc]
  simp only [he,← mul_assoc,← sum_mul,initial_moment ho hc hm]
  simp only [moment,Rat.cast_mul,Rat.cast_zpow,Rat.cast_pow,m,L]

private theorem norm_conj (ho : Good c N o) (hc : 1 < c) (j : ℕ) (k : ℤ) :
    conj (beta c o j ^ k) = (c:ℂ)^k * beta c o j ^ (-k) := by
  have e : conj (beta c o j) = (c:ℂ) * (beta c o j)⁻¹ := by
    rw [← div_eq_mul_inv, eq_div_iff (root_ne ho hc j),mul_comm,Complex.mul_conj,
      ← Complex.sq_norm,root_norm ho hc,Complex.ofReal_ratCast]
  rw [map_zpow₀,e,mul_zpow,inv_zpow,zpow_neg]

/-- The signs 1 and -1 take Re(A) and i Im(A), respectively. -/
def projectedPower (sign : ℚ) (b : ℂ) (k : ℤ) (x : ℚ) :=
  (x:ℂ) * (b^k + (sign:ℂ)*conj (b^k)) / 2

abbrev Piece := Orbit × ℤ × ℚ

def partCoeff (c sign : ℚ) (w : Piece) (j : ℕ) : ℚ :=
  w.2.2 * (moment c w.1 (w.2.1-j) +
    sign * c^w.2.1 * moment c w.1 (-w.2.1-j)) / 2

def partValue (c sign : ℚ) (w : Piece) : ℂ :=
  ∑ j ∈ range w.1.t.length, indicator c w.1 j *
    projectedPower sign (beta c w.1 j) w.2.1 w.2.2 * BBP.Evaluations.li2 (beta c w.1 j)⁻¹

def localValue (c : ℚ) (v : LocalRow) (sign : ℚ) : ℂ :=
  (v.map (partValue c sign)).sum

private theorem coeff_eq {w : Piece} (ho : Good c N w.1) (hc : 1 < c) (s : ℚ) (n : ℕ) :
    (partCoeff c s w n:ℂ) = ∑ j ∈ range w.1.t.length,
      indicator c w.1 j * projectedPower s (beta c w.1 j) w.2.1 w.2.2 * ((beta c w.1 j)⁻¹)^n := by
  unfold partCoeff
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_zpow,
    Rat.cast_ofNat,← trace_identity ho hc,← trace_identity ho hc,
    mul_sum,← sum_add_distrib,mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [projectedPower,norm_conj ho hc,zpow_sub₀ (root_ne ho hc j),zpow_sub₀ (root_ne ho hc j),
    zpow_natCast,inv_pow]
  ring

private theorem part_sum {w : Piece} (ho : Good c N w.1) (hc : 1 < c) (s : ℚ) :
    HasSum (fun n : ℕ => (partCoeff c s w n:ℂ) / (n:ℂ)^2) (partValue c s w) := by
  let f (j n : ℕ) := indicator c w.1 j * projectedPower s (beta c w.1 j) w.2.1 w.2.2 *
      (((beta c w.1 j)⁻¹)^n / (n:ℂ)^2)
  have h (j : ℕ) : ‖(beta c w.1 j)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (root_big ho hc j)
  refine (hasSum_sum (s:=range w.1.t.length) (f:=f)
    (fun j _ => (BBP.Evaluations.li2_sum (h j)).mul_left
    (indicator c w.1 j * projectedPower s (beta c w.1 j) w.2.1 w.2.2))).congr_fun ?_
  intro n
  rw [coeff_eq ho hc,Finset.sum_div]
  simp only [f,mul_div_assoc]

private theorem part_period {w : Piece} (ho : Good c N w.1) (hc : 1 < c) (s : ℚ) (n : ℕ) :
    partCoeff c s w (n+N) = (c^(N/2))⁻¹ * partCoeff c s w n := by
  apply Rat.cast_injective (α:=ℂ)
  rw [Rat.cast_mul,Rat.cast_inv,Rat.cast_pow,coeff_eq ho hc,coeff_eq ho hc,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  have hpow : beta c w.1 j ^ N = (c:ℂ)^(N/2) := by
    obtain ⟨m,hm⟩ := ho.dvd
    rw [hm,pow_mul,root_pow ho hc,← pow_mul]
    congr 1
    have hL := Nat.mul_div_cancel' ho.even.two_dvd
    conv_rhs => lhs; lhs; rw [← hL]
    rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  rw [pow_add,inv_pow _ N,hpow]
  ring

theorem local_expansion {v : LocalRow} (hc : 1 < c) (h : ∀ w ∈ v, Good c N w.1)
    (s : ℚ) :
    HasSum (fun n : ℕ => (project c v s n:ℂ)/(n:ℂ)^2) (localValue c v s) ∧
    ∀ n, project c v s (n+N) = (c^(N/2))⁻¹ * project c v s n := by
  induction v with
  | nil =>
    constructor
    · simp [project,localValue,hasSum_zero]
    · simp [project]
  | cons w v ih =>
    have hw := h w List.mem_cons_self
    obtain ⟨hs,hp⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have eq (n : ℕ) : project c (w::v) s n = partCoeff c s w n + project c v s n := by
      rcases w with ⟨o,k,x⟩
      simp [project,partCoeff]
    constructor
    · change HasSum _ (partValue c s w + localValue c v s)
      refine ((part_sum hw hc s).add hs).congr_fun ?_
      intro n
      rw [eq,Rat.cast_add,add_div]
    · intro n
      rw [eq,eq,part_period hw hc,hp,mul_add]

theorem analytic {v : LocalRow} {s : ℚ} {x : ℝ} (hn : 0 < N) (hc : 1 < c)
    (h : ∀ w ∈ v, Good c N w.1) (he : Sum N c (project c v s) x) :
    localValue c v s = (x:ℂ) := by
  obtain ⟨hs,hp⟩ := local_expansion hc h s
  have hr : HasSum (fun n : ℕ => (project c v s n:ℝ)/(n:ℝ)^2) (localValue c v s).re := by
    refine (hs.map Complex.reCLM.toLinearMap Complex.reCLM.continuous).congr_fun ?_
    intro n
    change _ = ((project c v s n:ℂ)/(n:ℂ)^2).re
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re,
      ← Complex.ofReal_ratCast,Complex.ofReal_re]
  have hx := BBP.Evaluations.seriesBlock (B:=c^(N/2)) (A:=project c v s)
    (c:=fun j => (project c v s j:ℝ)) hn (by decide : 0 < 2) hr
    (fun j => by rw [hp,Rat.cast_mul,Rat.cast_inv]) (fun _ _ => rfl)
  have heq := hx.unique he
  rw [← heq]
  apply hs.unique
  rw [← Complex.hasSum_ofReal] at hr
  refine hr.congr_fun ?_
  intro n
  simp

/-- Every inverse root selects exactly one grid position, and no others contribute. -/
theorem enumerates (ho : Good c N o) (hc : 1 < c) (b : ℂ) :
    orbitTest o b⁻¹ = 0 ↔
    ∃! j : Fin o.t.length, beta c o j = b ∧ indicator c o j = 1 := by
  have hr : radius c ≠ 0 := (mul_ne_zero_iff.mp (root_ne ho hc 0)).1
  have hi : Function.Injective (fun j : Fin o.t.length => beta c o j) := by
    intro i j h
    exact Fin.ext ((primitive ho).pow_inj i.isLt j.isLt (mul_left_cancel₀ hr h))
  constructor
  · intro h
    have hb := ho.factor b⁻¹ h
    rw [inv_pow,← div_eq_mul_inv] at hb
    have hb0 : b ≠ 0 := by
      intro e
      rw [e,zero_pow ho.pos.ne',div_zero] at hb
      exact zero_ne_one hb
    rw [div_eq_one_iff_eq (pow_ne_zero _ hb0)] at hb
    have hpow := root_pow ho hc 0
    simp only [beta,pow_zero,mul_one] at hpow
    have hg : (b/radius c)^o.t.length = 1 := by
      rw [div_pow,hpow,hb,div_self (pow_ne_zero _ hb0)]
    let _ : NeZero o.t.length := ⟨ho.pos.ne'⟩
    obtain ⟨j,hj,he⟩ := (primitive ho).eq_pow_of_pow_eq_one hg
    have he' : beta c o j = b := by rw [beta,he]; field_simp
    refine ⟨⟨j,hj⟩,⟨he',?_⟩, fun i h' => hi (h'.1.trans he'.symm)⟩
    change indicator c o j = 1
    rw [indicator,he',ite_eq_left h]
  · rintro ⟨j,⟨rfl,h⟩,_⟩
    by_contra he
    simp [indicator,he] at h

theorem even_projection (b : ℂ) (k : ℤ) (x : ℚ) :
    projectedPower 1 b k x = (((x:ℂ)*b^k).re:ℂ) := by
  unfold projectedPower
  generalize b^k = y
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]; ring

theorem odd_projection (b : ℂ) (k : ℤ) (x : ℚ) :
    projectedPower (-1) b k x = Complex.I * (((x:ℂ)*b^k).im:ℂ) := by
  unfold projectedPower
  generalize b^k = y
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im]; ring

theorem good_o2_1 : Good (2) 120 o2_1 := by
  refine ⟨by decide,⟨1,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o2_1.t x * orbitTest o2_1 x =
        (1 - ((2:ℚ):ℂ)^(o2_1.t.length/2) * x^o2_1.t.length) *
        horner [2,0] x := by
      norm_num [o2_1,orbitTest,horner]
      ring
    have diff : horner o2_1.t x - (o2_1.t.length:ℂ) =
        orbitTest o2_1 x * horner [] x := by
      norm_num [o2_1,orbitTest,horner]
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o2_1 x * horner [1] x =
        1 - ((2:ℚ):ℂ)^(o2_1.t.length/2) * x^o2_1.t.length := by
      norm_num [o2_1,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o2_2 : Good (2) 120 o2_2 := by
  refine ⟨by decide,⟨2,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o2_2.t x * orbitTest o2_2 x =
        (1 - ((2:ℚ):ℂ)^(o2_2.t.length/2) * x^o2_2.t.length) *
        horner [2,0] x := by
      norm_num [o2_2,orbitTest,horner]
      ring
    have diff : horner o2_2.t x - (o2_2.t.length:ℂ) =
        orbitTest o2_2 x * horner [-2,0] x := by
      norm_num [o2_2,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o2_2 x * horner [1,0,-2] x =
        1 - ((2:ℚ):ℂ)^(o2_2.t.length/2) * x^o2_2.t.length := by
      norm_num [o2_2,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o2_3 : Good (2) 120 o2_3 := by
  refine ⟨by decide,⟨4,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o2_3.t x * orbitTest o2_3 x =
        (1 - ((2:ℚ):ℂ)^(o2_3.t.length/2) * x^o2_3.t.length) *
        horner [2,-2] x := by
      norm_num [o2_3,orbitTest,horner]
      ring
    have diff : horner o2_3.t x - (o2_3.t.length:ℂ) =
        orbitTest o2_3 x * horner [-6,-10,-8,0,8,8] x := by
      norm_num [o2_3,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o2_3 x * horner [1,2,2,0,-4,-8,-8] x =
        1 - ((2:ℚ):ℂ)^(o2_3.t.length/2) * x^o2_3.t.length := by
      norm_num [o2_3,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o2_4 : Good (2) 120 o2_4 := by
  refine ⟨by decide,⟨4,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o2_4.t x * orbitTest o2_4 x =
        (1 - ((2:ℚ):ℂ)^(o2_4.t.length/2) * x^o2_4.t.length) *
        horner [2,2] x := by
      norm_num [o2_4,orbitTest,horner]
      ring
    have diff : horner o2_4.t x - (o2_4.t.length:ℂ) =
        orbitTest o2_4 x * horner [-6,10,-8,0,8,-8] x := by
      norm_num [o2_4,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o2_4 x * horner [1,-2,2,0,-4,8,-8] x =
        1 - ((2:ℚ):ℂ)^(o2_4.t.length/2) * x^o2_4.t.length := by
      norm_num [o2_4,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o2_5 : Good (2) 120 o2_5 := by
  refine ⟨by decide,⟨6,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o2_5.t x * orbitTest o2_5 x =
        (1 - ((2:ℚ):ℂ)^(o2_5.t.length/2) * x^o2_5.t.length) *
        horner [4,0,-4,0] x := by
      norm_num [o2_5,orbitTest,horner]
      ring
    have diff : horner o2_5.t x - (o2_5.t.length:ℂ) =
        orbitTest o2_5 x * horner [-8,0,-12,0,0,0,16,0] x := by
      norm_num [o2_5,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o2_5 x * horner [1,0,2,0,0,0,-8,0,-16] x =
        1 - ((2:ℚ):ℂ)^(o2_5.t.length/2) * x^o2_5.t.length := by
      norm_num [o2_5,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o2_6 : Good (2) 120 o2_6 := by
  refine ⟨by decide,⟨12,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o2_6.t x * orbitTest o2_6 x =
        (1 - ((2:ℚ):ℂ)^(o2_6.t.length/2) * x^o2_6.t.length) *
        horner [4,-6,4,-4] x := by
      norm_num [o2_6,orbitTest,horner]
      ring
    have diff : horner o2_6.t x - (o2_6.t.length:ℂ) =
        orbitTest o2_6 x * horner [-20,-38,-36,-68,-128,-120,-112,-208,-192,0,0,0,512,896,768,1280,2048,1536,1024,1024] x := by
      norm_num [o2_6,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o2_6 x * horner [1,2,2,4,8,8,8,16,16,0,0,0,-64,-128,-128,-256,-512,-512,-512,-1024,-1024] x =
        1 - ((2:ℚ):ℂ)^(o2_6.t.length/2) * x^o2_6.t.length := by
      norm_num [o2_6,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o2_7 : Good (2) 120 o2_7 := by
  refine ⟨by decide,⟨20,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o2_7.t x * orbitTest o2_7 x =
        (1 - ((2:ℚ):ℂ)^(o2_7.t.length/2) * x^o2_7.t.length) *
        horner [8,-14,12,0,-16,0,16,-16] x := by
      norm_num [o2_7,orbitTest,horner]
      ring
    have diff : horner o2_7.t x - (o2_7.t.length:ℂ) =
        orbitTest o2_7 x * horner [-32,-62,-60,0,0,-216,-416,-400,0,0,-704,-1344,-1280,0,0,0,0,0,0,0,12288,22528,20480,0,0,57344,98304,81920,0,0,65536,65536] x := by
      norm_num [o2_7,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o2_7 x * horner [1,2,2,0,0,8,16,16,0,0,32,64,64,0,0,0,0,0,0,0,-1024,-2048,-2048,0,0,-8192,-16384,-16384,0,0,-32768,-65536,-65536] x =
        1 - ((2:ℚ):ℂ)^(o2_7.t.length/2) * x^o2_7.t.length := by
      norm_num [o2_7,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o3_1 : Good (3) 24 o3_1 := by
  refine ⟨by decide,⟨1,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o3_1.t x * orbitTest o3_1 x =
        (1 - ((3:ℚ):ℂ)^(o3_1.t.length/2) * x^o3_1.t.length) *
        horner [2,0] x := by
      norm_num [o3_1,orbitTest,horner]
      ring
    have diff : horner o3_1.t x - (o3_1.t.length:ℂ) =
        orbitTest o3_1 x * horner [] x := by
      norm_num [o3_1,orbitTest,horner]
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o3_1 x * horner [1] x =
        1 - ((3:ℚ):ℂ)^(o3_1.t.length/2) * x^o3_1.t.length := by
      norm_num [o3_1,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o3_2 : Good (3) 24 o3_2 := by
  refine ⟨by decide,⟨2,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o3_2.t x * orbitTest o3_2 x =
        (1 - ((3:ℚ):ℂ)^(o3_2.t.length/2) * x^o3_2.t.length) *
        horner [2,0] x := by
      norm_num [o3_2,orbitTest,horner]
      ring
    have diff : horner o3_2.t x - (o3_2.t.length:ℂ) =
        orbitTest o3_2 x * horner [-2,0] x := by
      norm_num [o3_2,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o3_2 x * horner [1,0,-3] x =
        1 - ((3:ℚ):ℂ)^(o3_2.t.length/2) * x^o3_2.t.length := by
      norm_num [o3_2,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o3_3 : Good (3) 24 o3_3 := by
  refine ⟨by decide,⟨6,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o3_3.t x * orbitTest o3_3 x =
        (1 - ((3:ℚ):ℂ)^(o3_3.t.length/2) * x^o3_3.t.length) *
        horner [2,-3] x := by
      norm_num [o3_3,orbitTest,horner]
      ring
    have diff : horner o3_3.t x - (o3_3.t.length:ℂ) =
        orbitTest o3_3 x * horner [-10,-27,-48,-63,-54,0,108,243,324,243] x := by
      norm_num [o3_3,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o3_3 x * horner [1,3,6,9,9,0,-27,-81,-162,-243,-243] x =
        1 - ((3:ℚ):ℂ)^(o3_3.t.length/2) * x^o3_3.t.length := by
      norm_num [o3_3,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o32_1 : Good (3/2) 24 o32_1 := by
  refine ⟨by decide,⟨1,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o32_1.t x * orbitTest o32_1 x =
        (1 - ((3/2:ℚ):ℂ)^(o32_1.t.length/2) * x^o32_1.t.length) *
        horner [2,0] x := by
      norm_num [o32_1,orbitTest,horner]
      ring
    have diff : horner o32_1.t x - (o32_1.t.length:ℂ) =
        orbitTest o32_1 x * horner [] x := by
      norm_num [o32_1,orbitTest,horner]
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o32_1 x * horner [1] x =
        1 - ((3/2:ℚ):ℂ)^(o32_1.t.length/2) * x^o32_1.t.length := by
      norm_num [o32_1,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o32_2 : Good (3/2) 24 o32_2 := by
  refine ⟨by decide,⟨12,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o32_2.t x * orbitTest o32_2 x =
        (1 - ((3/2:ℚ):ℂ)^(o32_2.t.length/2) * x^o32_2.t.length) *
        horner [4,-9,9,-9/2] x := by
      norm_num [o32_2,orbitTest,horner]
      ring
    have diff : horner o32_2.t x - (o32_2.t.length:ℂ) =
        orbitTest o32_2 x * horner [-20,-57,-81,-153/2,-72,-405/4,-567/4,-1053/8,-243/4,0,0,0,729/8,15309/64,19683/64,32805/128,6561/32,59049/256,59049/256,59049/512] x := by
      norm_num [o32_2,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o32_2 x * horner [1,3,9/2,9/2,9/2,27/4,81/8,81/8,81/16,0,0,0,-729/64,-2187/64,-6561/128,-6561/128,-6561/128,-19683/256,-59049/512,-59049/512,-59049/1024] x =
        1 - ((3/2:ℚ):ℂ)^(o32_2.t.length/2) * x^o32_2.t.length := by
      norm_num [o32_2,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o43_1 : Good (4/3) 12 o43_1 := by
  refine ⟨by decide,⟨1,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o43_1.t x * orbitTest o43_1 x =
        (1 - ((4/3:ℚ):ℂ)^(o43_1.t.length/2) * x^o43_1.t.length) *
        horner [2,0] x := by
      norm_num [o43_1,orbitTest,horner]
      ring
    have diff : horner o43_1.t x - (o43_1.t.length:ℂ) =
        orbitTest o43_1 x * horner [] x := by
      norm_num [o43_1,orbitTest,horner]
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o43_1 x * horner [1] x =
        1 - ((4/3:ℚ):ℂ)^(o43_1.t.length/2) * x^o43_1.t.length := by
      norm_num [o43_1,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

theorem good_o43_2 : Good (4/3) 12 o43_2 := by
  refine ⟨by decide,⟨6,by decide⟩,by decide,?_,?_⟩
  · intro x hx
    have eq : horner o43_2.t x * orbitTest o43_2 x =
        (1 - ((4/3:ℚ):ℂ)^(o43_2.t.length/2) * x^o43_2.t.length) *
        horner [2,-2] x := by
      norm_num [o43_2,orbitTest,horner]
      ring
    have diff : horner o43_2.t x - (o43_2.t.length:ℂ) =
        orbitTest o43_2 x * horner [-10,-18,-64/3,-56/3,-32/3,0,256/27,128/9,1024/81,512/81] x := by
      norm_num [o43_2,orbitTest,horner]
      ring
    split
    · rename_i h
      rw [h,zero_mul] at diff
      exact sub_eq_zero.mp diff
    · rename_i h
      rw [hx,sub_self,zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right h
  · intro x hx
    have e : orbitTest o43_2 x * horner [1,2,8/3,8/3,16/9,0,-64/27,-128/27,-512/81,-512/81,-1024/243] x =
        1 - ((4/3:ℚ):ℂ)^(o43_2.t.length/2) * x^o43_2.t.length := by
      norm_num [o43_2,orbitTest,horner]
      ring
    rw [hx,zero_mul] at e
    exact (sub_eq_zero.mp e.symm).symm

private theorem row2_1_good : ∀ w ∈ row2_1, Good (2) 120 w.1 := by
  intro w hw
  simp only [row2_1, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact good_o2_1
  · exact good_o2_3

theorem value_row2_1_even : localValue (2) row2_1 1 = (((1/16) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_1_good row2_1_even

theorem value_row2_1_odd : localValue (2) row2_1 (-1) = ((0 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_1_good row2_1_odd

private theorem row2_2_good : ∀ w ∈ row2_2, Good (2) 120 w.1 := by
  intro w hw
  simp only [row2_2, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact good_o2_1
  · exact good_o2_2
  · exact good_o2_5

theorem value_row2_2_even : localValue (2) row2_2 1 = (((1/72) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_2_good row2_2_even

theorem value_row2_2_odd : localValue (2) row2_2 (-1) = ((0 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_2_good row2_2_odd

private theorem row2_3_good : ∀ w ∈ row2_3, Good (2) 120 w.1 := by
  intro w hw
  simp only [row2_3, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact good_o2_1
  · exact good_o2_6

theorem value_row2_3_even : localValue (2) row2_3 1 = (((1/18) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_3_good row2_3_even

theorem value_row2_3_odd : localValue (2) row2_3 (-1) = ((0 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_3_good row2_3_odd

private theorem row2_4_good : ∀ w ∈ row2_4, Good (2) 120 w.1 := by
  intro w hw
  simp only [row2_4, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact good_o2_2
  · exact good_o2_5
  · exact good_o2_6
  · exact good_o2_6

theorem value_row2_4_even : localValue (2) row2_4 1 = (((-1/36) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_4_good row2_4_even

theorem value_row2_4_odd : localValue (2) row2_4 (-1) = (((-4/3) * G + (-5/6) * J : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_4_good row2_4_odd

private theorem row2_5_good : ∀ w ∈ row2_5, Good (2) 120 w.1 := by
  intro w hw
  simp only [row2_5, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact good_o2_1
  · exact good_o2_6

theorem value_row2_5_even : localValue (2) row2_5 1 = (((1/9) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_5_good row2_5_even

theorem value_row2_5_odd : localValue (2) row2_5 (-1) = (((-4/3) * G : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_5_good row2_5_odd

private theorem row2_6_good : ∀ w ∈ row2_6, Good (2) 120 w.1 := by
  intro w hw
  simp only [row2_6, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact good_o2_1
  · exact good_o2_4
  · exact good_o2_7

theorem value_row2_6_even : localValue (2) row2_6 1 = (((9/80) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_6_good row2_6_even

theorem value_row2_6_odd : localValue (2) row2_6 (-1) = ((0 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_6_good row2_6_odd

private theorem row2_7_good : ∀ w ∈ row2_7, Good (2) 120 w.1 := by
  intro w hw
  simp only [row2_7, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact good_o2_1
  · exact good_o2_3
  · exact good_o2_4
  · exact good_o2_7

theorem value_row2_7_even : localValue (2) row2_7 1 = (((1/5) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_7_good row2_7_even

theorem value_row2_7_odd : localValue (2) row2_7 (-1) = (((8/5) * G : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row2_7_good row2_7_odd

private theorem row3_1_good : ∀ w ∈ row3_1, Good (3) 24 w.1 := by
  intro w hw
  simp only [row3_1, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact good_o3_1
  · exact good_o3_2
  · exact good_o3_3

theorem value_row3_1_even : localValue (3) row3_1 1 = (((-1/18) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row3_1_good row3_1_even

theorem value_row3_1_odd : localValue (3) row3_1 (-1) = ((0 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row3_1_good row3_1_odd

private theorem row3_2_good : ∀ w ∈ row3_2, Good (3) 24 w.1 := by
  intro w hw
  simp only [row3_2, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact good_o3_2
  · exact good_o3_3
  · exact good_o3_3

theorem value_row3_2_even : localValue (3) row3_2 1 = ((0 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row3_2_good row3_2_even

theorem value_row3_2_odd : localValue (3) row3_2 (-1) = (((1/3) * J : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row3_2_good row3_2_odd

private theorem row32_1_good : ∀ w ∈ row32_1, Good (3/2) 24 w.1 := by
  intro w hw
  simp only [row32_1, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact good_o32_1
  · exact good_o32_2

theorem value_row32_1_even : localValue (3/2) row32_1 1 = (((1/8) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row32_1_good row32_1_even

theorem value_row32_1_odd : localValue (3/2) row32_1 (-1) = ((0 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row32_1_good row32_1_odd

private theorem row32_2_good : ∀ w ∈ row32_2, Good (3/2) 24 w.1 := by
  intro w hw
  simp only [row32_2, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact good_o32_2
  · exact good_o32_2
  · exact good_o32_2
  · exact good_o32_2

theorem value_row32_2_even : localValue (3/2) row32_2 1 = ((0 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row32_2_good row32_2_even

theorem value_row32_2_odd : localValue (3/2) row32_2 (-1) = (((-5/12) * J : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row32_2_good row32_2_odd

private theorem row43_1_good : ∀ w ∈ row43_1, Good (4/3) 12 w.1 := by
  intro w hw
  simp only [row43_1, List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl
  · exact good_o43_1
  · exact good_o43_2

theorem value_row43_1_even : localValue (4/3) row43_1 1 = (((1/9) * π^2 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row43_1_good row43_1_even

theorem value_row43_1_odd : localValue (4/3) row43_1 (-1) = ((0 : ℝ):ℂ) :=
  analytic (by decide) (by norm_num) row43_1_good row43_1_odd

end BBP.LocalTable
end

#print axioms BBP.LocalTable.catalan
#print axioms BBP.LocalTable.clausen
#print axioms BBP.LocalTable.traces_2
#print axioms BBP.LocalTable.row2_1_even
#print axioms BBP.LocalTable.row2_1_odd
#print axioms BBP.LocalTable.row2_2_even
#print axioms BBP.LocalTable.row2_2_odd
#print axioms BBP.LocalTable.row2_3_even
#print axioms BBP.LocalTable.row2_3_odd
#print axioms BBP.LocalTable.row2_4_even
#print axioms BBP.LocalTable.row2_4_odd
#print axioms BBP.LocalTable.row2_5_even
#print axioms BBP.LocalTable.row2_5_odd
#print axioms BBP.LocalTable.row2_6_even
#print axioms BBP.LocalTable.row2_6_odd
#print axioms BBP.LocalTable.row2_7_even
#print axioms BBP.LocalTable.row2_7_odd
#print axioms BBP.LocalTable.traces_3
#print axioms BBP.LocalTable.row3_1_even
#print axioms BBP.LocalTable.row3_1_odd
#print axioms BBP.LocalTable.row3_2_even
#print axioms BBP.LocalTable.row3_2_odd
#print axioms BBP.LocalTable.traces_32
#print axioms BBP.LocalTable.row32_1_even
#print axioms BBP.LocalTable.row32_1_odd
#print axioms BBP.LocalTable.row32_2_even
#print axioms BBP.LocalTable.row32_2_odd
#print axioms BBP.LocalTable.traces_43
#print axioms BBP.LocalTable.row43_1_even
#print axioms BBP.LocalTable.row43_1_odd
#print axioms BBP.LocalTable.trace_identity
#print axioms BBP.LocalTable.local_expansion
#print axioms BBP.LocalTable.analytic
#print axioms BBP.LocalTable.enumerates
#print axioms BBP.LocalTable.even_projection
#print axioms BBP.LocalTable.odd_projection
#print axioms BBP.LocalTable.good_o2_1
#print axioms BBP.LocalTable.good_o2_2
#print axioms BBP.LocalTable.good_o2_3
#print axioms BBP.LocalTable.good_o2_4
#print axioms BBP.LocalTable.good_o2_5
#print axioms BBP.LocalTable.good_o2_6
#print axioms BBP.LocalTable.good_o2_7
#print axioms BBP.LocalTable.good_o3_1
#print axioms BBP.LocalTable.good_o3_2
#print axioms BBP.LocalTable.good_o3_3
#print axioms BBP.LocalTable.good_o32_1
#print axioms BBP.LocalTable.good_o32_2
#print axioms BBP.LocalTable.good_o43_1
#print axioms BBP.LocalTable.good_o43_2
#print axioms BBP.LocalTable.value_row2_1_even
#print axioms BBP.LocalTable.value_row2_1_odd
#print axioms BBP.LocalTable.value_row2_2_even
#print axioms BBP.LocalTable.value_row2_2_odd
#print axioms BBP.LocalTable.value_row2_3_even
#print axioms BBP.LocalTable.value_row2_3_odd
#print axioms BBP.LocalTable.value_row2_4_even
#print axioms BBP.LocalTable.value_row2_4_odd
#print axioms BBP.LocalTable.value_row2_5_even
#print axioms BBP.LocalTable.value_row2_5_odd
#print axioms BBP.LocalTable.value_row2_6_even
#print axioms BBP.LocalTable.value_row2_6_odd
#print axioms BBP.LocalTable.value_row2_7_even
#print axioms BBP.LocalTable.value_row2_7_odd
#print axioms BBP.LocalTable.value_row3_1_even
#print axioms BBP.LocalTable.value_row3_1_odd
#print axioms BBP.LocalTable.value_row3_2_even
#print axioms BBP.LocalTable.value_row3_2_odd
#print axioms BBP.LocalTable.value_row32_1_even
#print axioms BBP.LocalTable.value_row32_1_odd
#print axioms BBP.LocalTable.value_row32_2_even
#print axioms BBP.LocalTable.value_row32_2_odd
#print axioms BBP.LocalTable.value_row43_1_even
#print axioms BBP.LocalTable.value_row43_1_odd
