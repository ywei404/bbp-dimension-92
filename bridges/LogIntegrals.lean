import I180All

/-! # Proposition 31. The logarithmic integrals and the complex identity. -/
noncomputable section
namespace BBP.LogIntegrals
open BBP.Evaluations BBP.Transform BBP.SmallKernel Real
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

def full (t : Atom) : ℝ :=
  (val t.w * li2 (val t.z)).re/(t.m:ℝ)

def fullList : List Atom → ℝ
  | [] => 0
  | t::ts => full t + fullList ts

private theorem one_atom {N : ℕ} {B : ℚ} (_hN : 0 < N) (hB : 1 < |B|)
    {t : Atom} (ht : Atom.fits N B t = true) :
    HasSum (fun j : ℕ => (val (t.coeff j)).re / (j : ℝ)^2)
      (full t) := by
  obtain ⟨hm,hd,hp⟩ := of_decide_eq_true ht
  have he := congrArg val hp
  rw [power_val,rat_val,Rat.cast_inv] at he
  have he' : ‖val t.z‖^(N/t.m) = |(B:ℝ)|⁻¹ := by
    rw [← norm_pow,he,norm_inv,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  have hn : ‖val t.z‖ < 1 := by
    by_contra! hh
    have h : ‖val t.z‖^(N/t.m) < 1 := by rw [he']; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hB)
    exact h.not_ge (one_le_pow₀ hh)
  unfold full
  have h := ((li2_sum hn).mul_left (val t.w)).map Complex.reCLM.toLinearMap Complex.reCLM.continuous
  have hs := (BBP.Evaluations.injectDegree (s:=2) (k:=t.m)
    (a:=fun j => (val t.w*(val t.z)^j).re/(t.m:ℝ)) hm
    (y:=(val t.w*li2 (val t.z)).re/(t.m:ℝ)) (by
      refine (h.div_const (t.m:ℝ)).congr_fun ?_
      intro n
      change _ = (val t.w * (val t.z ^ n / (n:ℂ)^2)).re/(t.m:ℝ)
      rw [← mul_div_assoc,← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.div_ofReal_re]
      ring))
  refine hs.congr_fun ?_
  intro j
  rw [atom_value]
  split
  · simp only [← Complex.ofReal_natCast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    have ha : (t.m:ℝ) ≠ 0 := by positivity
    congr 1
    field_simp
  simp

private theorem all_atoms {N : ℕ} {B : ℚ} (hN : 0 < N) (hB : 1 < |B|)
    {ts : List Atom} (h : ts.all (Atom.fits N B) = true) :
    HasSum (fun j : ℕ => (val (total ts j)).re / (j : ℝ)^2)
      (fullList ts) := by
  induction ts with
  | nil => simp [fullList,total,rat_val,hasSum_zero]
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp h
    rw [fullList]
    refine ((one_atom hN hB ht).add (ih hs)).congr_fun ?_
    intro j
    rw [total,plus_val,Complex.add_re,add_div]

theorem full_block {N : ℕ} {B : ℚ} {A : ℕ → ℚ} {ts : List Atom}
    (hN : 0 < N) (hB : 1 < |B|) (ht : ts.all (Atom.fits N B) = true)
    (ha : agrees A ts N = true) :
    HasSum (term 2 B N A) (fullList ts) := by
  have h := all_atoms hN hB ht
  apply BBP.Evaluations.seriesBlock (c := fun j => (val (total ts j)).re) hN
    (by decide) h (total_valid hN hB ht).2
  intro j hj
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
  have e := of_decide_eq_true (List.all_eq_true.mp ha (j-1) (List.mem_range.mpr (by omega)))
  rw [Nat.sub_add_cancel lo] at e
  simp [val,e.1,e.2]

private theorem v8 : fullList s8 = 1/32 * π^2 :=
  (full_block (A:=z8) (B:=16) (N:=8) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel)).unique BBP.Seven.z8_sum

private theorem vr : fullList sr = 3/80 * π^2 :=
  (full_block (A:=zr) (B:=-1024) (N:=20) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel)).unique BBP.Seven.zr_sum

private theorem vi : fullList si = -(1/5) * BBP.Bloch.G := by
  have hi := BBP.Bloch.odd_zi
  rw [BBP.Bloch.si_value] at hi
  exact (full_block (A:=zi) (B:=-1024) (N:=20) (by decide) (by norm_num)
    (by decide +kernel) (by decide +kernel)).unique hi

private theorem vz : val Z = z7 := by
  apply Complex.ext <;> norm_num [val,Z,z7]
private theorem vz2 : val Zsq = Complex.I/2 := by
  apply Complex.ext <;> norm_num [val,Zsq]
private theorem vw : val Zneg5 = (1+Complex.I)/8 := by
  apply Complex.ext <;> norm_num [val,Zneg5]
private theorem vim (q : ℚ) : val (imWt q) = -(q:ℂ)*Complex.I := by
  apply Complex.ext <;> simp [imWt,val]

open Complex (I)
theorem paper_arguments : z7^2 = I/2 ∧ -(z7^5) = (1+I)/8 := by
  constructor <;> apply Complex.ext <;>
    norm_num [z7,show ∀ z : ℂ, z^5 = z*z*z*z*z by intro z; ring, sq,Complex.mul_re,Complex.mul_im]

theorem complex_identity :
    5 * li2 (I/2) - li2 ((1+I)/8) + 5 * li2 ((1-I)/2) =
    3 * (π:ℂ)^2 / 16 - I * (BBP.Bloch.G:ℂ) := by
  have hr := vr
  have hi := vi
  simp only [sr,si,fullList,full,rat_val,vim,vz,vz2,vw] at hr hi
  norm_num [Complex.mul_re,Complex.mul_im] at hr hi
  rw [show (1-I)/2 = (starRingEnd ℂ) z7 by norm_num [z7,sub_eq_add_neg, map_ofNat],
    BBP.Bloch.conjugate z7_inside.le, ← Complex.ofReal_pow]
  apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im, sq] <;> nlinarith

open MeasureTheory

/-- An absolutely dominated expansion on (0,1]. The integral ignores the left endpoint. -/
private def Expands (f : ℝ → ℝ) (y : ℝ) : Prop :=
  ∃ (F : ℕ → ℝ → ℝ) (b : ℕ → ℝ), (∀ n, Continuous (F n)) ∧ Summable b ∧
    (∀ n x, x ∈ Set.Ioc (0:ℝ) 1 → ‖F n x‖ ≤ b n) ∧
    (∀ x ∈ Set.Ioc (0:ℝ) 1, HasSum (fun n => F n x) (f x)) ∧
    HasSum (fun n => ∫ x in (0:ℝ)..1, F n x) y

private theorem Expands.eval {f : ℝ → ℝ} {y : ℝ} (h : Expands f y) :
    (∫ x in (0:ℝ)..1, f x) = y := by
  obtain ⟨F,b,hc,hb,hg,hs,hy⟩ := h
  refine HasSum.unique (intervalIntegral.hasSum_integral_of_dominated_convergence
    (F:=F) (fun n _ => b n) (fun n => (hc n).aestronglyMeasurable) ?_ ?_
    intervalIntegrable_const ?_) hy
  · exact fun n => ae_of_all _ (fun x => by rw [Set.uIoc_of_le zero_le_one]; exact hg n x)
  · exact ae_of_all _ (fun _ _ => hb)
  · exact ae_of_all _ (fun x => by rw [Set.uIoc_of_le zero_le_one]; exact hs x)

private theorem Expands.add {f g : ℝ → ℝ} {y z : ℝ} (h : Expands f y) (k : Expands g z) :
    Expands (fun x => f x + g x) (y + z) := by
  obtain ⟨F,b,hc,hb,hg,hs,hy⟩ := h
  obtain ⟨H,c,kc,kb,kg,ks,kz⟩ := k
  refine ⟨fun n x => F n x + H n x, fun n => b n + c n, fun n => (hc n).add (kc n),
    hb.add kb, fun n x hx => (norm_add_le _ _).trans (add_le_add (hg n x hx) (kg n x hx)),
    fun x hx => (hs x hx).add (ks x hx), (hy.add kz).congr_fun ?_⟩
  exact fun n => intervalIntegral.integral_add ((hc n).intervalIntegrable _ _)
    ((kc n).intervalIntegrable _ _)

def ell (z : ℂ) : ℂ := -Complex.log (1-z)

private theorem expand (w z : ℂ) {m : ℕ} (hm : 0 < m) (hz : ‖z‖ < 1) :
    Expands (fun x : ℝ => (w * ell (z * (x:ℂ)^m)).re / x)
      ((w * li2 z).re / (m:ℝ)) := by
  refine ⟨fun n x => (w*z^n).re / (n:ℝ) * x^(m*n-1), fun n => ‖w‖ * ‖z‖^n,
    fun n => by fun_prop, (summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left _, ?_, ?_, ?_⟩
  · intro n x hx
    have hx1 : ‖x‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
    rw [norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx1)).trans ?_
    by_cases hn : n = 0
    · simp [hn]
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ ↑n)]
    refine (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)).trans ?_
    simpa only [norm_mul,norm_pow] using Complex.abs_re_le_norm (w*z^n)
  · intro x hx
    have hx0 := hx.1
    have hx1 : ‖(x:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs, abs_of_pos hx0]; exact hx.2
    have hzx : ‖z * (x:ℂ)^m‖ < 1 := by
      rw [norm_mul,norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hx1)) hz
    have hh := ((Complex.hasSum_taylorSeries_neg_log hzx).mul_left w).map
      Complex.reCLM.toLinearMap Complex.reCLM.continuous
    refine (hh.div_const x).congr_fun ?_
    intro n
    change _ = (w * ((z * (x:ℂ)^m)^n / (n:ℂ))).re / x
    by_cases hn : n = 0
    · simp [hn]
    have hp := Nat.mul_pos hm (Nat.pos_of_ne_zero hn)
    rw [mul_pow, ← pow_mul, ← mul_div_assoc, ← mul_assoc, ← Complex.ofReal_natCast,
      Complex.div_ofReal_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    conv_rhs => rw [← Nat.sub_add_cancel hp, pow_succ]
    field_simp
  · have hh := ((li2_sum hz).mul_left w).map Complex.reCLM.toLinearMap Complex.reCLM.continuous
    refine (hh.div_const (m:ℝ)).congr_fun ?_
    intro n
    change _ = (w * (z^n / (n:ℂ)^2)).re / (m:ℝ)
    rw [intervalIntegral.integral_const_mul, integral_pow]
    by_cases hn : n = 0
    · simp [hn]
    have hp := Nat.mul_pos hm (Nat.pos_of_ne_zero hn)
    rw [← mul_div_assoc w, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
      one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, ← Nat.cast_add_one,
      Nat.sub_add_cancel hp, Nat.cast_mul]
    field_simp

private def logs : List Atom → ℝ → ℝ
  | [], _ => 0
  | t::ts, x => (val t.w * ell (val t.z * (x:ℂ)^t.m)).re + logs ts x

private theorem fit_expands {N : ℕ} {B : ℚ} (hB : 1 < |B|) {t : Atom}
    (ht : Atom.fits N B t = true) :
    Expands (fun x : ℝ => (val t.w * ell (val t.z * (x:ℂ)^t.m)).re / x) (full t) := by
  obtain ⟨hm,hd,hp⟩ := of_decide_eq_true ht
  have he := congrArg val hp
  rw [power_val,rat_val,Rat.cast_inv] at he
  have he' : ‖val t.z‖^(N/t.m) = |(B:ℝ)|⁻¹ := by
    rw [← norm_pow,he,norm_inv,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
  have hn : ‖val t.z‖ < 1 := by
    by_contra! hh
    have h : ‖val t.z‖^(N/t.m) < 1 := by rw [he']; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hB)
    exact h.not_ge (one_le_pow₀ hh)
  exact expand _ _ hm hn

private theorem list_expands {N : ℕ} {B : ℚ} (hB : 1 < |B|) {ts : List Atom}
    (ht : ts.all (Atom.fits N B) = true) :
    Expands (fun x : ℝ => logs ts x / x) (fullList ts) := by
  induction ts with
  | nil =>
    refine ⟨fun _ _ => 0,fun _ => 0,fun _ => continuous_const,summable_zero,?_,?_,?_⟩
    · simp
    · simp [logs,hasSum_zero]
    · simp [fullList,hasSum_zero]
  | cons t ts ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
    simp only [logs,add_div,fullList]
    exact (fit_expands hB ha).add (ih hb)

def Q (x : ℝ) := 2 * ell (I/2 * (x:ℂ)^2) - ell ((1+I)/8 * (x:ℂ)^5)
def Z8 (x : ℝ) := (ell (z7 * (x:ℂ))).re - (1/2:ℝ) * (ell (1/2 * (x:ℂ)^2)).re
def ZR (x : ℝ) := (Q x + ell (z7 * (x:ℂ))).re
def ZI (x : ℝ) := (Q x - ell (z7 * (x:ℂ))).im

theorem integral_Z8 : (∫ x in (0:ℝ)..1, Z8 x / x) = π^2 / 32 := by
  have he : Z8 = logs s8 := by
    funext x
    simp only [logs,s8,Z8,rat_val,vz]
    norm_num [Complex.mul_re]; ring
  rw [he, (list_expands (N:=8) (B:=16) (ts:=s8) (by norm_num) (by decide +kernel)).eval,v8]
  ring

theorem integral_ZR : (∫ x in (0:ℝ)..1, ZR x / x) = 3*π^2 / 80 := by
  have he : ZR = logs sr := by
    funext x
    simp only [logs,sr,ZR,Q,rat_val,vz,vz2,vw]
    norm_num [Complex.mul_re]; ring
  rw [he, (list_expands (N:=20) (B:=-1024) (ts:=sr) (by norm_num) (by decide +kernel)).eval,vr]
  ring

theorem integral_ZI : (∫ x in (0:ℝ)..1, ZI x / x) = -BBP.Bloch.G / 5 := by
  have he : ZI = logs si := by
    funext x
    simp only [logs,si,ZI,Q,vim,vz,vz2,vw]
    norm_num [Complex.mul_re, Complex.mul_im]; ring
  rw [he, (list_expands (N:=20) (B:=-1024) (ts:=si) (by norm_num) (by decide +kernel)).eval,vi]
  ring

end BBP.LogIntegrals
end

#print axioms BBP.LogIntegrals.paper_arguments
#print axioms BBP.LogIntegrals.full_block
#print axioms BBP.LogIntegrals.complex_identity
#print axioms BBP.LogIntegrals.integral_Z8
#print axioms BBP.LogIntegrals.integral_ZR
#print axioms BBP.LogIntegrals.integral_ZI
