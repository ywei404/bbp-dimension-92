import CubicBasis

-- D10Proj.lean
/-! The second cubic character selects k m ≡ 2 (mod 3) for a dilogarithm
with argument z q^k. Dividing by 3 q² makes the selected coefficients rational. -/
noncomputable section
namespace BBP.Evaluations.Ten
open BBP.Transform BBP.Evaluations.Cube

def P (k : ℕ) (z : ℂ) : ℂ :=
  li2 z + w * li2 (z*w^k) + w^2 * li2 (z*(w^2)^k)

private theorem selector10 (m : ℕ) :
    1 + w * w^m + w^2 * (w^2)^m = if m%3 = 2 then 3 else 0 := by
  have hm : w^m = w^(m%3) := by
    conv_lhs => rw [← Nat.mod_add_div m 3, pow_add, pow_mul, w3, one_pow, mul_one]
  rw [← pow_mul w 2 m, Nat.mul_comm 2 m, pow_mul, hm]
  have hs : m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 := by omega
  rcases hs with h | h | h
  · norm_num [h]
    linear_combination wsum
  · norm_num [h]
    linear_combination wsum + w*w3
  · norm_num [h]
    linear_combination (2+w^3)*w3

private theorem complexP (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => (if (k*m)%3 = 2 then 3*z^m else 0)/(m:ℂ)^2) (P k z) := by
  have hu : ‖z*w^k‖ < 1 := by simpa only [norm_mul,norm_pow,wnorm,one_pow,mul_one] using hz
  have hv : ‖z*(w^2)^k‖ < 1 := by
    simpa only [norm_mul,norm_pow,wnorm,one_pow,mul_one] using hz
  have h := ((li2_sum hz).add ((li2_sum hu).mul_left w)).add ((li2_sum hv).mul_left (w^2))
  refine h.congr_fun ?_
  intro m
  simp only [mul_pow, ← mul_div_assoc, ← add_div]
  have e : z^m + w * (z^m * (w^k)^m) + w^2 * (z^m * ((w^2)^k)^m) =
      (1 + w * (w^k)^m + w^2 * ((w^2)^k)^m) * z^m := by ring
  rw [e, ← pow_mul w k m, ← pow_mul (w^2) k m, selector10]
  by_cases hx : (k*m)%3 = 2 <;> simp [hx]

private def projected (k : ℕ) (z : ℂ) (q : ℝ) (m : ℕ) : ℝ :=
  if (k*m)%3=2 then (z^m).re / q else 0

private theorem realP (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1) (q : ℝ) :
    HasSum (fun m : ℕ => projected k z q m / (m:ℝ)^2) ((P k z).re/(3*q)) := by
  have h := (complexP k z hz).map Complex.reCLM Complex.reCLM.continuous
  rw [Complex.reCLM_apply] at h
  rw [div_eq_mul_inv (P k z).re, mul_comm _ (3*q)⁻¹]
  refine (h.mul_left (3*q)⁻¹).congr_fun ?_
  intro m
  have hd (v : ℂ) : (v/(m:ℂ)^2).re = v.re/(m:ℝ)^2 := by
    rw [show (m:ℂ)^2 = (((m:ℝ)^2 : ℝ):ℂ) by simp]
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [Function.comp_apply, Complex.reCLM_apply, hd]
  by_cases hm : (k*m)%3 = 2
  · simp [projected, hm, Complex.mul_re, div_eq_mul_inv, mul_inv_rev]
    ring
  · simp [projected, hm]

def vec (k : ℕ) (g : ℕ → ℚ) (m : ℕ) : ℚ :=
  if (k*m)%3 = 2 then (1/2)^((k*m-2)/3) * g m else 0

theorem projectBlock (k : ℕ) (hk : k=1 ∨ k=2) (q : ℝ) (hq : 0 < q) (h3 : q^3=1/2)
    (z : ℂ) (hz : ‖z*(q:ℂ)^k‖ < 1) (g : ℕ → ℚ)
    (hg : ∀ m : ℕ, (z^m).re = (g m : ℝ)) (L : ℕ) (hl : 0 < L) (hL : 3 ∣ L) (B : ℚ)
    (hp : (z*(q:ℂ)^k)^L = (((B:ℝ)⁻¹ : ℝ):ℂ)) :
    HasSum (term 2 B L (vec k g)) ((P k (z*(q:ℂ)^k)).re / (3*q^2)) := by
  refine seriesBlock hl (by decide) (realP k _ hz (q^2)) ?_ ?_
  · intro m
    have he : (k*(m+L))%3 = (k*m)%3 := by rcases hk with rfl|rfl <;> omega
    unfold projected
    rw [pow_add, hp, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, he]
    split <;> ring
  · intro m _
    by_cases hm : (k*m)%3=2
    · have hpow : q^(k*m) = (1/2:ℝ)^((k*m-2)/3) * q^2 := by
        have he : k*m = 3*((k*m-2)/3)+2 := by omega
        conv_lhs => rw [he, pow_add, pow_mul, h3]
      rw [projected, vec, ite_eq_left hm, ite_eq_left hm, mul_pow, ← pow_mul,
        ← Complex.ofReal_pow, hpow, Complex.mul_re, Complex.ofReal_im,
        Complex.ofReal_re, mul_zero, sub_zero, hg]
      push_cast
      field_simp
    · simp [projected, vec, hm]

#print axioms projectBlock
end BBP.Evaluations.Ten
end

-- D10Blocks.lean
/-! Four packing patterns on the length-120 grid. The two conjugate
Gaussian directions in each pair have the same real coefficient vector. -/
noncomputable section
namespace BBP.Evaluations.Ten
open BBP.Transform

private theorem endpoint {q : ℝ} (hq : 0 < q) (h3 : q^3 = 1/2)
    (k : ℕ) (hk : k=1 ∨ k=2) (l : ℕ) (hl : 0<l)
    (B : ℚ) (hb : |(B:ℝ)⁻¹|<1) (z : ℂ) (g : ℕ → ℚ)
    (hg : ∀ m : ℕ, (z^m).re = (g m : ℝ))
    (hp : z^(3*l)*(1/2:ℂ)^(k*l) = (((B:ℝ)⁻¹:ℝ):ℂ)) :
    HasSum (term 2 B (3*l) (vec k g)) ((P k (z*(q:ℂ)^k)).re/(3*q^2)) := by
  have he : (z*(q:ℂ)^k)^(3*l) = (((B:ℝ)⁻¹:ℝ):ℂ) := by
    have hc : (q:ℂ)^3 = 1/2 := by rw [← Complex.ofReal_pow, h3]; norm_num
    rw [mul_pow, ← pow_mul, show k*(3*l)=3*(k*l) by ring, pow_mul (q:ℂ), hc]
    exact hp
  have hz : ‖z*(q:ℂ)^k‖ < 1 := by
    by_contra! h
    have e : 1 ≤ ‖z*(q:ℂ)^k‖^(3*l) := one_le_pow₀ h
    rw [← norm_pow, he, Complex.norm_real, Real.norm_eq_abs] at e
    exact (not_le.mpr hb) e
  exact projectBlock k hk q hq h3 z hz g hg (3*l) (by positivity) (dvd_mul_right _ _) B he

private theorem liftVec {L : ℕ} {B : ℚ} {E : ℕ → ℚ} {x : ℝ}
    (p t : ℕ) (hp : 0<p) (ht : 0<t) (hL : 0<L) (hB : B^p = 1048576)
    (hN : t*(p*L) = 120) (h : HasSum (term 2 B L E) x) :
    HasSum (term 2 1048576 120 (pad 2 t (pack B L E))) x := by
  rw [← hB, ← hN, pad_iff 2 _ _ _ ht, funext (pack_term 2 B hL E p)]
  exact group_hasSum hp h

private def start (m : ℕ) : ℚ := if m=0 then 1 else if m=1 then 1 else if m=3 then -2 else 0
private def gauss (m : ℕ) : ℚ := (-4)^(m/4)*start (m%4)
private def small (m : ℕ) : ℚ := (-1/2)^m*gauss m
private def alt (m : ℕ) : ℚ := (-1)^m

private theorem altPow (m : ℕ) : ((-1:ℂ)^m).re = (alt m:ℝ) := by
  rw [show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp [alt]

private theorem fourth (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) :
    (1+z)^4 = -4 := by
  rcases hz with rfl|rfl <;> apply Complex.ext <;>
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im]

private theorem powers (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) (m : ℕ) :
    ((1+z)^m).re = (gauss m:ℝ) := by
  have h : ∀ j : ℕ, j<4 → ((1+z)^j).re = (start j:ℝ) := by
    intro j hj
    rcases hz with rfl|rfl <;> interval_cases j <;>
      norm_num [start, pow_succ, Complex.mul_re, Complex.mul_im]
  conv_lhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, fourth z hz]
  rw [show (-4:ℂ) = ((-4:ℝ):ℂ) by norm_num, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, h _ (Nat.mod_lt _ (by decide)),
    gauss]
  push_cast
  ring

private theorem smallPowers (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) (m : ℕ) :
    ((-(1+z)/2)^m).re = (small m:ℝ) := by
  rw [show (-(1+z)/2) = ((-1/2:ℝ):ℂ)*(1+z) by push_cast; ring, mul_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, powers z hz, small]
  push_cast
  rfl

private theorem dozen (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) :
    (1+z)^(3*4) = -64 := by
  rw [show 3*4 = 4*3 by decide, pow_mul, fourth z hz]
  norm_num

def vA := pad 2 2 (pack 16 12 (vec 1 (fun _ => 1)))
def vB := pad 2 2 (pack 16 12 (vec 1 alt))
def vC := pad 2 4 (pack 16 6 (vec 2 alt))
def vD := pad 2 1 (pack (-4) 12 (vec 2 gauss))
def vE := pad 2 5 (pack (-1024) 12 (vec 1 small))

theorem sumA {q : ℝ} (hq : 0<q) (h3 : q^3=1/2) :
    HasSum (term 2 1048576 120 vA) ((P 1 q).re/(3*q^2)) := by
  have h := endpoint hq h3 1 (by decide) 4 (by decide) 16 (by norm_num) 1
    (fun _ => 1) (by intro m; simp) (by norm_num)
  simpa only [pow_one, one_mul, vA] using
    liftVec 5 2 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

theorem sumB {q : ℝ} (hq : 0<q) (h3 : q^3=1/2) :
    HasSum (term 2 1048576 120 vB) ((P 1 (-(q:ℂ))).re/(3*q^2)) := by
  have h := endpoint hq h3 1 (by decide) 4 (by decide) 16 (by norm_num) (-1)
    alt altPow (by norm_num)
  simpa only [pow_one, neg_one_mul, vB] using
    liftVec 5 2 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

theorem sumC {q : ℝ} (hq : 0<q) (h3 : q^3=1/2) :
    HasSum (term 2 1048576 120 vC) ((P 2 (-(q:ℂ)^2)).re/(3*q^2)) := by
  have h := endpoint hq h3 2 (by decide) 2 (by decide) 16 (by norm_num) (-1)
    alt altPow (by norm_num)
  simpa only [neg_one_mul, vC] using
    liftVec 5 4 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

theorem sumD {q : ℝ} (hq : 0<q) (h3 : q^3=1/2)
    (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) :
    HasSum (term 2 1048576 120 vD) ((P 2 ((1+z)*(q:ℂ)^2)).re/(3*q^2)) := by
  have h := endpoint hq h3 2 (by decide) 4 (by decide) (-4) (by norm_num)
    (1+z) gauss (powers z hz) (by rw [dozen z hz]; norm_num)
  exact liftVec 10 1 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

theorem sumE {q : ℝ} (hq : 0<q) (h3 : q^3=1/2)
    (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) :
    HasSum (term 2 1048576 120 vE) ((P 1 (-(1+z)/2*q)).re/(3*q^2)) := by
  have h := endpoint hq h3 1 (by decide) 4 (by decide) (-1024) (by norm_num)
    (-(1+z)/2) small (smallPowers z hz)
    (by rw [div_pow, show -(1+z) = (-1:ℂ)*(1+z) by ring, mul_pow, dozen z hz]; norm_num)
  simpa only [pow_one, vE] using
    liftVec 2 5 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

#print axioms sumA
#print axioms sumB
#print axioms sumC
#print axioms sumD
#print axioms sumE
end BBP.Evaluations.Ten
end

-- D9Proj.lean
/-! The cubic projection of the dilogarithm preserves powers in exactly
one residue class. We divide by 3q, where q is the reciprocal cube root
of 2. -/
noncomputable section
namespace BBP.Evaluations.Nine
open BBP.Transform BBP.Evaluations.Cube

def H9 (x : ℂ) : ℂ :=
  -26*li2 x - 54*li2 (-x) - 14*li2 (-x^2) +
    16*(li2 ((1+Complex.I)*x^2) + li2 ((1-Complex.I)*x^2)) +
    4*(li2 (-(1+Complex.I)/2*x) + li2 (-(1-Complex.I)/2*x))

def P (k : ℕ) (z : ℂ) : ℂ :=
  li2 z + w^2 * li2 (z*w^k) + w * li2 (z*(w^2)^k)

private theorem selector9 (m : ℕ) :
    1 + w^2 * w^m + w * (w^2)^m = if m%3 = 1 then 3 else 0 := by
  have hm : w^m = w^(m%3) := by
    conv_lhs => rw [← Nat.mod_add_div m 3, pow_add, pow_mul, w3, one_pow, mul_one]
  rw [← pow_mul w 2 m, Nat.mul_comm 2 m, pow_mul, hm]
  have hs : m%3 = 0 ∨ m%3 = 1 ∨ m%3 = 2 := by omega
  rcases hs with h | h | h
  · norm_num [h]
    linear_combination wsum
  · norm_num [h]
    linear_combination 2*w3
  · norm_num [h]
    linear_combination wsum + (w+w^2)*w3

private theorem complexP (k : ℕ) (hk : k=1 ∨ k=2) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ => (if m%3 = k then 3*z^m else 0)/(m:ℂ)^2) (P k z) := by
  have hu : ‖z*w^k‖ < 1 := by simpa only [norm_mul,norm_pow,wnorm,one_pow,mul_one] using hz
  have hv : ‖z*(w^2)^k‖ < 1 := by
    simpa only [norm_mul,norm_pow,wnorm,one_pow,mul_one] using hz
  have h := ((li2_sum hz).add ((li2_sum hu).mul_left (w^2))).add ((li2_sum hv).mul_left w)
  refine h.congr_fun ?_
  intro m
  simp only [mul_pow, ← mul_div_assoc, ← add_div]
  have e : z^m + w^2 * (z^m * (w^k)^m) + w * (z^m * ((w^2)^k)^m) =
      (1 + w^2 * (w^k)^m + w * ((w^2)^k)^m) * z^m := by ring
  have hm : (k*m)%3 = 1 ↔ m%3 = k := by rcases hk with rfl|rfl <;> omega
  rw [e, ← pow_mul w k m, ← pow_mul (w^2) k m, selector9]
  simp only [hm]
  by_cases hx : m%3 = k <;> simp [hx]

private def projected (k : ℕ) (z : ℂ) (q : ℝ) (m : ℕ) : ℝ :=
  if m%3=k then (z^m).re / q else 0

private theorem realP (k : ℕ) (hk : k=1 ∨ k=2) (z : ℂ) (hz : ‖z‖ < 1) (q : ℝ) :
    HasSum (fun m : ℕ => projected k z q m / (m:ℝ)^2) ((P k z).re/(3*q)) := by
  have h := (complexP k hk z hz).map Complex.reCLM Complex.reCLM.continuous
  rw [Complex.reCLM_apply] at h
  rw [div_eq_mul_inv (P k z).re, mul_comm _ (3*q)⁻¹]
  refine (h.mul_left (3*q)⁻¹).congr_fun ?_
  intro m
  have hd (v : ℂ) : (v/(m:ℂ)^2).re = v.re/(m:ℝ)^2 := by
    rw [show (m:ℂ)^2 = (((m:ℝ)^2 : ℝ):ℂ) by simp]
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  simp only [Function.comp_apply, Complex.reCLM_apply, hd]
  by_cases hm : m%3 = k
  · simp [projected, hm, Complex.mul_re, div_eq_mul_inv, mul_inv_rev]
    ring
  · simp [projected, hm]

def vec (k : ℕ) (g : ℕ → ℚ) (m : ℕ) : ℚ :=
  if m%3 = k then (1/2)^((k*m-1)/3) * g m else 0

theorem projectBlock (k : ℕ) (hk : k=1 ∨ k=2) (q : ℝ) (hq : 0 < q) (h3 : q^3=1/2)
    (z : ℂ) (hz : ‖z*(q:ℂ)^k‖ < 1) (g : ℕ → ℚ)
    (hg : ∀ m : ℕ, (z^m).re = (g m : ℝ)) (L : ℕ) (hl : 0 < L) (hL : 3 ∣ L) (B : ℚ)
    (hp : (z*(q:ℂ)^k)^L = (((B:ℝ)⁻¹ : ℝ):ℂ)) :
    HasSum (term 2 B L (vec k g)) ((P k (z*(q:ℂ)^k)).re / (3*q)) := by
  refine seriesBlock hl (by decide) (realP k hk _ hz q) ?_ ?_
  · intro m
    have he : (m+L)%3 = m%3 := by omega
    unfold projected
    rw [pow_add, hp, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, he]
    split <;> ring
  · intro m _
    by_cases hm : m%3=k
    · have hpow : q^(k*m) = (1/2:ℝ)^((k*m-1)/3) * q := by
        have he : k*m = 3*((k*m-1)/3)+1 := by rcases hk with rfl|rfl <;> omega
        conv_lhs => rw [he, pow_succ, pow_mul, h3]
      rw [projected, vec, ite_eq_left hm, ite_eq_left hm, mul_pow, ← pow_mul,
        ← Complex.ofReal_pow, hpow, Complex.mul_re, Complex.ofReal_im,
        Complex.ofReal_re, mul_zero, sub_zero, hg]
      push_cast
      field_simp
    · simp [projected, vec, hm]

#print axioms projectBlock
end BBP.Evaluations.Nine
end

-- D10.lean
/-! The second cubic projection uses the same dilogarithm H9 and
interchanges the two nonreal character weights. -/
noncomputable section
namespace BBP.Evaluations
open BBP.Transform BBP.Evaluations.Cube
open BBP.Evaluations.Nine (H9)

namespace Ten

private def value (q : ℂ) : ℂ :=
  -26*P 1 q - 54*P 1 (-q) - 14*P 2 (-q^2) +
    16*(P 2 ((1+Complex.I)*q^2) + P 2 ((1+(-Complex.I))*q^2)) +
    4*(P 1 (-(1+Complex.I)/2*q) + P 1 (-(1+(-Complex.I))/2*q))

set_option maxHeartbeats 1800000 in
private theorem expand (q : ℂ) :
    value q = H9 q + w * H9 (q*w) + w^2 * H9 (q*w^2) := by
  simp only [value, P, H9, mul_pow, pow_one, ← mul_assoc, neg_mul, sub_eq_add_neg]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
private theorem entries :
    ∀ j : Fin 120, coefD10 (j.val+1) = (9/14) *
      (-26*vA (j.val+1) - 54*vB (j.val+1) - 14*vC (j.val+1) +
       32*vD (j.val+1) + 8*vE (j.val+1)) := by
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem merged (q : ℝ) (hq : 0<q) (h3 : q^3=1/2) :
    HasSum (term 2 1048576 120 coefD10)
      ((3/(14*q^2))*(H9 q + w*H9 (q*w) + w^2*H9 (q*w^2)).re) := by
  have ha := (sumA hq h3).mul_left (-26)
  have hb := (sumB hq h3).mul_left 54
  have hc := (sumC hq h3).mul_left 14
  have hd := ((sumD hq h3 Complex.I (Or.inl rfl)).add
    (sumD hq h3 (-Complex.I) (Or.inr rfl))).mul_left 16
  have he := ((sumE hq h3 Complex.I (Or.inl rfl)).add
    (sumE hq h3 (-Complex.I) (Or.inr rfl))).mul_left 4
  have h := ((((ha.sub hb).sub hc).add hd).add he).mul_left (9/14)
  rw [← expand]
  convert h using 1
  · funext n
    simp only [term, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    have hen := entries ⟨j-1,by omega⟩
    simp only [Nat.sub_add_cancel lo] at hen
    rw [hen]
    push_cast
    ring
  · norm_num [value, Complex.mul_re]
    field_simp
    ring

end Ten

/-- Reduction of D10 to the same two cubic evaluations as D9. -/
theorem d10_of_difference {q : ℝ} (hq : 0 < q) (h3 : q^3 = 1/2)
    (h₁ : H9 (q*w) = H9 (q*w^2))
    (h₂ : H9 q - H9 (q*w) = 14*(Real.pi:ℂ)^2/3) :
    HasSum (term 2 1048576 120 coefD10) (q⁻¹^2*Real.pi^2) := by
  have he : H9 q + w*H9 (q*w) + w^2*H9 (q*w^2) = 14*(Real.pi:ℂ)^2/3 := by
    rw [← h₁]
    linear_combination h₂ + H9 (q*w)*wsum
  have hs := Ten.merged q hq h3
  rw [he, show 14*(Real.pi:ℂ)^2/3 = ((14*Real.pi^2/3:ℝ):ℂ) by push_cast; rfl,
    Complex.ofReal_re] at hs
  convert hs using 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

#print axioms Ten.merged
#print axioms d10_of_difference
end BBP.Evaluations
end

-- D9Blocks.lean
/-! Four packing patterns on the length-120 grid. The two conjugate
Gaussian directions in each pair have the same real coefficient vector. -/
noncomputable section
namespace BBP.Evaluations.Nine
open BBP.Transform

private theorem endpoint {q : ℝ} (hq : 0 < q) (h3 : q^3 = 1/2)
    (k : ℕ) (hk : k=1 ∨ k=2) (l : ℕ) (hl : 0<l)
    (B : ℚ) (hb : |(B:ℝ)⁻¹|<1) (z : ℂ) (g : ℕ → ℚ)
    (hg : ∀ m : ℕ, (z^m).re = (g m : ℝ))
    (hp : z^(3*l)*(1/2:ℂ)^(k*l) = (((B:ℝ)⁻¹:ℝ):ℂ)) :
    HasSum (term 2 B (3*l) (vec k g)) ((P k (z*(q:ℂ)^k)).re/(3*q)) := by
  have he : (z*(q:ℂ)^k)^(3*l) = (((B:ℝ)⁻¹:ℝ):ℂ) := by
    have hc : (q:ℂ)^3 = 1/2 := by rw [← Complex.ofReal_pow, h3]; norm_num
    rw [mul_pow, ← pow_mul, show k*(3*l)=3*(k*l) by ring, pow_mul (q:ℂ), hc]
    exact hp
  have hz : ‖z*(q:ℂ)^k‖ < 1 := by
    by_contra! h
    have e : 1 ≤ ‖z*(q:ℂ)^k‖^(3*l) := one_le_pow₀ h
    rw [← norm_pow, he, Complex.norm_real, Real.norm_eq_abs] at e
    exact (not_le.mpr hb) e
  exact projectBlock k hk q hq h3 z hz g hg (3*l) (by positivity) (dvd_mul_right _ _) B he

private theorem liftVec {L : ℕ} {B : ℚ} {E : ℕ → ℚ} {x : ℝ}
    (p t : ℕ) (hp : 0<p) (ht : 0<t) (hL : 0<L) (hB : B^p = 1048576)
    (hN : t*(p*L) = 120) (h : HasSum (term 2 B L E) x) :
    HasSum (term 2 1048576 120 (pad 2 t (pack B L E))) x := by
  rw [← hB, ← hN, pad_iff 2 _ _ _ ht, funext (pack_term 2 B hL E p)]
  exact group_hasSum hp h

private def start (m : ℕ) : ℚ := if m=0 then 1 else if m=1 then 1 else if m=3 then -2 else 0
private def gauss (m : ℕ) : ℚ := (-4)^(m/4)*start (m%4)
private def small (m : ℕ) : ℚ := (-1/2)^m*gauss m
private def alt (m : ℕ) : ℚ := (-1)^m

private theorem altPow (m : ℕ) : ((-1:ℂ)^m).re = (alt m:ℝ) := by
  rw [show (-1:ℂ) = ((-1:ℝ):ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp [alt]

private theorem fourth (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) :
    (1+z)^4 = -4 := by
  rcases hz with rfl|rfl <;> apply Complex.ext <;>
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im]

private theorem powers (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) (m : ℕ) :
    ((1+z)^m).re = (gauss m:ℝ) := by
  have h : ∀ j : ℕ, j<4 → ((1+z)^j).re = (start j:ℝ) := by
    intro j hj
    rcases hz with rfl|rfl <;> interval_cases j <;>
      norm_num [start, pow_succ, Complex.mul_re, Complex.mul_im]
  conv_lhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, fourth z hz]
  rw [show (-4:ℂ) = ((-4:ℝ):ℂ) by norm_num, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, h _ (Nat.mod_lt _ (by decide)),
    gauss]
  push_cast
  ring

private theorem smallPowers (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) (m : ℕ) :
    ((-(1+z)/2)^m).re = (small m:ℝ) := by
  rw [show (-(1+z)/2) = ((-1/2:ℝ):ℂ)*(1+z) by push_cast; ring, mul_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, powers z hz, small]
  push_cast
  rfl

private theorem dozen (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) :
    (1+z)^(3*4) = -64 := by
  rw [show 3*4 = 4*3 by decide, pow_mul, fourth z hz]
  norm_num

def vA := pad 2 2 (pack 16 12 (vec 1 (fun _ => 1)))
def vB := pad 2 2 (pack 16 12 (vec 1 alt))
def vC := pad 2 4 (pack 16 6 (vec 2 alt))
def vD := pad 2 1 (pack (-4) 12 (vec 2 gauss))
def vE := pad 2 5 (pack (-1024) 12 (vec 1 small))

theorem sumA {q : ℝ} (hq : 0<q) (h3 : q^3=1/2) :
    HasSum (term 2 1048576 120 vA) ((P 1 q).re/(3*q)) := by
  have h := endpoint hq h3 1 (by decide) 4 (by decide) 16 (by norm_num) 1
    (fun _ => 1) (by intro m; simp) (by norm_num)
  simpa only [pow_one, one_mul, vA] using
    liftVec 5 2 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

theorem sumB {q : ℝ} (hq : 0<q) (h3 : q^3=1/2) :
    HasSum (term 2 1048576 120 vB) ((P 1 (-(q:ℂ))).re/(3*q)) := by
  have h := endpoint hq h3 1 (by decide) 4 (by decide) 16 (by norm_num) (-1)
    alt altPow (by norm_num)
  simpa only [pow_one, neg_one_mul, vB] using
    liftVec 5 2 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

theorem sumC {q : ℝ} (hq : 0<q) (h3 : q^3=1/2) :
    HasSum (term 2 1048576 120 vC) ((P 2 (-(q:ℂ)^2)).re/(3*q)) := by
  have h := endpoint hq h3 2 (by decide) 2 (by decide) 16 (by norm_num) (-1)
    alt altPow (by norm_num)
  simpa only [neg_one_mul, vC] using
    liftVec 5 4 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

theorem sumD {q : ℝ} (hq : 0<q) (h3 : q^3=1/2)
    (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) :
    HasSum (term 2 1048576 120 vD) ((P 2 ((1+z)*(q:ℂ)^2)).re/(3*q)) := by
  have h := endpoint hq h3 2 (by decide) 4 (by decide) (-4) (by norm_num)
    (1+z) gauss (powers z hz) (by rw [dozen z hz]; norm_num)
  exact liftVec 10 1 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

theorem sumE {q : ℝ} (hq : 0<q) (h3 : q^3=1/2)
    (z : ℂ) (hz : z=Complex.I ∨ z= -Complex.I) :
    HasSum (term 2 1048576 120 vE) ((P 1 (-(1+z)/2*q)).re/(3*q)) := by
  have h := endpoint hq h3 1 (by decide) 4 (by decide) (-1024) (by norm_num)
    (-(1+z)/2) small (smallPowers z hz)
    (by rw [div_pow, show -(1+z) = (-1:ℂ)*(1+z) by ring, mul_pow, dozen z hz]; norm_num)
  simpa only [pow_one, vE] using
    liftVec 2 5 (by decide) (by decide) (by decide) (by norm_num) (by decide) h

#print axioms sumA
#print axioms sumB
#print axioms sumC
#print axioms sumD
#print axioms sumE
end BBP.Evaluations.Nine
end

-- D9.lean
/-! Exact summation of the printed length-120 block as a cubic projection
of dilogarithms. The last theorem isolates the two additional evaluations
of §18 that identify this projection with a multiple of π². -/
noncomputable section
namespace BBP.Evaluations
open BBP.Transform BBP.Evaluations.Cube

namespace Nine

def q9 : ℝ := ((2:ℝ)^(1/3:ℝ))⁻¹

private def value (q : ℂ) : ℂ :=
  -26*P 1 q - 54*P 1 (-q) - 14*P 2 (-q^2) +
    16*(P 2 ((1+Complex.I)*q^2) + P 2 ((1+(-Complex.I))*q^2)) +
    4*(P 1 (-(1+Complex.I)/2*q) + P 1 (-(1+(-Complex.I))/2*q))

set_option maxHeartbeats 1800000 in
private theorem expand (q : ℂ) :
    value q = H9 q + w^2 * H9 (q*w) + w * H9 (q*w^2) := by
  simp only [value, P, H9, mul_pow, pow_one, ← mul_assoc, neg_mul, sub_eq_add_neg]
  ring

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
private theorem entries :
    ∀ j : Fin 120, coefD9 (j.val+1) = (9/14) *
      (-26*vA (j.val+1) - 54*vB (j.val+1) - 14*vC (j.val+1) +
       32*vD (j.val+1) + 8*vE (j.val+1)) := by
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem merged (q : ℝ) (hq : 0<q) (h3 : q^3=1/2) :
    HasSum (term 2 1048576 120 coefD9)
      ((3/(14*q))*(H9 q + w^2*H9 (q*w) + w*H9 (q*w^2)).re) := by
  have ha := (sumA hq h3).mul_left (-26)
  have hb := (sumB hq h3).mul_left 54
  have hc := (sumC hq h3).mul_left 14
  have hd := ((sumD hq h3 Complex.I (Or.inl rfl)).add
    (sumD hq h3 (-Complex.I) (Or.inr rfl))).mul_left 16
  have he := ((sumE hq h3 Complex.I (Or.inl rfl)).add
    (sumE hq h3 (-Complex.I) (Or.inr rfl))).mul_left 4
  have h := ((((ha.sub hb).sub hc).add hd).add he).mul_left (9/14)
  rw [← expand]
  convert h using 1
  · funext n
    simp only [term, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    have hen := entries ⟨j-1,by omega⟩
    simp only [Nat.sub_add_cancel lo] at hen
    rw [hen]
    push_cast
    ring
  · norm_num [value, Complex.mul_re]
    field_simp
    ring

end Nine

open Nine

/-- Formula 10 reduced to the exact three-point dilogarithm projection. -/
theorem sumD9 : HasSum (term 2 1048576 120 coefD9)
    ((3/(14*q9))*(H9 q9 + w^2*H9 (q9*w) + w*H9 (q9*w^2)).re) := by
  have h3 : q9^3 = 1/2 := by
    unfold q9
    rw [inv_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  exact merged q9 (by unfold q9; positivity) h3

/-- The two exact dilogarithm identities required to finish D9 appear as
explicit hypotheses. This implication uses no numerical comparison. -/
theorem d9_of_difference (h₁ : H9 (q9*w) = H9 (q9*w^2))
    (h₂ : H9 q9 - H9 (q9*w) = 14*(Real.pi:ℂ)^2/3) :
    HasSum (term 2 1048576 120 coefD9) ((2:ℝ)^(1/3:ℝ)*Real.pi^2) := by
  have he : H9 q9 + w^2*H9 (q9*w) + w*H9 (q9*w^2) = 14*(Real.pi:ℂ)^2/3 := by
    rw [← h₁]
    linear_combination h₂ + H9 (q9*w)*wsum
  have hs := sumD9
  rw [he, show 14*(Real.pi:ℂ)^2/3 = ((14*Real.pi^2/3:ℝ):ℂ) by push_cast; rfl,
    Complex.ofReal_re, q9] at hs
  convert hs using 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

#print axioms sumD9
#print axioms d9_of_difference
end BBP.Evaluations
end

