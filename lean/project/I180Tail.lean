import I180Defs
noncomputable section
namespace BBP.I180
open Complex BBP.Abel BBP.Evaluations BBP.Evaluations.Nine
open scoped ComplexConjugate
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- The term of index zero vanishes. Split the remaining series after
indices 1 through 180. The geometric majorant starts at index 181. -/
theorem truncation {j : ℕ} (hj : j ≠ 0) {z s : ℂ} (hz : ‖z‖ ≤ 9/10)
    (hs : HasSum (fun n : ℕ => z^n / (n:ℂ)^j) s) :
    ‖s - cut j z‖ ≤ err j := by
  let f : ℕ → ℂ := fun n => z^n / (n:ℂ)^j
  let c := (9/10 : ℝ)^181 / 181^j
  have ht : HasSum (fun n => f (n+181)) (s - cut j z) := by
    have h := (hasSum_nat_add_iff' (f := f) 181).mpr hs
    rw [Finset.sum_range_succ' f 180, show f 0 = 0 by simp [f,hj], add_zero] at h
    exact h
  have hg := (hasSum_geometric_of_lt_one (show 0 ≤ (9/10:ℝ) by norm_num)
    (by norm_num)).mul_left c
  have bound (n : ℕ) : ‖f (n+181)‖ ≤ c * (9/10)^n := by
    simp only [f,norm_div,norm_pow,Complex.norm_natCast]
    calc
      _ ≤ (9/10:ℝ)^(n+181)/181^j := by
        refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg z) hz (n+181))
          (by positivity) (pow_le_pow_left₀ (show (0:ℝ) ≤ 181 by norm_num) ?_ j)
        exact_mod_cast (show 181 ≤ n + 181 by omega)
      _ = c * (9/10)^n := by rw [pow_add]; unfold c; ring
  have ha := Summable.of_norm_bounded hg.summable bound
  calc
    _ = ‖∑' n : ℕ, f (n+181)‖ := by rw [ht.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖f (n+181)‖ := norm_tsum_le_tsum_norm ha.norm
    _ ≤ ∑' n : ℕ, c*(9/10)^n := ha.norm.tsum_le_tsum bound hg.summable
    _ = c*(1-9/10)⁻¹ := hg.tsum_eq
    _ = err j := by unfold err c; rw [div_mul_eq_div_div, div_eq_mul_inv _ (1-9/10)]

theorem log_tail {z : ℂ} (hz : ‖z‖ ≤ 9/10) :
    ‖log (1-z) - -cut 1 z‖ ≤ err 1 := by
  rw [← norm_neg, neg_sub, sub_eq_add_neg, add_comm, ← sub_eq_add_neg]
  exact truncation (by decide : 1 ≠ 0) hz (by
    simpa only [pow_one] using hasSum_taylorSeries_neg_log (hz.trans_lt (by norm_num)))

theorem li2_tail {z : ℂ} (hz : ‖z‖ ≤ 9/10) :
    ‖li2 z - cut 2 z‖ ≤ err 2 :=
  truncation (by decide) hz (li2_sum (hz.trans_lt (by norm_num)))

private theorem arguments {x : ℂ} (hx : x^3 = 1/2) :
    ‖x‖ ≤ 9/10 ∧ ‖-x‖ ≤ 9/10 ∧ ‖-x^2‖ ≤ 9/10 ∧
    ‖(1+I)*x^2‖ ≤ 9/10 ∧ ‖(1-I)*x^2‖ ≤ 9/10 ∧
    ‖-(1+I)/2*x‖ ≤ 9/10 ∧ ‖-(1-I)/2*x‖ ≤ 9/10 := by
  have h3 : ‖x‖^3 = 1/2 := by rw [← norm_pow,hx]; norm_num
  have h : ‖x‖ ≤ 81/100 := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by norm_num)
    rw [h3]
    norm_num
  have a : ‖x‖ ≤ 9/10 := by linarith
  have b : ‖-x^2‖ ≤ 9/10 := by rw [norm_neg,norm_pow]; nlinarith [norm_nonneg x]
  have hs {z : ℂ} (hz : ‖z‖^2 = 2) : ‖z*x^2‖ ≤ 9/10 := by
    have e : ‖z*x^2‖^2 = ‖x‖ := by
      rw [norm_mul,norm_pow,mul_pow,hz]
      linear_combination 2*‖x‖*h3
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    rw [e]
    linarith
  have hl {z : ℂ} (hz : ‖z‖^2 = 2) : ‖-z/2*x‖ ≤ 9/10 := by
    rw [norm_mul,norm_div,norm_neg]
    norm_num
    have : ‖z‖ ≤ 2 := by nlinarith
    nlinarith [norm_nonneg x]
  exact ⟨a,by simpa only [norm_neg] using a,b,hs small_a,hs small_b,hl small_a,hl small_b⟩

private theorem normA {a b : ℂ} {r s : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) :
    ‖a+b‖ ≤ r+s := (norm_add_le a b).trans (add_le_add ha hb)

private theorem normS {a b : ℂ} {r s : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ s) :
    ‖a-b‖ ≤ r+s := (norm_sub_le a b).trans (add_le_add ha hb)

private theorem normM (n : ℕ) {a : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) :
    ‖(n:ℂ)*a‖ ≤ (n:ℝ)*r := by
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ha (by positivity)

private theorem normSeven {x : ℂ} (hx : x^3 = 1/2) {f : ℂ → ℂ} {r : ℝ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ 9/10 → ‖f z‖ ≤ r) (a b c d e : ℕ) :
    ‖-(a:ℂ)*f x - b*f (-x) - c*f (-x^2) +
      d*(f ((1+I)*x^2) + f ((1-I)*x^2)) +
      e*(f (-(1+I)/2*x) + f (-(1-I)/2*x))‖ ≤
    ((a:ℝ)+b+c+2*d+2*e)*r := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := arguments hx
  have h : ‖-(a:ℂ)*f x‖ ≤ (a:ℝ)*r := by
    rw [neg_mul,norm_neg]
    exact normM a (hf x h₁)
  have hu := normS (normS h (normM b (hf _ h₂))) (normM c (hf _ h₃))
  have hv := normM d (normA (hf _ h₄) (hf _ h₅))
  have hw := normM e (normA (hf _ h₆) (hf _ h₇))
  exact le_trans (normA (normA hu hv) hw) (by apply le_of_eq; ring)

theorem tailG {x : ℂ} (hx : x^3 = 1/2) :
    ‖G 1 x - sumG x‖ ≤ 288*err 1 := by
  let f : ℂ → ℂ := fun z => log (1-z) - -cut 1 z
  have h := normSeven hx (f := f) (r := err 1)
    (fun _ hz => log_tail hz) 52 108 56 16 20
  have he : G 1 x - sumG x = weighted f x := by
    unfold G sumG weighted f
    simp only [pow_one]
    ring
  rw [he]
  norm_num only [Nat.cast_ofNat] at h
  exact le_trans h (by apply le_of_eq; ring)

theorem tailT {x : ℂ} (hx : x^3 = 1/2) :
    ‖orbitT x - sumT x‖ ≤ 1340*err 2 := by
  let f : ℂ → ℂ := fun z => 9*(li2 z - cut 2 z) - (li2 (z^3) - cut 2 (z^3))
  have hf (z : ℂ) (hz : ‖z‖ ≤ 9/10) : ‖f z‖ ≤ 10*err 2 := by
    have h3 : ‖z^3‖ ≤ 9/10 := by
      rw [norm_pow]
      exact (pow_le_of_le_one (norm_nonneg _) (hz.trans (by norm_num)) (by decide)).trans hz
    have h := normS (normM 9 (li2_tail hz)) (li2_tail h3)
    norm_num only [Nat.cast_ofNat] at h
    exact le_trans h (by apply le_of_eq; ring)
  have h := normSeven hx hf 26 54 14 16 4
  have he : orbitT x - sumT x = sevenC x f := by
    unfold orbitT H9 Cstar sumT sevenC f
    ring
  rw [he]
  norm_num only [Nat.cast_ofNat] at h
  exact le_trans h (by apply le_of_eq; ring)

/-- Conjugation follows from the convergent series on the unit disc.
This avoids a separate choice of logarithm for the conjugate arguments. -/
private theorem log_conj_disc {z : ℂ} (hz : ‖z‖ ≤ 9/10) :
    conj (log (1-z)) = log (1-conj z) := by
  have he : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  have hc : ‖conj z‖ < 1 := by simpa using he
  have h : conj (-log (1-z)) = -log (1-conj z) := by
    rw [← (hasSum_taylorSeries_neg_log he).tsum_eq,
      ← (hasSum_taylorSeries_neg_log hc).tsum_eq, Complex.conj_tsum]
    simp
  simpa only [map_neg, neg_inj] using h

theorem realG {x : ℝ} (hx : x^3 = 1/2) :
    (G 1 (x:ℂ)).im = 0 := by
  have hx' : (x:ℂ)^3 = 1/2 := by rw [← ofReal_pow, hx]; norm_num
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := arguments hx'
  apply Complex.conj_eq_iff_im.mp
  unfold G weighted
  simp only [pow_one, map_add, map_sub, map_mul, map_neg,
    map_ofNat, log_conj_disc h₁, log_conj_disc h₂, log_conj_disc h₃,
    log_conj_disc h₄, log_conj_disc h₅, log_conj_disc h₆, log_conj_disc h₇,
    conj_ofReal, map_pow, map_one, conj_I, map_div₀]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

#print axioms truncation
#print axioms log_tail
#print axioms li2_tail
#print axioms tailG
#print axioms tailT
#print axioms realG
end BBP.I180
end
