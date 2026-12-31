import LogGridOdd
import LogGridCRT

/-! # Rational bounds for the two odd projections

Expanding in the offset basis avoids trigonometric interval arithmetic.
After extraction of a common positive radial power all coefficients
are rational. The absolute relative error of the first term in each
positive dilogarithm progression is less than one part in 100000.
-/
noncomputable section
namespace BBP.LogGrid.Test
open Finset BBP.Prime13
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def pos (h a : ℕ) (flip : Bool) (k : ℕ) : ℕ :=
  let b := a * Rank.apart h k % (120*h)
  if flip then (120*h-b) % (120*h) else b

def sg (a k : ℕ) : ℚ := if a=1 then 1 else (-1)^k

def rad (h a : ℕ) (flip : Bool) (ρ : ℝ) (p : CRT.Row) : ℝ :=
  ∑ k ∈ range 120, ((CRT.atQ p k * sg a k : ℚ) : ℝ) * ρ⁻¹^(Rank.apart h k) *
      D h ρ (pos h a flip k)

def F (h x : ℕ) : ℝ :=
  ∑' m : ℕ, (((2:ℝ)^60)⁻¹)^m / ((120*h*m+x:ℕ):ℝ)^2

variable {h x j d : ℕ} {ρ : ℝ}

private theorem F_bound (h : ℕ) (hx : 0 < x) :
    1/(x:ℝ)^2 ≤ F h x ∧ F h x ≤ (100001/100000)/(x:ℝ)^2 := by
  let r : ℝ := (2^60)⁻¹
  have hr : 0 ≤ r := by unfold r;norm_num
  have hg : r < 1 := by unfold r;norm_num
  let f (m : ℕ) := r^m / ((120*h*m+x:ℕ):ℝ)^2
  have hs := (hasSum_geometric_of_lt_one hr hg).div_const ((x:ℝ)^2)
  have h0 (m) : 0 ≤ f m := by unfold f;positivity
  have hle (m : ℕ) : f m ≤ r^m/(x:ℝ)^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
    omega
  have hf := Summable.of_nonneg_of_le h0 hle hs.summable
  constructor
  · have hk := hf.le_tsum 0 (fun i _ => h0 i)
    simpa [f,r,F] using hk
  · unfold F
    refine (hf.tsum_le_tsum hle hs.summable).trans ?_
    rw [hs.tsum_eq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold r
    norm_num

def factor (h j x d : ℕ) : ℚ := 2^((j+d)/(2*h)) / 2^(x/(2*h))

theorem reduce (hp : 0 < ρ) (he : ρ^(2*h) = 1/2)
    (hx : x%(2*h) = (j+d)%(2*h)) :
    ρ⁻¹^j * D h ρ x = ρ^d * (factor h j x d : ℝ) * F h x := by
  have hr : ρ^x * ρ^((2*h)*((j+d)/(2*h))) =
      ρ^(j+d) * ρ^((2*h)*(x/(2*h))) := by
    rw [← pow_add,← pow_add]
    congr 1
    have h1 := Nat.mod_add_div x (2*h)
    have h2 := Nat.mod_add_div (j+d) (2*h)
    omega
  rw [pow_mul ρ (2*h),pow_mul ρ (2*h),he,pow_add,div_pow,div_pow,one_pow,one_pow] at hr
  change ρ⁻¹^j * (ρ^x * F h x) = _
  rw [← mul_assoc,inv_pow]
  congr 1
  rw [factor]
  push_cast
  field_simp at hr ⊢
  linear_combination hr

def rational (h a d : ℕ) (flip : Bool) (p : CRT.Row) (k : ℕ) : ℚ :=
  let i := pos h a flip k
  CRT.atQ p k * sg a k * factor h (Rank.apart h k) i d / (i:ℚ)^2

def lower (r : ℚ) := if 0 ≤ r then r else (100001/100000)*r
def upper (r : ℚ) := if 0 ≤ r then (100001/100000)*r else r

private theorem entry (hp : 0 < ρ) (he : ρ^(2*h) = 1/2)
    (hx : 0 < x) (hr : x%(2*h) = (j+d)%(2*h)) (q : ℚ) :
    ρ^d * (lower (q * factor h j x d / (x:ℚ)^2) : ℝ) ≤ (q:ℝ)*ρ⁻¹^j * D h ρ x ∧
    (q:ℝ)*ρ⁻¹^j * D h ρ x ≤ ρ^d * (upper (q * factor h j x d / (x:ℚ)^2) : ℝ) := by
  let v := q * factor h j x d / (x:ℚ)^2
  let t := (x:ℝ)^2 * F h x
  obtain ⟨hl,hu⟩ := F_bound h hx
  have ht : 1 ≤ t := (div_le_iff₀' (by positivity)).mp hl
  have ht' : t ≤ 100001/100000 := (le_div_iff₀' (by positivity)).mp hu
  have hm : (q:ℝ)*ρ⁻¹^j * D h ρ x = ρ^d * (t * (v:ℝ)) := by
    rw [mul_assoc,reduce hp he hr]
    unfold t v
    push_cast
    field_simp
  rw [hm]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity)
  · change (lower v : ℝ) ≤ _
    unfold lower
    split
    next hv => exact le_mul_of_one_le_left (by exact_mod_cast hv) ht
    next hv =>
      push_cast
      exact mul_le_mul_of_nonpos_right ht' (by exact_mod_cast le_of_not_ge hv)
  · change _ ≤ (upper v : ℝ)
    unfold upper
    split
    next hv =>
      push_cast
      exact mul_le_mul_of_nonneg_right ht' (by exact_mod_cast hv)
    next hv =>
      have hv' : (v:ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hv
      simpa using mul_le_mul_of_nonpos_right ht hv'

def sumQ (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => sumQ f n + f n

theorem sumQ_eq (f : ℕ → ℚ) (n : ℕ) : (sumQ f n : ℝ) = ∑ k ∈ range n, (f k : ℝ) := by
  induction n with
  | zero => simp [sumQ]
  | succ n ih => rw [sumQ,Rat.cast_add,ih,sum_range_succ]

def indices (h a d : ℕ) (flip : Bool) : Bool :=
  (List.range 120).all fun k =>
    decide (0 < pos h a flip k ∧ pos h a flip k % (2*h) = (Rank.apart h k + d) % (2*h))

def checked (h a d : ℕ) (flip : Bool) (p : CRT.Row) (l u : ℚ) :=
  let c := rational h a d flip p
  decide (l ≤ sumQ (fun k => lower (c k)) 120 ∧ sumQ (fun k => upper (c k)) 120 ≤ u)

theorem bounds {a : ℕ} {flip : Bool} {p : CRT.Row} {l u : ℚ}
    (hp : 0 < ρ) (he : ρ^(2*h) = 1/2)
    (hi : indices h a d flip = true) (hc : checked h a d flip p l u = true) :
    ρ^d * (l:ℝ) ≤ rad h a flip ρ p ∧ rad h a flip ρ p ≤ ρ^d * (u:ℝ) := by
  unfold indices at hi
  unfold checked at hc
  simp only [decide_eq_true_eq] at hc
  let c := rational h a d flip p
  have hk (k) (hk : k ∈ range 120) := of_decide_eq_true
    (List.all_eq_true.mp hi k (List.mem_range.mpr (mem_range.mp hk)))
  obtain ⟨hl,hu⟩ := hc
  have h₁ : (l:ℝ) ≤ (sumQ (fun k => lower (c k)) 120 : ℝ) := by exact_mod_cast hl
  have h₂ : (sumQ (fun k => upper (c k)) 120 : ℝ) ≤ (u:ℝ) := by exact_mod_cast hu
  constructor
  · refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ ρ^d)).trans ?_
    rw [sumQ_eq,mul_sum]
    exact sum_le_sum fun k hz => (entry hp he (hk k hz).1 (hk k hz).2 _).1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ ρ^d))
    rw [sumQ_eq,mul_sum]
    exact sum_le_sum fun k hz => (entry hp he (hk k hz).1 (hk k hz).2 _).2

#print axioms bounds
end BBP.LogGrid.Test
end
