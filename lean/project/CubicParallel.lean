import CubicTable

/-! # The two parallel power series -/
noncomputable section
namespace BBP.Angle
open BBP.Transform BBP.Evaluations Real
open BBP.Dimension (u)
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

theorem weight_abs (s j : ℕ) : |weight s j| ≤ u^s*t^j := by
  have ht := t_pos
  have hu : 0 < u := by unfold u; positivity
  unfold weight
  split
  · exact le_of_eq (abs_of_pos (by positivity))
  rw [abs_zero]
  positivity

theorem p_abs (j : ℕ) : |p j| ≤ 21 := by
  unfold p
  rw [abs_mul]
  split <;> norm_num <;> linarith [abs_sin_le_one (j*(π/4))]

theorem correction_abs (j : ℕ) : |(correction j:ℝ)| ≤ 544 := by
  unfold correction
  split
  · generalize he : j/2%4 = a
    have ha : a < 4 := by omega
    interval_cases a <;> norm_num
  norm_num

theorem d_abs (j : ℕ) : |d j| ≤ 776 := by
  unfold d
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  split <;> norm_num <;> linarith [abs_cos_le_one (j*(π/4)),correction_abs j]

theorem bound (s k j : ℕ) (hk : 0 < k) (a c : ℝ) (ha : |a| ≤ c) :
    ‖weight s j * a / (j:ℝ)^k‖ ≤ u^s*c*t^j := by
  have hu : 0 < u := by unfold u; positivity
  have ht := t_pos
  have hc := le_trans (abs_nonneg a) ha
  by_cases hj : j = 0
  · rw [hj,Nat.cast_zero,zero_pow hk.ne',div_zero,norm_zero]
    positivity
  have hj1 : 1 ≤ (j:ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)^k),abs_mul]
  calc
    _ ≤ |weight s j| * |a| := div_le_self (by positivity) (one_le_pow₀ hj1)
    _ ≤ (u^s*t^j)*c := mul_le_mul (weight_abs _ _) ha (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem summable (s k : ℕ) (hk : 0 < k) {f : ℕ → ℝ} {c : ℝ} (hf : ∀ j, |f j| ≤ c) :
    Summable (fun j : ℕ => weight s j * f j / (j:ℝ)^k) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one t_pos.le lt_one).mul_left (u^s*c))
    (fun j => bound s k j hk _ _ (hf j))

theorem p_shift (s j : ℕ) :
    weight s (j+60) * p (j+60) = (((-1024:ℚ):ℝ)⁻¹)*(weight s j * p j) := by
  have ht : t^60 = (1/2)^10 := by rw [show (60:ℕ)=6*10 by decide,pow_mul,t6]
  have he : sin (((j+60:ℕ):ℝ)*(π/4)) = -sin (j*(π/4)) := by
    rw [show ((j+60:ℕ):ℝ)*(π/4) = (j:ℝ)*(π/4)+(15:ℕ)*π by push_cast; ring,
      sin_add_nat_mul_pi]
    ring
  unfold weight p
  simp only [he,show (j+60)%3=j%3 by omega, show 5 ∣ j+60 ↔ 5 ∣ j by omega,pow_add,ht]
  split <;> push_cast <;> ring

theorem d_period (j : ℕ) : d (j+120) = d j := by
  have he : cos (((j+120:ℕ):ℝ)*(π/4)) = cos (j*(π/4)) := by
    rw [show ((j+120:ℕ):ℝ)*(π/4) = (j:ℝ)*(π/4)+(15:ℕ)*(2*π) by push_cast; ring,
      cos_add_nat_mul_two_pi]
  unfold d correction
  simp only [he,show 5 ∣ j+120 ↔ 5 ∣ j by omega,show 2 ∣ j+120 ↔ 2 ∣ j by omega,
    show (j+120)/2%4=j/2%4 by omega]

theorem d_shift (s j : ℕ) :
    weight s (j+120) * d (j+120) = (((1048576:ℚ):ℝ)⁻¹)*(weight s j * d j) := by
  have ht : t^120 = (1/2)^20 := by rw [show (120:ℕ)=6*20 by decide,pow_mul,t6]
  unfold weight
  rw [d_period,show (j+120)%3=j%3 by omega,pow_add,ht]
  split <;> push_cast <;> ring

private theorem extract {s k L : ℕ} {B : ℚ} {A : ℕ → ℚ} {x c : ℝ} {f : ℕ → ℝ}
    (hk : 0 < k) (hl : 0 < L) (hf : ∀ j, |f j| ≤ c)
    (hp : ∀ j, weight s (j+L) * f (j+L) = (B:ℝ)⁻¹ * (weight s j * f j))
    (ht : ∀ i : Fin L, weight s (i.val+1)*f (i.val+1) = (A (i.val+1) : ℝ))
    (h : HasSum (term k B L A) x) :
    HasSum (fun j : ℕ => weight s j * f j / (j:ℝ)^k) x := by
  have hs := (summable s k hk hf).hasSum
  have h' := seriesBlock (L:=L) (s:=k) (A:=A) (B:=B)
    (c:=fun j => weight s j * f j) hl hk hs hp (by
      intro j hj
      obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
      simpa only [Nat.sub_add_cancel lo] using ht ⟨j-1, by omega⟩)
  exact (h'.unique h) ▸ hs

private theorem scaled {B : ℚ} {N : ℕ} {A : ℕ → ℚ} {x : ℝ}
    (h : HasSum (term 2 B N A) (x*π^2)) :
    HasSum (term 2 B N (fun j => 14/9 * A j)) (14/9*x*π^2) := by
  rw [mul_assoc (14/9:ℝ)]
  refine (h.mul_left (14/9:ℝ)).congr_fun ?_
  intro n
  rw [term,term,mul_left_comm (14/9:ℝ)]
  apply congrArg (fun z : ℝ => ((B:ℝ)⁻¹)^n * z)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  push_cast
  ring

theorem slope_sum {s : ℕ} (hs : s=1 ∨ s=2) :
    HasSum (fun j : ℕ => weight s j * p j / (j:ℝ)) (u^s * π) := by
  rcases hs with rfl|rfl
  · have h := extract (s:=1) (by decide) (by decide) p_abs (p_shift 1) (fun i => by
      rw [(weighted (by decide : 1=1 ∨ 1=2) _).1,(coefficient_table.1 i).1]) r21
    simpa only [pow_one,u] using h
  · have h := extract (s:=2) (by decide) (by decide) p_abs (p_shift 2) (fun i => by
      rw [(weighted (by decide : 2=1 ∨ 2=2) _).1,(coefficient_table.1 i).2]) r22
    simpa only [pow_one,BBP.Second.u2] using h

theorem value_sum {s : ℕ} (hs : s=1 ∨ s=2) :
    HasSum (fun j : ℕ => weight s j * d j / (j:ℝ)^2) (14/9*u^s * π^2) := by
  rcases hs with rfl|rfl
  · have h := extract (s:=1) (by decide) (by decide) d_abs (d_shift 1) (fun i => by
      rw [(weighted (by decide : 1=1 ∨ 1=2) _).2,(coefficient_table.2 i).1]) (scaled d9_sum)
    simpa only [pow_one,u] using h
  · have h := extract (s:=2) (by decide) (by decide) d_abs (d_shift 2) (fun i => by
      rw [(weighted (by decide : 2=1 ∨ 2=2) _).2,(coefficient_table.2 i).2]) (scaled d10_sum)
    simpa only [BBP.Second.u2] using h

#print axioms slope_sum
#print axioms value_sum
end BBP.Angle
end
