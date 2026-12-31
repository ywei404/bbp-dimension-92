import MixRows

/-! ## Scalar periods, grouping and removal of a common dilation -/
namespace BBP.Mix
open BBP.Transform

abbrev Seq := ℕ → ℚ
def Active (f : Seq) : Prop := ∃ j : ℕ, 0 < j ∧ f j ≠ 0

variable {f g : Seq} {N M m : ℕ} {B D : ℚ}

theorem Period.iterate (h : Period f N B) (k : ℕ) : Period f (k*N) (B^k) := by
  intro j hj
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, h _ (by omega), ih, pow_succ]
    simp only [div_eq_mul_inv, mul_inv, mul_assoc]

theorem Period.unique (a : Active f) (h : Period f N B) (g : Period f N D) : B = D := by
  obtain ⟨j,hj,e⟩ := a
  have hh := (h j hj).symm.trans (g j hj)
  rw [div_eq_mul_inv, div_eq_mul_inv] at hh
  exact inv_injective (mul_left_cancel₀ e hh)

theorem Period.cross (a : Active f) (h : Period f N B) (g : Period f M D) :
    B^M = D^N := by
  have hm := g.iterate N
  rw [Nat.mul_comm N M] at hm
  exact Period.unique a (h.iterate M) hm

theorem Period.add (h : Period f N B) (e : Period g N B) : Period (f+g) N B := by
  intro j hj
  simp only [Pi.add_apply,h _ hj,e _ hj,add_div]

theorem Period.scale (h : Period f N B) (a : ℚ) : Period (a • f) N B := by
  intro j hj
  simp only [Pi.smul_apply,smul_eq_mul,h _ hj,mul_div_assoc]

theorem Period.unscale {a : ℚ} (h : Period (a • f) N B) (ha : a ≠ 0) :
    Period f N B := by
  intro j hj
  have e := h j hj
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc] at e
  exact mul_left_cancel₀ ha e

theorem Period.dilate (h : Period f N B) (hm : 0 < m) : Period (dil m f) (m*N) B := by
  intro j hj
  have e := Nat.dvd_add_left (dvd_mul_right m N) (b := j)
  by_cases hd : m ∣ j
  · obtain ⟨a,rfl⟩ := hd
    have ha : 0 < a := Nat.pos_of_mul_pos_left hj
    rw [← Nat.mul_add]
    simp only [dil, pad_at 2 hm, h a ha, mul_div_assoc]
  · simp [dil,pad,e,hd]

theorem Active.dilate (h : Active f) (hm : 0 < m) : Active (dil m f) := by
  obtain ⟨j,hj,hf⟩ := h
  refine ⟨m*j,Nat.mul_pos hm hj,?_⟩
  rw [dil,pad_at 2 hm]
  exact mul_ne_zero (by positivity) hf

theorem Period.remove (h : Period (dil m f) N B) (hm : 0 < m)
    (hn : 0 < N) (hb : B ≠ 0) (a : Active f) :
    ∃ k, 0 < k ∧ N = m*k ∧ Period f k B := by
  obtain ⟨j,hj,hf⟩ := a
  have h0 := h (m*j) (Nat.mul_pos hm hj)
  have hd : m ∣ m*j + N := by
    by_contra hx
    rw [dil, pad, ite_eq_right hx, dil, pad_at 2 hm] at h0
    exact (div_ne_zero (mul_ne_zero (by positivity : (m:ℚ)^2 ≠ 0) hf) hb) h0.symm
  obtain ⟨k,rfl⟩ := (Nat.dvd_add_right (dvd_mul_right m j)).mp hd
  refine ⟨k,Nat.pos_of_mul_pos_left hn,rfl,?_⟩
  intro n hn'
  have he := h (m*n) (Nat.mul_pos hm hn')
  rw [← Nat.mul_add, dil, pad_at 2 hm,dil,pad_at 2 hm,mul_div_assoc] at he
  exact mul_left_cancel₀ (by positivity : (m : ℚ)^2 ≠ 0) he

theorem dil_nested {k : ℕ} (hm : 0 < m) (f : Seq) :
    dil m (dil k f) = dil (m*k) f := by
  funext j
  by_cases hd : m ∣ j
  · obtain ⟨a,rfl⟩ := hd
    rw [dil, pad_at 2 hm]
    simp only [dil,pad,mul_dvd_mul_iff_left hm.ne', Nat.mul_div_mul_left _ _ hm, Nat.cast_mul,mul_pow]
    split <;> ring
  · have hk : ¬ m*k ∣ j := fun hx => hd (dvd_trans (dvd_mul_right _ _) hx)
    simp [dil,pad,hk,hd]

theorem dil_add (m : ℕ) (f g : Seq) :
    dil m (f+g) = dil m f + dil m g := by
  funext j
  simp only [dil,pad,Pi.add_apply]
  split <;> ring

theorem dil_scale (m : ℕ) (a : ℚ) (f : Seq) :
    dil m (a • f) = a • dil m f := by
  funext j
  simp only [dil,pad,Pi.smul_apply,smul_eq_mul]
  split <;> ring

theorem lift_period (h : Period f N B) (hm : 0 < m) (k : ℕ) :
    Period (dil m f) (k*m*N) (B^k) := by
  rw [mul_assoc]
  exact (h.dilate hm).iterate k

theorem transfer {i : Row} (h : Lifts (len i) (base i) N B) (hm : 0 < m) :
    Lifts (len i) (base i) (m*N) B := by
  obtain ⟨k,a,hk,ha,hb,hl⟩ := h
  exact ⟨k,m*a,hk,mul_pos hm ha,hb,by rw [hl]; ring⟩

theorem not_zero {B : ℚ} (hb : 1 < |B|) : B ≠ 0 := by
  intro e
  rw [e,abs_zero] at hb
  norm_num at hb

#print axioms Period.remove
end BBP.Mix
