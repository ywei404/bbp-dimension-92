import MixSingle

/-!
## A finite exact test for the dyadic mixture

The three columns are D1 dilated by two, D2, and the differenced D6.
For every forbidden signed shift modulo 24 a three by three minor of the
shift defect is nonzero. The witness offsets are all at most six.
-/
namespace BBP.Mix

def tri (a b c : ℚ) : Seq :=
  a • dil 2 (seq 0) + b • seq 1 + c • seq 5

abbrev Triple := ℚ × ℚ × ℚ

def col (j : ℕ) : Triple := (dil 2 (seq 0) j, seq 1 j, seq 5 j)
def dot (x : Triple) (a b c : ℚ) : ℚ := x.1 * a + x.2.1 * b + x.2.2 * c
def det (x y z : Triple) : ℚ :=
  x.1 * (y.2.1*z.2.2 - y.2.2*z.2.1) -
  x.2.1 * (y.1*z.2.2 - y.2.2*z.1) +
  x.2.2 * (y.1*z.2.1 - y.2.1*z.1)

private theorem vanish {x y z : Triple} {a b c : ℚ}
    (h : det x y z ≠ 0) (u : dot x a b c = 0)
    (v : dot y a b c = 0) (w : dot z a b c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold dot at *
  unfold det at h
  refine ⟨(mul_eq_zero.mp ?_).resolve_left h,
    (mul_eq_zero.mp ?_).resolve_left h,(mul_eq_zero.mp ?_).resolve_left h⟩
  · linear_combination (y.2.1*z.2.2 - y.2.2*z.2.1)*u +
      (z.2.1*x.2.2 - z.2.2*x.2.1)*v + (x.2.1*y.2.2 - x.2.2*y.2.1)*w
  · linear_combination (y.2.2*z.1 - y.1*z.2.2)*u +
      (z.2.2*x.1 - z.1*x.2.2)*v + (x.2.2*y.1 - x.1*y.2.2)*w
  · linear_combination (y.1*z.2.1 - y.2.1*z.1)*u +
      (z.1*x.2.1 - z.2.1*x.1)*v + (x.1*y.2.1 - x.2.1*y.1)*w

theorem dot_col (j : ℕ) (a b c : ℚ) : dot (col j) a b c = tri a b c j := by
  simp only [dot, col, tri, Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem tri_active {a b c : ℚ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Active (tri a b c) := by
  by_contra hn
  have he (j : ℕ) (hj : 0 < j) : dot (col j) a b c = 0 := by
    rw [dot_col]
    by_contra h0
    exact hn ⟨j,hj,h0⟩
  have hd : det (col 1) (col 2) (col 3) ≠ 0 := by decide +kernel
  obtain ⟨rfl,rfl,rfl⟩ := vanish hd (he 1 (by decide)) (he 2 (by decide)) (he 3 (by decide))
  simp at h

def residue (r : Fin 12) (neg : Bool) : ℚ :=
  if neg then -((2 : ℚ)^r.val) else 2^r.val

def defect (r : Fin 12) (neg : Bool) (j : ℕ) : Triple :=
  let x := col (j+2*r.val)
  let y := col j
  let s := residue r neg
  (s*x.1-y.1,s*x.2.1-y.2.1,s*x.2.2-y.2.2)

private def shifts (r : Fin 12) (neg : Bool) : ℕ × ℕ × ℕ :=
  if neg then
    ![(1,2,3),(1,2,3),(2,3,4),(1,2,4),(1,2,4),(2,3,4),
      (1,2,3),(1,2,3),(1,2,3),(2,3,6),(1,2,4),(1,2,3)] r
  else
    ![(1,2,3),(1,2,3),(1,2,3),(2,3,4),(1,2,3),(1,2,3),
      (1,2,3),(1,2,3),(1,2,3),(1,2,6),(1,4,5),(2,3,4)] r

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

private theorem tests : ∀ (r : Fin 12) (s : Bool),
    (4 ∣ r.val ∧ s = false) ∨ r.val = 6 ∨
    (let (i,j,k) := shifts r s
     0 < i ∧ 0 < j ∧ 0 < k ∧
       det (defect r s i) (defect r s j) (defect r s k) ≠ 0) := by
  decide +kernel

theorem signed_test {a b c : ℚ} (ha : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (r : Fin 12) (s : Bool) (hp : Period (tri a b c) (2*r.val) (residue r s)) :
    (4 ∣ r.val ∧ s = false) ∨ r.val = 6 := by
  rcases tests r s with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  have he (j : ℕ) (hj : 0 < j) : dot (defect r s j) a b c = 0 := by
    have hs : residue r s ≠ 0 := by cases s <;> simp [residue]
    calc
      _ = residue r s * dot (col (j+2*r.val)) a b c - dot (col j) a b c := by
        simp only [dot,defect]
        ring
      _ = 0 := by rw [dot_col, dot_col, hp _ hj, mul_div_cancel₀ _ hs, sub_self]
  generalize shifts r s = t at h
  obtain ⟨i,j,k⟩ := t
  obtain ⟨hi,hj,hk,hd⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := vanish hd (he i hi) (he j hj) (he k hk)
  simp at ha

#print axioms tri_active
#print axioms signed_test
end BBP.Mix
