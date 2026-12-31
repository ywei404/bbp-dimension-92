import Germ

/-!
# Evaluation of the coefficient arrays

On the subspace of summable arrays evaluation at one is the sum over all
radix and exponent pairs. We choose a linear extension to the ambient
space only so that its kernel can be intersected with a catalogue span.
No value on a nonsummable array is used.
-/

noncomputable section
namespace BBP.Formal94
open BBP.Transform

def convergent : Submodule ℚ Series where
  carrier := {f | Summable fun z => (f z : ℝ)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change Summable (fun z => (f z : ℝ)) at hf
    change Summable (fun z => (g z : ℝ)) at hg
    change Summable (fun z => ((f + g) z : ℝ))
    simpa only [Pi.add_apply, Rat.cast_add] using hf.add hg
  smul_mem' := by
    intro a f hf
    change Summable (fun z => (f z : ℝ)) at hf
    change Summable (fun z => ((a • f) z : ℝ))
    simpa only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul] using hf.mul_left (a : ℝ)

def evalOn : convergent →ₗ[ℚ] ℝ where
  toFun f := ∑' z, (f.val z : ℝ)
  map_add' := by
    intro f g
    have hf : Summable (fun z => (f.val z : ℝ)) := f.property
    have hg : Summable (fun z => (g.val z : ℝ)) := g.property
    simp only [Submodule.coe_add, Pi.add_apply, Rat.cast_add]
    exact hf.tsum_add hg
  map_smul' := by
    intro a f
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      Rat.cast_mul, Rat.smul_def, tsum_mul_left]

/-- Only the restriction to the summable submodule has analytic meaning. -/
def eval : Series →ₗ[ℚ] ℝ := Classical.choose (LinearMap.exists_extend evalOn)

theorem eval_sum {f : Series} {x : ℝ} (h : HasSum (fun z => (f z : ℝ)) x) :
    eval f = x := by
  have he : eval.comp convergent.subtype = evalOn :=
    Classical.choose_spec (LinearMap.exists_extend evalOn)
  let y : convergent := ⟨f, h.summable⟩
  calc
    eval f = evalOn y := LinearMap.congr_fun he y
    _ = x := h.tsum_eq

/-- A one-based offset and a zero-based block number together index all
natural numbers exactly once. -/
private def flatten {L : ℕ} (hL : 0 < L) :
    (ℕ × ↥(Finset.Icc 1 L)) ≃ ℕ where
  toFun p := L * p.1 + p.2.val - 1
  invFun r := (r / L, ⟨r % L + 1, Finset.mem_Icc.mpr ⟨by omega, Nat.mod_lt r hL⟩⟩)
  left_inv := by
    rintro ⟨n, j⟩
    obtain ⟨hj, he⟩ := Finset.mem_Icc.mp j.property
    have hr : j.val - 1 < L := by omega
    have key : L*n+j.val-1 = (j.val-1)+L*n := by omega
    apply Prod.ext
    · change (L*n+j.val-1) / L = n
      rw [key, Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt hr, zero_add]
    · apply Subtype.ext
      change (L*n+j.val-1) % L + 1 = j.val
      rw [key, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.sub_add_cancel hj]
  right_inv := by
    intro r
    change L * (r/L) + (r%L + 1) - 1 = r
    rw [← add_assoc, Nat.div_add_mod, Nat.add_sub_cancel]

/-- Absolute summability is established before grouping the coefficients. -/
theorem germ_sum (c : ℚ) {b : ℕ} {D : ℚ} {L : ℕ} {A : ℕ → ℚ} {x : ℝ}
    (hb : 0 < b) (hD : 1 < |D|) (hL : 0 < L) (hs : HasSum (term 1 D L A) x) :
    HasSum (fun z => (germ c b D L A z : ℝ)) x := by
  let F : ℕ × ↥(Finset.Icc 1 L) → ℝ :=
    fun p => ((D : ℝ)⁻¹)^p.1 * (A p.2.val : ℝ) / ((L*p.1+p.2.val : ℕ) : ℝ)
  have hq : Summable (fun n : ℕ => ((D : ℝ)⁻¹)^n) := by
    apply summable_geometric_of_norm_lt_one
    rw [norm_inv, Real.norm_eq_abs]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hD)
  have ha : Summable (fun j : ↥(Finset.Icc 1 L) => (A j.val : ℝ)) := Summable.of_finite
  have hf : Summable F := by
    refine Summable.of_norm_bounded (hq.norm.mul_norm ha.norm) ?_
    rintro ⟨n,j⟩
    have hj := (Finset.mem_Icc.mp j.property).1
    have one : 1 ≤ L*n+j.val := by omega
    unfold F
    rw [norm_div]
    apply div_le_self (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast one
  have fib (n : ℕ) : HasSum (fun j => F (n,j)) (term 1 D L A n) := by
    convert hasSum_fintype (fun j => F (n,j)) using 1
    unfold term F
    simp only [pow_one, Finset.mul_sum, ← mul_div_assoc]
    exact (Finset.sum_coe_sort _ (fun j => ((D : ℝ)⁻¹)^n * (A j : ℝ) /
      ((L*n+j : ℕ) : ℝ))).symm
  have hsF : HasSum F x :=
    hf.hasSum_iff.mpr ((hf.hasSum.prod_fiberwise fib).unique hs)
  refine ((grid_inj c hb hL).hasSum_iff ?_).mp ?_
  · intro z hz
    rw [germ_off c b D L A z hz, Rat.cast_zero]
  refine (flatten hL).hasSum_iff.mp (hsF.congr_fun ?_)
  rintro ⟨n, j⟩
  change (germ c b D L A (grid c b L (L*n+j.val-1)) : ℝ) = F (n,j)
  rw [germ_at c D A hb hL n j.val j.property]
  simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_inv, Rat.cast_natCast, F]

#print axioms eval_sum
#print axioms germ_sum

end BBP.Formal94
end

