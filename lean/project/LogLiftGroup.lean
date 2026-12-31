import LogLiftField

/-! # Finitely generated groups of fourth powers

Taking fourth powers kills precisely the possible torsion. In additive
notation the resulting group is a finite free ℤ-module, on which we
can choose logarithms independently on a basis.
-/

noncomputable section
namespace BBP.Abel.LogLift
open Complex
set_option maxHeartbeats 2400000

abbrev A := Additive ℂˣ

def val (x : A) : ℂ := x.toMul.val

theorem val_ne (x : A) : val x ≠ 0 := x.toMul.ne_zero

theorem val_inj : Function.Injective val := by
  intro x y h
  exact Additive.toMul.injective (Units.ext h)

theorem val_zero : val 0 = 1 := rfl
theorem val_add (x y : A) : val (x+y) = val x * val y := rfl
theorem val_sub (x y : A) : val (x-y) = val x / val y :=
  (eq_div_iff (val_ne y)).mpr (by rw [← val_add,sub_add_cancel])

theorem val_nsmul (n : ℕ) (x : A) : val (n • x) = val x ^ n :=
  Units.val_pow_eq_pow_val x.toMul n

theorem val_zsmul (n : ℤ) (x : A) : val (n • x) = val x ^ n :=
  Units.val_zpow_eq_zpow_val x.toMul n

def gen (z : ℂ) : A :=
  if hz : z ≠ 0 then Additive.ofMul (Units.mk0 z hz ^ 4) else 0

theorem gen_val {z : ℂ} (hz : z ≠ 0) : val (gen z) = z^4 := by
  rw [gen, dite_eq_left hz]
  exact Units.val_pow_eq_pow_val (Units.mk0 z hz) 4

def powers (S : Finset ℂ) : Submodule ℤ A :=
  Submodule.span ℤ (gen '' (S : Set ℂ))

theorem powers_finite (S : Finset ℂ) : Module.Finite ℤ (powers S) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (S.finite_toSet.image gen))

theorem fourth_power {u : ℂ} {S : Finset ℂ} (hs : ∀ z ∈ S, z ∈ log_field u)
    {x : A} (hx : x ∈ powers S) :
    ∃ w : ℂ, w ∈ log_field u ∧ val x = w^4 := by
  refine Submodule.span_induction
    (p := fun y _ => ∃ w : ℂ, w ∈ log_field u ∧ val y = w^4) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨z,hz,rfl⟩
    by_cases h : z ≠ 0
    · exact ⟨z,hs z hz,gen_val h⟩
    · exact ⟨1,one_mem _,by rw [gen,dite_eq_right h,val_zero,one_pow]⟩
  · exact ⟨1,one_mem _,by rw [val_zero,one_pow]⟩
  · rintro x y _ _ ⟨w,hw,h⟩ ⟨v,hv,e⟩
    exact ⟨w*v,mul_mem hw hv,by rw [val_add,h,e,mul_pow]⟩
  · rintro n x _ ⟨w,hw,h⟩
    refine ⟨w^n, zpow_mem hw n, ?_⟩
    rw [val_zsmul,h,← zpow_natCast,← zpow_natCast (w^n),← zpow_mul,← zpow_mul,mul_comm]

theorem powers_torsionFree {u : ℂ} (hu : u^3 = 2) {S : Finset ℂ}
    (hs : ∀ z ∈ S, z ∈ log_field u) :
    Module.IsTorsionFree ℤ (powers S) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro n x h
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  have hp : n.natAbs • x = 0 := by
    cases n with
    | ofNat n => simpa using h
    | negSucc n =>
      rw [Int.negSucc_eq, neg_smul, neg_eq_zero] at h
      change (n+1) • x = 0
      exact_mod_cast h
  obtain ⟨w,hw,he⟩ := fourth_power hs x.property
  have hz : w^(4*n.natAbs) = 1 := by
    rw [pow_mul,← he,← val_nsmul]
    exact (congrArg (fun y : powers S => val y.val) hp).trans val_zero
  apply Subtype.ext
  apply val_inj
  exact he.trans (log_field_fourth hu hw (by positivity) hz)

/-- Exponentiation as a linear map on additive groups. -/
def exponential : ℂ →ₗ[ℤ] A :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun z => Additive.ofMul (Units.mk0 (exp z) (exp_ne_zero z))
    map_zero' := val_inj exp_zero
    map_add' := fun z w => val_inj (exp_add z w) }

theorem exists_lift (P : Submodule ℤ A) [Module.Free ℤ P] :
    ∃ l : P →ₗ[ℤ] ℂ, ∀ x : P, exp (l x) = val x.val := by
  let b := Module.Free.chooseBasis ℤ P
  let s := fun i => log (val (b i).val)
  let l := b.constr ℤ s
  have he : exponential.comp l = P.subtype := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply]
    dsimp only [l]
    rw [Module.Basis.constr_basis]
    exact val_inj (exp_log (val_ne (b i).val))
  exact ⟨l,fun x => congrArg val (DFunLike.congr_fun he x)⟩

#print axioms powers_torsionFree
#print axioms exists_lift

end BBP.Abel.LogLift
