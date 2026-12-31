import LogLiftGroup

/-! # A common logarithmic splitting for any finite calculation

We lift the fourth powers and divide by four. A discrepancy of an
integral multiple of 2πi for the fourth power then becomes a multiple
of πi/2 in the original coordinates.
-/

noncomputable section
namespace BBP.Abel
open Complex
set_option maxHeartbeats 2400000

namespace LogLift
variable (P : Submodule ℤ A)

abbrev domain (z : ℂ) : Prop := ∃ x : P, val x.val = z^4

theorem witness {z : ℂ} (h : domain P z) : val h.choose.val = z^4 :=
  h.choose_spec

def lift (l : P →ₗ[ℤ] ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : domain P z then l h.choose / 4 else 0

theorem lift_eq (l : P →ₗ[ℤ] ℂ) (z : ℂ) (x : P) (h : val x.val = z^4) :
    lift P l z = l x / 4 := by
  classical
  have hz : domain P z := ⟨x,h⟩
  have e : hz.choose = x := Subtype.ext (val_inj ((witness P hz).trans h.symm))
  rw [lift,dite_eq_left hz,e]

private theorem ne {z : ℂ} (h : domain P z) : z ≠ 0 := by
  intro hz
  apply val_ne h.choose.val
  rw [witness P h,hz]
  norm_num

private theorem mul {z w : ℂ} {x y : P} (hz : val x.val = z^4) (hw : val y.val = w^4) :
    val (x+y : P).val = (z*w)^4 := by
  change val (x.val+y.val) = _
  rw [val_add,hz,hw,mul_pow]

def toLogs (l : P →ₗ[ℤ] ℂ) (hl : ∀ x : P, exp (l x) = val x.val) : Logs where
  G := domain P
  s := lift P l
  neg_one := ⟨0,by change val 0 = _;rw [val_zero];norm_num⟩
  ne := fun h => ne P h
  mul := by
    rintro z w ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,mul P hx hy⟩
  div := by
    rintro z w ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨x-y,?_⟩
    change val (x.val-y.val) = _
    rw [val_sub,hx,hy,div_pow]
  add := by
    rintro z w ⟨x,hx⟩ ⟨y,hy⟩
    rw [lift_eq P l _ x hx,lift_eq P l _ y hy,lift_eq P l _ (x+y) (mul P hx hy),
      map_add,add_div]
  lifting := by
    rintro z ⟨x,hx⟩
    have hz : z ≠ 0 := ne P ⟨x,hx⟩
    have he : exp (4 * log z) = exp (l x) := by
      have h := Complex.exp_natCast_mul 4 (log z)
      rw [hl,hx]
      simpa only [Nat.cast_ofNat, exp_log hz] using h
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    refine ⟨n,?_⟩
    rw [lift_eq P l z x hx,T]
    linear_combination hn / 4

end LogLift

open LogLift in
/-- One splitting works at every nonzero element of the finite input set. -/
theorem logs_exist (u : ℂ) (hu : u^3 = 2) (S : Finset ℂ)
    (hs : ∀ z ∈ S, z ∈ log_field u) :
    ∃ L : Logs, ∀ z ∈ S, z ≠ 0 → L.G z := by
  let := powers_finite S
  let := powers_torsionFree hu hs
  obtain ⟨l,hl⟩ := exists_lift (powers S)
  refine ⟨toLogs _ l hl,?_⟩
  intro z hz h0
  have h : gen z ∈ powers S := Submodule.subset_span ⟨z,hz,rfl⟩
  exact ⟨⟨gen z,h⟩,gen_val h0⟩

#print axioms logs_exist
end BBP.Abel
