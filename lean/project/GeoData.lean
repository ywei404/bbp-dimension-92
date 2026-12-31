import GeoSmooth

/-! # Complex points and relative pairs for the smooth model -/
noncomputable section
namespace BBP.Geometry
open Set Filter Topology

def f (x : ℂ) : ℂ := x*(1-x)
abbrev Base (z : ℂ) := {p : ℂ × ℂ // z*p.1*p.2 ≠ 1}
abbrev Y (z : ℂ) := {p : Base z × (ℂ × ℂ) // p.2.1*p.2.2 = f p.1.val.1}
abbrev C₀ (z : ℂ) := {p : Base z // f p.val.1 = 0}
abbrev R (z : ℂ) := {p : Y z // f p.val.1.val.1 = 0}
abbrev Chart (z : ℂ) := {p : Y z // p.val.2.1 ≠ 0}
abbrev Cross := {p : ℂ × ℂ // p.1*p.2 = 0}
abbrev Star := {x : ℂ // x ≠ 0}

variable {z : ℂ}
def proj (p : Y z) : Base z := p.val.1
def T (p : Y z) : Prop := f p.val.1.val.2 = 0
def bdry (p : Y z) : Prop := T p ∨ f (proj p).val.1 = 0

def SectionData (z : ℂ) : Prop :=
  ∃ s : Base z → Y z, Continuous s ∧ Function.RightInverse s proj ∧
    ∀ p, (s p).val.2 = (1,f p.val.1)

def CrossData (z : ℂ) : Prop :=
  (∃ e : R z ≃ₜ (C₀ z × Cross), ∀ p,
    (e p).1.val = proj p.val ∧ (e p).2.val = p.val.val.2 ∧
    (T p.val ↔ f (e p).1.val.val.2 = 0)) ∧
  ∃ H : unitInterval × Cross → Cross, Continuous H ∧
    (∀ p, H (0,p) = p) ∧ ∀ p, (H (1,p)).val = (1,0)

def ProductData (z : ℂ) : Prop :=
  ∃ e : Chart z ≃ₜ (Base z × Star), ∀ p,
    (e p).1 = proj p.val ∧ (e p).2.val = p.val.val.2.1 ∧
    (bdry p.val ↔ f (e p).1.val.2 = 0 ∨ f (e p).1.val.1 = 0)

abbrev Patch (V : Set (Base z)) (chart : Bool) :=
  {p : Y z // proj p ∈ V ∧ (chart = true → p.val.2.1 ≠ 0)}

/-- A homotopy from the identity to a map into the boundary, as the
parameter runs from one to zero. It preserves both boundary components. -/
def Contracts (V : Set (Base z)) (chart : Bool) : Prop :=
  ∃ H : unitInterval × Patch V chart → Patch V chart, Continuous H ∧
    (∀ p, H (1,p) = p) ∧
    (∀ p, f (proj (H (0,p)).val).val.1 = 0) ∧
    ∀ a p, (T (H (a,p)).val ↔ T p.val) ∧
      (f (proj p.val).val.1 = 0 → f (proj (H (a,p)).val).val.1 = 0)

/-- The inclusion is the identity over the complement of the divisor.
At each point of the divisor the two relative pairs contract on a
cofinal family of neighborhoods. -/
def LocalData (z : ℂ) : Prop :=
  (∀ p : Y z, f (proj p).val.1 ≠ 0 → p.val.2.1 ≠ 0) ∧
  ∀ p : Base z, f p.val.1 = 0 → ∀ W ∈ 𝓝 p,
    ∃ V ∈ 𝓝 p, V ⊆ W ∧ Contracts V false ∧ Contracts V true

structure SmoothPairData (z : ℂ) : Prop where
  smooth : Algebra.Smooth ℂ (CoordinateRing false z) ∧ Algebra.Smooth ℂ (CoordinateRing true z)
  section_map : SectionData z
  cross : CrossData z
  product : ProductData z
  local_retraction : LocalData z
end BBP.Geometry
end

