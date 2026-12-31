import SharpBasis

/-!
# Admissibility of paired Taylor coefficients

Angles are in radians. All conditions on the Taylor sequence start at
one, so no recurrence at zero is assumed in the necessity argument.
-/

noncomputable section
namespace BBP.Pairs
open Real

def theta (β δ : ℝ) := π/2 - β - δ
def psi (β δ : ℝ) := π/2 - β + δ
def radius (β δ : ℝ) := sin β / cos δ

/-- The real part of the pair of complex powers, with its radial correction
and the normalization needed for the target π². -/
def raw (β δ : ℝ) (j : ℕ) : ℝ :=
  (π / β)^2 * (radius β δ)^j *
    (cos (j * theta β δ) + cos (j * psi β δ) - 1 - (-1 : ℝ)^j)

def Domain (β δ : ℝ) : Prop :=
  0 < β ∧ β < π/2 ∧ 0 ≤ δ ∧ δ < π/2 - β

def Admissible (β δ : ℝ) : Prop :=
  (∀ j : ℕ, 0 < j → ∃ a : ℚ, raw β δ j = a) ∧
  ∃ (N : ℕ) (B : ℚ), 0 < N ∧ 1 < |B| ∧
    ∀ j : ℕ, 0 < j → raw β δ (j+N) = raw β δ j / B

/-- The order agrees with the paired table. The last entry precedes the
linear combination which produces the negative-base formula. -/
def Six (β δ : ℝ) : Prop :=
  (β = π/6 ∧ δ = 0) ∨
  (β = π/4 ∧ δ = 0) ∨
  (β = π/6 ∧ δ = π/6) ∨
  (β = π/3 ∧ δ = 0) ∨
  (β = π/4 ∧ δ = π/6) ∨
  (β = π/6 ∧ δ = π/4)

end BBP.Pairs
end
