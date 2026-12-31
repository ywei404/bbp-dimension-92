import BBP1415

/-! # The odd dilogarithm tests in residue one -/
noncomputable section
namespace BBP.LogGrid
open Finset

def D (h : ℕ) (ρ : ℝ) (j : ℕ) : ℝ :=
  ρ^j * (∑' m : ℕ, (((2:ℝ)^60)⁻¹)^m / ((120*h*m+j:ℕ):ℝ)^2)

def odd (h a : ℕ) (ρ : ℝ) (A : ℕ → ℚ) : ℝ :=
  ∑ j ∈ Icc 1 (120*h), (A j : ℝ) *
    ((if a=1 then 1 else (-1 : ℝ)^((j-1)/h)) * ρ⁻¹^j) *
    (D h ρ ((a*j)%(120*h)) - D h ρ ((120*h-a*j%(120*h))%(120*h)))

end BBP.LogGrid
end
