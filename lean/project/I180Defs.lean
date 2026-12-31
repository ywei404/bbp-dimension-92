import AbelWeights
/-! Finite sums and the common geometric majorant in Section 18.3. -/
noncomputable section
namespace BBP.I180
open BBP.Abel
def cut (j : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range 180, z^(n+1) / (((n+1 : ℕ) : ℂ)^j)
def sumG (x : ℂ) : ℂ := weighted (fun z => -cut 1 z) x
def sumT (x : ℂ) : ℂ := sevenC x (fun z => 9*cut 2 z - cut 2 (z^3))
def err (j : ℕ) : ℝ := (9/10:ℝ)^181 / (181^j * (1-9/10))
end BBP.I180
end
