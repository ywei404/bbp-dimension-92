import PrincipalData
import Regroup

/-!
# The finite catalogue before evaluation

Indices of mainH and starH are zero based. Thus mainH 0 denotes R1 and
starH 0 denotes R93. The definitions use the original summation arrays,
including their rational factors. No row is defined as its claimed reduction.
-/
noncomputable section
namespace BBP.Formal94
open BBP.Transform BBP.Evaluations BBP.Sevens

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def mainH (i : Fin 92) : Series :=
  germ (radix i) (power i) (base i) (len i) (num i)

/-- Signed base, exponent of two, length and normalized vector. -/
def starBlock : Fin 12 → ℚ × ℕ × ℕ × (ℕ → ℚ) :=
  ![(-64, 6, 24, A93),
    (-64, 6, 24, A94),
    (-1024, 10, 40, A95),
    (-1024, 10, 40, A96),
    (-1024, 10, 40, A97),
    (-1024, 10, 40, A98),
    (1152921504606846976, 60, 840, A99),
    (1152921504606846976, 60, 840, A100),
    (1152921504606846976, 60, 840, A101),
    (1152921504606846976, 60, 840, A102),
    (1152921504606846976, 60, 840, A103),
    (1152921504606846976, 60, 840, A104)]

def starH (i : Fin 12) : Series :=
  let (D,b,L,A) := starBlock i
  germ 2 b D L A

theorem star_parameters : ∀ i : Fin 12,
    let (D,b,L,_) := starBlock i
    1 < |D| ∧ 0 < b ∧ |D| = 2^b ∧ 0 < L := by
  decide +kernel

#print axioms star_parameters

def principal := Submodule.span ℚ (Set.range mainH)

def catalogue := Submodule.span ℚ (Set.range mainH ∪ Set.range starH)

/-- The row R96 minus R18, and the row R98 minus R17. -/
def Δ₁ : Series := starH 3 - mainH 17
def Δ₂ : Series := starH 5 - mainH 16

theorem before93 : starH 0 = mainH 17 + mainH 16 := by
  have h := germ_pair 2 (b := 6) (-64) (L := 24) A18 A17 A93 1 (1)
    (by decide) (by decide) (by decide +kernel)
  simp only [one_smul] at h
  exact h

theorem before94 : starH 1 = mainH 17 - mainH 16 := by
  have h := germ_pair 2 (b := 6) (-64) (L := 24) A18 A17 A94 1 (-1)
    (by decide) (by decide) (by decide +kernel)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h
  exact h

theorem before95 : starH 2 = starH 3 - starH 5 := by
  have h := germ_pair 2 (b := 10) (-1024) (L := 40) A96 A98 A95 1 (-1)
    (by decide) (by decide) (by decide +kernel)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h
  exact h

theorem before97 : starH 4 = starH 3 + starH 5 := by
  have h := germ_pair 2 (b := 10) (-1024) (L := 40) A96 A98 A97 1 (1)
    (by decide) (by decide) (by decide +kernel)
  simp only [one_smul] at h
  exact h

private theorem eighthundred (A C : ℕ → ℚ) (q : ℚ) :
    germ 2 60 1152921504606846976 840
      (fun j => 1/2 * pack 4096 168 A j + q * pack 1048576 280 C j) =
      (1/2 : ℚ) • germ 2 12 4096 168 A + q • germ 2 20 1048576 280 C := by
  have h₁ := germ_pack 2 12 4096 168 A (k := 5) (by decide)
  have h₂ := germ_pack 2 20 1048576 280 C (k := 3) (by decide)
  norm_num only [Nat.reduceMul, Nat.reducePow, show (4096 : ℚ)^5 = 1152921504606846976 by norm_num,
    show (1048576 : ℚ)^3 = 1152921504606846976 by norm_num] at h₁ h₂
  rw [germ_mix 2 _ _ _ _ _ (by decide) (by decide), h₁, h₂]

theorem before99 : starH 6 =
    (1/2 : ℚ) • mainH 43 + (1/2 : ℚ) • mainH 58 :=
  eighthundred A44 A59 (1/2)

theorem before100 : starH 7 =
    (1/2 : ℚ) • mainH 45 + (-1/2 : ℚ) • mainH 59 :=
  eighthundred A46 A60 (-1/2)

theorem before101 : starH 8 =
    (1/2 : ℚ) • mainH 47 + (-1/2 : ℚ) • mainH 60 :=
  eighthundred A48 A61 (-1/2)

theorem before102 : starH 9 =
    (1/2 : ℚ) • mainH 49 + (-1/2 : ℚ) • mainH 61 :=
  eighthundred A50 A62 (-1/2)

theorem before103 : starH 10 =
    (1/2 : ℚ) • mainH 51 + (-1/2 : ℚ) • mainH 62 :=
  eighthundred A52 A63 (-1/2)

theorem before104 : starH 11 =
    (1/2 : ℚ) • mainH 53 + (1/2 : ℚ) • mainH 63 :=
  eighthundred A54 A64 (1/2)

/-- The two shorter grids also meet at one length 120 grid. -/
theorem common120 (A C : ℕ → ℚ) :
    germ 2 6 (-64) 24 A = germ 2 30 (-1073741824) 120 (pack (-64) 24 A) ∧
    germ 2 10 (-1024) 40 C = germ 2 30 (-1073741824) 120 (pack (-1024) 40 C) := by
  constructor
  · rw [show (-1073741824 : ℚ) = (-64)^5 by norm_num]
    exact (germ_pack 2 6 (-64) 24 A (k := 5) (by decide)).symm
  · rw [show (-1073741824 : ℚ) = (-1024)^3 by norm_num]
    exact (germ_pack 2 10 (-1024) 40 C (k := 3) (by decide)).symm

#print axioms before93
#print axioms before94
#print axioms before95
#print axioms before97
#print axioms before99
#print axioms before100
#print axioms before101
#print axioms before102
#print axioms before103
#print axioms before104
#print axioms common120

end BBP.Formal94
end
