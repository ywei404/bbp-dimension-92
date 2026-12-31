import SharpBasis

/-!
# Normalized degree-two blocks for the paired construction
All sequences use positive indices. The last block is the differenced
pair D6. Its undifferenced version is kept separately in `pair`.
-/
namespace BBP.Mix
open BBP.Transform

abbrev Row := Fin 6

def len : Row → ℕ := ![6,8,12,12,24,12]
def base : Row → ℚ := ![64,16,729,4096/729,531441/4096,-64]

def d1 (j : ℕ) : ℚ :=
  (9/8) * (([16,-24,-8,-6,1,0] : List ℚ)[j-1]?).getD 0

def d2 (j : ℕ) : ℚ :=
  2 * (([8,-8,-4,-8,-2,-2,1,0] : List ℚ)[j-1]?).getD 0

def d3 (j : ℕ) : ℚ :=
  (2/27) * (([243,-405,0,-81,-27,-72,-9,-9,0,-5,1,0] : List ℚ)[j-1]?).getD 0

def d4 (j : ℕ) : ℚ :=
  (27/2048) * (([1024,-512,0,-1152,-576,-1152,-432,-648,0,-162,243,0] : List ℚ)[j-1]?).getD 0

def d5 (j : ℕ) : ℚ :=
  (16/177147) * (([177147,-236196,0,-78732,78732,-104976,-52488,-104976,0,-46656,-23328,-62208,
    -15552,-20736,0,-20736,-6912,-9216,4608,-3072,0,-4096,2048,0] : List ℚ)[j-1]?).getD 0

def d6 (j : ℕ) : ℚ :=
  (9/20) * (([32,0,-64,-48,-8,0,4,12,8,0,-1,0] : List ℚ)[j-1]?).getD 0

def num : Row → ℕ → ℚ := ![d1,d2,d3,d4,d5,d6]

def seq (i : Row) (j : ℕ) : ℚ := pack (base i) (len i) (num i) j

def pair (i : Row) (j : ℕ) : ℚ :=
  if i = 5 then 9/4 * seq 1 j - 5/4 * seq 5 j else seq i j

def dil (m : ℕ) (f : ℕ → ℚ) (j : ℕ) : ℚ := pad 2 m f j

def Period (f : ℕ → ℚ) (N : ℕ) (B : ℚ) : Prop :=
  ∀ j : ℕ, 0 < j → f (j+N) = f j / B

def Combination (f : ℕ → ℚ) (v : ℚ) : Prop :=
  (f,v) ∈ Submodule.span ℚ {p : (ℕ → ℚ) × ℚ |
    ∃ i : Row, ∃ m : ℕ, 0 < m ∧ p = (dil m (pair i), 1)}

def Realized (N : ℕ) (B : ℚ) : Prop :=
  0 < N ∧ 1 < |B| ∧ ∃ f : ℕ → ℚ, Combination f 1 ∧ Period f N B

theorem row_specs : ∀ i : Row, 0 < len i ∧ 1 < |base i| ∧ seq i 1 ≠ 0 := by
  decide +kernel

theorem seq_period (i : Row) : Period (seq i) (len i) (base i) := by
  intro j hj
  have hl := (row_specs i).1
  simp only [seq, pack, show j + len i - 1 = (j-1) + len i by omega,
    Nat.add_div_right _ hl, Nat.add_mod_right, pow_succ, div_eq_mul_inv]
  ring

#print axioms seq_period
end BBP.Mix
