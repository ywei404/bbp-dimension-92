import SharpBasis

/-!
# Formal irreducibility of the twelve starred degree-one vectors

We use the prefactor-inclusive arrays from the summation proofs. Two coprime
occupied offsets exclude dilation. If a remaining block has length L, any
shift T divisible by L acts by a single scalar on the overlapping entries.
For each maximal proper divisor T of the printed length one nonzero minor
rules this out. This argument works for either sign of the proposed root.
-/
namespace BBP.Formal94
open BBP.Evaluations BBP.Sevens

set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

/-- The exact degree-one lift from length L, as in the coefficient test in §13.
Only offsets in the printed array enter the comparison. -/
def ExactSingleLift (B : ℚ) (N : ℕ) (C : ℕ → ℚ)
    (D : ℚ) (L k m : ℕ) (A : ℕ → ℚ) : Prop :=
  0 < L ∧ 0 < k ∧ 0 < m ∧ N = k * m * L ∧ B = D ^ k ∧
  (∀ r, 1 ≤ r → r ≤ N → ¬ m ∣ r → C r = 0) ∧
  ∀ t j, t < k → 1 ≤ j → j ≤ L →
    C (m * (t * L + j)) = (m : ℚ) * (D⁻¹) ^ t * A j

/-- A nonzero array with no exact single lift from any shorter block. -/
def FormalIrreducible (B : ℚ) (N : ℕ) (C : ℕ → ℚ) : Prop :=
  (∃ i, 1 ≤ i ∧ i ≤ N ∧ C i ≠ 0) ∧
  ¬ ∃ D L k m A, L < N ∧ ExactSingleLift B N C D L k m A

private theorem scalar_shift {C A : ℕ → ℚ} {D : ℚ} {N L k T : ℕ}
    (hL : 0 < L) (hn : N = k * L)
    (hf : ∀ t j, t < k → 1 ≤ j → j ≤ L → C (t * L + j) = (D⁻¹) ^ t * A j)
    (hd : L ∣ T) :
    ∃ q : ℚ, ∀ i, 1 ≤ i → T + i ≤ N → C (T + i) = q * C i := by
  obtain ⟨b, rfl⟩ := hd
  refine ⟨(D⁻¹) ^ b, ?_⟩
  intro i hi hend
  let a := (i - 1) / L
  let j := (i - 1) % L + 1
  have hj : 1 ≤ j := Nat.le_add_left _ _
  have hjL : j ≤ L := Nat.mod_lt _ hL
  have he : i = a * L + j := by
    have h := Nat.mod_add_div (i - 1) L
    dsimp [a, j]
    rw [Nat.mul_comm _ L]
    omega
  have hs : L * b + i = (b + a) * L + j := by
    rw [he, add_mul, Nat.mul_comm L b, add_assoc]
  have hb : b + a < k := by
    suffices h : (b + a) * L < k * L from Nat.lt_of_mul_lt_mul_right h
    rw [hs, hn] at hend
    omega
  rw [hs, hf _ j hb hj hjL, he, hf a j (by omega) hj hjL, pow_add, mul_assoc]

private abbrev Witness (C : ℕ → ℚ) (N T i j : ℕ) : Prop :=
  1 ≤ i ∧ T + i ≤ N ∧ 1 ≤ j ∧ T + j ≤ N ∧
  C (T + i) * C j ≠ C (T + j) * C i

private theorem checked {B : ℚ} {N i j : ℕ} {C : ℕ → ℚ}
    (hs : 1 ≤ i ∧ i ≤ N ∧ C i ≠ 0 ∧ 1 ≤ j ∧ j ≤ N ∧ C j ≠ 0 ∧ Nat.gcd i j = 1)
    (test : ∀ L : Fin N, L.val ∣ N → ∃ T x y, L.val ∣ T ∧ Witness C N T x y) :
    FormalIrreducible B N C := by
  obtain ⟨hi, hiN, hci, hj, hjN, hcj, hg⟩ := hs
  refine ⟨⟨i, hi, hiN, hci⟩, ?_⟩
  rintro ⟨D, L, k, m, A, hlt, hL, _, _, hn, _, hz, hf⟩
  have hmi : m ∣ i := Classical.byContradiction fun h => hci (hz _ hi hiN h)
  have hmj : m ∣ j := Classical.byContradiction fun h => hcj (hz _ hj hjN h)
  have hm := Nat.dvd_gcd hmi hmj
  rw [hg] at hm
  have hm1 := Nat.eq_one_of_dvd_one hm
  subst m
  simp only [Nat.mul_one, Nat.cast_one, one_mul] at hf hn
  have hdiv : L ∣ N := ⟨k, by rw [hn, Nat.mul_comm]⟩
  obtain ⟨T, x, y, hd, hx, hxN, hy, hyN, hne⟩ := test ⟨L, hlt⟩ hdiv
  obtain ⟨q, hq⟩ := scalar_shift hL hn hf hd
  apply hne
  rw [hq x hx hxN, hq y hy hyN]
  ring

private theorem shifts24 : ∀ l : Fin 24, l.val ∣ 24 → l.val ∣ 12 ∨ l.val ∣ 8 := by
  decide +kernel

private theorem shifts40 : ∀ l : Fin 40, l.val ∣ 40 → l.val ∣ 20 ∨ l.val ∣ 8 := by
  decide +kernel

private theorem shifts840 : ∀ l : Fin 840, l.val ∣ 840 →
    l.val ∣ 420 ∨ l.val ∣ 280 ∨ l.val ∣ 168 ∨ l.val ∣ 120 := by
  decide +kernel

theorem irred93 : FormalIrreducible (-64) 24 A93 := by
  refine checked (i := 1) (j := 1) (by decide +kernel) ?_
  intro l hl
  rcases shifts24 l hl with h | h
  · exact ⟨12, 1, 3, h, by decide +kernel⟩
  · exact ⟨8, 1, 3, h, by decide +kernel⟩

theorem irred94 : FormalIrreducible (-64) 24 A94 := by
  refine checked (i := 3) (j := 5) (by decide +kernel) ?_
  intro l hl
  rcases shifts24 l hl with h | h
  · exact ⟨12, 1, 3, h, by decide +kernel⟩
  · exact ⟨8, 1, 3, h, by decide +kernel⟩

theorem irred95 : FormalIrreducible (-1024) 40 A95 := by
  refine checked (i := 1) (j := 1) (by decide +kernel) ?_
  intro l hl
  rcases shifts40 l hl with h | h
  · exact ⟨20, 1, 3, h, by decide +kernel⟩
  · exact ⟨8, 1, 5, h, by decide +kernel⟩

theorem irred96 : FormalIrreducible (-1024) 40 A96 := by
  refine checked (i := 1) (j := 1) (by decide +kernel) ?_
  intro l hl
  rcases shifts40 l hl with h | h
  · exact ⟨20, 1, 3, h, by decide +kernel⟩
  · exact ⟨8, 1, 7, h, by decide +kernel⟩

theorem irred97 : FormalIrreducible (-1024) 40 A97 := by
  refine checked (i := 1) (j := 1) (by decide +kernel) ?_
  intro l hl
  rcases shifts40 l hl with h | h
  · exact ⟨20, 1, 3, h, by decide +kernel⟩
  · exact ⟨8, 1, 5, h, by decide +kernel⟩

theorem irred98 : FormalIrreducible (-1024) 40 A98 := by
  refine checked (i := 3) (j := 5) (by decide +kernel) ?_
  intro l hl
  rcases shifts40 l hl with h | h
  · exact ⟨20, 1, 3, h, by decide +kernel⟩
  · exact ⟨8, 3, 5, h, by decide +kernel⟩

theorem irred99 : FormalIrreducible 1152921504606846976 840 A99 := by
  refine checked (i := 2) (j := 9) (by decide +kernel) ?_
  intro l hl
  rcases shifts840 l hl with h | h | h | h
  · exact ⟨420, 2, 9, h, by decide +kernel⟩
  · exact ⟨280, 2, 9, h, by decide +kernel⟩
  · exact ⟨168, 2, 37, h, by decide +kernel⟩
  · exact ⟨120, 1, 2, h, by decide +kernel⟩

theorem irred100 : FormalIrreducible 1152921504606846976 840 A100 := by
  refine checked (i := 4) (j := 11) (by decide +kernel) ?_
  intro l hl
  rcases shifts840 l hl with h | h | h | h
  · exact ⟨420, 4, 11, h, by decide +kernel⟩
  · exact ⟨280, 4, 11, h, by decide +kernel⟩
  · exact ⟨168, 4, 25, h, by decide +kernel⟩
  · exact ⟨120, 3, 4, h, by decide +kernel⟩

theorem irred101 : FormalIrreducible 1152921504606846976 840 A101 := by
  refine checked (i := 6) (j := 13) (by decide +kernel) ?_
  intro l hl
  rcases shifts840 l hl with h | h | h | h
  · exact ⟨420, 6, 13, h, by decide +kernel⟩
  · exact ⟨280, 6, 13, h, by decide +kernel⟩
  · exact ⟨168, 6, 20, h, by decide +kernel⟩
  · exact ⟨120, 5, 6, h, by decide +kernel⟩

theorem irred102 : FormalIrreducible 1152921504606846976 840 A102 := by
  refine checked (i := 1) (j := 1) (by decide +kernel) ?_
  intro l hl
  rcases shifts840 l hl with h | h | h | h
  · exact ⟨420, 1, 8, h, by decide +kernel⟩
  · exact ⟨280, 1, 8, h, by decide +kernel⟩
  · exact ⟨168, 1, 15, h, by decide +kernel⟩
  · exact ⟨120, 1, 7, h, by decide +kernel⟩

theorem irred103 : FormalIrreducible 1152921504606846976 840 A103 := by
  refine checked (i := 3) (j := 10) (by decide +kernel) ?_
  intro l hl
  rcases shifts840 l hl with h | h | h | h
  · exact ⟨420, 3, 10, h, by decide +kernel⟩
  · exact ⟨280, 3, 10, h, by decide +kernel⟩
  · exact ⟨168, 3, 17, h, by decide +kernel⟩
  · exact ⟨120, 2, 3, h, by decide +kernel⟩

theorem irred104 : FormalIrreducible 1152921504606846976 840 A104 := by
  refine checked (i := 5) (j := 12) (by decide +kernel) ?_
  intro l hl
  rcases shifts840 l hl with h | h | h | h
  · exact ⟨420, 5, 12, h, by decide +kernel⟩
  · exact ⟨280, 5, 12, h, by decide +kernel⟩
  · exact ⟨168, 5, 12, h, by decide +kernel⟩
  · exact ⟨120, 4, 5, h, by decide +kernel⟩

/-- The entire starred catalogue, with the coefficients used in the analytic proofs. -/
theorem all_twelve_irreducible :
    FormalIrreducible (-64) 24 A93 ∧
    FormalIrreducible (-64) 24 A94 ∧
    FormalIrreducible (-1024) 40 A95 ∧
    FormalIrreducible (-1024) 40 A96 ∧
    FormalIrreducible (-1024) 40 A97 ∧
    FormalIrreducible (-1024) 40 A98 ∧
    FormalIrreducible 1152921504606846976 840 A99 ∧
    FormalIrreducible 1152921504606846976 840 A100 ∧
    FormalIrreducible 1152921504606846976 840 A101 ∧
    FormalIrreducible 1152921504606846976 840 A102 ∧
    FormalIrreducible 1152921504606846976 840 A103 ∧
    FormalIrreducible 1152921504606846976 840 A104 :=
  ⟨irred93, irred94, irred95, irred96, irred97, irred98,
    irred99, irred100, irred101, irred102, irred103, irred104⟩

#print axioms all_twelve_irreducible

/- The printed witnesses can also be verified directly, independently of
the minor criterion used above. -/

/-- The six residuals against a putative period-eight block at base −4. -/
theorem period_eight_residuals :
    A93 (1+8) + A93 1 / 4 = 3/2 ∧
    A94 (1+8) + A94 1 / 4 = 3/2 ∧
    A95 (5+8) + A95 5 / 4 = -5/4 ∧
    A96 (7+8) + A96 7 / 4 = 5/8 ∧
    A97 (5+8) + A97 5 / 4 = 5/4 ∧
    A98 (5+8) + A98 5 / 4 = 5/4 := by
  decide +kernel

/-- At the offsets of the seventh-angle test, the power index is the
ceiling of (j − 2a)/14, written using natural division. -/
def periodSample (a : ℕ) (C : ℕ → ℚ) (t : ℕ) : ℚ :=
  let j₀ := 120 * ((2 * a) % 7)
  let j := (j₀ + t - 1) % 840 + 1
  2 ^ ((j + 13 - 2 * a) / 14) * |C j| / 7

def periodTuple (a : ℕ) (C : ℕ → ℚ) : ℚ × ℚ × ℚ × ℚ :=
  (periodSample a C 0, periodSample a C 420, periodSample a C 280, periodSample a C 168)

/-- The four normalized magnitudes in the manuscript for all six signed half-sums. -/
theorem period_840_samples :
    periodTuple 1 A99 = (21, 13, 15, 16) ∧
    periodTuple 2 A100 = (21, 13, 15, 16) ∧
    periodTuple 3 A101 = (21, 13, 15, 16) ∧
    periodTuple 4 A102 = (21, 13, 15, 16) ∧
    periodTuple 5 A103 = (21, 13, 15, 16) ∧
    periodTuple 6 A104 = (21, 13, 15, 16) := by
  decide +kernel

#print axioms period_eight_residuals
#print axioms period_840_samples

end BBP.Formal94
