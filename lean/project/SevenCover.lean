import SevenDyadic
import SevenOther
import LogGridSpan

/-! # Necessity of one of the seven rational types

The inputs concern a projected coefficient sequence on its common grid.
No rank, kernel representation, or finite search hypothesis is required.
The two grids with an odd companion also use the non-vanishing of the
even part. -/
noncomputable section
namespace BBP.Seven
open BBP.Mix BBP.Transform BBP.LogGrid

theorem coverage {c : ℚ} {C : ℕ → ℚ} {b N : ℕ} {B : ℚ}
    (hc : c = 2 ∨ c = 3 ∨ c = 3/2 ∨ c = 4/3)
    (hb : 0 < b) (hn : 0 < N) (hB : |B| = c^b)
    (hp : Period C (2*b) B)
    (hs : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b ∣ N*j)
    (ha : Active C) (hE : Period C (2*E c) (c^(E c)))
    (hz : HasSum (term 1 (c^(E c)) (2*E c) C) 0)
    (he : c=3 ∨ c=3/2 → EvenPart c C) : Supplied N B := by
  rcases hc with rfl|rfl|rfl|rfl
  · rw [show E 2 = 60 by decide +kernel] at hE hz
    exact dyadic hb hn hB hp hs ha hE hz
  · rw [show E 3 = 12 by decide +kernel] at hE hz
    exact three_case hb hn hB hp hs ha hE (he (.inl rfl)) (span31 C hz)
  · rw [show E (3/2) = 12 by decide +kernel] at hE hz
    exact halves_case hb hn hB hp hs ha hE (he (.inr rfl)) (span32 C hz)
  · rw [show E (4/3) = 6 by decide +kernel] at hE hz
    exact thirds_case hb hn hp hs ha hE (span43 C hz)

#print axioms coverage
end BBP.Seven
end
