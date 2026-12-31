import SevenPeriod
import CubicParallel

/-! # A shortest signed period for each irrational sector

The support at offsets 2 and 5 in the first sector and at 1 in the
second forces the dilation to be integral. Reducing a competing shift
modulo 120 leaves a multiple of six. The two-by-two minors at offsets
2 and 5, or 1 and 40, exclude every nonzero remainder, regardless of
the sign or magnitude of the competing ratio. -/
namespace BBP.Seven
open BBP.Mix BBP.Transform BBP.Angle

set_option maxHeartbeats 800000
set_option maxRecDepth 3500

theorem dRat_period {s : ℕ} (hs : s = 1 ∨ s = 2) : Period (dRat s) 120 1048576 := by
  intro j _
  have h := d_shift s j
  rw [(weighted hs _).2,(weighted hs _).2,inv_mul_eq_div] at h
  exact_mod_cast h

private theorem first_minor : ∀ r : Fin 20, r.val ≠ 0 →
    dRat 1 (2+6*r.val) * dRat 1 5 ≠ dRat 1 (5+6*r.val) * dRat 1 2 := by
  decide +kernel

private theorem second_minor : ∀ r : Fin 20, r.val ≠ 0 →
    dRat 2 (1+6*r.val) * dRat 2 40 ≠ dRat 2 (40+6*r.val) * dRat 2 1 := by
  decide +kernel

private theorem exact_shift {s b : ℕ} {B : ℚ} (hs : s = 1 ∨ s = 2)
    (hp : Period (dRat s) (6*b) B) : 20 ∣ b := by
  have h := hp.rem (dRat_period hs) (by norm_num)
  rw [show 120 = 6*(20:ℕ) by decide,Nat.mul_mod_mul_left] at h
  let r : Fin 20 := ⟨b%20, Nat.mod_lt _ (by decide)⟩
  by_contra he
  have hne : r.val ≠ 0 := fun hh => he (Nat.dvd_of_mod_eq_zero hh)
  rcases hs with rfl|rfl
  · apply first_minor r hne
    change dRat 1 (2+6*(b%20)) * dRat 1 5 = dRat 1 (5+6*(b%20)) * dRat 1 2
    rw [h _ (by decide), h 5 (by decide)]
    ring
  · apply second_minor r hne
    change dRat 2 (1+6*(b%20)) * dRat 2 40 = dRat 2 (40+6*(b%20)) * dRat 2 1
    rw [h _ (by decide), h 40 (by decide)]
    ring

theorem cubic_lift {s b N : ℕ} {B : ℚ} {C : ℕ → ℚ} {a : ℚ}
    (hs : s = 1 ∨ s = 2) (hb : 0 < b) (hn : 0 < N) (_hB : |B| = 2^b)
    (hp : Period C (6*b) B)
    (hm : ∀ j : ℕ, 0 < j → C j ≠ 0 → 6*b ∣ N*j)
    (ha : a ≠ 0) (he : ∀ j, 0 < j → C j = a * dRat s j) :
    Lifts 120 1048576 N B := by
  have hp' : Period (dRat s) (6*b) B := by
    intro j hj
    apply mul_left_cancel₀ ha
    rw [← he _ (by omega),hp _ hj, he _ hj,mul_div_assoc]
  have hsd (j : ℕ) (hj : 0 < j) (hd : dRat s j ≠ 0) : 6*b ∣ N*j := by
    apply hm j hj
    rw [he j hj]
    exact mul_ne_zero ha hd
  have hA : Active (dRat s) ∧ 6*b ∣ N := by
    rcases hs with rfl|rfl
    · have h2 : dRat 1 2 ≠ 0 := by decide +kernel
      have h5 := hsd 5 (by decide) (by decide +kernel)
      rw [show N*5 = N*2*2+N by ring] at h5
      exact ⟨⟨2,by decide,h2⟩,(Nat.dvd_add_right
        (dvd_mul_of_dvd_left (hsd 2 (by decide) h2) 2)).mp h5⟩
    · have h1 : dRat 2 1 ≠ 0 := by decide +kernel
      exact ⟨⟨1,by decide,h1⟩,by simpa using hsd 1 (by decide) h1⟩
  obtain ⟨k,hk⟩ := exact_shift hs hp'
  obtain ⟨m,hm'⟩ := hA.2
  have hr := (dRat_period hs).iterate k
  rw [show k*120=6*b by omega] at hr
  refine ⟨k,m,by omega,Nat.pos_of_mul_pos_left (hm' ▸ hn : 0 < 6*b*m),
    hp'.unique hA.1 hr,?_⟩
  rw [hm',hk]
  ring

#print axioms cubic_lift
end BBP.Seven
