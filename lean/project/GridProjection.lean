import Presentation
import MixPeriod

/-!
# Integer coefficients of the dyadic component

For a formal series f retain the entries at (2,j) and multiply the j-th
entry by j. Padding first by 2b puts every original exponent on the mesh
1/N. The projection to residue zero modulo N then gives precisely these
entries and has an algebraic multiplier by the radical-slice theorem.
The argument includes inputs with zero multiplier and signed bases.
-/

noncomputable section
namespace BBP.Grid
open BBP.Formal94 BBP.Transform BBP.Mix BBP.Prime13

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def pos (f : Series) (j : ℕ) : ℚ := (j : ℚ) * f (2,(j:ℚ))

variable {b N : ℕ} {B : ℚ} {A : ℕ → ℚ}

theorem pos_other {c : ℚ} (hc : c ≠ 2) : pos (germ c b B N A) = 0 := by
  funext j
  rw [pos, germ_off c b B N A]
  · simp
  · rintro ⟨n,he⟩
    exact hc (congrArg Prod.fst he)

theorem pos_self (hb : 0 < b) (he : N = 2*b) (j : ℕ) (hj : 0 < j) :
    pos (germ 2 b B N A) j = pack B N A j := by
  subst N
  have hh : grid 2 b (2*b) (j-1) = (2,(j:ℚ)) := by
    rw [grid, Nat.sub_add_cancel hj, Nat.cast_mul, Nat.cast_ofNat,
      div_self (by positivity), one_mul]
  rw [pos, ← hh, germ_grid _ _ _ hb (by positivity), Nat.sub_add_cancel hj,
    mul_div_cancel₀ _ (by positivity)]

theorem pos_padded (hb : 0 < b) (hn : 0 < N) (j : ℕ) (hj : 0 < j) :
    pos (germ 2 b B N A) j = pack B (2*b*N) (pad 1 (2*b) A) (N*j) / (N : ℚ) := by
  have hk : 0 < N*j := Nat.mul_pos hn hj
  have hh : grid 2 b (2*b*N) (N*j-1) = (2,(j:ℚ)) := by
    rw [grid, Nat.sub_add_cancel hk]
    congr 1
    push_cast
    field_simp
  rw [pos, ← germ_pad 2 B A hb hn (by positivity : 0 < 2*b),
    ← hh, germ_grid _ _ _ hb (by positivity), Nat.sub_add_cancel hk, Nat.cast_mul]
  field_simp

private theorem pack_period {L : ℕ} (hl : 0 < L) : Period (pack B L A) L B := by
  intro j hj
  simp only [pack, show j+L-1 = (j-1)+L by omega, Nat.add_div_right _ hl,
    Nat.add_mod_right, pow_succ, div_eq_mul_inv]
  ring

theorem pos_period (hb : 0 < b) (hn : 0 < N) :
    Period (pos (germ 2 b B N A)) (2*b) B := by
  intro j hj
  rw [pos_padded hb hn j hj, pos_padded hb hn _ (by omega),
    show N*(j+2*b) = N*j+2*b*N by ring, pack_period (by positivity) _ (by positivity)]
  ring

theorem pos_support (hb : 0 < b) (hn : 0 < N) (j : ℕ) (hj : 0 < j)
    (h : pos (germ 2 b B N A) j ≠ 0) : 2*b ∣ N*j := by
  have hk : 0 < N*j := Nat.mul_pos hn hj
  rw [pos_padded hb hn j hj, pack] at h
  have hdiv : 2*b ∣ (N*j-1) % (2*b*N) + 1 := by
    by_contra hd
    exact h (by rw [pad, ite_eq_right hd, mul_zero, zero_div])
  have ht : 2*b ∣ 2*b*N*((N*j-1)/(2*b*N)) :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  convert dvd_add hdiv ht using 1
  have e := Nat.mod_add_div (N*j-1) (2*b*N)
  omega

private theorem pack_initial {L : ℕ} {j : ℕ} (hj : j ∈ Finset.Icc 1 L) :
    pack B L A j = A j := by
  simpa only [Nat.mul_zero, Nat.zero_add, pow_zero, one_mul] using pack_at B L A 0 j hj

private theorem pos_filter (hb : 0 < b) (hn : 0 < N) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 (2*b*N)) :
    filterResidue N 0 (pad 1 (2*b) A) j = pad 1 N (pos (germ 2 b B N A)) j := by
  by_cases hd : N ∣ j
  · obtain ⟨k,rfl⟩ := hd
    have hk := Nat.pos_of_mul_pos_left (Finset.mem_Icc.mp hj).1
    rw [pad_at 1 hn, pow_one, pos_padded hb hn k hk, pack_initial hj,
      mul_div_cancel₀ _ (by positivity)]
    simp [filterResidue]
  · have hm : j%N ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [filterResidue, pad, hd, hm]

private theorem term_eq_of_offsets {L : ℕ} {C : ℕ → ℚ}
    (h : ∀ j ∈ Finset.Icc 1 L, A j = C j) :
    term 1 B L A = term 1 B L C := by
  funext n
  unfold term
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [h j hj]

/-- The projected integral powers are again a genuine block at the original
signed base. The new multiplier is allowed to be zero. -/
theorem pos_sum_short {x : ℝ} (hb : 0 < b) (hn : 0 < N) (he : |B| = 2^b)
    (hs : HasSum (term 1 B N A) (x*Real.pi)) (hx : IsAlgebraic ℚ x) :
    ∃ y : ℝ, IsAlgebraic ℚ y ∧ HasSum (term 1 B (2*b) (pos (germ 2 b B N A))) (y*Real.pi) := by
  have hD : 1 < |B| := by rw [he]; exact one_lt_pow₀ (by norm_num) hb.ne'
  let u : ℝ := (2:ℝ)^(((2*N:ℕ):ℝ)⁻¹)
  have hp : 0 < u := by unfold u; positivity
  have hu : u^(2*N) = ((2:ℚ):ℝ) := by
    unfold u
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
    norm_num
  have hu' : u^(2*b*N) = ((|B|:ℚ):ℝ) := by
    rw [show 2*b*N = (2*N)*b by ring, pow_mul, hu, he, Rat.cast_pow]
  have hpad := (pad_iff 1 B N A (by positivity : 0 < 2*b) _).mpr hs
  obtain ⟨y,hy,_,hv⟩ := RadicalSlice.each_residue hD (by positivity) hp hu'
    hn hu (prim2.least hn u hp hu) hx hpad 0
  rw [term_eq_of_offsets (pos_filter (B := B) (A := A) hb hn), Nat.mul_comm (2*b) N] at hv
  exact ⟨y,hy,(pad_iff 1 B (2*b) _ hn _).mp hv⟩

theorem pack_of_period {L : ℕ} (hl : 0 < L) (hp : Period A L B) (j : ℕ) (hj : 0 < j) :
    pack B L A j = A j := by
  let r := (j-1)%L + 1
  let n := (j-1)/L
  have hr : r ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.mod_lt _ hl⟩
  have e : j = L*n + r := by
    unfold n r
    have := Nat.div_add_mod (j-1) L
    omega
  rw [e, pack_at B L A n r hr, Nat.add_comm (L*n), Nat.mul_comm L n,
    hp.iterate n _ (Finset.mem_Icc.mp hr).1, div_eq_mul_inv, inv_pow, mul_comm]

theorem period_group {L k : ℕ} {x : ℝ} (hl : 0 < L) (hk : 0 < k)
    (hp : Period A L B) (hs : HasSum (term 1 B L A) x) :
    HasSum (term 1 (B^k) (k*L) A) x := by
  have h : term 1 (B^k) (k*L) (pack B L A) = term 1 (B^k) (k*L) A :=
    term_eq_of_offsets fun j hj => pack_of_period hl hp j (Finset.mem_Icc.mp hj).1
  rw [← h, funext (pack_term 1 B hl A k)]
  exact group_hasSum hk hs

theorem pos_sum {x : ℝ} (hb : 0 < b) (hn : 0 < N) (he : |B| = 2^b)
    (hs : HasSum (term 1 B N A) (x*Real.pi)) (hx : IsAlgebraic ℚ x) :
    ∃ y : ℝ, IsAlgebraic ℚ y ∧
      HasSum (term 1 (((2:ℚ)^60)^b) (120*b) (pos (germ 2 b B N A))) (y*Real.pi) := by
  obtain ⟨y,hy,hv⟩ := pos_sum_short hb hn he hs hx
  have h := period_group (by positivity) (by decide : 0 < 60) (pos_period hb hn) hv
  have heq : B^60 = ((2:ℚ)^60)^b := by
    have hpow : |B|^60 = B^60 := by
      rw [show (60:ℕ) = 2*30 by decide, pow_mul, sq_abs, pow_mul]
    rw [← hpow, he, ← pow_mul, ← pow_mul, Nat.mul_comm b 60]
  rw [heq, show 60*(2*b)=120*b by ring] at h
  exact ⟨y,hy,h⟩

#print axioms pos_other
#print axioms pos_self
#print axioms pos_period
#print axioms pos_support
#print axioms pos_sum_short
#print axioms pos_sum

end BBP.Grid
end
