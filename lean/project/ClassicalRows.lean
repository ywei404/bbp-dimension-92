import ShortSums
import Presentation

/-!
# The two classical arrays

The normalized BBP and Bellard arrays contain their prefactors. We compare
their printed coefficients with a regrouping of R2, and carry the same
comparison through to the exact sums and to the formal series. For formal
irreducibility it suffices to test the zero pattern modulo every proper
divisor after excluding dilation by coprime occupied offsets.
-/
noncomputable section
namespace BBP.Grid

open BBP.Formal94 BBP.Transform BBP.SmallKernel Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def bbp (j : ℕ) : ℚ :=
  (([4,0,0,-2,-1,-1,0,0] : List ℚ)[j-1]?).getD 0

def bellard (j : ℕ) : ℚ :=
  (1/64) * (([0,512,0,0,-160,-128,0,0,0,-8,0,0,0,-8,-5,0,0,2,0,0] : List ℚ)[j-1]?).getD 0

private theorem classical_row {k : ℕ} (F Z : ℕ → ℚ)
    (hk : 0 < k)
    (hz : HasSum (term 1 ((-4)^k) (k*4) Z) 0)
    (h : ∀ i : Fin (k*4), F (i.val+1) =
      1 * pack (-4) 4 (num 1) (i.val+1) + 4 * Z (i.val+1)) :
    HasSum (term 1 ((-4)^k) (k*4) F) π ∧
      germ 2 (k*2) ((-4)^k) (k*4) F = mainH 1 + (4:ℚ) • germ 2 (k*2) ((-4)^k) (k*4) Z := by
  constructor
  · have h2 : HasSum (term 1 (-4) 4 (num 1)) π := by
      have p := has92 1
      rw [BBP.Full.value2, one_mul] at p
      exact p
    have hp : HasSum (term 1 ((-4)^k) (k*4) (pack (-4) 4 (num 1))) π := by
      rw [funext (pack_term 1 (-4) (by decide : 0 < 4) (num 1) k)]
      exact group_hasSum hk h2
    have hh := hp.add (hz.mul_left (4:ℝ))
    rw [mul_zero, add_zero] at hh
    refine hh.congr_fun ?_
    intro n
    simp only [term, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    obtain ⟨hj1,hjN⟩ := Finset.mem_Icc.mp hj
    have he := h ⟨j-1, by omega⟩
    simp only [Nat.sub_add_cancel hj1] at he
    rw [he]
    push_cast
    ring
  · rw [germ_pair 2 ((-4)^k) (pack (-4) 4 (num 1)) Z F 1 4 (by positivity)
      (by positivity) h, one_smul, germ_pack _ _ _ _ _ hk]
    rfl

private theorem bbp_both :
    HasSum (term 1 16 8 bbp) π ∧
    germ 2 4 16 8 bbp = mainH 1 + (4:ℚ) • germ 2 4 16 8 z8 := by
  have he : (-4:ℚ)^2 = 16 := by norm_num
  have h := classical_row bbp z8 (by decide : 0 < 2) (by rw [he]; exact z8_sum)
    (by decide +kernel)
  rw [he] at h
  exact h

private theorem bellard_both :
    HasSum (term 1 (-1024) 20 bellard) π ∧
    germ 2 10 (-1024) 20 bellard = mainH 1 + (4:ℚ) • germ 2 10 (-1024) 20 zi := by
  have he : (-4:ℚ)^5 = -1024 := by norm_num
  have h := classical_row bellard zi (by decide : 0 < 5) (by rw [he]; exact zi_sum)
    (by decide +kernel)
  rw [he] at h
  exact h

theorem bbp_sum : HasSum (term 1 16 8 bbp) π := bbp_both.1

theorem bellard_sum : HasSum (term 1 (-1024) 20 bellard) π := bellard_both.1

theorem bbp_diff : germ 2 4 16 8 bbp = mainH 1 + (4:ℚ) • germ 2 4 16 8 z8 := bbp_both.2

theorem bellard_diff :
    germ 2 10 (-1024) 20 bellard = mainH 1 + (4:ℚ) • germ 2 10 (-1024) 20 zi :=
  bellard_both.2

private theorem irred_by_zeros {B : ℚ} {N i j : ℕ} {F : ℕ → ℚ}
    (hB : B ≠ 0)
    (hs : 1 ≤ i ∧ i ≤ N ∧ F i ≠ 0 ∧ 1 ≤ j ∧ j ≤ N ∧ F j ≠ 0 ∧ Nat.gcd i j = 1)
    (h : ∀ l : Fin N, l.val ∣ N → ∃ x y : Fin N,
      x.val % l.val = y.val % l.val ∧ F (x.val+1) = 0 ∧ F (y.val+1) ≠ 0) :
    FormalIrreducible B N F := by
  obtain ⟨hi,hiN,hiF,hj,hjN,hjF,hg⟩ := hs
  refine ⟨⟨i,hi,hiN,hiF⟩, ?_⟩
  rintro ⟨D,L,k,m,A,hL,hlift⟩
  have ha := hlift.array
  obtain ⟨_,hk,_,hn,he,hz,_⟩ := hlift
  have hD : D ≠ 0 := by
    rintro rfl
    exact hB (he.trans (zero_pow hk.ne'))
  have hmi : m ∣ i := Classical.byContradiction fun hm => hiF (hz i hi hiN hm)
  have hmj : m ∣ j := Classical.byContradiction fun hm => hjF (hz j hj hjN hm)
  have hm := Nat.dvd_gcd hmi hmj
  rw [hg] at hm
  have hm1 := Nat.eq_one_of_dvd_one hm
  subst m
  have hd : L ∣ N := ⟨k,by rw [hn, Nat.mul_one, Nat.mul_comm]⟩
  obtain ⟨x,y,hxy,hx,hy⟩ := h ⟨L,hL⟩ hd
  have ht (r : Fin N) : F (r.val+1) = 0 ↔ A (r.val % L + 1) = 0 := by
    rw [ha _ (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, r.isLt⟩)]
    simp [pad,pack,hD]
  apply hy
  rw [ht, ← hxy]
  exact (ht x).mp hx

theorem bbp_irred : FormalIrreducible 16 8 bbp := by
  exact irred_by_zeros (i:=1) (j:=4) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem bellard_irred : FormalIrreducible (-1024) 20 bellard := by
  exact irred_by_zeros (i:=2) (j:=5) (by norm_num) (by decide +kernel) (by decide +kernel)

#print axioms bbp_sum
#print axioms bellard_sum
#print axioms bbp_diff
#print axioms bellard_diff
#print axioms bbp_irred
#print axioms bellard_irred

end BBP.Grid
end
