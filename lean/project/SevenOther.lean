import SevenPeriod
import LogGridRows

/-! # The three non-dyadic grids

At 3 and 3/2, taking the even part of the weight vector removes the
odd logarithmic companion. The first reflected pair then forces full
support, and a reflected shift defect at one of the first three indices
tests every possible least signed period. At 4/3 the logarithmic kernel
is one-dimensional.
-/
noncomputable section
namespace BBP.Seven
open BBP.Mix BBP.Transform BBP.Grid BBP.SmallKernel BBP.LogGrid

set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

variable {C : ℕ → ℚ} {b N : ℕ} {B c : ℚ}

private def mirror (c : ℚ) (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  f j + c^(12-j) * f (24-j)

private def test (c : ℚ) (r : ℕ) (D : ℚ) (f : ℕ → ℚ) (j : ℕ) : ℚ :=
  mirror c f j - (D * f (j+2*r) + (c^(12-j)/D) * f (24-j-2*r))

private def signed (c : ℚ) (r : ℕ) (s : Bool) := if s then -(c^r) else c^r

private abbrev Defects (c : ℚ) (i : Mix.Row) (X Y : ℕ → ℚ) :=
  Y 24 = 0 ∧ (∀ j : Fin 12, mirror c Y (j.val+1) = 0) ∧ mirror c X 1 ≠ 0 ∧
  ∀ r : Fin 13, ∀ s : Bool, 0 < r.val → r.val ∣ 12 →
    (signed c r.val s)^(12/r.val) = c^12 →
      (len i ∣ 2*r.val ∧ signed c r.val s = (base i)^(2*r.val/len i)) ∨
      (r.val ≤ 6 ∧ ∃ j : Fin 3,
        test c r.val (signed c r.val s) X (j.val+1) ≠ 0 ∧
        test c r.val (signed c r.val s) Y (j.val+1) = 0)

private theorem check31 : Defects 3 2 (pack 729 12 d3) t3 := by unfold Defects; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem check32 : Defects (3/2) 4 d5 t32 := by unfold Defects; exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem reflect {X Y : ℕ → ℚ} {a z : ℚ}
    (h : array 24 C = a • array 24 X + z • array 24 Y)
    (j : ℕ) (hj : 0 < j) (hl : j ≤ 24) :
    C j = a * X j + z * Y j := by
  have e := congrFun h ⟨j-1,by omega⟩
  simpa only [array,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Nat.sub_add_cancel hj] using e

private theorem full {X Y : ℕ → ℚ} {a z : ℚ} {i : Mix.Row}
    (h : array 24 C = a • array 24 X + z • array 24 Y)
    (test : Defects c i X Y) (he : EvenPart c C) (hc : 0 < c)
    (hp : Period C 24 (c^12))
    (hs : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b ∣ N*j) :
    a ≠ 0 ∧ 2*b ∣ N := by
  obtain ⟨hy,hy',hx,_⟩ := test
  have hm (j : ℕ) (hj : 0 < j) (hl : j ≤ 12) : mirror c C j = a * mirror c X j := by
    have hd := hy' ⟨j-1,by omega⟩
    change mirror c Y (j-1+1) = _ at hd
    rw [Nat.sub_add_cancel hj] at hd
    unfold mirror at *
    rw [reflect h j hj (by omega), reflect h (24-j) (by omega) (by omega)]
    linear_combination z*hd
  have ha : a ≠ 0 := by
    rintro rfl
    rcases he with h24 | ⟨j,hj,hl,hj'⟩
    · apply h24
      rw [reflect h 24 (by decide) (by decide),hy,zero_mul,mul_zero,add_zero]
    · exact hj' ((hm j hj hl).trans (zero_mul _))
  refine ⟨ha,?_⟩
  by_cases h1 : C 1 ≠ 0
  · simpa using hs 1 (by decide) h1
  have h23 : C 23 ≠ 0 := by
    intro hz
    have h := hm 1 (by decide) (by decide)
    apply mul_ne_zero ha hx
    rw [← h]
    change C 1 + c^11 * C 23 = 0
    rw [not_not.mp h1,hz,mul_zero,add_zero]
  have h47 : C (23+24) ≠ 0 := by
    rw [hp 23 (by decide)]
    exact div_ne_zero h23 (by positivity)
  have h2 := dvd_mul_of_dvd_left (hs 23 (by decide) h23) 2
  have h3 := hs (23+24) (by decide) h47
  rw [show N*(23+24) = N*23*2 + N by ring] at h3
  exact (Nat.dvd_add_right h2).mp h3

private theorem obstruction {X Y : ℕ → ℚ} {a z D : ℚ} {r : ℕ}
    (h : array 24 C = a • array 24 X + z • array 24 Y) (ha : a ≠ 0)
    (hp : Period C (2*r) D) (hd : D ≠ 0) (hr : r ≤ 6)
    {j : ℕ} (hj : 1 ≤ j) (hl : j ≤ 3) (hx : test c r D X j ≠ 0)
    (hy : test c r D Y j = 0) : False := by
  have h0 : test c r D C j = 0 := by
    have he := hp (24-j-2*r) (by omega)
    rw [show 24-j-2*r+2*r=24-j by omega] at he
    rw [test,mirror,hp _ hj,he,mul_div_cancel₀ _ hd]
    ring
  unfold test mirror at h0 hx hy
  rw [reflect h j hj (by omega),reflect h (24-j) (by omega) (by omega),
    reflect h (j+2*r) (by omega) (by omega),
    reflect h (24-j-2*r) (by omega) (by omega)] at h0
  apply mul_ne_zero ha hx
  linear_combination h0 - z*hy

private theorem two_lines {X Y : ℕ → ℚ} {i : Mix.Row} (ht : Defects c i X Y)
    (hb : 0 < b) (hn : 0 < N) (hB : |B| = c^b) (hc : 0 < c)
    (hp : Period C (2*b) B)
    (hs : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b ∣ N*j)
    (ha : Active C) (h24 : Period C 24 (c^12)) (he : EvenPart c C)
    (hw : ∃ a z : ℚ, array 24 C = a • array 24 X + z • array 24 Y) :
    Supplied N B := by
  obtain ⟨a,z,h⟩ := hw
  obtain ⟨ha',hn'⟩ := full h ht he hc h24 hs
  obtain ⟨r,D,hr,hd,hp',hu⟩ := smallest hb hB hc ha hp
  refine inherited hr hb hn' hn (hu b _ hp) ?_
  obtain ⟨hdv,heq⟩ := hu 12 _ h24
  obtain ⟨s,hs⟩ : ∃ s, D = signed c r s := by
    rcases (abs_eq (pow_nonneg hc.le r)).mp hd with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hl := Nat.le_of_dvd (by decide : 0 < 12) hdv
  have t := ht.2.2.2 ⟨r,by omega⟩ s hr hdv (hs ▸ heq.symm)
  change (len i ∣ 2*r ∧ signed c r s = (base i)^(2*r/len i)) ∨
      (r ≤ 6 ∧ ∃ j : Fin 3, test c r (signed c r s) X (j.val+1) ≠ 0 ∧
        test c r (signed c r s) Y (j.val+1) = 0) at t
  rw [← hs] at t
  rcases t with ⟨hdv',hb'⟩|⟨hle,j,hx,hy⟩
  · have hv := Nat.div_mul_cancel hdv'
    exact from_pair i ⟨2*r/len i,1,Nat.pos_of_mul_pos_right
      (show 0 < 2*r/len i*len i by rw [hv]; omega),by decide,hb',by rw [mul_one,hv]⟩
  · exact (obstruction h ha' hp' (abs_pos.mp (by rw [hd]; positivity)) hle
      (j:=j.val+1) (by omega) (by omega) hx hy).elim

theorem three_case (hb : 0 < b) (hn : 0 < N) (hB : |B| = 3^b)
    (hp : Period C (2*b) B)
    (hs : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b ∣ N*j)
    (ha : Active C) (h24 : Period C 24 (3^12)) (he : EvenPart 3 C)
    (hw : ∃ a z : ℚ, array 24 C = a • array 24 (pack 729 12 d3) + z • array 24 t3) :
    Supplied N B := two_lines check31 hb hn hB (by norm_num) hp hs ha h24 he hw

theorem halves_case (hb : 0 < b) (hn : 0 < N) (hB : |B| = (3/2)^b)
    (hp : Period C (2*b) B)
    (hs : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b ∣ N*j)
    (ha : Active C) (h24 : Period C 24 ((3/2)^12)) (he : EvenPart (3/2) C)
    (hw : ∃ a z : ℚ, array 24 C = a • array 24 d5 + z • array 24 t32) :
    Supplied N B := two_lines check32 hb hn hB (by norm_num) hp hs ha h24 he hw

theorem thirds_case (hb : 0 < b) (hn : 0 < N) (hp : Period C (2*b) B)
    (hs : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b ∣ N*j)
    (ha : Active C) (h12 : Period C 12 ((4/3)^6))
    (hw : ∃ a : ℚ, array 12 C = a • array 12 d4) : Supplied N B := by
  obtain ⟨a,h⟩ := hw
  have ha' : a ≠ 0 := by
    rintro rfl
    exact active_array (by decide) h12 ha (by rw [h,zero_smul])
  have hu : Period (seq 3) 12 ((4/3)^6) := by
    rw [show ((4:ℚ)/3)^6 = 4096/729 by norm_num]
    exact seq_period 3
  have eq : array 12 d4 = array 12 (seq 3) := by
    funext i
    exact (show ∀ i : Fin 12, d4 (i.val+1) = seq 3 (i.val+1) by decide +kernel) i
  rw [eq] at h
  have hv := period_agreement (by decide : 0<12) h12 (hu.scale a) h
  have h1 : C 1 ≠ 0 := by
    rw [hv 1 (by decide),Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero ha' (row_specs 3).2.2
  have hdv : 2*b ∣ N := by simpa using hs 1 (by decide) h1
  obtain ⟨m,hm⟩ := hdv
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn : 0 < 2*b*m)
  exact ascend (from_pair 3 (single_lift 3 (by omega) ((period_congr hv hp).unscale ha')))
    ⟨1,m,by decide,hm',by rw [pow_one],by rw [hm,one_mul,Nat.mul_comm]⟩

#print axioms three_case
#print axioms halves_case
#print axioms thirds_case
end BBP.Seven
end
