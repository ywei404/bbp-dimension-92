import SevenDual

/-! # Dyadic rational coverage from the logarithmic kernel

Among the seven independent logarithmic relations the only nonzero
direction supported on the even offsets is D1 with dilation two. No
nonzero direction survives on multiples of three or five. For full
support the least even signed shift divides 120. The finite alternatives
below either give one of D1, D2, D6, D7 or a forbidden shift.
-/
noncomputable section
namespace BBP.Seven
open BBP.Mix BBP.Transform BBP.Grid BBP.SmallKernel
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {C : ℕ → ℚ} {b N : ℕ} {B : ℚ}

private def ratio (r : ℕ) (s : Bool) : ℚ := if s then -(2^r) else 2^r

private abbrev Possible (r : ℕ) (D : ℚ) : Prop :=
  (r ∣ 15 ∧ D^(15/r) = 32768) ∨
  (r ∣ 15 ∧ D^(15/r) = -32768) ∨
  (r ∣ 10 ∧ D^(10/r) = 1024) ∨
  (r ∣ 2 ∧ D^(2/r) = -4) ∨
  (4 ∣ r ∧ D = 16^(r/4)) ∨
  (6 ∣ r ∧ D = 64^(r/6)) ∨
  (6 ∣ r ∧ D = (-64)^(r/6)) ∨
  (10 ∣ r ∧ D = (-1024)^(r/10))

private theorem table : ∀ r : Fin 61, ∀ s : Bool, 0 < r.val → r.val ∣ 60 →
    (ratio r.val s)^(60/r.val) = 2^60 → Possible r.val (ratio r.val s) := by
  decide +kernel

private theorem full_dyadic {r : ℕ} {D : ℚ} (hr : 0 < r) (hd : |D| = 2^r)
    (hp : Period C (2*r) D) (he : r ∣ 60 ∧ (2:ℚ)^60 = D^(60/r))
    (hc : arr C ≠ 0) (hz : ZeroBlock C) : Supplied (2*r) D := by
  obtain ⟨s,hs⟩ : ∃ s, D = ratio r s := by
    rcases (abs_eq (by positivity : (0:ℚ) ≤ 2^r)).mp hd with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have poss : Possible r D := by
    rw [hs]
    have hle := Nat.le_of_dvd (by decide : 0 < 60) he.1
    exact table ⟨r,by omega⟩ s hr he.1 (hs ▸ he.2.symm)
  have iter (t : ℕ) (R : ℚ) (h : r ∣ t) (hr : D^(t/r) = R) : Period C (2*t) R := by
    have hh := hp.iterate (t/r)
    rwa [mul_left_comm, Nat.div_mul_cancel h,hr] at hh
  rcases poss with h|h|h|h|h|h|h|h
  · exact (reject_shiftP30 hc hz (iter 15 _ h.1 h.2)).elim
  · exact (reject_shiftN30 hc hz (iter 15 _ h.1 h.2)).elim
  · exact (reject_shiftP20 hc hz (iter 10 _ h.1 h.2)).elim
  · exact (reject_shiftN4 hc hz (iter 2 _ h.1 h.2)).elim
  · have he := Nat.div_mul_cancel h.1
    exact ⟨1,r/4,1,by omega,by decide,h.2,by change 2*r = r/4*1*8; omega⟩
  · have he := Nat.div_mul_cancel h.1
    exact ⟨0,r/6,2,by omega,by decide,h.2,by change 2*r = r/6*2*6; omega⟩
  · have he := Nat.div_mul_cancel h.1
    exact ⟨5,r/6,1,by omega,by decide,h.2,by change 2*r = r/6*1*12; omega⟩
  · have he := Nat.div_mul_cancel h.1
    exact ⟨6,r/10,1,by omega,by decide,h.2,by change 2*r = r/10*1*20; omega⟩

private theorem sparse_identity : ∀ i : Fin 60,
    zeroVec 3 ⟨2*i.val+1,by omega⟩ = (1/18) * seq 0 (i.val+1) := by
  decide +kernel

private theorem even_dyadic (hb : 0 < b) (hn : 0 < N) (hp : Period C (2*b) B)
    (hs : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b ∣ N*j)
    (h120 : Period C 120 ((2:ℚ)^60)) (hc : arr C ≠ 0)
    {a : ℚ} (ha : arr C = a • zeroVec 3) : Supplied N B := by
  have h0 : a ≠ 0 := by
    rintro rfl
    exact hc (by rw [ha,zero_smul])
  let g : ℕ → ℚ := fun j => C (2*j)
  have h60 : Period g 60 ((2:ℚ)^60) := by
    intro j hj
    simp only [g,mul_add]
    exact h120 _ (by omega)
  have h60' : Period (seq 0) 60 ((2:ℚ)^60) := by
    rw [show (2:ℚ)^60 = 64^10 by norm_num]
    exact (seq_period 0).iterate 10
  have hval : array 60 g = array 60 ((a*(1/18)) • seq 0) := by
    funext i
    have he := congrFun ha ⟨2*i.val+1,by omega⟩
    rw [Pi.smul_apply,smul_eq_mul,sparse_identity,← mul_assoc] at he
    change C (2*(i.val+1)) = _
    rw [show 2*(i.val+1) = 2*i.val+1+1 by omega]
    exact he
  have hg := period_agreement (by decide : 0 < 60) h60 (h60'.scale _) hval
  have hp' : Period g b B := by
    intro j hj
    simp only [g,mul_add]
    exact hp _ (by omega)
  have hu := (period_congr hg hp').unscale (show a*(1/18) ≠ 0 from
    mul_ne_zero h0 (by norm_num))
  have hh : C 2 ≠ 0 := by
    change g 1 ≠ 0
    rw [hg 1 (by decide),Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (mul_ne_zero h0 (by norm_num)) (row_specs 0).2.2
  have hdiv := hs 2 (by decide) hh
  rw [Nat.mul_comm N 2] at hdiv
  obtain ⟨m,hm⟩ := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdiv
  have hm' : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hn : 0 < b*m)
  exact ascend (from_pair 0 (single_lift 0 hb hu))
    ⟨1,m,by decide,hm',by rw [pow_one],by rw [hm,one_mul,Nat.mul_comm]⟩

theorem dyadic (hb : 0 < b) (hn : 0 < N) (hB : |B| = 2^b)
    (hp : Period C (2*b) B)
    (hs : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b ∣ N*j)
    (ha : Active C) (h120 : Period C 120 ((2:ℚ)^60))
    (hz : HasSum (term 1 (2^60) 120 C) 0) : Supplied N B := by
  have hc := active_array (by decide) h120 ha
  rcases sparse_or_full hs h120 with hd|⟨p,he,hu⟩
  · obtain ⟨r,D,hr,hd',hq,hw⟩ := smallest hb hB (by norm_num) ha hp
    exact inherited hr hb hd hn (hw b _ hp)
      (full_dyadic hr hd' hq (hw 60 _ h120) hc hz)
  rcases he with rfl|rfl|rfl
  · obtain ⟨a,h⟩ := sparse_two hz hu
    exact even_dyadic hb hn hp hs h120 hc h
  · exact (reject_off3 hc hz hu).elim
  · exact (reject_off5 hc hz hu).elim

#print axioms dyadic
end BBP.Seven
end
