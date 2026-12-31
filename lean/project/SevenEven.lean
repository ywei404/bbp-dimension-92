import SevenPeriod
import SevenCert
import CoordPad

/-! # The four even logarithmic relations and their dilogarithms
At degree two the two classical short blocks D2 and D7 give the first
two normalizations. The length-24 rows come from the doubled D1 and
a difference of D2 and D6. Each identity holds on the whole positive
sequence, so its coordinate certificate is retained. -/
noncomputable section
namespace BBP.Seven
open BBP.Transform BBP.SmallKernel BBP.Second BBP.Mix BBP.Grid Real
set_option maxHeartbeats 750000
set_option maxRecDepth 4500

theorem z8_cert : Cert (fun n => (pack 16 8 z8 n:ℂ)) ((1/32:ℚ):ℂ) := by
  have h : Cert (fun n => (pack 16 8 d2 n:ℂ)) 1 := cert 1
  have e : (fun n => (1/32:ℚ) * d2 n) = z8 := by
    funext n
    unfold d2 z8
    ring
  have g := h.smul ((1/32:ℚ):ℂ)
  rw [mul_one] at g
  apply g.congr
  intro j _
  rw [←e,pack,pack]
  push_cast
  ring

theorem zr_cert : Cert (fun n => (pack (-1024) 20 zr n:ℂ)) ((3/80:ℚ):ℂ) := by
  have h : Cert (fun n => (pack (-1024) 20 d7 n:ℂ)) 1 := cert 6
  have e : (fun n => (3/80:ℚ) * d7 n) = zr := by
    funext n
    unfold d7 zr
    ring
  have g := h.smul ((3/80:ℚ):ℂ)
  rw [mul_one] at g
  apply g.congr
  intro j _
  rw [←e,pack,pack]
  push_cast
  ring

theorem extra1_cert : Cert (fun n => (pack 4096 24 extra1 n:ℂ)) ((1/72:ℚ):ℂ) := by
  have hp := period_pack (by decide : 0 < (6:ℕ)) 64 d1
  have hc : Cert (fun n => (pack 64 6 d1 n:ℂ)) 1 := cert 0
  have h := ((Cert.pad_iff (m:=2) (by decide) (by decide) (by norm_num) hp).mpr hc).smul
    ((1/72:ℚ):ℂ)
  rw [mul_one] at h
  have hp' := (lift_period hp (by decide : 0< (2:ℕ)) 2).scale (1/72)
  rw [show (64:ℚ)^2 = 4096 by norm_num,show 2*2*(6:ℕ) = 24 by rfl] at hp'
  have he : array 24 ((1/72:ℚ) • dil 2 (pack 64 6 d1)) = array 24 (pack 4096 24 extra1) := by
    funext i
    exact (show ∀ i : Fin 24, (1/72:ℚ)*dil 2 (pack 64 6 d1) (i.val+1) =
      pack 4096 24 extra1 (i.val+1) by decide +kernel) i
  have ha := period_agreement (by decide) hp' (period_pack (by decide) _ _) he
  apply h.congr
  intro j hj
  rw [← ha _ hj, Pi.smul_apply,smul_eq_mul,Rat.cast_mul]
  rfl

theorem extra2_cert : Cert (fun n => (pack 4096 24 extra2 n:ℂ)) ((1/36:ℚ):ℂ) := by
  have h₆ : Cert (fun n => (pack (-64) 12 d6 n:ℂ)) 1 := cert 5
  have h := (z8_cert.smul ((2:ℚ):ℂ)).add (h₆.smul ((-5/144:ℚ):ℂ))
  rw [show ((2:ℚ):ℂ)*((1/32:ℚ):ℂ)+((-5/144:ℚ):ℂ)*1=((1/36:ℚ):ℂ) by norm_num] at h
  have hp := ((period_pack (by decide : 0 < (8:ℕ)) 16 z8).iterate 3).scale 2
  have hq := ((period_pack (by decide : 0 < (12:ℕ)) (-64) d6).iterate 2).scale (-5/144)
  rw [show (16:ℚ)^3 = 4096 by norm_num,show 3*(8:ℕ) = 24 by rfl] at hp
  rw [show (-64:ℚ)^2 = 4096 by norm_num,show 2*(12:ℕ) = 24 by rfl] at hq
  have he : array 24 ((2:ℚ) • pack 16 8 z8 + (-5/144:ℚ) • pack (-64) 12 d6) =
      array 24 (pack 4096 24 extra2) := by
    funext i
    exact (show ∀ i : Fin 24, 2*pack 16 8 z8 (i.val+1) + (-5/144:ℚ)*pack (-64) 12 d6 (i.val+1) =
      pack 4096 24 extra2 (i.val+1) by decide +kernel) i
  have ha := period_agreement (by decide) (hp.add hq) (period_pack (by decide) _ _) he
  apply h.congr
  intro j hj
  rw [← ha _ hj]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_add,Rat.cast_mul]

theorem cert_term {A : ℕ → ℚ} {L : ℕ} {D : ℚ} {x : ℝ} (hl : 0 < L)
    (h : Cert (fun n => (pack D L A n:ℂ)) (x:ℂ)) :
    HasSum (term 2 D L A) (x*π^2) := by
  have hs : HasSum (fun n : ℕ => (pack D L A n:ℝ)/(n:ℝ)^2) (x*π^2) := by
    rw [← Complex.hasSum_ofReal]
    simpa using h.sum
  have ht : HasSum (fun n : ℕ => (pack D L A (n+1):ℝ)/((n+1:ℕ):ℝ)^2) (x*π^2) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hs
  refine (group_hasSum hl ht).congr_fun ?_
  intro n
  rw [term,Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j,Finset.mem_range.mp hj⟩
  · exact fun _ _ _ _ he => Nat.add_right_cancel he
  · intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-1,Finset.mem_range.mpr (by omega),Nat.sub_add_cancel hj⟩
  · intro j hj
    rw [Nat.add_assoc (L*n) j 1,pack_at _ _ _ _ _
      (Finset.mem_Icc.mpr ⟨Nat.succ_pos j,Finset.mem_range.mp hj⟩),
      Rat.cast_mul,Rat.cast_pow,Rat.cast_inv,mul_div_assoc]

theorem z8_sum : HasSum (term 2 16 8 z8) ((1/32:ℝ)*π^2) :=
  cert_term (by decide) (by simpa using z8_cert)

theorem zr_sum : HasSum (term 2 (-1024) 20 zr) ((3/80:ℝ)*π^2) :=
  cert_term (by decide) (by simpa using zr_cert)

theorem extra1_sum : HasSum (term 2 4096 24 extra1) ((1/72:ℝ)*π^2) :=
  cert_term (by decide) (by simpa using extra1_cert)

theorem extra2_sum : HasSum (term 2 4096 24 extra2) ((1/36:ℝ)*π^2) :=
  cert_term (by decide) (by simpa using extra2_cert)

#print axioms z8_sum
#print axioms zr_sum
#print axioms extra1_sum
#print axioms extra2_sum
end BBP.Seven
end
