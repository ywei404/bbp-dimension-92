import SevenCarried
import SevenCert
import CoordPad
import ZeroPad
import CubicCertificate

/-! # Sufficiency under lift and rational linear combination
The witness retains the packed coefficients of the shorter block and
applies the degree-two padding factor. For the first test this amounts
to an additional scalar on a zero sum, and the coordinate test is
preserved by the root filter. -/
noncomputable section
namespace BBP.Seven
open BBP.Mix BBP.Grid BBP.Transform BBP.SmallKernel BBP.Second
open BBP.Dimension (u)

set_option maxHeartbeats 580000
set_option maxRecDepth 4000

variable {N L : ℕ} {B D : ℚ} {x y : ℂ}

private theorem zero_equiv {A : ℕ → ℚ} (hb : 1 < |B|) :
    HasSum (term 1 B N A) 0 ↔ value B N (array N A) = 0 := by
  simpa using (value_iff (A:=A) (N:=N) (x:=0) hb).symm

theorem Carried.add (h : Carried N B x) (g : Carried N B y) (hb : 1 < |B|) :
    Carried N B (x+y) := by
  obtain ⟨A,ha,hx⟩ := h
  obtain ⟨G,hg,hy⟩ := g
  refine ⟨A+G,?_,(hx.add hy).congr ?_⟩
  · rw [zero_equiv hb,show array N (A+G) = array N A + array N G by rfl,
      map_add,(zero_equiv hb).mp ha,(zero_equiv hb).mp hg,add_zero]
  · intro j _
    simp only [Pi.add_apply,pack,mul_add,Rat.cast_add]

theorem Carried.smul (h : Carried N B x) (hb : 1 < |B|) (q : ℚ) : Carried N B ((q:ℂ)*x) := by
  obtain ⟨A,ha,hx⟩ := h
  refine ⟨q • A,?_,(hx.smul q).congr ?_⟩
  · rw [zero_equiv hb,show array N (q • A) = q • array N A by rfl,
      map_smul,(zero_equiv hb).mp ha,smul_zero]
  · intro j _
    simp only [Pi.smul_apply,smul_eq_mul,pack,Rat.cast_mul]
    ring

theorem Carried.lift (h : Carried L D x) (hl : 0 < L) (hd : 1 < |D|)
    (hu : Lifts L D N B) : Carried N B x := by
  obtain ⟨A,ha,hx⟩ := h
  obtain ⟨k,m,hk,hm,rfl,rfl⟩ := hu
  let C := pad 2 m (pack D L A)
  have hp := period_pack hl D A
  have hc : Period C (k*m*L) (D^k) := lift_period hp hm k
  refine ⟨C,?_,((Cert.pad_iff hm hl hd hp).mpr hx).congr ?_⟩
  · rw [show k*m*L=m*(k*L) by ring]
    exact (zero_pad hm).mpr (pack_sum hk hl ha)
  · intro j hj
    exact congrArg (fun q : ℚ => (q:ℂ)) (period_eq_pack (by positivity) hc j hj)

theorem primitive_carried (i : Row) : Carried (length i) (radix i) 1 :=
  ⟨vector i,primitives i⟩

theorem rational_sufficiency (h : Supplied N B) (q : ℚ) : Carried N B (q:ℂ) := by
  obtain ⟨i,hi⟩ := h
  have hn := (specs i).1
  have hb := (specs i).2.2
  simpa only [mul_one] using ((primitive_carried i).smul hb q).lift (by omega) hb hi

theorem common_cubic {x : ℝ} (hx : x ∈ cubicSpace) : Carried 120 1048576 (x:ℂ) := by
  have h : Supplied 120 1048576 := by
    refine ⟨1,5,3,by decide,by decide,?_,?_⟩ <;> decide +kernel
  have h₁ : Carried 120 1048576 (u:ℂ) :=
    ⟨BBP.Evaluations.coefD9,BBP.Angle.d9_zero,BBP.Angle.d9_cert⟩
  have h₂ : Carried 120 1048576 ((u:ℂ)^2) :=
    ⟨BBP.Evaluations.coefD10,BBP.Angle.d10_zero,BBP.Angle.d10_cert⟩
  obtain ⟨a,b,c,rfl⟩ := (BBP.Second.coordinates x).mp hx
  have hb : 1 < |(1048576:ℚ)| := by norm_num
  push_cast
  exact ((rational_sufficiency h a).add (h₁.smul hb b) hb).add (h₂.smul hb c) hb

theorem cubic_sufficiency (h : Lifts 120 1048576 N B) {x : ℝ} (hx : x ∈ cubicSpace) :
    Carried N B (x:ℂ) :=
  (common_cubic hx).lift (by decide) (by norm_num) h

#print axioms Carried.lift
#print axioms rational_sufficiency
#print axioms cubic_sufficiency
end BBP.Seven
end
