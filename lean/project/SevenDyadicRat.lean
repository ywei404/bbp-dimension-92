import SevenDyadicSpan
import OddCert

/-! # The coordinate test eliminates the remaining three dyadic rows

The four explicitly evaluated directions have rational certificates.
After subtracting them, the three remaining directions satisfy the odd
reflection identity. Complex conjugation negates their weights, while
fixing their real multiplier. -/
noncomputable section
namespace BBP.Seven
open BBP.Transform BBP.SmallKernel BBP.Second BBP.Mix BBP.Grid

set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

private def RationalRow (A : ℕ → ℚ) : Prop :=
  ∃ x : ℚ, Cert (fun n => (pack (2^60) 120 A n:ℂ)) (x:ℂ)

private theorem row {B : ℚ} {N k : ℕ} {A : ℕ → ℚ} {x : ℚ}
    (hn : 0 < N) (hl : k*N=120) (hb : B^k=2^60)
    (h : Cert (fun n => (pack B N A n:ℂ)) (x:ℂ)) : RationalRow (pack B N A) := by
  have hp := (period_pack hn B A).iterate k
  rw [hl,hb] at hp
  refine ⟨x,h.congr ?_⟩
  exact fun n hn => congrArg (fun q : ℚ => (q:ℂ)) (period_eq_pack (by decide) hp n hn)

private theorem RationalRow.scale {A : ℕ → ℚ} (h : RationalRow A) (a : ℚ) :
    RationalRow (a • A) := by
  obtain ⟨x,hx⟩ := h
  refine ⟨a*x,?_⟩
  rw [Rat.cast_mul]
  apply (hx.smul a).congr
  intro n _
  simp only [pack, Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
  ring

private theorem RationalRow.add {A B : ℕ → ℚ} (h : RationalRow A) (k : RationalRow B) :
    RationalRow (A+B) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  refine ⟨x+y,?_⟩
  rw [Rat.cast_add]
  apply (hx.add hy).congr
  intro n _
  simp only [pack,Pi.add_apply,mul_add,Rat.cast_add]

private theorem rational_even (a b d e : ℚ) : RationalRow (evenBlock a b d e) := by
  have h1 := row (k:=15) (N:=8) (B:=16) (by decide) (by decide) (by norm_num) z8_cert
  have h2 := row (k:=6) (N:=20) (B:=-1024) (by decide) (by decide) (by norm_num) zr_cert
  have h4 := row (k:=5) (N:=24) (B:=4096) (by decide) (by decide) (by norm_num) extra1_cert
  have h5 := row (k:=5) (N:=24) (B:=4096) (by decide) (by decide) (by norm_num) extra2_cert
  exact ((h1.scale a).add (h2.scale b)).add ((h4.scale d).add (h5.scale e))

private def OddRow (A : ℕ → ℚ) : Prop :=
  A 120 = 0 ∧ ∀ j : ℕ, 0 < j → j < 120 → A j * 2^j + 2^60 * A (120-j) = 0

private theorem odd_check {A : ℕ → ℚ} (h : A 120 = 0)
    (k : ∀ i : Fin 119, A (i.val+1) * 2^(i.val+1) + 2^60*A (120-(i.val+1)) = 0) :
    OddRow A := by
  refine ⟨h,fun j hj hl => ?_⟩
  simpa only [Nat.sub_add_cancel hj] using (k ⟨j-1,by omega⟩)

private theorem odd_i : OddRow (pack (-1024) 20 zi) :=
  odd_check (by decide +kernel) (by decide +kernel)
private theorem odd_3 : OddRow (pack 4096 24 extra3) :=
  odd_check (by decide +kernel) (by decide +kernel)
private theorem odd_4 : OddRow (pack 4096 24 extra4) :=
  odd_check (by decide +kernel) (by decide +kernel)

private theorem odd_all (c f g : ℚ) : OddRow (oddBlock c f g) := by
  constructor
  · simp only [oddBlock,Pi.add_apply,Pi.smul_apply,smul_eq_mul,odd_i.1,odd_3.1,odd_4.1,
      mul_zero,add_zero]
  intro j hj hl
  simp only [oddBlock,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination c * (odd_i.2 j hj hl) + f * (odd_3.2 j hj hl) + g * (odd_4.2 j hj hl)

theorem dyadic_rat {A : ℕ → ℚ} {x : ℝ}
    (hz : HasSum (term 1 (2^60) 120 A) 0)
    (hs : Cert (fun n => (pack (2^60) 120 A n:ℂ)) (x:ℂ)) : ∃ q : ℚ, x = q := by
  obtain ⟨a,b,c,d,e,f,g,he⟩ := split_coefficients hz
  obtain ⟨q,hq⟩ := rational_even a b d e
  have h : Cert (fun n => (pack (2^60) 120 (oddBlock c f g) n:ℂ)) ((x-(q:ℝ):ℝ):ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_ratCast,sub_eq_add_neg,
      show -(q:ℂ) = -1*(q:ℂ) by ring]
    apply (hs.add (hq.smul (-1))).congr
    intro n _
    have ht := he ⟨(n-1)%120,Nat.mod_lt _ (by decide)⟩
    change A ((n-1)%120+1) = _ at ht
    simp only [Pi.add_apply,pack,ht,Rat.cast_mul,Rat.cast_add]
    ring
  have ho := odd_all c f g
  exact ⟨q,sub_eq_zero.mp (odd_zero (c:=2) (N:=120) (B:=2^60)
    (by decide) (by norm_num) (by norm_num) (by norm_num) ho.1 ho.2 h)⟩

#print axioms dyadic_rat
end BBP.Seven
end
