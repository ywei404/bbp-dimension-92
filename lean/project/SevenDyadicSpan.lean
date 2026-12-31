import SevenEven
import CubicAttain
import SevenDual

/-! # Summing the dyadic logarithmic kernel at degree two

The four even rows have rational multiples of π². Consequently any
rational subspace containing π² and the three odd sums contains the
value of every normalized block in the logarithmic kernel. -/
noncomputable section
namespace BBP.Seven
open BBP.Transform BBP.SmallKernel BBP.Second Real

set_option maxHeartbeats 950000
set_option maxRecDepth 5200

def evenBlock (a b d e : ℚ) : ℕ → ℚ :=
  (a • pack 16 8 z8 + b • pack (-1024) 20 zr) +
    (d • pack 4096 24 extra1 + e • pack 4096 24 extra2)

def oddBlock (c f g : ℚ) : ℕ → ℚ :=
  c • pack (-1024) 20 zi + (f • pack 4096 24 extra3 + g • pack 4096 24 extra4)

theorem split_coefficients {A : ℕ → ℚ} (hz : HasSum (term 1 (2^60) 120 A) 0) :
    ∃ a b c d e f g : ℚ, ∀ i : Fin 120, A (i.val+1) =
      (evenBlock a b d e + oddBlock c f g) (i.val+1) := by
  obtain ⟨x,hx⟩ := zero_coefficients hz
  refine ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,?_⟩
  intro i
  have h := congrFun hx.symm i
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  change A (i.val+1) = x 0 * pack 16 8 z8 (i.val+1) +
      (x 1 * pack (-1024) 20 zr (i.val+1) +
      (x 2 * pack (-1024) 20 zi (i.val+1) +
      (x 3 * pack 4096 24 extra1 (i.val+1) +
      (x 4 * pack 4096 24 extra2 (i.val+1) +
      (x 5 * pack 4096 24 extra3 (i.val+1) + x 6 * pack 4096 24 extra4 (i.val+1)))))) at h
  rw [h]
  simp only [evenBlock,oddBlock,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable {P : Submodule ℚ ℝ} {A C : ℕ → ℚ}

private def Inside (P : Submodule ℚ ℝ) (A : ℕ → ℚ) : Prop :=
  ∃ x ∈ P, HasSum (term 2 (2^60) 120 A) x

private theorem Inside.add (h : Inside P A) (k : Inside P C) : Inside P (A+C) := by
  obtain ⟨x,hx,hs⟩ := h
  obtain ⟨y,hy,ht⟩ := k
  refine ⟨x+y,P.add_mem hx hy,(hs.add ht).congr_fun ?_⟩
  intro n
  simp only [term,Pi.add_apply,Rat.cast_add,add_div,Finset.sum_add_distrib,mul_add]

private theorem Inside.scale (h : Inside P A) (a : ℚ) : Inside P (a • A) := by
  obtain ⟨x,hx,hs⟩ := h
  refine ⟨a • x,P.smul_mem a hx,?_⟩
  rw [Rat.smul_def]
  refine (hs.mul_left (a:ℝ)).congr_fun ?_
  intro n
  simp only [term,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_div_assoc,←Finset.mul_sum]
  ring

private theorem combine {D : ℚ} {N k : ℕ} (hk : 0 < k) (hn : 0 < N)
    (hN : k*N=120) (hd : D^k=2^60)
    (h : ∃ x ∈ P, HasSum (term 2 D N A) x) : Inside P (pack D N A) := by
  obtain ⟨x,hx,hs⟩ := h
  refine ⟨x,hx,?_⟩
  rw [←hd,←hN,funext (pack_term 2 D hn A k)]
  exact group_hasSum hk hs

private theorem rational_factor (hpi : π^2 ∈ P) (q : ℚ) : (q:ℝ)*π^2 ∈ P := by
  simpa only [Rat.smul_def] using P.smul_mem q hpi

theorem dyadic_span {P : Submodule ℚ ℝ} (hpi : π^2 ∈ P)
    (ho : (∃ x ∈ P, HasSum (term 2 (-1024) 20 zi) x) ∧
          (∃ x ∈ P, HasSum (term 2 4096 24 extra3) x) ∧
          (∃ x ∈ P, HasSum (term 2 4096 24 extra4) x))
    {A : ℕ → ℚ} {x : ℝ}
    (hz : HasSum (term 1 (2^60) 120 A) 0) (hs : HasSum (term 2 (2^60) 120 A) x) :
    x ∈ P := by
  have h1 : Inside P (pack 16 8 z8) :=
    combine (k:=15) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_,by simpa using rational_factor hpi (1/32),Seven.z8_sum⟩
  have h2 : Inside P (pack (-1024) 20 zr) :=
    combine (k:=6) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_,by simpa using rational_factor hpi (3/80),Seven.zr_sum⟩
  have h3 := combine (k:=6) (N:=20) (D:=-1024) (by decide) (by decide) (by decide)
    (by norm_num) ho.1
  have h4 : Inside P (pack 4096 24 extra1) :=
    combine (k:=5) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_,by simpa using rational_factor hpi (1/72),Seven.extra1_sum⟩
  have h5 : Inside P (pack 4096 24 extra2) :=
    combine (k:=5) (by decide) (by decide) (by decide) (by norm_num)
      ⟨_,by simpa using rational_factor hpi (1/36),Seven.extra2_sum⟩
  have h6 := combine (k:=5) (N:=24) (D:=4096) (by decide) (by decide) (by decide)
    (by norm_num) ho.2.1
  have h7 := combine (k:=5) (N:=24) (D:=4096) (by decide) (by decide) (by decide)
    (by norm_num) ho.2.2
  obtain ⟨a,b,c,d,e,f,g,he⟩ := split_coefficients hz
  have hE : Inside P (evenBlock a b d e) :=
    ((h1.scale a).add (h2.scale b)).add ((h4.scale d).add (h5.scale e))
  have hO : Inside P (oddBlock c f g) := (h3.scale c).add ((h6.scale f).add (h7.scale g))
  obtain ⟨y,hy,ht⟩ := hE.add hO
  rwa [hs.unique (term_congr ht he)]

#print axioms dyadic_span
end BBP.Seven
end
