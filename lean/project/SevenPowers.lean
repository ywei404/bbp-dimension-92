import Coord
import SevenTypes

/-! # Rational weights for the six paired series
Each cosine is the mean of two powers. The scalar on the two radial
terms and the cosine pair is rational for each of the six tabulated
angles. The differenced block D6 follows by a rational linear combination.
-/
noncomputable section
namespace BBP.Seven
open BBP.Transform BBP.Pairs BBP.Mix BBP.Second Real

set_option maxHeartbeats 480000
set_option maxRecDepth 3000

private theorem cos_powers (t : ℝ) :
    RationalPowers (fun n : ℕ => (Real.cos (n*t) : ℂ)) := by
  apply (((RationalPowers.pure (Complex.exp ((t:ℂ)*Complex.I))).add
    (RationalPowers.pure (Complex.exp (-((t:ℂ)*Complex.I))))).smul (1/2)).congr
  intro n hn
  simp only [Pi.add_apply, ← Complex.exp_natCast_mul, Complex.ofReal_cos, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.cos, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  ring_nf

private theorem pair_powers (i : Mix.Row) :
    RationalPowers (fun n => (pair i n:ℂ)) := by
  have h1 := cos_powers (theta (beta i) (delta i))
  have h2 := cos_powers (psi (beta i) (delta i))
  have h3 := ((RationalPowers.pure 1).add (RationalPowers.pure (-1))).smul (-1)
  have h4 := (RationalPowers.pure (radius (beta i) (delta i))).mul ((h1.add h2).add h3)
  apply (h4.smul (normalizer i)).congr
  intro n hn
  have e := congrArg (fun t : ℝ => (t:ℂ)) (raw_pair i n hn)
  rw [raw, (angle_table i).2.2] at e
  push_cast at e
  rw [←e]
  simp only [Pi.add_apply, Pi.mul_apply, one_pow, Rat.cast_neg, Rat.cast_one, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

theorem seq_powers (i : Mix.Row) : RationalPowers (fun n => (seq i n:ℂ)) := by
  by_cases h : i = 5
  · subst i
    apply (((pair_powers 1).smul (9/5)).add ((pair_powers 5).smul (-4/5))).congr
    intro n _
    simp only [Pi.add_apply,pair, show (1:Mix.Row) ≠ 5 by decide, ite_false,ite_true]
    push_cast
    ring
  · exact (pair_powers i).congr fun n _ => by simp [pair,h]

theorem seq_sum (i : Mix.Row) :
    HasSum (fun n : ℕ => (seq i n : ℝ) / (n:ℝ)^2) (π^2) := by
  have h := input (by decide : 0 < (1:ℕ)) i
  rw [show dil 1 (seq i) = seq i by funext n; simp [dil, pad]] at h
  have hs : HasSum (fun n : ℕ => (seq i (n+1):ℝ) / ((n+1:ℕ):ℝ)^2) (π^2) := by
    simpa using combination_sum h
  apply (hasSum_nat_add_iff' 1).mp
  simpa using hs

theorem cert_of_powers {A : ℕ → ℚ} (h : RationalPowers (fun n => (A n:ℂ)))
    (hs : HasSum (fun n : ℕ => (A n:ℝ) / (n:ℝ)^2) (π^2)) :
    Cert (fun n => (A n:ℂ)) 1 := by
  have hm := hs.map Complex.ofRealCLM Complex.ofRealCLM.continuous
  have ht : HasSum (fun n : ℕ => (A n:ℂ) / (n:ℂ)^2) (((1:ℚ):ℂ) * (π:ℂ)^2) := by
    simpa [Function.comp_def] using hm
  simpa using Cert.rational h ht

theorem seq_cert (i : Mix.Row) : Cert (fun n => (seq i n:ℂ)) 1 :=
  cert_of_powers (seq_powers i) (seq_sum i)

#print axioms seq_cert
end BBP.Seven
end
