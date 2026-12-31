import CubicResidues
import CubicUnpacked

/-! # The coordinate and logarithm conditions on the published D9 and D10 blocks -/
noncomputable section
namespace BBP.Angle
open BBP.Second BBP.Evaluations BBP.Transform
open BBP.Dimension (u)
set_option maxHeartbeats 2000000

private theorem scaled_period (s j : ℕ) :
    9/14*(weight s (j+120)*d (j+120)) =
      (((1048576:ℚ):ℝ)⁻¹) * (9/14*(weight s j*d j)) := by
  rw [d_shift]
  ring

theorem block_formula {s : ℕ} (hs : s=1 ∨ s=2) {A : ℕ → ℚ}
    (hA : ∀ i : Fin 120, dRat s (i.val+1) = 14/9*A (i.val+1)) :
    Cert (fun n => (pack 1048576 120 A n:ℂ)) ((u:ℂ)^s) ∧
    HasSum (term 1 1048576 120 A) 0 ∧
    HasSum (fun n : ℕ => (pack 1048576 120 A n:ℂ)/(n:ℂ)) 0 := by
  have he (j : ℕ) (hj : j ∈ Finset.Icc 1 120) : 9/14*(weight s j*d j) = (A j:ℝ) := by
    obtain ⟨H,J⟩ := Finset.mem_Icc.mp hj
    have h := hA ⟨j-1,by omega⟩
    simp only [Nat.sub_add_cancel H] at h
    rw [(weighted hs j).2,h]
    push_cast
    ring
  have hp (n : ℕ) (hn : 0 < n) :
      (pack 1048576 120 A n:ℂ) = 9/14*(dRat s n:ℂ) := by
    have h := unpack_real (c:=fun j => 9/14*(weight s j*d j)) (by decide)
      (scaled_period s) he n hn
    rw [(weighted hs n).2] at h
    simpa using congrArg Complex.ofReal h
  have h₀ : HasSum (fun n : ℕ => 9/14*(dRat s n:ℂ)/(n:ℂ)) 0 := by
    simpa only [mul_zero,mul_div_assoc] using (projected_zero hs).mul_left (9/14:ℂ)
  refine ⟨?_,?_,?_⟩
  · have h := (projected_cert hs).smul (9/14:ℂ)
    rw [show (9/14:ℂ)*(14/9*(u:ℂ)^s)=(u:ℂ)^s by ring] at h
    exact h.congr (fun n hn => (hp n hn).symm)
  · apply seriesBlock (c:=fun j => 9/14*(weight s j*d j)) (by decide)
      (by decide) _ (scaled_period s) he
    rw [← Complex.hasSum_ofReal]
    simpa only [fun n => (weighted hs n).2,pow_one,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_ratCast,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_zero] using h₀
  refine h₀.congr_fun ?_
  intro n
  by_cases hn : n=0
  · simp [hn]
  rw [hp n (by omega)]

theorem d9_cert :
    Cert (fun n => (pack 1048576 120 coefD9 n:ℂ)) (u:ℂ) := by
  simpa only [pow_one] using
    (block_formula (s:=1) (by decide) (A:=coefD9) (fun i => (coefficient_table.2 i).1)).1

theorem d10_cert :
    Cert (fun n => (pack 1048576 120 coefD10 n:ℂ)) ((u:ℂ)^2) :=
  (block_formula (s:=2) (by decide) (A:=coefD10) (fun i => (coefficient_table.2 i).2)).1

theorem d9_zero : HasSum (term 1 1048576 120 coefD9) 0 :=
  (block_formula (s:=1) (by decide) (A:=coefD9) (fun i => (coefficient_table.2 i).1)).2.1

theorem d10_zero : HasSum (term 1 1048576 120 coefD10) 0 :=
  (block_formula (s:=2) (by decide) (A:=coefD10) (fun i => (coefficient_table.2 i).2)).2.1

theorem d9_zero_raw : HasSum (fun n : ℕ => (pack 1048576 120 coefD9 n:ℂ)/(n:ℂ)) 0 :=
  (block_formula (s:=1) (by decide) (A:=coefD9) (fun i => (coefficient_table.2 i).1)).2.2

theorem d10_zero_raw : HasSum (fun n : ℕ => (pack 1048576 120 coefD10 n:ℂ)/(n:ℂ)) 0 :=
  (block_formula (s:=2) (by decide) (A:=coefD10) (fun i => (coefficient_table.2 i).2)).2.2

#print axioms d9_cert
#print axioms d10_cert
#print axioms d9_zero
#print axioms d10_zero
end BBP.Angle
end
