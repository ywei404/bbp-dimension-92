import LogGridAction
import LogGridFourier
import SpectrumCoord

/-! # The odd tests follow from the rational-coordinate certificate -/
noncomputable section
namespace BBP.LogGrid
open Finset BBP.Prime13 BBP.Analytic BBP.Transform BBP.Second BBP.Mix BBP.Grid
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

variable {h a N : ℕ} {A : ℕ → ℚ} {x ρ : ℝ} {z : ℂ} {γ : RadAut}

private theorem twisted_sum (hn : 0 < 120*h) (hz : IsPrimitiveRoot z (120*h))
    (hp : 0 < ρ) (he : ρ^(2*h) = 1/2) (hg : γ z = z^a)
    (hi : ∀ j : ℕ, (j:ZMod h) = 1 →
      γ ((ρ:ℂ)⁻¹^(j-1)) = (sign h a j:ℂ) * (ρ:ℂ)⁻¹^(j-1))
    (hr : OnResidue h (120*h) 1 A) :
    HasSum (fun n : ℕ => (∑ i : Fin (120*h),
      twisted ρ γ (-rawWeight (120*h) A (ρ*z^i.val)) *
        ((ρ:ℂ)*z^i.val)^n)/(n:ℂ)^2) ((odd h a ρ A):ℂ) := by
  let N := 120*h
  let W (j : ℕ) := ((A j:ℂ)/N) * ((sign h a j:ℂ) * (ρ:ℂ)⁻¹^j)
  let Y (j : ℕ) := W j * ((N:ℂ)*D h ρ (a*j%N) - (N:ℂ)*D h ρ ((N-a*j%N)%N))
  have hw : (odd h a ρ A:ℂ) = ∑ j ∈ Icc 1 N, Y j := by
    rw [odd,Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    change (((A j:ℝ) * (sign h a j * ρ⁻¹^j) *
      (D h ρ (a*j%N) - D h ρ ((N-a*j%N)%N)) : ℝ):ℂ) = _
    unfold Y W
    push_cast
    have hn' : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [hw]
  let f (r n : ℕ) := (∑ i : Fin N, (z^r)⁻¹^i.val * ((ρ:ℂ)*z^i.val)^n)/(n:ℂ)^2
  have ht (j : ℕ) : HasSum (fun n => W j * (f (a*j) n - f (N-a*j%N) n)) (Y j) :=
    ((D_fourier hn hz he (a*j)).sub (D_fourier hn hz he (N-a*j%N))).mul_left (W j)
  apply (hasSum_sum (s:=Icc 1 N) (fun j _ => ht j)).congr_fun
  intro n
  simp only [twisted_weight hn hz hp hg hi hr,Finset.sum_mul]
  rw [sum_comm (s:=univ) (t:=Icc 1 (120*h)),sum_div]
  refine sum_congr rfl fun j _ => ?_
  unfold f
  rw [← sub_div,← sum_sub_distrib,← mul_div_assoc,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul,← mul_assoc (W j)]

theorem odd_of_cert (hh : h=2 ∨ h=3 ∨ h=5) (ha : a=1 ∨ (h=2 ∧ a=11))
    (hr : OnResidue h (120*h) 1 A)
    (hs : Cert (fun n => (pack (2^60) (120*h) A n:ℂ)) (x:ℂ))
    {ρ : ℝ} (hp : 0 < ρ) (he : ρ^(2*h) = 1/2) : odd h a ρ A = 0 := by
  have hn : 0 < 120*h := by omega
  let z := Complex.exp (2*Real.pi*Complex.I/(120*h:ℕ))
  have hz : IsPrimitiveRoot z (120*h) := Complex.isPrimitiveRoot_exp _ hn.ne'
  obtain ⟨γ,hg,hi⟩ := choose_sigma ha hz he
  have ht : (ρ:ℂ)^(120*h) = (((2:ℚ)^60:ℚ):ℂ)⁻¹ := by
    rw [← Complex.ofReal_pow,show 120*h = 2*h*60 by omega,pow_mul,he]
    norm_num
  have ht0 : (ρ:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let b (i : Fin (120*h)) := (ρ:ℂ)*z^i.val
  let w (i : Fin (120*h)) := -rawWeight (120*h) A (b i)
  have rep (n : ℕ) (h0 : 0 < n) :
      (pack (2^60) (120*h) A n:ℂ) = ∑ i, w i*b i^n := by
    rw [spectrum hn hz ht ht0 (period_pack hn (2^60) A) n h0]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [b,w]
    congr 2
    unfold rawWeight
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := mem_Icc.mp hj
    simp [pack,Nat.div_eq_of_lt (show j-1 < 120*h by omega),
      Nat.mod_eq_of_lt (show j-1 < 120*h by omega),Nat.sub_add_cancel h1]
  have ht' := hs.test b w rep (twisted ρ γ)
  rw [twisted_real,zero_mul] at ht'
  have hy := (twisted_sum hn hz hp he hg hi hr).unique ht'
  exact_mod_cast hy

#print axioms odd_of_cert
end BBP.LogGrid
end
