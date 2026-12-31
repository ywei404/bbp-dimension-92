import SevenDyadicRat
import SevenLift
import RationalProjection
/-! At order one the transformed real multiplier is always rational. -/
noncomputable section
namespace BBP.Second
open BBP.Mix BBP.LogGrid BBP.Transform BBP.SmallKernel BBP.Prime13 BBP.Grid
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000

variable {N : ℕ} {A E T : ℕ → ℚ} {c B a b : ℚ} {x : ℝ}

private theorem remaining (hn : 0 < N) (hc : 1 < c) (hb : 1 < |B|) (he : B^2 = c^N)
    (hs : Cert (fun n => (pack B N A n:ℂ)) (x:ℂ))
    (ha : array N A = a • array N E + b • array N T)
    (hw : Cert (fun n => (pack B N E n:ℂ)) 1)
    (hT : T N = 0)
    (ht : ∀ i : Fin (N-1), T (i.val+1)*c^(i.val+1)+B*T (N-(i.val+1)) = 0) :
    ∃ q : ℚ, x = q := by
  have h : Cert (fun n => (pack B N (b • T) n:ℂ)) ((x-(a:ℝ):ℝ):ℂ) := by
    rw [Complex.ofReal_sub,Complex.ofReal_ratCast,sub_eq_add_neg,
      show -(a:ℂ) = -(a:ℂ)*1 by ring]
    refine (hs.add (hw.smul (-(a:ℂ)))).congr ?_
    intro n _
    have eq := congrFun ha ⟨(n-1)%N,Nat.mod_lt _ hn⟩
    simp only [array,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at eq
    simp only [pack,eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_add,Rat.cast_mul]
    ring
  refine ⟨a,sub_eq_zero.mp (odd_zero hn hc hb he (by simp [hT]) ?_ h)⟩
  intro j hj hlt
  have hh := ht ⟨j-1,by omega⟩
  simp only [Nat.sub_add_cancel hj] at hh
  simp only [Pi.smul_apply,smul_eq_mul]
  linear_combination b * hh

theorem target_unique {f : ℕ → ℂ} {x y : ℂ} (hf : Cert f x) (hg : Cert f y) : x = y :=
  mul_right_cancel₀ (by exact_mod_cast pow_ne_zero 2 Real.pi_ne_zero : (Real.pi:ℂ)^2 ≠ 0)
    (hf.sum.unique hg.sum)

theorem unit31 (hz : HasSum (term 1 (3^12) 24 A) 0)
    (hs : Cert (fun n => (pack (3^12) 24 A n:ℂ)) (x:ℂ)) : ∃ q : ℚ, x = q := by
  obtain ⟨a,b,ha⟩ := span31 A hz
  have hw : Cert (fun n => (pack 729 12 d3 n:ℂ)) 1 := Seven.cert 2
  have hp := (period_pack (by decide : 0 < 12) 729 d3).iterate 2
  rw [show (729:ℚ)^2=3^12 by norm_num] at hp
  refine remaining (c:=3) (by decide) (by norm_num) (by norm_num) (by norm_num)
    hs ha (hw.congr ?_) (by decide +kernel) (by decide +kernel)
  intro n hn
  exact congrArg (fun q : ℚ => (q:ℂ)) (period_eq_pack (by decide) hp n hn)

theorem unit32 (hz : HasSum (term 1 ((3/2)^12) 24 A) 0)
    (hs : Cert (fun n => (pack ((3/2)^12) 24 A n:ℂ)) (x:ℂ)) : ∃ q : ℚ, x = q := by
  obtain ⟨a,b,ha⟩ := span32 A hz
  have hw : Cert (fun n => (pack (531441/4096) 24 d5 n:ℂ)) 1 := Seven.cert 4
  rw [show (531441/4096:ℚ)=(3/2)^12 by norm_num] at hw
  exact remaining (c:=3/2) (by decide) (by norm_num) (by norm_num) (by norm_num)
    hs ha hw (by decide +kernel) (by decide +kernel)

theorem unit43 (hz : HasSum (term 1 ((4/3)^6) 12 A) 0)
    (hs : Cert (fun n => (pack ((4/3)^6) 12 A n:ℂ)) (x:ℂ)) : ∃ q : ℚ, x = q := by
  obtain ⟨a,ha⟩ := span43 A hz
  have hw : Cert (fun n => (pack (4096/729) 12 d4 n:ℂ)) 1 := Seven.cert 3
  rw [show (4096/729:ℚ)=(4/3)^6 by norm_num] at hw
  have e : Cert (fun n => (pack ((4/3)^6) 12 A n:ℂ)) (a:ℂ) := by
    refine (show (a:ℂ)*1 = (a:ℂ) from mul_one _) ▸ (hw.smul a).congr ?_
    intro n _
    have eq := congrFun ha ⟨(n-1)%12,Nat.mod_lt _ (by decide)⟩
    simp only [array,Pi.smul_apply,smul_eq_mul] at eq
    simp only [pack,eq,Rat.cast_mul]
    ring
  exact ⟨a,by exact_mod_cast target_unique hs e⟩

theorem unit_rat {U V : ℕ} (hl : Small.Listed U V)
    (hz : HasSum (term 1 (((U:ℚ)/V)^Small.period U) (2*Small.period U) A) 0)
    (hs : Cert (fun n => (pack (((U:ℚ)/V)^Small.period U) (2*Small.period U) A n:ℂ)) (x:ℂ)) :
    ∃ q : ℚ, x = q := by
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show (↑(2:ℕ):ℚ)/↑(1:ℕ) = 2 by norm_num] at hz hs
    exact Seven.dyadic_rat hz hs
  · rw [show (↑(3:ℕ):ℚ)/↑(1:ℕ) = 3 by norm_num] at hz hs
    exact unit31 hz hs
  · rw [show (↑(3:ℕ):ℚ)/↑(2:ℕ) = 3/2 by norm_num] at hz hs
    exact unit32 hz hs
  · rw [show (↑(4:ℕ):ℚ)/↑(3:ℕ) = 4/3 by norm_num] at hz hs
    exact unit43 hz hs

#print axioms unit_rat
end BBP.Second
end

