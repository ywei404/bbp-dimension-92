import SevenCubic
import CubicCertificate
import RationalProjection

/-! Nonzero certified reference rows on the two cubic residues. -/
noncomputable section
namespace BBP.Second
open BBP.Transform BBP.Prime13 BBP.Angle BBP.Evaluations BBP.Grid BBP.Mix BBP.SmallKernel
open BBP.Dimension (u)
set_option maxHeartbeats 230000
set_option maxRecDepth 3800

theorem reference_period {s : ℕ} (hs : s=1 ∨ s=2) :
    Period (dRat s) 360 (2^60) := by
  rw [show (2:ℚ)^60 = 1048576^3 by norm_num]
  exact (Seven.dRat_period hs).iterate 3

theorem reference {s r : ℕ} (hs : s=1 ∨ s=2) (hr : (2*s)%3=r%3) :
    OnResidue 3 360 r (dRat s) ∧ HasSum (term 1 (2^60) 360 (dRat s)) 0 ∧
    Cert (fun n => (pack (2^60) 360 (dRat s) n:ℂ)) (((14/9:ℝ)*u^s:ℝ):ℂ) ∧
    array 360 (dRat s) ≠ 0 := by
  have h0 : HasSum (term 1 1048576 120 (dRat s)) 0 := by
    refine seriesBlock (s:=1) (L:=120) (B:=1048576) (A:=dRat s) (c:=fun j => weight s j*d j) (by decide) (by decide) ?_
      (d_shift s) (fun j _ => (weighted hs j).2)
    rw [← Complex.hasSum_ofReal]
    simpa only [fun n => (weighted hs n).2,pow_one,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_ratCast,Complex.ofReal_zero] using projected_zero hs
  refine ⟨?_,?_,?_,?_⟩
  · intro j _ _ hj
    have he : j%3 = (2*s)%3 := by
      by_contra e
      have h := (weighted hs j).2
      rw [weight,ite_eq_right e,zero_mul] at h
      exact hj (by exact_mod_cast h.symm)
    rw [← ZMod.natCast_mod j 3,he,hr,ZMod.natCast_mod]
  · have h0' := BBP.Grid.period_sum (k:=3) (N:=120) (B:=1048576) (C:=dRat s) (x:=0)
      (by decide) (by decide) (Seven.dRat_period hs) h0
    rw [show (1048576:ℚ)^3=2^60 by norm_num, show 120*3=360 by rfl] at h0'
    exact h0'
  · push_cast
    refine (projected_cert hs).congr ?_
    intro n hn
    exact congrArg (fun q : ℚ => (q:ℂ)) (period_eq_pack (by decide) (reference_period hs) n hn)
  · intro h
    rcases hs with rfl|rfl
    · exact (by decide +kernel : dRat 1 2 ≠ 0) (congrFun h 1)
    · exact (by decide +kernel : dRat 2 1 ≠ 0) (congrFun h 0)

#print axioms reference
end BBP.Second
end

