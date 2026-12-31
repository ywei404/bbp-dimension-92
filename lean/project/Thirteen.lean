import UnitSpan
import FullReduction
import LogGridTen
import LogGridExact
import CubicOddSpan

/-! The global weight-two value bound under the logarithmic zero test alone. -/
noncomputable section
namespace BBP.Second
open BBP.Transform BBP.Prime13 BBP.Grid BBP.Mix BBP.SmallKernel BBP.LogGrid BBP.Upper
set_option maxHeartbeats 650000

theorem thirteen : Estimate zeroValues 13 := by
  obtain ⟨P,hP,hsmall⟩ := unit_bound odd_span
  refine (hP.join ten_estimate).mono (all_values ?_)
  intro U V h r C y hl hh hr hr' hcop hnz hm hs
  rcases high_or_one hl hh hnz with h1|⟨rfl,rfl,hh'⟩
  · have hc : 1 < (U:ℚ)/V := by
      rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
    have hbase := (one_lt_pow₀ hc (Small.period_data hl).1.ne').trans_le (le_abs_self _)
    have hz := ((mem_compact hbase).mp hm).2
    rw [h1,mul_one] at hz hs
    exact (show P ≤ P ⊔ tenSpace from le_sup_left) (hsmall hl hz hs)
  · rw [show (↑(2:ℕ):ℚ)/↑(1:ℕ)=2 by norm_num] at hs
    exact (show tenSpace ≤ P ⊔ tenSpace from le_sup_right) (ten_mem hh' hr hr' hcop hm hs)

#print axioms thirteen
end BBP.Second
end

