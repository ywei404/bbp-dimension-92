import CoordinatesQ
import BlockEvaluation
import CubicDisc

/-! The two tests with the exact Fourier weights of the original block.
The primitive root can be taken to be exp(-2πi/N). -/
noncomputable section
namespace BBP.Second
open BBP.Prime13 BBP.Transform BBP.Grid BBP.Evaluations
set_option maxHeartbeats 850000

variable {N : ℕ} {B : ℚ} {z t : ℂ} {A : ℕ → ℚ} {x : ℝ}

def nodes (N : ℕ) (t z : ℂ) (j : Fin N) := t*z^j.val
def weights (N : ℕ) (A : ℕ → ℚ) (t z : ℂ) (j : Fin N) : ℂ :=
  ∑ k ∈ Finset.Icc 1 N, ((A k:ℂ)/(N:ℂ)) * (nodes N t z j)⁻¹^k

theorem spectral_block (hn : 0 < N) (hb : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B:ℂ)⁻¹) (n : ℕ) (hn' : 0 < n) :
    (pack B N A n:ℂ) = ∑ j, weights N A t z j * (nodes N t z j)^n := by
  rw [spectrum hn hz ht (grid_inside hn hb hz ht).1 (period_pack hn B A) n hn']
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold weights nodes rawWeight
  rw [← Finset.sum_neg_distrib]
  simp
  left
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpack : pack B N A k = A k := by simpa using pack_at B N A 0 k hk
  rw [hpack]

def dilogTest {ι : Type} [Fintype ι] (a w : ι → ℂ) (x : ℂ) : Prop :=
  ∀ G : weightSpan w x →ₗ[ℚ] ℚ,
    (∑ j, (G (weightIn w x j):ℂ) * li2 (a j)) =
      (G (targetIn w x):ℂ) * (Real.pi:ℂ)^2

theorem fourier_test (hn : 0 < N) (hb : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B:ℂ)⁻¹) :
    Cert (fun n => (pack B N A n:ℂ)) (x:ℂ) ↔
      dilogTest (nodes N t z) (weights N A t z) (x:ℂ) := by
  rw [Cert.iff_coordinates (nodes N t z) (weights N A t z) (spectral_block hn hb hz ht)]
  apply forall_congr'
  intro G
  have h := hasSum_sum (s:=Finset.univ) fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) =>
    (BBP.Bloch.closed_sum ((grid_inside hn hb hz ht).2 j.val).le).mul_left
      (G (weightIn (weights N A t z) (x:ℂ) j):ℂ)
  simp only [← mul_div_assoc,← Finset.sum_div] at h
  exact ⟨fun h' => h.unique h',fun e => e ▸ h⟩

theorem paper_iff (hn : 0 < N) (hb : 1 < |B|) (hz : IsPrimitiveRoot z N)
    (ht : t^N = (B:ℂ)⁻¹) :
    Represents x N B ↔ ∃ A : ℕ → ℚ, HasSum (term 1 B N A) 0 ∧
      HasSum (term 2 B N A) (x*Real.pi^2) ∧ dilogTest (nodes N t z) (weights N A t z) (x:ℂ) := by
  constructor
  · intro h
    obtain ⟨A,hz',hv,hc⟩ := both_sums h
    exact ⟨A,hz',hv,(fourier_test hn hb hz ht).mp hc⟩
  · rintro ⟨A,hz',_,hc⟩
    exact ⟨hn,hb,A,hz',(fourier_test hn hb hz ht).mpr hc⟩

#print axioms spectral_block
#print axioms fourier_test
#print axioms paper_iff
end BBP.Second
end

