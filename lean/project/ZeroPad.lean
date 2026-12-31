import BBP1415
noncomputable section
namespace BBP.Second
open BBP.Transform BBP.Mix BBP.Grid
set_option maxHeartbeats 1600000

theorem zero_pad {N m : ℕ} {B : ℚ} {A : ℕ → ℚ} (hm : 0 < m) :
    HasSum (term 1 B (m*N) (pad 2 m A)) 0 ↔ HasSum (term 1 B N A) 0 := by
  have ht : term 1 B (m*N) (pad 2 m A) = (fun n => (m:ℝ)*term 1 B (m*N) (pad 1 m A) n) := by
    funext n
    rw [term,term,mul_left_comm (m:ℝ)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold pad
    split <;> push_cast <;> ring
  rw [ht,← pad_iff 1 B N A hm]
  constructor
  · intro h
    simpa [← mul_assoc,hm.ne'] using h.mul_left (m:ℝ)⁻¹
  intro h
  simpa using h.mul_left (m:ℝ)

theorem period_pad {m N : ℕ} {B : ℚ} {A : ℕ → ℚ} (hm : 0 < m) (hp : Period A N B) :
    Period (pad 2 m A) (m*N) B := by
  exact hp.dilate hm

#print axioms zero_pad
#print axioms period_pad
end BBP.Second
end
