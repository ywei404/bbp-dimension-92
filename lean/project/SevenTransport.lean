import SevenMove

/-! # Reduction to the first primitive residue at each exceptional order -/
noncomputable section
namespace BBP.Second
open BBP.Prime13 BBP.SmallKernel BBP.Transform

theorem transport_family {h r : ℕ} (hh : h=2 ∨ h=3 ∨ h=5) (hr : r.Coprime h) :
    ∃ T : (Fin (120*h) → ℚ) →ₗ[ℚ] (Fin (120*h) → ℚ),
      (∀ A C : ℕ → ℚ, OnResidue h (120*h) r A → OnResidue h (120*h) r C →
        T (array (120*h) A) = T (array (120*h) C) → array (120*h) A = array (120*h) C) ∧
      ∀ (A : ℕ → ℚ) (x : ℝ), OnResidue h (120*h) r A →
        HasSum (term 1 (2^60) (120*h) A) 0 →
        Cert (fun n => (pack (2^60) (120*h) A n:ℂ)) (x:ℂ) →
        ∃ C : ℕ → ℚ, ∃ y : ℝ, T (array (120*h) A) = array (120*h) C ∧
          OnResidue h (120*h) 1 C ∧ HasSum (term 1 (2^60) (120*h) C) 0 ∧
          Cert (fun n => (pack (2^60) (120*h) C n:ℂ)) (y:ℂ) := by
  obtain ⟨T,hi,ht⟩ := move_family (by omega : 0 < h) hr
  refine ⟨T,hi,?_⟩
  intro A x ha hz hc
  obtain ⟨C,he,hr',hz',hc'⟩ := ht A ha
  obtain ⟨y,hy⟩ := hc' x hc
  exact ⟨C,y,he,hr',hz'.mp hz,hy⟩

theorem transport {h r : ℕ} {A : ℕ → ℚ} {x : ℝ}
    (hh : h=2 ∨ h=3 ∨ h=5) (hr : r.Coprime h) (hres : OnResidue h (120*h) r A)
    (hz : HasSum (term 1 (2^60) (120*h) A) 0)
    (hs : Cert (fun n => (pack (2^60) (120*h) A n:ℂ)) (x:ℂ)) :
    ∃ C : ℕ → ℚ, ∃ y : ℝ, OnResidue h (120*h) 1 C ∧
      HasSum (term 1 (2^60) (120*h) C) 0 ∧
      Cert (fun n => (pack (2^60) (120*h) C n:ℂ)) (y:ℂ) ∧
      (array (120*h) C = 0 → array (120*h) A = 0) := by
  obtain ⟨T,hi,ht⟩ := transport_family hh hr
  obtain ⟨C,y,he,hc,hz',hs'⟩ := ht A x hres hz hs
  refine ⟨C,y,hc,hz',hs',?_⟩
  intro hzero
  have hu : OnResidue h (120*h) r (fun _ => 0) := fun _ _ _ f => (f rfl).elim
  refine hi A (fun _ => 0) hres hu ?_
  rw [he,hzero]
  exact (map_zero T).symm

#print axioms transport_family
#print axioms transport
end BBP.Second
end
