import LogGridResidue
import LogGridTen

/-! # Transfer of the exact nullity between coprime residue classes -/
noncomputable section
namespace BBP.LogGrid
open Module BBP.SmallKernel BBP.Transform BBP.Prime13
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {h r : ℕ}

private theorem mem_higher {A : ℕ → ℚ} :
    array (120*h) A ∈ compact 2 1 h 60 r ↔
      OnResidue h (120*h) r A ∧ HasSum (term 1 (2^60) (120*h) A) 0 := by
  have hb : 1 < |((↑(2:ℕ):ℚ)/↑(1:ℕ))^60| := by norm_num
  have e := mem_compact (h:=h) (r:=r) (A:=A) hb
  rw [show (↑(2:ℕ):ℚ)/↑(1:ℕ) = 2 by norm_num] at e
  exact e

theorem reverse_rank (hh : 0 < h)
    (T : (Fin (120*h) → ℚ) →ₗ[ℚ] (Fin (120*h) → ℚ))
    (hinj : ∀ A C : ℕ → ℚ, OnResidue h (120*h) r A → OnResidue h (120*h) r C →
      T (array (120*h) A) = T (array (120*h) C) → array (120*h) A = array (120*h) C)
    (hmap : ∀ A : ℕ → ℚ, OnResidue h (120*h) r A →
      ∃ C : ℕ → ℚ, T (array (120*h) A) = array (120*h) C ∧ OnResidue h (120*h) 1 C ∧
        (HasSum (term 1 (2^60) (120*h) A) 0 ↔ HasSum (term 1 (2^60) (120*h) C) 0)) :
    finrank ℚ (compact 2 1 h 60 1) ≤ finrank ℚ (compact 2 1 h 60 r) := by
  let R := residueSpace h (120*h) r
  let S := residueSpace h (120*h) 1
  let K := compact 2 1 h 60 r
  let J := compact 2 1 h 60 1
  have hm (a : R) : T a.val ∈ S ∧ (a.val ∈ K ↔ T a.val ∈ J) := by
    have ha := residue_extend a.property
    obtain ⟨C,hC,hr,he⟩ := hmap (extend a.val) ha
    rw [array_extend] at hC
    rw [hC]
    refine ⟨residue_iff.mpr (by simpa using hr),?_⟩
    have hx := mem_higher (A:=extend a.val) (h:=h) (r:=r)
    rw [array_extend] at hx
    unfold K J
    rw [hx,mem_higher,Nat.cast_one,he]
    simp [ha,hr]
  let L : R →ₗ[ℚ] S := (T.comp R.subtype).codRestrict S (fun a => (hm a).1)
  have hi : Function.Injective L := by
    intro a b he
    have ha := hinj _ _ (residue_extend a.property) (residue_extend b.property)
    rw [array_extend,array_extend] at ha
    exact Subtype.ext (ha (congrArg Subtype.val he))
  have he : finrank ℚ R = finrank ℚ S := (residue_rank hh r).trans (residue_rank hh 1).symm
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  suffices J ≤ K.map T from (Submodule.finrank_mono this).trans (Submodule.finrank_map_le _ _)
  intro v hv
  have hv' : v ∈ S := hv.1
  obtain ⟨a,ha⟩ := hs ⟨v,hv'⟩
  have ha' : T a.val = v := congrArg Subtype.val ha
  exact ⟨a.val,(hm a).2.mpr (by rwa [ha']),ha'⟩

#print axioms reverse_rank
end BBP.LogGrid
end
