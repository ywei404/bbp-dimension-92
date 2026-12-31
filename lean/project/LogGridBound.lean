import LogGridTable
import LogGridMaps
import ZeroBound

/-! # The support sieve and the exact kernel estimates for all 525 grids -/
noncomputable section
namespace BBP.LogGrid
open Module Polynomial BBP.Prime13 BBP.Prime13.Small.Orbit BBP.Upper BBP.Upper.Endpoint
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {U V h E D r : ℕ} {S : List Label}

private theorem checked (hl : Small.Listed U V)
    (g : (⟨h,E,D,S⟩ : Grid) ∈ supports U V) :
    ∃ lib, lib.all (Pair.valid U V) = true ∧ Grid.valid lib ⟨h,E,D,S⟩ = true := by
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,libOK21,List.all_eq_true.mp supportOK21 _ g⟩
  · exact ⟨_,libOK31,List.all_eq_true.mp supportOK31 _ g⟩
  · exact ⟨_,libOK32,List.all_eq_true.mp supportOK32 _ g⟩
  · exact ⟨_,libOK43,List.all_eq_true.mp supportOK43 _ g⟩

theorem compact_bound (g : (⟨h,E,D,S⟩ : Grid) ∈ supports U V)
    (hl : Small.Listed U V) (hr : r.Coprime h) :
    finrank ℚ (compact U V h E r) ≤ Z U h := by
  have hc : 1 < (U:ℚ)/V := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  obtain ⟨lib,hok,ht⟩ := checked hl g
  rw [Grid.valid,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hh,he,heven,hd,hw⟩,ht⟩ := ht
  obtain ⟨ρ,ζ,Q,hz,hρ,hQ,hk⟩ := sharp hl _ g
  refine le_trans (transport_zero (Q:=Q) (D:=D) hh he hc hz hr hρ ?_) hk.le
  intro v hv
  have hw' : logs E h ρ ζ v ∈ piAlg := hv.symm ▸ piAlg.zero_mem
  obtain ⟨W,hW,hW'⟩ := bounded_zero hl hh he heven hd hw hz hρ hw' hok ht
  have heq := cancel_quotient (Nat.mul_pos (by decide) he) hQ hW'
  refine ⟨fun i : Fin D => W.coeff i.val,?_⟩
  rw [vector_of_poly hW]
  exact heq

theorem zero_of_unlisted (g : (⟨h,E,D,S⟩ : Grid) ∈ supports U V)
    (hl : Small.Listed U V) (hr : r.Coprime h) (hz : Z U h = 0) :
    compact U V h E r = ⊥ := by
  have hk := compact_bound g hl hr
  rw [hz] at hk
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)

#print axioms compact_bound
#print axioms zero_of_unlisted
end BBP.LogGrid
end
