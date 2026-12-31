import LogGridMaps

/-! # Restriction to a single residue is an ordinary 120-coordinate array -/
noncomputable section
namespace BBP.LogGrid
open Module BBP.SmallKernel BBP.Prime13
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {h r : ℕ}

theorem residue_rank (hh : 0 < h) (r : ℕ) :
    finrank ℚ (residueSpace h (120*h) r) = 120 := by
  let inst : NeZero h := ⟨hh.ne'⟩
  let u := ((r:ZMod h)-1).val
  have hu : u < h := ZMod.val_lt _
  have hv : (u:ZMod h) = (r:ZMod h) - 1 := ZMod.natCast_zmod_val _
  have he (i : Fin 120) : i.val*h+u < 120*h := by
    have := Nat.mul_le_mul_right h (show i.val+1 ≤ 120 from i.isLt)
    rw [Nat.add_mul,one_mul] at this
    omega
  let e (i : Fin 120) : Fin (120*h) := ⟨i.val*h+u,he i⟩
  have hf (j : Fin (120*h)) : j.val / h < 120 := (Nat.div_lt_iff_lt_mul hh).mpr j.isLt
  let f (j : Fin (120*h)) : Fin 120 := ⟨j.val/h,hf j⟩
  have tr (i : Fin 120) : (((e i).val+1:ℕ):ZMod h) = r := by
    simp [e,Nat.cast_add,Nat.cast_mul,hv]
  have ri (j : Fin (120*h)) (hj : ((j.val+1:ℕ):ZMod h) = r) : e (f j) = j := by
    have hc : (j.val:ZMod h) = u := by
      rw [hv,eq_sub_iff_add_eq,← Nat.cast_one (R:=ZMod h),← Nat.cast_add]
      exact hj
    have ht : j.val%h = u := by
      have hq : j.val%h = u%h := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
      rwa [Nat.mod_eq_of_lt hu] at hq
    apply Fin.ext
    change j.val/h*h+u = j.val
    rw [← ht,Nat.add_comm,Nat.mul_comm (j.val/h) h,Nat.mod_add_div]
  have li (i : Fin 120) : f (e i) = i := by
    apply Fin.ext
    change (i.val*h+u)/h = i.val
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hh,Nat.div_eq_of_lt hu,zero_add]
  let L : residueSpace h (120*h) r →ₗ[ℚ] (Fin 120 → ℚ) :=
    { toFun := fun a i => a.val (e i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hb : Function.Bijective L := by
    constructor
    · intro a b heq
      apply Subtype.ext
      funext j
      by_cases hj : ((j.val+1:ℕ):ZMod h) = r
      · rw [← ri j hj]
        exact congrFun heq (f j)
      rw [a.property j hj,b.property j hj]
    intro a
    let v (j : Fin (120*h)) := if ((j.val+1:ℕ):ZMod h) = r then a (f j) else 0
    have hm : v ∈ residueSpace h (120*h) r := fun j hj => ite_eq_right hj
    refine ⟨⟨v,hm⟩,?_⟩
    funext i
    change v (e i) = a i
    simp only [v,tr,ite_true,li]
  rw [(LinearEquiv.ofBijective L hb).finrank_eq,Module.finrank_pi,Fintype.card_fin]

theorem residue_iff {A : ℕ → ℚ} :
    array (120*h) A ∈ residueSpace h (120*h) r ↔ OnResidue h (120*h) r A := by
  constructor
  · intro ha j hj hk hA
    by_contra he
    apply hA
    have hx := ha ⟨j-1,by omega⟩ (by simpa only [Nat.sub_add_cancel hj] using he)
    simpa only [array,Nat.sub_add_cancel hj] using hx
  · intro ha j hj
    by_contra he
    exact hj (ha (j.val+1) (by omega) (by omega) he)

theorem residue_extend {a : Fin (120*h) → ℚ} (ha : a ∈ residueSpace h (120*h) r) :
    OnResidue h (120*h) r (extend a) :=
  residue_iff.mp (by rw [array_extend];exact ha)

#print axioms residue_rank
end BBP.LogGrid
end
