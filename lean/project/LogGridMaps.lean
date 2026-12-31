import BBP1415

/-! # Transport of a whole rational kernel, including the zero multiplier -/
noncomputable section
namespace BBP.LogGrid
open Module Polynomial Finset BBP.Prime13 BBP.Prime13.Rank BBP.Prime13.Small.Orbit
open BBP.Upper BBP.Upper.Endpoint BBP.SmallKernel
open BBP.Coordinates BBP.Transform BBP.Analytic
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

variable {U V h E N i r D : ℕ} {z t : ℂ} {ρ : ℝ} {c : ℚ}

def residueSpace (h N r : ℕ) : Submodule ℚ (Fin N → ℚ) where
  carrier := {a | ∀ j : Fin N, ((j.val+1 : ℕ) : ZMod h) ≠ (r:ZMod h) → a j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb j hj
    rw [Pi.add_apply,ha j hj,hb j hj,add_zero]
  smul_mem' := by
    intro q a ha j hj
    rw [Pi.smul_apply,ha j hj,smul_zero]

def compact (U V h E r : ℕ) : Submodule ℚ (Fin (2*E*h) → ℚ) :=
  residueSpace h (2*E*h) r ⊓ (value (((U:ℚ)/V)^E) (2*E*h)).ker

theorem mem_compact {A : ℕ → ℚ} (hb : 1 < |((U:ℚ)/V)^E|) :
    array (2*E*h) A ∈ compact U V h E r ↔
      OnResidue h (2*E*h) r A ∧ HasSum (term 1 (((U:ℚ)/V)^E) (2*E*h) A) 0 := by
  rw [compact,Submodule.mem_inf,LinearMap.mem_ker,value_iff hb,zero_mul]
  refine and_congr_left' ?_
  constructor
  · intro ha j hj hk hA
    by_contra he
    apply hA
    have hx := ha ⟨j-1,by omega⟩ (by simpa only [Nat.sub_add_cancel hj] using he)
    simpa only [array,Nat.sub_add_cancel hj] using hx
  · intro ha j hj
    by_contra he
    exact hj (ha (j.val+1) (by omega) (by omega) he)

private theorem raw_inv (hn : 0 < N) (hz : IsPrimitiveRoot z N) (ht : t ≠ 0)
    (A : ℕ → ℚ) (hi : i ∈ Finset.Icc 1 N) :
    ∑ j ∈ Finset.range N, rawWeight N A (t*z^j)*(t*z^j)^i = -(A i:ℂ) := by
  simp only [rawWeight,Finset.sum_mul]
  rw [Finset.sum_comm]
  have aux (l j : ℕ) :
      ((-(A l/(N:ℚ)):ℚ):ℂ) * (t*z^j)⁻¹^l * (t*z^j)^i =
      (((-(A l/(N:ℚ)):ℚ):ℂ)*t⁻¹^l*t^i) * (z^i/z^l)^j := by
    rw [mul_inv,mul_pow,mul_pow,inv_pow (z^j),← pow_mul z j l,Nat.mul_comm j l,
      pow_mul z l j,← pow_mul z j i,Nat.mul_comm j i,pow_mul z i j,div_pow,div_eq_mul_inv]
    ring
  simp only [aux,← Finset.mul_sum,orthogonality hn hz]
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [ite_eq_left rfl,inv_pow t]
    push_cast
    field_simp
  · intro l hl hne
    have hmod : i%N ≠ l%N := by
      intro he
      obtain ⟨hil,hih⟩ := Finset.mem_Icc.mp hi
      obtain ⟨hll,hlh⟩ := Finset.mem_Icc.mp hl
      rcases hih.eq_or_lt with h1|h1
      · rw [h1,Nat.mod_self,Nat.mod_eq_of_lt (show l < N by omega)] at he
        omega
      · rw [Nat.mod_eq_of_lt h1] at he
        rcases hlh.eq_or_lt with h2|h2
        · rw [h2,Nat.mod_self] at he
          omega
        · rw [Nat.mod_eq_of_lt h2] at he
          omega
    rw [ite_eq_right hmod,mul_zero]


private def rawMap (N : ℕ) (ρ : ℝ) (z : ℂ) (γ : RadAut) :
    (Fin N → ℚ) →ₗ[ℚ] (ℕ → ℂ) where
  toFun a i := γ (rawWeight N (extend a) (ρ*z^i))
  map_add' := by
    intro a b
    funext i
    rw [Pi.add_apply,← map_add]
    apply congrArg γ
    rw [rawWeight,rawWeight,rawWeight,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    simp only [extend,dite_eq_left (by omega : j-1 < N),Pi.add_apply]
    push_cast
    ring
  map_smul' := by
    intro q a
    funext i
    rw [RingHom.id_apply,Pi.smul_apply,Rat.smul_def,← map_ratCast γ,← _root_.map_mul]
    apply congrArg γ
    rw [rawWeight,rawWeight,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    simp only [extend,dite_eq_left (by omega : j-1 < N),Pi.smul_apply,smul_eq_mul]
    push_cast
    ring

private theorem rawMap_inj (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (ht : (ρ:ℂ) ≠ 0) (γ : RadAut) : Function.Injective (rawMap N ρ z γ) := by
  intro a b he
  have h (i : ℕ) : rawWeight N (extend a) (ρ*z^i) = rawWeight N (extend b) (ρ*z^i) :=
    γ.injective (congrFun he i)
  funext i
  have hi : i.val+1 ∈ Icc 1 N := mem_Icc.mpr ⟨by omega,by omega⟩
  have hi' := raw_inv hn hz ht (extend a) hi
  simp only [h,raw_inv hn hz ht (extend b) hi,extend_at,neg_inj,Rat.cast_inj] at hi'
  exact hi'.symm

private def imageMap (E h D : ℕ) (ρ : ℝ) (z : ℂ) (Q : ℚ[X]) (b : ℂ) :
    (Fin D → ℚ) →ₗ[ℚ] (ℕ → ℂ) where
  toFun v i := b * (∑ k ∈ range (2*E), ((ρ:ℂ)⁻¹^h)^k * ((Q*vector v).coeff k:ℂ) *
    ((z^(apart h k))^i)⁻¹)
  map_add' := by
    intro x y
    funext i
    simp only [vector_add,mul_add,coeff_add,Rat.cast_add,add_mul,sum_add_distrib,Pi.add_apply]
  map_smul' := by
    intro q x
    funext i
    simp only [vector_smul,mul_left_comm Q,coeff_C_mul,Rat.cast_mul,Pi.smul_apply,
      RingHom.id_apply,Rat.smul_def,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring

def Reduction (E h D : ℕ) (ρ : ℝ) (z : ℂ) (Q : ℚ[X]) : Prop :=
  ∀ v, logs E h ρ z v = 0 → ∃ x : Fin D → ℚ, H (2*E) v = Q*vector x

theorem transport_zero (hh : 0 < h) (he : 0 < E) (hc : 1 < (U:ℚ)/V)
    (hz : IsPrimitiveRoot z (2*E*h)) (hr : r.Coprime h)
    (hrho : ((ρ:ℂ)⁻¹)^(2*h) = (((U:ℚ)/V:ℚ):ℂ)) {Q : ℚ[X]}
    (hred : Reduction E h D ρ z Q) :
    finrank ℚ (compact U V h E r) ≤ finrank ℚ (model E h D ρ z Q).ker := by
  let c := (U:ℚ)/V
  have hn : 0 < 2*E*h := by positivity
  have hc0 : c ≠ 0 := (lt_trans zero_lt_one hc).ne'
  have hnz : (ρ:ℂ)⁻¹ ≠ 0 := by
    intro eq
    rw [eq,zero_pow (by positivity)] at hrho
    exact hc0 (by exact_mod_cast hrho.symm)
  have ht : (ρ:ℂ)^(2*E*h) = ((c^E:ℚ):ℂ)⁻¹ := by
    rw [Rat.cast_pow,← hrho,← pow_mul,inv_pow,inv_inv,show 2*h*E = 2*E*h by ring]
  have hD : 1 < |c^E| := (one_lt_pow₀ hc he.ne').trans_le (le_abs_self _)
  obtain ⟨γ,hg⟩ := normalize_residue hh (by positivity) hr hz
  have : NeZero (2*E*h) := ⟨hn.ne'⟩
  obtain ⟨l,_,hl⟩ := hz.eq_pow_of_pow_eq_one
    (show (γ.symm z)^(2*E*h) = 1 by rw [← _root_.map_pow,hz.pow_eq_one,map_one])
  have hl' : γ (z^l) = z := by rw [hl,γ.apply_symm_apply]
  let b := γ ((ρ:ℂ)⁻¹^l)
  have hb : b ≠ 0 := by unfold b;exact (map_ne_zero_iff γ γ.injective).mpr (pow_ne_zero _ hnz)

  let F := rawMap (2*E*h) ρ z γ
  let L := model E h D ρ z Q
  let R := imageMap E h D ρ z Q b
  have hf : Function.Injective F := rawMap_inj hn hz (by simpa using hnz) γ
  suffices hem : (compact U V h E r).map F ≤ L.ker.map R by
    let T := compact U V h E r
    let M : T →ₗ[ℚ] ↥(L.ker.map R) := (F.comp T.subtype).codRestrict _
      (fun x => hem ⟨x.val,x.property,rfl⟩)
    have hm : Function.Injective M := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
    exact (LinearMap.finrank_le_finrank_of_injective hm).trans (Submodule.finrank_map_le _ _)
  rintro _ ⟨a,ha,rfl⟩
  let A := extend a
  have hx : array (2*E*h) A ∈ compact U V h E r := (array_extend a).symm ▸ ha
  obtain ⟨hA,hs⟩ := (mem_compact hD).mp hx
  choose v hv using rational_profile hh he hz γ hl' hrho hc0 A
  have prof := profile hh (by positivity) hz hA γ hg (ρ:ℂ)
  have had (i : ℕ) : γ (rawWeight (2*E*h) A (ρ*z^i)) =
      b * (∑ k ∈ range (2*E), ((ρ:ℂ)⁻¹^h)^k * (v k:ℂ) * ((z^(apart h k))^i)⁻¹) := by
    rw [prof,mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [hv k]
    unfold b
    ring

  have hs' : HasSum (term 1 (c^E) (2*E*h) A) ((0:ℝ)*Real.pi) := by rwa [zero_mul]
  have hlgs := log_grid hn hz hD ht isAlgebraic_zero hs' γ
  simp only [had,mul_neg,sum_neg_distrib,neg_inj] at hlgs
  have hv0 : logs E h ρ z v = 0 := by
    apply mul_left_cancel₀ hb
    rw [mul_zero,logs,mul_sum]
    simp only [← mul_assoc] at hlgs ⊢
    simpa using hlgs
  obtain ⟨x,hx⟩ := hred v hv0
  refine ⟨x,?_,?_⟩
  · change logs E h ρ z (Q*vector x).coeff = 0
    rw [← hx,← hv0,logs,logs]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [coeff_H _ _ (mem_range.mp hk)]
  · funext i
    change b * (∑ k ∈ range (2*E), ((ρ:ℂ)⁻¹^h)^k * ((Q*vector x).coeff k:ℂ) *
      ((z^(apart h k))^i)⁻¹) = γ (rawWeight (2*E*h) A (ρ*z^i))
    rw [← hx,had]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [coeff_H _ _ (mem_range.mp hk)]

#print axioms mem_compact
#print axioms transport_zero
end BBP.LogGrid
end
