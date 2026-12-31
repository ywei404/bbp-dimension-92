import SpectrumCoord
import ZeroRefine

/-! Reduction on *all* offsets, for any signed block after separating residues.
This gives a genuine coefficient bound, independently of its degree-two sum. -/
noncomputable section
namespace BBP.Second
open BBP.Prime13 BBP.Transform BBP.Mix BBP.Grid BBP.SmallKernel BBP.LogGrid
open BBP.Prime13.Slice BBP.Prime13.ActiveFibre
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {U V N M E h r : ℕ} {A C : ℕ → ℚ} {B c : ℚ}

theorem peak (hn : 0 < N) (hb : 1 < |B|) (hp : Period A N B)
    (ha : Mix.Active A) : ∃ α, hits B N A α := by
  obtain ⟨n,hpos,hnz⟩ := ha
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ)⁻¹ hn
  have hz := Complex.isPrimitiveRoot_exp N hn.ne'
  have ht0 := (grid_inside hn hb hz ht).1
  by_contra! h
  apply hnz
  apply Rat.cast_injective (α:=ℂ)
  rw [spectrum hn hz ht ht0 hp n hpos,Rat.cast_zero]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hw : rawWeight N A (t*Complex.exp (2*Real.pi*Complex.I/N)^i.val) = 0 := by
    by_contra hne
    apply h _
    refine ⟨?_,hne⟩
    rw [mul_pow,ht,← pow_mul,Nat.mul_comm i.val N,pow_mul,hz.pow_eq_one,one_pow,mul_one]
  rw [hw,neg_zero,zero_mul]

theorem same_spectrum (hn : 0 < N) (hb : 1 < |B|) (hp : Period A N B)
    (hq : Period C N B) (he : ∀ x, weightAt B N A x = weightAt B N C x)
    (n : ℕ) (hpos : 0 < n) : A n = C n := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ)⁻¹ hn
  have hz := Complex.isPrimitiveRoot_exp N hn.ne'
  have ht0 := (grid_inside hn hb hz ht).1
  apply Rat.cast_injective (α:=ℂ)
  rw [spectrum hn hz ht ht0 hp n hpos,spectrum hn hz ht ht0 hq n hpos]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (t*Complex.exp (2*Real.pi*Complex.I/N)^i.val)^N = (B:ℂ)⁻¹ := by
    rw [mul_pow,ht,← pow_mul,Nat.mul_comm i.val N,pow_mul,hz.pow_eq_one,one_pow,mul_one]
  have hw := he (t*Complex.exp (2*Real.pi*Complex.I/N)^i.val)
  rw [weightAt,weightAt,ite_eq_left e,ite_eq_left e] at hw
  rw [hw]

theorem wt_group (hn : 0 < N) (hb : B ≠ 0) (hp : Period A N B)
    (hk : 0 < M) (x : ℂ) :
    weightAt (B^M) (M*N) A x = weightAt B N A x := by
  rw [← packed_weightAt hn hk hb A x]
  unfold weightAt
  split
  · unfold rawWeight
    apply Finset.sum_congr rfl
    intro j hj
    rw [← period_eq_pack hn hp j (Finset.mem_Icc.mp hj).1]
  · rfl

theorem recover_period (hm : 0 < M) (he : 0 < E) (hh : 0 < h) (hc : 1 < c)
    (hp : Period A (2*M*h) (c^M))
    (hw : ∀ x, weightAt (c^E) (2*E*h) C x = weightAt (c^M) (2*M*h) A x) :
    Period A (2*E*h) (c^E) ∧ ∀ j, 0 < j → A j = pack (c^E) (2*E*h) C j := by
  have hc0 := zero_lt_one.trans hc
  let T := pack (c^E) (2*E*h) C
  have ht : Period T (2*E*h) (c^E) := period_pack (by positivity) _ _
  have heq : E*(2*M*h) = M*(2*E*h) := by ring
  have hb : (c^M)^E = (c^E)^M := by rw [← pow_mul,← pow_mul,Nat.mul_comm M E]
  have hT := ht.iterate M
  rw [← heq,← hb] at hT
  have hall : ∀ j, 0 < j → A j = T j := by
    apply same_spectrum (by positivity) ((one_lt_pow₀ (one_lt_pow₀ hc hm.ne') he.ne').trans_le
      (le_abs_self _)) (hp.iterate E) hT
    intro x
    rw [wt_group (by positivity) (by positivity) hp he,heq,hb]
    exact (hw x).symm.trans (packed_weightAt (by positivity) hm (by positivity) C x).symm
  refine ⟨?_,hall⟩
  intro j hj
  rw [hall j hj,hall _ (by omega),ht j hj]

theorem normalize (hv : 0 < V) (hu : V < U) (hcop : U.Coprime V)
    (hc : PrimitiveRadix ((U:ℚ)/V)) (hh : 0 < h) (hr : r.Coprime h)
    (hm : 0 < M) (hev : 2 ∣ M) (hp : Period A (2*M*h) (((U:ℚ)/V)^M))
    (ha : Mix.Active A) (hres : OnResidue h (2*M*h) r A)
    (hz : HasSum (term 1 (((U:ℚ)/V)^M) (2*M*h) A) 0) :
    Small.Listed U V ∧ Z U h ≠ 0 ∧
    Period A (2*Small.period U*h) (((U:ℚ)/V)^(Small.period U)) ∧
    array (2*Small.period U*h) A ∈ compact U V h (Small.period U) r := by
  let c := (U:ℚ)/V
  have hb (k : ℕ) (hk : 0 < k) : 1 < |c^k| :=
    (one_lt_pow₀ hc.1 hk.ne').trans_le (le_abs_self _)
  let s : ZeroSlice U V := ⟨h,r,M,c^M,A,0,hv,hu,hcop,hc,hh,hr,hm,hev,rfl,hres,
    isAlgebraic_zero,peak (by positivity) (hb M hm) hp ha,by simpa using hz⟩
  have hl := Small.listed s
  obtain ⟨e,hg,he,hcov⟩ := Small.zero_refined_cover hl s
  obtain ⟨D,S,gs⟩ := include_support hl hg
  obtain ⟨C,hC,hs,hw,_⟩ := s.repack_active he hcov
  have hmem : array (2*e*h) C ∈ compact U V h e r :=
    (mem_compact (hb e he)).mpr ⟨hC,by simpa [s] using hs⟩
  obtain ⟨hp',heq⟩ := recover_period hm he hh hc.1 hp hw
  have harray : array (2*e*h) A = array (2*e*h) C := by
    funext i
    simp only [array,heq (i.val+1) (by omega),pack,Nat.add_sub_cancel,
      Nat.div_eq_of_lt i.isLt,Nat.mod_eq_of_lt i.isLt,pow_zero,one_mul]
  rw [← harray] at hmem
  have hnz : Z U h ≠ 0 := by
    intro h0
    have hbot : compact U V h e r = ⊥ := zero_of_unlisted gs hl hr h0
    rw [hbot,Submodule.mem_bot] at hmem
    obtain ⟨j,hj,hn⟩ := ha
    apply hn
    rw [period_eq_pack (by positivity) hp' j hj,pack]
    exact mul_eq_zero_of_right _ (congrFun hmem ⟨_,Nat.mod_lt (j-1) (by positivity)⟩)
  have e0 := allowed hl hg hnz
  subst e
  exact ⟨hl,hnz,hp',hmem⟩

#print axioms normalize
end BBP.Second
end
