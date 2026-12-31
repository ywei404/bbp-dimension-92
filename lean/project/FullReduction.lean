import RationalProjection
import CubicBasis
/-! Recombining the normalized summands, with or without a coordinate test. -/
noncomputable section
namespace BBP.Second
open BBP.Transform BBP.Prime13 BBP.Grid BBP.Mix BBP.SmallKernel BBP.LogGrid
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

variable {N b U V h M E s : ℕ} {c B : ℚ} {A : ℕ → ℚ} {x : ℝ}

theorem common_sums (hc : 1 < c) (hh : 0 < h) (hm : 0 < M) (he : 0 < E)
    (hp : Period A (2*M*h) (c^M)) (hq : Period A (2*E*h) (c^E))
    (hs : HasSum (term 2 (c^M) (2*M*h) A) x) :
    HasSum (term 2 (c^E) (2*E*h) A) x := by
  have h0 : 1 < |((c^E:ℚ):ℝ)| := by
    rw [← Rat.cast_abs]
    exact_mod_cast (one_lt_pow₀ hc he.ne').trans_le (le_abs_self _)
  have hy := (Mixed.convergence 2 (2*E*h) _ A h0).hasSum
  have group {k L : ℕ} {D : ℚ} {y : ℝ} (hk : 0 < k) (hL : 0 < L) (hp' : Period A L D)
      (h : HasSum (term 2 D L A) y) : HasSum (term 2 (D^k) (k*L) A) y := by
    have hg := group_hasSum hk h
    rw [← funext (pack_term 2 D hL A k)] at hg
    apply hg.congr_fun
    intro n
    unfold term
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← period_eq_pack hL hp' j (Finset.mem_Icc.mp hj).1]
  have hg := group he (by positivity) hp hs
  rw [show E*(2*M*h)=M*(2*E*h) by ring,← pow_mul,Nat.mul_comm M E,pow_mul] at hg
  rw [hg.unique (group hm (by positivity) hq hy)]
  exact hy

theorem high_or_one (hl : Small.Listed U V) (h0 : 0 < h) (hz : LogGrid.Z U h ≠ 0) :
    h=1 ∨ (U=2 ∧ V=1 ∧ (h=2 ∨ h=3 ∨ h=5)) := by
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [LogGrid.Z] at hz <;> split_ifs at hz <;> omega

theorem sector_mem {P : Submodule ℚ ℝ}
    (hall : ∀ {U V h r : ℕ} {C : ℕ → ℚ} {y : ℝ}, Small.Listed U V →
      0 < h → 0 < r → r ≤ h → r.Coprime h → LogGrid.Z U h ≠ 0 →
      array (2*Small.period U*h) C ∈ compact U V h (Small.period U) r →
      HasSum (term 2 (((U:ℚ)/V)^Small.period U) (2*Small.period U*h) C) y → y ∈ P)
    (hv : 0 < V) (hu : V < U) (hcop : U.Coprime V)
    (hc : PrimitiveRadix ((U:ℚ)/V)) (hb : 0 < b) (hn : 0 < N)
    (hB : |B| = ((U:ℚ)/V)^b) (hz : HasSum (term 1 B N A) 0)
    (hi : s < N) (hs : HasSum (term 2 (((U:ℚ)/V)^(2*b)) (2*(2*b)*N) (chosen B N b s A)) x) :
    x ∈ P := by
  obtain ⟨p⟩ := part_exists (A:=A) (B:=B) hb hn hi
  have hx : HasSum (term 2 (((U:ℚ)/V)^(2*b)) (2*(2*b)*p.h) p.C) x := by
    apply (pad_iff 2 _ _ _ p.hd _).mp
    rw [p.coeff, mul_left_comm p.d,p.hn]
    exact hs
  by_cases ha : Mix.Active p.C
  · obtain ⟨hl,h0,hp,hm⟩ := p.normalized hv hu hcop hc hb hn hB hz ha
    exact hall hl p.hh p.index.1 p.index.2 p.hr h0 hm (common_sums hc.1 p.hh (by omega)
      (Small.period_data hl).1 (double_period hB p.hper) hp hx)
  have ht : HasSum (term 2 (((U:ℚ)/V)^(2*b)) (2*(2*b)*p.h) p.C) 0 := by
    convert (hasSum_zero (β:=ℕ) (α:=ℝ)) using 1
    funext n
    rw [term]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun j hj => ?_
    have ht : p.C j = 0 := by_contra fun hn => ha ⟨j,(Finset.mem_Icc.mp hj).1,hn⟩
    simp [ht]
  rw [hx.unique ht]
  exact P.zero_mem

def zeroValues : Submodule ℚ ℝ :=
  Submodule.span ℚ {y : ℝ | ∃ (N : ℕ) (B : ℚ) (A : ℕ → ℚ), 0 < N ∧ 1 < |B| ∧
    HasSum (term 1 B N A) 0 ∧ HasSum (term 2 B N A) y}

theorem all_values {P : Submodule ℚ ℝ}
    (hall : ∀ {U V h r : ℕ} {C : ℕ → ℚ} {y : ℝ}, Small.Listed U V →
      0 < h → 0 < r → r ≤ h → r.Coprime h → LogGrid.Z U h ≠ 0 →
      array (2*Small.period U*h) C ∈ compact U V h (Small.period U) r →
      HasSum (term 2 (((U:ℚ)/V)^Small.period U) (2*Small.period U*h) C) y → y ∈ P) :
    zeroValues ≤ P := by
  apply Submodule.span_le.mpr
  rintro x ⟨N,B,A,hn,hbig,hz,hs⟩
  obtain ⟨U,V,b,hv,hu,hcop,hc,hb,hB⟩ := primitive_base hbig
  let c := (U:ℚ)/V
  let D := c^(2*b)
  let L := 2*(2*b)*N
  have hD : 1 < |(D:ℝ)| := by
    rw [← Rat.cast_abs]
    exact_mod_cast (one_lt_pow₀ hc.1 (by omega : 2*b ≠ 0)).trans_le (le_abs_self _)
  let v (i : ℕ) := ∑' n, term 2 D L (chosen B N b i A) n
  have hv' (i : ℕ) : HasSum (term 2 D L (chosen B N b i A)) (v i) :=
    (Mixed.convergence 2 L D _ hD).hasSum
  have hsum : HasSum (term 2 D L (padded B N b A)) x := by
    unfold D c L padded
    rw [← square_base hB,show 2*(2*b)*N=2*b*(2*N) by ring,pad_iff 2 _ _ _ (by omega),
      funext (pack_term 2 B hn A 2)]
    exact group_hasSum (by decide) hs
  have hjoin : HasSum (term 2 D L (padded B N b A)) (∑ i ∈ Finset.range N, v i) := by
    have H := hasSum_sum (s := Finset.range N) (fun r _ => hv' r)
    refine H.congr_fun ?_
    intro n
    simp only [term,← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.sum_eq_single (j%N)]
    · rw [chosen,filterResidue,Nat.mod_mod,ite_eq_left rfl]
    · intro r hr hrj
      have e : j%N ≠ r%N := by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hr)];exact hrj.symm
      rw [chosen,filterResidue,ite_eq_right e,Rat.cast_zero,zero_div]
    · exact fun e => (e (Finset.mem_range.mpr (Nat.mod_lt _ hn))).elim
  rw [hsum.unique hjoin]
  exact P.sum_mem fun i hi => sector_mem hall hv hu hcop hc hb hn hB hz (Finset.mem_range.mp hi) (hv' i)

#print axioms all_values
end BBP.Second
end

