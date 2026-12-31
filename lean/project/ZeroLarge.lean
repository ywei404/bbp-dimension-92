import ZeroBound

noncomputable section
namespace BBP.Prime13.ZeroSlice
open BBP.Prime13.Slice
open BBP.Analytic BBP.Transform
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {U V N n k i : ℕ} {z t : ℂ} {B D : ℚ} {A : ℕ → ℚ} {x : ℝ}

private theorem compress_sum (hn : 0 < n) (hk : 0 < k) (hN : N = k*n) (hD : D = B^k)
    (hD1 : 1 < |D|) (hB : 1 < |B|) (hs : HasSum (term 1 D N A) x)
    (ha : ∀ u : ℂ, u^N = (D:ℂ)⁻¹ → rawWeight N A u ≠ 0 → u^n = (B:ℂ)⁻¹) :
    HasSum (term 1 B n A) x := by
  have hp : 0 < N := by rw [hN]; positivity
  have hle : n ≤ N := Nat.le_of_dvd hp ⟨k,by rw [hN,Nat.mul_comm]⟩
  have eq : term 1 D N A = term 1 D N (pack B n A) := by
    funext l
    unfold term
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [active_pack hp hn hle hD1 ha hi]
  rw [eq,hN,hD,funext (pack_term 1 B hn A k)] at hs
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ)⁻¹ hn
  have he := raw_hasSum hn hB (Complex.isPrimitiveRoot_exp n hn.ne') ht A
  have hf : Summable (term 1 B n A) := by
    simpa [Function.comp_def] using (he.map Complex.reCLM Complex.reCLM.continuous).summable
  rw [← (group_hasSum hk hf.hasSum).unique hs]
  exact hf.hasSum

variable (s : ZeroSlice U V) {E : ℕ}

theorem compress_residue (he : E ∣ s.M) : OnResidue s.h (2*E*s.h) s.r s.A := by
  intro j hj hle ha
  exact s.hA j hj (hle.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 2 (Nat.le_of_dvd s.hm he)))) ha

theorem compress (hE : 0 < E) (he : E ∣ s.M) (hc : s.Covers E) :
    HasSum (term 1 (((U:ℚ)/V)^E) (2*E*s.h) s.A) (s.y * Real.pi) := by
  obtain ⟨k,hk⟩ := he
  have hm := s.hm
  have hh := s.hh
  have hk0 : 0 < k := by
    by_contra! h
    rw [hk,show k = 0 by omega,mul_zero] at hm
    omega
  refine compress_sum (by positivity) hk0 (by rw [hk];ring) (by rw [s.hd,hk,pow_mul])
    s.base_gt ((one_lt_pow₀ s.hp.1 hE.ne').trans_le (le_abs_self _)) s.hs ?_
  intro u ha hb
  rw [Nat.mul_comm (2*E) s.h,pow_mul u s.h,pow_mul (u^s.h) 2,
    s.phase_eq (hc u ⟨ha,hb⟩),Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,
    Rat.cast_natCast,← inv_pow,inv_div]

#print axioms compress_residue
#print axioms compress
end BBP.Prime13.ZeroSlice
end
noncomputable section
namespace BBP.Prime13
open BBP.Transform BBP.Plane ActiveFibre GenLocal
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {U V n N b : ℕ} {B : ℚ} {A : ℕ → ℚ} {x : ℝ}

namespace ZeroSlice
variable (s : ZeroSlice U V) {α : ℂ}

theorem low_bound (ha : s.Active α) (hz : IsPrimitiveRoot (phase U V s.h α) 2)
    (hl : s.Last 2) : U ≤ 95 ∧ s.h ≤ 47 ∧ U+V ∣ 4*s.h := by
  have hd := s.two_dvd ha hz hl
  have hh := s.hh
  have hv := s.hv
  obtain ⟨g,_,hg,_,hf⟩ := s.fourier (by decide : 0 < 2) s.heven (s.covers_two hl)
  have h4 := hf.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by decide : 0 < 4) hg))
  have h1 := h4.trans_le (Nat.mul_le_mul_right 4 (FourierTail.C_bounds hv s.hu).2)
  have h2 := Nat.le_of_dvd (by positivity : 0 < 4*s.h) hd
  have h3 : U < 384 := BBP.Prime13.two_cutoff (by omega)
  obtain ⟨hu,hh'⟩ := FourierTail.two_cutoff_core h3 hv s.hu hh hd h4
  exact ⟨hu,hh',hd⟩

theorem high_bound (h5 : 5 ≤ U) (hn : 3 ≤ n) (ha : s.Active α)
    (hz : IsPrimitiveRoot (phase U V s.h α) n) (hl : s.Last n) :
    U ≤ 676 ∧ U ≤ 24*s.h ∧ n.totient < 160 ∧ n ≤ 630 ∧ LargeOrderTest U V s.h := by
  have hu0 := s.hv.trans s.hu
  obtain ⟨he,hb⟩ := orbit_param (β := (α^s.h)⁻¹) s.hv s.hu (by omega : 0 < n) hz
  obtain ⟨F⟩ := OrbitFactor.exists_of_algebraic hb
  have hd := maximal_dvd s.hh s.hcop s.hv s.hu s.hc (Nat.mul_pos (by decide) s.hm)
    s.base_gt s.square s.hA s.hy s.hs ha hn hz (s.max_div hl) F
  have hP := s.primitive_cost h5 hn ha hz (s.max_div hl) F
  have hlow : U^n.totient ≤ 4^n.totient * F.T^2 := by
    rcases F.norm_alternatives hb he hz (by omega) s.hc hu0 s.hv with H|H
    · exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ s.hv) _).trans
        (H.trans (Nat.le_mul_of_pos_left _ (by positivity)))
    exact H.1
  obtain ⟨hφ,hm⟩ := Angular.sharp h5 s.hv s.hu hn hlow (part_upper hn hP)
  exact ⟨pell_cutoff s.hu s.hv s.hc s.hp hn hz F hP,
    length_bound s.hv s.hu s.hc s.hh hn hz F hd,hφ,hm,
    length_prime_test s.hv s.hu s.hc s.hp h5 hn hz F hd⟩

theorem bounds (h5 : 5 ≤ U) :
    U ≤ 676 ∧ U ≤ 24*s.h ∧
      ∃ n : ℕ, 2 ≤ n ∧ n ≤ 630 ∧ s.Last n ∧ OrderTest U V s.h n ∧
        ∃ α, s.Active α ∧ IsPrimitiveRoot (phase U V s.h α) n := by
  obtain ⟨α,n,ha,hn,hz,hl⟩ := s.max_exists
  by_cases h : n = 2
  · subst n
    obtain ⟨hu,hh,hd⟩ := s.low_bound ha hz hl
    have hv := s.hv
    have h0 := s.hh
    have := Nat.le_of_dvd (by positivity : 0 < 4*s.h) hd
    exact ⟨by omega,by omega,2,hn,by decide,hl,Or.inl ⟨rfl,hu,hh,hd⟩,α,ha,hz⟩
  obtain ⟨hu,hh,hφ,hm,ht⟩ := s.high_bound h5 (by omega) ha hz hl
  exact ⟨hu,hh,n,hn,hm,hl,Or.inr ⟨by omega,hφ,ht⟩,α,ha,hz⟩

#print axioms low_bound
#print axioms high_bound
#print axioms bounds
end ZeroSlice
end BBP.Prime13
end
noncomputable section
namespace BBP.Prime13.ZeroSlice
open BBP.Prime13.Slice
open BBP.Transform ActiveFibre GenLocal
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {U V E L n k : ℕ} {B : ℚ} {A : ℕ → ℚ}

variable (s : ZeroSlice U V)

theorem compress_weightAt (hE : 0 < E) (he : E ∣ s.M) (hc : s.Covers E) (x : ℂ) :
    weightAt s.D (2*s.M*s.h) s.A x =
      weightAt (((U:ℚ)/V)^E) (2*E*s.h) s.A x := by
  let B := ((U:ℚ)/V)^E
  have hh := s.hh
  have hm := s.hm
  have hn : 0 < 2*E*s.h := by positivity
  have hB : B ≠ 0 := pow_ne_zero _ (zero_lt_one.trans s.hp.1).ne'
  have hle := Nat.mul_le_mul_right s.h (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hm he))
  have ha (u : ℂ) (hu : u^(2*s.M*s.h) = (s.D:ℂ)⁻¹) (hw : rawWeight (2*s.M*s.h) s.A u ≠ 0) :
      u^(2*E*s.h) = (B:ℂ)⁻¹ := by
    unfold B
    rw [Nat.mul_comm (2*E) s.h,pow_mul u s.h,pow_mul (u^s.h) 2,
      s.phase_eq (hc u ⟨hu,hw⟩),Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_natCast,← inv_pow,inv_div]
  have hw : weightAt s.D (2*s.M*s.h) s.A x =
      weightAt s.D (2*s.M*s.h) (pack B (2*E*s.h) s.A) x := by
    unfold weightAt
    split
    · unfold rawWeight
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [active_pack (by positivity) hn hle s.base_gt ha hj]
    · rfl
  obtain ⟨k,hk⟩ := he
  have hk0 : 0 < k := by
    by_contra! h
    rw [hk,show k = 0 by omega,mul_zero] at hm
    omega
  have hD : s.D = B^k := by rw [s.hd,hk,pow_mul]
  rw [hw,hD,show 2*s.M*s.h = k*(2*E*s.h) by rw [hk];ring]
  exact packed_weightAt hn hk0 hB s.A x

theorem repack_active (hL : 0 < L) (hc : s.Covers L) :
    ∃ B : ℕ → ℚ, OnResidue s.h (2*L*s.h) s.r B ∧
      HasSum (term 1 (((U:ℚ)/V)^L) (2*L*s.h) B) (s.y * Real.pi) ∧
      (∀ x, weightAt (((U:ℚ)/V)^L) (2*L*s.h) B x = weightAt s.D (2*s.M*s.h) s.A x) ∧
      (∀ x, hits (((U:ℚ)/V)^L) (2*L*s.h) B x ↔ s.Active x) := by
  obtain ⟨E,hE,_,hcov,hmin⟩ := least_period s.hv s.hu
    (Nat.mul_pos (by decide : 0 < 2) s.hm) s.square s.A s.h
  have dvd (k : ℕ) (hk : s.Covers k) : E ∣ k := by
    apply hmin
    rintro n ⟨_,x,hx,hz⟩
    exact hz.dvd_of_pow_eq_one _ (hk x hx)
  have he := dvd _ s.covers_base
  obtain ⟨k,hk⟩ := dvd _ hc
  have hk0 : 0 < k := by
    by_contra! h
    rw [hk,show k = 0 by omega,mul_zero] at hL
    omega
  have hh := s.hh
  have hn : 0 < 2*E*s.h := by positivity
  let B := ((U:ℚ)/V)^E
  have hB : B ≠ 0 := pow_ne_zero _ (zero_lt_one.trans s.hp.1).ne'
  rw [hk,show 2*(E*k)*s.h = k*(2*E*s.h) by ring,pow_mul]
  have eq (x : ℂ) : weightAt (B^k) (k*(2*E*s.h)) (pack B (2*E*s.h) s.A) x =
      weightAt s.D (2*s.M*s.h) s.A x := by
    rw [packed_weightAt hn hk0 hB,s.compress_weightAt hE he hcov]
  refine ⟨pack B (2*E*s.h) s.A,
    pack_residue hh (by positivity) (s.compress_residue he) _ _,?_,eq,?_⟩
  · rw [funext (pack_term 1 B hn s.A k)]
    exact group_hasSum hk0 (s.compress hE he hcov)
  intro x
  unfold Active
  rw [← weightAt_iff,← weightAt_iff,eq]


#print axioms compress_weightAt
#print axioms repack_active
end BBP.Prime13.ZeroSlice
end
noncomputable section
namespace BBP.Prime13
open BBP.Transform BBP.Plane ActiveFibre GenLocal
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {U V n h E : ℕ}

/-- For order two the Fourier bound and the divisibility relation
put the entire triple on the explicit list. -/
theorem ZeroSlice.order_two_list (s : ZeroSlice U V) (h5 : 5 ≤ U)
    (hl : s.Last 2) (ht : OrderTest U V s.h 2) :
    (U,V,s.h) ∈ FourierTail.OrderTwo.candidates := by
  rcases ht with ⟨_,hu,_,hd⟩|⟨hn,_⟩
  · exact FourierTail.OrderTwo.mem h5 (by omega) s.hv s.hu s.hc s.hp s.hh hd
      (s.fourier (by decide : 0 < 2) s.heven (s.covers_two hl))
  · omega

/-- Each grid carries arbitrary rational coefficients on a single
residue class. No independent hypothesis on their size is used. -/
def zero_GridZero (U V h E : ℕ) : Prop :=
  ∀ (r : ℕ) (A : ℕ → ℚ) (y : ℝ), r.Coprime h → OnResidue h (2*E*h) r A →
    IsAlgebraic ℚ y → HasSum (term 1 (((U:ℚ)/V)^E) (2*E*h) A) (y*Real.pi) → ¬ ∃ α, hits (((U:ℚ)/V)^E) (2*E*h) A α

theorem ZeroSlice.grid_witness (s : ZeroSlice U V) (hE : 0 < E) (he : s.Covers E) :
    ¬ zero_GridZero U V s.h E := by
  obtain ⟨B,hB,hs,_,ha⟩ := s.repack_active hE he
  intro h
  obtain ⟨α,hα⟩ := s.hy0
  exact h s.r B s.y s.hcop hB s.hy hs ⟨α,(ha α).mpr hα⟩
namespace ZeroSlice
variable (s : ZeroSlice U V)
theorem simultaneous (h5 : 5 ≤ U) (S : Finset ℕ)
    (hS : ∀ n ∈ S, Peak U V s.h (2*s.M) s.D s.A n) :
    ∃ T : ℕ → ℕ, (∀ n ∈ S, PeakTest U V n (T n)) ∧ Separated S T ∧
      (∏ n ∈ S, primPart n (T n)) ∣ s.h := by
  obtain ⟨f,hf⟩ := peak_choices s.hv s.hu S hS
  have hi (i) (hi : i ∈ S) (ε m) (hx : s.Active ε) (hm : 0 < m)
      (hz : IsPrimitiveRoot (phase U V s.h ε) m) (hd : i ∣ m) : m = i :=
    (hS i hi).2.2 _ ⟨hm,ε,hx,hz⟩ hd
  refine ⟨fun i => (f i).2.T,?_,?_,?_⟩
  · intro i hmem
    have ha := (hf i hmem).1
    have hz := (hf i hmem).2
    have hn := (hS i hmem).1
    exact peak_test s.hu s.hv s.hc s.hp h5 hn hz (f i).2
      (s.primitive_cost h5 hn ha hz (hi i hmem) (f i).2)
  · intro i hI j hJ hij
    exact ⟨fun hd => hij ((hS i hI).2.2 _ (hS j hJ).2.1 hd).symm,
      part_coprime s.hu s.hv s.hc (le_trans (by decide : 2 ≤ 3) (hS i hI).1)
        (le_trans (by decide : 2 ≤ 3) (hS j hJ).1) (f i).2 (f j).2
        (hf i hI).2 (hf j hJ).2 (fun h => (hij h).elim)⟩
  · exact maximal_product s.hh s.hcop s.hv s.hu s.hc (Nat.mul_pos (by decide) s.hm)
      s.base_gt s.square s.hA s.hy s.hs S id (fun i => (f i).1) (fun i => (f i).2)
      (fun i hi => (hf i hi).1) (fun i hi => le_trans (by decide : 2 ≤ 3) (hS i hi).1)
      (fun i hi => (hf i hi).2) hi (fun _ _ _ _ h _ => h)

theorem sieve_period (h5 : 5 ≤ U) :
    ∃ E : ℕ, 0 < E ∧ E ∣ envelope 630 ∧ E ∣ s.M ∧ s.Covers E ∧
      ((E = 2 ∧ U ≤ 95 ∧ (U,V,s.h) ∈ FourierTail.OrderTwo.candidates) ∨ PeakSystem U V s.h E) := by
  obtain ⟨_,_,n,hn,_,hl,ht,a,ha,hz⟩ := s.bounds h5
  by_cases he : n = 2
  · subst n
    have hu := (s.low_bound ha hz hl).1
    exact ⟨2,by decide,Finset.dvd_lcm (f := id)
      (show 2 ∈ Finset.Icc 1 630 by exact Finset.mem_Icc.mpr ⟨by decide,by decide⟩),
      s.heven,s.covers_two hl,Or.inl ⟨rfl,hu,s.order_two_list h5 hl ht⟩⟩
  obtain ⟨S,hS,_⟩ := peaks_cover s.hv s.hu (Nat.mul_pos (by decide) s.hm) s.square s.A s.h
  have hne : n ∈ S := by
    refine (hS n).mpr ⟨by omega,⟨by omega,a,ha,hz⟩,?_⟩
    rintro m ⟨hm,ε,hx,hz'⟩ hd
    exact s.max_div hl ε m hx hm hz' hd
  obtain ⟨T,hT,hsep,hprod⟩ := s.simultaneous h5 S (fun i hi => (hS i).mp hi)
  have hd : joinOrders S ∣ envelope 630 := by
    apply Finset.lcm_dvd
    intro i hi
    apply Finset.dvd_lcm
    apply Finset.mem_Icc.mpr
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨by decide,by decide⟩
    exact ⟨le_trans (by decide : 1 ≤ 3) (hT i hi).order,(hT i hi).upper⟩
  have hm : joinOrders S ∣ s.M := by
    apply Finset.lcm_dvd
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact s.heven
    obtain ⟨_,x,hx,hz'⟩ := ((hS i).mp hi).2.1
    exact hz'.dvd_of_pow_eq_one _ (s.covers_base x hx)
  exact ⟨_,Nat.pos_of_dvd_of_pos hm s.hm,hd,hm,s.covers_join S hS,
    Or.inr ⟨S,T,⟨n,hne⟩,rfl,hT,hsep,hprod⟩⟩

theorem sieve (h5 : 5 ≤ U) :
    ∃ E : ℕ, SieveGrid U V s.h E ∧ s.Covers E ∧ E ∣ s.M := by
  obtain ⟨hu,hh,_⟩ := s.bounds h5
  obtain ⟨E,hE,hd,hm,hcov,ht⟩ := s.sieve_period h5
  have hv := s.hv
  have huv := s.hu
  have hk : FourierTail.K U V ≤ 11 := (FourierTail.K_spec hv huv _).mpr (by norm_num;omega)
  have hC : FourierTail.C U V ≤ 18 := FourierTail.C_iff.mpr (by omega)
  have h36 := (s.cost hE hm hcov).trans_le
    (Nat.mul_le_mul_right E (show 2*FourierTail.C U V ≤ 36 by omega))
  exact ⟨E,⟨h5,hu,hv,huv,s.hc,s.hp,s.hh,hh,hE,hd,h36,s.fourier hE hm hcov,ht⟩,hcov,hm⟩

#print axioms covers_join
#print axioms simultaneous
#print axioms sieve_period
#print axioms sieve
end ZeroSlice
end BBP.Prime13
end
noncomputable section
namespace BBP.Prime13
open BBP.Plane BBP.Transform ActiveFibre GenLocal
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {U V : ℕ}
namespace ZeroSlice
variable (s : ZeroSlice U V) {E : ℕ}

theorem endpoint_cost (hU : U = 676) (hV : V = 675) (hE : 0 < E) (he : E ∣ s.M) (support : s.Covers E) :
    ∃ g : ℕ, 0 < g ∧ g ∣ 2*E ∧ g.Coprime s.h ∧ s.h < 15*g := by
  have hv := s.hv
  have hu := s.hu
  have hu0 := hv.trans hu
  have hh := s.hh
  have hm := s.hm
  let ρ := ((V:ℝ)/U)^(((2*s.h:ℕ):ℝ)⁻¹)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρE : ρ^(2*s.h) = (V:ℝ)/U := by
    unfold ρ
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (V:ℝ)/U),
      inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hρ1 : ρ < 1 := by
    apply (pow_lt_one_iff_of_nonneg hρ.le (by positivity : 2*s.h ≠ 0)).mp
    rw [hρE,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hu
  have hρC : (ρ:ℂ)^(2*s.h) = (V:ℂ)/U := by
    rw [← Complex.ofReal_pow,hρE,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have ht : (ρ:ℂ)^(2*s.M*s.h) = (s.D:ℂ)⁻¹ := by
    rw [show 2*s.M*s.h = 2*s.h*s.M by ring,pow_mul,hρC,s.hd,Rat.cast_pow,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_natCast,← inv_pow,inv_div]
  have act (x : ℂ) (hx : s.Active x) : x^(2*E*s.h) = (ρ:ℂ)^(2*E*s.h) := by
    rw [show 2*E*s.h = 2*s.h*E by ring,pow_mul x (2*s.h),pow_mul (ρ:ℂ) (2*s.h),hρC,
      Nat.mul_comm 2 s.h,pow_mul x s.h]
    exact s.phase_eq (support x hx)
  have hrat : ((ρ:ℂ)^s.h)^2 = (((V:ℚ)/U:ℚ):ℂ) := by
    rw [← pow_mul,Nat.mul_comm s.h 2,hρC,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  obtain ⟨g,L,b,d,hg,hd,hc,hL,hl,hb,hd',h1,h2,hrow⟩ :=
    frequency_zero_row hh (by positivity : 0 < 2*E) (even_two_mul E) s.hcop
      (by positivity : 0 < 2*s.M*s.h) (mul_dvd_mul (Nat.mul_dvd_mul_left 2 he) (dvd_refl s.h))
      s.base_gt ht hρ hρ1 ⟨_,hrat⟩ s.hA s.hy s.hy0 s.hs (fun x ha hb => act x ⟨ha,hb⟩)
  refine ⟨g,hg,hd,hc,FourierTail.Endpoint.dominant hρ hρ1 hh hg hL hl ?_ hb hd' h1 h2 hrow⟩
  rw [← pow_mul,Nat.mul_comm s.h 2,hρE,hV,hU]
  norm_num

theorem below_512 (s : ZeroSlice U V) : U < 512 := by
  by_contra! h512
  obtain ⟨E,hg,hcov,hd⟩ := s.sieve (by omega)
  have ht : U = 676 ∧ V = 675 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ := hg
    rcases ht with ⟨_,hu,_⟩|⟨S,T,⟨n,hn⟩,_,hs,_⟩
    · omega
    exact (hs n hn).top s.hv s.hu s.hc h512
  obtain ⟨hU,hV⟩ := ht
  subst U V
  obtain ⟨hh,hE⟩ := hg.endpoint
  obtain ⟨g,_,hg,_,hl⟩ := s.endpoint_cost rfl rfl (Nat.pos_of_dvd_of_pos hd s.hm) hd hcov
  rw [hE] at hg
  have := Nat.le_of_dvd (by decide : 0 < 2*6) hg
  omega

#print axioms endpoint_cost
#print axioms below_512
end ZeroSlice
end BBP.Prime13
end
