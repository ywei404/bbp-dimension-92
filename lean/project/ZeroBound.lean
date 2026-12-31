import ZeroFibre

/-! The spectral zero_sieve also applies to logarithmic relations summing to zero. -/
noncomputable section
namespace BBP.Prime13
open BBP.Transform BBP.Plane ActiveFibre GenLocal
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
variable {U V h E : ℕ}

namespace ZeroSlice
variable (s : ZeroSlice U V)

/-- Any active order at least three divides an active order
maximal for divisibility. -/
theorem covers_join (S : Finset ℕ)
    (hS : ∀ n, n ∈ S ↔ Peak U V s.h (2*s.M) s.D s.A n) :
    s.Covers (joinOrders S) := by
  classical
  have hm : 0 < 2*s.M := Nat.mul_pos (by decide) s.hm
  intro x hx
  obtain ⟨k,hk,hz⟩ := ActiveFibre.order_data (s.hv.trans s.hu) s.hv hm s.square hx.1
  have hk' : Present U V s.h (2*s.M) s.D s.A k := ⟨hk,x,hx,hz⟩
  have hd : k ∣ joinOrders S := by
    by_cases h3 : 3 ≤ k
    · let w := (Finset.Icc 3 (2*s.M)).filter
        (fun i => Present U V s.h (2*s.M) s.D s.A i ∧ k ∣ i)
      have hw (i : ℕ) (hi : Present U V s.h (2*s.M) s.D s.A i) (hd : k ∣ i) :
          i ∈ w := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨h3.trans (Nat.le_of_dvd hi.1 hd),Nat.le_of_dvd hm
              (present_dvd s.hv s.hu s.square hi)⟩,hi,hd⟩
      obtain ⟨n,hn,hl⟩ := Finset.exists_max_image w id ⟨k,hw k hk' (dvd_refl k)⟩
      obtain ⟨hni,hp,hd⟩ := Finset.mem_filter.mp hn
      have hi : n ∈ S := by
        refine (hS n).mpr ⟨(Finset.mem_Icc.mp hni).1,hp,?_⟩
        intro m ha hd'
        exact le_antisymm (hl _ (hw m ha (hd.trans hd'))) (Nat.le_of_dvd ha.1 hd')
      exact hd.trans (Finset.dvd_lcm (f := id) (Finset.mem_insert_of_mem hi))
    have hk2 : k ∣ 2 := by interval_cases k <;> decide
    exact hk2.trans (Finset.dvd_lcm (f := id) (Finset.mem_insert_self 2 S))
  obtain ⟨j,hj⟩ := hd
  rw [hj,pow_mul,hz.pow_eq_one,one_pow]

end ZeroSlice
end BBP.Prime13
end
noncomputable section
namespace BBP.Prime13.Small
open BBP.Plane ActiveFibre GenLocal
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {U V n E : ℕ}
theorem zero_height (s : ZeroSlice U V) (hp : 0 < E) (hc : s.Covers E) :
    s.h < 2*FourierTail.C U V*E := by
  obtain ⟨L,hL,_,hcL,hm⟩ := least_period s.hv s.hu
    (Nat.mul_pos (by decide : 0 < 2) s.hm) s.square s.A s.h
  have dvd (k : ℕ) (hk : s.Covers k) : L ∣ k := by
    apply hm
    rintro i ⟨_,x,hx,hz⟩
    exact hz.dvd_of_pow_eq_one _ (hk x hx)
  exact (s.cost hL (dvd _ s.covers_base) hcL).trans_le
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hp (dvd _ hc)))

def zero_Retained (s : ZeroSlice U V) (i : ℕ) : Prop :=
  Peak U V s.h (2*s.M) s.D s.A i ∧ ¬ i ∣ period U

theorem zero_maximal_set (hl : Listed U V) (s : ZeroSlice U V) :
    ∃ S : Finset ℕ, (∀ i, i ∈ S ↔ zero_Retained s i) ∧ s.Covers (common U S) := by
  classical
  obtain ⟨R,hR,_⟩ := peaks_cover s.hv s.hu (Nat.mul_pos (by decide) s.hm) s.square s.A s.h
  let S := R.filter (fun i => ¬ i ∣ period U)
  refine ⟨S,fun i => ?_,?_⟩
  · rw [show S = R.filter (fun i => ¬ i ∣ period U) by rfl,Finset.mem_filter,hR]
    rfl
  have hp : period U ∣ common U S :=
    Finset.dvd_lcm (f:=id) (Finset.mem_insert_self _ _)
  have hd : joinOrders R ∣ common U S := by
    apply Finset.lcm_dvd
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (period_data hl).2.1.trans hp
    by_cases h : i ∣ period U
    · exact h.trans hp
    exact Finset.dvd_lcm (f:=id) (Finset.mem_insert_of_mem
      (show i ∈ S from Finset.mem_filter.mpr ⟨hi,h⟩))
  intro a ha
  obtain ⟨j,hj⟩ := hd
  rw [hj,pow_mul,s.covers_join R hR a ha,one_pow]

theorem zero_test (hl : Listed U V) (s : ZeroSlice U V) (S : Finset ℕ)
    (hs : ∀ i ∈ S, zero_Retained s i) (hc : s.Covers (common U S))
    (f : ℕ → LiftChoice s.h)
    (hf : ∀ i ∈ S, Realizes U V (2*s.M) s.D s.A i (f i)) :
    0 < common U S ∧ (∏ i ∈ S, primPart i (f i).2.T) ∣ s.h ∧
    ∀ i ∈ S, i < primPart i (f i).2.T ∧
      primPart i (f i).2.T < 2 * FourierTail.C U V * period U * i ∧
      (f i).2.T < 600*i^2 ∧ i.totient < 177 ∧ i ≤ 1113 := by
  classical
  have hp := period_data hl
  let P := fun i => primPart i (f i).2.T
  have hprod : (∏ i ∈ S, P i) ∣ s.h := by
    refine maximal_product s.hh s.hcop s.hv s.hu s.hc (Nat.mul_pos (by decide) s.hm)
      s.base_gt s.square s.hA s.hy s.hs S id (fun i => (f i).1) (fun i => (f i).2)
      (fun i hi => (hf _ hi).1) ?_ (fun i hi => (hf _ hi).2) ?_ (fun _ _ _ _ h _ => h)
    · exact fun i hi => le_trans (by decide : 2 ≤ 3) (hs i hi).1.1
    intro i hi ε m hx hm hz hd
    exact (hs i hi).1.2.2 _ ⟨hm,ε,hx,hz⟩ hd
  have hlow (i) (hi : i ∈ S) : i < P i ∧ 2^i.totient ≤ (f i).2.T^6 :=
    nonfree hl s.hv s.hu s.hc (hs i hi).1.1 (hs i hi).2 (hf i hi).2 (f i).2
  have hdiv : common U S ∣ period U * (∏ i ∈ S, i) := by
    apply Finset.lcm_dvd
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => j) hi) _
  have hpos : 0 < period U * (∏ i ∈ S, i) :=
    Nat.mul_pos hp.1 (Finset.prod_pos (fun i hi => lt_of_lt_of_le
      (by decide : 0 < 3) (hs i hi).1.1))
  have hc0 := Nat.pos_of_dvd_of_pos hdiv hpos
  have hh := (zero_height s hc0 hc).trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos hdiv))
  refine ⟨hc0,hprod,?_⟩
  intro i hi
  have hi3 := (hs i hi).1.1
  have hi0 : 0 < i := by omega
  have hbound : P i < 2*FourierTail.C U V*period U*i := by
    have hm := Nat.le_of_dvd s.hh hprod
    rw [← Finset.mul_prod_erase S P hi] at hm
    have hsmall : P i * (∏ j ∈ S.erase i, j) ≤ s.h := by
      refine le_trans (Nat.mul_le_mul_left _ ?_) hm
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun j hj => (hlow j (Finset.mem_of_mem_erase hj)).1.le)
    rw [← Finset.mul_prod_erase S (fun j => j) hi] at hh
    apply Nat.lt_of_mul_lt_mul_right (show P i * (∏ j ∈ S.erase i, j) <
      2*FourierTail.C U V*period U*i * (∏ j ∈ S.erase i, j) from ?_)
    convert hsmall.trans_lt hh using 1
    ring
  have ht : (f i).2.T < 600*i^2 := by
    have hg := Nat.mul_div_cancel' (Nat.gcd_dvd_left (f i).2.T i)
    have hstep := Nat.mul_le_mul_right ((f i).2.T / Nat.gcd (f i).2.T i)
      (Nat.le_of_dvd hi0 (Nat.gcd_dvd_right (f i).2.T i))
    rw [hg] at hstep
    have hle : (f i).2.T ≤ i * P i := by
      unfold P
      rw [primPart,excess,ite_eq_right (by omega : i ≠ 2)]
      exact hstep
    calc
      _ ≤ i * P i := hle
      _ < i * (600*i) := Nat.mul_lt_mul_of_pos_left
        (hbound.trans_le (Nat.mul_le_mul_right i hp.2.2.2.1)) hi0
      _ = _ := by ring
  exact ⟨(hlow i hi).1,hbound,ht,cutoff hi0 (hlow i hi).2 ht⟩

theorem zero_height_strong (s : ZeroSlice U V) {E : ℕ} (hc : s.Covers E) :
    ∃ g : ℕ, 0 < g ∧ g ∣ 2*E ∧ g.Coprime s.h ∧ s.h < FourierTail.C U V*g := by
  obtain ⟨L,hL,_,hcL,hm⟩ := least_period s.hv s.hu
    (Nat.mul_pos (by decide : 0 < 2) s.hm) s.square s.A s.h
  have dvd (k : ℕ) (hk : s.Covers k) : L ∣ k := by
    apply hm
    rintro i ⟨_,x,hx,hz⟩
    exact hz.dvd_of_pow_eq_one _ (hk x hx)
  obtain ⟨g,hg,hd,hcop,hlt⟩ := s.fourier hL (dvd _ s.covers_base) hcL
  exact ⟨g,hg,hd.trans (Nat.mul_dvd_mul_left _ (dvd E hc)),hcop,hlt⟩

theorem zero_sieve (hl : Listed U V) (s : ZeroSlice U V) :
    ∃ (S : Finset ℕ) (T : ℕ → ℕ), (∀ i, i ∈ S ↔ zero_Retained s i) ∧
      (∀ i ∈ S, (U,V,i,T i) ∈ labels) ∧
      (∏ i ∈ S, primPart i (T i)) ∣ s.h ∧
      0 < common U S ∧ s.Covers (common U S) ∧
      ∃ g : ℕ, 0 < g ∧ g ∣ 2*common U S ∧ g.Coprime s.h ∧ s.h < FourierTail.C U V*g := by
  obtain ⟨S,hS,hc⟩ := zero_maximal_set hl s
  obtain ⟨f,hf⟩ := peak_choices s.hv s.hu S (fun i hi => ((hS i).mp hi).1)
  obtain ⟨hpos,hprod,ht⟩ := zero_test hl s S (fun i hi => (hS i).mp hi) hc f hf
  refine ⟨S,fun i => (f i).2.T,hS,?_,hprod,hpos,hc,zero_height_strong s hc⟩
  intro i hi
  obtain ⟨hp,hd⟩ := (hS i).mp hi
  obtain ⟨_,hcost,_,hφ,hmax⟩ := ht i hi
  exact read_order hl s.hv s.hu s.hc hp.1 hd (hf i hi).2 (f i).2
    hcost (scanned hp.1 hmax hφ)

theorem zero_last84 (hl : Listed U V) (s : ZeroSlice U V) : s.Last 84 := by
  obtain ⟨a,k,ha,hk,hz,hlast⟩ := s.max_exists
  have hk' : k ≤ 84 := by
    by_cases hd : k ∣ period U
    · have hp := period_data hl
      exact (Nat.le_of_dvd hp.1 hd).trans (hp.2.2.1.trans (by decide))
    have hk3 : 3 ≤ k := by
      by_contra! hc
      exact hd (by rw [show k = 2 by omega];exact (period_data hl).2.1)
    obtain ⟨S,T,hS,hT,_⟩ := zero_sieve hl s
    have hmem : k ∈ S := by
      refine (hS k).mpr ⟨⟨hk3,⟨by omega,a,ha,hz⟩,?_⟩,hd⟩
      rintro m ⟨hm,ε,hx,hz'⟩ hkm
      exact s.max_div hlast ε m hx hm hz' hkm
    have hb : labels.all (fun p => decide (p.2.2.1 ≤ 84)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hb _ (hT k hmem))
  intro x m hx hm hz'
  exact (hlast x m hx hm hz').trans hk'
theorem zero_pairs (hl : Listed U V) (s : ZeroSlice U V) :
    ∃ e d : ℕ, (e,d) ∈ choices U V (localLabels U V) ∧
      0 < e ∧ s.Covers e ∧ d ∣ s.h ∧ s.h < 2*FourierTail.C U V*e ∧
      s.h < FourierTail.C U V*reduced s.h e := by
  obtain ⟨S,T,hS,hT,hprod,hp,hcov,g,hg,hd,hcop,hlt⟩ := zero_sieve hl s
  have hn (i) (hi : i ∈ S) : 0 < i ∧ i ≤ primPart i (T i) := by
    have hb : labels.all (fun p => decide (p.2.2.1 ≤ primPart p.2.2.1 p.2.2.2)) = true :=
      by decide +kernel
    exact ⟨lt_of_lt_of_le (by decide : 0 < 3) ((hS i).mp hi).1.1,
      of_decide_eq_true (List.all_eq_true.mp hb _ (hT i hi))⟩
  have ha (i) (hi : i ∈ S) : (i,T i) ∈ localLabels U V :=
    List.mem_map.mpr ⟨(U,V,i,T i),List.mem_filter.mpr ⟨hT i hi,decide_eq_true ⟨rfl,rfl⟩⟩,rfl⟩
  obtain ⟨e,hpos,he,hm⟩ := choices_cover hl (localLabels U V) S T hn ha
    ((Nat.le_of_dvd s.hh hprod).trans_lt (zero_height s hp hcov))
  have hdiv := coprime_dvd (hd.trans (Nat.mul_dvd_mul_left _ he)) hcop
  have hred : 0 < reduced s.h e := by
    have hn := Nat.mul_div_cancel' (Nat.gcd_dvd_left (2*e) (s.h^16))
    by_contra! hzero
    have hzero' : (2*e) / Nat.gcd (2*e) (s.h^16) = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hzero',mul_zero] at hn
    omega
  refine ⟨e,_,hm,hpos,?_,hprod,(zero_height s hp hcov).trans_le
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd hpos he)),
      hlt.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hred hdiv))⟩
  intro x hx
  obtain ⟨k,hk⟩ := he
  rw [hk,pow_mul,hcov x hx,one_pow]

theorem zero_covered (hl : Listed U V) (s : ZeroSlice U V) :
    ∃ e : ℕ, (s.h,e) ∈ grids U V ∧ s.Covers e := by
  obtain ⟨e,k,he,_,hcov,hd,hcost,hred⟩ := zero_pairs hl s
  have hs : checkSets U V = true := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact checked21
    · exact checked31
    · exact checked32
    · exact checked43
  have hp := pair_sound s.hh hd hcost hred (List.all_eq_true.mp hs _ he)
  rw [witness,List.any_eq_true] at hp
  obtain ⟨⟨h,E'⟩,hmem,hgood⟩ := hp
  obtain ⟨hh,hd'⟩ := of_decide_eq_true hgood
  change h = s.h at hh
  change e ∣ E' at hd'
  subst h
  refine ⟨E',hmem,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ := hd'
  rw [hi,pow_mul,hcov x hx,one_pow]

#print axioms zero_covered
end BBP.Prime13.Small
end
noncomputable section
namespace BBP.Prime13.Small.Orbit
open BBP.Plane GenLocal ActiveFibre Polynomial
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
variable {U V n E : ℕ} {β α : ℂ} {w : Pair} {S : List Label} {lib : List Pair}
theorem zero_local_divisor (s : ZeroSlice U V) (hα : s.Active α) (hn : 2 ≤ n)
    (hz : IsPrimitiveRoot (phase U V s.h α) n) (F : OrbitFactor ((α^s.h)⁻¹))
    (hfree : ∀ x m, s.Active x → 0 < m → IsPrimitiveRoot (phase U V s.h x) m →
      n < m → n ∣ m → (primPart n F.T).Coprime (2*m)) :
    primPart n F.T ∣ s.h := by
  have hp := (orbit_param s.hv s.hu (by omega : 0 < n) hz).1
  have hQ := F.orderQuotients (s.hv.trans s.hu) hp hz
  have ht := norm_pos s.hu hn hQ
  have hpart := part_pos n ht
  apply strip_dvd hpart s.hh
  intro q hq hd
  have hmax (x : ℂ) (m : ℕ) (hx : s.Active x) (hm : 0 < m)
      (hmz : IsPrimitiveRoot (phase U V s.h x) m) (hdm : n ∣ m) : ¬ q ∣ 2*m := by
    intro he
    have hle := Nat.le_of_dvd hm hdm
    rcases hle.eq_or_lt with heq|hlt
    · have hbig := prime_gt_order s.hu s.hc hn hQ hq hd
      rcases hq.dvd_mul.mp he with h2|hm'
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      have := Nat.le_of_dvd hm hm'
      omega
    have h := Nat.dvd_gcd hd he
    rw [(hfree x m hx hm hmz hlt hdm).gcd_eq_one] at h
    exact hq.not_dvd_one h
  have hcap := local_bound s.hh s.hcop s.hv s.hu s.hc (Nat.mul_pos (by decide) s.hm)
    s.base_gt s.square s.hA s.hy s.hs hα (by omega : 0 < n) hz q hmax F hq
    (hd.trans (part_dvd n F.T)) (no_small s.hu s.hc hn hQ hq hd)
  refine le_trans ?_ hcap
  apply (hq.pow_dvd_iff_le_factorization ht.ne').mp
  exact ((hq.pow_dvd_iff_le_factorization hpart.ne').mpr le_rfl).trans (part_dvd n F.T)

theorem zero_endpoint (hl : Listed U V) (s : ZeroSlice U V) (hc : s.Covers E)
    (hok : lib.all (Pair.valid U V) = true) (ht : scope s.h E S lib = true)
    (hα : s.Active α) (hn : 0 < n) (hz : IsPrimitiveRoot (phase U V s.h α) n) :
    ∃ a : ZL, (n,a) ∈ S ∧ aeval ((α^s.h)⁻¹) (pol ℤ a) = 0 := by
  have last' := zero_last84 hl s
  have search (d : ℕ) : ∀ (x : ℂ) (i : ℕ), s.Active x → 0 < i →
      IsPrimitiveRoot (phase U V s.h x) i → 84-i = d →
      ∃ a : ZL, (i,a) ∈ S ∧ aeval ((x^s.h)⁻¹) (pol ℤ a) = 0 := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro x i hx hi hiz he
      have h84 := last' x i hx hi hiz
      have hspec := List.all_eq_true.mp ht (i-1) (List.mem_range.mpr (by omega))
      have hid := hiz.dvd_of_pow_eq_one _ (hc x hx)
      rw [show i-1+1=i by omega,ite_eq_left hid,List.any_eq_true] at hspec
      obtain ⟨row,hr,hr'⟩ := hspec
      rw [handles,Bool.and_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hr'
      obtain ⟨F⟩ := OrbitFactor.exists_of_algebraic (orbit_param s.hv s.hu hi hiz).2
      obtain ⟨a,ha,hT,hroot⟩ := Pair.identify hl s.hv s.hu hi hiz F
        (List.all_eq_true.mp hok _ hr) hr'.1 hr'.2.1 hr'.2.2
      refine ⟨a,?_,hroot⟩
      by_contra hno
      rw [passes,ite_eq_right hno] at ha
      rw [Bool.and_eq_true,decide_eq_true_eq] at ha
      apply ha.1.2
      rw [← hT]
      apply zero_local_divisor s hx ha.1.1 hiz F
      intro y m hy hm hmz hlt hdm
      have hm84 := last' y m hy hm hmz
      obtain ⟨b,hb,_⟩ := ih (84-m) (by omega) y m hy hm hmz rfl
      rw [hT]
      exact of_decide_eq_true (List.all_eq_true.mp ha.2 (m,b) hb) hlt hdm
  exact search _ α n hα hn hz rfl

theorem zero_endpoint_zero (hl : Listed U V) (s : ZeroSlice U V) (hc : s.Covers E)
    (hok : lib.all (Pair.valid U V) = true) (ht : scope s.h E S lib = true)
    (hα : s.Active α) : aeval ((α^s.h)⁻¹) (product S) = 0 := by
  obtain ⟨n,hn,hz⟩ := order_data (s.hv.trans s.hu) s.hv
    (Nat.mul_pos (by decide) s.hm) s.square hα.1
  obtain ⟨a,hm,hr⟩ := zero_endpoint hl s hc hok ht hα hn hz
  exact product_zero hm hr
end BBP.Prime13.Small.Orbit
end
noncomputable section
namespace BBP.Upper.Endpoint
open BBP.Prime13 BBP.Prime13.Rank BBP.Prime13.Small.Orbit
open BBP.Transform Finset Polynomial
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {U V h m E : ℕ} {ρ : ℝ} {ζ : ℂ} {v : ℕ → ℚ}

theorem zero_log_slice (hl : Small.Listed U V) (hh : 0 < h) (he : 0 < E) (heven : 2 ∣ E)
    (hz : IsPrimitiveRoot ζ (2*E*h)) (hρ : ((ρ:ℂ)⁻¹)^(2*h) = (((U:ℚ)/V:ℚ):ℂ))
    (hw : logs E h ρ ζ v ∈ piAlg) (hw0 : ∃ α, ActiveFibre.hits (((U:ℚ)/V)^E) (2*E*h) (packet (2*E) h v) α) :
    ∃ s : ZeroSlice U V, s.h = h ∧ s.M = E ∧ s.A = packet (2*E) h v := by
  have hbase : 0 < V ∧ V < U ∧ U.Coprime V ∧ PrimitiveRadix ((U:ℚ)/V) := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨by decide,by decide,by decide,small_primitive (by norm_num) (by norm_num)⟩
  let D := ((U:ℚ)/V)^E
  let A := packet (2*E) h v
  have hN : 0 < 2*E*h := by positivity
  have hD : 1 < |D| := (one_lt_pow₀ hbase.2.2.2.1 he.ne').trans_le (le_abs_self _)
  have ht : (ρ:ℂ)^(2*E*h) = (D:ℂ)⁻¹ := by
    unfold D
    rw [Rat.cast_pow,← hρ,← pow_mul,inv_pow,inv_inv,show 2*h*E = 2*E*h by ring]
  have hρ0 := (grid_inside hN hD hz ht).1
  have ha := raw_hasSum hN hD hz ht A
  have hs : Summable (term 1 D (2*E*h) A) := by
    simpa [Function.comp_def] using (ha.map Complex.reCLM Complex.reCLM.continuous).summable
  obtain ⟨w,hs⟩ := hs
  have heq := (Complex.hasSum_ofReal.mpr hs).unique ha
  unfold A at heq
  rw [packet_logs hh he] at heq
  obtain ⟨b,hb,hbw⟩ := hw
  let y := w/Real.pi
  have hy : (y:ℂ) = (ρ:ℂ)⁻¹*b := by
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold y
    rw [Complex.ofReal_div,heq,hbw,← mul_assoc,mul_div_cancel_right₀ _ hp]
  have hyalg : IsAlgebraic ℚ y := RadicalSlice.coe_alg.mp
    (hy.symm ▸ ((rad_alg (by positivity : 0 < 2*h) hρ).mul hb))
  have hS : HasSum (term 1 D (2*E*h) A) (y*Real.pi) := by
    unfold y
    rwa [div_mul_cancel₀ _ Real.pi_ne_zero]
  exact ⟨⟨h,1,E,D,A,y,hbase.1,hbase.2.1,hbase.2.2.1,hbase.2.2.2,hh,
    by simp,he,heven,rfl,by simpa using packet_residue (2*E) h v,
    hyalg,hw0,hS⟩,rfl,rfl,rfl⟩

theorem zero_vanishes {S : List Label} {lib : List Pair} (hl : Small.Listed U V)
    (hh : 0 < h) (he : 0 < E) (heven : 2 ∣ E)
    (hz : IsPrimitiveRoot ζ (2*E*h)) (hρ : ((ρ:ℂ)⁻¹)^(2*h) = (((U:ℚ)/V:ℚ):ℂ))
    (hw : logs E h ρ ζ v ∈ piAlg)
    (hok : lib.all (Pair.valid U V) = true) (ht : scope h E S lib = true)
    (β : ℂ) (hβ : β^(2*E) = ((((U:ℚ)/V)^E:ℚ):ℂ)) :
    aeval β (H (2*E) v) * aeval β (product S) = 0 := by
  by_cases hv : aeval β (H (2*E) v) = 0
  · rw [hv,zero_mul]
  have hb : β ≠ 0 := by
    have hUV : 0 < U ∧ 0 < V := by
      rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    obtain ⟨hU,hV⟩ := hUV
    intro heq
    rw [heq,zero_pow (by positivity),Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,
      Rat.cast_natCast] at hβ
    exact (by positivity : ((U:ℂ)/V)^E ≠ 0) hβ.symm
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_pow_nat_eq β⁻¹ hh
  have hit0 : ActiveFibre.hits (((U:ℚ)/V)^E) (2*E*h) (packet (2*E) h v) α := by
    refine ⟨?_,?_⟩
    · rw [Nat.mul_comm (2*E),pow_mul,hα,inv_pow,hβ]
    rw [packet_eval (by positivity) hh,hα,inv_inv]
    have hne : α ≠ 0 := by
      intro e
      rw [e,zero_pow hh.ne'] at hα
      exact inv_ne_zero hb hα.symm
    exact mul_ne_zero (inv_ne_zero hne) hv
  obtain ⟨s,rfl,rfl,ha⟩ := zero_log_slice hl hh he heven hz hρ hw ⟨α,hit0⟩
  have hit : s.Active α := by
    change ActiveFibre.hits s.D _ s.A α
    rwa [s.hd,ha]
  have eq := zero_endpoint_zero hl s s.covers_base hok ht hit
  rw [hα,inv_inv] at eq
  rw [eq,mul_zero]
end BBP.Upper.Endpoint
end
noncomputable section
namespace BBP.Upper.Endpoint
open BBP.Prime13 BBP.Prime13.Small.Orbit Polynomial Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 8192
variable {U V h m E D : ℕ} {ρ : ℝ} {ζ : ℂ} {v : ℕ → ℚ} {S : List Label} {lib : List Pair}
theorem bounded_zero (hl : Small.Listed U V)
    (hh : 0 < h) (he : 0 < E) (heven : 2 ∣ E) (hd : 0 < D)
    (hd' : D = (S.map (fun w => w.2.length - 1)).sum)
    (hz : IsPrimitiveRoot ζ (2*E*h)) (hρ : ((ρ:ℂ)⁻¹)^(2*h) = (((U:ℚ)/V:ℚ):ℂ))
    (hw : logs E h ρ ζ v ∈ piAlg)
    (hok : lib.all (Pair.valid U V) = true) (ht : scope h E S lib = true) :
    ∃ W : ℚ[X], W.natDegree < D ∧
      H (2*E) v * G S = (X^(2*E)-C (((U:ℚ)/V)^E))*W := by
  have hbase : 0 < V ∧ 0 < U := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hm : 0 < 2*E := by positivity
  have hd0 : ((((U:ℚ)/V)^E:ℚ):ℂ) ≠ 0 := by
    obtain ⟨hv,hu⟩ := hbase
    push_cast
    positivity
  obtain ⟨W,hW⟩ := full_grid_divides hm hd0 (H (2*E) v * G S) (by
    intro β hβ
    rw [_root_.map_mul,G,← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ ℂ).symm]
    exact zero_vanishes hl hh he heven hz hρ hw hok ht β hβ)
  refine ⟨W,?_,hW⟩
  by_cases h0 : W = 0
  · simpa [h0] using hd
  have h1 : (H (2*E) v * G S).natDegree ≤
      (H (2*E) v).natDegree + (G S).natDegree := natDegree_mul_le
  have h2 := degree_G S
  have h3 := degree_H hm v
  rw [hW,natDegree_mul (monic_X_pow_sub_C _ hm.ne').ne_zero h0,natDegree_X_pow_sub_C] at h1
  omega


#print axioms bounded_zero
end BBP.Upper.Endpoint
end
