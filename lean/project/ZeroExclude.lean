import ZeroOrders

noncomputable section
namespace BBP.Prime13.Rank.Fast.Mark
open BBP.Coordinates BBP.Transform BBP.Plane ActiveFibre GenLocal Polynomial
set_option maxHeartbeats 5300000
set_option maxRecDepth 65536

variable {U V n : ℕ} {β : ℂ} {c : Cert}
private theorem no_six_data :
    ∀ q ∈ Arith.survivors, q.1 = 5 → (q.2.1 = 1 ∨ q.2.1 = 4) →
      6 ∣ q.2.2.1 → 7 ∣ primPart q.2.2.1 q.2.2.2 := by
  have h : (Arith.survivors.all fun q => decide (q.1 = 5 → (q.2.1 = 1 ∨ q.2.1 = 4) →
      6 ∣ q.2.2.1 → 7 ∣ primPart q.2.2.1 q.2.2.2)) = true := by decide +kernel
  exact fun _ hq => of_decide_eq_true (List.all_eq_true.mp h _ hq)

private theorem special_no_seven (hs : Special2 c) : ¬ 7 ∣ c.h := by
  obtain ⟨_,_,_,h⟩ := hs
  simp only [Prod.mk.injEq] at h
  omega

theorem zero_no_six (hs : Special2 c) (s : ZeroSlice c.u c.v) (he : s.h = c.h)
    {m : ℕ} (hm : Present c.u c.v s.h (2*s.M) s.D s.A m) : ¬ 6 ∣ m := by
  classical
  intro h6
  let P := fun k => Present c.u c.v s.h (2*s.M) s.D s.A k
  let W := (Finset.Icc 3 (2*s.M)).filter (fun k => P k ∧ m ∣ k)
  have mem (k) (hk : P k) (hd : m ∣ k) : k ∈ W := by
    have h3 := Nat.le_of_dvd hm.1 h6
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(show 3 ≤ m by omega).trans (Nat.le_of_dvd hk.1 hd),
        Nat.le_of_dvd (Nat.mul_pos (by decide) s.hm) (present_dvd s.hv s.hu s.square hk)⟩,hk,hd⟩
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image W id ⟨m,mem m hm (dvd_refl _)⟩
  obtain ⟨hi,hP,hdiv⟩ := Finset.mem_filter.mp hk
  have peak : Peak c.u c.v s.h (2*s.M) s.D s.A k := by
    refine ⟨(Finset.mem_Icc.mp hi).1,hP,?_⟩
    intro j hj hd
    exact le_antisymm (hmax _ (mem _ hj (hdiv.trans hd))) (Nat.le_of_dvd hj.1 hd)
  obtain ⟨T,_,ha,hprod⟩ := s.survivor_data hs.1.ge {k}
    (fun i hi => (Finset.mem_singleton.mp hi).symm ▸ peak)
  rw [Finset.prod_singleton,he] at hprod
  exact special_no_seven hs ((no_six_data _ (ha k (Finset.mem_singleton_self _))
    hs.1 hs.2.1 (h6.trans hdiv)).trans hprod)

theorem zero_active_cap {r n : ℕ} {A : ℕ → ℚ} {y : ℝ} {α : ℂ}
    (hh : 0 < c.h) (hcop : Nat.Coprime r c.h) (hv : 0 < c.v) (hu : c.v < c.u)
    (hc : c.u.Coprime c.v) (hp : PrimitiveRadix ((c.u:ℚ)/c.v)) (hm : 0 < 2*c.E)
    (hD : 1 < |((c.u:ℚ)/c.v)^c.E|) (hA : OnResidue c.h c.period r A)
    (hy : IsAlgebraic ℚ y) (hy0 : (∃ α, ActiveFibre.hits (((c.u:ℚ)/c.v)^c.E) c.period A α))
    (hs : HasSum (term 1 (((c.u:ℚ)/c.v)^c.E) c.period A) (y*Real.pi))
    (hα : hits (((c.u:ℚ)/c.v)^c.E) c.period A α) (hn : 0 < n)
    (hz : IsPrimitiveRoot (phase c.u c.v c.h α) n) (F : OrbitFactor ((α^c.h)⁻¹)) :
    Cap c n (normAt c n F) ∧ (n=2 → Special2 c →
      (normAt c n F).factorization 3 ≤ c.h.factorization 3) := by
  have he : (((c.u:ℚ)/c.v)^c.E)^2 = ((c.u:ℚ)/c.v)^(2*c.E) := by rw [← pow_mul,Nat.mul_comm]
  have eq : normAt c n F = F.T := by
    unfold normAt
    split
    · next h => subst n; exact (one_norm hv hu hc hp hz F).symm
    · split
      · next h => subst n; exact (two_norm hv hu hc hz F).symm
      · rfl
  rw [eq]
  constructor
  · intro ℓ hℓ hT hfree hmin
    refine local_bound hh hcop hv hu hc hm hD he hA hy hs hα hn hz ℓ ?_ F hℓ hT hmin
    intro x m hx hm' hmz _
    have hem : m ∣ c.E := by
      refine hmz.dvd_of_pow_eq_one _ ?_
      have hU := hv.trans hu
      rw [phase,div_pow,← pow_mul,inv_pow,← pow_mul,Nat.mul_comm c.h,
        hx.1,inv_inv,Rat.cast_pow,
        Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_self (by positivity)]
    exact fun hd => hfree (hd.trans (Nat.mul_dvd_mul_left 2 hem))
  · intro h2 hspec
    subst n
    by_cases hd : 3 ∣ F.T
    · have hev : 2 ∣ c.E := by
        obtain ⟨_,_,_,h⟩ := hspec
        simp only [Prod.mk.injEq] at h
        omega
      let s : ZeroSlice c.u c.v := ⟨c.h,r,c.E,((c.u:ℚ)/c.v)^c.E,A,y,hv,hu,hc,hp,hh,hcop,
        by omega,hev,rfl,hA,hy,hy0,hs⟩
      refine local_bound hh hcop hv hu hc hm hD he hA hy hs hα (by decide) hz 3 ?_ F
        (by decide) hd ?_
      · intro x m hx hm' hmx hdm hd'
        have hsix : 6 ∣ m := by omega
        exact zero_no_six hspec s rfl (m:=m) ⟨hm',x,hx,hmx⟩ hsix
      · rintro ⟨k,hk,hk',hd'⟩
        rw [show k=1 by omega,pow_one,pow_one,hspec.1] at hd'
        rcases hspec.2.1 with h|h <;> rw [h] at hd' <;> norm_num at hd'
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _

end BBP.Prime13.Rank.Fast.Mark
end
noncomputable section
namespace BBP.Prime13.Rank.Fast.Mark
open BBP.Coordinates BBP.Transform BBP.Analytic BBP.Plane ActiveFibre
set_option maxHeartbeats 3300000
set_option maxRecDepth 16384
variable {c : Cert} {p : Params} {r : ℕ} {A : ℕ → ℚ} {y ρ : ℝ} {z : ℂ}

theorem zero_active_marker (hpc : (p,c) ∈ parameters.zip catalogue) (hE : 2 < c.E)
    (hh : 0 < c.h) (hcop : Nat.Coprime r c.h) (hv : 0 < c.v)
    (hu : c.v < c.u) (hc : c.u.Coprime c.v) (hp : PrimitiveRadix ((c.u:ℚ)/c.v))
    (_h5 : 5 ≤ c.u) (hA : OnResidue c.h c.period r A)
    (hy : IsAlgebraic ℚ y) (hy0 : (∃ α, ActiveFibre.hits (((c.u:ℚ)/c.v)^c.E) c.period A α))
    (hs : HasSum (term 1 (((c.u:ℚ)/c.v)^c.E) c.period A) (y*Real.pi))
    (hr : 0 < ρ) (he : ρ^(2*c.h) = (c.v:ℝ)/c.u) (hz : IsPrimitiveRoot z c.period)
    (i : ℕ) (_hi : i < c.period) (hw : rawWeight c.period A ((ρ:ℂ)*z^i) ≠ 0) :
    marker c p (((z^i)^c.h)⁻¹) = 2*((2*c.E:ℕ):ℂ) := by
  have hD : 1 < |((c.u:ℚ)/c.v)^c.E| :=
    (one_lt_pow₀ hp.1 (by omega : c.E ≠ 0)).trans_le (le_abs_self _)
  refine marker_of_caps (correct hpc hE) ?_ hE hh hv hu hr he hz i hw
  intro α hα n hn hzn F
  exact zero_active_cap hh hcop hv hu hc hp (by omega) hD hA hy hy0 hs hα hn hzn F

theorem zero_active_omega (hpc : (p,c) ∈ parameters.zip catalogue) (hE : 2 < c.E)
    (hh : 0 < c.h) (hcop : Nat.Coprime r c.h) (hv : 0 < c.v)
    (hu : c.v < c.u) (hc : c.u.Coprime c.v) (hp : PrimitiveRadix ((c.u:ℚ)/c.v))
    (h5 : 5 ≤ c.u) (hA : OnResidue c.h c.period r A)
    (hy : IsAlgebraic ℚ y) (hy0 : (∃ α, ActiveFibre.hits (((c.u:ℚ)/c.v)^c.E) c.period A α))
    (hs : HasSum (term 1 (((c.u:ℚ)/c.v)^c.E) c.period A) (y*Real.pi))
    (hr : 0 < ρ) (he : ρ^(2*c.h) = (c.v:ℝ)/c.u) (hz : IsPrimitiveRoot z c.period) :
    ∃ Ω : Finset ℂ, Ω.card = c.d ∧
      (∀ a < c.d, ∀ j < 2*c.E, kernel Ω a j = moment c p (cls c a j)) ∧
      ∀ i < c.period, rawWeight c.period A ((ρ:ℂ)*z^i) ≠ 0 → ((z^i)^c.h)⁻¹ ∈ Ω := by
  obtain ⟨Ω,hcard,heq,hsup⟩ := exists_omega hpc hh hz
  exact ⟨Ω,hcard,heq,fun i hi hw => hsup i
    (zero_active_marker hpc hE hh hcop hv hu hc hp h5 hA hy hy0 hs hr he hz i hi hw)⟩

end BBP.Prime13.Rank.Fast.Mark
end
noncomputable section
namespace BBP.Prime13.Rank
open BBP.Coordinates BBP.Transform BBP.Analytic RealSupport Enclose Finset Fast
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

def zero_Support (c : Cert) (p : Params) : Prop :=
  ∀ {ρ : ℝ} {z : ℂ} {r : ℕ} {A : ℕ → ℚ} {w : ℝ}, 0 < ρ →
    ρ^(2*c.h) = (c.v:ℝ)/c.u → IsPrimitiveRoot z c.period →
    r.Coprime c.h → OnResidue c.h c.period r A → IsAlgebraic ℚ w → (∃ α, ActiveFibre.hits (((c.u:ℚ)/c.v)^c.E) c.period A α) →
    HasSum (term 1 (((c.u:ℚ)/c.v)^c.E) c.period A) (w*Real.pi) →
    ∃ Ω : Finset ℂ, Ω.card = c.d ∧
      (∀ a < c.d, ∀ j < 2*c.E, kernel Ω a j =
        (((p.z (cls c a j) : ℝ) *
          (if (cls c a j)%2 = 0 then (1:ℝ) else Real.sqrt c.D) : ℝ):ℂ)) ∧
      ∀ i < c.period, rawWeight c.period A (ρ*z^i) ≠ 0 → ((z^i)^c.h)⁻¹ ∈ Ω

variable {c : Cert} {p : Params}

theorem zero_rank_grid (hc : c ∈ catalogue) (hr : Realized c p)
    (hsign : SignLift c) (hsupport : zero_Support c p) :
    zero_GridZero c.u c.v c.h c.E := by
  intro r A w hcop hA hw hs
  intro hw0
  let D := ((c.u:ℚ)/c.v)^c.E
  have hv := hr.valid.vpos
  have hu := hr.valid.lt
  have hu0 := hv.trans hu
  have hh := hr.valid.hpos
  have hh' : 0 < 2*c.h := Nat.mul_pos (by decide) hh
  have hn : 0 < 2*c.E*c.h := hr.pos
  have hm : 0 < 2*c.E := by by_contra! h; rw [show 2*c.E = 0 by omega,zero_mul] at hn; omega
  have he : 0 < c.E := by omega
  let ρ := ((c.v:ℝ)/c.u)^(((2*c.h:ℕ):ℝ)⁻¹)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have heq : ρ^(2*c.h) = (c.v:ℝ)/c.u := by
    unfold ρ
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (c.v:ℝ)/c.u),
      inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hρ1 : ρ < 1 := by
    apply (pow_lt_one_iff_of_nonneg hρ.le hh'.ne').mp
    rw [heq,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hu
  have hρC : (ρ:ℂ)^(2*c.h) = (c.v:ℂ)/c.u := by
    rw [← Complex.ofReal_pow,heq,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have hrat : ∃ q : ℚ, ((ρ:ℂ)⁻¹^c.h)^2 = q := by
    refine ⟨(c.u:ℚ)/c.v,?_⟩
    rw [← pow_mul,Nat.mul_comm c.h 2,inv_pow,hρC,inv_div,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have hD : 1 < |D| := by
    have h : 1 < (c.u:ℚ)/c.v := by rw [lt_div_iff₀ (by positivity),one_mul]; exact_mod_cast hu
    unfold D
    rw [abs_of_pos (by positivity)]
    exact one_lt_pow₀ h he.ne'
  have ht : (ρ:ℂ)^c.period = (D:ℂ)⁻¹ := by
    unfold D
    rw [show c.period = 2*c.h*c.E by unfold Cert.period; ring,pow_mul,hρC,Rat.cast_pow,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,← inv_pow,inv_div]
  let z := Complex.exp (2*Real.pi*Complex.I / c.period)
  have hz : IsPrimitiveRoot z c.period := Complex.isPrimitiveRoot_exp _ hn.ne'
  obtain ⟨γ,hg⟩ := normalize_residue hh hm hcop hz
  obtain ⟨Ω,hcard,hker,hsup⟩ := hsupport hρ heq hz hcop hA hw hw0 hs
  let X := amp c.period c.h A ρ z γ
  let F (i j : ℕ) := (Q:ℂ) * ((c.sg i:ℂ)^j * real_pair ρ c.period (residue c i j))
  let Z (i a : ℕ) := ((∑ j ∈ range (2*c.E), actual c p ρ i a j : ℝ):ℂ)
  let Wt (i : ℕ) := γ (rawWeight c.period A (ρ*z^i)) * z^i / (c.period:ℂ)
  have prof := profile hh hm hz hA γ hg ρ
  have hX : ∀ j < 2*c.E, X j = 0 := by
    refine rank_for_support (I := range c.period) (w := Wt) (t := fun i => ((z^i)^c.h)⁻¹)
      (Z := Z) (F := F) hcard ?_ ?_ ?_ ?_
      (fun _ hx => real_rank hc hr hρ hρ1 heq hx)
    · intro i hi hwt
      apply hsup i (mem_range.mp hi)
      intro h
      exact hwt (by simp [Wt,h])
    · exact fun _ hj => recover hh hm hz γ ρ A prof hj
    · intro i hi
      obtain ⟨σ,hu',ha⟩ := hsign hρ heq hz hi
      have eq := transported_row hh hm (even_two_mul _) hz hρ hρ1 hD ht hw hs
        γ hg hA hrat σ hu' (sg_complex hc hi) ha (fun j hj => (hr.good i hi j hj).1)
      simp only [F,mul_assoc (Q:ℂ),← mul_sum]
      exact (congrArg (fun v : ℂ => (Q:ℂ)*v) eq).trans (mul_zero _)
    · intro i hi a ha
      unfold Z
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [hker a ha j (mem_range.mp hj)]
      simp only [F,actual,real_pair,Int.cast_mul,Complex.ofReal_mul,Complex.ofReal_intCast,
        Complex.ofReal_natCast,factor_eq hc hi]
      ring
  have hzero (i : ℕ) : γ (rawWeight c.period A (ρ*z^i)) = 0 := by
    rw [Cert.period,prof]
    exact sum_eq_zero fun j hj => mul_eq_zero_of_left (hX j (mem_range.mp hj)) _
  obtain ⟨x,hx,hwx⟩ := hw0
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp
    ((circle_mem hn (by positivity : (ρ:ℂ) ≠ 0) hz x).mpr (hx.trans ht.symm))
  exact hwx (γ.injective ((hzero i.val).trans (map_zero γ).symm))

#print axioms zero_rank_grid
end BBP.Prime13.Rank
end
noncomputable section
namespace BBP.Prime13
open BBP.Transform BBP.Plane
set_option maxHeartbeats 8500000
set_option maxRecDepth 65536

namespace Rank
theorem zero_higher_zero {c : Cert} (hm : c ∈ higher)
    (h5 : 5 ≤ c.u) (hc : c.u.Coprime c.v)
    (hp : PrimitiveRadix ((c.u:ℚ)/c.v)) : zero_GridZero c.u c.v c.h c.E := by
  have hmem : c ∈ catalogue := (List.mem_filter.mp hm).1
  have he := higher_period c hm
  obtain ⟨p,hpc,hr⟩ := Fast.Joint.verified c hmem
  refine zero_rank_grid hmem hr ?_ ?_
  · intro ρ z i hρ hρE hz hi
    exact sign_lift hmem he hρ hρE hz hi
  · intro ρ z r A w hρ hρE hz hr' hA hw hw0 hs
    exact Fast.Mark.zero_active_omega hpc he hr.valid.hpos hr' hr.valid.vpos hr.valid.lt
      hc hp h5 hA hw hw0 hs hρ hρE hz

#print axioms higher_period
#print axioms zero_higher_zero
end Rank


theorem ZeroSlice.small {U V : ℕ} (s : ZeroSlice U V) (h5 : 5 ≤ U) : False := by
  have hc := s.hc
  have hp := s.hp
  obtain ⟨c,hm,h1,h2,h3,hcov⟩ := s.higher_witness h5
  have hg := Rank.zero_higher_zero hm (by rw [h1];exact h5)
    (by rw [h1,h2];exact hc) (by rw [h1,h2];exact hp)
  rw [h1,h2,h3] at hg
  exact s.grid_witness (Rank.grid_positive (List.mem_filter.mp hm).1) hcov hg


#print axioms ZeroSlice.small
end BBP.Prime13
end
