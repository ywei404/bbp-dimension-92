import ZeroExclude
import LogGridBound

noncomputable section
namespace BBP.Prime13.Small
open BBP.Plane ActiveFibre GenLocal FourierTail
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {ρ A a : ℝ} {U V E g h : ℕ} {b d : ℕ → ℝ}
theorem zero_fourier4 (s : ZeroSlice U V) (h1v : V = 1) (hE : 0 < E) (he : E ∣ s.M) (support : s.Covers E) :
    ∃ g : ℕ, 0 < g ∧ g ∣ 2*E ∧ g.Coprime s.h ∧ s.h < 4*g := by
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
  refine ⟨g,hg,hd,hc,dominant4 hρ hρ1 hh hg hL hl ?_ hb hd' h1 h2 hrow⟩
  rw [← pow_mul,Nat.mul_comm s.h 2,hρE,h1v,Nat.cast_one]
  apply one_div_le_one_div_of_le (by norm_num)
  exact_mod_cast (show 2 ≤ U by omega)

theorem zero_improved (hl : Listed U V) (s : ZeroSlice U V) (hc : s.Covers E) :
    ∃ g : ℕ, 0 < g ∧ g ∣ 2*E ∧ g.Coprime s.h ∧ s.h < smallCost V*g := by
  by_cases h1v : V = 1
  · obtain ⟨L,hL,_,hcL,hm⟩ := least_period s.hv s.hu
      (Nat.mul_pos (by decide : 0 < 2) s.hm) s.square s.A s.h
    have dvd (k : ℕ) (hk : s.Covers k) : L ∣ k := by
      apply hm
      rintro i ⟨_,x,hx,hz⟩
      exact hz.dvd_of_pow_eq_one _ (hk x hx)
    obtain ⟨g,hg,hd,hcop,hlt⟩ := zero_fourier4 s h1v hL (dvd _ s.covers_base) hcL
    rw [smallCost,ite_eq_left h1v]
    exact ⟨g,hg,hd.trans (Nat.mul_dvd_mul_left _ (dvd E hc)),hcop,hlt⟩
  have he : smallCost V = FourierTail.C U V := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | contradiction | decide +kernel
  rw [he]
  exact zero_height_strong s hc
theorem zero_refined_cover (hl : Listed U V) (s : ZeroSlice U V) :
    ∃ e : ℕ, (s.h,e) ∈ refined U V ∧ 0 < e ∧ s.Covers e := by
  obtain ⟨e,hm,hcov⟩ := zero_covered hl s
  have he := (grid_properties hl hm).2.2.1
  obtain ⟨g,_,hd,hcop,hlt⟩ := zero_improved hl s hcov
  have hred : 0 < reduced s.h e := by
    have hn := Nat.mul_div_cancel' (Nat.gcd_dvd_left (2*e) (s.h^16))
    by_contra! hzero
    have hzero' : (2*e) / Nat.gcd (2*e) (s.h^16) = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hzero',mul_zero] at hn
    omega
  have hh := hlt.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hred (coprime_dvd hd hcop)))
  exact ⟨e,List.mem_filter.mpr ⟨hm,decide_eq_true hh⟩,he,hcov⟩


theorem listed {U V : ℕ} (s : ZeroSlice U V) : Listed U V := by
  have hu := s.hu
  have hv := s.hv
  have hp := s.hp.no_square
  have hh := s.hc
  have hl : U < 5 := by_contra fun h => s.small (le_of_not_gt h)
  interval_cases U <;> interval_cases V <;> first | (unfold Listed; decide) | (exfalso; exact (by decide : ¬ Nat.Coprime 4 2) hh) | skip
  exact (hp ⟨2,by norm_num⟩).elim

#print axioms listed
#print axioms zero_refined_cover
end BBP.Prime13.Small
end

noncomputable section
namespace BBP.LogGrid
open BBP.Prime13 BBP.Prime13.Small BBP.Prime13.Small.Orbit
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536

def table (U V : ℕ) := (supports U V).map (fun g => (g.h,g.E))
theorem include_support {U V h E : ℕ} (hl : Listed U V) (hh : (h,E) ∈ refined U V) :
    ∃ D S, (⟨h,E,D,S⟩ : Grid) ∈ supports U V := by
  have ht : (refined U V).all (fun p => (table U V).contains p) = true := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have hmem : (h,E) ∈ table U V := List.contains_iff_mem.mp (List.all_eq_true.mp ht _ hh)
  obtain ⟨⟨u,v,D,S⟩,hm,heq⟩ := List.mem_map.mp hmem
  change (u,v) = (h,E) at heq
  cases heq
  exact ⟨D,S,hm⟩

theorem allowed {U V h E : ℕ} (hl : Listed U V) (hh : (h,E) ∈ refined U V)
    (hz : Z U h ≠ 0) : E = period U := by
  have hs : (refined U V).all (fun p => decide (Z U p.1 ≠ 0 → p.2 = period U)) = true := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hs _ hh) hz

#print axioms include_support
#print axioms allowed
end BBP.LogGrid
end
