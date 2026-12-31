import ZeroLarge

noncomputable section
namespace BBP.Prime13.Three
open BBP.Coordinates BBP.Transform RealSupport RealColumns
open scoped ComplexConjugate
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

theorem zero_general_vanish {h r : ℕ} {a b c d : ℝ} {z s w : ℂ} {u : ℚ} {ρ : ℝ}
    (hh : 2 ≤ h) (h3 : h ≠ 3) (hr : r.Coprime h) (hz : IsPrimitiveRoot z (4*h))
    (hρ : 0 < ρ) (ho : ρ < 1) (hs : s^2 = u) (hw : conj w = -w)
    (fixed : ∀ σ : RadAut, σ (a:ℂ) = a ∧ σ (c:ℂ) = c)
    (signed : ∀ σ : RadAut, ∀ e : ℝ, σ s = e*s →
      σ (b:ℂ) = ↑(e*b) ∧ σ (d:ℂ) = ↑(e*d))
    (flip : ∃ σ : RadAut, σ z = z ∧ σ s = -s)
    (rel : ∀ σ : RadAut,
      σ a*logColumn (4*h) z (σ (z^r)) ρ + σ b*logColumn (4*h) z (σ (z^(r+h))) ρ +
      σ c*logColumn (4*h) z (σ (z^(r+2*h))) ρ + σ d*logColumn (4*h) z (σ (z^(r+3*h))) ρ =
      -(σ w * (Real.pi * Complex.I))) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hn : 0 < 4*h := by omega
  have hz' : conj z = z⁻¹ := by
    have h : ‖z‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) hn.ne').mp
      rw [← norm_pow,hz.pow_eq_one,norm_one]
    exact (Complex.inv_eq_conj h).symm
  have hhalf : z^(2*h) = -1 :=
    half_negative (by omega : 0 < 2*h) (by rwa [show 2*(2*h) = 4*h by ring])
  let C := symcol (4*h) z ρ
  have line (σ : RadAut) (e : ℝ) (he : σ s = e*s) :
      ((a:ℂ)*C (σ (z^r)) + (c:ℂ)*C (-(σ (z^r)))) +
      e*((b:ℂ)*C (σ (z^(r+h))) + (d:ℂ)*C (-(σ (z^(r+h))))) = 0 := by
    let τ : RadAut := Complex.conjAe.restrictScalars ℚ
    have g := rel σ
    have g' := rel (τ.trans σ)
    have t0 (x : ℂ) : (τ.trans σ) x = σ (conj x) := rfl
    obtain ⟨ha,hc⟩ := fixed σ
    obtain ⟨hb,hd⟩ := signed σ e he
    have hc' : z^(r+2*h) = -(z^r) := by rw [pow_add,hhalf,mul_neg_one]
    have hd' : z^(r+3*h) = -(z^(r+h)) := by
      rw [show r+3*h = (r+h)+2*h by omega,pow_add,hhalf,mul_neg_one]
    have ct (m : ℕ) : conj (z^m) = (z^m)⁻¹ := by rw [_root_.map_pow,hz',inv_pow]
    simp only [t0,Complex.conj_ofReal,hw,hc',hd',_root_.map_neg,ct,map_inv₀,
      ha,hb,hc,hd,Complex.ofReal_mul] at g g'
    unfold C symcol
    simp only [inv_neg]
    linear_combination g + g'
  obtain ⟨δ,hδz,hδs⟩ := flip
  have split (σ : RadAut) :
      ((a:ℂ)*C (σ (z^r)) + (c:ℂ)*C (-(σ (z^r)))) = 0 ∧
      ((b:ℂ)*C (σ (z^(r+h))) + (d:ℂ)*C (-(σ (z^(r+h))))) = 0 := by
    obtain ⟨γ,hγz,hγs⟩ : ∃ γ : RadAut, γ z = σ z ∧ γ s = s := by
      have e : (σ s)^2 = s^2 := by rw [← _root_.map_pow,hs,map_ratCast]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
      · exact ⟨σ,rfl,e⟩
      refine ⟨δ.trans σ,?_,?_⟩
      · change σ (δ z) = _
        rw [hδz]
      change σ (δ s) = _
      rw [hδs,_root_.map_neg,e,neg_neg]
    have p := line γ 1 (by simp [hγs])
    have m := line (δ.trans γ) (-1) (by
      change γ (δ s) = _
      rw [hδs,_root_.map_neg,hγs]
      simp)
    have hneg : (δ.trans γ) z = σ z := by change γ (δ z) = _;rw [hδz,hγz]
    simp only [_root_.map_pow,hγz,hneg,Complex.ofReal_one,Complex.ofReal_neg] at p m ⊢
    constructor
    · linear_combination (p+m)/2
    · linear_combination (p-m)/2
  have he : (z^(r+h))^4 = (z^r)^4 := by
    rw [pow_add,mul_pow,← pow_mul z h,Nat.mul_comm h,hz.pow_eq_one,mul_one]
  obtain ⟨ha,hc⟩ := symcol_null hh h3 hr hz hρ ho (q := z^r) (a := a) (b := c) rfl
    (fun σ => (split σ).1)
  obtain ⟨hb,hd⟩ := symcol_null hh h3 hr hz hρ ho (a := b) (b := d) he
    (fun σ => (split σ).2)
  exact ⟨ha,hb,hc,hd⟩
end BBP.Prime13.Three
end
noncomputable section
namespace BBP.Prime13
open BBP.Coordinates BBP.Transform RealSupport RealColumns
open scoped ComplexConjugate
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

namespace Three

theorem zero_grid {U V : ℕ} (hv : 0 < V) (hu : V < U)
    (hoU : ¬ 2 ∣ U) (hoV : ¬ 2 ∣ V)
    (h₁ : ¬ ∃ x : ℚ, x^2 = (U:ℚ)/V)
    (h₂ : ¬ ∃ x : ℚ, x^2 = (U:ℚ)/V*3) :
    zero_GridZero U V 3 2 := by
  intro r A w hcop hA hw hs
  let D := ((U:ℚ)/V)^2
  have hu0 := hv.trans hu
  have hp : 0 < (3:ℕ) := by decide
  have hN : 0 < (12:ℕ) := by decide
  have hh : Odd 3 := by decide
  have hr : r%3 = 1 ∨ r%3 = 2 := by
    have hn : ¬3 ∣ r := by
      intro hd
      have := Nat.dvd_gcd hd (dvd_refl 3)
      rw [hcop.gcd_eq_one] at this
      omega
    omega
  let z := Complex.exp (2*Real.pi*Complex.I/12)
  have hz : IsPrimitiveRoot z 12 := by
    simpa [z] using Complex.isPrimitiveRoot_exp 12 (by decide)
  let ρ := ((V:ℝ)/U)^(((6:ℕ):ℝ)⁻¹)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ0 : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρE : ρ^6 = (V:ℝ)/U := by
    unfold ρ
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (V:ℝ)/U),
      inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hρ1 : ρ < 1 := by
    apply (pow_lt_one_iff_of_nonneg hρ.le (by decide : (6:ℕ) ≠ 0)).mp
    rw [hρE,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hu
  have hρC : (ρ:ℂ)^6 = (V:ℂ)/U := by
    rw [← Complex.ofReal_pow,hρE,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have hc : ((ρ:ℂ)⁻¹^3)^2 = (((U:ℚ)/V:ℚ):ℂ) := by
    rw [← pow_mul,inv_pow,hρC,inv_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have hD : 1 < |D| := by
    have h : 1 < (U:ℚ)/V := by rw [lt_div_iff₀ (by positivity),one_mul]; exact_mod_cast hu
    unfold D
    rw [abs_of_pos (by positivity)]
    exact one_lt_pow₀ h (by decide)
  have ht : (ρ:ℂ)^12 = (D:ℂ)⁻¹ := by
    unfold D
    rw [show 12 = 6*2 by decide,pow_mul,hρC,Rat.cast_pow,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_natCast,← inv_pow,inv_div]
  obtain ⟨v,δ,hδ,hl,hk,rest⟩ := positive_place hv hu hh hoU hoV hρ
    (by rw [← pow_mul,hρC])
  have hδN : δ^12 = (D:ℂ)⁻¹ := by
    rw [← ht,show 12 = 3*4 by decide,pow_mul δ 3,pow_mul (ρ:ℂ) 3,hδ]
  obtain ⟨a,b,c,d,col⟩ := profile_exists hp (show OnResidue 3 12 r A from hA) hc
  let a' : ℝ := a
  let b' : ℝ := b*ρ⁻¹^3
  let c' : ℝ := c
  let d' : ℝ := d*ρ⁻¹^3
  have cols (x y : ℂ) (hx : x ≠ 0) (hxy : x⁻¹^3 = (ρ:ℂ)⁻¹^3*y) (hy : y^4 = 1) :
      x^(r%3) * rawWeight 12 A x = profile a' b' c' d' y := by
    simpa [a',b',c',d'] using col x y hx hxy hy
  have eq := local_eq hN hh rfl (by decide) hD hw hs cols hδ hδN
    (fun x hx _ => rest x (by rw [← pow_mul,← pow_mul,show 3*2*2 = 12 by decide,
      hx,← ht,show 12 = 6*2 by decide,pow_mul,hρC]))
  have tr : Row z ρ (r%3) a' b' c' d' ((ρ:ℂ)^(r%3) * ((w:ℂ)/Complex.I)) :=
    transport hN (dvd_refl 12) hD ht hz hρ hw hs (fun _ hx _ => hx.trans ht.symm)
      (expand_profile hp hρ hz cols)
  have sign (σ : RadAut) (e : ℝ) (he : σ ((↑(ρ⁻¹^3:ℝ)):ℂ) = (e:ℂ)*↑(ρ⁻¹^3:ℝ))
      (q : ℚ) : σ (↑((q:ℝ)*ρ⁻¹^3):ℂ) = ↑(e*((q:ℝ)*ρ⁻¹^3)) := by
    rw [Complex.ofReal_mul,_root_.map_mul,he,Complex.ofReal_mul,Complex.ofReal_mul]
    simp only [Complex.ofReal_ratCast,map_ratCast]
    ring
  obtain ⟨ha,hb,hc',hd⟩ := amplitudes (s := ρ⁻¹^3) (u := (U:ℚ)/V)
    hz hρ hρ1 hr (by simp) tr (by simpa using hc) h₁ h₂
    (fun σ => by simp [a',c']) (fun σ e he => ⟨sign σ e he b,sign σ e he d⟩) hl hk eq
  rintro ⟨x,hx,hwx⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp
    ((circle_mem hN hρ0 hz x).mpr (hx.trans ht.symm))
  have h0 := expand_profile hp hρ hz cols i.val
  rw [ha,hb,hc',hd] at h0
  exact mul_ne_zero (pow_ne_zero _ hρ0) hwx (by simpa using h0)
#print axioms zero_grid
end Three

theorem zero_case_three : zero_GridZero 5 1 3 2 ∧ zero_GridZero 7 5 3 2 :=
  ⟨Three.zero_grid (by decide) (by decide) (by decide) (by decide)
      (Three.nonsq 2 (by decide +kernel) (by decide +kernel)) (Three.nonsq 3 (by decide +kernel) (by decide +kernel)),
    Three.zero_grid (by decide) (by decide) (by decide) (by decide)
      (Three.nonsq 2 (by decide +kernel) (by decide +kernel)) (Three.nonsq 4 (by decide +kernel) (by decide +kernel))⟩

#print axioms zero_case_three
end BBP.Prime13
end
noncomputable section
namespace BBP.Prime13
open BBP.Coordinates BBP.Transform RealSupport RealColumns
open scoped ComplexConjugate
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

set_option maxHeartbeats 3400000
theorem zero_case_five : zero_GridZero 5 1 15 2 := by
  intro r A w hcop hA hw hs
  intro hw0
  let ρ := (1/5:ℝ)^(((30:ℕ):ℝ)⁻¹)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρE : ρ^30 = (1:ℝ)/5 := by
    unfold ρ
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/5),
      inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hρ1 : ρ < 1 := by
    apply (pow_lt_one_iff_of_nonneg hρ.le (by decide : (30:ℕ) ≠ 0)).mp
    rw [hρE]
    norm_num
  have hρC : (ρ:ℂ)^30 = 1/5 := by
    rw [← Complex.ofReal_pow,hρE]
    norm_num
  let D : ℚ := (((5:ℕ):ℚ)/(1:ℕ))^2
  have hD : 1 < |D| := by norm_num [D]
  have ht : (ρ:ℂ)^60 = (D:ℂ)⁻¹ := by
    rw [show 60 = 30*2 by decide,pow_mul,hρC]
    norm_num [D]
  have hrat : ((ρ:ℂ)^15)^2 = ((1/5:ℚ):ℂ) := by
    rw [← pow_mul,hρC]
    norm_num
  obtain ⟨g,L,b,d,hg,hd,_,hL,hl,hb,hd',h1,h2,hrow⟩ :=
    frequency_zero_row (by decide : 0 < 15) (by decide : 0 < 4) (show Even 4 from ⟨2,rfl⟩) hcop
      (by decide : 0 < 60) (dvd_refl 60) hD ht hρ hρ1 ⟨_,hrat⟩ hA hw hw0 hs
      (fun _ hx _ => hx.trans ht.symm)
  have eq : (ρ^15)^2 = 1/5 := by rw [← pow_mul,hρE]
  have hlt := FourierTail.Five.dominant hρ hρ1 (by decide : 0 < 15) hg hL hl eq
    hb hd' h1 h2 hrow
  have := Nat.le_of_dvd (by decide : 0 < 4) hd
  omega

#print axioms zero_case_five
namespace Three

theorem zero_general_grid {U V h : ℕ} (hv : 0 < V) (hu : V < U)
    (hp : PrimitiveRadix ((U:ℚ)/V)) (hh : 2 ≤ h) (h3 : h ≠ 3)
    (hn : NoConductor U V h) : zero_GridZero U V h 2 := by
  intro r A w hcop hA hw hs
  let D := ((U:ℚ)/V)^2
  have hu0 := hv.trans hu
  have hp' : 0 < h := by omega
  have hN : 0 < 4*h := by omega
  have hr : (r%h).Coprime h := by
    change Nat.gcd (r%h) h = 1
    have hr' : Nat.gcd (r%h) h ∣ r := by
      conv_rhs => rw [← Nat.mod_add_div r h]
      exact dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
    have eq := Nat.dvd_gcd hr' (Nat.gcd_dvd_right (r%h) h)
    rwa [hcop.gcd_eq_one,Nat.dvd_one] at eq
  let z := Complex.exp (2*Real.pi*Complex.I/↑(4*h:ℕ))
  have hz : IsPrimitiveRoot z (4*h) := Complex.isPrimitiveRoot_exp _ hN.ne'
  let ρ := ((V:ℝ)/U)^(((2*h:ℕ):ℝ)⁻¹)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ0 : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρE : ρ^(2*h) = (V:ℝ)/U := by
    unfold ρ
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (V:ℝ)/U),
      inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hρ1 : ρ < 1 := by
    apply (pow_lt_one_iff_of_nonneg hρ.le (by omega : 2*h ≠ 0)).mp
    rw [hρE,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hu
  have hρC : (ρ:ℂ)^(2*h) = (V:ℂ)/U := by
    rw [← Complex.ofReal_pow,hρE,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have hc : ((ρ:ℂ)⁻¹^h)^2 = (((U:ℚ)/V:ℚ):ℂ) := by
    rw [← pow_mul,Nat.mul_comm h 2,inv_pow,hρC,inv_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have hD : 1 < |D| := by
    unfold D
    rw [abs_of_pos (by positivity)]
    exact one_lt_pow₀ hp.1 (by decide)
  have ht : (ρ:ℂ)^(4*h) = (D:ℂ)⁻¹ := by
    unfold D
    rw [show 4*h = 2*h*2 by ring,pow_mul,hρC,Rat.cast_pow,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_natCast,← inv_pow,inv_div]
  obtain ⟨a,b,c,d,col⟩ := profile_exists hp' (show OnResidue h (4*h) r A from hA) hc
  let a' : ℝ := a
  let b' : ℝ := b*ρ⁻¹^h
  let c' : ℝ := c
  let d' : ℝ := d*ρ⁻¹^h
  have cols (x y : ℂ) (hx : x ≠ 0) (hxy : x⁻¹^h = (ρ:ℂ)⁻¹^h*y) (hy : y^4 = 1) :
      x^(r%h) * rawWeight (4*h) A x = profile a' b' c' d' y := by
    simpa [a',b',c',d'] using col x y hx hxy hy
  have tr := general_transport hN hp' (dvd_refl (4*h)) hD ht hz hρ hw hs
    (fun _ hx _ => hx.trans ht.symm) (expand_profile hp' hρ hz cols)
  have sign (σ : RadAut) (e : ℝ) (he : σ ((ρ:ℂ)⁻¹^h) = (e:ℂ)*((ρ:ℂ)⁻¹^h))
      (q : ℚ) : σ (↑((q:ℝ)*ρ⁻¹^h):ℂ) = ↑(e*((q:ℝ)*ρ⁻¹^h)) := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,_root_.map_mul,he]
    simp only [Complex.ofReal_ratCast,map_ratCast,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_inv]
    ring
  have fl := flip hp' hv hu (PrimitiveRadix.nonsquare_product hv hp) hz hc hn
  have eq := zero_general_vanish hh h3 hr hz hρ hρ1 hc
    (a := a') (b := b') (c := c') (d := d')
    (w := (ρ:ℂ)^(r%h) * ((w:ℂ)/Complex.I)) (by simp)
    (fun σ => by simp [a',c']) (fun σ e he => ⟨sign σ e he b,sign σ e he d⟩) fl tr
  obtain ⟨ha,hb,hc',hd⟩ := eq
  rintro ⟨x,hx,hwx⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp
    ((circle_mem hN hρ0 hz x).mpr (hx.trans ht.symm))
  have h0 := expand_profile hp' hρ hz cols i.val
  rw [ha,hb,hc',hd] at h0
  exact mul_ne_zero (pow_ne_zero _ hρ0) hwx (by simpa using h0)
end Three

theorem zero_order_two_nonsplit {U V h : ℕ} (hv : 0 < V) (hu : V < U)
    (hp : PrimitiveRadix ((U:ℚ)/V)) (hm : (U,V,h) ∈ FourierTail.OrderTwo.candidates)
    (hex : ¬(U=5 ∧ V=1 ∧ h=15)) : zero_GridZero U V h 2 := by
  obtain ⟨hh,hc,hn⟩ := Three.certified hm hex
  by_cases h3 : h = 3
  · subst h
    rcases hc.resolve_left (not_not.mpr rfl) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact zero_case_three.1
    · exact zero_case_three.2
    · exact Three.zero_grid hv hu (by decide) (by decide)
        (Three.nonsq 3 (by decide +kernel) (by decide +kernel))
        (Three.nonsq 5 (by decide +kernel) (by decide +kernel))
  exact Three.zero_general_grid hv hu hp hh h3 hn

theorem zero_order_two_all {U V h : ℕ} (hv : 0 < V) (hu : V < U)
    (hp : PrimitiveRadix ((U:ℚ)/V)) (hm : (U,V,h) ∈ FourierTail.OrderTwo.candidates) :
    zero_GridZero U V h 2 := by
  by_cases he : U=5 ∧ V=1 ∧ h=15
  · obtain ⟨rfl,rfl,rfl⟩ := he
    exact zero_case_five
  exact zero_order_two_nonsplit hv hu hp hm he

#print axioms zero_order_two_all
#print axioms Three.zero_general_grid
#print axioms zero_order_two_nonsplit
end BBP.Prime13
end
noncomputable section
namespace BBP.Prime13
open BBP.Transform BBP.Plane ActiveFibre GenLocal
set_option maxHeartbeats 4500000
set_option maxRecDepth 65536
variable {U V : ℕ}

namespace ZeroSlice
variable (s : ZeroSlice U V)

theorem survivor_data (h5 : 5 ≤ U) (S : Finset ℕ)
    (hS : ∀ n ∈ S, Peak U V s.h (2*s.M) s.D s.A n) :
    ∃ T : ℕ → ℕ, (∀ n ∈ S, PeakTest U V n (T n)) ∧
      (∀ n ∈ S, (U,V,n,T n) ∈ Arith.survivors) ∧
      (∏ n ∈ S, primPart n (T n)) ∣ s.h := by
  obtain ⟨f,hf⟩ := peak_choices s.hv s.hu S hS
  have hi (i) (hi : i ∈ S) (ε m) (hx : s.Active ε) (hm : 0 < m)
      (hz : IsPrimitiveRoot (phase U V s.h ε) m) (hd : i ∣ m) : m = i :=
    (hS i hi).2.2 _ ⟨hm,ε,hx,hz⟩ hd
  have test (i) (hmem : i ∈ S) : PeakTest U V i (f i).2.T := by
    have ha := (hf i hmem).1
    have hz := (hf i hmem).2
    have hn := (hS i hmem).1
    exact peak_test s.hu s.hv s.hc s.hp h5 hn hz (f i).2
      (s.primitive_cost h5 hn ha hz (hi i hmem) (f i).2)
  refine ⟨fun i => (f i).2.T,test,?_,?_⟩
  · intro i hmem
    exact Arith.survives (U := U) (V := V) (hf i hmem).2 (f i).2
      (Arith.raw_mem (test i hmem) h5 s.below_512 s.hv s.hu s.hc s.hp)
  · exact maximal_product s.hh s.hcop s.hv s.hu s.hc (Nat.mul_pos (by decide) s.hm)
      s.base_gt s.square s.hA s.hy s.hs S id (fun i => (f i).1) (fun i => (f i).2)
      (fun i hi => (hf i hi).1) (fun i hi => le_trans (by decide : 2 ≤ 3) (hS i hi).1)
      (fun i hi => (hf i hi).2) hi (fun _ _ _ _ h _ => h)

theorem higher_witness (h5 : 5 ≤ U) :
    ∃ c ∈ Rank.higher, c.u = U ∧ c.v = V ∧ c.h = s.h ∧ s.Covers c.E := by
  obtain ⟨_,_,n,hn,_,hl,ht,a,ha,hz⟩ := s.bounds h5
  by_cases he : n = 2
  · subst n
    exact (s.grid_witness (by decide : 0 < 2) (s.covers_two hl)
      (zero_order_two_all s.hv s.hu s.hp (s.order_two_list h5 hl ht))).elim
  obtain ⟨S,hS,_⟩ := peaks_cover s.hv s.hu (Nat.mul_pos (by decide) s.hm) s.square s.A s.h
  have hnS : n ∈ S := by
    refine (hS n).mpr ⟨by omega,⟨by omega,a,ha,hz⟩,?_⟩
    rintro m ⟨hm,ε,hx,hz'⟩ hd
    exact s.max_div hl ε m hx hm hz' hd
  obtain ⟨T,hT,hA,hprod⟩ := s.survivor_data h5 S (fun i hi => (hS i).mp hi)
  have hm : joinOrders S ∣ s.M := by
    apply Finset.lcm_dvd
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact s.heven
    obtain ⟨_,x,hx,hz'⟩ := ((hS i).mp hi).2.1
    exact hz'.dvd_of_pow_eq_one _ (s.covers_base x hx)
  have cov := s.covers_join S hS
  obtain ⟨c,hc,hu,hv,hh,hE⟩ := Rank.covers_higher ⟨n,hnS⟩ rfl hT hA hprod s.hh
    (s.fourier (Nat.pos_of_dvd_of_pos hm s.hm) hm cov)
  have hne : c.E ≠ 2 := by
    intro h
    have hd : n ∣ joinOrders S := Finset.dvd_lcm (f:=id) (Finset.mem_insert_of_mem hnS)
    rw [h] at hE
    have := Nat.le_of_dvd (by decide : 0 < 2) (hd.trans hE)
    omega
  refine ⟨c,List.mem_filter.mpr ⟨hc,by simpa using hne⟩,hu,hv,hh,?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := hE
  rw [hk,pow_mul,cov x hx,one_pow]

#print axioms survivor_data
#print axioms higher_witness
end ZeroSlice

end BBP.Prime13
end
