import BBP1415

/-! # Active fibres of a logarithmic zero
Strengthen the two-column and four-column obstructions by keeping all
the vanishing amplitudes. A nonzero input is detected on the active
support, even when its value at one vanishes.
-/
noncomputable section
namespace BBP.Prime13
open BBP.Coordinates BBP.Transform RealSupport BBP.Analytic ActiveFibre
open scoped ComplexConjugate
set_option maxHeartbeats 3200000
set_option maxRecDepth 12288

namespace RealColumns
theorem zero_amplitudes {a b c : ℚ} {s w : ℂ} (hs : s^2 = c)
    (hnq : ¬ ∃ q : ℚ, q^2 = c) (hsr : conj s = s) (hw : conj w = -w)
    (rel : ∀ σ : RadAut, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      (a:ℂ)*x + (b:ℂ)*σ s*y = -(σ w * (Real.pi * Complex.I))) : (a:ℂ) = 0 ∧ (b:ℂ) = 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    apply hnq
    refine ⟨0,?_⟩
    rw [h] at hs
    exact_mod_cast hs
  obtain ⟨σ,hσ⟩ : ∃ σ : RadAut, σ s = -s := by
    by_contra! bad
    have fix (σ : RadAut) : σ s = s :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (show (σ s)^2 = s^2 by
        rw [← _root_.map_pow,hs,map_ratCast])).resolve_right (bad σ)
    obtain ⟨q,hq⟩ := rational_descent (rad_alg (by decide : 0 < 2) hs).isIntegral fix
    exact hnq ⟨q,by rw [← hq] at hs; exact_mod_cast hs⟩
  let τ : RadAut := Complex.conjAe.restrictScalars ℚ
  have eq (γ : RadAut) : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      (a:ℂ)*x + (b:ℂ)*γ s*y = 0 := by
    obtain ⟨x,y,hx,hy,e⟩ := rel γ
    obtain ⟨u,v,hu,hv,e'⟩ := rel (τ.trans γ)
    change (a:ℂ)*u + (b:ℂ)*γ (conj s)*v = -(γ (conj w) * (Real.pi * Complex.I)) at e'
    rw [hsr,hw,_root_.map_neg] at e'
    refine ⟨x+u,y+v,by positivity,by positivity,?_⟩
    rw [Complex.ofReal_add,Complex.ofReal_add]
    linear_combination e + e'
  obtain ⟨x,y,hx,hy,e⟩ := eq (AlgEquiv.refl)
  obtain ⟨u,v,hu,hv,e'⟩ := eq σ
  change (a:ℂ)*x + (b:ℂ)*s*y = 0 at e
  rw [hσ] at e'
  have hpos : (x:ℂ)*v + u*y ≠ 0 := by exact_mod_cast (show x*v + u*y ≠ 0 by positivity)
  have ha : (a:ℂ) = 0 := (mul_eq_zero.mp
    (show (a:ℂ)*((x:ℂ)*v+u*y) = 0 by linear_combination (v:ℂ)*e + (y:ℂ)*e')).resolve_right hpos
  rw [ha,zero_mul,zero_add] at e
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (by exact_mod_cast hy.ne' : (y:ℂ) ≠ 0))).resolve_right hs0
  exact ⟨ha,hb⟩

private theorem paired_zeros {a c x y : ℝ}
    (hac : 0 ≤ a*c) (hx : 0 < x) (hy : 0 < y) (he : a*x+c*y = 0) :
    a = 0 ∧ c = 0 := by
  have ha : a = 0 := by
    by_contra hn
    have h := mul_pos (sq_pos_of_ne_zero hn) hx
    have ht := mul_nonneg hac hy.le
    nlinarith [congrArg (fun t : ℝ => a*t) he]
  exact ⟨ha,(mul_eq_zero.mp (by simpa [ha] using he : c*y = 0)).resolve_right hy.ne'⟩

private theorem paired_nonneg {a c x y l m : ℝ}
    (hac : 0 ≤ a*c) (hx : 0 < x) (hy : 0 < y) (hl : 0 < l) (hm : 0 < m) :
    0 ≤ (a*x+c*y)*(a*l+c*m) := by
  rw [show (a*x+c*y)*(a*l+c*m) =
    a^2*(x*l) + a*c*(x*m+y*l) + c^2*(y*m) by ring]
  positivity

theorem zero_four {a b c d : ℝ} {w : ℂ}
    (hac : 0 ≤ a*c) (hbd : 0 ≤ b*d) (hw : conj w = -w)
    (σ : RadAut) (ha : σ (a:ℂ) = a) (hb : σ (b:ℂ) = -(b:ℂ))
    (hc : σ (c:ℂ) = c) (hd : σ (d:ℂ) = -(d:ℂ))
    (rel : ∀ γ : RadAut, ∃ x y l m : ℝ, 0 < x ∧ 0 < y ∧ 0 < l ∧ 0 < m ∧
      γ a*x + γ b*y + γ c*l + γ d*m = -(γ w * (Real.pi * Complex.I))) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  let τ : RadAut := Complex.conjAe.restrictScalars ℚ
  have eq (γ : RadAut) : ∃ x y l m : ℝ, 0 < x ∧ 0 < y ∧ 0 < l ∧ 0 < m ∧
      γ a*x + γ b*y + γ c*l + γ d*m = 0 := by
    obtain ⟨x,y,l,m,hx,hy,hl,hm,e⟩ := rel γ
    obtain ⟨x',y',l',m',hx',hy',hl',hm',e'⟩ := rel (τ.trans γ)
    change γ (conj (a:ℂ))*x' + γ (conj (b:ℂ))*y' + γ (conj (c:ℂ))*l' +
      γ (conj (d:ℂ))*m' = -(γ (conj w) * (Real.pi * Complex.I)) at e'
    simp only [Complex.conj_ofReal,hw,_root_.map_neg] at e'
    refine ⟨x+x',y+y',l+l',m+m',by positivity,by positivity,by positivity,by positivity,?_⟩
    push_cast
    linear_combination e + e'
  obtain ⟨x,y,l,m,hx,hy,hl,hm,e⟩ := eq (AlgEquiv.refl)
  obtain ⟨x',y',l',m',hx',hy',hl',hm',e'⟩ := eq σ
  change (a:ℂ)*x + (b:ℂ)*y + (c:ℂ)*l + (d:ℂ)*m = 0 at e
  rw [ha,hb,hc,hd] at e'
  have g : a*x+b*y+c*l+d*m = 0 := by exact_mod_cast e
  have g' : a*x'+(-b)*y'+c*l'+(-d)*m' = 0 := by exact_mod_cast e'
  have h0 : a*x+c*l = -(b*y+d*m) := by linarith
  have h1 : a*x'+c*l' = b*y'+d*m' := by linarith
  have p := paired_nonneg hac hx hl hx' hl'
  have p' := paired_nonneg hbd hy hm hy' hm'
  have h2 : (a*x+c*l)*(a*x'+c*l') = 0 := by
    apply le_antisymm _ p
    rw [h0,h1,neg_mul]
    exact neg_nonpos.mpr p'
  obtain ⟨ea,ec⟩ : a = 0 ∧ c = 0 := by
    rcases mul_eq_zero.mp h2 with h|h
    · exact paired_zeros hac hx hl h
    · exact paired_zeros hac hx' hl' h
  obtain ⟨eb,ed⟩ := paired_zeros hbd hy hm (by rw [ea,ec] at h0; linarith)
  exact ⟨ea,eb,ec,ed⟩
end RealColumns

theorem zero_only_real {U V h M r : ℕ} {D : ℚ} {A : ℕ → ℚ} {w : ℝ}
    (hv : 0 < V) (hu : V < U) (hnq : ¬ ∃ q : ℚ, q^2 = (U:ℚ)/V)
    (hh : 0 < h) (hm : 0 < M) (hd : D = ((U:ℚ)/V)^M)
    (hA : OnResidue h (2*M*h) r A) (hw : IsAlgebraic ℚ w) (hw0 : ∃ α, hits D (2*M*h) A α)
    (hs : HasSum (term 1 D (2*M*h) A) (w * Real.pi))
    (active : ∀ α : ℂ, α^(2*M*h) = (D:ℂ)⁻¹ → rawWeight (2*M*h) A α ≠ 0 →
      (α^h)^2 = (V:ℂ)/U) : False := by
  have hu0 := hv.trans hu
  have hp := Nat.mul_pos (by decide : 0 < 2) hh
  let z := Complex.exp (2*Real.pi*Complex.I/↑(2*h:ℕ))
  have hz : IsPrimitiveRoot z (2*h) := Complex.isPrimitiveRoot_exp _ hp.ne'
  let ρ := ((V:ℝ)/U)^(((2*h:ℕ):ℝ)⁻¹)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ0 : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρE : ρ^(2*h) = (V:ℝ)/U := by
    unfold ρ
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (V:ℝ)/U),
      inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hρ1 : ρ < 1 := by
    apply (pow_lt_one_iff_of_nonneg hρ.le hp.ne').mp
    rw [hρE,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hu
  have hρC : (ρ:ℂ)^(2*h) = (V:ℂ)/U := by
    rw [← Complex.ofReal_pow,hρE,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have hc : ((ρ:ℂ)⁻¹^h)^2 = (((U:ℚ)/V:ℚ):ℂ) := by
    rw [← pow_mul,Nat.mul_comm h 2,inv_pow,hρC,inv_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have hD : 1 < |D| := by
    have h : 1 < (U:ℚ)/V := by rw [lt_div_iff₀ (by positivity),one_mul]; exact_mod_cast hu
    rw [hd,abs_of_pos (by positivity)]
    exact one_lt_pow₀ h hm.ne'
  have ht : (ρ:ℂ)^(2*M*h) = (D:ℂ)⁻¹ := by
    rw [show 2*M*h = 2*h*M by ring,pow_mul,hρC,hd,Rat.cast_pow,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_natCast,← inv_pow,inv_div]
  have act (x : ℂ) (hx : x^(2*M*h) = (D:ℂ)⁻¹) (hact : rawWeight (2*M*h) A x ≠ 0) :
      x^(2*h) = (ρ:ℂ)^(2*h) := by
    rw [hρC,Nat.mul_comm 2 h, pow_mul]
    exact active x hx hact
  obtain ⟨a,b,cols⟩ := RealColumns.two_columns hh hA hz hρ0 hc
  have hh' := RealColumns.transport (by positivity : 0 < 2*M*h) hh
    (by rw [show 2*M*h = 2*h*M by ring]; exact dvd_mul_right _ _) hD ht hz hρ hρ1 hw hs act cols
  have eq := RealColumns.zero_amplitudes hc hnq (by simp)
    (w := (ρ:ℂ)^(r%h) * ((w:ℂ)/Complex.I)) (by simp) hh'
  obtain ⟨x,hx,hwx⟩ := hw0
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((circle_mem hp hρ0 hz x).mpr (act x hx hwx))
  have ht0 := cols i.val
  rw [eq.1,eq.2,zero_mul,zero_mul,zero_mul,add_zero] at ht0
  exact mul_ne_zero (pow_ne_zero _ hρ0) hwx ht0

theorem zero_odd_two {U V h M r : ℕ} {D : ℚ} {A : ℕ → ℚ} {w : ℝ}
    (hv : 0 < V) (hu : V < U) (hnq : ¬ ∃ q : ℚ, q^2 = (U:ℚ)/V)
    (hh : Odd h) (hm : 0 < M) (hd : D = ((U:ℚ)/V)^M)
    (hA : OnResidue h (2*M*h) r A) (hw : IsAlgebraic ℚ w) (hw0 : ∃ α, hits D (2*M*h) A α)
    (hs : HasSum (term 1 D (2*M*h) A) (w * Real.pi))
    (active : ∀ α : ℂ, α^(2*M*h) = (D:ℂ)⁻¹ → rawWeight (2*M*h) A α ≠ 0 →
      ((α^h)^2)^2 = ((V:ℂ)/U)^2)
    (he : 2 ∣ M) (hoU : ¬ 2 ∣ U) (hoV : ¬ 2 ∣ V) (hk : 8 ∣ U+V) : False := by
  have hu0 := hv.trans hu
  have hp : 0 < h := by have := Nat.odd_iff.mp hh;omega
  have hN : 0 < 2*M*h := by positivity
  let z := Complex.exp (2*Real.pi*Complex.I/↑(4*h:ℕ))
  have hz : IsPrimitiveRoot z (4*h) := Complex.isPrimitiveRoot_exp _ (by positivity)
  let ρ := ((V:ℝ)/U)^(((2*h:ℕ):ℝ)⁻¹)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ0 : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hρE : ρ^(2*h) = (V:ℝ)/U := by
    unfold ρ
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (V:ℝ)/U),
      inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have hρ1 : ρ < 1 := by
    apply (pow_lt_one_iff_of_nonneg hρ.le (by positivity : 2*h ≠ 0)).mp
    rw [hρE,div_lt_iff₀ (by positivity),one_mul]
    exact_mod_cast hu
  have hρC : (ρ:ℂ)^(2*h) = (V:ℂ)/U := by
    rw [← Complex.ofReal_pow,hρE,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have hc : ((ρ:ℂ)⁻¹^h)^2 = (((U:ℚ)/V:ℚ):ℂ) := by
    rw [← pow_mul,Nat.mul_comm h 2,inv_pow,hρC,inv_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have hD : 1 < |D| := by
    have h : 1 < (U:ℚ)/V := by rw [lt_div_iff₀ (by positivity),one_mul]; exact_mod_cast hu
    rw [hd,abs_of_pos (by positivity)]
    exact one_lt_pow₀ h hm.ne'
  have ht : (ρ:ℂ)^(2*M*h) = (D:ℂ)⁻¹ := by
    rw [show 2*M*h = 2*h*M by ring,pow_mul,hρC,hd,Rat.cast_pow,Rat.cast_div,
      Rat.cast_natCast,Rat.cast_natCast,← inv_pow,inv_div]
  have act (x : ℂ) (hx : x^(2*M*h) = (D:ℂ)⁻¹) (hne : rawWeight (2*M*h) A x ≠ 0) :
      x^(4*h) = (ρ:ℂ)^(4*h) := by
    rw [show 4*h = 2*h*2 by ring,pow_mul x (2*h),pow_mul (ρ:ℂ) (2*h),hρC,
      Nat.mul_comm 2 h,pow_mul x h]
    exact active x hx hne
  have hdv : 4*h ∣ 2*M*h := by
    obtain ⟨m,rfl⟩ := he
    exact ⟨m,by ring⟩
  obtain ⟨v,δ,hδ,h₁,h₂,h₃,h₄,rest⟩ := odd_two_place hv hu hh hoU hoV hk hρ
    (by rw [← pow_mul,Nat.mul_comm h 2,hρC])
  have hδN : δ^(2*M*h) = (D:ℂ)⁻¹ := by
    rw [← ht,Nat.mul_comm (2*M) h,pow_mul δ h,pow_mul (ρ:ℂ) h,hδ]
  obtain ⟨a,b,c,d,col⟩ := RealColumns.profile_exists hp hA hc
  let a' : ℝ := a
  let b' : ℝ := b*ρ⁻¹^h
  let c' : ℝ := c
  let d' : ℝ := d*ρ⁻¹^h
  have cols (x y : ℂ) (hx : x ≠ 0) (hxy : x⁻¹^h = (ρ:ℂ)⁻¹^h*y) (hy : y^4 = 1) :
      x^(r%h) * rawWeight (2*M*h) A x = RealColumns.profile a' b' c' d' y := by
    simpa [a',b',c',d'] using col x y hx hxy hy
  obtain ⟨hac,hbd⟩ := RealColumns.local_sign hN hh ((dvd_mul_right 4 h).trans hdv) hD hw hs
    cols hδ hδN h₁ h₂ h₃ h₄ (fun x hx hn => rest x (active x hx hn))
  have tr := RealColumns.four_transport hN hp hdv hD ht hz hρ hρ1 hw hs act
    (RealColumns.expand_profile hp hρ hz cols)
  obtain ⟨σ,hσ⟩ : ∃ σ : RadAut, σ ((ρ:ℂ)⁻¹^h) = -((ρ:ℂ)⁻¹^h) := by
    by_contra! bad
    have fix (σ : RadAut) : σ ((ρ:ℂ)⁻¹^h) = (ρ:ℂ)⁻¹^h :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (show (σ ((ρ:ℂ)⁻¹^h))^2 = ((ρ:ℂ)⁻¹^h)^2 by
        rw [← _root_.map_pow,hc,map_ratCast])).resolve_right (bad σ)
    obtain ⟨q,hq⟩ := rational_descent (rad_alg (by decide : 0 < 2) hc).isIntegral fix
    exact hnq ⟨q,by rw [← hq] at hc; exact_mod_cast hc⟩
  have f (x : ℚ) : σ ((↑((x:ℝ)*ρ⁻¹^h)):ℂ) = -((↑((x:ℝ)*ρ⁻¹^h)):ℂ) := by
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,_root_.map_mul,hσ,mul_neg]
    simp
  have eq := RealColumns.zero_four hac hbd (w := (ρ:ℂ)^(r%h) * ((w:ℂ)/Complex.I))
    (by simp) σ (by simp [a']) (f b) (by simp [c']) (f d) tr
  obtain ⟨x,hx,hwx⟩ := hw0
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp
    ((circle_mem (by positivity : 0 < 4*h) hρ0 hz x).mpr (act x hx hwx))
  have ht0 := RealColumns.expand_profile hp hρ hz cols i.val
  obtain ⟨ea,eb,ec,ed⟩ := eq
  rw [ea,eb,ec,ed] at ht0
  exact mul_ne_zero (pow_ne_zero _ hρ0) hwx (by simpa using ht0)

namespace Spectrum
theorem exists_peak {N n r : ℕ} {D : ℚ} {A : ℕ → ℚ} {z : ℂ} {ρ w : ℝ}
    (_hN : 0 < N) (hn : 0 < n) (_hdv : n ∣ N)
    (_hD : 1 < |D|) (_ht : (ρ:ℂ)^N = (D:ℂ)⁻¹) (hz : IsPrimitiveRoot z n)
    (hρ : 0 < ρ) (_h₁ : ρ < 1)
    (_hw : IsAlgebraic ℚ w) (hw0 : ∃ α, hits D N A α) (_hs : HasSum (term 1 D N A) (w * Real.pi))
    (active : ∀ α : ℂ, α^N = (D:ℂ)⁻¹ → rawWeight N A α ≠ 0 →
      α^n = (ρ:ℂ)^n) :
    ∃ q : ℂ, q^n = 1 ∧ 0 < ‖coeff n N r A ρ z q‖ ∧
      ∀ x : ℂ, x^n = 1 → ‖coeff n N r A ρ z x‖ ≤ ‖coeff n N r A ρ z q‖ := by
  classical
  let S := circle n 1 z
  have mem (x : ℂ) : x ∈ S ↔ x^n = 1 := by simpa [S] using circle_mem hn one_ne_zero hz x
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image S (fun x : ℂ => ‖coeff n N r A ρ z x‖)
    ⟨1,(mem 1).mpr (one_pow _)⟩
  refine ⟨q,(mem q).mp hq,?_,fun x hx => hmax x ((mem x).mpr hx)⟩
  by_contra! hbad
  have zero (i : ℕ) : coeff n N r A ρ z (z^i) = 0 := by
    have hp : (z^i)^n = 1 := by rw [← pow_mul,Nat.mul_comm i n,pow_mul,hz.pow_eq_one,one_pow]
    exact norm_le_zero_iff.mp ((hmax _ ((mem _).mpr hp)).trans hbad)
  obtain ⟨x,hx,ha⟩ := hw0
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp
    ((circle_mem hn (by positivity : (ρ:ℂ) ≠ 0) hz x).mpr (active x hx ha))
  have he : (∑ j ∈ Finset.range n, coeff n N r A ρ z (z^j) * ((z^k.val)^j)⁻¹) = 0 :=
    by simp [zero]
  simp only [coeff,Finset.sum_mul] at he
  rw [Finset.sum_comm] at he
  have haux (i j : ℕ) : (z^j)^i * ((z^k.val)^j)⁻¹ = (z^i/z^k.val)^j := by
    rw [div_pow,div_eq_mul_inv,← pow_mul, Nat.mul_comm j i,pow_mul]
  simp only [mul_assoc,haux,← Finset.mul_sum,orthogonality hn hz] at he
  rw [Finset.sum_eq_single k.val] at he
  · rw [if_pos rfl] at he
    exact mul_ne_zero (pow_ne_zero _ (by positivity : (ρ:ℂ) ≠ 0)) (mul_ne_zero ha (by positivity : (n:ℂ) ≠ 0)) he
  · intro j hj hn'
    rw [if_neg (by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj),Nat.mod_eq_of_lt k.isLt];exact hn'),mul_zero]
  · simp
end Spectrum

open Spectrum
private theorem residue_power {h M a b : ℕ} {z : ℂ}
    (hh : 0 < h) (hm : 0 < M) (hz : IsPrimitiveRoot z (M*h))
    (he : (z^a)^M = (z^b)^M) : a%h = b%h := by
  have hp := hz.pow_of_dvd hm.ne' (dvd_mul_right M h)
  rw [Nat.mul_div_cancel_left _ hm] at hp
  rw [← pow_mul,← pow_mul,Nat.mul_comm a M,Nat.mul_comm b M,pow_mul,pow_mul,
    reduceExponent hp a,reduceExponent hp b] at he
  exact hp.pow_inj (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) he

theorem frequency_zero_row {h M r N : ℕ} {D : ℚ} {A : ℕ → ℚ} {ρ w : ℝ}
    (hh : 0 < h) (hm : 0 < M) (hM : Even M) (hc : r.Coprime h)
    (hN : 0 < N) (hdv : M*h ∣ N) (hD : 1 < |D|) (ht : (ρ:ℂ)^N = (D:ℂ)⁻¹)
    (hρ : 0 < ρ) (h₁ : ρ < 1) (hrat : ∃ c : ℚ, ((ρ:ℂ)^h)^2 = c)
    (hA : OnResidue h N r A) (hw : IsAlgebraic ℚ w) (hw0 : ∃ α, hits D N A α)
    (hs : HasSum (term 1 D N A) (w * Real.pi))
    (active : ∀ α : ℂ, α^N = (D:ℂ)⁻¹ → rawWeight N A α ≠ 0 →
      α^(M*h) = (ρ:ℂ)^(M*h)) :
    ∃ (g : ℕ) (L : ℝ) (b d : ℕ → ℝ), 0 < g ∧ g ∣ M ∧ g.Coprime h ∧ 0 < L ∧
      |b g| = L ∧ (∀ i, |b i| ≤ L) ∧ (∀ i, |d i| ≤ L) ∧
      (∀ i : ℕ, b i ≠ 0 → i%h = g%h) ∧ (∀ i : ℕ, d i ≠ 0 → (i+g)%h = 0) ∧
      HasSum (fun i : ℕ => (b i + d i)*ρ^i / (i:ℝ)) 0 := by
  classical
  have hn := Nat.mul_pos hm hh
  let z := Complex.exp (2*Real.pi*Complex.I/↑(M*h:ℕ))
  have hz : IsPrimitiveRoot z (M*h) := Complex.isPrimitiveRoot_exp _ hn.ne'
  let X := coeff (M*h) N (r%h) A ρ z
  obtain ⟨q,hq,hpeak,hmax⟩ := Spectrum.exists_peak (r := r%h) hN hn hdv hD ht hz hρ h₁ hw hw0 hs active
  let L := ‖X q‖
  have hqM := (rational_line hρ hh hm hM hrat hA hz hq).1 (norm_pos_iff.mp hpeak)
  obtain ⟨g,σ,hg,hgn,hσ,_⟩ := freq_transport hn hz hq
  obtain ⟨hgm,hgh⟩ := freq_size hh hm hc hz hqM σ hσ hgn
  let τ : RadAut := Complex.conjAe.restrictScalars ℚ
  have aux (γ : RadAut) (i : ℕ) :
      ∃ x : ℝ, γ (X (γ.symm (z^i))) = x ∧ |x| = ‖X (γ.symm (z^i))‖ ∧ |x| ≤ L ∧
        (x ≠ 0 → (z^i)^M = γ (q^M)) := by
    have hi : (γ.symm (z^i))^(M*h) = 1 := by
      rw [← _root_.map_pow,← pow_mul,Nat.mul_comm i,pow_mul,hz.pow_eq_one,one_pow,_root_.map_one]
    obtain ⟨hact,hsig⟩ := rational_line hρ hh hm hM hrat hA hz hi
    obtain ⟨x,hx,habs⟩ := hsig γ
    refine ⟨x,hx,habs,habs.trans_le (hmax _ hi),?_⟩
    intro h
    have hnz : X (γ.symm (z^i)) ≠ 0 := by
      intro he
      change γ (X (γ.symm (z^i))) = x at hx
      rw [he,_root_.map_zero] at hx
      exact h (by exact_mod_cast hx.symm)
    rw [hqM,← hact hnz,_root_.map_pow,γ.apply_symm_apply]
  choose B he habs hle hact using aux
  refine ⟨g,L,B σ,B (τ.trans σ),hg,hgm,hgh,hpeak,?_,hle σ,hle (τ.trans σ),?_,?_,?_⟩
  · rw [habs,← hσ,σ.symm_apply_apply]
  · intro i hi
    apply residue_power hh hm hz
    rw [hact σ i hi,_root_.map_pow,hσ]
  · intro i hi
    have eq := hact (τ.trans σ) i hi
    change (z^i)^M = σ (conj (q^M)) at eq
    have hnorm : ‖q‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg q) hn.ne').mp
      rw [← norm_pow,hq,norm_one]
    rw [_root_.map_pow (starRingEnd ℂ),← Complex.inv_eq_conj hnorm,
      _root_.map_pow σ,map_inv₀,hσ] at eq
    have h0 := pow_ne_zero g (hz.ne_zero hn.ne')
    have h : (z^(i+g))^M = (z^0)^M := by
      rw [pow_add,mul_pow,eq,← mul_pow,inv_mul_cancel₀ h0,pow_zero]
    simpa using residue_power hh hm hz h
  · have hp := Spectrum.taylor (r := r%h) hN hn hdv hD ht hz hρ h₁ hw hs active σ
    have hm' := Spectrum.taylor (r := r%h) hN hn hdv hD ht hz hρ h₁ hw hs active (τ.trans σ)
    have total := hp.add hm'
    have hneg : (τ.trans σ) ((ρ:ℂ)^(r%h) * ((w:ℂ)/Complex.I)) =
        -σ ((ρ:ℂ)^(r%h) * ((w:ℂ)/Complex.I)) := by
      change σ (conj ((ρ:ℂ)^(r%h) * ((w:ℂ)/Complex.I))) = _
      simp
    rw [hneg,neg_mul,neg_neg,neg_add_cancel] at total
    rw [← Complex.hasSum_ofReal,Complex.ofReal_zero]
    refine total.congr_fun ?_
    intro i
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_pow,Complex.ofReal_natCast,← he σ i,← he (τ.trans σ) i]
    unfold X
    ring

#print axioms frequency_zero_row
end BBP.Prime13
end
noncomputable section
namespace BBP.Prime13
open BBP.Transform BBP.Plane BBP.Coordinates ActiveFibre
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

structure ZeroSlice (U V : ℕ) where
  h : ℕ
  r : ℕ
  M : ℕ
  D : ℚ
  A : ℕ → ℚ
  y : ℝ
  hv : 0 < V
  hu : V < U
  hc : U.Coprime V
  hp : PrimitiveRadix ((U:ℚ)/V)
  hh : 0 < h
  hcop : r.Coprime h
  hm : 0 < M
  heven : 2 ∣ M
  hd : D = ((U:ℚ)/V)^M
  hA : OnResidue h (2*M*h) r A
  hy : IsAlgebraic ℚ y
  hy0 : ∃ α, hits D (2*M*h) A α
  hs : HasSum (term 1 D (2*M*h) A) (y*Real.pi)

variable {U V N b n : ℕ} {B : ℚ} {A : ℕ → ℚ} {x : ℝ}

namespace ZeroSlice
variable (s : ZeroSlice U V) {α : ℂ}

theorem base_gt : 1 < |s.D| := by
  rw [s.hd]
  have he := one_lt_pow₀ s.hp.1 s.hm.ne'
  exact he.trans_le (le_abs_self _)

theorem square : s.D^2 = ((U:ℚ)/V)^(2*s.M) := by
  rw [s.hd,← pow_mul,Nat.mul_comm]

def Active (α : ℂ) := hits s.D (2*s.M*s.h) s.A α

def Covers (e : ℕ) : Prop := ∀ α, s.Active α → (phase U V s.h α)^e = 1

def Last (n : ℕ) : Prop :=
  ∀ (ε : ℂ) (m : ℕ), s.Active ε → 0 < m → IsPrimitiveRoot (phase U V s.h ε) m → m ≤ n

theorem max_exists :
    ∃ α n, s.Active α ∧ 2 ≤ n ∧ IsPrimitiveRoot (phase U V s.h α) n ∧ s.Last n := by
  apply ActiveFibre.maximal s.hh (Nat.mul_pos (by decide) s.hm) s.base_gt
    (s.hv.trans s.hu) s.hv s.square
  by_contra h
  apply zero_only_real s.hv s.hu s.hp.no_square s.hh s.hm s.hd s.hA s.hy s.hy0 s.hs
  intro a ha ha'
  by_contra hne
  exact h ⟨a,⟨ha,ha'⟩,hne⟩

theorem max_div (hl : s.Last n) (ε : ℂ) (m : ℕ) (ha : s.Active ε)
    (hm : 0 < m) (he : IsPrimitiveRoot (phase U V s.h ε) m) (hd : n ∣ m) : m = n :=
  le_antisymm (hl _ _ ha hm he) (Nat.le_of_dvd hm hd)

theorem covers_two (hl : s.Last 2) : s.Covers 2 := by
  intro a ha
  obtain ⟨m,hm,hp⟩ := ActiveFibre.order_data (s.hv.trans s.hu) s.hv
    (Nat.mul_pos (by decide) s.hm) s.square ha.1
  have hm' := hl a m ha hm hp
  have hd : m ∣ 2 := by interval_cases m <;> decide
  obtain ⟨k,hk⟩ := hd
  rw [hk,pow_mul,hp.pow_eq_one,one_pow]

theorem phase_eq {e : ℕ} (ha : (phase U V s.h α)^e = 1) :
    ((α^s.h)^2)^e = ((V:ℂ)/U)^e := by
  have hU := s.hv.trans s.hu
  have hV := s.hv
  rw [phase,div_pow,div_eq_one_iff_eq (by positivity),inv_pow,inv_pow] at ha
  rw [← inv_div,inv_pow,← ha,inv_inv]

theorem two_dvd (ha : s.Active α) (hz : IsPrimitiveRoot (phase U V s.h α) 2)
    (hl : s.Last 2) : U+V ∣ 4*s.h := by
  have hm : 0 < 2*s.M := Nat.mul_pos (by decide) s.hm
  have hh := s.hh
  have hv := s.hv
  have hu := s.hu
  have hc := s.hc
  obtain ⟨F⟩ := OrbitFactor.exists_of_algebraic (orbit_param hv hu (by decide : 0 < 2) hz).2
  rw [← two_norm hv hu hc hz F]
  refine GenLocal.two_dvd hh s.hcop hv hu hc hm s.base_gt s.square s.hA s.hy s.hs
    ha hz (s.max_div hl) F ?_
  rw [two_norm hv hu hc hz F]
  by_cases hk : 8 ∣ U+V
  · have h2 : 2 ∣ U+V := dvd_trans (by decide : 2 ∣ 8) hk
    have hbad : ¬(2 ∣ U ∧ 2 ∣ V) := by
      intro h
      have h' := Nat.dvd_gcd h.1 h.2
      rw [hc.gcd_eq_one] at h'
      omega
    have hU : ¬ 2 ∣ U := by omega
    have hV : ¬ 2 ∣ V := by omega
    by_cases he : 2 ∣ s.h
    · exact even_two_bound hh s.hcop hv hu hm s.base_gt s.hA s.hy s.hs ha hz he hU hV
    have ho : Odd s.h := Nat.odd_iff.mpr (by omega)
    exact (zero_odd_two hv hu s.hp.no_square ho s.hm s.hd s.hA s.hy s.hy0 s.hs
      (fun a ha ha' => s.phase_eq (s.covers_two hl a ⟨ha,ha'⟩)) s.heven hU hV hk).elim
  · have hlt : ¬ 3 ≤ (U+V).factorization 2 :=
      mt (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : U+V ≠ 0)).mpr hk
    have hge : 2 ≤ (4*s.h).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 4*s.h ≠ 0)).mp
        (dvd_mul_right 4 s.h)
    omega

#print axioms max_exists
#print axioms two_dvd
end ZeroSlice


end BBP.Prime13
end
noncomputable section
namespace BBP.Prime13.ZeroSlice
open BBP.Plane ActiveFibre GenLocal FourierTail
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
variable {U V E n : ℕ} {α : ℂ} (s : ZeroSlice U V)

theorem covers_base : s.Covers s.M := by
  have hu := s.hv.trans s.hu
  have hv := s.hv
  intro a ha
  have hd : (s.D:ℂ) = ((U:ℂ)/V)^s.M := by
    rw [s.hd,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have ht : (a^s.h)^(2*s.M) = (s.D:ℂ)⁻¹ := by
    rw [← pow_mul,Nat.mul_comm s.h]; exact ha.1
  rw [phase,div_pow,inv_pow,inv_pow,← pow_mul,ht,inv_inv,hd,div_self (by positivity)]

/-- The coefficient transport is on the old grid. Only active powers
need to have the smaller period. -/
theorem fourier (hE : 0 < E) (he : E ∣ s.M) (support : s.Covers E) :
    ∃ g : ℕ, 0 < g ∧ g ∣ 2*E ∧ g.Coprime s.h ∧ s.h < C U V*g := by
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
  refine ⟨g,hg,hd,hc,dominant_exact hv hu hρ hρ1 hh hg hL hl ?_ hb hd' h1 h2 hrow⟩
  rw [← pow_mul,Nat.mul_comm s.h 2,hρE]

theorem cost (hE : 0 < E) (he : E ∣ s.M) (support : s.Covers E) :
    s.h < 2*C U V*E := by
  obtain ⟨g,_,hd,_,h⟩ := s.fourier hE he support
  rw [show 2*C U V*E = C U V*(2*E) by ring]
  exact h.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) hd))

theorem primitive_cost (h5 : 5 ≤ U) (hn : 3 ≤ n)
    (ha : s.Active α) (hz : IsPrimitiveRoot (phase U V s.h α) n)
    (hmax : ∀ ε m, s.Active ε → 0 < m → IsPrimitiveRoot (phase U V s.h ε) m →
        n ∣ m → m = n)
    (F : OrbitFactor ((α^s.h)⁻¹)) :
    primPart n F.T < 2 * C U V * (if 2 ∣ n then 1 else 2) * n := by
  obtain ⟨e,he,_,_,hc,hh,hmin⟩ := period_bound_strong s.hh s.hcop s.hv s.hu s.hc
    (Nat.mul_pos (by decide) s.hm) s.base_gt s.square s.hA s.hy s.hs s.hp h5
  have h1 := s.cost he (hmin _ s.covers_base) hc
  let d := if 2 ∣ n then 1 else 2
  have hd : 0 < d := by unfold d;split <;> decide
  refine Nat.lt_of_mul_lt_mul_left (show e * primPart n F.T < e * (2*C U V*d*n) from ?_)
  calc
    e * primPart n F.T ≤ d*s.h*n := hh α n ha hn hz hmax F
    _ < d*(2*C U V*e)*n := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left h1 hd) (by omega)
    _ = e*(2*C U V*d*n) := by ring

#print axioms covers_base
#print axioms fourier
#print axioms primitive_cost
end BBP.Prime13.ZeroSlice
end

