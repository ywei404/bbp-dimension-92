import I180All
/-! # Lemma 14. Fourier support and the divisor sum -/
noncomputable section
namespace BBP.GridEstimate
open Finset
open scoped ComplexConjugate
set_option maxHeartbeats 2000000

def dft (M : ℕ) (z : ℂ) (a : ℕ → ℂ) (k : ℕ) :=
  ∑ j ∈ range M, a j * (z^j)^k

variable {M K h D C : ℕ} {z : ℂ} {a : ℕ → ℂ}

theorem inversion (hM : 0 < M) (hz : IsPrimitiveRoot z M) (a : ℕ → ℂ) {i : ℕ} (hi : i < M) :
    ∑ k ∈ range M, dft M z a k * ((z^i)^k)⁻¹ = M * a i := by
  unfold dft
  simp only [sum_mul, mul_assoc]
  simp only [← div_eq_mul_inv,← div_pow]
  rw [sum_comm]
  simp only [← mul_sum,BBP.Analytic.orthogonality hM hz,Nat.mod_eq_of_lt hi]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [Nat.mod_eq_of_lt hi,mul_comm]
  · intro j hj hji
    simp [Nat.mod_eq_of_lt (mem_range.mp hj),hji]

theorem parseval (hM : 0 < M) (hz : IsPrimitiveRoot z M) (a : ℕ → ℂ) :
    ∑ k ∈ range M, ‖dft M z a k‖^2 = (M:ℝ) * ∑ j ∈ range M, ‖a j‖^2 := by
  have hn : ‖z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) hM.ne').mp
    rw [← norm_pow,hz.pow_eq_one,norm_one]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.sq_norm, ← Complex.mul_conj]
  have t (k : ℕ) : dft M z a k * conj (dft M z a k) =
      ∑ j ∈ range M, dft M z a k * ((z^j)^k)⁻¹ * conj (a j) := by
    have heq : conj (dft M z a k) = ∑ j ∈ range M, conj (a j * (z^j)^k) := by
      unfold dft
      rw [map_sum]
    rw [heq,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul, ← Complex.inv_eq_conj (show ‖(z^j)^k‖ = 1 by simp [norm_pow,hn])]
    ring
  simp only [t]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← sum_mul,inversion hM hz a (mem_range.mp hi),mul_assoc]

theorem support (hM : 0 < M) (hz : IsPrimitiveRoot z M) (a : ℕ → ℂ)
    (hd : #{k ∈ range M | dft M z a k ≠ 0} ≤ D) {i : ℕ} (hi : i < M) :
    (M:ℝ)*‖a i‖^2 ≤ D * ∑ j ∈ range M, ‖a j‖^2 := by
  have hn : ‖z‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg z) hM.ne').mp
    rw [← norm_pow,hz.pow_eq_one,norm_one]
  let S := (range M).filter (fun k => dft M z a k ≠ 0)
  have hb : (M:ℝ)*‖a i‖ ≤ ∑ k ∈ S, ‖dft M z a k‖ := by
    have w := norm_sum_le (range M) (fun k => dft M z a k * ((z^i)^k)⁻¹)
    rw [inversion hM hz a hi] at w
    simp only [norm_mul,Complex.norm_natCast,norm_inv,norm_pow,hn,one_pow,inv_one,mul_one] at w
    refine w.trans (le_of_eq (sum_subset (filter_subset _ _) ?_).symm)
    intro k hk hks
    simp only [mem_filter,hk,true_and,not_not] at hks
    rw [hks,norm_zero]
  have hs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun k => ‖dft M z a k‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  have hss : (∑ k ∈ S, ‖dft M z a k‖^2) ≤ (M:ℝ) * ∑ j ∈ range M, ‖a j‖^2 := by
    rw [← parseval hM hz]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hc : (S.card:ℝ) ≤ D := by exact_mod_cast hd
  have r := (pow_le_pow_left₀ (by positivity) hb 2).trans (hs.trans
    (mul_le_mul hc hss (by positivity) (by positivity)))
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by positivity)
  convert r using 1 <;> ring

def divisorAt (K h j : ℕ) := Nat.gcd K (1+h*j)

theorem multiplicities (hK : 0 < K) (hco : K.Coprime h) (m : ℕ) (w : ℕ → ℝ) :
    ∑ j ∈ range (m*K), w (divisorAt K h j) =
      (m:ℝ) * ∑ g ∈ K.divisors, ((K/g).totient:ℝ) * w g := by
  let p := fun j : ℕ => (1+h*j)%K
  have hf : Set.InjOn p ↑(range K) := by
    intro x hx y hy hxy
    have e : x ≡ y [MOD K] := Nat.ModEq.cancel_left_of_coprime hco
      ((Nat.ModEq.refl 1).add_left_cancel (show 1+h*x ≡ 1+h*y [MOD K] from hxy))
    change x%K = y%K at e
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mod_eq_of_lt (mem_range.mp hy)] at e
  have he : (range K).image p = range K := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun _ _ => mem_range.mpr (Nat.mod_lt _ hK))
    · rw [card_image_of_injOn hf]
  have hs : ∑ j ∈ range K, w (divisorAt K h j) =
      ∑ g ∈ K.divisors, ((K/g).totient:ℝ) * w g := by
    have hm : ∀ j ∈ range K, K.gcd j ∈ K.divisors :=
      fun j _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left K j,hK.ne'⟩
    calc
      _ = ∑ j ∈ (range K).image p, w (K.gcd j) := by
        rw [sum_image hf]
        apply sum_congr rfl
        intro j _
        unfold divisorAt p
        rw [Nat.gcd_rec K (1+h*j), Nat.gcd_comm]
      _ = _ := by
        rw [he,← sum_fiberwise_of_maps_to hm (fun j => w (K.gcd j))]
        apply sum_congr rfl
        intro g hg
        rw [Nat.totient_div_of_dvd (Nat.mem_divisors.mp hg).1]
        rw [← nsmul_eq_mul,← sum_const]
        exact sum_congr rfl (fun i hi => congrArg w (mem_filter.mp hi).2)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    rw [← hs]
    apply sum_congr rfl
    intro j _
    unfold divisorAt
    rw [show 1+h*(m*K+j) = 1+h*j+h*m*K by ring,Nat.gcd_add_mul_right_right]

def weight (h C g : ℕ) := min (h^2) (C^2*g^2)

theorem estimate (hM : 0 < M) (hz : IsPrimitiveRoot z M) (hh : 0 < h)
    (hK : 0 < K) (hdv : K ∣ M) (hc : K.Coprime h) (hC : 4 ≤ C)
    (hd : #{k ∈ range M | dft M z a k ≠ 0} ≤ D)
    {i : ℕ} (hi : i < M) (hp : 0 < ‖a i‖) (ha : ∀ j < M, ‖a j‖ ≤ ‖a i‖)
    (ht : ∀ j < M, 4 * divisorAt K h j ≤ h →
       ‖a j‖ < ‖a i‖ * ((C:ℝ) * divisorAt K h j / h)) :
    h < C*K ∧ K*h^2 ≤ D * ∑ g ∈ K.divisors, (K/g).totient * min (h^2) (C^2*g^2) := by
  have peak : h < C*divisorAt K h i := by
    by_contra! e
    have hw := ht i hi ((Nat.mul_le_mul_right _ hC).trans e)
    exact hw.not_ge (mul_le_of_le_one_right hp.le
      ((div_le_one (by positivity)).mpr (by exact_mod_cast e)))
  refine ⟨peak.trans_le (Nat.mul_le_mul_left _ (Nat.gcd_le_left _ hK)),?_⟩
  have hw (j : ℕ) (hj : j < M) : ‖a j‖^2 * (h:ℝ)^2 ≤
      ‖a i‖^2 * (weight h C (divisorAt K h j):ℝ) := by
    have hb : ‖a j‖*(h:ℝ) ≤ ‖a i‖*((C:ℝ)*divisorAt K h j) := by
      by_cases e : 4 * divisorAt K h j ≤ h
      · have t := ht j hj e
        rw [← mul_div_assoc] at t
        exact ((lt_div_iff₀ (by positivity)).mp t).le
      · have hv := (le_of_not_ge e).trans (Nat.mul_le_mul_right _ hC)
        exact mul_le_mul (ha j hj) (by exact_mod_cast hv) (by positivity) hp.le
    unfold weight
    rw [Nat.cast_min,Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
        mul_min_of_nonneg _ _ (sq_nonneg _)]
    apply le_min
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha j hj) _) (by positivity)
    · simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hb 2
  have wk := support hM hz a hd hi
  obtain ⟨m,em⟩ := hdv
  rw [Nat.mul_comm] at em
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at em; omega)
  have hv := sum_le_sum (s:=range M) (fun j hj => hw j (mem_range.mp hj))
  rw [← sum_mul,← mul_sum] at hv
  have hwk := mul_le_mul_of_nonneg_right wk (sq_nonneg (h:ℝ))
  rw [mul_assoc (D:ℝ)] at hwk
  have h1 := hwk.trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg D))
  rw [em,multiplicities hK hc m (fun g => (weight h C g:ℝ)), Nat.cast_mul] at h1
  have goal : (K:ℝ)*(h:ℝ)^2 ≤ (D:ℝ) * ∑ g ∈ K.divisors, ((K/g).totient:ℝ) * (weight h C g:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℝ)*‖a i‖^2 by positivity)
    convert h1 using 1 <;> ring
  unfold weight at goal
  exact_mod_cast goal

end BBP.GridEstimate
end

noncomputable section
namespace BBP.Prime13
open BBP.Coordinates BBP.Transform RealSupport BBP.Analytic Spectrum BBP.GridEstimate FourierTail
open scoped ComplexConjugate
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem same_factor {n a b : ℕ} (hn : 0 < n) (hb : b ∣ n)
    (hab : ∀ t : ℕ, n ∣ b*t → n ∣ a*t) : b ∣ a := by
  obtain ⟨r,hr⟩ := hb
  have hrp : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hr; omega)
  have hd := hab r (dvd_of_eq hr)
  rw [hr] at hd
  exact Nat.dvd_of_mul_dvd_mul_right hrp hd

private theorem transported_gcd {n r g : ℕ} {z : ℂ} (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (σ : RadAut) (hs : σ (z^r) = z^g) (hg : g ∣ n) : g = n.gcd r := by
  have he (t : ℕ) : n ∣ r*t ↔ n ∣ g*t := by
    rw [← hz.pow_eq_one_iff_dvd,← hz.pow_eq_one_iff_dvd, pow_mul,pow_mul,← hs,
      ← _root_.map_pow]
    conv_rhs => rhs; rw [← _root_.map_one σ]
    exact (σ.injective.eq_iff).symm
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd hg (same_factor hn hg (fun t => (he t).mpr))
  · refine same_factor hn (Nat.gcd_dvd_left _ _) (fun t ht => (he t).mp ?_)
    exact dvd_trans ht (mul_dvd_mul_right (Nat.gcd_dvd_right n r) _)

private theorem residue_index {h M a b : ℕ} {z : ℂ}
    (hh : 0 < h) (hm : 0 < M) (hz : IsPrimitiveRoot z (M*h))
    (he : (z^a)^M = (z^b)^M) : a%h = b%h := by
  have hp := hz.pow_of_dvd hm.ne' (dvd_mul_right M h)
  rw [Nat.mul_div_cancel_left _ hm] at hp
  rw [← pow_mul,← pow_mul,Nat.mul_comm a M,Nat.mul_comm b M,pow_mul,pow_mul,
    reduceExponent hp a,reduceExponent hp b] at he
  exact hp.pow_inj (Nat.mod_lt _ hh) (Nat.mod_lt _ hh) he

private theorem frequency_at {h M r N : ℕ} {D : ℚ} {A : ℕ → ℚ} {ρ w : ℝ}
    (hh : 0 < h) (hm : 0 < M) (hM : Even M)
    (hN : 0 < N) (hdv : M*h ∣ N) (hD : 1 < |D|) (ht : (ρ:ℂ)^N = (D:ℂ)⁻¹)
    (hρ : 0 < ρ) (h₁ : ρ < 1) (hrat : ∃ c : ℚ, ((ρ:ℂ)^h)^2 = c)
    (hA : OnResidue h N r A) (hw : IsAlgebraic ℚ w)
    (hs : HasSum (term 1 D N A) (w * Real.pi))
    (active : ∀ α : ℂ, α^N = (D:ℂ)⁻¹ → rawWeight N A α ≠ 0 →
      α^(M*h) = (ρ:ℂ)^(M*h))
    (z : ℂ) (hz : IsPrimitiveRoot z (M*h)) (q : ℂ) (hq : q^(M*h) = 1)
    (hpeak : 0 < ‖coeff (M*h) N (r%h) A ρ z q‖)
    (L : ℝ) (hmax : ∀ x : ℂ, x^(M*h) = 1 → ‖coeff (M*h) N (r%h) A ρ z x‖ ≤ L)
    (g : ℕ)  (σ : RadAut) (hσ : σ q = z^g) :
    ∃ b d : ℕ → ℝ, |b g| = ‖coeff (M*h) N (r%h) A ρ z q‖ ∧
      (∀ i, |b i| ≤ L) ∧ (∀ i, |d i| ≤ L) ∧
      (∀ i : ℕ, b i ≠ 0 → i%h = g%h) ∧ (∀ i : ℕ, d i ≠ 0 → (i+g)%h = 0) ∧
      HasSum (fun i : ℕ => (b i + d i)*ρ^i / (i:ℝ)) 0 := by
  classical
  have hn := Nat.mul_pos hm hh
  let X := coeff (M*h) N (r%h) A ρ z
  have hqM := (rational_line hρ hh hm hM hrat hA hz hq).1 (norm_pos_iff.mp hpeak)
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
  refine ⟨B σ,B (τ.trans σ),?_,hle σ,hle (τ.trans σ),?_,?_,?_⟩
  · rw [habs,← hσ,σ.symm_apply_apply]
  · intro i hi
    apply residue_index hh hm hz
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
    simpa using residue_index hh hm hz h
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

/-- The vector at the frequencies 1+h*j, including the common scale in the filter. -/
def grid (M h N : ℕ) (A : ℕ → ℚ) (ρ : ℝ) (z : ℂ) (j : ℕ) :=
  coeff (M*h) N (1%h) A ρ z (z^(1+h*j))

/-- Sharp constants at the four retained radices, with the general ceiling elsewhere. -/
def paperC (U V : ℕ) :=
  if V = 1 ∧ (U = 2 ∨ U = 3) then 4 else
  if U = 4 ∧ V = 3 then 8 else FourierTail.C U V

theorem retained_constants :
    (paperC 2 1, paperC 3 1, paperC 3 2, paperC 4 3) = (4,4,6,8) := by decide +kernel

open Finset

theorem paper_fourier {U V M h N K D : ℕ} {B : ℚ} {A : ℕ → ℚ} {ρ w : ℝ}
    (hv : 0 < V) (hu : V < U) (hh : 0 < h) (hm : 0 < M) (hM : Even M)
    (hdK : K ∣ M) (hK : K.Coprime h)
    (hlargest : ∀ g, g ∣ M → g.Coprime h → g ∣ K)
    (hN : 0 < N) (hdv : M*h ∣ N) (hB : 1 < |B|) (ht : (ρ:ℂ)^N = (B:ℂ)⁻¹)
    (hρ : 0 < ρ) (h₁ : ρ < 1) (hr : (ρ^h)^2 = (V:ℝ)/U)
    (hA : OnResidue h N (↑(1:ℕ)) A) (hw : IsAlgebraic ℚ w)
    (hs : HasSum (term 1 B N A) (w * Real.pi))
    (active : ∀ α : ℂ, α^N = (B:ℂ)⁻¹ → rawWeight N A α ≠ 0 →
      α^(M*h) = (ρ:ℂ)^(M*h))
    {z : ℂ} (hz : IsPrimitiveRoot z (M*h))
    (hnz : ∃ j < M, grid M h N A ρ z j ≠ 0)
    (hd : #{k ∈ Finset.range M | dft M (z^h) (grid M h N A ρ z) k ≠ 0} ≤ D) :
    h < paperC U V * K ∧
    K*h^2 ≤ D * ∑ g ∈ K.divisors, (K/g).totient * min (h^2) (paperC U V ^ 2*g^2) := by
  classical
  have hn := Nat.mul_pos hm hh
  have hrat : ∃ c : ℚ, ((ρ:ℂ)^h)^2 = c := by
    refine ⟨(V:ℚ)/U,?_⟩
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,hr,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_natCast,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  have hz' := hz.pow_of_dvd hh.ne' (dvd_mul_left h M)
  rw [Nat.mul_div_cancel _ hh] at hz'
  let X := coeff (M*h) N (1%h) A ρ z
  obtain ⟨j₀,_,hj₀⟩ := hnz
  let S := circle (M*h) 1 z
  have mem (x : ℂ) : x ∈ S ↔ x^(M*h) = 1 := by simpa [S] using circle_mem hn one_ne_zero hz x
  have hjroot : z^(1+h*j₀) ∈ S := by
    rw [mem,← pow_mul,Nat.mul_comm _ (M*h),pow_mul,hz.pow_eq_one,one_pow]
  obtain ⟨q,hq',hmax'⟩ := Finset.exists_max_image S (fun x : ℂ => ‖X x‖) ⟨_,hjroot⟩
  have hq := (mem q).mp hq'
  have hpeak : 0 < ‖X q‖ := (norm_pos_iff.mpr hj₀).trans_le (hmax' _ hjroot)
  have hmax (x : ℂ) (hx : x^(M*h) = 1) : ‖X x‖ ≤ ‖X q‖ := hmax' x ((mem x).mpr hx)
  have hqM := (rational_line hρ hh hm hM hrat hA hz hq).1 (norm_pos_iff.mp hpeak)
  rw [pow_one] at hqM
  have hz0 := hz.ne_zero hn.ne'
  have hdiv : (q/z)^M = 1 := by rw [div_pow,hqM,div_self (pow_ne_zero M hz0)]
  let _ : NeZero M := ⟨hm.ne'⟩
  obtain ⟨i,hi,hei⟩ := hz'.eq_pow_of_pow_eq_one hdiv
  have eq : z^(1+h*i) = q := by
    rw [pow_add,pow_one,pow_mul,hei]
    field_simp
  have epeak : ‖grid M h N A ρ z i‖ = ‖X q‖ := by unfold grid X; rw [eq]
  have root (j : ℕ) : (z^(1+h*j))^(M*h) = 1 := by
    rw [← pow_mul,Nat.mul_comm _ (M*h),pow_mul,hz.pow_eq_one,one_pow]
  have h4 : 4 ≤ paperC U V := by
    unfold paperC
    split
    · exact le_rfl
    split
    · decide
    exact (C_bounds hv hu).1
  refine estimate hm hz' hh (Nat.pos_of_dvd_of_pos hdK hm) hdK hK h4 hd hi
    (by rw [epeak]; exact hpeak) (fun j _ => (hmax _ (root j)).trans_eq epeak.symm) ?_
  intro j _ hsmall
  rw [epeak]
  by_cases h0 : grid M h N A ρ z j = 0
  · rw [h0,norm_zero]
    have hg : 0 < divisorAt K h j := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hdK hm)
    have hx : 0 < ‖X q‖ := hpeak
    have hC : 0 < paperC U V := by omega
    positivity
  have hp : 0 < ‖X (z^(1+h*j))‖ := norm_pos_iff.mpr h0
  obtain ⟨g,σ,hg,hgn,hσ,_⟩ := freq_transport hn hz (root j)
  have hgm := (rational_line hρ hh hm hM hrat hA hz (root j)).1 h0
  obtain ⟨hgm',hgh⟩ := freq_size hh hm (Nat.coprime_one_left _) hz hgm σ hσ hgn
  have he := transported_gcd hn hz σ hσ hgn
  have hge : g = divisorAt K h j := by
    exact Nat.dvd_antisymm (Nat.dvd_gcd (hlargest g hgm' hgh)
      (he ▸ Nat.gcd_dvd_right _ _)) (by
        rw [he]
        exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans
          (hdK.trans (dvd_mul_right _ _))) (Nat.gcd_dvd_right _ _))
  rw [← hge] at hsmall ⊢
  obtain ⟨b,d,hb,hbm,hdm,hbs,hds,hsum⟩ :=
    frequency_at hh hm hM hN hdv hB ht hρ h₁ hrat hA hw hs active z hz _
      (root j) hp ‖X q‖ hmax g σ hσ
  have hbnd := pair_row hρ h₁ hg hsmall hbm hbs hds hsum
  change ‖X (z^(1+h*j))‖ < _
  rw [← hb]
  have hpeak' : 0 < ‖X q‖ := hpeak
  unfold paperC
  split
  · rename_i hc
    have hu2 : (2:ℝ)*V ≤ U := by exact_mod_cast (show 2*V ≤ U by omega)
    have hu0 : (0:ℝ) < U := by exact_mod_cast hv.trans hu
    have hx : (ρ^h)^2 ≤ 1/2 := by rw [hr]; field_simp; linarith
    simpa only [Nat.cast_ofNat] using Small.row_four hρ h₁ hg hsmall hpeak' hx
      (fun i => hbm _) (fun i => hdm _) hbnd
  · have hx := dyadic_bound hv hu ((K_spec hv hu _).mp le_rfl) hr
    have hl : FourierTail.C U V ≤ (if U = 4 ∧ V = 3 then 8 else FourierTail.C U V) := by
      split
      · rename_i e
        rw [e.1,e.2]
        decide +kernel
      · exact le_rfl
    exact row_bound hρ h₁ hg hsmall hpeak' hx (C_iff.mp hl).2
      (fun i => hbm _) (fun i => hdm _) hbnd

/-- Endpoint formulation for any coefficient vector with the filter's common normalization. -/
theorem endpoint_form {M : ℕ} (a H : ℕ → ℂ) (t b η : ℂ)
    (ht : t ≠ 0) (hb : b ≠ 0)
    (h : ∀ j < M, a j = t * (H j * b^j)) :
    ((∃ j < M, a j ≠ 0) ↔ ∃ j < M, H j ≠ 0) ∧
    ∀ k, dft M η a k ≠ 0 ↔ ∑ j ∈ range M, H j * (b * η^k)^j ≠ 0 := by
  constructor
  · constructor
    · rintro ⟨j,hj,hne⟩
      exact ⟨j,hj,fun e => hne (by rw [h j hj,e,zero_mul,mul_zero])⟩
    · rintro ⟨j,hj,hne⟩
      exact ⟨j,hj,by rw [h j hj]; exact mul_ne_zero ht (mul_ne_zero hne (pow_ne_zero _ hb))⟩
  intro k
  have he : dft M η a k = t * ∑ j ∈ range M, H j * (b * η^k)^j := by
    rw [dft,mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    rw [h j (mem_range.mp hj),mul_pow,← pow_mul,Nat.mul_comm j k,pow_mul]
    ring
  rw [he,mul_ne_zero_iff]
  exact and_iff_right ht

end BBP.Prime13
end

#print axioms BBP.GridEstimate.inversion
#print axioms BBP.GridEstimate.parseval
#print axioms BBP.GridEstimate.support
#print axioms BBP.GridEstimate.multiplicities
#print axioms BBP.GridEstimate.estimate
#print axioms BBP.Prime13.retained_constants
#print axioms BBP.Prime13.paper_fourier
#print axioms BBP.Prime13.endpoint_form
