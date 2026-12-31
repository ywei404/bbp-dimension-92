import Coord
import ZeroExclude

/-! The coordinate test is independent of all repeated frequencies, and
the canonical Fourier expansion applies to the entire periodic sequence. -/
noncomputable section
namespace BBP.Second
open BBP.Prime13 BBP.Transform BBP.Mix BBP.Grid BBP.Analytic Finset
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000

variable {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem eliminate (a b : ι → ℂ)
    (he : ∀ n : ℕ, 0 < n → ∑ i, b i * a i ^ n = 0) (S : Finset ℂ)
    (n : ℕ) (hn : 0 < n) :
    ∑ i, b i * a i ^ n * (∏ c ∈ S, (a i - c)) = 0 := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simpa using he n hn
  | @insert c S h ih =>
    have hi : (∑ i, b i * a i ^ (n+1) * ∏ t ∈ S, (a i-t)) -
        c*(∑ i, b i * a i ^ n * ∏ t ∈ S, (a i-t)) = 0 := by
      rw [ih (n+1) (by omega),ih n hn,mul_zero,sub_zero]
    rw [← hi,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Finset.prod_insert h,pow_succ]
    ring

private theorem power_zero (a b : ι → ℂ)
    (he : ∀ n : ℕ, 0 < n → ∑ i, b i * a i ^ n = 0)
    (F : ℂ →ₗ[ℚ] ℂ) (n : ℕ) (hn : 0 < n) : ∑ i, F (b i) * a i ^ n = 0 := by
  classical
  let S := Finset.univ.image a
  have mem (i : ι) : a i ∈ S := mem_image_of_mem a (mem_univ i)
  rw [← sum_fiberwise_of_maps_to (t := S) (g := a) (fun i _ => mem i)]
  refine sum_eq_zero ?_
  intro c _
  by_cases hc : c = 0
  · refine sum_eq_zero fun i hi => ?_
    rw [(mem_filter.mp hi).2,hc,zero_pow hn.ne',mul_zero]
  have hz := eliminate a b he (S.erase c) 1 (by decide)
  rw [← sum_filter_of_ne (p := fun i => a i = c)] at hz
  · have hg : (∑ i ∈ univ.filter (fun i => a i = c), b i) *
        (c * (∏ t ∈ S.erase c, (c-t))) = 0 := by
      rw [Finset.sum_mul,← hz]
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2,pow_one,mul_assoc]
    have hp : (∏ t ∈ S.erase c, (c-t)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun t ht => sub_ne_zero.mpr (mem_erase.mp ht).1.symm)
    have hsum := (mul_eq_zero.mp hg).resolve_right (mul_ne_zero hc hp)
    calc
      _ = F (∑ i ∈ univ.filter (fun i => a i = c), b i) * c ^ n := by
        rw [map_sum,Finset.sum_mul]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
      _ = 0 := by rw [hsum,map_zero,zero_mul]
  · intro i _ hi
    by_contra h
    exact hi (mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_erase.mpr ⟨h,mem i⟩) (sub_self _)))

theorem power_unique (a b : ι → ℂ) (c e : κ → ℂ)
    (he : ∀ n : ℕ, 0 < n → ∑ i, b i*a i^n = ∑ i, e i*c i^n)
    (F : ℂ →ₗ[ℚ] ℂ) (n : ℕ) (hn : 0 < n) :
    ∑ i, F (b i)*a i^n = ∑ i, F (e i)*c i^n := by
  have h := power_zero (Sum.elim a c) (Sum.elim b (fun i => -e i)) (by
    intro k hk
    simp [Fintype.sum_sum_type,neg_mul,he k hk]) F n hn
  simpa [Fintype.sum_sum_type,neg_mul,← sub_eq_add_neg,sub_eq_zero] using h

variable {f : ℕ → ℂ} {x : ℂ} {N : ℕ} {z t : ℂ} {B : ℚ} {A : ℕ → ℚ}

theorem Cert.test (hf : Cert f x) (a w : ι → ℂ)
    (he : ∀ n : ℕ, 0 < n → f n = ∑ i, w i*a i^n) (F : ℂ →ₗ[ℚ] ℂ) :
    HasSum (fun n : ℕ => (∑ i, F (w i)*a i^n)/(n:ℂ)^2) (F x * (Real.pi:ℂ)^2) := by
  obtain ⟨κ,K,c,e,hg,hs⟩ := hf
  apply (hs F).congr_fun
  intro n
  by_cases h0 : n = 0
  · simp [h0]
  rw [power_unique c e a w (fun k hk => (hg k hk).symm.trans (he k hk)) F n
    (Nat.pos_of_ne_zero h0)]

theorem Cert.transform (hf : Cert f x) (a w : ι → ℂ)
    (he : ∀ n : ℕ, 0 < n → f n = ∑ i, w i*a i^n) (F : ℂ →ₗ[ℚ] ℂ) :
    Cert (fun n => ∑ i, F (w i)*a i^n) (F x) :=
  ⟨ι,inferInstance,a,fun i => F (w i),fun _ _ => rfl,fun G => hf.test a w he (G.comp F)⟩

theorem Cert.sum (hf : Cert f x) :
    HasSum (fun n : ℕ => f n/(n:ℂ)^2) (x*(Real.pi:ℂ)^2) := by
  obtain ⟨κ,K,c,e,hg,hs⟩ := hf
  apply (hs LinearMap.id).congr_fun
  intro n
  by_cases h0 : n = 0
  · simp [h0]
  rw [hg n (Nat.pos_of_ne_zero h0)]
  rfl

theorem raw_inv (hn : 0 < N) (hz : IsPrimitiveRoot z N) (ht : t ≠ 0)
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


theorem spectrum (hn : 0 < N) (hz : IsPrimitiveRoot z N) (ht : t^N = (B:ℂ)⁻¹)
    (ht0 : t ≠ 0) (hp : Period A N B) (n : ℕ) (h : 0 < n) :
    (A n:ℂ) = ∑ i : Fin N, (-rawWeight N A (t*z^i.val)) * (t*z^i.val)^n := by
  let l := (n-1)/N
  let j := (n-1)%N+1
  have hj : j ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, Nat.mod_lt (n-1) hn⟩
  have en : n = j + l*N := by
    dsimp [j,l]
    rw [Nat.mul_comm ((n-1)/N) N]
    have := Nat.mod_add_div (n-1) N
    omega
  have f := raw_inv hn hz ht0 A hj
  rw [en,hp.iterate l j (mem_Icc.mp hj).1,Rat.cast_div,Rat.cast_pow,
    div_eq_mul_inv,← inv_pow,show (A j:ℂ) = -(∑ i ∈ range N, rawWeight N A (t*z^i)*(t*z^i)^j)
      by rw [f,neg_neg],← Fin.sum_univ_eq_sum_range,← sum_neg_distrib,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have e : (t*z^i.val)^N = (B:ℂ)⁻¹ := by
    rw [mul_pow,ht,← pow_mul,Nat.mul_comm i.val N,pow_mul,hz.pow_eq_one,one_pow,mul_one]
  rw [pow_add _ j (l*N),Nat.mul_comm l N,pow_mul _ N l,e]
  ring

#print axioms spectrum
#print axioms Cert.transform
end BBP.Second
end
