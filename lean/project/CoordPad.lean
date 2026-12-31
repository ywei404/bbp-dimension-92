import SpectrumCoord
/-! Coordinate tests and dilations in either direction. -/
noncomputable section
namespace BBP.Second
open BBP.Transform BBP.Analytic BBP.Mix BBP.Prime13 BBP.Grid Finset
set_option maxHeartbeats 1750000
set_option maxRecDepth 8192
variable {m N : ℕ} {B : ℚ} {A : ℕ → ℚ} {x : ℂ}

private def stretch (m : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if m ∣ n then (m:ℂ)^2*f (n/m) else 0

private theorem stretch_sum (hm : 0 < m) (f : ℕ → ℂ) :
    HasSum (fun n : ℕ => stretch m f n / (n:ℂ)^2) x ↔
    HasSum (fun n : ℕ => f n / (n:ℂ)^2) x := by
  have hi : Function.Injective (fun n : ℕ => m*n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  have hz : ∀ j ∉ Set.range (fun n : ℕ => m*n), stretch m f j / (j:ℂ)^2 = 0 := by
    intro j hj
    have nd : ¬ m ∣ j := fun ⟨k,h⟩ => hj ⟨k,h.symm⟩
    simp [stretch,nd]
  rw [← hi.hasSum_iff hz]
  have he : (fun n : ℕ => stretch m f n / (n:ℂ)^2) ∘ (fun n : ℕ => m*n) =
      fun n : ℕ => f n / (n:ℂ)^2 := by
    funext n
    simp only [Function.comp_apply,stretch,ite_eq_left (dvd_mul_right m n),
      Nat.mul_div_cancel_left _ hm,Nat.cast_mul,mul_pow]
    rw [mul_div_mul_left _ _ (by positivity : (m:ℂ)^2 ≠ 0)]
  rw [he]

private theorem roots_sum {z t a : ℂ} (hm : 0 < m) (hz : IsPrimitiveRoot z m)
    (ht : t^m = a) (n : ℕ) :
    ∑ j : Fin m, (t*z^j.val)^n = if m ∣ n then (m:ℂ)*a^(n/m) else 0 := by
  have eq (j : ℕ) : (t*z^j)^n = t^n*(z^n/z^0)^j := by
    rw [mul_pow,← pow_mul z j n,Nat.mul_comm j n,pow_mul,pow_zero,div_one]
  simp only [eq,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range,orthogonality hm hz,Nat.zero_mod]
  split
  next h =>
    have hd := Nat.dvd_of_mod_eq_zero h
    rw [ite_eq_left hd,← ht,← pow_mul,Nat.mul_div_cancel' hd,mul_comm]
  next h => rw [ite_eq_right (mt Nat.mod_eq_zero_of_dvd h),mul_zero]

theorem Cert.pad_iff (hm : 0 < m) (hn : 0 < N) (hb : 1 < |B|)
    (hp : Period A N B) :
    Cert (fun n => (pad 2 m A n : ℂ)) x ↔ Cert (fun n => (A n:ℂ)) x := by
  let z := Complex.exp (2*Real.pi*Complex.I/N)
  have hz : IsPrimitiveRoot z N := Complex.isPrimitiveRoot_exp _ hn.ne'
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (B:ℂ)⁻¹ hn
  have ht0 := (grid_inside hn hb hz ht).1
  let y := Complex.exp (2*Real.pi*Complex.I/m)
  have hy : IsPrimitiveRoot y m := Complex.isPrimitiveRoot_exp _ hm.ne'
  let a (i : Fin N) := t*z^i.val
  let w (i : Fin N) := -rawWeight N A (a i)
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (a i) hm
  let b (ij : Fin N × Fin m) := r ij.1 * y^ij.2.val
  let v (ij : Fin N × Fin m) := (m:ℂ)*w ij.1
  have eq (F : ℂ →ₗ[ℚ] ℂ) (n : ℕ) :
      (∑ ij, F (v ij)*b ij^n) = stretch m (fun j => ∑ i, F (w i)*a i^j) n := by
    rw [Fintype.sum_prod_type]
    have hf (i : Fin N) : F ((m:ℂ)*w i) = m*F (w i) := by
      simpa [Algebra.smul_def] using F.map_smul (m:ℚ) (w i)
    simp only [v,b,hf,← Finset.mul_sum,roots_sum hm hy (hr _)]
    unfold stretch
    split <;> rename_i h
    · rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    · simp
  have orig (n : ℕ) (h : 0 < n) : (A n:ℂ) = ∑ i, w i*a i^n :=
    spectrum hn hz ht ht0 hp n h
  have hpad (n : ℕ) (h : 0 < n) : (pad 2 m A n:ℂ) = ∑ ij, v ij*b ij^n := by
    rw [show (∑ ij, v ij*b ij^n) = stretch m (fun j => ∑ i, w i*a i^j) n from eq LinearMap.id n]
    unfold stretch pad
    split
    next hdiv =>
      rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,orig _ (Nat.div_pos (Nat.le_of_dvd h hdiv) hm)]
    next => exact Rat.cast_zero
  constructor
  · intro h
    refine ⟨Fin N,inferInstance,a,w,orig,?_⟩
    intro F
    apply (stretch_sum hm _).mp
    exact (h.test b v hpad F).congr_fun fun n => by rw [eq]
  · intro h
    refine ⟨Fin N × Fin m,inferInstance,b,v,hpad,?_⟩
    intro F
    simp_rw [eq]
    exact (stretch_sum hm _).mpr (h.test a w orig F)

#print axioms Cert.pad_iff
end BBP.Second
end

