import I180All

/-! # Lemma 16. Frobenius projection without a grid or a rank certificate.

The exponent and its sign are supplied by the same rational automorphism.
There is no restriction to a list of radices, a list of primes, or a set of
tested rows. The columns are the shifts of the reduced polynomial.
-/
noncomputable section
namespace BBP.Upper.QReduction
open Finset BBP.Upper.Mod BBP.Upper.Frob BBP.Prime13 BBP.Coordinates
open BBP.Prime13.Small.Orbit BBP.Upper.Endpoint
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

variable (c : Cert)

/-- The quadratic character is specified by its action on the square root. -/
def HasAction (a : ℝ) (z : ℂ) (u : ℕ) (χ : ℤ) : Prop :=
  ∃ τ : ℂ ≃ₐ[ℚ] ℂ, τ z = z^u ∧
    τ ((a:ℂ)⁻¹^c.h) = (χ:ℂ) * ((a:ℂ)⁻¹^c.h)

def positiveMatrix [Fact c.q.Prime] (u : Fin c.r → ℕ) (χ : Fin c.r → ℤ)
    (Q : ℕ → ZMod c.q) : Matrix (Fin c.r) (Fin c.D) (ZMod c.q) :=
  Matrix.of fun i j => ∑ k ∈ range (2*c.E), c.column Q j k *
    Frob.coeff c.q (2*c.h*c.E) c.h c.E c.U c.V (u i) (u i / 2) (χ i) k

theorem positive_apply [Fact c.q.Prime] (u : Fin c.r → ℕ) (χ : Fin c.r → ℤ)
    (Q : ℕ → ZMod c.q) (v : Fin c.D → ZMod c.q) (i : Fin c.r) :
    (positiveMatrix c u χ Q).mulVec v i =
      ∑ k ∈ range (2*c.E), c.combine Q v k *
        Frob.coeff c.q (2*c.h*c.E) c.h c.E c.U c.V (u i) (u i / 2) (χ i) k := by
  simp only [Matrix.mulVec,dotProduct,positiveMatrix,Matrix.of_apply,Cert.combine,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro k _
  refine sum_congr rfl ?_
  intro j _
  ring

private theorem denominator_open {T : Type*} [CommRing T]
    (c : Cert) (hd : ¬ c.q ∣ c.U^c.E - c.V^c.E)
    (h : ∀ n : ℕ, ¬ c.q ∣ n → IsUnit (n:T))
    (ρ : T) (hr : (c.U:T)*ρ^(2*c.h) = c.V) (hu : c.V < c.U) :
    IsUnit (1 - ρ^(2*c.h*c.E)) := by
  have hm : c.V^c.E ≤ c.U^c.E := Nat.pow_le_pow_left hu.le _
  have hunit := h _ hd
  rw [Nat.cast_sub hm,Nat.cast_pow,Nat.cast_pow,← hr,mul_pow,← pow_mul,← mul_one_sub] at hunit
  exact isUnit_of_mul_isUnit_right hunit

private theorem positive_logs [Fact (Nat.Prime c.q)]
    {F R T κ : Type} [Field F] [CommRing R] [CommRing T]
    [IsDomain T] [Algebra (ZMod (c.q*c.q)) R] [Fintype κ]
    (b : Module.Basis κ (ZMod (c.q*c.q)) R) (g : T →+* R) (f : R →+* F)
    (ι : T →+* ℂ) (hι : Function.Injective ι)
    (p : ZMod c.q →+* F) (hq : Odd c.q)
    (hn : 0 < 2*c.h*c.E) (hcop : c.q.Coprime (2*c.h*c.E))
    (hU : ¬ c.q ∣ c.U) (hV : ¬ c.q ∣ c.V)
    (x ρ Z w : T) (hbase : x*(c.V:T) = c.U)
    (hz : IsPrimitiveRoot (f (g Z)) (2*c.h*c.E))
    (hx : x*ρ^(2*c.h) = 1) (hZ : Z^(2*c.h*c.E) = 1)
    (hw : w*(1-ρ^(2*c.h*c.E)) = 1)
    (hgen : ∀ A : Subring R, g ρ ∈ A → g Z ∈ A → ∀ t : R, t ∈ A)
    (Q : ℕ → ZMod c.q) (v : Fin c.D → ZMod c.q)
    (t : ℝ) (ht : ι ρ = t) (L : ℕ → ℚ)
    (he : logs c.E c.h t (ι Z) L ∈ piAlg)
    (hL : ∀ k ∈ range (2*c.E), ∃ y : T, ι y = (L k:ℂ) ∧ f (g y) = p (c.combine Q v k))
    (u : Fin c.r → ℕ) (χ : Fin c.r → ℤ) (hu : ∀ i, Odd (u i))
    (hact : ∀ i, HasAction c t (ι Z) (u i) (χ i)) :
    (positiveMatrix c u χ Q).mulVec v = 0 := by
  let s := x*ρ^c.h
  have hs : s*ρ^c.h = 1 := by
    rw [show s = x*ρ^c.h from rfl,mul_assoc,← sq,← pow_mul,Nat.mul_comm c.h 2,hx]
  have hsC : ι s = (ι ρ)⁻¹^c.h := by
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_pow,← map_mul,hs,map_one]
  have hsF : f (g s) * f (g ρ)^c.h = 1 := by
    rw [← map_pow,← map_mul,← map_pow,← map_mul,hs,map_one,map_one]
  have hd : 0 < c.V := Nat.pos_of_ne_zero (by intro h; apply hV; rw [h]; exact dvd_zero _)
  have hsq : (ι s)^2 = (((c.U:ℚ)/c.V:ℚ):ℂ) := by
    have hh : s^2 = x := by
      rw [sq,show s = x*ρ^c.h from rfl]
      calc
        _ = x * (s*ρ^c.h) := by unfold s; ring
        _ = x := by rw [hs,mul_one]
    rw [← map_pow,hh,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
      eq_div_iff (by positivity : (c.V:ℂ) ≠ 0),← map_natCast ι,← map_mul,hbase,map_natCast]
  have hsA : IsAlgebraic ℚ (ι s) := rad_alg (by decide : 0 < 2) hsq
  have hrA : IsAlgebraic ℚ (ι ρ) := by
    have hh : 0 < c.h := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    apply IsAlgebraic.of_pow hh
    rw [inv_pow] at hsC
    simpa only [hsC,inv_inv] using hsA.inv
  obtain ⟨a,ha,heq⟩ := he
  have hv : (∑ j ∈ range (2*c.h*c.E), logWeight c.E c.h L (ι s) (ι Z) j *
      Complex.log (1 - ι ρ * ι Z^j)) = (a/Complex.I) * (Real.pi * Complex.I) := by
    rw [hsC,ht,show 2*c.h*c.E = 2*c.E*c.h by ring]
    change logs c.E c.h t (ι Z) L = _
    rw [heq]
    field_simp [Complex.I_ne_zero]
  have ha' : IsAlgebraic ℚ (a/Complex.I) := by
    rw [div_eq_mul_inv]
    exact ha.mul RadicalSlice.alg_I.inv
  funext j
  rw [positive_apply,Pi.zero_apply]
  obtain ⟨τ,hτ,hτs⟩ := hact j
  rw [← ht,← hsC] at hτs
  obtain ⟨B,W,A,hA,hB⟩ := positive_products baker_verified τ ι hι (f.comp g) p hn
    ρ Z w s hZ hw hrA hsA hτ (χ j) hτs L (c.combine Q v) hL
    (a/Complex.I) ha' hv
  have hodd : u j = 2*(u j/2)+1 := by obtain ⟨k,hk⟩ := hu j; omega
  refine finite_row b g f p hq hn hcop rfl hodd c.U c.V hU hV (f (g s))
    x ρ Z w hbase hz hsF hx hZ hw hgen (c.combine Q v) (χ j) B W A ?_ hB
  intro k hk
  rw [map_intCast]
  exact hA k hk

private theorem open_rows (c : Cert) [Fact (Nat.Prime c.q)] {a : ℝ} {z : ℂ}
    (d : Realization c a z) (ha : ((a:ℂ)⁻¹)^(2*c.h) = (((c.U:ℚ)/c.V:ℚ):ℂ))
    (hz : IsPrimitiveRoot z (2*c.E*c.h))
    (hq : Odd c.q) (hn : 0 < 2*c.h*c.E) (hcop : c.q.Coprime (2*c.h*c.E))
    (hU : ¬ c.q ∣ c.U) (hV : ¬ c.q ∣ c.V) (hv : 0 < c.V ∧ c.V < c.U)
    (hd : ¬ c.q ∣ c.U^c.E - c.V^c.E)
    (Q : ℕ → ZMod c.q) (v : Fin c.D → ZMod c.q)
    (L : ℕ → ℚ) (hL : logs c.E c.h a z L ∈ piAlg)
    (w : ℕ → localRing c.q)
    (hC : ∀ k, (localRing c.q).subtype (w k) = L k)
    (hF : ∀ k, res c.q (w k) = c.combine Q v k)
    (u : Fin c.r → ℕ) (χ : Fin c.r → ℤ) (hu' : ∀ i, Odd (u i))
    (hact : ∀ i, HasAction c a z (u i) (χ i)) :
    (positiveMatrix c u χ Q).mulVec v = 0 := by
  have ho := hu'
  let us := u
  let _ := d.fieldF
  let _ := d.ringR
  let _ := d.ringT
  let _ := d.domT
  let _ := d.algR
  let _ := d.finiteK
  have hu := hv.1.trans hv.2
  have hr : (c.U:d.T) * d.ρ^(2*c.h) = c.V := by
    apply d.hι
    rw [map_mul,map_natCast,map_pow,d.radius,map_natCast,mul_comm]
    have hi := congrArg (fun x : ℂ => x⁻¹) ha
    simp only [inv_pow,inv_inv,Rat.cast_div,Rat.cast_natCast,inv_div] at hi
    exact (eq_div_iff (by positivity : (c.U:ℂ) ≠ 0)).mp hi
  obtain ⟨u,hu'⟩ := (d.units _ hV).exists_right_inv
  let x := (c.U:d.T) * u
  have hbase : x * (c.V:d.T) = c.U := by
    unfold x
    rw [mul_assoc,mul_comm u,hu',mul_one]
  have hx : x * d.ρ^(2*c.h) = 1 := by
    unfold x
    rw [mul_right_comm,hr,hu']
  obtain ⟨b,hb⟩ := (denominator_open c hd d.units d.ρ hr hv.2).exists_right_inv
  rw [mul_comm] at hb
  have hZ : d.Z^(2*c.h*c.E) = 1 := by
    apply d.hι
    rw [map_pow,d.phase,map_one,show 2*c.h*c.E = 2*c.E*c.h by ring,hz.pow_eq_one]
  refine positive_logs c d.b d.g d.f d.ι d.hι d.p hq hn hcop hU hV
    x d.ρ d.Z b hbase d.hz hx hZ hb d.hgen Q v a d.radius L ?_ ?_ us χ ho ?_
  · rwa [d.phase]
  · intro k _
    obtain ⟨y,hy,hy'⟩ := simultaneous d.ι (d.f.comp d.g) d.p d.units (w k)
    rw [hC] at hy
    rw [hF] at hy'
    exact ⟨y,hy,hy'⟩
  · rwa [d.phase]

open Polynomial Module

/-- A monic complementary factor has q-integral coefficients, for every q not dividing V. -/
theorem monic_local {q U V E : ℕ} [Fact q.Prime] (hV : ¬ q ∣ V)
    (he : 0 < E) (Q : ℚ[X]) (hm : Q.Monic)
    (hd : Q ∣ X^(2*E) - C (((U:ℚ)/V)^E)) :
    ∃ W : (localRing q)[X], W.map (localRing q).subtype = Q := by
  have hv : 0 < V := Nat.pos_of_ne_zero (by intro h; apply hV; rw [h]; exact dvd_zero _)
  let P : ℤ[X] := X^(2*E) - C (((U:ℤ)*V)^E)
  have hp : P.Monic := monic_X_pow_sub_C _ (by positivity)
  have hs : (X^(2*E) - C (((U:ℚ)/V)^E)).scaleRoots (V:ℚ) = P.map (algebraMap ℤ ℚ) := by
    unfold P
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
    ext i
    rw [coeff_scaleRoots,natDegree_X_pow_sub_C,coeff_sub,coeff_sub,coeff_X_pow,coeff_C,coeff_C]
    by_cases e : i = 0
    · subst i
      have hh : 2*E ≠ 0 := by positivity
      simp only [ite_eq_right (Ne.symm hh),zero_sub,Nat.sub_zero,
        _root_.map_pow,_root_.map_mul,_root_.map_natCast]
      rw [neg_mul,ite_eq_left trivial,ite_eq_left trivial,pow_mul,← mul_pow]
      congr 2
      field_simp
    by_cases a : i = 2*E
    · rw [ite_eq_right e, ite_eq_right e,ite_eq_left a,a,Nat.sub_self,pow_zero,mul_one]
    · simp [e,a]
  have hd' := scaleRoots_dvd _ _ (r:=(V:ℚ)) hd
  rw [hs] at hd'
  obtain ⟨A,hA⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hp hd'
  rw [leadingCoeff_scaleRoots,hm.leadingCoeff,map_one,mul_one] at hA
  obtain ⟨v,hv',_⟩ := lift_fraction 1 V (mt (ZMod.natCast_eq_zero_iff _ _).mp hV)
  rw [Int.cast_one,one_div] at hv'
  let B := A.map (algebraMap ℤ (localRing q))
  have hb : B.map (localRing q).subtype = Q.scaleRoots (V:ℚ) := by
    rw [← hA]
    unfold B
    rw [Polynomial.map_map]
    congr 1
  have hl : (localRing q).subtype B.leadingCoeff ≠ 0 := by
    rw [← leadingCoeff_map_of_injective (show Function.Injective (localRing q).subtype
      from fun _ _ h => Subtype.ext h),hb,leadingCoeff_scaleRoots,hm.leadingCoeff]
    exact one_ne_zero
  refine ⟨B.scaleRoots v,?_⟩
  rw [map_scaleRoots _ _ _ hl,hb,hv',← scaleRoots_mul,mul_inv_cancel₀ (by positivity),scaleRoots_one]

/-- Each row is reduced at the same prime. The dimension bound uses the full kernel. -/
theorem paper_nullity [Fact c.q.Prime]
    (hv : 0 < c.V ∧ c.V < c.U) (hh : 0 < c.h) (he : 0 < c.E)
    (hq : Odd c.q) (hcop : c.q.Coprime (2*c.h*c.E))
    (hU : ¬ c.q ∣ c.U) (hV : ¬ c.q ∣ c.V) (hd : ¬ c.q ∣ c.U^c.E - c.V^c.E)
    (a : ℝ) (z : ℂ) (ha : ((a:ℂ)⁻¹)^(2*c.h) = (((c.U:ℚ)/c.V:ℚ):ℂ))
    (hz : IsPrimitiveRoot z (2*c.E*c.h))
    (Q : ℚ[X]) (hm : Q.Monic) (hQ : Q ∣ X^(2*c.E) - C (((c.U:ℚ)/c.V)^c.E))
    (u : Fin c.r → ℕ) (χ : Fin c.r → ℤ) (hu : ∀ i, Odd (u i))
    (hact : ∀ i, HasAction c a z (u i) (χ i)) :
    finrank ℚ ↥(Submodule.comap (model c.E c.h c.D a z Q) piAlg) ≤
      finrank (ZMod c.q) ↥(positiveMatrix c u χ (reduced c.q Q)).mulVecLin.ker := by
  have hu0 := hv.1.trans hv.2
  have ha' : (c.U:ℂ)*(a:ℂ)^(2*c.h) = c.V := by
    have e := congrArg (fun x : ℂ => x⁻¹) ha
    simp only [inv_pow,inv_inv,Rat.cast_div,Rat.cast_natCast,inv_div] at e
    rw [mul_comm]
    exact (eq_div_iff (by positivity : (c.U:ℂ) ≠ 0)).mp e
  obtain ⟨d⟩ := realize c hh he hU hV hcop a z ha'
    (by rw [show 2*c.h*c.E = 2*c.E*c.h by ring]; exact hz)
  obtain ⟨W,hW⟩ := monic_local hV he Q hm hQ
  apply integral_dimension
  intro e he'
  change logs c.E c.h a z (Q * vector (liftQ e)).coeff ∈ piAlg at he'
  change (positiveMatrix c u χ (reduced c.q Q)).mulVec (red c.q e) = 0
  refine open_rows c d ha hz hq (by positivity) hcop hU hV hv hd _ _ _ he'
    (combination W e) ?_ ?_ u χ hu hact
  · intro k
    rw [combination_map,hW,← combination_coeff,← vector_sum]
  · intro k
    have hc := reduced_coeff W
    rw [hW] at hc
    rw [combination_map,combination,hc]
    rfl

/-- Cq as a congruence modulo q squared, without division by q in the residue field. -/
theorem fermat_quotient {q h U V : ℕ} [Fact q.Prime] (hU : ¬ q ∣ U) (hV : ¬ q ∣ V)
    (hh : ¬ q ∣ 2*h) (x : ZMod (q*q)) (hx : x * V = U) :
    1 + ((2*h:ℕ):ZMod (q*q)) * (q * (quotientC q (2*h) U V : ZMod (q*q))) =
      x^(q-1) :=
  quotientC_spec Fact.out (square_zero q) U V x hU hV hh hx

/-- The coefficient equation after multiplying by 1-X^q modulo X^N-(V/U)^E. -/
theorem logarithm_coefficients {q N h E U V : ℕ} [Fact q.Prime]
    (hn : 0 < N) (ho : Odd q) (hu : V < U) (hU : ¬ q ∣ U)
    (hd : ¬ q ∣ U^E - V^E) (r : ℕ) :
    remLog N q (((V:ZMod q)/U)^E) (quotientC q (2*h) U V)
      (fun j => (j:ZMod q)⁻¹) (radixD q N h E U V) r = 0 := by
  have hp : q.Prime := Fact.out
  have hsq : (q:ZMod q)^2 = 0 := by rw [ZMod.natCast_self]; simp
  have hne : (U:ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hU
  have hunit : 1 - ((V:ZMod q)/U)^E ≠ 0 := by
    rw [div_pow,sub_ne_zero,ne_eq,eq_div_iff (pow_ne_zero _ hne),one_mul]
    intro e
    apply hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.pow_le_pow_left hu.le _),
      Nat.cast_pow,Nat.cast_pow,e,sub_self]
  have he := explicitD_spec hp ho hsq hn (2*h) U V (((V:ZMod q)/U)^E)
    _ (inv_mul_cancel₀ hunit) r
  have hm : slot N (((V:ZMod q)/U)^E) r (q-1) (fun i => i+1)
      (fun i => ((i+1:ℕ):ZMod q)⁻¹) =
      slot N (((V:ZMod q)/U)^E) r (q-1) (fun i => i+1) (fun i => invLift q (i+1)) := by
    unfold Frob.slot
    apply sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    have hv := invLift_spec hp hsq (i+1) (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    simp only [eq_inv_of_mul_eq_one_right hv]
  unfold remLog
  rw [hm]
  exact he

/-- Every unit on the phase group has a lift. Its sign is taken on the same lift. -/
theorem action_exists {a : ℝ} {z : ℂ} (hn : 0 < 2*c.E*c.h)
    (hz : IsPrimitiveRoot z (2*c.E*c.h))
    (ha : ((a:ℂ)⁻¹)^(2*c.h) = (((c.U:ℚ)/c.V:ℚ):ℂ))
    {u : ℕ} (hu : u.Coprime (2*c.E*c.h)) :
    ∃ χ : ℤ, (χ = 1 ∨ χ = -1) ∧ HasAction c a z u χ := by
  obtain ⟨τ,hτ⟩ := BBP.Plane.OrbitFactor.root_transport hn hz (hz.pow_of_coprime u hu)
  have hsq : (τ ((a:ℂ)⁻¹^c.h))^2 = ((a:ℂ)⁻¹^c.h)^2 := by
    rw [← _root_.map_pow,← pow_mul,Nat.mul_comm c.h 2,ha]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e|e
  · exact ⟨1,Or.inl rfl,τ,hτ,by simpa using e⟩
  · exact ⟨-1,Or.inr rfl,τ,hτ,by simpa using e⟩

end BBP.Upper.QReduction
end

#print axioms BBP.Upper.QReduction.positive_apply
#print axioms BBP.Upper.QReduction.monic_local
#print axioms BBP.Upper.QReduction.paper_nullity
#print axioms BBP.Upper.QReduction.fermat_quotient
#print axioms BBP.Upper.QReduction.logarithm_coefficients
#print axioms BBP.Upper.QReduction.action_exists
