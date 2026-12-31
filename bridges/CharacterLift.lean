import Frobenius

/-! Lemma 16. The prescribed quadratic character on the coefficient field.
The phase and square root are moved by one automorphism. A quadratic Gauss
sum supplies the action at every odd prime. The action on eighth roots
supplies the prime two. Multiplication then covers the squarefree part of UV. -/
noncomputable section
namespace BBP.Upper.QReduction
open BBP.Prime13 BBP.Prime13.Rank.Sign
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {σ : RadAut} {m u p : ℕ}

private theorem gauss_action [Fact p.Prime] (hp : p ≠ 2)
    (H : Act σ m u) (hd : p ∣ m) (hu : u.Coprime p) :
    ∃ g : ℂ, g^2 = (jacobiSym (-1) p : ℂ) * p ∧
      σ g = (jacobiSym u p : ℂ) * g := by
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod p)
  have hχ : χ.IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp _
  have hn : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))).mpr
    exact quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp)
  have hχz (k : ℤ) : χ (k:ZMod p) = (jacobiSym k p : ℂ) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    rfl
  refine ⟨gaussSum χ ψ,?_,?_⟩
  · have hψ : ψ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive _
    rw [gaussSum_sq hn hχ hψ,ZMod.card]
    simpa using congrArg (fun x : ℂ => x * (p:ℂ)) (hχz (-1))
  obtain ⟨a,ha⟩ := (ZMod.isUnit_iff_coprime u p).mpr hu
  have move (x : ZMod p) : σ (ψ x) = ψ.mulShift (a:ZMod p) x := by
    have h0 : (ψ x)^p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,ψ.map_zero_eq_one]
    rw [H _ (by obtain ⟨k,rfl⟩ := hd; rw [pow_mul,h0,one_pow]), AddChar.mulShift_apply,
      ha, ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
  have fix (x : ZMod p) : σ (χ x) = χ x := by
    change σ (((quadraticChar (ZMod p) x):ℤ):ℂ) = _
    rw [map_intCast]
    rfl
  calc
    σ (gaussSum χ ψ) = gaussSum χ (ψ.mulShift (a:ZMod p)) := by
      simp only [gaussSum,map_sum,map_mul,fix,move]
    _ = _ := by
      rw [gaussSum_mulShift_eq,hχ.inv,ha]
      have e := hχz (u:ℤ)
      rw [Int.cast_natCast] at e
      rw [e]

private theorem odd_prime_root (hp : p.Prime) (hp2 : p ≠ 2)
    (H : Act σ m u) (hd : p ∣ m) (hd4 : 4 ∣ m)
    (hu : u.Coprime p) (ho : Odd u) :
    Root σ p (jacobiSym p u) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg,hg'⟩ := gauss_action hp2 H hd hu
  have hpo := hp.odd_of_ne_two hp2
  have hpmod := Nat.odd_iff.mp hpo
  have humod := Nat.odd_iff.mp ho
  have hi : Complex.I^4 = 1 := by
    rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]
    norm_num
  rw [jacobiSym.at_neg_one hpo,ZMod.χ₄_nat_eq_if_mod_four,hpmod] at hg
  rw [← jacobiSym.quadratic_reciprocity_if hpmod humod]
  rcases Nat.odd_mod_four_iff.mp hpmod with h1|h3
  · refine ⟨g,?_,?_⟩
    · simpa [h1] using hg
    · simpa [h1] using hg'
  · refine ⟨Complex.I*g,?_,?_⟩
    · rw [mul_pow,Complex.I_sq,hg]
      norm_num [h3]
    · rw [map_mul,H.small hd4 hi,hg']
      rcases Nat.odd_mod_four_iff.mp humod with h1|h3'
      · simp [h1]
        ring
      · rw [h3',show 3=2+1 by decide,pow_succ,Complex.I_sq]
        simp [h3]
        ring

private theorem root_jacobi {d : ℕ} (H : Act σ m u) (hd8 : 8 ∣ m)
    (ho : Odd u) (hd : d ∣ m) (hm : 0 < m) (hu : u.Coprime m) :
    Root σ d (jacobiSym d u) := by
  induction d using Nat.recOnMul with
  | zero => exact (hm.ne' (zero_dvd_iff.mp hd)).elim
  | one =>
    simp only [Nat.cast_one,jacobiSym.one_left]
    exact ⟨1,by simp, by simp⟩
  | prime p hp =>
    by_cases h2 : p = 2
    · subst p
      have ho' := Nat.odd_iff.mp ho
      rw [Nat.cast_ofNat,jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight,ho']
      exact H.root8 hd8 (by omega)
    exact odd_prime_root hp h2 H hd (dvd_trans (by decide : 4 ∣ 8) hd8)
      (hu.of_dvd_right hd) ho
  | mul a b ha hb =>
    rw [Nat.cast_mul,jacobiSym.mul_left]
    exact (ha (dvd_trans (dvd_mul_right _ _) hd)).mul
      (hb (dvd_trans (dvd_mul_left _ _) hd))

/-- The squarefree part used in Section 12. -/
def paperRadicand (U V : ℕ) := (exists_sq_mul_squarefree (U*V)).choose_spec.choose

theorem radicand_spec (U V : ℕ) :
    Squarefree (paperRadicand U V) ∧
    ∃ b : ℕ, b^2 * paperRadicand U V = U*V := by
  have h := (exists_sq_mul_squarefree (U*V)).choose_spec.choose_spec
  exact ⟨h.2, (exists_sq_mul_squarefree (U*V)).choose, h.1⟩

def discOf (d : ℕ) := if d % 4 = 1 then d else 4*d

def paperDisc (U V : ℕ) := discOf (paperRadicand U V)

/-- The denominator is odd because N is even. Here the Kronecker symbol
is exactly the Jacobi symbol, including the factor four in the discriminant. -/
def paperSign (U V u : ℕ) : ℤ := jacobiSym (paperDisc U V) u

private theorem drop_four {d : ℕ} (ho : Odd u) :
    jacobiSym (discOf d) u = jacobiSym d u := by
  unfold discOf
  split
  · rfl
  · rw [Nat.cast_mul,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.at_four ho,one_mul]

/-- The same automorphism realizes both actions for any square decomposition.
Using a multiple of the conductor here permits repeated prime factors. -/
theorem character_lift {U V N b d : ℕ} (hv : 0 < V) (huv : V < U)
    (hf : b^2*d = U*V) (hn : 0 < N) (he : 2 ∣ N)
    (hc : u.Coprime (Nat.lcm N (discOf d))) (z S : ℂ)
    (hz : z^N = 1) (hs : S^2 = (((U:ℚ)/V:ℚ):ℂ)) :
    ∃ τ : ℂ ≃ₐ[ℚ] ℂ, τ z = z^u ∧ τ S = (jacobiSym (discOf d) u : ℂ) * S := by
  have hn' := hc.of_dvd_right (Nat.dvd_lcm_left N (discOf d))
  have hd' : d ∣ discOf d := by unfold discOf; split <;> simp
  have hdu := hc.of_dvd_right (hd'.trans (Nat.dvd_lcm_right N (discOf d)))
  have ho := (hn'.of_dvd_right he).odd_of_right
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (by rw [← hf]; exact dvd_mul_left d (b^2))
    (Nat.mul_pos (hv.trans huv) hv)
  have hb : 0 < b := by
    by_contra! h
    have := Nat.mul_pos (hv.trans huv) hv
    rw [show b=0 by omega] at hf
    simp at hf
    omega
  let M := 8 * N * d
  have hM : 0 < M := by unfold M; positivity
  have hu8 : u.Coprime 8 := by
    simpa using (hn'.of_dvd_right he).pow_right 3
  have hmu : u.Coprime M := (hu8.mul_right hn').mul_right hdu
  let w := Complex.exp (2 * Real.pi * Complex.I / (M:ℂ))
  have hw : IsPrimitiveRoot w M := Complex.isPrimitiveRoot_exp M hM.ne'
  obtain ⟨τ,hτ⟩ := BBP.Plane.OrbitFactor.root_transport hM hw (hw.pow_of_coprime u hmu)
  have H := full hM hw hτ
  refine ⟨τ,H z (by unfold M; rw [pow_mul,Nat.mul_comm 8 N,pow_mul,hz,one_pow,one_pow]),?_⟩
  have hr := root_jacobi H (dvd_mul_of_dvd_left (dvd_mul_right 8 N) d)
    ho (dvd_mul_left d (8*N)) hM hmu
  have hV : (V:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hB : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hsq : (S*(V:ℂ)/b)^2 = (d:ℂ) := by
    rw [div_pow,mul_pow,hs]
    push_cast
    have hf' : (b:ℂ)^2*d=(U:ℂ)*V := by exact_mod_cast hf
    field_simp
    linear_combination -hf'
  have ha := hr.apply hsq
  rw [map_div₀,map_mul,map_natCast,map_natCast] at ha
  rw [drop_four ho]
  apply mul_right_cancel₀ (div_ne_zero hV hB)
  simpa only [← mul_div_assoc, mul_assoc] using ha

open BBP.Upper.Mod BBP.Prime13.Small.Orbit BBP.Upper.Endpoint
open BBP.Upper.Frob BBP.Coordinates Polynomial Module
variable (c : Cert)

theorem prescribed_action {a : ℝ} {z : ℂ} (hv : 0 < c.V ∧ c.V < c.U)
    (hn : 0 < 2*c.E*c.h)
    (ha : ((a:ℂ)⁻¹)^(2*c.h) = (((c.U:ℚ)/c.V:ℚ):ℂ))
    (hz : IsPrimitiveRoot z (2*c.E*c.h))
    (hc : u.Coprime (Nat.lcm (2*c.E*c.h) (paperDisc c.U c.V))) :
    HasAction c a z u (paperSign c.U c.V u) := by
  obtain ⟨b,hb⟩ := (radicand_spec c.U c.V).2
  exact character_lift hv.1 hv.2 hb hn (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    hc z ((a:ℂ)⁻¹^c.h) hz.pow_eq_one (by rw [← pow_mul,Nat.mul_comm c.h 2,ha])

/-- Lemma 16 with the prescribed signs and the unit condition of the paper. -/
theorem kronecker_nullity [Fact c.q.Prime]
    (hv : 0 < c.V ∧ c.V < c.U) (hh : 0 < c.h) (he : 0 < c.E)
    (hq : Odd c.q) (hcop : c.q.Coprime (2*c.h*c.E))
    (hU : ¬ c.q ∣ c.U) (hV : ¬ c.q ∣ c.V) (hd : ¬ c.q ∣ c.U^c.E - c.V^c.E)
    (a : ℝ) (z : ℂ) (ha : ((a:ℂ)⁻¹)^(2*c.h) = (((c.U:ℚ)/c.V:ℚ):ℂ))
    (hz : IsPrimitiveRoot z (2*c.E*c.h))
    (Q : ℚ[X]) (hm : Q.Monic) (hQ : Q ∣ X^(2*c.E) - C (((c.U:ℚ)/c.V)^c.E))
    (u : Fin c.r → ℕ)
    (hu : ∀ i, (u i).Coprime (Nat.lcm (2*c.E*c.h) (paperDisc c.U c.V))) :
    finrank ℚ ↥(Submodule.comap (model c.E c.h c.D a z Q) piAlg) ≤
      finrank (ZMod c.q) ↥(positiveMatrix c u (fun i => paperSign c.U c.V (u i))
        (reduced c.q Q)).mulVecLin.ker := by
  have h2 : 2 ∣ Nat.lcm (2*c.E*c.h) (paperDisc c.U c.V) :=
    dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (Nat.dvd_lcm_left _ _)
  exact paper_nullity c hv hh he hq hcop hU hV hd a z ha hz Q hm hQ u _
    (fun i => ((hu i).of_dvd_right h2).odd_of_right)
    (fun i => prescribed_action c hv (by positivity) ha hz (hu i))

end BBP.Upper.QReduction
end

#print axioms BBP.Upper.QReduction.radicand_spec
#print axioms BBP.Upper.QReduction.character_lift
#print axioms BBP.Upper.QReduction.prescribed_action
#print axioms BBP.Upper.QReduction.kronecker_nullity
