import I180All

/-! Lemma 10. Witnesses for the five small orbit norms.
Each polynomial supplies one complex root. We only need divisibility
of the orbit norm by the value at one, so no irreducibility test is needed. -/
noncomputable section
namespace BBP.Prime13
open BBP.Plane Polynomial
set_option maxHeartbeats 2000000

def RealizedSmallPair (n t : ℕ) : Prop :=
  ∃ (b : ℂ) (F : OrbitFactor b), 0 < n ∧ IsPrimitiveRoot (b^2/2) n ∧
    F.T = t ∧ ¬ ∃ l, PrimAt n F.T l

private theorem from_factor {n t : ℕ} (hn : 0 < n) (ht : SmallPair n t)
    (P : ℤ[X]) (hp : P.eval 0 ≠ P.eval 1) (he : (P.eval 1).natAbs = t)
    (hz : ∀ b : ℂ, aeval b P = 0 → IsPrimitiveRoot (b^2/2) n) :
    RealizedSmallPair n t := by
  have hd : P.degree ≠ 0 := by
    intro h
    apply hp
    rw [eq_C_of_degree_eq_zero h,eval_C,eval_C]
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ P hd
  have hw := hz b hb
  have ha : IsAlgebraic ℚ b := algebraic_endpoint (U:=2) (V:=1)
    (by decide) (by decide) hn (by simpa using hw)
  obtain ⟨F⟩ := OrbitFactor.exists_of_algebraic ha
  have ht' : F.T ∣ t := by
    rw [← he,OrbitFactor.T,Int.natAbs_dvd_natAbs]
    exact _root_.map_dvd (evalRingHom 1) (F.dvd_of_root hb)
  have hno : ¬ ∃ l, PrimAt n F.T l := by
    rintro ⟨l,hl,h3,hlt,ho⟩
    exact small_no_primitive ht ⟨l,hl,h3,hlt.trans ht',ho⟩
  have hpair := small_of_no_primitive F hn hw hno
  refine ⟨b,F,hn,hw,?_,hno⟩
  unfold SmallPair at ht hpair
  omega

private theorem order_check {z : ℂ} {n a b : ℕ} (hn : n = 2*a)
    (ha : 0 < a) (h : z^a = -1) (k : z^b ≠ 1)
    (test : ∀ d ∈ n.divisors, ¬d ∣ a → ¬d ∣ b → d = n) :
    IsPrimitiveRoot z n := by
  have hz : z^n = 1 := by rw [hn,Nat.mul_comm,pow_mul,h]; norm_num
  apply IsPrimitiveRoot.iff_orderOf.mpr
  apply test _ (Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one hz, by omega⟩)
  · rw [orderOf_dvd_iff_pow_eq_one,h]
    norm_num
  · rwa [orderOf_dvd_iff_pow_eq_one]

private theorem order_six {x : ℂ} (h : x^2-x+1=0) : x^3 = -1 ∧ x^2 ≠ 1 := by
  constructor
  · linear_combination (x+1)*h
  · intro he
    have hh : x=2 := by linear_combination he-h
    rw [hh] at h
    norm_num at h

private theorem order_ten {x : ℂ} (h : x^4-x^3+x^2-x+1=0) : x^5 = -1 ∧ x^2 ≠ 1 := by
  constructor
  · linear_combination (x+1)*h
  · intro he
    rcases sq_eq_one_iff.mp he with u|u <;> rw [u] at h <;> norm_num at h

theorem orbit_one : RealizedSmallPair 1 1 := by
  apply from_factor (by decide) (by left; decide) (X^2-2) (by norm_num) (by norm_num)
  intro b hb
  simp only [map_sub,map_pow,aeval_X,map_ofNat] at hb
  rw [sub_eq_zero.mp hb,div_self (by norm_num)]
  exact IsPrimitiveRoot.one

theorem orbit_four : RealizedSmallPair 4 1 := by
  apply from_factor (by decide) (by unfold SmallPair; decide)
    (X^2-2*X+2) (by norm_num) (by norm_num)
  intro b hb
  simp only [map_sub,map_add,map_mul,map_pow,aeval_X,map_ofNat] at hb
  have h : (b^2/2)^2 = -1 := by linear_combination (b^2+2*b+2)/4 * hb
  exact order_check (a:=2) (b:=2) rfl (by decide) h (by rw [h]; norm_num) (by decide +kernel)

theorem orbit_six : RealizedSmallPair 6 3 := by
  apply from_factor (by decide) (by unfold SmallPair; decide)
    (X^4-2*X^2+4) (by norm_num) (by norm_num)
  intro b hb
  simp only [map_sub,map_add,map_mul,map_pow,aeval_X,map_ofNat] at hb
  have h := order_six (x:=b^2/2) (by linear_combination hb/4)
  exact order_check (a:=3) (b:=2) rfl (by decide) h.1 h.2 (by decide +kernel)

theorem orbit_twelve : RealizedSmallPair 12 1 := by
  apply from_factor (by decide) (by unfold SmallPair; decide)
    (X^4-2*X^3+2*X^2-4*X+4) (by norm_num) (by norm_num)
  intro b hb
  simp only [map_sub,map_add,map_mul,map_pow,aeval_X,map_ofNat] at hb
  have h := order_six (x:=(b^2/2)^2)
    (by linear_combination (b^4+2*b^3+2*b^2+4*b+4)/16 * hb)
  rw [← pow_mul,← pow_mul] at h
  exact order_check (a:=6) (b:=4) rfl (by decide) h.1 h.2 (by decide +kernel)

theorem orbit_twenty : RealizedSmallPair 20 5 := by
  apply from_factor (by decide) (by unfold SmallPair; decide)
    (X^8-2*X^7+2*X^6-4*X^4+8*X^2-16*X+16) (by norm_num) (by norm_num)
  intro b hb
  simp only [map_sub,map_add,map_mul,map_pow,aeval_X,map_ofNat] at hb
  have h := order_ten (x:=(b^2/2)^2)
    (by linear_combination (b^8+2*b^7+2*b^6-4*b^4+8*b^2+16*b+16)/256 * hb)
  rw [← pow_mul,← pow_mul] at h
  exact order_check (a:=10) (b:=4) rfl (by decide) h.1 h.2 (by decide +kernel)

theorem realized_small_iff (n t : ℕ) : RealizedSmallPair n t ↔ SmallPair n t := by
  constructor
  · rintro ⟨b,F,hn,hz,rfl,hno⟩
    exact small_of_no_primitive F hn hz hno
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact orbit_one
    · exact orbit_four
    · exact orbit_six
    · exact orbit_twelve
    · exact orbit_twenty

end BBP.Prime13
end

#print axioms BBP.Prime13.orbit_one
#print axioms BBP.Prime13.orbit_four
#print axioms BBP.Prime13.orbit_six
#print axioms BBP.Prime13.orbit_twelve
#print axioms BBP.Prime13.orbit_twenty
#print axioms BBP.Prime13.realized_small_iff
