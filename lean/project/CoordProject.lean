import SpectrumCoord
noncomputable section
namespace BBP.Second
open BBP.Prime13 BBP.Coordinates BBP.Transform BBP.Mix BBP.Grid
open scoped ComplexConjugate
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
variable {D : ℚ} {L N : ℕ} {u : ℝ}

private theorem root_survives (σ : RadAut) {c : ℚ} (hu : u^(2*N) = (c:ℝ)) :
    twistQ σ ((u:ℂ)^N) = (u:ℂ)^N := by
  have he : ((u:ℂ)^N)^2 = (c:ℂ) := by
    rw [← pow_mul,Nat.mul_comm N 2]
    exact_mod_cast hu
  have hs : σ ((u:ℂ)^N) = (u:ℂ)^N ∨ σ ((u:ℂ)^N) = -((u:ℂ)^N) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,he,map_ratCast])
  apply σ.injective
  rw [twistQ_apply,map_pow,Complex.conj_ofReal]
  rcases hs with h|h <;> rw [h] <;> simp

private theorem keep (σ : RadAut) {c : ℚ} (hu : u^(2*N) = (c:ℝ))
    (hp : 0 < u) {r j : ℕ} (h : j % N = r % N) :
    twistQ σ ((u:ℂ)^j/(u:ℂ)^r) = (u:ℂ)^j/(u:ℂ)^r := by
  have e (k : ℕ) : (u:ℂ)^k = (u:ℂ)^(k%N) * ((u:ℂ)^N)^(k/N) := by
    rw [← pow_mul,← pow_add,Nat.mod_add_div]
  have h0 : (u:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [e j,e r,h,mul_div_mul_left _ _ (pow_ne_zero _ h0),map_div₀,
    map_pow _ ((u:ℂ)^N),map_pow _ ((u:ℂ)^N),root_survives σ hu]

private theorem separate (hp : 0 < u) (hN : 0 < N) {c : ℚ}
    (hu : u^(2*N) = (c:ℝ)) (hmin : ∀ k, RatReal ((u^2)^k) → N ∣ k)
    {r j : ℕ} (h : j % N ≠ r % N) :
    ∃ σ : RadAut, twistQ σ ((u:ℂ)^j/(u:ℂ)^r) ≠ (u:ℂ)^j/(u:ℂ)^r := by
  by_contra! hfix
  have hn : 0 < 2*N := by omega
  have hm : (u:ℂ)^(2*N) = (c:ℂ) := by exact_mod_cast hu
  have hrat : ((u:ℂ)^j/(u:ℂ)^r)^(2*N) = ((c^j/c^r:ℚ):ℂ) := by
    rw [div_pow,← pow_mul,← pow_mul,Nat.mul_comm j (2*N),Nat.mul_comm r (2*N),
      pow_mul _ (2*N) j,pow_mul _ (2*N) r,hm,Rat.cast_div,Rat.cast_pow,Rat.cast_pow]
  have hall (σ : RadAut) :
      σ (((u:ℂ)^j/(u:ℂ)^r)^2) = ((u:ℂ)^j/(u:ℂ)^r)^2 := by
    have eq : ((↑(u^j/u^r):ℂ))^(2*N) = ((c^j/c^r:ℚ):ℂ) := by
      simpa only [Complex.ofReal_div,Complex.ofReal_pow] using hrat
    simpa only [Complex.ofReal_div,Complex.ofReal_pow] using
      fixed_square σ hn (by positivity : u^j/u^r ≠ 0) eq
        (by simpa only [Complex.ofReal_div,Complex.ofReal_pow] using hfix σ)
  obtain ⟨q,hq⟩ := rational_descent ((rad_alg hn hrat).pow 2).isIntegral hall
  have he : (q:ℝ) = (u^2)^j / (u^2)^r := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast,hq,div_pow,← pow_mul,← pow_mul,
      Nat.mul_comm j 2,Nat.mul_comm r 2,pow_mul,pow_mul]
    push_cast
    rfl
  have aux {k l : ℕ} (hl : l ≤ k) (hh : RatReal ((u^2)^k / (u^2)^l)) :
      k % N = l % N := by
    have e : (u^2)^k / (u^2)^l = (u^2)^(k-l) := by
      apply (div_eq_iff (by positivity)).mpr
      rw [← pow_add,Nat.sub_add_cancel hl]
    rw [e] at hh
    obtain ⟨i,hi⟩ := hmin _ hh
    rw [show k = l + N * i by omega,Nat.add_mul_mod_self_left]
  apply h
  rcases le_total r j with hle|hle
  · exact aux hle ⟨q,he⟩
  · exact (aux hle ⟨q⁻¹,by rw [Rat.cast_inv,he,inv_div]⟩).symm


variable {A : ℕ → ℚ} {x : ℂ}

def tested (D : ℚ) (L : ℕ) (r : ℕ) (A : ℕ → ℚ) (x : ℂ) : Prop :=
  ∃ y : ℂ, (r = 0 → ∀ q : ℚ, x = q → y = q) ∧ Cert (fun n => (pack D L A n:ℂ)) y

private theorem project (hD : 1 < |D|) (hL : 0 < L) (hp : 0 < u)
    (hu : u^L = (|D|:ℚ)) (r : ℕ) (σ : RadAut) (hs : tested D L r A x) :
    tested D L r
      (fun j => if twistQ σ ((u:ℂ)^j/(u:ℂ)^r) = (u:ℂ)^j/(u:ℂ)^r then A j else 0) x := by
  obtain ⟨w,hw,ws⟩ := hs
  let τ := twistQ σ
  let F := ratioAvg τ ((u:ℂ)^r) L
  have hf := twistQ_root σ
  have hu0 : (u:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have huL : (u:ℂ)^L = ((|D|:ℚ):ℂ) := by rw [← Complex.ofReal_pow,hu,Complex.ofReal_ratCast]
  have hxm (j : ℕ) : ((u:ℂ)^j)^L = (((|D|:ℚ)^j:ℚ):ℂ) := by
    rw [← pow_mul,Nat.mul_comm j L,pow_mul,huL,Rat.cast_pow]

  refine ⟨F w,?_,?_⟩
  · intro hr q hx
    subst r
    rw [hw rfl q hx,map_rat_complex]
    have eq : F 1 = 1 := by
      have ht := avg_eigen hL hf (pow_ne_zero 0 hu0) (pow_ne_zero 0 hu0)
        (hxm 0) (hxm 0) (map_one τ)
      simpa [F] using ht
    rw [eq,mul_one]
  let z := Complex.exp (2*Real.pi*Complex.I/L)
  have hz : IsPrimitiveRoot z L := Complex.isPrimitiveRoot_exp L hL.ne'
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (D:ℂ)⁻¹ hL

  have ht0 : t ≠ 0 := by
    have hd : (D:ℂ) ≠ 0 := by exact_mod_cast (show D ≠ 0 from fun h => by norm_num [h] at hD)
    exact fun h => inv_ne_zero hd (by rw [← ht,h,zero_pow hL.ne'])
  let X := fun j => if twistQ σ ((u:ℂ)^j/(u:ℂ)^r) = (u:ℂ)^j/(u:ℂ)^r then A j else 0
  have rep (C : ℕ → ℚ) (n : ℕ) (hn : 0 < n) :
      (pack D L C n:ℂ) = ∑ i : Fin L, (-rawWeight L C (t*z^i.val))*(t*z^i.val)^n := by
    rw [spectrum hL hz ht ht0 (period_pack hL D C) n hn]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    unfold rawWeight
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    simp [pack,Nat.div_eq_of_lt (show j-1 < L by omega),Nat.mod_eq_of_lt (show j-1 < L by omega),
      Nat.sub_add_cancel hj'.1]
  refine (ws.transform (fun i : Fin L => t*z^i.val)
    (fun i => -rawWeight L A (t*z^i.val)) (rep A) F).congr ?_
  intro n hn
  rw [rep X n hn]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [map_neg]
  apply congrArg (fun a => -a * (t*z^l.val)^n)
  unfold X
  let b := (t*z^l.val)⁻¹ / (u:ℂ)
  have hbL : b^(L*2) = 1 := by
    have hz' : (z^l.val)^L = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    have heq : (D:ℂ)^2 = ((|D|:ℚ):ℂ)^2 := by exact_mod_cast (sq_abs D).symm
    unfold b
    rw [pow_mul,div_pow,inv_pow,mul_pow,hz',mul_one,ht,inv_inv,huL,div_pow,heq]
    exact div_self (pow_ne_zero _ (huL ▸ pow_ne_zero L hu0))
  have hbmul : (t*z^l.val)⁻¹ = b*(u:ℂ) := (div_mul_cancel₀ _ hu0).symm
  rw [rawWeight,rawWeight,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hbmul,mul_pow,← mul_assoc]
  have hf' : τ (((-(A j / (L:ℚ)):ℚ):ℂ)*b^j) = ((-(A j / (L:ℚ)):ℚ):ℂ)*b^j := by
    rw [map_mul,map_ratCast,map_pow,hf _ _ (by positivity) hbL]
  rw [show F = ratioAvg τ ((u:ℂ)^r) L from rfl,avg_eigen hL hf (pow_ne_zero _ hu0)
    (pow_ne_zero _ hu0) (hxm j) (hxm r) hf']
  split <;> simp [mul_assoc]

theorem each_C {c : ℚ} (hD : 1 < |D|) (hL : 0 < L) (hp : 0 < u)
    (huL : u^L = (|D|:ℚ)) (hN : 0 < N) (hu : u^(2*N) = (c:ℝ))
    (hmin : ∀ k, RatReal ((u^2)^k) → N ∣ k)
    (hs : Cert (fun n => (pack D L A n:ℂ)) x) (r : ℕ) :
    tested D L r (filterResidue N r A) x := by
  classical
  have aux (S : Finset ℕ) : ∃ B, tested D L r B x ∧
      (∀ i : ℕ, i % N = r % N → B i = A i) ∧
      (∀ i ∈ S, i % N ≠ r % N → B i = 0) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨A,⟨x,fun _ _ h => h,hs⟩,by simp,by simp⟩
    | @insert j S _ ih =>
      obtain ⟨B,hB,good,bad⟩ := ih
      by_cases hj : j % N = r % N
      · refine ⟨B,hB,good,?_⟩
        intro i hi hi'
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact (hi' hj).elim
        exact bad i hi hi'
      obtain ⟨σ,hσ⟩ := separate hp hN hu hmin hj
      refine ⟨_,project hD hL hp huL r σ hB,?_,?_⟩
      · intro i hi
        rw [ite_eq_left (keep σ hu hp hi),good i hi]
      intro i hi hi'
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ite_eq_right hσ
      rw [bad i hi hi',ite_self]
  obtain ⟨B,hB,good,bad⟩ := aux (Finset.Icc 1 L)

  obtain ⟨w,hw,hs'⟩ := hB
  refine ⟨w,hw,hs'.congr ?_⟩
  intro n _
  have hi : (n-1)%L+1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega,Nat.mod_lt _ hL⟩
  simp only [pack]
  by_cases e : ((n-1)%L+1) % N = r % N
  · rw [filterResidue,ite_eq_left e,good _ e]
  rw [filterResidue,ite_eq_right e,bad _ hi e]

#print axioms each_C
end BBP.Second
end
