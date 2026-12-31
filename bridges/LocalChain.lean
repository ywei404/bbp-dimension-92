import I180All

/-! # Lemma 13. The exact exceptional chain and all maximal orders

We keep the sign and algebraicity hypotheses of the original local test.
The prime-to-ell part of a competing order is detected by injectivity on
principal units. No assumption about mixed multiples is made.
-/
noncomputable section
namespace BBP.Prime13
open BBP.Coordinates BBP.Transform BBP.Plane ActiveFibre
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

private theorem stripPower {l : ℕ} (hl : l.Prime) (a : ℕ) (ha : 0 < a) :
    ∃ j t : ℕ, 0 < t ∧ ¬ l ∣ t ∧ a = l^j*t := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases h : l ∣ a
    · obtain ⟨b,rfl⟩ := h
      have hb : 0 < b := by by_contra! h; have := Nat.eq_zero_of_le_zero h; rw [this,mul_zero] at ha; omega
      have hlt : b < l*b := by simpa using (Nat.mul_lt_mul_of_pos_right hl.one_lt hb)
      obtain ⟨j,t,ht,hf,he⟩ := ih b hlt hb
      exact ⟨j+1,t,ht,hf,by rw [he,pow_succ]; ring⟩
    · exact ⟨0,a,ha,h,by simp⟩

variable {U V p n m ℓ : ℕ} {β δ γ : ℂ} {v : LocalValue}

private theorem private_active_chain {ε : ℂ} (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) (hu : 0 < U) (hv : 0 < V)
    (hvℓ : ∀ k : ℕ, k ≠ 0 → v.v k = (k.factorization ℓ : ℝ)) (_hl : ℓ.Prime)
    (hU : ¬ ℓ ∣ U) (hV : ¬ ℓ ∣ V) (ho : ∀ k : ℕ, (ℓ:ℤ) ∣ (U:ℤ)^k - (V:ℤ)^k → n ∣ k)
    (hfree : ¬ ℓ ∣ 2*n)
    (hc : ∀ j : ℕ, 0 < j → m ≠ n*ℓ^j)
    (hpr : IsPrimitiveRoot (γ^2/((U:ℂ)/V)) m) (hβ : (β^2/((U:ℂ)/V))^n = 1)
    (hγ : (γ^2/((U:ℂ)/V))^m = 1) (hd : δ^p = β⁻¹)
    (he : ε^p = γ⁻¹) (hit : 0 < v.v (1-δ)) (hit' : 0 < v.v (1-ε)) : γ = β := by
  have hd0 : δ ≠ 0 := by
    intro h
    have e := endpoint_power hu hv hβ hd
    rw [h,zero_pow (by positivity)] at e
    exact (by positivity : ((V:ℂ)/U)^n ≠ 0) e.symm
  have he0 : ε ≠ 0 := by
    intro h
    have e := endpoint_power hu hv hγ he
    rw [h,zero_pow (by positivity)] at e
    exact (by positivity : ((V:ℂ)/U)^m ≠ 0) e.symm
  have hvd := endpoint_unit hp hn hu hv hvℓ hU hV hβ hd
  have hve := endpoint_unit hp hm hu hv hvℓ hU hV hγ he
  have hs := v.small_pow hve he0 (Or.inr hit') (p*(2*m))
  rw [endpoint_power hu hv hγ he,div_pow] at hs
  have hm' := v.small_mul hs (show v.v ((U:ℂ)^m) = 0 by
    rw [v.power (by positivity),hvℓ _ hu.ne',Nat.factorization_eq_zero_of_not_dvd hU];simp)
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (by positivity)] at hm'
  let k : ℤ := (U:ℤ)^m - (V:ℤ)^m
  have heq : (k:ℂ) = (U:ℂ)^m - (V:ℂ)^m := by simp [k]
  rw [← heq] at hm'
  have hdv : (ℓ:ℤ) ∣ k := by
    by_cases h0 : k = 0
    · simp [h0]
    have hk := hm'.resolve_left (by exact_mod_cast h0)
    have hka : v.v (k.natAbs:ℂ) = v.v k := by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_eq_max_neg]
      rcases le_total (-k) k with hh|hh
      · rw [max_eq_left hh]
      · rw [max_eq_right hh,Int.cast_neg,v.neg]
    rw [← hka,hvℓ _ (Int.natAbs_pos.mpr h0).ne'] at hk
    have hnz : ℓ ∣ k.natAbs := by
      by_contra hnz
      rw [Nat.factorization_eq_zero_of_not_dvd hnz] at hk
      simp at hk
    have h' : (ℓ:ℤ) ∣ k.natAbs := by exact_mod_cast hnz
    rwa [Int.natCast_natAbs,dvd_abs] at h'
  have hnm := ho _ hdv

  obtain ⟨a,ha⟩ := hnm
  have ha0 : 0 < a := by by_contra! he; have := Nat.eq_zero_of_le_zero he; rw [this,mul_zero] at ha; omega
  obtain ⟨j,t,ht,hlt,hat⟩ := stripPower _hl a ha0
  have eq : m = n*ℓ^j*t := by rw [ha,hat,mul_assoc]
  have hlpos := _hl.pos
  have hfree' : ¬ ℓ ∣ 2*n*t := fun h => (_hl.dvd_mul.mp h).elim hfree hlt
  have hpβ : (β^2/((U:ℂ)/V))^m = 1 := by rw [ha,pow_mul,hβ,one_pow]
  have same : (ε^(p*ℓ^j)) = δ^(p*ℓ^j) := by
    apply v.same_power (d:=2*n*t) (by positivity) _ (pow_ne_zero _ he0) (pow_ne_zero _ hd0)
    · rw [v.power he0,hve,mul_zero]
    · rw [v.power hd0,hvd,mul_zero]
    · exact v.small_pow hve he0 (Or.inr hit') _
    · exact v.small_pow hvd hd0 (Or.inr hit) _
    · rw [← pow_mul,← pow_mul,show p*ℓ^j*(2*n*t) = p*(2*m) by rw [eq]; ring,
        endpoint_power hu hv hγ he,endpoint_power hu hv hpβ hd]
    · rw [hvℓ _ (by positivity),Nat.factorization_eq_zero_of_not_dvd hfree',Nat.cast_zero]
  rw [pow_mul,pow_mul,hd,he,inv_pow,inv_pow] at same
  have heq : γ^ℓ^j = β^ℓ^j := inv_injective same
  have hdiv : m ∣ n*ℓ^j := by
    apply hpr.dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,div_pow,← pow_mul,Nat.mul_comm 2,pow_mul,heq,
      ← pow_mul,Nat.mul_comm _ 2,pow_mul,← div_pow,← pow_mul,Nat.mul_comm,pow_mul,hβ,one_pow]
  have hj : j = 0 := by
    by_contra hj
    exact hc j (Nat.pos_of_ne_zero hj) (Nat.dvd_antisymm hdiv (by rw [eq]; exact dvd_mul_right _ _))
  simpa [hj] using heq

namespace GenLocal
theorem local_chain_bound {h r U V M n : ℕ} {D : ℚ} {A : ℕ → ℚ} {y : ℝ} {α : ℂ}
    (hh : 0 < h) (hcop : Nat.Coprime r h) (hv : 0 < V) (hu : V < U) (hc : U.Coprime V)
    (hm : 0 < M) (hD : 1 < |D|) (he : D^2 = ((U:ℚ)/V)^M)
    (hA : OnResidue h (M*h) r A) (hy : IsAlgebraic ℚ y)
    (hs : HasSum (term 1 D (M*h) A) (y*Real.pi)) (hα : hits D (M*h) A α)
    (hn : 0 < n) (hz : IsPrimitiveRoot (phase U V h α) n)
    (ℓ : ℕ) (hfree : ¬ ℓ ∣ 2*n) (hmax : ∀ (ε : ℂ) (m : ℕ), hits D (M*h) A ε → 0 < m →
      IsPrimitiveRoot (phase U V h ε) m → ∀ j : ℕ, 0 < j → m ≠ n*ℓ^j)
    (F : OrbitFactor ((α^h)⁻¹)) (hl : ℓ.Prime) (hT : ℓ ∣ F.T)
    (hmin : ¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ (ℓ:ℤ) ∣ (U:ℤ)^m - (V:ℤ)^m) :
    F.T.factorization ℓ ≤ h.factorization ℓ := by
  have hU := hv.trans hu
  let β := (α^h)⁻¹
  have hz' : IsPrimitiveRoot (β^2/((U:ℂ)/V)) n := hz
  refine norm_cap_at hh hn hu hfree hU hv hc hz' F ?_ hl hT hmin
  intro σ δ hd v q hvq hq huq hvq' ho _ hqeq
  subst q
  have hδ := transport hh hm hD hA hα σ hd
  have hpow : ((σ β)^2/((U:ℂ)/V))^n = 1 := by
    simpa only [map_pow,map_div₀,map_natCast,map_one] using congrArg σ hz'.pow_eq_one
  have hunit := endpoint_unit hh (by omega : 0 < n) hU hv hvq huq hvq' hpow hd
  have hn' := Nat.mul_pos hm hh
  refine GenLocal.single_cap hh hcop hm hD hA hδ hq v hvq hunit
    (fun t z ht hz => weighted_grid hn' hD hz ht hy hs v) ?_
  intro hit x hx hne
  obtain ⟨m,hm',hx'⟩ := order_data hU hv hm he hx.1
  have hγ : (((x^h)⁻¹)^2/((U:ℂ)/V))^m = 1 := hx'.pow_eq_one
  have he' : x^h = ((x^h)⁻¹)⁻¹ := (inv_inv _).symm
  have hxunit := endpoint_unit hh hm' hU hv hvq huq hvq' hγ he'
  obtain ⟨hx0,hx1⟩ := ActiveFibre.grid_unit hn' hD hx.1
  apply le_antisymm _ (v.nonneg hx0 hx1 hxunit)
  by_contra! hpos
  have eq := private_active_chain hh (by omega : 0 < n) hm' hU hv hvq hq huq hvq' ho hfree (hmax x m hx hm' hx') hx'
    hpow hγ hd he' hit hpos
  exact hne (by rw [hd,← eq,inv_inv])

/-- The numerator at order one also loses its full two-primary factor. -/
def paperPart (n T : ℕ) : ℕ := primPart (if n = 1 then 2 else n) T

private theorem orderOneFlip {U V : ℕ} {β : ℂ}
    (hv : 0 < V) (hu : V < U) (hp : PrimitiveRadix ((U:ℚ)/V))
    (hz : IsPrimitiveRoot (β^2/((U:ℂ)/V)) 1) : ∃ σ : AutC, σ β = -β := by
  obtain ⟨g,d,e,hs⟩ := exists_sq_mul_squarefree (U*V)
  have hUV := Nat.mul_pos (hv.trans hu) hv
  have hg : 0 < g := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_pow (by decide : 2 ≠ 0),zero_mul] at e
    omega
  have hd : 2 ≤ d := by
    rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with h|h|h
    · rw [h,mul_zero] at e
      omega
    · rw [h,mul_one] at e
      exact (hp.nonsquare_product hv g e.symm).elim
    · exact h
  exact Arith.conductor_flip hv hu (by decide : 0 < 1) (by omega : 0 < d)
    hs hg (by rw [← e,mul_comm]) hz (Or.inl (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 1) h
      omega))

/-- The primitive part for every maximal orbit, including order one. -/
theorem paper_maximal_product {h r U V M : ℕ} {D : ℚ} {A : ℕ → ℚ} {y : ℝ}
    (hh : 0 < h) (hcop : Nat.Coprime r h) (hv : 0 < V) (hu : V < U) (hc : U.Coprime V)
    (hp : PrimitiveRadix ((U:ℚ)/V))
    (hm : 0 < M) (hD : 1 < |D|) (he : D^2 = ((U:ℚ)/V)^M)
    (hA : OnResidue h (M*h) r A) (hy : IsAlgebraic ℚ y)
    (hs : HasSum (term 1 D (M*h) A) (y*Real.pi))
    {ι : Type*} (s : Finset ι) (n : ι → ℕ) (α : ι → ℂ)
    (F : ∀ i, OrbitFactor ((α i ^ h)⁻¹))
    (ha : ∀ i ∈ s, hits D (M*h) A (α i)) (hn : ∀ i ∈ s, 0 < n i)
    (hz : ∀ i ∈ s, IsPrimitiveRoot (phase U V h (α i)) (n i))
    (hmax : ∀ i ∈ s, ∀ ε m, hits D (M*h) A ε → 0 < m →
      IsPrimitiveRoot (phase U V h ε) m → n i ∣ m → m = n i)
    (sep : ∀ i ∈ s, ∀ j ∈ s, n i = n j →
      (∃ σ : AutC, σ ((α i ^ h)⁻¹) = (α j ^ h)⁻¹) → i = j) :
    (∏ i ∈ s, paperPart (n i) (F i).T) ∣ h := by
  classical
  by_cases ho : ∃ i ∈ s, n i = 1
  · obtain ⟨i,hi,hi1⟩ := ho
    have hzi := hz i hi
    rw [hi1] at hzi
    have hU := hv.trans hu
    have hsingle : s = {i} := by
      ext j
      rw [Finset.mem_singleton]
      refine ⟨fun hj => ?_,fun e => e.symm ▸ hi⟩
      have hji := hmax i hi _ _ (ha j hj) (hn j hj) (hz j hj) (by rw [hi1]; simp)
      apply (sep i hi j hj hji.symm ?_).symm
      have hzj := hz j hj
      rw [hji,hi1] at hzj
      have aux {b : ℂ} (z : IsPrimitiveRoot (b^2/((U:ℂ)/V)) 1) : b^2 = (U:ℂ)/V := by
        have e := z.pow_eq_one
        rw [pow_one,div_eq_one_iff_eq (by positivity)] at e
        exact e
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((aux (b:=((α j^h)⁻¹)) hzj).trans
        (aux (b:=((α i^h)⁻¹)) hzi).symm) with e|e
      · exact ⟨AlgEquiv.refl,e.symm⟩
      obtain ⟨σ,hσ⟩ := orderOneFlip (β:=((α i^h)⁻¹)) hv hu hp hzi
      exact ⟨σ,hσ.trans e.symm⟩
    rw [hsingle,Finset.prod_singleton,hi1,paperPart,ite_eq_left rfl]
    have hT : 0 < (F i).T := by
      rw [Rank.Fast.Mark.one_norm hv hu hc hp hzi]
      omega
    have hp' := part_pos 2 hT
    refine strip_dvd hp' hh ?_
    intro q hq hd
    have hq2 : q ≠ 2 := by
      have hv' := strip hT (by unfold excess; split <;> positivity : 0 < excess 2 (F i).T) hq hd
      rintro rfl
      simp [excess,Nat.factorization_pow,Nat.prime_two.factorization] at hv'
    have hq' : ¬ q ∣ 2 := by
      intro hd'
      have := Nat.le_of_dvd (by decide : 0 < 2) hd'
      have := hq.two_le
      omega
    have hcap := local_bound hh hcop hv hu hc hm hD he hA hy hs (ha i hi)
      (by decide : 0 < 1) hzi q (by
        intro ε m hε hm' hε' _
        have em := hmax i hi ε m hε hm' hε' (by rw [hi1]; simp)
        rwa [em,hi1,mul_one]) (F i) hq (hd.trans (part_dvd _ _))
        (by rintro ⟨m,hm1,hm2,_⟩; omega)
    exact le_trans ((hq.pow_dvd_iff_le_factorization hT.ne').mp
      (((hq.pow_dvd_iff_le_factorization hp'.ne').mpr le_rfl).trans (part_dvd _ _))) hcap
  · have hh' (i) (hi : i ∈ s) : n i ≠ 1 := fun e => ho ⟨i,hi,e⟩
    have hx : (∏ i ∈ s, paperPart (n i) (F i).T) = ∏ i ∈ s, primPart (n i) (F i).T :=
      Finset.prod_congr rfl (fun i hi => by rw [paperPart,ite_eq_right (hh' i hi)])
    rw [hx]
    exact maximal_product hh hcop hv hu hc hm hD he hA hy hs s n α F ha
      (fun i hi => by have := hh' i hi; have := hn i hi; omega) hz hmax sep

theorem paper_local_test {h r U V M n : ℕ} {D : ℚ} {A : ℕ → ℚ} {y : ℝ} {α : ℂ}
    (hh : 0 < h) (hcop : Nat.Coprime r h) (hp : PrimitiveRadix ((U:ℚ)/V)) (hv : 0 < V) (hu : V < U) (hc : U.Coprime V)
    (hm : 0 < M) (hD : 1 < |D|) (he : D^2 = ((U:ℚ)/V)^M)
    (hA : OnResidue h (M*h) r A) (hy : IsAlgebraic ℚ y)
    (hs : HasSum (term 1 D (M*h) A) (y*Real.pi)) (hα : hits D (M*h) A α)
    (hn : 0 < n) (hz : IsPrimitiveRoot (phase U V h α) n)
    (ℓ : ℕ) (hmax : ∀ (ε : ℂ) (m : ℕ), hits D (M*h) A ε → 0 < m →
      IsPrimitiveRoot (phase U V h ε) m → ∀ j : ℕ, 0 < j → m ≠ n*ℓ^j)
    (F : OrbitFactor ((α^h)⁻¹)) (hl : ℓ.Prime) (hd : ℓ ∣ paperPart n F.T) :
    F.T.factorization ℓ ≤ h.factorization ℓ := by

  have hT := hd.trans (part_dvd (if n = 1 then 2 else n) F.T)
  suffices h : (¬ ℓ ∣ 2*n) ∧ (¬ ∃ m : ℕ, 0 < m ∧ m < n ∧ (ℓ:ℤ) ∣ (U:ℤ)^m - (V:ℤ)^m) from
    local_chain_bound hh hcop hv hu hc hm hD he hA hy hs hα hn hz ℓ h.1 hmax F hl hT h.2
  by_cases ho : n = 1
  · subst n
    have ht : 0 < F.T := by
      rw [Rank.Fast.Mark.one_norm hv hu hc hp hz]
      omega
    have hn2 : ℓ ≠ 2 := by
      have he' := strip ht (by unfold excess; split <;> positivity : 0 < excess 2 F.T) hl hd
      rintro rfl
      simp [excess,Nat.factorization_pow,Nat.prime_two.factorization] at he'
    refine ⟨?_,by rintro ⟨m,hm',hm'',_⟩; omega⟩
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2*1) h
    have := hl.two_le
    omega
  have hn2 : 2 ≤ n := by omega
  have hq := quotients (hv.trans hu) hv hz F
  rw [paperPart,ite_eq_right ho] at hd
  have hl' := prime_gt_order hu hc hn2 hq hl hd
  refine ⟨fun h => ?_,no_small hu hc hn2 hq hl hd⟩
  rcases hl.dvd_mul.mp h with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · exact hl'.not_ge (Nat.le_of_dvd hn h)

end GenLocal
end BBP.Prime13
end

#print axioms BBP.Prime13.GenLocal.local_chain_bound
#print axioms BBP.Prime13.GenLocal.paper_maximal_product
#print axioms BBP.Prime13.GenLocal.paper_local_test
