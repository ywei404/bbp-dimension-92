import BBP1415

/-! Rational-coordinate dilogarithm certificates. The index set is arbitrary
and the identities only use positive indices. -/
noncomputable section
namespace BBP.Second
set_option maxHeartbeats 1200000

def RationalPowers (f : ℕ → ℂ) : Prop :=
  ∃ (ι : Type) (_inst : Fintype ι) (α : ι → ℂ) (q : ι → ℚ),
    ∀ n : ℕ, 0 < n → f n = ∑ i : ι, (q i : ℂ) * (α i)^n

def Cert (f : ℕ → ℂ) (x : ℂ) : Prop :=
  ∃ (ι : Type) (_inst : Fintype ι) (α w : ι → ℂ),
    (∀ n : ℕ, 0 < n → f n = ∑ i : ι, w i * (α i)^n) ∧
    ∀ F : ℂ →ₗ[ℚ] ℂ, HasSum (fun n : ℕ => (∑ i : ι, F (w i) * (α i)^n)/(n:ℂ)^2)
      (F x * (Real.pi:ℂ)^2)

variable {f g : ℕ → ℂ} {x y : ℂ}
theorem RationalPowers.pure (z : ℂ) : RationalPowers (fun n => z^n) :=
  ⟨Unit,inferInstance,fun _ => z,fun _ => 1,by simp⟩

theorem RationalPowers.congr (hf : RationalPowers f)
    (h : ∀ n : ℕ, 0 < n → f n = g n) : RationalPowers g := by
  obtain ⟨ι,I,α,q,he⟩ := hf
  exact ⟨ι,I,α,q,fun n hn => (h n hn).symm.trans (he n hn)⟩

theorem RationalPowers.smul (hf : RationalPowers f) (k : ℚ) :
    RationalPowers (fun n => (k:ℂ) * f n) := by
  obtain ⟨ι,I,α,q,he⟩ := hf
  refine ⟨ι,I,α,fun i => k*q i,?_⟩
  intro n hn
  simp only [he n hn,Finset.mul_sum,Rat.cast_mul,mul_assoc]

theorem RationalPowers.add (hf : RationalPowers f) (hg : RationalPowers g) :
    RationalPowers (f + g) := by
  obtain ⟨ι,I,α,q,he⟩ := hf
  obtain ⟨κ,K,β,r,hg⟩ := hg
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim α β,Sum.elim q r,?_⟩
  intro n hn
  simp [Fintype.sum_sum_type,he n hn,hg n hn]

theorem RationalPowers.mul (hf : RationalPowers f) (hg : RationalPowers g) :
    RationalPowers (f * g) := by
  obtain ⟨ι,I,α,q,he⟩ := hf
  obtain ⟨κ,K,β,r,hg⟩ := hg
  refine ⟨ι × κ,inferInstance,fun a => α a.1 * β a.2,fun a => q a.1 * r a.2,?_⟩
  intro n hn
  rw [Pi.mul_apply,he n hn,hg n hn,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  simp only [Rat.cast_mul,mul_pow]
  ring

theorem Cert.congr (hf : Cert f x) (h : ∀ n : ℕ, 0 < n → f n = g n) : Cert g x := by
  obtain ⟨ι,I,α,w,he,hs⟩ := hf
  exact ⟨ι,I,α,w,fun n hn => (h n hn).symm.trans (he n hn),hs⟩

theorem Cert.smul (hf : Cert f x) (k : ℂ) : Cert (fun n => k*f n) (k*x) := by
  obtain ⟨ι,I,α,w,he,hs⟩ := hf
  refine ⟨ι,I,α,fun i => k*w i,?_,?_⟩
  · intro n hn
    simp only [he n hn,Finset.mul_sum,mul_assoc]
  · intro F
    exact hs (F.comp ((LinearMap.mul ℚ ℂ) k))

theorem Cert.add (hf : Cert f x) (hg : Cert g y) : Cert (f+g) (x+y) := by
  obtain ⟨ι,I,α,w,he,hs⟩ := hf
  obtain ⟨κ,K,β,v,hg,ht⟩ := hg
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim α β,Sum.elim w v,?_,?_⟩
  · intro n hn
    simp [Fintype.sum_sum_type,he n hn,hg n hn]
  · intro F
    rw [map_add,add_mul]
    apply ((hs F).add (ht F)).congr_fun
    intro n
    simp [Fintype.sum_sum_type,add_div]

theorem map_rat_complex (F : ℂ →ₗ[ℚ] ℂ) (k : ℚ) : F k = (k:ℂ)*F 1 := by
  simpa [Algebra.smul_def] using F.map_smul k 1

theorem Cert.rational {x : ℚ} (hf : RationalPowers f)
    (hs : HasSum (fun n : ℕ => f n / (n:ℂ)^2) ((x:ℂ)*(Real.pi:ℂ)^2)) : Cert f (x:ℂ) := by
  obtain ⟨ι,I,α,q,he⟩ := hf
  refine ⟨ι,I,α,fun i => q i,he,?_⟩
  intro F
  rw [map_rat_complex,show (x:ℂ)*F 1*(Real.pi:ℂ)^2 = F 1*((x:ℂ)*(Real.pi:ℂ)^2) by ring]
  apply (hs.mul_left (F 1)).congr_fun
  intro n
  by_cases hn : n = 0
  · simp [hn]
  rw [he n (Nat.pos_of_ne_zero hn),← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_rat_complex]
  ring

#print axioms Cert.rational
#print axioms Cert.smul
#print axioms Cert.add
end BBP.Second
end

