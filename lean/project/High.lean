import CubicReference
import LogGridEliminate
import LogGridLink
import UnitRat

/-! Restriction of a certified row, before and after changing the residue. -/
noncomputable section
namespace BBP.Second
open BBP.Transform BBP.Prime13 BBP.Angle BBP.Grid BBP.Mix BBP.LogGrid BBP.SmallKernel
open BBP.Dimension (u)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

variable {A : ℕ → ℚ} {x : ℝ} {h r : ℕ}

theorem classify_unit (hh : h=2 ∨ h=3 ∨ h=5)
    (hr : OnResidue h (120*h) 1 A) (hz : HasSum (term 1 (2^60) (120*h) A) 0)
    (hs : Cert (fun n => (pack (2^60) (120*h) A n:ℂ)) (x:ℂ)) :
    array (120*h) A = 0 ∨
      (h=3 ∧ ∃ q : ℚ, array (120*h) A = q • array (120*h) (dRat 2)) := by
  let ρ := (1/2:ℝ)^(((2*h:ℕ):ℝ)⁻¹)
  have hpos : 0 < h := by omega
  have hp : 0 < ρ := by unfold ρ; positivity
  have he : ρ^(2*h) = 1/2 := by
    unfold ρ
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),inv_mul_cancel₀ (by positivity),
      Real.rpow_one]
  have ht := odd_of_cert hh (a:=1) (Or.inl rfl) hr hs hp he
  rcases hh with rfl|rfl|rfl
  · have ht' := odd_of_cert (h:=2) (a:=11) (by decide) (by decide) hr hs hp he
    exact Or.inl (kill2 A hr hz hp he ht ht')
  · obtain ⟨hr',hz',hs',_⟩ := reference (s:=2) (r:=1) (by decide) (by decide)
    have ht' := odd_of_cert (h:=3) (a:=1) (by decide) (by decide) hr' hs' hp he
    exact Or.inr ⟨rfl,line3 A hr hz hp he ht (dRat 2) hr' hz' ht' (by decide +kernel)⟩
  · exact Or.inl (kill5 A hr hz hp he ht)

def FamilyMap (h r : ℕ) : Prop :=
  ∃ T : (Fin (120*h) → ℚ) →ₗ[ℚ] (Fin (120*h) → ℚ),
    (∀ A C : ℕ → ℚ, OnResidue h (120*h) r A → OnResidue h (120*h) r C →
      T (array (120*h) A) = T (array (120*h) C) → array (120*h) A = array (120*h) C) ∧
    ∀ (A : ℕ → ℚ) (x : ℝ), OnResidue h (120*h) r A →
      HasSum (term 1 (2^60) (120*h) A) 0 →
      Cert (fun n => (pack (2^60) (120*h) A n:ℂ)) (x:ℂ) →
      ∃ C : ℕ → ℚ, ∃ y : ℝ, T (array (120*h) A) = array (120*h) C ∧
        OnResidue h (120*h) 1 C ∧ HasSum (term 1 (2^60) (120*h) C) 0 ∧
        Cert (fun n => (pack (2^60) (120*h) C n:ℂ)) (y:ℂ)

theorem classify_high (hh : h=2 ∨ h=3 ∨ h=5) (hr : r.Coprime h)
    (fam : FamilyMap h r) (ha : Mix.Active A) (hp : Period A (120*h) (2^60))
    (hres : OnResidue h (120*h) r A) (hz : HasSum (term 1 (2^60) (120*h) A) 0)
    (hs : Cert (fun n => (A n:ℂ)) (x:ℂ)) :
    h=3 ∧ ∃ (s : ℕ) (q : ℚ), (s=1 ∨ s=2) ∧ q ≠ 0 ∧
      (∀ j : ℕ, 0 < j → A j = q * dRat s j) ∧ x = (q:ℝ)*(14/9*u^s) := by
  obtain ⟨T,inj,tr⟩ := fam
  have hl : 0 < 120*h := by omega
  have nz (B : ℕ → ℚ) (hb : OnResidue h (120*h) r B) (h0 : array (120*h) B ≠ 0) :
      T (array (120*h) B) ≠ 0 := by
    intro he
    have heq : array (120*h) (fun _ => 0) = 0 := rfl
    exact h0 ((inj B (fun _ => 0) hb (by intro j hj hk hne; exact (hne rfl).elim)
      (by rw [heq,map_zero,he])).trans heq)
  obtain ⟨C,y,he,hC,hzC,hsC⟩ := tr A x hres hz
    (hs.congr (fun n hn => by rw [← period_eq_pack hl hp n hn]))
  have hn := nz A hres (Seven.active_array hl hp ha)
  have hnC : array (120*h) C ≠ 0 := he ▸ hn
  obtain ⟨h3,a,ea⟩ := (classify_unit hh hC hzC hsC).resolve_left hnC
  subst h
  obtain ⟨s,h₁,h₂⟩ : ∃ s : ℕ, (s=1 ∨ s=2) ∧ (2*s)%3=r%3 := by
    have hnd : ¬3 ∣ r := by
      intro h
      have ht := Nat.dvd_gcd h (dvd_refl 3)
      rw [hr.gcd_eq_one] at ht
      omega
    by_cases h : r%3=1
    · exact ⟨2,by omega⟩
    exact ⟨1,by omega⟩
  obtain ⟨hR,hzR,hsR,hnR⟩ := reference h₁ h₂
  obtain ⟨D,v,heD,hD,hzD,hsD⟩ := tr (dRat s) _ hR hzR hsR
  have hnD : array 360 D ≠ 0 := by rw [← heD]; exact nz _ hR hnR
  obtain ⟨_,b,eb⟩ := (classify_unit (h:=3) (by decide) hD hzD hsD).resolve_left hnD
  have hb : b ≠ 0 := fun h => hnD (by rw [eb,h,zero_smul])
  have ha0 : a ≠ 0 := fun h => hnC (by rw [ea,h,zero_smul])
  let q := a/b
  have hrq : OnResidue 3 360 r (q • dRat s) := by
    intro j hj hk he'
    apply hR j hj hk
    intro eq
    exact he' (by simp [eq])
  have harr : array 360 (q • dRat s) = q • array 360 (dRat s) := rfl
  have hq : array 360 A = array 360 (q • dRat s) := by
    refine inj A _ hres hrq ?_
    rw [harr,map_smul,heD,eb,he,ea,smul_smul,div_mul_cancel₀ _ hb]
  have pq : Period (q • dRat s) 360 (2^60) := by
    intro j hj
    simp only [Pi.smul_apply,smul_eq_mul,reference_period h₁ j hj,mul_div_assoc]
  have eq := Seven.period_agreement hl hp pq hq
  refine ⟨rfl,s,q,h₁,div_ne_zero ha0 hb,eq,?_⟩
  have hq' := (projected_cert h₁).smul (q:ℂ)
  have hv : Cert (fun n => (A n:ℂ)) ((q:ℂ)*(14/9*(u:ℂ)^s)) := by
    apply hq'.congr
    intro n hn
    rw [eq n hn,Pi.smul_apply,smul_eq_mul,Rat.cast_mul]
  apply Complex.ofReal_injective
  push_cast
  exact target_unique hs hv

#print axioms classify_high
end BBP.Second
end

