import LogGridIntervals

/-! # The odd tests eliminate two heights and leave at most a line at height three -/
noncomputable section
namespace BBP.LogGrid
open BBP.Prime13 BBP.Transform BBP.SmallKernel
set_option maxHeartbeats 2800000
set_option maxRecDepth 16384

variable {ρ : ℝ}

theorem det2 (hp : 0 < ρ) (he : ρ^(2*2) = 1/2) :
    0 < odd 2 1 ρ h2a * odd 2 11 ρ h2b - odd 2 1 ρ h2b * odd 2 11 ρ h2a := by
  have hx := odd_h2a_1 hp he
  have hy := odd_h2b_11 hp he
  have hz := odd_h2b_1 hp he
  have hw := odd_h2a_11 hp he
  have hxy := mul_le_mul_of_nonneg_right hx.1.le (by linarith only [hy.1] : 0 ≤ odd 2 11 ρ h2b)
  have hzw := mul_le_mul_of_nonneg_right hz.2.le (by linarith only [hw.1] : 0 ≤ odd 2 11 ρ h2a)
  linarith only [hxy,hzw,hy.2,hw.1]

theorem kill2 (A : ℕ → ℚ) (hr : OnResidue 2 240 1 A)
    (hs : HasSum (term 1 (2^60) 240 A) 0) (hp : 0 < ρ) (he : ρ^(2*2) = 1/2)
    (ht : odd 2 1 ρ A = 0) (ht' : odd 2 11 ρ A = 0) : array 240 A = 0 := by
  obtain ⟨a,b,ha⟩ := span2 A hr hs
  rw [odd_pair (h:=2) 1 ρ ha] at ht
  rw [odd_pair (h:=2) 11 ρ ha] at ht'
  have hd := (det2 hp he).ne'
  have ha' : (a:ℝ) = 0 := by
    apply mul_right_cancel₀ hd
    rw [zero_mul]
    linear_combination odd 2 11 ρ h2b * ht - odd 2 1 ρ h2b * ht'
  have hb' : (b:ℝ) = 0 := by
    apply mul_right_cancel₀ hd
    rw [zero_mul]
    linear_combination odd 2 1 ρ h2a * ht' - odd 2 11 ρ h2a * ht
  rw [ha,show a = 0 by exact_mod_cast ha',show b = 0 by exact_mod_cast hb']
  simp

theorem kill5 (A : ℕ → ℚ) (hr : OnResidue 5 600 1 A)
    (hs : HasSum (term 1 (2^60) 600 A) 0) (hp : 0 < ρ) (he : ρ^(2*5) = 1/2)
    (ht : odd 5 1 ρ A = 0) : array 600 A = 0 := by
  obtain ⟨a,ha⟩ := span5 A hr hs
  rw [odd_single (h:=5) 1 ρ ha] at ht
  have hn : odd 5 1 ρ h5a ≠ 0 := by linarith [(odd_h5a_1 hp he).2]
  have hz := (mul_eq_zero.mp ht).resolve_right hn
  rw [ha,show a = 0 by exact_mod_cast hz,zero_smul]

theorem line3 (A : ℕ → ℚ) (hr : OnResidue 3 360 1 A)
    (hs : HasSum (term 1 (2^60) 360 A) 0) (hp : 0 < ρ) (he : ρ^(2*3) = 1/2)
    (ht : odd 3 1 ρ A = 0)
    (B : ℕ → ℚ) (hr' : OnResidue 3 360 1 B) (hs' : HasSum (term 1 (2^60) 360 B) 0)
    (ht' : odd 3 1 ρ B = 0) (hb : B 1 ≠ 0) :
    ∃ q : ℚ, array 360 A = q • array 360 B := by
  obtain ⟨a,b,ha⟩ := span3 A hr hs
  obtain ⟨c,d,hc⟩ := span3 B hr' hs'
  rw [odd_pair (h:=3) 1 ρ ha] at ht
  rw [odd_pair (h:=3) 1 ρ hc] at ht'
  have hn : odd 3 1 ρ h3a ≠ 0 := by linarith [(odd_h3a_1 hp he).2]
  have hd : d ≠ 0 := by
    intro he'
    rw [he',Rat.cast_zero,zero_mul,add_zero] at ht'
    have hz := (mul_eq_zero.mp ht').resolve_right hn
    rw [he',show c = 0 by exact_mod_cast hz,zero_smul,zero_smul,add_zero] at hc
    exact hb (congrFun hc 0)
  have hdet : (a:ℝ)*d = b*(c:ℝ) := by
    apply mul_right_cancel₀ hn
    linear_combination (d:ℝ)*ht - (b:ℝ)*ht'
  have hdet' : a*d=b*c := by exact_mod_cast hdet
  refine ⟨b/d,?_⟩
  rw [ha,hc,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hd,div_mul_eq_mul_div,
    ← hdet',mul_div_cancel_right₀ _ hd]

#print axioms det2
#print axioms kill2
#print axioms kill5
#print axioms line3
end BBP.LogGrid
end
