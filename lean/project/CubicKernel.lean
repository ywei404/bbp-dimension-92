import CubicMoments

/-! # Explicit rational Fourier weights for the cubic projection -/
noncomputable section
namespace BBP.Angle
open Complex
set_option maxHeartbeats 2800000

private theorem power_atom (m n : ℕ) (a v : ℂ) :
    atom m (a*v^m) n = (if m ∣ n then (m:ℂ)^2 * a^(n/m) else 0) * v^n := by
  unfold atom
  split
  next hd => rw [mul_pow,← pow_mul,Nat.mul_div_cancel' hd,mul_assoc]
  rw [zero_mul]

private theorem plain_atom (m n : ℕ) (v : ℂ) :
    atom m (v^m) n = (if m ∣ n then (m:ℂ)^2 else 0) * v^n := by
  simpa using power_atom m n 1 v

private theorem even_atom (v : ℂ) (j : ℕ) :
    -26*atom 2 (v^2) j - 54*atom 2 (-(v^2)) j - 14*atom 4 (-(v^2)^2) j =
    (correction j : ℂ)*v^j := by
  rw [plain_atom,show -(v^2) = -1*v^2 by ring,show -(v^2)^2 = -1*v^4 by ring,
    power_atom,power_atom]
  unfold correction
  have parity (k : ℕ) : (-1:ℂ)^k = (-1:ℂ)^(k%2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2, pow_add,pow_mul]
    norm_num
  rw [parity (j/2),parity (j/4)]
  have h₁ : 2 ∣ j ↔ 2 ∣ j%8 := by omega
  have h₂ : 4 ∣ j ↔ 4 ∣ j%8 := by omega
  simp only [h₁,h₂,show j/2%2 = (j%8)/2%2 by omega,
    show j/4%2 = (j%8)/4 by omega,show j/2%4 = (j%8)/2 by omega]
  generalize he : j%8 = r
  have hr : r < 8 := by omega
  interval_cases r <;> norm_num <;> ring

private theorem gauss (j : ℕ) :
    ((1+I)*(t:ℂ)^3)^j + ((1-I)*(t:ℂ)^3)^j = 2*↑(Real.cos (j*(Real.pi/4))) := by
  have hp : (1+I)*(t:ℂ)^3 = exp (↑(Real.pi/4)*I) := by
    rw [← ofReal_pow,t3,exp_mul_I,← ofReal_cos,← ofReal_sin,
      Real.cos_pi_div_four,Real.sin_pi_div_four]
    ring
  have hm : (1-I)*(t:ℂ)^3 = exp (-(↑(Real.pi/4))*I) := by
    rw [← ofReal_pow,t3,exp_mul_I,cos_neg,sin_neg,← ofReal_cos,← ofReal_sin,
      Real.cos_pi_div_four,Real.sin_pi_div_four]
    ring
  rw [hp,hm,← exp_natCast_mul,← exp_natCast_mul,ofReal_cos,ofReal_mul,
    ofReal_natCast,Complex.cos]
  ring_nf

private theorem fifth_atom (v : ℂ) (hv : v^3 = (t:ℂ)^3) {a : ℂ} (ha : a^4 = -4) :
    (a*v^4)^5 = -a/2*v^2 := by
  have h6 : v^6 = 1/2 := by
    rw [show (6:ℕ)=3*2 by decide,pow_mul,hv,← pow_mul,← ofReal_pow,t6]; norm_num
  rw [mul_pow,show (a:ℂ)^5 = a^4*a by ring,ha,
    show ((v:ℂ)^4)^5 = (v^6)^3*v^2 by ring,h6]
  ring

private theorem gauss_pair (v : ℂ) (hv : v^3 = (t:ℂ)^3) (j : ℕ) :
    ((1+I)*v^4)^j + ((1-I)*v^4)^j = 2*↑(Real.cos (j*(Real.pi/4)))*v^j := by
  rw [show (v:ℂ)^4 = v^3 * v by ring,hv,← mul_assoc,← mul_assoc,mul_pow _ v,mul_pow _ v,
    ← add_mul,gauss]

theorem K_at (v : ℂ) (hv : v^3 = (t:ℂ)^3) (j : ℕ) :
    K (v^2) j = (d j:ℂ)*v^j := by
  have hp : (1+I)^4 = -4 := by
    linear_combination (I^2+4*I+5)*I_sq
  have hm : (1-I)^4 = -4 := by
    linear_combination (I^2-4*I+5)*I_sq
  have a1 (x : ℂ) : atom 1 x j = x^j := by simp [atom]
  rw [K,even_atom,show (v^2)^2 = v^4 by ring,a1,a1,gauss_pair v hv,
    ← fifth_atom v hv hp,← fifth_atom v hv hm,plain_atom,plain_atom,← mul_add,gauss_pair v hv,d]
  split <;> push_cast <;> ring

#print axioms K_at
end BBP.Angle
end
