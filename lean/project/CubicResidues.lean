import CubicKernel

/-! # Two rational dilogarithm differences and their residue-class projections -/
noncomputable section
namespace BBP.Angle
open BBP.Second BBP.Evaluations BBP.Evaluations.Cube BBP.Evaluations.Nine
open BBP.Dimension (u)
set_option maxHeartbeats 2700000

def diff (e : ℂ) (n : ℕ) := K ((t:ℂ)^2) n - K (((t:ℂ)*e)^2) n

private theorem orbit {e : ℂ} (he : e=w ∨ e=w^2) :
    e^3 = 1 ∧
    ((t:ℂ)^2)^3 = 1/2 ∧ (((t:ℂ)*e)^2)^3 = 1/2 ∧
    H9 ((t:ℂ)^2) - H9 (((t:ℂ)*e)^2) = 14*(Real.pi:ℂ)^2/3 := by
  have hq : (t^2)^3 = 1/2 := by rw [← pow_mul,t6]
  have h : ((t:ℂ)^2)^3 = 1/2 := by rw [← Complex.ofReal_pow,← Complex.ofReal_pow,hq]; norm_num
  have h3 : e^3 = 1 := by
    rcases he with rfl|rfl
    · exact w3
    rw [← pow_mul,show 2*3=3*2 by decide,pow_mul,w3,one_pow]
  refine ⟨h3,h,?_,?_⟩
  · rw [mul_pow,mul_pow,h,← pow_mul,show 2*3=3*2 by decide,pow_mul,h3,one_pow,mul_one]
  obtain ⟨hp,hm⟩ := both9 (by exact pow_pos t_pos 2) hq
  rw [Complex.ofReal_pow] at hp hm
  rw [mul_pow]
  rcases he with rfl|rfl
  · rwa [← hp]
  rwa [show (w^2)^2=w by rw [← pow_mul,show 2*2=3+1 by decide,pow_succ,w3,one_mul]]

theorem diff_cert {e : ℂ} (he : e=w ∨ e=w^2) : Cert (diff e) (14/3:ℂ) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := orbit he
  have hp : RationalPowers (diff e) := by
    refine ((K_powers ((t:ℂ)^2)).add ((K_powers (((t:ℂ)*e)^2)).smul (-1))).congr ?_
    intro n _
    simp [diff,sub_eq_add_neg]
  have hd := (K_dilog h₁).sub (K_dilog h₂)
  rw [h₃,show 14*(Real.pi:ℂ)^2/3 = ((14/3:ℚ):ℂ)*(Real.pi:ℂ)^2 by push_cast; ring] at hd
  have hc := Cert.rational (x:=14/3) hp (hd.congr_fun (by intro n; rw [diff,sub_div]))
  simpa using hc

theorem diff_zero {e : ℂ} (he : e=w ∨ e=w^2) :
    HasSum (fun n : ℕ => diff e n / (n:ℂ)) 0 := by
  obtain ⟨_,h₁,h₂,_⟩ := orbit he
  have hl := (K_log h₁).sub (K_log h₂)
  rw [sub_self] at hl
  exact hl.congr_fun (by intro n; rw [diff,sub_div])

private theorem trace (m : ℕ) :
    1+w^m+(w^2)^m = if m%3=0 then 3 else 0 := by
  have hm : w^m = w^(m%3) := by
    conv_lhs => rw [← Nat.mod_add_div m 3,pow_add,pow_mul,w3,one_pow,mul_one]
  rw [← pow_mul w 2 m,Nat.mul_comm 2 m,pow_mul,hm]
  have hs : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  rcases hs with h|h|h
  · norm_num [h]
  · norm_num [h]
    linear_combination wsum
  norm_num [h]
  linear_combination w* w3 + wsum

def gain (s : ℕ) (e : ℂ) := -(u:ℂ)^s * e^s / 3

theorem projected {s : ℕ} (hs : s=1 ∨ s=2) (n : ℕ) :
    gain s w*diff w n + gain s (w^2)*diff (w^2) n = (dRat s n:ℂ) := by
  have a := (orbit (e:=w) (Or.inl rfl)).1
  have b := (orbit (e:=w^2) (Or.inr rfl)).1
  have hz := trace s
  rw [ite_eq_right (by omega : ¬ s%3=0)] at hz
  have ht := trace (s+n)
  rw [pow_add,pow_add] at ht
  have hw : (dRat s n:ℂ) = (weight s n:ℂ)*(d n:ℂ) := by
    rw [← Complex.ofReal_mul,(weighted hs n).2]
    norm_cast
  rw [gain,gain,diff,diff,K_at t rfl,
    K_at _ (by rw [mul_pow,a,mul_one]),K_at _ (by rw [mul_pow,b,mul_one]),
    mul_pow (t:ℂ) w,mul_pow (t:ℂ) (w^2),hw,weight]
  by_cases hn : n%3 = (2*s)%3
  · rw [ite_eq_left hn]
    rw [ite_eq_left (by omega : (s+n)%3=0)] at ht
    push_cast
    linear_combination ((u:ℂ)^s * (d n:ℂ) * (t:ℂ)^n / 3) * (ht - hz)
  rw [ite_eq_right hn]
  rw [ite_eq_right (by omega : ¬ (s+n)%3=0)] at ht
  push_cast
  linear_combination ((u:ℂ)^s * (d n:ℂ) * (t:ℂ)^n / 3) * (ht - hz)

theorem projected_cert {s : ℕ} (hs : s=1 ∨ s=2) :
    Cert (fun n => (dRat s n:ℂ)) (14/9*(u:ℂ)^s) := by
  have h := ((diff_cert (e:=w) (Or.inl rfl)).smul (gain s w)).add
    ((diff_cert (e:=w^2) (Or.inr rfl)).smul (gain s (w^2)))
  have hz := trace s
  rw [ite_eq_right (by omega : ¬ s%3=0)] at hz
  have he : gain s w*(14/3) + gain s (w^2)*(14/3) = 14/9*(u:ℂ)^s := by
    unfold gain
    linear_combination -14/9*(u:ℂ)^s * hz
  rw [he] at h
  exact h.congr (fun n _ => projected hs n)

theorem projected_zero {s : ℕ} (hs : s=1 ∨ s=2) :
    HasSum (fun n : ℕ => (dRat s n:ℂ)/(n:ℂ)) 0 := by
  have h := ((diff_zero (e:=w) (Or.inl rfl)).mul_left (gain s w)).add
    ((diff_zero (e:=w^2) (Or.inr rfl)).mul_left (gain s (w^2)))
  rw [mul_zero,mul_zero,add_zero] at h
  refine h.congr_fun ?_
  intro n
  rw [← projected hs n,add_div,mul_div_assoc,mul_div_assoc]

#print axioms projected
#print axioms projected_cert
#print axioms projected_zero
end BBP.Angle
end
