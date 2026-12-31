import AbelLiftMoment

/-! Scaling of the chosen logarithms and cancellation of the two
corrections in the cubic orbit. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations BBP.Evaluations.Nine BBP.Pent
set_option maxHeartbeats 1800000

lemma Logs.power (L : Logs) {a : ℂ} (h : L.G a) (n : ℕ) :
    L.G (a^n) ∧ L.s (a^n) = n*L.s a := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul,L.one,L.unit,and_self]
  | succ n ih =>
    rw [pow_succ,L.add ih.1 h,ih.2,Nat.cast_succ,add_mul,one_mul]
    exact ⟨L.mul ih.1 h,rfl⟩

lemma Logs.four (L : Logs) {a x : ℂ} (ha : L.G a) (hx : L.G x)
    (m : ℕ) (h : a^4 = -(x^m)) : L.s a = (m:ℂ)*L.s x/4 := by
  have he := (L.power ha 4).2
  rw [h,L.sign (L.power hx m).1,(L.power hx m).2] at he
  push_cast at he
  linear_combination -he/4

lemma gauss_power {x a : ℂ} (hx : x^3 = 1/2) (ha : a^4 = -4) :
    (a*x^2)^4 = -(x^2) ∧ (-a/2*x)^4 = -(x^10) := by
  have h : x^6 = 1/4 := by rw [show 6=3*2 by decide,pow_mul,hx];norm_num
  constructor
  · rw [mul_pow,ha]
    linear_combination -4*x^2*h
  rw [mul_pow,div_pow,show (-a)^4 = a^4 by ring,ha]
  linear_combination x^4*h

lemma gauss_p : (1+I)^4 = -4 := by linear_combination (I^2+4*I+5)*I_sq
lemma gauss_m : (1-I)^4 = -4 := by linear_combination (I^2-4*I+5)*I_sq

def sevenC (x : ℂ) (f : ℂ → ℂ) : ℂ :=
  -26*f x - 54*f (-x) - 14*f (-x^2) +
    16*(f ((1+I)*x^2) + f ((1-I)*x^2)) +
    4*(f (-(1+I)/2*x) + f (-(1-I)/2*x))

lemma logs_weighted {L : Logs} {x : ℂ} (h : SevenOK L x) (hx : x^3 = 1/2)
    (f : ℂ → ℂ) : sevenC x (fun z => L.s z * f z) = (L.s x / 2) * weighted f x := by
  obtain ⟨h1,_,_,h4,h5,h6,h7⟩ := h
  obtain ⟨hp,hp'⟩ := gauss_power hx gauss_p
  obtain ⟨hm,hm'⟩ := gauss_power hx gauss_m
  simp only [sevenC,weighted,L.sign h1.1,L.sign (L.power h1.1 2).1,(L.power h1.1 2).2,
    L.four h4.1 h1.1 _ hp,L.four h5.1 h1.1 _ hm,
    L.four h6.1 h1.1 _ hp',L.four h7.1 h1.1 _ hm']
  push_cast
  ring

def correction (L : Logs) (a : ℂ) :=
  9*log (1-a) - 3*log (1-a^3) - (9*L.s (1-a)-3*L.s (1-a^3))/2

lemma weighted_linear (x : ℂ) (f g h k : ℂ → ℂ) :
    weighted (fun z => 9*f z-3*g z-(9*h z-3*k z)/2) x =
      9*weighted f x-3*weighted g x-(9*weighted h x-3*weighted k x)/2 := by
  unfold weighted
  ring

theorem cancellation {L : Logs} {x : ℂ} (h : SevenOK L x) (hx : x^3 = 1/2) :
    sevenC x (fun z => L.s z * correction L z) = 0 := by
  rw [logs_weighted h hx]
  have e : weighted (correction L) x =
      9*G 1 x-3*G 3 x-(9*splitG L 1 x-3*splitG L 3 x)/2 := by
    unfold correction
    simpa only [G,splitG,pow_one] using weighted_linear x
      (fun z => log (1-z)) (fun z => log (1-z^3))
      (fun z => L.s (1-z)) (fun z => L.s (1-z^3))
  rw [e,third_moment hx,split_third h hx]
  ring

#print axioms logs_weighted
#print axioms cancellation
end BBP.Abel
end
