import I180Calc
import I180EmbedDefs
/-! A proof of the arithmetic recurrence. Conjugation changes only the
Gaussian unit. The cubic root u need not be real. -/
noncomputable section
namespace BBP.I180
open Complex
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def atom (d : Seed) (u i : ℂ) := (d.r + (d.s:ℂ)*i) * u^d.e / 8

lemma gp_eval (d : Seed) (n : ℕ) {i : ℂ} (h : i^2 = -1) :
    ((d.r:ℂ) + (d.s:ℂ)*i)^n = ((gp d n).1:ℂ) + ((gp d n).2:ℂ)*i := by
  induction n with
  | zero => simp [gp]
  | succ n ih =>
    rw [pow_succ,ih,gp]
    dsimp only
    push_cast
    linear_combination ((gp d n).2:ℂ)*d.s*h

lemma pair_power (j : ℕ) (d : Seed) (n : ℕ) {u : ℂ} (hu : u^3=2) :
    atom d u I ^ n / (n:ℂ)^j + atom d u (-I) ^ n / (n:ℂ)^j =
      (scalar j d n : ℂ) * u^(d.e*n%3) := by
  have hp : (u^d.e)^n = 2^(d.e*n/3) * u^(d.e*n%3) := by
    rw [← pow_mul,← hu,← pow_mul,← pow_add]
    congr 1
    omega
  unfold atom scalar
  rw [div_pow,div_pow,mul_pow,mul_pow,gp_eval _ _ I_sq,
    gp_eval _ _ (show (-I)^2 = -1 by rw [neg_sq,I_sq]),hp]
  push_cast
  ring

lemma term_eval (j : ℕ) (d : Seed) (n : ℕ) {u : ℂ} (hu : u^3=2) :
    atom d u I ^ n / (n:ℂ)^j + atom d u (-I) ^ n / (n:ℂ)^j =
      val (coord j d 0 n) (coord j d 1 n) (coord j d 2 n) u := by
  rw [pair_power j d n hu]
  have hm : d.e*n%3 = 0 ∨ d.e*n%3 = 1 ∨ d.e*n%3 = 2 := by omega
  rcases hm with h|h|h <;> simp [coord,h,val]

lemma sum_eval (j : ℕ) (d : Seed) (m : ℕ) {u : ℂ} (hu : u^3=2) :
    (∑ n ∈ Finset.range m, atom d u I ^ (n+1) / ((↑(n+1 : ℕ):ℂ)^j)) +
    (∑ n ∈ Finset.range m, atom d u (-I) ^ (n+1) / ((↑(n+1 : ℕ):ℂ)^j)) =
    val (runSum j d 0 m) (runSum j d 1 m) (runSum j d 2 m) u := by
  induction m with
  | zero => simp [runSum,val]
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,add_add_add_comm,ih,term_eval j d (m+1) hu]
    simp only [runSum,val,Rat.cast_add]
    ring

theorem pair_eval (j : ℕ) (d : Seed) {u : ℂ} (hu : u^3=2) :
    cut j (atom d u I) + cut j (atom d u (-I)) =
    val (pair j d 0) (pair j d 1) (pair j d 2) u :=
  sum_eval j d 180 hu

#print axioms gp_eval
#print axioms pair_power
#print axioms pair_eval
end BBP.I180
end
