import Admit
import MixPeriod

/-!
# The six angle pairs and their rational data

The auxiliary trace restores the even radial correction to each normalized
coefficient sequence. One common period of 24 suffices for all six checks.
-/

noncomputable section
namespace BBP.Pairs
open Real BBP.Mix

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

def beta : Row → ℝ := ![π/6,π/4,π/6,π/3,π/4,π/6]
def delta : Row → ℝ := ![0,0,π/6,0,π/6,π/4]

theorem row_domain (i : Row) : Domain (beta i) (delta i) := by
  fin_cases i <;> simp [Domain, beta, delta] <;> constructor <;> first | linarith [pi_pos] |
    (constructor <;> first | linarith [pi_pos] | (constructor <;> linarith [pi_pos]))

theorem six_iff_rows {β δ : ℝ} : Six β δ ↔ ∃ i, β = beta i ∧ δ = delta i := by
  constructor
  · intro h
    rcases h with t|t|t|t|t|t
    · exact ⟨0,t⟩
    · exact ⟨1,t⟩
    · exact ⟨2,t⟩
    · exact ⟨3,t⟩
    · exact ⟨4,t⟩
    · exact ⟨5,t⟩
  · rintro ⟨i,rfl,rfl⟩
    fin_cases i <;> simp [Six,beta,delta]

def qrow : Row → ℚ := ![1/4,1/2,1/3,3/4,2/3,1/2]
def vrow : Row → ℚ := ![1/2,0,1/2,-1/2,0,1/2]
def wrow : Row → ℚ := ![1,1,1/2,1,1/2,0]
def normalizer : Row → ℚ := ![36,16,36,9,16,36]
def traceA (i : Row) := 2*(1-vrow i)
def traceC (i : Row) := traceA i - 2*qrow i*(1+vrow i)

private theorem positive_table : ∀ i : Row, 0 < qrow i ∧
    1 < |((qrow i)^12)⁻¹| ∧ 0 < normalizer i ∧
    0 < wrow i + 1 ∧ qrow i * (wrow i + 1) = 1 - vrow i := by
  decide +kernel

theorem table_positive (i : Row) : 0 < qrow i ∧ 1 < |((qrow i)^12)⁻¹| ∧ 0 < normalizer i :=
  ⟨(positive_table i).1, (positive_table i).2.1, (positive_table i).2.2.1⟩

theorem angle_table (i : Row) : cos (2 * beta i) = (vrow i : ℝ) ∧
    cos (2 * delta i) = (wrow i : ℝ) ∧ (π / beta i)^2 = (normalizer i : ℝ) := by
  have first : cos (2 * (π / 6)) = 1/2 := by
    rw [show 2*(π/6) = π/3 by ring, cos_pi_div_three]
  have second : cos (2 * (π / 4)) = 0 := by
    rw [show 2*(π/4) = π/2 by ring, cos_pi_div_two]
  have third : cos (2 * (π / 3)) = -1/2 := by
    rw [show 2*(π/3) = π-π/3 by ring, cos_pi_sub, cos_pi_div_three]
    ring
  fin_cases i <;> norm_num [beta,delta,vrow,wrow,normalizer, first,second,third]

theorem radius_row (i : Row) : radius (beta i) (delta i) ^ 2 = (qrow i : ℝ) := by
  obtain ⟨v,w,_⟩ := angle_table i
  have h := radius_identity (row_domain i)
  rw [v,w] at h
  obtain ⟨_,_,_,hp,e⟩ := positive_table i
  have hn : 0 < (wrow i:ℝ)+1 := by exact_mod_cast hp
  apply mul_right_cancel₀ hn.ne'
  rw [h]
  exact_mod_cast e.symm

/-- Compatibility of the common shifts across the two different dyadic
lengths in the undifferenced sixth pair. -/
private theorem common24 (i : Row) :
    Period (seq i) 24 ((qrow i)^12)⁻¹ := by
  let k : Row → ℕ := ![4,3,2,2,1,2]
  have h : ∀ i : Row, k i * len i = 24 ∧ base i ^ k i = ((qrow i)^12)⁻¹ := by
    unfold k
    decide +kernel
  have g := (seq_period i).iterate (k i)
  rw [(h i).1, (h i).2] at g
  exact g

theorem pair_period24 (i : Row) : Period (pair i) 24 ((qrow i)^12)⁻¹ := by
  by_cases hi : i = 5
  · subst i
    have eq : qrow 1 = qrow 5 := by rfl
    intro j hj
    simp only [pair, ite_true, (common24 1) j hj, (common24 5) j hj, eq]
    ring
  · simpa only [show pair i = seq i from funext (fun j => ite_eq_right hi)] using common24 i

/-- Both radial roots contribute at even indices. -/
def radial (q : ℚ) (n : ℕ) : ℚ := if n % 2 = 0 then 2*q^(n/2) else 0

def T (i : Row) (n : ℕ) : ℚ :=
  (if n = 0 then 0 else pair i n) / normalizer i + radial (qrow i) n

private theorem trace_period (i : Row) (n : ℕ) : T i (n+24) = (qrow i)^12 * T i n := by
  by_cases hn : n = 0
  · subst n
    exact (show ∀ i : Row, T i 24 = (qrow i)^12 * T i 0 by decide +kernel) i
  simp only [T, ite_eq_right hn, ite_eq_right (show n+24 ≠ 0 by omega), pair_period24 i n
    (Nat.pos_of_ne_zero hn), div_inv_eq_mul, radial,
    show (n+24)%2 = n%2 by omega, show (n+24)/2 = n/2+12 by omega, pow_add]
  split <;> ring

theorem T_init : ∀ i : Row, T i 0 = 2 ∧ T i 1 = traceA i/2 ∧
    T i 2 = (traceA i^2-2*traceC i)/2 - 2*qrow i ∧
    T i 3 = (traceA i^3-3*traceA i*traceC i-3*traceA i*qrow i)/2 := by
  decide +kernel

private def Recurrence (i : Row) (n : ℕ) : Prop :=
  T i (n+4) = traceA i * T i (n+3) - (traceC i + 2*qrow i) * T i (n+2)
    + traceA i*qrow i * T i (n+1) - qrow i^2 * T i n

set_option maxHeartbeats 18000000 in
private theorem checked24 : ∀ i : Row, ∀ n : Fin 24, Recurrence i n.val := by
  unfold Recurrence
  decide +kernel

theorem T_step (i : Row) (n : ℕ) :
    T i (n+4) = traceA i * T i (n+3) - (traceC i + 2*qrow i) * T i (n+2)
      + traceA i*qrow i * T i (n+1) - qrow i^2 * T i n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 24
    · exact checked24 i ⟨n,hn⟩
    have he := ih (n-24) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n = m + 24 := ⟨n-24, by omega⟩
    subst n
    rw [Nat.add_sub_cancel] at he
    rw [show m+24+4 = m+4+24 by omega, show m+24+3 = m+3+24 by omega,
        show m+24+2 = m+2+24 by omega, show m+24+1 = m+1+24 by omega]
    simp only [trace_period]
    rw [he]
    ring

#print axioms row_domain
#print axioms six_iff_rows
#print axioms angle_table
#print axioms radius_row
#print axioms pair_period24
#print axioms T_init
#print axioms T_step

end BBP.Pairs
end
