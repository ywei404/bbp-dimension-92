import AdmitAnalytic
import MixPeriod

/-!
# Exact sums after arbitrary finite mixtures and dilation

We retain the target coordinate in the linear span. The first result
requires no period, while the last two regroup genuine periodic outputs
into rational blocks of the declared type.
-/
noncomputable section
namespace BBP.Pairs
open Real BBP.Mix BBP.Transform Submodule
set_option maxHeartbeats 1200000

theorem dilated_sum {β δ : ℝ} {m : ℕ} (h : Domain β δ) (hm : 0 < m) :
    HasSum (fun n : ℕ => dilatedRaw β δ m n / ((n+1:ℕ):ℝ)^2) (π^2) := by
  let g (j : ℕ) := (if m ∣ j then (m:ℝ)^2 * raw β δ (j/m) else 0) / (j:ℝ)^2
  have hs : HasSum g (π^2) := by
    refine insert_zeros hm (raw_sum h) ?_ ?_
    · intro n
      unfold g
      rw [ite_eq_left (dvd_mul_right m n), Nat.mul_div_cancel_left _ hm,
        Nat.cast_mul, mul_pow, mul_div_mul_left _ _ (by positivity)]
    · intro j hj
      simp [g,hj]
  have hx := (hasSum_nat_add_iff' 1).mpr hs
  simpa only [Finset.sum_range_one,g,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),
    div_zero,sub_zero,dilatedRaw] using hx

theorem mixtures_sum {p : (ℕ → ℝ) × ℚ} (h : p ∈ span ℚ generators) :
    HasSum (fun n : ℕ => p.1 n / ((n+1:ℕ):ℝ)^2) ((p.2:ℝ) * π^2) := by
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨β,δ,m,h,_,hm,rfl⟩ := hp
    simpa using dilated_sum h hm
  | zero => simp
  | add p q _ _ hp hq =>
    simpa only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Rat.cast_add,add_mul,add_div]
      using hp.add hq
  | smul a p _ hp =>
    simpa only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply, Rat.smul_def, smul_eq_mul,
      Rat.cast_mul,mul_assoc,mul_div_assoc] using hp.mul_left (a:ℝ)

theorem combination_sum {g : ℕ → ℚ} {v : ℚ} (h : Combination g v) :
    HasSum (fun n : ℕ => (g (n+1):ℝ) / ((n+1:ℕ):ℝ)^2) ((v:ℝ) * π^2) :=
  mixtures_sum ((in_span_iff (fun n => (g (n+1) : ℝ)) v).mpr ⟨g,h,fun _ => rfl⟩)

theorem block_sum {g : ℕ → ℚ} {v B : ℚ} {N : ℕ}
    (hn : 0 < N) (h : Combination g v) (hp : Period g N B) :
    HasSum (term 2 B N g) ((v:ℝ) * π^2) := by
  refine (group_hasSum hn (combination_sum h)).congr_fun ?_
  intro n
  rw [term, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun j _ => j+1) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j,Finset.mem_range.mp hj⟩
  · exact fun _ _ _ _ he => Nat.add_right_cancel he
  · intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    exact ⟨j-1,Finset.mem_range.mpr (by omega),Nat.sub_add_cancel hj⟩
  · intro j _
    rw [Nat.add_assoc (N*n) j 1, Nat.mul_comm N n, Nat.add_comm (n*N) (j+1),
      hp.iterate n _ (Nat.succ_pos j), Rat.cast_div, Rat.cast_pow, div_eq_mul_inv (g (j+1):ℝ),
      ← inv_pow, mul_comm (g (j+1):ℝ), mul_div_assoc]

theorem realized_sum {N : ℕ} {B : ℚ} (h : PairedRealized N B) :
    ∃ g : ℕ → ℚ, Combination g 1 ∧ Period g N B ∧ HasSum (term 2 B N g) (π^2) := by
  obtain ⟨hn,_,g,hg,hp⟩ := (paired_realized_iff N B).mp h
  exact ⟨g,hg,hp, by simpa using block_sum hn hg hp⟩

#print axioms dilated_sum
#print axioms mixtures_sum
#print axioms combination_sum
#print axioms block_sum
#print axioms realized_sum
end BBP.Pairs
end
