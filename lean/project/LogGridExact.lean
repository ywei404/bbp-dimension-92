import LogGridTransfer
import SevenMove

/-! # Exact classification of all normalized logarithmic kernels

On each listed grid, every coprime residue has precisely the dimension
specified by the height table. The sum over the nonempty kernels is 22.
-/
noncomputable section
namespace BBP.LogGrid
open Module BBP.Prime13 BBP.Prime13.Small BBP.Prime13.Small.Orbit
open BBP.Transform BBP.SmallKernel BBP.Mix
set_option maxHeartbeats 5500000
set_option maxRecDepth 32768

variable {U V N h E D r : ℕ} {S : List Orbit.Label}

private theorem rank_pair {x y : Fin N → ℚ} {P : Submodule ℚ (Fin N → ℚ)}
    (h : finrank ℚ P ≤ 2) (hx : x ∈ P) (hy : y ∈ P) (i j : Fin N)
    (hdet : x i * y j ≠ x j * y i) : finrank ℚ P = 2 := by
  have hi : LinearIndependent ℚ ![x,y] := by
    apply linearIndependent_fin2.mpr
    change y ≠ 0 ∧ ∀ a : ℚ, a • y ≠ x
    constructor
    · intro he
      exact hdet (by rw [he];simp)
    intro a he
    apply hdet
    rw [← he,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  rw [pair_span h hx hy i j hdet,finrank_span_eq_card hi,Fintype.card_fin]

private theorem rank_single {x : Fin N → ℚ} {P : Submodule ℚ (Fin N → ℚ)}
    (h : finrank ℚ P ≤ 1) (hx : x ∈ P) (i : Fin N) (hi : x i ≠ 0) :
    finrank ℚ P = 1 := by
  rw [single_span h hx i hi,finrank_span_singleton (fun e => hi (congrFun e i))]

private theorem h1_eq (U V E r : ℕ) :
    compact U V 1 E r = (value (((U:ℚ)/V)^E) (2*E*1)).ker := by
  apply inf_eq_right.mpr
  intro a _ j hj
  exact False.elim (hj (Subsingleton.elim _ _))

private theorem h1_mem {A : ℕ → ℚ} (hb : 1 < |((U:ℚ)/V)^E|)
    (hs : HasSum (term 1 (((U:ℚ)/V)^E) (2*E*1) A) 0) :
    array (2*E*1) A ∈ compact U V 1 E 1 :=
  (mem_compact hb).mpr ⟨fun _ _ _ _ => Subsingleton.elim _ _,hs⟩

theorem h1_rank (hl : Listed U V) (r : ℕ) :
    finrank ℚ (compact U V 1 (period U) r) = Z U 1 := by
  rw [h1_eq,← h1_eq U V (period U) 1]
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [h1_eq,show (↑(2:ℕ):ℚ)/↑(1:ℕ) = 2 by norm_num]
    exact finrank_common_kernel
  · change finrank ℚ (compact 3 1 1 12 1) = 2
    have hm {A : ℕ → ℚ} (hs : HasSum (term 1 (3^12) 24 A) 0) :
        array 24 A ∈ compact 3 1 1 12 1 :=
      h1_mem (by norm_num) (by rw [show (↑(3:ℕ):ℚ)/↑(1:ℕ) = 3 by norm_num]; exact hs)
    exact rank_pair bound31 (hm d3_zero) (hm t3_sum) 0 22 (by decide +kernel)
  · change finrank ℚ (compact 3 2 1 12 1) = 2
    exact rank_pair bound32 (h1_mem (by norm_num) d5_zero) (h1_mem (by norm_num) t32_sum)
      0 22 (by decide +kernel)
  · change finrank ℚ (compact 4 3 1 6 1) = 1
    exact rank_single bound43 (h1_mem (by norm_num) d4_zero) 0 (by decide +kernel)

theorem high_rank (hh : h=2 ∨ h=3 ∨ h=5) (hr : r.Coprime h) :
    finrank ℚ (compact 2 1 h 60 r) = Z 2 h := by
  have hp : 0 < h := by omega
  obtain ⟨T,hi,hm⟩ := Second.move_family hp hr
  have hx := reverse_rank (r:=r) hp T hi (by
    intro A ha
    obtain ⟨C,he,hc,hz,_⟩ := hm A ha
    exact ⟨C,he,hc,hz⟩)
  refine Nat.le_antisymm (high_bound hh hr) (le_trans ?_ hx)
  rcases hh with rfl|rfl|rfl
  · exact (rank_pair bound2 h2a_mem h2b_mem 0 2 (by decide +kernel)).ge
  · exact (rank_pair bound3 h3a_mem h3b_mem 0 9 (by decide +kernel)).ge
  · exact (rank_single bound5 h5a_mem 0 (by decide +kernel)).ge

theorem compact_exact (g : (⟨h,E,D,S⟩ : Grid) ∈ supports U V)
    (hl : Listed U V) (hr : r.Coprime h) : finrank ℚ (compact U V h E r) = Z U h := by
  by_cases hz : Z U h = 0
  · rw [zero_of_unlisted g hl hr hz,hz]
    simp
  have ht : (supports U V).all (fun t => decide (Z U t.h ≠ 0 → t.E = period U)) = true := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have he : E = period U := of_decide_eq_true (List.all_eq_true.mp ht _ g) hz
  subst E
  by_cases h1 : h = 1
  · subst h
    exact h1_rank hl r
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hh : h=2 ∨ h=3 ∨ h=5 := by
      by_contra! hn
      simp [Z,h1,hn.1,hn.2.1,hn.2.2] at hz
    exact high_rank hh hr
  all_goals simp [Z,h1] at hz

theorem twenty_two :
    finrank ℚ (compact 2 1 1 60 1) + finrank ℚ (compact 2 1 2 60 1) +
    finrank ℚ (compact 2 1 3 60 1) + finrank ℚ (compact 2 1 3 60 2) +
    finrank ℚ (compact 2 1 5 60 1) + finrank ℚ (compact 2 1 5 60 2) +
    finrank ℚ (compact 2 1 5 60 3) + finrank ℚ (compact 2 1 5 60 4) +
    finrank ℚ (compact 3 1 1 12 1) + finrank ℚ (compact 3 2 1 12 1) +
    finrank ℚ (compact 4 3 1 6 1) = 22 := by
  have lo (U V : ℕ) (hl : Listed U V) (e : ℕ) (he : period U = e) :
      finrank ℚ (compact U V 1 e 1) = Z U 1 := by rw [← he];exact h1_rank hl 1
  have hi (h r : ℕ) (hh : h=2 ∨ h=3 ∨ h=5) (hr : r.Coprime h) := high_rank hh hr
  rw [lo 2 1 (Or.inl ⟨rfl,rfl⟩) 60 rfl,hi 2 1 (by decide) (by decide),
    hi 3 1 (by decide) (by decide),hi 3 2 (by decide) (by decide),
    hi 5 1 (by decide) (by decide),hi 5 2 (by decide) (by decide),
    hi 5 3 (by decide) (by decide),hi 5 4 (by decide) (by decide),
    lo 3 1 (Or.inr (Or.inl ⟨rfl,rfl⟩)) 12 rfl,lo 3 2 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) 12 rfl,
    lo 4 3 (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))) 6 rfl]
  decide

#print axioms compact_exact
#print axioms twenty_two
end BBP.LogGrid
end
