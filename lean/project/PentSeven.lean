import PentWord
import PentTable

/-! # The seven terms in the cubic certificate

The two values of the quadratic generator occur with the same total
multiplicity even for a nonreal choice of the cubic generator. The
identity is in an arbitrary additive commutative group, with no
cancellation of multiplication by four.
-/

namespace BBP.Pent
open Complex
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
variable {H : Type} [AddCommGroup H]

noncomputable def seven (x : ℂ) (F : ℂ → H) : H :=
  (-26 : ℤ) • F x + (-54 : ℤ) • F (-x) + (-14 : ℤ) • F (-x^2) +
  (16 : ℤ) • F ((1+I)*x^2) + (4 : ℤ) • F (-(1+I)*x/2) +
  (16 : ℤ) • F ((1-I)*x^2) + (4 : ℤ) • F (-(1-I)*x/2)

private noncomputable def entry (u j : ℂ) (F : ℂ → H) (s : Seed) : H :=
  s.n • F (V.ev u j s.a.pt)

private theorem seed_list {u : ℂ} (hu : u^3 = 2) (j : ℂ) (F : ℂ → H) :
    (seeds.map (entry u j F)).sum =
      let x := 1/u
      (-26 : ℤ) • F x + (-54 : ℤ) • F (-x) + (-14 : ℤ) • F (-x^2) +
      (16 : ℤ) • F ((1+j)*x^2) + (4 : ℤ) • F (-(1+j)*x/2) +
      (16 : ℤ) • F ((1-j)*x^2) + (4 : ℤ) • F (-(1-j)*x/2) := by
  have hn : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
  have e₁ : u^2/2 = 1/u := by field_simp; exact hu
  have e₂ : u/2 = (1/u)^2 := by field_simp; exact hu
  have a₁ : V.ev u j ⟨0,0,1,0,0,0,2⟩ = 1/u := by
    simpa [V.ev] using e₁
  have a₂ : V.ev u j ⟨0,0,-1,0,0,0,2⟩ = -(1/u) := by
    rw [← e₁]
    norm_num [V.ev]; ring
  have a₃ : V.ev u j ⟨0,-1,0,0,0,0,2⟩ = -(1/u)^2 := by
    rw [← e₂]
    norm_num [V.ev]; ring
  have a₄ : V.ev u j ⟨0,1,0,0,1,0,2⟩ = (1+j)*(1/u)^2 := by
    rw [← e₂]
    norm_num [V.ev]; ring
  have a₅ : V.ev u j ⟨0,0,-1,0,0,-1,4⟩ = -(1+j)*(1/u)/2 := by
    rw [← e₁]
    norm_num [V.ev]; ring
  have a₆ : V.ev u j ⟨0,1,0,0,-1,0,2⟩ = (1-j)*(1/u)^2 := by
    rw [← e₂]
    norm_num [V.ev]; ring
  have a₇ : V.ev u j ⟨0,0,-1,0,0,1,4⟩ = -(1-j)*(1/u)/2 := by
    rw [← e₁]
    norm_num [V.ev]; ring
  simp only [seeds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, entry,
    a₁,a₂,a₃,a₄,a₅,a₆,a₇,add_zero,add_assoc]

private theorem seed_pair {u : ℂ} (hu : u^3 = 2) (R : ℂ → H) (s : Seed)
    (hs : s.check = true) :
    s.effect u R = (2:ℤ) •
      (entry u I (fun a => (9:ℤ) • R a - R (a^3)) s +
       entry u (-I) (fun a => (9:ℤ) • R a - R (a^3)) s) := by
  unfold Seed.effect twoV val entry
  rw [Seed.cube hu I_sq hs, Seed.cube hu (show (-I)^2 = -1 by rw [neg_sq,I_sq]) hs,
      smul_comm (9:ℤ) (2:ℤ), ← smul_sub, smul_comm s.n (2:ℤ), ← smul_add]
  congr 2
  rw [smul_add, add_sub_add_comm]

private theorem twice_sum (xs : List Seed) (a b c : Seed → H)
    (h : ∀ x ∈ xs, a x = (2:ℤ) • (b x + c x)) :
    (xs.map a).sum = (2:ℤ) • ((xs.map b).sum + (xs.map c).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,h x (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),smul_add]
    abel

/-- The left member of the signed word comparison, in the original
seven arguments of the manuscript. -/
theorem seed_effects {u : ℂ} (hu : u^3 = 2) (R : ℂ → H) :
    (seeds.map (Seed.effect u R)).sum =
      (4:ℤ) • seven (1/u) (fun a => (9:ℤ) • R a - R (a^3)) := by
  let F (a : ℂ) := (9:ℤ) • R a - R (a^3)
  have hi : (seeds.map (entry u I F)).sum = seven (1/u) F := seed_list hu I F
  have hn : (seeds.map (entry u (-I) F)).sum = seven (1/u) F := by
    rw [seed_list hu,seven]
    simp only [← sub_eq_add_neg, sub_neg_eq_add]
    abel
  rw [twice_sum seeds _ (entry u I F) (entry u (-I) F)
      (fun s hs => seed_pair hu R s (List.all_eq_true.mp seed_checks s hs)),hi,hn,
    smul_add,← add_smul]
  rfl

#print axioms seed_effects

end BBP.Pent
