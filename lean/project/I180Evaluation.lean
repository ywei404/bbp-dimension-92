import I180Pair
import I180Numbers

/-! The seven arguments in Section 18. Each real seed is paired with
itself, so its multiplicity in the coordinate computation is halved. -/
noncomputable section
namespace BBP.I180
open Complex BBP.Abel
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

theorem root_inv {x : ℂ} (hx : x^3 = 1/2) : (1/x)^3=2 := by
  rw [div_pow,one_pow,hx]
  norm_num

private def repr3 (j : ℕ) (d : Seed) (u : ℂ) :=
  val (pair j d 0) (pair j d 1) (pair j d 2) u

private lemma lift_pair (j : ℕ) (d : Seed) {x y z : ℂ} (hx : x^3=1/2)
    (h₁ : atom d (1/x) I = y) (h₂ : atom d (1/x) (-I) = z) :
    cut j y + cut j z = repr3 j d (1/x) := by
  rw [← h₁,← h₂]
  exact pair_eval j d (root_inv hx)

private theorem base_pairs (j : ℕ) {x : ℂ} (hx : x^3 = 1/2) :
    cut j x + cut j x = repr3 j ⟨4,0,2⟩ (1/x) ∧
    cut j (-x) + cut j (-x) = repr3 j ⟨-4,0,2⟩ (1/x) ∧
    cut j (-x^2) + cut j (-x^2) = repr3 j ⟨-4,0,1⟩ (1/x) ∧
    cut j ((1+I)*x^2) + cut j ((1-I)*x^2) = repr3 j ⟨4,4,1⟩ (1/x) ∧
    cut j (-(1+I)/2*x) + cut j (-(1-I)/2*x) = repr3 j ⟨-2,-2,2⟩ (1/x) := by
  have hn : x ≠ 0 := by intro h; rw [h] at hx; norm_num at hx
  have h1 : 1/x = 2*x^2 := by
    field_simp
    linear_combination -2*hx
  have h2 : (1/x)^2 = 2*x := by
    rw [h1]
    linear_combination 4*x*hx
  refine ⟨lift_pair j _ hx ?_ ?_,lift_pair j _ hx ?_ ?_,lift_pair j _ hx ?_ ?_,
    lift_pair j _ hx ?_ ?_,lift_pair j _ hx ?_ ?_⟩
  all_goals
    simp only [atom, pow_one, h2]
    try rw [h1]
    norm_num
    ring

private theorem cube_pairs (j : ℕ) {x : ℂ} (hx : x^3 = 1/2) :
    cut j (x^3) + cut j (x^3) = repr3 j ⟨4,0,0⟩ (1/x) ∧
    cut j ((-x)^3) + cut j ((-x)^3) = repr3 j ⟨-4,0,0⟩ (1/x) ∧
    cut j ((-x^2)^3) + cut j ((-x^2)^3) = repr3 j ⟨-2,0,0⟩ (1/x) ∧
    cut j (((1+I)*x^2)^3) + cut j (((1-I)*x^2)^3) = repr3 j ⟨-4,4,0⟩ (1/x) ∧
    cut j ((-(1+I)/2*x)^3) + cut j ((-(1-I)/2*x)^3) = repr3 j ⟨1,-1,0⟩ (1/x) := by
  have he : (x^2)^3 = 1/4 := by rw [← pow_mul,show 2*3=3*2 by decide,pow_mul,hx]; norm_num
  have h6 : x^6 = 1/4 := by rw [← pow_mul] at he; exact he
  have h3 : I^3 = -I := by rw [pow_succ,I_sq, neg_one_mul]
  refine ⟨lift_pair j _ hx ?_ ?_,lift_pair j _ hx ?_ ?_,lift_pair j _ hx ?_ ?_,
    lift_pair j _ hx ?_ ?_,lift_pair j _ hx ?_ ?_⟩
  all_goals norm_num [atom,mul_pow,div_pow,he,hx]
  all_goals ring_nf
  all_goals norm_num [h3,I_sq,hx,h6]
  all_goals ring

theorem evalG180 {x : ℂ} (hx : x^3 = 1/2) :
    sumG x = val g0 g1 g2 (1/x) := by
  obtain ⟨a,b,c,d,e⟩ := base_pairs 1 hx
  rw [← g0_eq, ← g1_eq, ← g2_eq]
  unfold sumG weighted gCoeff
  unfold repr3 at a b c d e
  unfold val at a b c d e ⊢
  push_cast
  linear_combination 26*a + 54*b + 28*c - 16*d - 20*e

theorem evalT180 {x : ℂ} (hx : x^3 = 1/2) :
    sumT x = val t0 t1 t2 (1/x) := by
  obtain ⟨a,b,c,d,e⟩ := base_pairs 2 hx
  obtain ⟨f,g,h,i,k⟩ := cube_pairs 2 hx
  rw [← t0_eq, ← t1_eq, ← t2_eq]
  unfold sumT sevenC tCoeff hCoeff cCoeff
  unfold repr3 at a b c d e f g h i k
  unfold val at a b c d e f g h i k ⊢
  push_cast
  linear_combination -117*a -243*b -63*c +144*d +36*e +13*f +27*g +7*h -16*i -4*k

#print axioms evalG180
#print axioms evalT180
end BBP.I180
end
