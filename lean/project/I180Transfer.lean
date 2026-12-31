import I180Embed
import I180Mach

/-! Transfer of the rational tests of Section 18.3 to the two infinite sums. -/
namespace BBP.I180
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

def er (j : ℕ) : ℚ := (9/10 : ℚ)^181 / (181^j * (1-9/10))

abbrev testT (a b c : ℚ) (alt : Bool) (goal : ℚ) : Prop :=
  |mid a b c alt - goal*pl^2| + (eps b c + 1340*er 2) +
    |goal| * (pu^2-pl^2) < pl^2/1000

abbrev testG (b c : ℚ) : Prop :=
  |b*lo-c*lo^2| + eps b c + 288*er 1 < 1/1000

theorem er_cast (j : ℕ) : (er j : ℝ) = err j := by
  unfold er err
  push_cast
  rfl

private theorem scaled {t s m g l u d e : ℝ} (hl : 0 < l)
    (hp : l ≤ Real.pi ∧ Real.pi ≤ u)
    (ht : |m-g*l^2| + (d+e) + |g| * (u^2-l^2) < l^2/1000)
    (hs : |s-m| ≤ d) (he : |t-s| ≤ e) :
    |t / Real.pi^2 - g| < 1/1000 := by
  have hp2 : 0 < Real.pi^2 := by positivity
  have hL := pow_le_pow_left₀ hl.le hp.1 2
  have hU := pow_le_pow_left₀ Real.pi_pos.le hp.2 2
  have hπ : |g*(l^2-Real.pi^2)| ≤ |g| * (u^2-l^2) := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hL)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hU]) (abs_nonneg _)
  rw [show t / Real.pi^2 - g = (t - g*Real.pi^2) / Real.pi^2 by field_simp,
      abs_div,abs_of_pos hp2,div_lt_iff₀ hp2]
  calc
    |t - g*Real.pi^2| =
        |(m-g*l^2) + ((s-m)+(t-s)) + g*(l^2-Real.pi^2)| := by congr 1; ring
    _ ≤ |m-g*l^2| + (d+e) + |g| * (u^2-l^2) := by
      apply le_trans (abs_add_le _ _)
      apply add_le_add _ hπ
      apply le_trans (abs_add_le _ _)
      exact add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add hs he))
    _ < l^2/1000 := ht
    _ ≤ 1/1000 * Real.pi^2 := by linarith only [hL]

/-- Rational midpoint, embedding, tail and Machin errors for the orbit sum. -/
theorem transferT {a b c : ℚ} {alt : Bool} {goal : ℚ} {t s : ℂ}
    (ht : testT a b c alt goal)
    (hs : |s.re - (mid a b c alt : ℝ)| ≤ (eps b c : ℝ))
    (he : ‖t-s‖ ≤ 1340*err 2) :
    |t.re / Real.pi^2 - (goal:ℝ)| < 1/1000 := by
  have hpl : (0 : ℝ) < pl := by
    exact_mod_cast (lt_trans (by norm_num : (0:ℚ) < 3) pi_rat.1)
  have hc := Rat.cast_lt (K := ℝ) |>.mpr ht
  push_cast at hc
  rw [er_cast] at hc
  exact scaled hpl pi_bounds hc hs ((Complex.abs_re_le_norm (t-s)).trans he)

/-- Rational imaginary-part and tail errors for the logarithmic moment. -/
theorem transferG {b c : ℚ} {t s : ℂ} (ht : testG b c)
    (hs : |s.im| ≤ ((|b*lo-c*lo^2| + eps b c : ℚ) : ℝ))
    (he : ‖t-s‖ ≤ 288*err 1) : |t.im| < 1/1000 := by
  have hc := Rat.cast_lt (K := ℝ) |>.mpr ht
  push_cast at hc hs
  rw [er_cast] at hc
  have hδ : |t.im-s.im| ≤ 288*err 1 := (Complex.abs_im_le_norm (t-s)).trans he
  apply lt_of_le_of_lt _ hc
  calc
    |t.im| = |s.im + (t.im-s.im)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hs hδ)

#print axioms er_cast
#print axioms transferT
#print axioms transferG

end BBP.I180
