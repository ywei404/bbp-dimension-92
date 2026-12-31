import CubicPhases
import CubicLanden

/-! # The Gaussian odd row -/
noncomputable section
namespace BBP.Bloch
open BBP.Evaluations Complex
open BBP.SmallKernel (val Z Zsq Zneg5)
open scoped ComplexConjugate
set_option maxHeartbeats 650000

def V : ℂ := ⟨-1/2,1/2⟩
def U : ℂ := ⟨1/4,-1/4⟩
def Y : ℂ := ⟨0,1/2⟩
def W : ℂ := ⟨1/8,1/8⟩

private theorem sector {a z : ℂ}
    (hpos : 0 < normSq (1-z))
    (hl : 0 < normSq (1-a*z))
    (h : normSq (1-a*z) ≤ normSq (1-z))
    (h' : normSq a * normSq (1-z) ≤ normSq (1-a*z)) :
    ‖B a z‖ ≤ 1 ∧ ‖C a z‖ ≤ 1 := by
  have ha := normSq_pos.mp hpos
  have hb := normSq_pos.mp hl
  have hc : B a z ≠ 0 := div_ne_zero hb ha
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at h
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq,normSq_eq_norm_sq,← mul_pow] at h'
  constructor
  · rw [B,norm_div,div_le_iff₀ (norm_pos_iff.mpr ha),one_mul]
    nlinarith [norm_nonneg (1-z)]
  rw [C,norm_div,div_le_iff₀ (norm_pos_iff.mpr hc),one_mul,B,norm_div,
    le_div_iff₀ (norm_pos_iff.mpr ha)]
  nlinarith [norm_nonneg (1-a*z)]

private theorem V_lt : ‖V‖ < 1 := by
  have h : ‖V‖^2 = 1/2 := by rw [Complex.sq_norm]; norm_num [V,normSq_apply]
  nlinarith

private theorem V_sq : V^2 = -Y := by
  apply Complex.ext <;> norm_num [V,Y,pow_two,Complex.mul_re,Complex.mul_im]

private theorem V_cube : V^3 = conj U := by
  rw [pow_succ,V_sq]
  apply Complex.ext <;> norm_num [V,Y,U,Complex.mul_re,Complex.mul_im]

private theorem V_neg (five : FiveLaw) : D (-V) = -G := by
  have h : -V = conj (val Z) := by apply Complex.ext <;> norm_num [Z,val,V]
  rw [h,D_conj (by rw [← norm_conj,← h,norm_neg]; exact V_lt.le),val_Z five]

theorem dyadic_square (five : FiveLaw) : D (V^2) = 2*(D V-G) := by
  have hp : 0 < (1-V).re := by norm_num [V]
  have hn : 0 < (1- -V).re := by norm_num [V]
  have he := BBP.Zero.combine hp hn
  rw [show (1-V)*(1- -V) = 1-V^2 by ring] at he
  have hi := congrArg Complex.im he
  rw [add_im] at hi
  rw [show G = -D (-V) by rw [V_neg five,neg_neg],D,D,D,duplicate V V_lt.le,← hi,
    show R (V^2) = 2*R V by rw [R,R,norm_pow,Real.log_pow]; norm_num,
    show R (-V) = R V by rw [R,R,norm_neg]]
  ring

theorem dyadic_cube (five : FiveLaw) : D U = -3*D V+G := by
  have hx : V ≠ 0 := by intro h; have := congrArg re h; norm_num [V] at this
  have ha : V^2 ≠ 1 := by intro h; rw [V_sq] at h; have := congrArg re h; norm_num [Y] at this
  have h := five (a:=V^2) (z:=V) (pow_ne_zero _ hx) ha hx V_lt
    (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) V_lt.le) (by
      intro t ht
      have h₀ := ht.1
      have h₁ := ht.2
      rw [V_sq]
      apply sector <;>
        norm_num [V,Y,normSq_apply,Complex.mul_re,Complex.mul_im] <;> nlinarith)
  have hb : B (V^2) V = 1/2 := by
    rw [B,V_sq]
    apply Complex.ext <;> norm_num [V,Y,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,normSq_apply]
  have hc : C (V^2) V = conj I := by
    rw [C,hb,V_sq]
    apply Complex.ext <;> norm_num [Y,Complex.div_re,Complex.div_im,normSq_apply]
  have hu : ‖U‖ < 1 := by
    have h' : ‖U‖^2 = 1/8 := by rw [Complex.sq_norm]; norm_num [U,normSq_apply]
    nlinarith
  have hd : D (1/2) = 0 := by simpa using D_real (1/2) (by norm_num)
  rw [hb,hc,← pow_succ,V_cube,dyadic_square five,hd,D_conj hu.le,D_conj norm_I.le] at h
  unfold G at *
  linarith

theorem dyadic_Y (five : FiveLaw) : D Y = -2*D V+2*G := by
  have h := dyadic_square five
  rw [V_sq,show -Y=conj Y by apply Complex.ext <;> norm_num [Y], D_conj] at h
  · linarith
  rw [← norm_neg,← V_sq,norm_pow]
  exact pow_le_one₀ (norm_nonneg _) V_lt.le

theorem dyadic_W (five : FiveLaw) : D W = 6*G - 10*D V := by
  have hy : Y ≠ 0 := by intro h; have := congrArg im h; norm_num [Y] at this
  have hu : U ≠ 0 := by intro h; have := congrArg im h; norm_num [U] at this
  have hu' : U ≠ 1 := by intro h; have := congrArg im h; norm_num [U] at this
  have h₁ : ‖Y‖ < 1 := by
    have h' : ‖Y‖^2 = 1/4 := by rw [Complex.sq_norm]; norm_num [Y,normSq_apply]
    nlinarith
  have h₂ : ‖U‖ < 1 := by
    have h' : ‖U‖^2 = 1/8 := by rw [Complex.sq_norm]; norm_num [U,normSq_apply]
    nlinarith
  have h₃ : ‖1-U‖ < 1 := by
    have h' : ‖1-U‖^2 = 5/8 := by rw [Complex.sq_norm]; norm_num [U,normSq_apply]
    nlinarith
  have h₄ : ‖-Y/(1-Y)‖ < 1 := by
    have h' : ‖-Y/(1-Y)‖^2 = 1/5 := by rw [Complex.sq_norm]; norm_num [Y,normSq_apply,div_re,div_im]
    nlinarith
  have h := five (a:=U) (z:=Y) hu hu' hy h₁ h₂.le (by
    intro t ht
    have h₀ := ht.1
    have h₁' := ht.2
    apply sector <;> norm_num [U,Y,normSq_apply,Complex.mul_re,Complex.mul_im] <;> nlinarith)
  have ha : U*Y = W := by apply Complex.ext <;> norm_num [W,U,Y,Complex.mul_re,Complex.mul_im]
  have hb : B U Y = 1-U := by
    rw [B,ha]
    apply Complex.ext <;> norm_num [U,W,Y,Complex.div_re,Complex.div_im,normSq_apply]
  have hc : C U Y = -Y/(1-Y) := by
    rw [C,hb]
    apply Complex.ext <;> norm_num [U,Y,Complex.div_re,Complex.div_im,normSq_apply]
  rw [ha,hb,hc,reflect U h₂ h₃,landen Y h₁ hy h₄,dyadic_cube five,dyadic_Y five] at h
  linarith

#print axioms dyadic_W
end BBP.Bloch
end
