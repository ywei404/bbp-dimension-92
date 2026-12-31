import SevenTypes

/-! # Even shifts of a nonzero rational sequence

The least positive even signed shift divides every other even signed
shift. Its ratio is determined up to sign. This keeps the eventual
finite check independent of the initial length and base exponent.
-/
namespace BBP.Seven
open BBP.Mix BBP.Transform BBP.Grid BBP.SmallKernel

variable {C : ℕ → ℚ} {b N : ℕ} {c B : ℚ}

theorem smallest (hb : 0 < b) (hB : |B| = c^b) (hc : 0 < c)
    (ha : Active C) (hp : Period C (2*b) B) :
    ∃ (r : ℕ) (D : ℚ), 0 < r ∧ |D| = c^r ∧ Period C (2*r) D ∧
      ∀ (t : ℕ) (R : ℚ), Period C (2*t) R → r ∣ t ∧ R = D^(t/r) := by
  classical
  let P (k : ℕ) := 0 < k ∧ ∃ Q : ℚ, Q ≠ 0 ∧ Period C (2*k) Q
  have hn : ∃ k, P k := by
    refine ⟨b,hb,B,?_,hp⟩
    exact abs_pos.mp (hB.symm ▸ pow_pos hc b)
  let r := Nat.find hn
  obtain ⟨hr,D,hd,hq⟩ := (show P r from Nat.find_spec hn)
  refine ⟨r,D,hr,?_,hq,?_⟩
  · have he := congrArg abs (Period.cross ha hq hp)
    rw [abs_pow,abs_pow,hB] at he
    apply (pow_left_inj₀ (abs_nonneg D) (pow_nonneg hc.le r)
      (by omega : 2*b ≠ 0)).mp
    rw [he,← pow_mul,← pow_mul,show b*(2*r)=r*(2*b) by ring]
  · intro t R ht
    have he := ht.rem hq hd
    rw [Nat.mul_mod_mul_left,Nat.mul_div_mul_left _ _ (by decide : 0 < 2)] at he
    have hR : R ≠ 0 := by
      intro hz
      have hx := ht.cross ha hq
      rw [hz,zero_pow (by omega : 2*r ≠ 0)] at hx
      exact pow_ne_zero _ hd hx.symm
    have he0 : t % r = 0 := by
      by_contra hne
      have hl : r ≤ t % r := Nat.find_min' hn
        ⟨Nat.pos_of_ne_zero hne,R/D^(t/r),div_ne_zero hR (pow_ne_zero _ hd),he⟩
      exact (not_lt_of_ge hl) (Nat.mod_lt _ hr)
    have hdv := Nat.dvd_of_mod_eq_zero he0
    have hu := hq.iterate (t/r)
    rw [show t/r*(2*r)=2*t from by rw [mul_left_comm,Nat.div_mul_cancel hdv]] at hu
    exact ⟨hdv,Period.unique ha ht hu⟩

theorem inherited {r : ℕ} {D : ℚ} (_hr : 0 < r) (hb : 0 < b)
    (hN : 2*b ∣ N) (hn : 0 < N)
    (hl : r ∣ b ∧ B = D^(b/r)) (h : Supplied (2*r) D) : Supplied N B := by
  obtain ⟨m,hm⟩ := hN
  have hp := Nat.pos_of_mul_pos_left (hm ▸ hn : 0 < 2*b*m)
  have he := Nat.div_mul_cancel hl.1
  have hk : 0 < b/r := Nat.pos_of_mul_pos_right (show 0 < b/r*r by rwa [he])
  exact ascend h ⟨b/r,m,hk,hp,hl.2,by rw [hm,show b/r*m*(2*r) = 2*(b/r*r)*m by ring,he]⟩

theorem period_congr {f g : ℕ → ℚ} (eq : ∀ j : ℕ, 0 < j → f j = g j)
    (hp : Period f N B) : Period g N B := by
  intro j hj
  rw [← eq _ (by omega),← eq j hj,hp _ hj]

theorem period_agreement {f g : ℕ → ℚ} (hn : 0 < N) (hf : Period f N B)
    (hg : Period g N B) (eq : array N f = array N g) :
    ∀ j : ℕ, 0 < j → f j = g j := by
  intro j hj
  rw [period_eq_pack hn hf j hj,period_eq_pack hn hg j hj,pack,pack]
  exact congrArg (_ * ·) (congrFun eq ⟨(j-1)%N,Nat.mod_lt _ hn⟩)

theorem active_array (hn : 0 < N) (hp : Period C N B) (ha : Active C) :
    array N C ≠ 0 := by
  intro hz
  obtain ⟨j,hj,he⟩ := ha
  apply he
  exact period_agreement (g:=0) hn hp (by intro i _; simp) hz j hj

#print axioms smallest
#print axioms inherited
end BBP.Seven
