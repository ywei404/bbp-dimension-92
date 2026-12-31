import PentField

namespace BBP.Pent
open Complex
set_option maxHeartbeats 1900000
namespace V

def tag (x : V) (n : ℕ) : V :=
  match n with
  | 0 => x
  | 1 => x.inverse.sub
  | 2 => x.sub.inverse
  | 3 => x.sub
  | 4 => x.inverse
  | _ => x.sub.inverse.sub

def pick (x : V) (n : ℕ) : V := tag (if n < 6 then x else x.bar) (n%6)
theorem inv_den {x : V} (hx : x.unit = true) : x.inverse.h ≠ 0 := by
  simp only [unit,same,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hx
  exact right_ne_zero_of_mul (show x.h*x.inverse.h ≠ 0 from hx.1.1.1.1.1.1.1)
theorem inverse_ev {u j : ℂ} (hu : u^3 = 2) (hj : j^2 = -1) {x : V}
    (h : x.unit = true) : ev u j x.inverse = 1 / ev u j x := by
  have he := same_ev u j (x:=x.mul x.inverse) (y:=one) h
  rw [mul_ev hu hj] at he
  exact (eq_div_iff (ev_ne hu hj h)).mpr (by rw [mul_comm,he]; simp [ev,one])
noncomputable def transform (z : ℂ) (n : ℕ) : ℂ :=
  match n with
  | 0 => z
  | 1 => 1-1/z
  | 2 => 1/(1-z)
  | 3 => 1-z
  | 4 => 1/z
  | _ => 1-1/(1-z)
theorem tag_ev {u j : ℂ} (hu : u^3 = 2) (hj : j^2 = -1) {x : V}
    (h : x.good = true) {n : ℕ} (hn : n < 6) :
    ev u j (tag x n) = transform (ev u j x) n := by
  simp only [good,Bool.and_eq_true] at h
  obtain ⟨hx,hy⟩ := h
  interval_cases n <;> simp only [tag,transform,sub_ev _ _ (inv_den hy),
    sub_ev _ _ (inv_den hx),inverse_ev hu hj hx,inverse_ev hu hj hy,sub_ev _ _ (denom hx)]
end V

structure Mark where
  pt : V
  rep : V
  i : ℕ
  k : ℕ
deriving Repr

def plus (n : ℕ) : Bool := decide (n%6 < 3)
def Mark.ok (m : Mark) : Bool :=
  m.rep.good && m.rep.bar.good &&
  m.pt.same (m.rep.pick m.i) && m.pt.same (m.rep.pick m.k)
def Mark.sign (m : Mark) : ℤ :=
  if plus m.i = plus m.k then (if plus m.i then 1 else -1) else 0

variable {H : Type} [AddCommGroup H]
noncomputable def val (u : ℂ) (R : ℂ → H) (x : V) : H :=
  R (V.ev u I x) + R (V.ev u (-I) x)
def Sym (R : ℂ → H) (a : ℂ) : Prop :=
  ∀ n : ℕ, n < 6 → R (V.transform a n) = if n < 3 then R a else -R a

theorem val_bar (u : ℂ) (R : ℂ → H) (x : V) : val u R x.bar = val u R x := by
  simp only [val,V.bar_ev,neg_neg,add_comm]
theorem val_same (u : ℂ) (R : ℂ → H) {x y : V} (h : x.same y = true) :
    val u R x = val u R y := by
  rw [val,val,V.same_ev u I h,V.same_ev u (-I) h]
def SymAt (u : ℂ) (R : ℂ → H) (x : V) : Prop :=
  Sym R (V.ev u I x) ∧ Sym R (V.ev u (-I) x)

theorem val_tag {u : ℂ} (hu : u^3 = 2) (R : ℂ → H) {x : V}
    (hx : x.good = true) (hs : SymAt u R x) {n : ℕ} (hn : n < 6) :
    val u R (x.tag n) = if n < 3 then val u R x else -val u R x := by
  have hi : (-I)^2 = -1 := by simp
  rw [val,V.tag_ev hu I_sq hx hn,V.tag_ev hu hi hx hn,hs.1 _ hn,hs.2 _ hn]
  split <;> simp [val,add_comm]

theorem val_pick {u : ℂ} (hu : u^3 = 2) (R : ℂ → H) {x : V}
    (hx : x.good = true) (hb : x.bar.good = true) (hs : SymAt u R x) (n : ℕ) :
    val u R (x.pick n) = if plus n then val u R x else -val u R x := by
  have hs' : SymAt u R x.bar := by
    simpa only [SymAt,V.bar_ev,neg_neg] using And.intro hs.2 hs.1
  unfold V.pick
  by_cases hn : n < 6
  · rw [ite_eq_left hn,val_tag hu R hx hs (Nat.mod_lt n (by decide : 0<6))]
    simp [plus]
  · rw [ite_eq_right hn,val_tag hu R hb hs' (Nat.mod_lt n (by decide : 0<6)),val_bar]
    simp [plus]

theorem marked {u : ℂ} (hu : u^3 = 2) (R : ℂ → H) {m : Mark}
    (h : m.ok = true) (hs : SymAt u R m.rep) :
    (2:ℤ) • val u R m.pt = m.sign • ((2:ℤ) • val u R m.rep) := by
  simp only [Mark.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx,hb⟩,h₁⟩,h₂⟩ := h
  have a := (val_same u R h₁).trans (val_pick hu R hx hb hs m.i)
  have c := (val_same u R h₂).trans (val_pick hu R hx hb hs m.k)
  unfold Mark.sign
  cases hi : plus m.i <;> cases hk : plus m.k <;>
    simp [hi,hk] at a c ⊢ <;> rw [two_zsmul,a] <;> try simp [two_zsmul]
  all_goals
    nth_rw 1 [← a,c]
    simp

end BBP.Pent
