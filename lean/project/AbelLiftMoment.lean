import AbelMoments
import AbelOk

/-! The same moment identity for the additive splitting. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Pent

def SevenOK (L : Logs) (x : ℂ) : Prop :=
  ok L x ∧ ok L (-x) ∧ ok L (-x^2) ∧ ok L ((1+I)*x^2) ∧ ok L ((1-I)*x^2) ∧
    ok L (-(1+I)/2*x) ∧ ok L (-(1-I)/2*x)

/-- A combination of ordinary logarithms and the same combination of
chosen lifts. Exponentiating the first coordinate removes its ambiguity. -/
structure Pair (L : Logs) (u v : ℂ) : Prop where
  mem : L.G (exp u)
  eq : L.s (exp u) = v

namespace Pair
variable {L : Logs} {u v w y : ℂ}

theorem base (h : L.G u) : Pair L (log u) (L.s u) := by
  constructor <;> rw [exp_log (L.ne h)]
  exact h

theorem add (h : Pair L u v) (k : Pair L w y) : Pair L (u+w) (v+y) := by
  constructor
  · rw [exp_add]
    exact L.mul h.mem k.mem
  rw [exp_add,L.add h.mem k.mem,h.eq,k.eq]

theorem sub (h : Pair L u v) (k : Pair L w y) : Pair L (u-w) (v-y) := by
  constructor
  · rw [exp_sub]
    exact L.div h.mem k.mem
  rw [exp_sub,L.sub h.mem k.mem,h.eq,k.eq]

theorem times (h : Pair L u v) (n : ℕ) : Pair L (n*u) (n*v) := by
  induction n with
  | zero => simpa using (show Pair L 0 0 from
      ⟨by rw [exp_zero];exact L.one,by rw [exp_zero,L.unit]⟩)
  | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul] using ih.add h

theorem negative (h : Pair L u v) (n : ℕ) : Pair L (-n*u) (-n*v) := by
  simpa only [Nat.cast_zero,zero_mul,zero_sub,neg_mul] using (h.times 0).sub (h.times n)

end Pair

def splitG (L : Logs) (k : ℕ) (x : ℂ) := weighted (fun z => L.s (1-z^k)) x

set_option maxHeartbeats 1500000 in
lemma moment_pair {x : ℂ} {L : Logs} (h : SevenOK L x) {k : ℕ} (hk : k = 1 ∨ k = 3) :
    Pair L (G k x) (splitG L k x) := by
  have pt {a : ℂ} (ha : ok L a) : Pair L (log (1-a^k)) (L.s (1-a^k)) := by
    apply Pair.base
    rcases hk with rfl|rfl
    · rw [pow_one]
      exact ha.2.1
    exact ha.2.2
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  have r := (((((pt h1).negative 52).sub ((pt h2).times 108)).sub
    ((pt h3).times 56)).add (((pt h4).add (pt h5)).times 16)).add
    (((pt h6).add (pt h7)).times 20)
  simpa only [G,splitG,weighted,Nat.cast_ofNat] using r

theorem split_third {x : ℂ} {L : Logs} (h : SevenOK L x) (hx : x^3 = 1/2) :
    splitG L 3 x = 3*splitG L 1 x := by
  have h₁ := (moment_pair h (.inl rfl)).times 3
  have h₃ := moment_pair h (.inr rfl)
  rw [← h₃.eq,third_moment hx]
  simpa using h₁.eq

#print axioms split_third
end BBP.Abel
end
