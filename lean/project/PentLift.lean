import PentRows
import LogLiftField

/-! The finite set of logarithms needed by the original table. -/
noncomputable section
namespace BBP.Pent
open Complex BBP.Abel
set_option maxHeartbeats 1800000

def need (u : ℂ) (v : V) : List ℂ :=
  [V.ev u I v,1-V.ev u I v,V.ev u (-I) v,1-V.ev u (-I) v]
def needed (u : ℂ) (vs : List V) : Finset ℂ := by
  classical
  exact (vs.flatMap (need u)).toFinset

theorem ev_mem (u j : ℂ) (hj : j ∈ log_field u) (x : V) :
    V.ev u j x ∈ log_field u := by
  have hu := log_field_u u
  unfold V.ev
  have pair (a b c : ℤ) : (a:ℂ)+(b:ℂ)*u+(c:ℂ)*u^2 ∈ log_field u :=
    add_mem (add_mem (intCast_mem _ a) (mul_mem (intCast_mem _ b) hu))
      (mul_mem (intCast_mem _ c) (pow_mem hu _))
  exact div_mem (add_mem (pair _ _ _) (mul_mem hj (pair _ _ _))) (intCast_mem _ _)

theorem needed_mem (u : ℂ) (vs : List V) : ∀ z ∈ needed u vs, z ∈ log_field u := by
  classical
  intro z hz
  simp only [needed,List.mem_toFinset,List.mem_flatMap] at hz
  obtain ⟨x,_,h⟩ := hz
  have h1 := ev_mem u I (log_field_I u) x
  have h2 := ev_mem u (-I) (neg_mem (log_field_I u)) x
  simp only [need,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h <;> rw [h]
  · exact h1
  · exact sub_mem (one_mem _) h1
  · exact h2
  · exact sub_mem (one_mem _) h2

def covers (u : ℂ) (L : Logs) (x : V) :=
  ∀ j : ℂ, j = I ∨ j = -I → L.G (V.ev u j x) ∧ L.G (1-V.ev u j x)
def Available (u : ℂ) (L : Logs) (vs : List V) :=
  ∀ v ∈ vs, v.good = true → covers u L v

theorem available {u : ℂ} (hu : u^3=2) (vs : List V) (L : Logs)
    (h : ∀ z ∈ needed u vs, z ≠ 0 → L.G z) : Available u L vs := by
  classical
  intro v hv hg j hj
  have hs : j^2 = -1 := by rcases hj with rfl|rfl <;> simp
  simp only [V.good,Bool.and_eq_true] at hg
  constructor
  · apply h _ _ (V.ev_ne hu hs hg.1)
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    exact ⟨v,hv,by rcases hj with rfl|rfl <;> simp [need]⟩
  · apply h
    · apply List.mem_toFinset.mpr
      apply List.mem_flatMap.mpr
      exact ⟨v,hv,by rcases hj with rfl|rfl <;> simp [need]⟩
    · rw [← V.sub_ev u j (V.denom hg.1)]
      exact V.ev_ne hu hs hg.2

structure Identities (L : Logs) : Prop where
  reflect : ∀ {a : ℂ}, L.G a → L.G (1-a) → R L (1-a) = -R L a
  invert : ∀ {a : ℂ}, L.G a → L.G (1-a) → R L (1/a) = -R L a
  pent : ∀ {a b : ℂ}, L.G a → L.G b → L.G (1-a) → L.G (1-b) → L.G (1-a*b) →
    R L a + R L b - R L (a*b) - R L (a*(1-b)/(1-a*b)) - R L (b*(1-a)/(1-a*b)) = 0

theorem symm_law {L : Logs} (E : Identities L) {a : ℂ}
    (h : L.G a) (c : L.G (1-a)) : Sym (R L) a := by
  have aux {z : ℂ} (hz : L.G z) (hw : L.G (1-z)) : R L (1-1/z) = R L z := by
    have hc : L.G (1-1/z) := by
      rw [show 1-1/z = -1*((1-z)/z) by field_simp [L.ne hz]; ring]
      exact L.mul L.neg_one (L.div hw hz)
    rw [E.reflect (L.div L.one hz) hc,E.invert hz hw,neg_neg]
  have cc : L.G (1-(1-a)) := by simpa using h
  intro n hn
  interval_cases n <;> simp [-one_div,V.transform,aux h c,aux c cc,E.invert h c,E.invert c cc,E.reflect h c]

theorem sym_at {L : Logs} (E : Identities L) {u : ℂ} {v : V} (h : covers u L v) :
    SymAt u (R L) v :=
  ⟨symm_law E (h I (.inl rfl)).1 (h I (.inl rfl)).2,
   symm_law E (h (-I) (.inr rfl)).1 (h (-I) (.inr rfl)).2⟩

end BBP.Pent
end
