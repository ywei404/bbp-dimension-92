import AbelDefs

/-! The lattice of changes of logarithmic branch, and its products. -/
noncomputable section
namespace BBP.Abel
open Complex BBP.Evaluations
open scoped Real

def Small (a : ℂ) : Prop := ∃ n : ℤ, a = (n:ℂ)*T

theorem Small.add {a b : ℂ} (ha : Small a) (hb : Small b) : Small (a+b) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨m+n,?_⟩
  rw [hm,hn,Int.cast_add,add_mul]

theorem Small.sub {a b : ℂ} (ha : Small a) (hb : Small b) : Small (a-b) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  refine ⟨m-n,?_⟩
  rw [hm,hn,Int.cast_sub,sub_mul]

theorem Small.neg {a : ℂ} (ha : Small a) : Small (-a) := by
  obtain ⟨m,hm⟩ := ha
  exact ⟨-m,by rw [hm,Int.cast_neg,neg_mul]⟩

theorem small_exp {a b : ℂ} (h : exp a = exp b) : Small (a-b) := by
  obtain ⟨m,hm⟩ := exp_eq_exp_iff_exists_int.mp h
  refine ⟨4*m,?_⟩
  rw [hm,T]
  push_cast
  ring

theorem small_log {a v : ℂ} (h : exp v = a) : Small (log a-v) :=
  small_exp ((exp_log (h ▸ exp_ne_zero v : a ≠ 0)).trans h.symm)

theorem small_pi : Small (π*I) := by
  refine ⟨2,?_⟩
  rw [T]
  push_cast
  ring

theorem q_period {a : ℂ} (n : ℤ) (h : a = (n:ℂ)*((π:ℂ)^2/24)) : q a = 0 := by
  apply (QuotientAddGroup.eq_zero_iff a).mpr
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n,by rw [zsmul_eq_mul,h]⟩

theorem q_pi : q ((π:ℂ)^2/6) = 0 := by
  apply q_period 4
  push_cast
  ring

theorem Small.product {a b : ℂ} (ha : Small a) (hb : Small b) : q (a*b) = 0 := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  apply q_period (-6*m*n)
  rw [hm,hn,T]
  push_cast
  linear_combination (m:ℂ)*n*π^2/4 * I_sq

theorem Small.square {a : ℂ} (ha : Small a) : q (a^2/2) = 0 := by
  obtain ⟨m,hm⟩ := ha
  apply q_period (-3*m^2)
  rw [hm,T]
  push_cast
  linear_combination (m:ℂ)^2*π^2/8 * I_sq

/-- The dilogarithm with the prescribed value v of the complement logarithm. -/
def liftF (z v : ℂ) := F z + log z*(log (1-z)-v)

theorem q_trans {a b : ℂ} (h : q (a-b) = 0) : q a = q b := by
  rw [map_sub] at h
  exact sub_eq_zero.mp h

end BBP.Abel
end
