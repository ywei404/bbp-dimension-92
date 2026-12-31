import PentTable
import PentWord

/-! Exhaustion of the integer coefficients after signed normalization. -/
namespace BBP.Pent
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

theorem coefficients : balanced (word table seeds) = true := by decide +kernel

theorem all_arguments {u j : ℂ} (hu : u^3=2) (hj : j^2 = -1) :
    ∀ x ∈ table,
    let e := V.ev u j
    e x.a.pt = readCode u j x.l ∧ e x.b.pt = readCode u j x.r ∧
    Shape (e x.a.pt) (e x.b.pt) (e x.c.pt) (e x.p.pt) (e x.q.pt) :=
  fun x hx => Row.shape hu hj (List.all_eq_true.mp row_checks x hx)

/-- Finite signed-class equality, before use of any five-term equation. -/
theorem finite_certificate {u : ℂ} (hu : u^3=2) {H : Type} [AddCommGroup H] (R : ℂ → H)
    (hs : ∀ x ∈ table, x.valid u R) (ht : ∀ x ∈ seeds, x.valid u R) :
    (seeds.map (Seed.effect u R)).sum = (table.map (Row.effect u R)).sum :=
  comparison hu R table seeds row_checks seed_checks coefficients hs ht

#print axioms coefficients
#print axioms all_arguments
#print axioms finite_certificate
end BBP.Pent
