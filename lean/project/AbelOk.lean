import AbelDefs

namespace BBP.Pent
open BBP.Abel

/-- Availability of a term and the two complement logarithms. -/
def ok (L : Logs) (z : ℂ) := L.G z ∧ L.G (1-z) ∧ L.G (1-z^3)

end BBP.Pent
