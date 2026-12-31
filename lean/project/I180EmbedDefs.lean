import I180Defs

/-! Section 18.3. Exact endpoints for the positive cubic root and
the common error estimate for the three embeddings. -/
namespace BBP.I180

def lo : ℚ := 1259921049894873 / 10^15
def hi : ℚ := lo + 1 / 10^15

def eps (b c : ℚ) : ℚ := |b| * (hi-lo)+|c| * (hi^2-lo^2)

def mid (a b c : ℚ) (alt : Bool) : ℚ :=
  a + (if alt then -(b*lo+c*lo^2)/2 else b*lo+c*lo^2)

noncomputable def val (a b c : ℚ) (u : ℂ) : ℂ := (a : ℂ) + b*u + c*u^2

end BBP.I180
