import I180Defs
/-! Exact paired power sums in ℚ[u], with u³ = 2. Each seed denotes
    (r ± i s) u^e / 8. The conjugation fixes u, even when u is nonreal. -/
namespace BBP.I180
set_option maxRecDepth 8192

structure Seed where
  r : ℤ
  s : ℤ
  e : ℕ

def gp (d : Seed) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 =>
    let t := gp d n
    (t.1 * d.r - t.2 * d.s, t.1 * d.s + t.2 * d.r)

def scalar (j : ℕ) (d : Seed) (n : ℕ) : ℚ :=
  (2 * ((gp d n).1 : ℚ) * 2^(d.e*n/3)) / ((8:ℚ)^n * (n:ℚ)^j)

def coord (j : ℕ) (d : Seed) (r n : ℕ) : ℚ :=
  if d.e*n % 3 = r then scalar j d n else 0

def runSum (j : ℕ) (d : Seed) (r : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => runSum j d r n + coord j d r (n+1)

def pair (j : ℕ) (d : Seed) (r : ℕ) : ℚ := runSum j d r 180

def gCoeff (r : ℕ) : ℚ :=
  26 * pair 1 ⟨4,0,2⟩ r + 54 * pair 1 ⟨-4,0,2⟩ r +
  28 * pair 1 ⟨-4,0,1⟩ r - 16 * pair 1 ⟨4,4,1⟩ r - 20 * pair 1 ⟨-2,-2,2⟩ r

def hCoeff (r : ℕ) : ℚ :=
  -13 * pair 2 ⟨4,0,2⟩ r - 27 * pair 2 ⟨-4,0,2⟩ r -
  7 * pair 2 ⟨-4,0,1⟩ r + 16 * pair 2 ⟨4,4,1⟩ r + 4 * pair 2 ⟨-2,-2,2⟩ r

def cCoeff (r : ℕ) : ℚ :=
  -13 * pair 2 ⟨4,0,0⟩ r - 27 * pair 2 ⟨-4,0,0⟩ r -
  7 * pair 2 ⟨-2,0,0⟩ r + 16 * pair 2 ⟨-4,4,0⟩ r + 4 * pair 2 ⟨1,-1,0⟩ r

def tCoeff (r : ℕ) : ℚ := 9*hCoeff r - cCoeff r

end BBP.I180
