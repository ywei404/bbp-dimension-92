import Std

/-!
Exact finite coefficient certificates for cyclotomic BBP constructions.
The polynomials below use ascending coefficient order. All arrays in this
file represent elements of Z[X], with denominators cleared before comparison.
Theorems are proved by ordinary kernel computation without the native compiler.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 16384

namespace BBP.Finite

abbrev Poly := List Int

def plus : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: plus p q

def times : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => plus (q.map (fun x => a * x)) (0 :: times p q)

def scale (a : Int) (p : Poly) : Poly := p.map (fun x => a * x)

def valOne (p : Poly) : Int := p.foldl (fun a b => a + b) 0

def binom24 (a b : Int) : Poly := a :: (List.replicate 23 (0 : Int) ++ [b])

-- D₂ and its complementary factor, N = 72, B = 2^12.
def f2 : List Poly := [[2,2,1], [4,0,2,0,1], [4,4,2,2,1]]
def d2 : Poly := f2.foldl times [1]
def g2 : Poly := [-128,256,-192,64,0,-32,32,0,-16,8,0,-4,6,-4,1]

-- D₃ and its complementary factor, N = 120, B = 3^12.
def f3 : List Poly := [[3,3,1], [9,0,3,0,1], [81,0,0,0,-9,0,0,0,1]]
def d3 : Poly := f3.foldl times [1]
def g3 : Poly := [-243,243,-81,0,0,0,0,0,3,-3,1]

-- For c = 3/2, each factor in f32 is four times the monic factor.
-- Thus d32 represents 256 D_{3/2} and g32 represents 16 G_{3/2}.
def f32 : List Poly :=
  [[9,0,0,0,4], [9,0,-6,0,4], [9,0,6,0,4], [9,18,18,12,4]]
def d32 : Poly := f32.foldl times [1]
def g32 : Poly := [-81,162,-162,108,0,-72,72,-48,16]

theorem eleventaps :
    d2 = [32,64,80,80,72,56,36,20,10,4,1] := by decide +kernel

theorem fact2 : times d2 g2 = binom24 (-(2^12)) 1 := by decide +kernel

theorem fact3 : times d3 g3 = binom24 (-(3^12)) 1 := by decide +kernel

theorem fact32 : times d32 g32 = binom24 (-(3^12)) (2^12) := by decide +kernel

theorem evaluations :
    f2.map valOne = [5,7,13] ∧ f3.map valOne = [7,13,73] ∧
    f32.map valOne = [13,7,19,61] ∧
    [g2,g3,g32].map valOne = [-9,-80,-5] := by decide +kernel

theorem candidateCounts :
    [d2,d3,d32].map (fun p => 24 - (p.length - 1)) = [14,10,8] := by
  decide +kernel

-- Additional input polynomials for the small endpoint constructions.
theorem cubic :
    plus (scale 2 (times (times (times [1,1] [1,1]) [1,1]) [1,-1])) [0,-3] =
      times [1,0,0,-2] [2,1] := by decide +kernel

-- G7 is the order-24 factor, H7 the order-40 factor.
def A : Poly := [1,0,-2]
def B : Poly := [1,0,2]
def C : Poly := [1,2,2]
def D : Poly := [1,-2,2]
def E : Poly := [1,0,-2,0,4]
def F : Poly := [1,0,2,0,4]
def G7 : Poly := [1,-2,2,-4,4]
def H7 : Poly := [1,-2,2,0,-4,0,8,-16,16]
def radial7 : Poly := [-1,0,0,0,0,0,0,16]

theorem seventh168 :
    plus (times E G7) (times [0,0,0,0,-4] (times A B)) =
      times [-1,2] radial7 := by decide +kernel

theorem seventh280 :
    plus (times A (times C D)) (times [0,0,0,0,0,-8] H7) =
      times radial7 [-1,0,2,0,-4,8,-8] := by decide +kernel

-- The R239 vector at the 24 positions 2+3j, before the common factor 9/4096.
def r239 : Poly :=
  [0,1024,4096,0,-1536,-512,512,-128,0,0,512,64,
   0,-16,64,0,-24,8,24,2,0,0,6,-1]
def q239 : Poly := [0,32,64,-208,128,16,-16,-12,8,-22,40,-30,10,-1]

theorem r239Convolution : times d2 q239 = r239 := by decide +kernel

-- Minors in the rank proof. Clear denominators by scaling the four rows
-- of the first matrix by 2, and row five of the second by 5.
def removeCol (j : Nat) (v : Poly) : Poly := v.take j ++ v.drop (j + 1)

def det : Nat → List Poly → Int
  | 0, _ => 1
  | Nat.succ _, [] => 0
  | Nat.succ n, row :: rows =>
    ((row.zipIdx).map (fun t =>
       (if t.2 % 2 == 0 then (1 : Int) else -1) * t.1 *
       det n (rows.map (removeCol t.2)))).foldl (fun a b => a + b) 0

theorem minor4 :
    det 4 [[0,0,4,0],[2,0,0,0],[0,0,0,1],[0,1,0,-1]] = -8 := by
  decide +kernel

theorem minor6 :
    det 6 [[0,0,0,0,0,2], [1,0,0,0,0,0], [0,0,1,0,0,0],
           [-1,0,0,0,2,0], [0,2,0,-2,0,0], [0,0,0,2,0,0]] = 16 := by
  decide +kernel

#print axioms eleventaps
#print axioms fact2
#print axioms fact3
#print axioms fact32
#print axioms evaluations
#print axioms candidateCounts
#print axioms cubic
#print axioms seventh168
#print axioms seventh280
#print axioms r239Convolution
#print axioms minor4
#print axioms minor6


-- Additional quotient checks. Coefficients are read at offsets ν+d*l.
-- Each table scale is divided by the primitive prefactor. For d32
-- include the denominator 256 from the four cleared factors.

-- R240, offset 2 modulo 3.
theorem quotient240 :
    scale 1 (times d2 [0,0,512,-960,640,-176,64,-24,-32,8,32,-26,8,-1]) =
      scale 1 [0,0,16384,2048,0,-512,2048,0,-768,256,768,64,0,0,192,-32,0,8,32,0,-12,-4,4,-1] := by decide +kernel

-- R230, offset 1 modulo 3.
theorem quotient230 :
    scale 1 (times d2 [128,-640,960,-640,176,-32,24,16,-8,-32,26,-4,-1,0]) =
      scale 1 [4096,-12288,0,0,-512,-3072,-512,768,0,-512,64,0,-64,-256,0,0,8,-16,8,12,0,-8,-1,0] := by decide +kernel

-- R229, offset 1 modulo 3.
theorem quotient229 :
    scale 1 (times d2 [16,-64,104,-64,-8,16,6,-8,11,-20,15,-4,0,0]) =
      scale 1 [512,-1024,512,768,0,-512,-64,0,64,-192,0,0,-8,-48,-8,12,0,-8,1,0,-1,-4,0,0] := by decide +kernel

-- R311, offset 2 modulo 5.
theorem quotient311 :
    scale 1 (times d3 [0,81,324,-351,108,9,-24,21,-8,0]) =
      scale 1 [0,177147,885735,59049,0,0,-52488,-6561,-6561,-2187,8748,0,0,243,-405,81,0,0,108,-9,-9,-3,-8,0] := by decide +kernel

-- R310, offset 4 modulo 5.
theorem quotient310 :
    scale 1 (times d3 [972,-972,324,27,-72,63,-24,3,0,-1]) =
      scale 1 [2125764,0,0,59049,-98415,19683,0,0,26244,-2187,-2187,-729,-1944,0,0,81,405,27,0,0,-24,-3,-3,-1] := by decide +kernel

-- R309, offset 1 modulo 5.
theorem quotient309 :
    scale 1 (times d3 [81,0,-27,72,-63,24,-3,-12,12,-4]) =
      scale 1 [177147,177147,59049,157464,0,0,-6561,-32805,-2187,0,0,1944,243,243,81,-324,0,0,-9,15,-3,0,0,-4] := by decide +kernel

-- R312, offset 3 modulo 5.
theorem quotient312 :
    scale 1 (times d3 [0,216,-189,72,-9,-36,39,-12,-1,0]) =
      scale 1 [0,472392,59049,59049,19683,-78732,0,0,-2187,3645,-729,0,0,-972,81,81,27,72,0,0,-3,-15,-1,0] := by decide +kernel

-- R266, offset 2 modulo 5.
theorem quotient266 :
    scale 1 (times d32 [81,-189,54,144,-216,180,-64,0]) =
      scale 1 [531441,-177147,-1062882,-118098,236196,0,-419904,-52488,104976,34992,-139968,0,46656,15552,-51840,10368,20736,0,-27648,4608,9216,-3072,-16384,0] := by decide +kernel

-- R267, offset 4 modulo 5.
theorem quotient267 :
    scale 1 (times d32 [81,-162,135,-63,-6,24,0,-4]) =
      scale 1 [531441,0,-177147,-59049,196830,-39366,-78732,0,104976,-17496,-34992,11664,62208,0,-15552,5184,31104,3456,-6912,0,12288,1536,-3072,-1024] := by decide +kernel

-- R265, offset 1 modulo 5.
theorem quotient265 :
    scale 1 (times d32 [27,0,-72,12,84,-120,96,-32]) =
      scale 1 [177147,354294,-118098,-629856,0,157464,-52488,-314928,-34992,69984,0,-124416,-15552,31104,10368,-41472,0,13824,4608,-15360,3072,6144,0,-8192] := by decide +kernel

-- R268, offset 3 modulo 5.
theorem quotient268 :
    scale 1 (times d32 [0,72,-135,108,-48,-12,28,-8]) =
      scale 1 [0,472392,59049,-118098,-39366,157464,0,-52488,-17496,58320,-11664,-23328,0,31104,-5184,-10368,3456,18432,0,-4608,1536,9216,1024,-2048] := by decide +kernel

-- Multiply the fourteen rescaled columns by 2^18. This eliminates
-- the denominators in the zero relation of Section 7.
def nullWeights : Poly := [-2,5,2,-18,28,-8,10,-8,2,-6,28,-20,12,-1]
def p0 : Poly := [-16,8,48,4,-4,-2,8,-1]
def clearedWeights : Poly := List.zipWith (fun v i => v * (2:Int)^(6-i/2))
  nullWeights (List.range 14)

theorem nullPolynomial :
    times d2 clearedWeights =
      times p0 [256,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0,1] := by decide +kernel

-- Fold the integer vector of R239 modulo Y^8 - 16.
theorem restrictedProjection :
    plus (r239.take 8) (plus (scale 16 ((r239.drop 8).take 8))
      (scale 256 (r239.drop 16))) = scale 384 p0 := by decide +kernel

#print axioms quotient240
#print axioms quotient230
#print axioms quotient229
#print axioms quotient311
#print axioms quotient310
#print axioms quotient309
#print axioms quotient312
#print axioms quotient266
#print axioms quotient267
#print axioms quotient265
#print axioms quotient268
#print axioms nullPolynomial
#print axioms restrictedProjection

end BBP.Finite

/-!
A bounded search at fifth roots. Each step multiplies a residue vector by
2 (1 - s X^d) in Q[X]/(2 X^5 - 1). The power of two keeps its entries integral.
Each pair (s,a) ranges over {+1,-1} × {1,2,3,4,5}. The slots correspond
to d = 1,3,2,4 in that order, with the fourth factor in the denominator.
This is a finite claim within the stated search, independent of branch choices.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace BBP.Fifth

structure V where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  deriving DecidableEq

def start : V := ⟨1,0,0,0,0⟩
def shift1 (s : Int) (v : V) : V :=
  ⟨2*v.a-s*v.e, 2*v.b-2*s*v.a, 2*v.c-2*s*v.b,
    2*v.d-2*s*v.c, 2*v.e-2*s*v.d⟩
def shift2 (s : Int) (v : V) : V :=
  ⟨2*v.a-s*v.d, 2*v.b-s*v.e, 2*v.c-2*s*v.a,
    2*v.d-2*s*v.b, 2*v.e-2*s*v.c⟩
def shift3 (s : Int) (v : V) : V :=
  ⟨2*v.a-s*v.c, 2*v.b-s*v.d, 2*v.c-s*v.e,
    2*v.d-2*s*v.a, 2*v.e-2*s*v.b⟩
def shift4 (s : Int) (v : V) : V :=
  ⟨2*v.a-s*v.b, 2*v.b-s*v.c, 2*v.c-s*v.d,
    2*v.d-s*v.e, 2*v.e-2*s*v.a⟩

abbrev Choice := Int × Nat
def choices : List Choice :=
  [(1,1),(1,2),(1,3),(1,4),(1,5),(-1,1),(-1,2),(-1,3),(-1,4),(-1,5)]

def act (g : V → V) : Nat → V → V
  | 0, v => v
  | n + 1, v => g (act g n v)

def num (x y z : Choice) : V :=
  act (shift2 z.1) z.2
    (act (shift3 y.1) y.2 (act (shift1 x.1) x.2 start))

def den (t : Choice) : V := act (shift4 t.1) t.2 start

-- Since the constant entry of every denominator is positive, checking
-- these four minors suffices for proportionality over the rationals.
def proportional (u v : V) : Bool :=
  (u.b * v.a == u.a * v.b) && (u.c * v.a == u.a * v.c) &&
  (u.d * v.a == u.a * v.d) && (u.e * v.a == u.a * v.e)

theorem denominatorPositive :
    choices.all (fun t => decide (0 < (den t).a)) = true := by decide +kernel

theorem numeratorValue :
    num (1,2) (-1,2) (1,1) = ⟨24,16,-64,128,-128⟩ := by decide +kernel

theorem denominatorValue :
    den (1,5) = ⟨30,20,-80,160,-160⟩ := by decide +kernel

theorem ratio :
    let u := num (1,2) (-1,2) (1,1)
    let v := den (1,5)
    5*u.a = 4*v.a ∧ 5*u.b = 4*v.b ∧ 5*u.c = 4*v.c ∧
    5*u.d = 4*v.d ∧ 5*u.e = 4*v.e := by decide +kernel

abbrev Quad := Choice × Choice × Choice × Choice

def search (xs : List Choice) : List Quad :=
  xs.flatMap (fun x => choices.flatMap (fun y =>
    choices.flatMap (fun z =>
      let u := num x y z
      (choices.filter (fun t => proportional u (den t))).map
        (fun t => (x,y,z,t)))))

theorem size : choices.length ^ 4 = 10000 := by decide +kernel

-- Separate each of the ten 1000-case subproblems for bounded kernel work.
theorem a1 : search [(1,1)] = [] := by decide +kernel
theorem a2 : search [(1,2)] = [((1,2),(-1,2),(1,1),(1,5))] := by decide +kernel
theorem a3 : search [(1,3)] = [] := by decide +kernel
theorem a4 : search [(1,4)] = [] := by decide +kernel
theorem a5 : search [(1,5)] = [] := by decide +kernel
theorem b1 : search [(-1,1)] = [] := by decide +kernel
theorem b2 : search [(-1,2)] = [] := by decide +kernel
theorem b3 : search [(-1,3)] = [] := by decide +kernel
theorem b4 : search [(-1,4)] = [] := by decide +kernel
theorem b5 : search [(-1,5)] = [] := by decide +kernel

def allHits : List Quad :=
  search [(1,1)] ++ search [(1,2)] ++ search [(1,3)] ++ search [(1,4)] ++
  search [(1,5)] ++ search [(-1,1)] ++ search [(-1,2)] ++ search [(-1,3)] ++
  search [(-1,4)] ++ search [(-1,5)]

theorem uniqueHit : allHits = [((1,2),(-1,2),(1,1),(1,5))] := by
  unfold allHits
  simp only [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, List.nil_append, List.append_nil]

#print axioms size
#print axioms denominatorPositive
#print axioms numeratorValue
#print axioms denominatorValue
#print axioms ratio
#print axioms uniqueHit

end BBP.Fifth

/-!
R157, two integer product identities in the exact quotient used in the
article.  Let z^120 = 1, Phi_120(z) = 0, and Y³ = (z^15 + z^105)/2.
Each triple represents a + bY + cY², with z-polynomials stored in ascending
order. Each factor is scaled by 2 to avoid all rational arithmetic.
The zero and minus-two branch lifts require a separate analytic argument.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace BBP.R157

abbrev Vec := List Int
abbrev Triple := Vec × Vec × Vec

def zeroV : Vec := List.replicate 120 0
def oneV : Vec := 1 :: List.replicate 119 0

def rotate (p : Vec) (k : Nat) : Vec :=
  let n := 120 - (k % 120)
  p.drop n ++ p.take n

def sub (p q : Vec) : Vec := List.zipWith (fun x y => x - y) p q
def twice (p : Vec) : Vec := p.map (fun x => 2*x)

-- Multiplication by 2(1-z^(-2j-1)Y). Here 0 ≤ j < 60.
def step (p : Triple) (j : Nat) : Triple :=
  let k := 119 - 2*j
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  (sub (sub (twice a) (rotate c (k+15))) (rotate c (k+105)),
   twice (sub b (rotate a k)), twice (sub c (rotate b k)))

def product (js : List Nat) : Triple := js.foldl step (oneV, zeroV, zeroV)

-- Cancel the leading coefficient against the monic polynomial
-- z^32 + z^28 - z^20 - z^16 - z^12 + z^4 + 1.
-- Working in descending order, a leading value t contributes -t at
-- offsets 4,28,32 and t at offsets 12,16,20.
def bump : Nat → Int → Vec → Vec
  | _, _, [] => []
  | 0, t, a :: v => (a + t) :: v
  | n + 1, t, a :: v => a :: bump n t v

def removeTop : Vec → Vec
  | [] => []
  | t :: p =>
    let v := bump 3 (-t) p
    let v := bump 11 t v
    let v := bump 15 t v
    let v := bump 19 t v
    let v := bump 27 (-t) v
    bump 31 (-t) v

def reduceSteps : Nat → Vec → Vec
  | 0, p => p
  | n + 1, p => reduceSteps n (removeTop p)

def reduce (p : Vec) : Vec := (reduceSteps 88 p.reverse).reverse

def reduced (js : List Nat) : Triple :=
  let p := product js
  (reduce p.1, reduce p.2.1, reduce p.2.2)

def ep : List Nat := [3,8,12,15,20,39,44,47,51,56]
def em : List Nat := [0,11,23,24,27,32,35,36,48,59]
def fp : List Nat := [0,19,24,27,31,36,43,48,52,55]
def fm : List Nat := [3,4,7,12,15,16,28,39,40,51]

theorem sizes : [ep,em,fp,fm].map List.length = [10,10,10,10] := by decide +kernel

theorem product10 : reduced ep = reduced em := by decide +kernel
theorem product30 : reduced fp = reduced fm := by decide +kernel

-- Fourier inversion at r = 2, before the factor 1/2.
def phase (h : Nat) (js : List Nat) : Vec :=
  js.foldl (fun v j =>
    List.zipWith (fun a b => a + b) v (rotate oneV (240+h-2*(2*j+1)))) zeroV

def slot (h : Nat) (p m : List Nat) : Vec := reduce (sub (phase h p) (phase h m))

def at0and20 (a b : Int) : Vec :=
  a :: (List.replicate 19 0 ++ (b :: List.replicate 11 0))

theorem slot10 : slot 10 ep em = at0and20 (-4) (-4) := by decide +kernel
theorem slot30 : slot 30 fp fm = at0and20 (-8) 4 := by decide +kernel

theorem firstOffset :
    List.zipWith (fun (a b : Int) => a+b) (slot 10 ep em) (slot 30 fp fm) =
      at0and20 (-12) 0 := by
  rw [slot10, slot30] <;> decide +kernel

#print axioms sizes
#print axioms product10
#print axioms product30
#print axioms slot10
#print axioms slot30
#print axioms firstOffset

end BBP.R157