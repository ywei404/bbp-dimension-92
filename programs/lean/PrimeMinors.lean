import Std

/-!
The nine minors in the prime-order theorem. Rows are the coefficients
of X^0 through X^6 in increasing order. Columns correspond to
A, D*, G*, B_0/E, C*/H*, X and U, after clearing by W U.
The entries are least nonnegative residues computed by check_bound.py.
Here we check the resulting determinants over the integers modulo p.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace BBP.PrimeMinors

abbrev Row := List Int

def removeCol (j : Nat) (v : Row) : Row := v.take j ++ v.drop (j + 1)

-- Expand along the first row, using the explicit formula at size three.
def det3 : List Row → Int
  | [[a,b,c],[d,e,f],[g,h,i]] => a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)
  | _ => 0

def det : Nat → List Row → Int
  | 0, _ => 1
  | Nat.succ _, [] => 0
  | Nat.succ n, row :: rows =>
    if n == 2 then det3 (row :: rows)
    else
      ((row.zipIdx).map (fun t =>
        (if t.2 % 2 == 0 then (1 : Int) else -1) * t.1 *
        det n (rows.map (removeCol t.2)))).foldl (fun a b => a + b) 0

def m17 : List Row :=
  [[1,9,11,13,2,4,13],
   [12,11,7,13,15,12,16],
   [3,13,1,13,9,10,6],
   [10,15,9,8,14,14,3],
   [0,16,0,10,0,16,0],
   [15,9,3,11,3,6,10],
   [4,4,14,4,15,7,9]]
theorem minor17 : det 7 m17 % 17 = 7 := by decide +kernel

def m19 : List Row :=
  [[5,4,6,0,17,8,11],
   [12,16,3,10,1,17,0],
   [16,7,11,12,10,5,6],
   [13,13,3,13,1,0,10],
   [12,18,3,8,1,2,12],
   [7,18,2,5,4,5,4],
   [16,3,13,17,1,7,15]]
theorem minor19 : det 7 m19 % 19 = 18 := by decide +kernel

def m23 : List Row :=
  [[4,0,9,17,19,1,3],
   [17,19,10,0,2,10,0],
   [4,22,16,11,5,16,15],
   [17,14,12,5,21,13,15],
   [13,22,22,11,2,21,3],
   [5,3,22,21,21,5,6],
   [11,13,20,13,3,15,4]]
theorem minor23 : det 7 m23 % 23 = 18 := by decide +kernel

def m29 : List Row :=
  [[17,0,26,18,23,17,1],
   [7,2,18,6,19,10,1],
   [24,26,22,27,14,28,5],
   [3,11,2,0,17,23,27],
   [23,26,7,9,20,4,8],
   [1,26,12,14,15,2,13],
   [1,3,1,9,17,21,11]]
theorem minor29 : det 7 m29 % 29 = 7 := by decide +kernel

def m31 : List Row :=
  [[17,18,11,24,28,22,16],
   [28,13,24,10,1,27,4],
   [8,24,7,17,13,23,1],
   [10,22,11,23,20,24,10],
   [17,9,8,4,22,0,16],
   [17,8,23,17,10,29,1],
   [3,2,6,18,3,21,25]]
theorem minor31 : det 7 m31 % 31 = 12 := by decide +kernel

def m37 : List Row :=
  [[3,19,2,8,31,15,4],
   [32,9,0,33,29,0,32],
   [20,4,5,2,11,17,17],
   [27,8,35,6,3,23,11],
   [9,16,7,31,33,17,19],
   [36,4,4,20,18,9,36],
   [24,9,8,4,13,25,10]]
theorem minor37 : det 7 m37 % 37 = 1 := by decide +kernel

def m41 : List Row :=
  [[37,3,16,19,38,14,38],
   [2,16,35,40,3,3,38],
   [18,35,24,12,11,37,28],
   [33,17,39,34,2,39,23],
   [11,34,36,11,38,36,1],
   [33,36,7,7,10,8,2],
   [1,9,8,17,6,2,37]]
theorem minor41 : det 7 m41 % 41 = 28 := by decide +kernel

def m43 : List Row :=
  [[30,18,32,11,5,3,2],
   [11,32,21,0,40,20,42],
   [5,38,34,30,17,12,9],
   [28,7,41,30,36,7,33],
   [5,15,31,27,16,20,24],
   [28,24,39,18,24,1,38],
   [16,4,4,4,33,4,18]]
theorem minor43 : det 7 m43 % 43 = 35 := by decide +kernel

def m47 : List Row :=
  [[27,45,28,29,26,3,29],
   [38,15,9,11,7,20,14],
   [42,6,40,42,40,3,21],
   [43,9,11,27,4,46,3],
   [25,20,17,42,35,10,2],
   [43,45,20,29,12,11,4],
   [10,21,15,34,17,31,0]]
theorem minor47 : det 7 m47 % 47 = 27 := by decide +kernel

#print axioms minor17
#print axioms minor19
#print axioms minor23
#print axioms minor29
#print axioms minor31
#print axioms minor37
#print axioms minor41
#print axioms minor43
#print axioms minor47

end BBP.PrimeMinors
