import Mathlib

/-! Exact coordinates in the six-dimensional algebra of Section 18.
A unit test multiplies by an explicit inverse. The soundness results
hold under every choice of the cubic and quadratic roots in ℂ. -/

namespace BBP.Pent
set_option maxHeartbeats 4000000
structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  h : ℤ
deriving DecidableEq, Repr

namespace V
def one : V := ⟨1,0,0,0,0,0,1⟩
def bar (x : V) : V := ⟨x.a,x.b,x.c,-x.d,-x.e,-x.f,x.h⟩
def sub (x : V) : V := ⟨x.h-x.a,-x.b,-x.c,-x.d,-x.e,-x.f,x.h⟩
def mul (x y : V) : V :=
  ⟨x.a*y.a-x.d*y.d + 2*(x.b*y.c+x.c*y.b-x.e*y.f-x.f*y.e),
   x.a*y.b+x.b*y.a-x.d*y.e-x.e*y.d+2*(x.c*y.c-x.f*y.f),
   x.a*y.c+x.b*y.b+x.c*y.a-x.d*y.f-x.e*y.e-x.f*y.d,
   x.a*y.d+x.d*y.a+2*(x.b*y.f+x.c*y.e+x.e*y.c+x.f*y.b),
   x.a*y.e+x.b*y.d+x.d*y.b+x.e*y.a+2*(x.c*y.f+x.f*y.c),
   x.a*y.f+x.b*y.e+x.c*y.d+x.d*y.c+x.e*y.b+x.f*y.a,
   x.h*y.h⟩
def same (x y : V) : Bool :=
  x.h != 0 && y.h != 0 && x.a*y.h == y.a*x.h && x.b*y.h == y.b*x.h &&
  x.c*y.h == y.c*x.h && x.d*y.h == y.d*x.h && x.e*y.h == y.e*x.h && x.f*y.h == y.f*x.h

def inverse (x : V) : V :=
  let z := x.mul x.bar
  let a := z.a
  let b := z.b
  let c := z.c
  mul ⟨z.h*(a*a-2*b*c),z.h*(2*c*c-a*b),z.h*(b*b-a*c),0,0,0,
    a*a*a+2*b*b*b+4*c*c*c-6*a*b*c⟩ x.bar
def unit (x : V) : Bool := same (mul x x.inverse) one
def good (x : V) : Bool := x.unit && x.sub.unit

noncomputable def ev (u j : ℂ) (x : V) : ℂ :=
  (x.a + x.b*u + x.c*u^2 + j*(x.d + x.e*u + x.f*u^2)) / x.h
theorem bar_ev (u j : ℂ) (x : V) : ev u j x.bar = ev u (-j) x := by
  simp only [ev,bar,Int.cast_neg]
  ring
theorem sub_ev (u j : ℂ) {x : V} (hx : x.h ≠ 0) :
    ev u j x.sub = 1-ev u j x := by
  have hh : (x.h : ℂ) ≠ 0 := by exact_mod_cast hx
  simp only [ev,sub,Int.cast_sub,Int.cast_neg]
  field_simp
  ring
theorem mul_ev {u j : ℂ} (hu : u^3 = 2) (hj : j^2 = -1) (x y : V) :
    ev u j (x.mul y) = ev u j x * ev u j y := by
  simp only [mul,ev,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,div_mul_div_comm]
  congr 1
  have h4 : u^4 = 2*u := by rw [show 4=3+1 from rfl,pow_succ,hu]
  ring_nf
  simp only [hu,h4,hj]
  ring
theorem same_ev (u j : ℂ) {x y : V} (h : x.same y = true) :
    ev u j x = ev u j y := by
  simp only [same,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hx,hy⟩,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  apply (div_eq_div_iff (by exact_mod_cast hx : (x.h:ℂ) ≠ 0)
    (by exact_mod_cast hy : (y.h:ℂ) ≠ 0)).mpr
  have castEq {v w z t : ℤ} (h : v*w=z*t) : (v:ℂ)*w = (z:ℂ)*t := by exact_mod_cast h
  linear_combination castEq a + u * castEq b + u^2 * castEq c +
    j * castEq d + (j*u) * castEq e + (j*u^2) * castEq f
theorem denom {x : V} (hx : x.unit = true) : x.h ≠ 0 := by
  simp only [unit,same,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hx
  exact left_ne_zero_of_mul (show x.h*x.inverse.h ≠ 0 from hx.1.1.1.1.1.1.1)
theorem ev_ne {u j : ℂ} (hu : u^3 = 2) (hj : j^2 = -1)
    {x : V} (h : x.unit = true) : ev u j x ≠ 0 := by
  have he := same_ev u j (x:=x.mul x.inverse) (y:=one) h
  rw [mul_ev hu hj] at he
  exact left_ne_zero_of_mul (he.trans_ne (by simp [ev,one]))
end V
end BBP.Pent
