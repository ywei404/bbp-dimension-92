import LogGridBound

/-! # Integer certificates for the seven orbit polynomials

Coefficients are listed in ascending order. All checks use integer
addition and multiplication. Evaluation transports a checked identity
to the complex logarithmic functional on each polynomial fibre.
-/
noncomputable section
namespace BBP.LogGrid.CRT
open Polynomial Finset BBP.Zero BBP.Zero.Images
open BBP.Transform BBP.Analytic BBP.Prime13 BBP.SmallKernel
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

abbrev Row := List ℤ

def plus : Row → Row → Row
  | [],b => b
  | a,[] => a
  | a::p,b::q => (a+b)::plus p q

def times (p : Row) : Row → Row
  | [] => []
  | a::q => plus (p.map (a*·)) (0::times p q)

def ev : Row → ℂ → ℂ
  | [],_ => 0
  | a::q,y => a + y*ev q y

theorem ev_plus (p q : Row) (y : ℂ) : ev (plus p q) y = ev p y + ev q y := by
  induction p generalizing q with
  | nil => simp [ev,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [ev,plus]
    | cons b q =>
      simp only [ev,plus,ih,Int.cast_add]
      ring

theorem ev_scale (a : ℤ) (p : Row) (y : ℂ) : ev (p.map (a*·)) y = a*ev p y := by
  induction p with
  | nil => simp [ev]
  | cons b p ih =>
    simp only [ev,List.map_cons,ih,Int.cast_mul]
    ring

theorem ev_times (p q : Row) (y : ℂ) : ev (times p q) y = ev p y * ev q y := by
  induction q with
  | nil => simp [ev,times]
  | cons a q ih =>
    rw [times,ev_plus,ev_scale,ev,ih,ev]
    push_cast
    ring

def atQ (p : Row) (i : ℕ) : ℚ := (p[i]?.getD 0 : ℤ)

theorem ev_poly (p : Row) (y : ℂ) (n : ℕ) (hn : p.length ≤ n) :
    ev p y = aeval y (BBP.Upper.Endpoint.H n (atQ p)) := by
  unfold BBP.Upper.Endpoint.H
  simp only [_root_.map_sum,_root_.map_mul,_root_.map_pow,aeval_C,aeval_X]
  change ev p y = ∑ i ∈ range n, (atQ p i : ℂ) * y^i
  induction n generalizing p with
  | zero =>
    have hp := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
    simp [hp,ev]
  | succ n ih =>
    cases p with
    | nil => simp [atQ,ev]
    | cons a p =>
      rw [sum_range_succ',ev,ih p (Nat.le_of_succ_le_succ hn),mul_sum]
      simp only [atQ,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
        Rat.cast_intCast,pow_zero,mul_one,pow_succ']
      rw [add_comm]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      ring

def trace (h j k : ℕ) : Row → ℂ
  | [] => 0
  | a::p => a * atom h j k + trace h j (k+1) p

theorem trace_eq (h j k : ℕ) (p : Row) :
    M (O h j) (fun x => (x*(x^h)^k)*ev p (x^h)) = trace h j k p := by
  induction p generalizing k with
  | nil => simp [M,ev,trace]
  | cons a p ih =>
    have he (x : ℂ) : (x*(x^h)^k)*ev (a::p) (x^h) =
        a * (x*(x^h)^k) + (x*(x^h)^(k+1))*ev p (x^h) := by rw [ev,pow_succ];ring
    simp only [he,M_add,M_mul_left,ih,trace,atom]

def orb (j : ℕ) : Row :=
  match j with
  | 0 => [-2,0,1]
  | 2 => [2,0,1]
  | 4 => [2,-2,1]
  | 6 => [2,2,1]
  | 8 => [4,0,-2,0,1]
  | 12 => [4,-4,2,-2,1]
  | _ => [16,-16,8,0,-4,0,2,-2,1]

def library : Row := times (orb 0) (times (orb 2) (times (orb 4) (times (orb 6)
  (times (orb 8) (times (orb 12) (orb 16))))))

theorem ev_orb (j h : ℕ) (x : ℂ) :
    ev (orb j) (x^h) = (O h j).eval x := by
  unfold orb O
  split <;> (try split) <;> first | contradiction | (norm_num [ev]; ring)

theorem ev_library (h : ℕ) (x : ℂ) :
    ev library (x^h) = (packet h).eval x := by
  simp only [library,ev_times,ev_orb,packet,eval_mul]

variable {h : ℕ} {p q r : Row}

theorem orbit (j : ℕ) (hn : O h j ≠ 0)
    (he : p = plus r (times (orb j) q)) :
    M (O h j) (fun x => x * ev p (x^h)) = trace h j 0 r := by
  rw [← trace_eq]
  refine M_congr hn fun x hx => ?_
  rw [he,ev_plus,ev_times,ev_orb,hx]
  ring

#print axioms ev_poly
#print axioms orbit
end BBP.LogGrid.CRT
end
