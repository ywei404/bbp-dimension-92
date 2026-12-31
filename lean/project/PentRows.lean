import PentSym

/-! Original eight-digit encoding and the exact coordinates of all five arguments. -/
namespace BBP.Pent
open Complex
set_option maxHeartbeats 2000000

def digit (n k : ℕ) : ℤ := ((n / 10^k % 10 : ℕ) : ℤ) - 1
def raw (n : ℕ) : V := ⟨digit n 7,digit n 6,digit n 5,digit n 4,digit n 3,digit n 2,
    (n / 10 % 10 : ℕ)⟩
def decode (n : ℕ) : V := (raw n).tag (n%10)
def coded (n : ℕ) (x : V) : Bool :=
  decide (n < 10^8) && decide (n%10 < 6) && (raw n).good && (decode n).same x

structure Row where
  w : ℤ
  l : ℕ
  r : ℕ
  a : Mark
  b : Mark
  c : Mark
  p : Mark
  q : Mark

def Row.marks (x : Row) : List Mark := [x.a,x.b,x.c,x.p,x.q]
def Row.check (x : Row) : Bool :=
  x.marks.all Mark.ok && coded x.l x.a.pt && coded x.r x.b.pt &&
  x.a.pt.good && x.b.pt.good && x.c.pt.good &&
  (x.a.pt.mul x.b.pt).same x.c.pt &&
  (x.p.pt.mul x.c.pt.sub).same (x.a.pt.mul x.b.pt.sub) &&
  (x.q.pt.mul x.c.pt.sub).same (x.b.pt.mul x.a.pt.sub)

def Shape (a b c p q : ℂ) : Prop :=
  a ≠ 0 ∧ 1-a ≠ 0 ∧ b ≠ 0 ∧ 1-b ≠ 0 ∧ c ≠ 0 ∧ 1-c ≠ 0 ∧
  c = a*b ∧ p = a*(1-b)/(1-a*b) ∧ q = b*(1-a)/(1-a*b)

noncomputable def readCode (u j : ℂ) (n : ℕ) : ℂ :=
  V.transform (V.ev u j (raw n)) (n%10)

theorem coded_ev {u j : ℂ} (hu : u^3 = 2) (hj : j^2 = -1)
    {n : ℕ} {x : V} (h : coded n x = true) : V.ev u j x = readCode u j n := by
  simp only [coded,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,ht⟩,hg⟩,hs⟩ := h
  exact (V.same_ev u j hs).symm.trans (V.tag_ev hu hj hg ht)

theorem Row.shape {u j : ℂ} (hu : u^3 = 2) (hj : j^2 = -1)
    {x : Row} (hx : x.check = true) :
    let e := V.ev u j
    e x.a.pt = readCode u j x.l ∧ e x.b.pt = readCode u j x.r ∧
    Shape (e x.a.pt) (e x.b.pt) (e x.c.pt) (e x.p.pt) (e x.q.pt) := by
  simp only [check,Bool.and_eq_true,V.good] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,ha⟩,hb⟩,⟨a,a'⟩⟩,⟨b,b'⟩⟩,⟨c,c'⟩⟩,hc⟩,hp⟩,hq⟩ := hx
  have complement {v : V} (h : v.unit = true) (h' : v.sub.unit = true) :
      1 - V.ev u j v ≠ 0 := by rw [← V.sub_ev u j (V.denom h)]; exact V.ev_ne hu hj h'
  have ce := V.same_ev u j hc
  have pe := V.same_ev u j hp
  have qe := V.same_ev u j hq
  simp only [V.mul_ev hu hj,V.sub_ev u j (V.denom a),V.sub_ev u j (V.denom b),
    V.sub_ev u j (V.denom c)] at ce pe qe
  refine ⟨coded_ev hu hj ha,coded_ev hu hj hb,V.ev_ne hu hj a,complement a a',
    V.ev_ne hu hj b,complement b b',V.ev_ne hu hj c,complement c c',ce.symm,?_,?_⟩
  · rw [ce]
    exact (eq_div_iff (complement c c')).mpr pe
  · rw [ce]
    exact (eq_div_iff (complement c c')).mpr qe

structure Seed where
  n : ℤ
  m : ℕ
  a : Mark
  b : Mark

def Seed.check (x : Seed) : Bool :=
  x.a.ok && x.b.ok && x.a.pt.good && x.b.pt.good &&
  ((x.a.pt.mul x.a.pt).mul x.a.pt).same x.b.pt

theorem Seed.cube {u j : ℂ} (hu : u^3 = 2) (hj : j^2 = -1)
    {x : Seed} (hx : x.check = true) :
    V.ev u j x.b.pt = (V.ev u j x.a.pt)^3 := by
  simp only [check,Bool.and_eq_true] at hx
  rw [← V.same_ev u j hx.2, V.mul_ev hu hj,V.mul_ev hu hj]
  ring

abbrev Word := List (V × ℤ)
def Mark.letter (x : Mark) (w : ℤ) : V × ℤ := (x.rep,w*x.sign)
def Row.word (x : Row) : Word := [x.a.letter x.w,x.b.letter x.w,
    x.c.letter (-x.w),x.p.letter (-x.w),x.q.letter (-x.w)]
def Seed.word (x : Seed) : Word := [x.a.letter (-(9*x.n)),x.b.letter x.n]
def word (xs : List Row) (ys : List Seed) : Word :=
  xs.flatMap Row.word ++ ys.flatMap Seed.word
end BBP.Pent
