import PentRows

/-! Semantic interpretation of the signed certificate in an arbitrary
additive commutative group. In particular this works with torsion. -/
namespace BBP.Pent
open Complex
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
def put (a : V × ℤ) : Word → Word
  | [] => [a]
  | (x,n)::t => if a.1 = x then (x,a.2+n)::t else (x,n)::put a t

def collect (w : Word) : Word := w.foldr put []
def balanced (w : Word) : Bool := (collect w).all (fun v => v.2 == 0)

variable {H : Type} [AddCommGroup H]
def run (e : V → H) (w : Word) : H := (w.map (fun a => a.2 • e a.1)).sum
theorem run_put (e : V → H) (a : V × ℤ) (w : Word) :
    run e (put a w) = a.2 • e a.1 + run e w := by
  induction w with
  | nil => simp [run,put]
  | cons head tail ih =>
    rcases head with ⟨x,n⟩
    rw [put]
    split
    · next hx => simp only [run,List.map_cons,List.sum_cons,add_smul,hx]; abel
    · simp only [run,List.map_cons,List.sum_cons] at *
      rw [ih]
      abel

theorem run_zero (e : V → H) {w : Word} (h : balanced w = true) : run e w = 0 := by
  have hc : run e (collect w) = run e w := by
    clear h
    induction w with
    | nil => rfl
    | cons x t ih =>
      change run e (put x (collect t)) = _
      rw [run_put,ih]
      rfl
  rw [← hc]
  simp only [balanced,List.all_eq_true,beq_iff_eq] at h
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  rw [h v hv,zero_smul]

noncomputable def twoV (u : ℂ) (R : ℂ → H) (x : V) := (2:ℤ) • val u R x
noncomputable def Row.effect (u : ℂ) (R : ℂ → H) (x : Row) :=
  x.w • (twoV u R x.a.pt + twoV u R x.b.pt - twoV u R x.c.pt -
    twoV u R x.p.pt - twoV u R x.q.pt)
noncomputable def Seed.effect (u : ℂ) (R : ℂ → H) (x : Seed) :=
  x.n • ((9:ℤ) • twoV u R x.a.pt - twoV u R x.b.pt)
def Row.valid (x : Row) (u : ℂ) (R : ℂ → H) :=
  ∀ m ∈ x.marks, SymAt u R m.rep
def Seed.valid (x : Seed) (u : ℂ) (R : ℂ → H) :=
  SymAt u R x.a.rep ∧ SymAt u R x.b.rep

theorem letter_eval {u : ℂ} (hu : u^3 = 2) (R : ℂ → H) {x : Mark}
    (h : x.ok = true) (hs : SymAt u R x.rep) (n : ℤ) :
    (n*x.sign) • twoV u R x.rep = n • twoV u R x.pt := by
  unfold twoV
  rw [mul_smul,marked hu R h hs]

theorem run_row {u : ℂ} (hu : u^3 = 2) (R : ℂ → H) {x : Row}
    (hx : x.check = true) (hs : x.valid u R) :
    run (twoV u R) x.word = x.effect u R := by
  simp only [Row.check,Bool.and_eq_true] at hx
  have h := List.all_eq_true.mp hx.1.1.1.1.1.1.1.1
  have h1 := fun (m : Mark) (hm : m ∈ x.marks) => letter_eval hu R (h m hm) (hs m hm)
  simp only [Row.word,run,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Mark.letter,
    h1 x.a (by simp [Row.marks]),h1 x.b (by simp [Row.marks]),h1 x.c (by simp [Row.marks]),
    h1 x.p (by simp [Row.marks]),h1 x.q (by simp [Row.marks]),
    Row.effect,neg_smul,smul_sub,smul_add]
  abel

theorem run_seed {u : ℂ} (hu : u^3 = 2) (R : ℂ → H) {x : Seed}
    (hx : x.check = true) (hs : x.valid u R) :
    run (twoV u R) x.word = -x.effect u R := by
  simp only [Seed.check,Bool.and_eq_true] at hx
  simp only [Seed.word,run,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Mark.letter,
    letter_eval hu R hx.1.1.1.1 hs.1,letter_eval hu R hx.1.1.1.2 hs.2,Seed.effect]
  rw [neg_smul,mul_comm,mul_smul,smul_sub]
  abel

theorem flat {α : Type} (e : V → H) (g : α → Word) (xs : List α) :
    run e (xs.flatMap g) = (xs.map (fun x => run e (g x))).sum := by
  induction xs with
  | nil => simp [run]
  | cons x xs ih => simp only [run,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at *; rw [ih]

theorem comparison {u : ℂ} (hu : u^3 = 2) (R : ℂ → H) (xs : List Row) (ys : List Seed)
    (hx : xs.all Row.check = true) (hy : ys.all Seed.check = true)
    (hb : balanced (word xs ys) = true)
    (hs : ∀ x ∈ xs, x.valid u R) (ht : ∀ y ∈ ys, y.valid u R) :
    (ys.map (Seed.effect u R)).sum = (xs.map (Row.effect u R)).sum := by
  have eq := run_zero (twoV u R) hb
  have ra : run (twoV u R) (xs.flatMap Row.word) = (xs.map (Row.effect u R)).sum := by
    rw [flat]; congr 1
    exact List.map_congr_left (fun x h => run_row hu R (List.all_eq_true.mp hx x h) (hs x h))
  have rb : run (twoV u R) (ys.flatMap Seed.word) = -(ys.map (Seed.effect u R)).sum := by
    rw [flat]
    have em : ys.map (fun x => run (twoV u R) x.word) =
        ys.map (fun x => -Seed.effect u R x) :=
      List.map_congr_left (fun y h => run_seed hu R (List.all_eq_true.mp hy y h) (ht y h))
    rw [em]
    clear em hb ht hy eq
    induction ys with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons,List.sum_cons,ih]; abel
  rw [word,show ∀ a b : Word, run (twoV u R) (a++b) =
    run (twoV u R) a + run (twoV u R) b from by intros; simp [run],ra,rb,← sub_eq_add_neg] at eq
  exact (sub_eq_zero.mp eq).symm
end BBP.Pent
