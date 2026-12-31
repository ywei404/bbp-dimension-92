import BBP1415

/-! # The seven rational types

Lengths and signed bases are those of D1 through D7, in order. The
relation is the degree-independent lift relation of the manuscript.
The primitive types of any family with the stated coverage are its
minimal elements under a proper lift. -/
namespace BBP.Seven
open BBP.Transform BBP.Mix

abbrev Row := Fin 7
def length : Row → ℕ := ![6,8,12,12,24,12,20]
def radix : Row → ℚ := ![64,16,729,4096/729,531441/4096,-64,-1024]

def Supplied (N : ℕ) (B : ℚ) :=
  ∃ i : Row, Lifts (length i) (radix i) N B

def Minimal (P : ℕ → ℚ → Prop) (N : ℕ) (B : ℚ) :=
  P N B ∧ ¬ ∃ L D, P L D ∧ L < N ∧ Lifts L D N B

def E (c : ℚ) : ℕ := if c = 2 then 60 else if c = 4/3 then 6 else 12

/-- A nonzero even component rules out a purely imaginary weight vector. -/
def EvenPart (c : ℚ) (C : ℕ → ℚ) : Prop :=
  C 24 ≠ 0 ∨ ∃ j : ℕ, 0 < j ∧ j ≤ 12 ∧ C j + c^(12-j) * C (24-j) ≠ 0

set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

theorem specs : ∀ i : Row, 6 ≤ length i ∧ length i ≤ 24 ∧ 1 < |radix i| := by
  decide +kernel

theorem first_six : ∀ i : Mix.Row, length (Fin.castSucc i) = len i ∧
    radix (Fin.castSucc i) = base i := by decide +kernel

theorem from_pair {N : ℕ} {B : ℚ} (i : Mix.Row) (h : Lifts (len i) (base i) N B) :
    Supplied N B :=
  ⟨i.castSucc,by rw [(first_six i).1,(first_six i).2]; exact h⟩

theorem ascend {N L : ℕ} {B D : ℚ} (h : Supplied L D) (e : Lifts L D N B) :
    Supplied N B := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.trans e⟩

private theorem compare : ∀ i j : Row, ∀ k : Fin 4,
    (radix i)^(k.val+1) = radix j → i = j := by decide +kernel

theorem incomparable (i j : Row) :
    Lifts (length i) (radix i) (length j) (radix j) ↔ i = j := by
  constructor
  · rintro ⟨k,m,hk,hm,hb,hl⟩
    have hi := (specs i).1
    have hj := (specs j).2.1
    have e := Nat.mul_le_mul_left (k*m) hi
    have em := Nat.mul_le_mul_left k (show 1 ≤ m from hm)
    rw [Nat.mul_one] at em
    apply compare i j ⟨k-1,by omega⟩
    simpa only [Nat.sub_add_cancel hk] using hb.symm
  · rintro rfl
    exact ⟨1,1,by decide,by decide,by simp,by simp⟩

theorem row_supplied (i : Row) : Supplied (length i) (radix i) :=
  ⟨i,(incomparable i i).mpr rfl⟩

theorem minimal_iff {P : ℕ → ℚ → Prop} (h : ∀ N B, P N B ↔ Supplied N B)
    (N : ℕ) (B : ℚ) : Minimal P N B ↔ ∃ i : Row, N = length i ∧ B = radix i := by
  constructor
  · rintro ⟨ha,hm⟩
    obtain ⟨i,hi⟩ := (h N B).mp ha
    have hl : N ≤ length i := by
      by_contra! e
      exact hm ⟨_,_,(h _ _).mpr (row_supplied i),e,hi⟩
    obtain ⟨k,m,hk,hp,rfl,rfl⟩ := hi
    have hsize := (specs i).1
    have hmul : k*m ≤ 1 := Nat.le_of_mul_le_mul_right
      (by rw [one_mul]; exact hl) (show 0 < length i by omega)
    have he := Nat.mul_le_mul_left k (show 1 ≤ m from hp)
    rw [Nat.mul_one] at he
    exact ⟨i,by rw [show k*m=1 by have := mul_pos hk hp; omega,one_mul],
      by rw [show k=1 by omega,pow_one]⟩
  · rintro ⟨i,rfl,rfl⟩
    refine ⟨(h _ _).mpr (row_supplied i),?_⟩
    rintro ⟨L,D,hL,hl,e⟩
    obtain ⟨j,g⟩ := (h _ _).mp hL
    obtain rfl := (incomparable j i).mp (g.trans e)
    obtain ⟨k,m,hk,hm,_,rfl⟩ := g
    have he := Nat.mul_le_mul_right (length j) (show 1 ≤ k*m from mul_pos hk hm)
    rw [one_mul] at he
    exact (not_lt_of_ge he) hl

theorem numerical (N : ℕ) (B : ℚ) :
    (∃ i : Row, N = length i ∧ B = radix i) ↔
      (N,B) ∈ ([(6,64),(8,16),(12,729),(12,4096/729),(24,531441/4096),(12,-64),(20,-1024)] :
        List (ℕ × ℚ)) := by
  constructor
  · rintro ⟨i,rfl,rfl⟩
    fin_cases i <;> decide +kernel
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rintro (h|h|h|h|h|h|h)
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩
  · exact ⟨4,h⟩
  · exact ⟨5,h⟩
  · exact ⟨6,h⟩

#print axioms incomparable
#print axioms minimal_iff
#print axioms numerical
end BBP.Seven
