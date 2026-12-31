import SharpBasis

/-!
# The 92 principal blocks as a single indexed family

Each row retains the normalized rational coefficient function from its
summation theorem. The first five are written with one-based offsets here
because the earlier membership lemmas use finite vectors. All five sum
identities are checked in the common convention.
-/

noncomputable section
namespace BBP.Formal94
open Real BBP.Full BBP.Transform

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private def A1 (j : ℕ) : ℚ := if j = 1 then 6 else 0
private def A2 (j : ℕ) : ℚ := if j = 1 ∨ j = 2 then 2 else if j = 3 then 1 else 0
private def A3 (j : ℕ) : ℚ := if j = 1 then 4 else if j = 3 ∨ j = 5 then 1 else 0
private def A4 (j : ℕ) : ℚ := if j = 1 then 9 else if j = 4 then -9 else 0
private def A5 (j : ℕ) : ℚ := if j = 2 then 18 else if j = 5 then -9/2 else 0

private structure PrincipalBlock where
  B : ℚ
  N : ℕ
  A : ℕ → ℚ
  c : ℚ
  b : ℕ

/-- Index zero corresponds to row R1. -/
private def entry (i : Fin 92) : PrincipalBlock :=
  match i.val with
  | 0 => ⟨-3, 2, A1, 3, 1⟩
  | 1 => ⟨-4, 4, A2, 2, 2⟩
  | 2 => ⟨-8, 6, A3, 2, 3⟩
  | 3 => ⟨4, 6, A4, 2, 2⟩
  | 4 => ⟨4, 6, A5, 2, 2⟩
  | 5 => ⟨-27, 12, Trace.A6, 3, 3⟩
  | 6 => ⟨-27, 12, Trace.A7, 3, 3⟩
  | 7 => ⟨9, 12, Evaluations.A8, 3, 2⟩
  | 8 => ⟨9, 12, Evaluations.A9, 3, 2⟩
  | 9 => ⟨-1024, 20, Evaluations.A10, 2, 10⟩
  | 10 => ⟨-1024, 20, Evaluations.A11, 2, 10⟩
  | 11 => ⟨-1024, 20, Evaluations.A12, 2, 10⟩
  | 12 => ⟨-4, 20, Fives.A13, 2, 2⟩
  | 13 => ⟨-4, 20, Fives.A14, 2, 2⟩
  | 14 => ⟨-4, 20, Fives.A15, 2, 2⟩
  | 15 => ⟨-4, 20, Fives.A16, 2, 2⟩
  | 16 => ⟨-64, 24, Evaluations.A17, 2, 6⟩
  | 17 => ⟨-64, 24, Evaluations.A18, 2, 6⟩
  | 18 => ⟨64, 24, Evaluations.A19, 2, 6⟩
  | 19 => ⟨64, 24, Evaluations.A20, 2, 6⟩
  | 20 => ⟨-1024, 60, Evaluations.A21, 2, 10⟩
  | 21 => ⟨-1024, 60, Evaluations.A22, 2, 10⟩
  | 22 => ⟨-64, 60, Evaluations.A23, 2, 6⟩
  | 23 => ⟨-64, 60, Evaluations.A24, 2, 6⟩
  | 24 => ⟨-64, 60, Evaluations.A25, 2, 6⟩
  | 25 => ⟨-64, 60, Evaluations.A26, 2, 6⟩
  | 26 => ⟨4096, 60, Fives.A27, 2, 12⟩
  | 27 => ⟨4096, 60, Fives.A28, 2, 12⟩
  | 28 => ⟨4096, 60, Fives.A29, 2, 12⟩
  | 29 => ⟨4096, 60, Fives.A30, 2, 12⟩
  | 30 => ⟨4096, 72, Target.A31, 2, 12⟩
  | 31 => ⟨4096, 72, Target.A32, 2, 12⟩
  | 32 => ⟨4096, 72, Target.A33, 2, 12⟩
  | 33 => ⟨4096, 72, Target.A34, 2, 12⟩
  | 34 => ⟨531441, 120, Target.A35, 3, 12⟩
  | 35 => ⟨531441, 120, Target.A36, 3, 12⟩
  | 36 => ⟨531441, 120, Target.A37, 3, 12⟩
  | 37 => ⟨531441, 120, Target.A38, 3, 12⟩
  | 38 => ⟨531441/4096, 120, Target.A39, 3/2, 12⟩
  | 39 => ⟨531441/4096, 120, Target.A40, 3/2, 12⟩
  | 40 => ⟨531441/4096, 120, Target.A41, 3/2, 12⟩
  | 41 => ⟨531441/4096, 120, Target.A42, 3/2, 12⟩
  | 42 => ⟨4096, 168, Sevens.A43, 2, 12⟩
  | 43 => ⟨4096, 168, Sevens.A44, 2, 12⟩
  | 44 => ⟨4096, 168, Sevens.A45, 2, 12⟩
  | 45 => ⟨4096, 168, Sevens.A46, 2, 12⟩
  | 46 => ⟨4096, 168, Sevens.A47, 2, 12⟩
  | 47 => ⟨4096, 168, Sevens.A48, 2, 12⟩
  | 48 => ⟨4096, 168, Sevens.A49, 2, 12⟩
  | 49 => ⟨4096, 168, Sevens.A50, 2, 12⟩
  | 50 => ⟨4096, 168, Sevens.A51, 2, 12⟩
  | 51 => ⟨4096, 168, Sevens.A52, 2, 12⟩
  | 52 => ⟨4096, 168, Sevens.A53, 2, 12⟩
  | 53 => ⟨4096, 168, Sevens.A54, 2, 12⟩
  | 54 => ⟨-1073741824, 240, Trace.A55, 2, 30⟩
  | 55 => ⟨-1073741824, 240, Trace.A56, 2, 30⟩
  | 56 => ⟨-1073741824, 240, Trace.A57, 2, 30⟩
  | 57 => ⟨-1073741824, 240, Trace.A58, 2, 30⟩
  | 58 => ⟨1048576, 280, Sevens.A59, 2, 20⟩
  | 59 => ⟨1048576, 280, Sevens.A60, 2, 20⟩
  | 60 => ⟨1048576, 280, Sevens.A61, 2, 20⟩
  | 61 => ⟨1048576, 280, Sevens.A62, 2, 20⟩
  | 62 => ⟨1048576, 280, Sevens.A63, 2, 20⟩
  | 63 => ⟨1048576, 280, Sevens.A64, 2, 20⟩
  | 64 => ⟨1048576, 360, Sevens.A65, 2, 20⟩
  | 65 => ⟨1048576, 360, Sevens.A66, 2, 20⟩
  | 66 => ⟨1048576, 360, Sevens.A67, 2, 20⟩
  | 67 => ⟨1048576, 360, Sevens.A68, 2, 20⟩
  | 68 => ⟨1048576, 360, Sevens.A69, 2, 20⟩
  | 69 => ⟨1048576, 360, Sevens.A70, 2, 20⟩
  | 70 => ⟨1152921504606846976, 1320, Sevens.A71, 2, 60⟩
  | 71 => ⟨1152921504606846976, 1320, Sevens.A72, 2, 60⟩
  | 72 => ⟨1152921504606846976, 1320, Sevens.A73, 2, 60⟩
  | 73 => ⟨1152921504606846976, 1320, Sevens.A74, 2, 60⟩
  | 74 => ⟨1152921504606846976, 1320, Sevens.A75, 2, 60⟩
  | 75 => ⟨1152921504606846976, 1320, Sevens.A76, 2, 60⟩
  | 76 => ⟨1152921504606846976, 1320, Sevens.A77, 2, 60⟩
  | 77 => ⟨1152921504606846976, 1320, Sevens.A78, 2, 60⟩
  | 78 => ⟨1152921504606846976, 1320, Sevens.A79, 2, 60⟩
  | 79 => ⟨1152921504606846976, 1320, Sevens.A80, 2, 60⟩
  | 80 => ⟨1152921504606846976, 1560, Sevens.A81, 2, 60⟩
  | 81 => ⟨1152921504606846976, 1560, Sevens.A82, 2, 60⟩
  | 82 => ⟨1152921504606846976, 1560, Sevens.A83, 2, 60⟩
  | 83 => ⟨1152921504606846976, 1560, Sevens.A84, 2, 60⟩
  | 84 => ⟨1152921504606846976, 1560, Sevens.A85, 2, 60⟩
  | 85 => ⟨1152921504606846976, 1560, Sevens.A86, 2, 60⟩
  | 86 => ⟨1152921504606846976, 1560, Sevens.A87, 2, 60⟩
  | 87 => ⟨1152921504606846976, 1560, Sevens.A88, 2, 60⟩
  | 88 => ⟨1152921504606846976, 1560, Sevens.A89, 2, 60⟩
  | 89 => ⟨1152921504606846976, 1560, Sevens.A90, 2, 60⟩
  | 90 => ⟨1152921504606846976, 1560, Sevens.A91, 2, 60⟩
  | _ => ⟨1152921504606846976, 1560, Sevens.A92, 2, 60⟩

def base (i : Fin 92) : ℚ := (entry i).B
def len (i : Fin 92) : ℕ := (entry i).N
def num (i : Fin 92) : ℕ → ℚ := (entry i).A
def radix (i : Fin 92) : ℚ := (entry i).c
def power (i : Fin 92) : ℕ := (entry i).b

private theorem parameters : ∀ i : Fin 92, 0 < len i ∧ 1 < |base i| ∧
    1 < radix i ∧ 0 < power i ∧ |base i| = radix i ^ power i := by
  decide +kernel

theorem pos92 (i : Fin 92) : 0 < len i := (parameters i).1

theorem big92 (i : Fin 92) : 1 < |base i| := (parameters i).2.1

theorem radix92 (i : Fin 92) : 1 < radix i ∧ 0 < power i ∧ |base i| = radix i ^ power i :=
  (parameters i).2.2

private theorem first1 : HasSum (term 1 (-3) 2 A1) (rows 0 * π) := by
  rw [← BBP.Dimension.term_equiv, value1]
  change HasSum (BBP.Dimension.term (-3) 2 (fun i => A1 (i.val + 1))) _
  refine BBP.Analytic.madhava.congr_fun ?_
  intro n
  unfold BBP.Dimension.term
  norm_num [Fin.sum_univ_succ, A1]
  ring

private theorem first2 : HasSum (term 1 (-4) 4 A2) (rows 1 * π) := by
  rw [← BBP.Dimension.term_equiv, value2]
  change HasSum (BBP.Dimension.term (-4) 4 (fun i => A2 (i.val + 1))) _
  rw [one_mul]
  refine BBP.Euler.euler.congr_fun ?_
  intro n
  unfold BBP.Dimension.term
  norm_num [Fin.sum_univ_succ, A2]
  ring

private theorem first3 : HasSum (term 1 (-8) 6 A3) (rows 2 * π) := by
  rw [← BBP.Dimension.term_equiv, value3]
  change HasSum (BBP.Dimension.term (-8) 6 (fun i => A3 (i.val + 1))) _
  refine BBP.Third.R3.congr_fun ?_
  intro n
  unfold BBP.Dimension.term
  norm_num [Fin.sum_univ_succ, A3]
  ring

private theorem first4 : HasSum (term 1 4 6 A4) (rows 3 * π) := by
  rw [← BBP.Dimension.term_equiv, value4]
  change HasSum (BBP.Dimension.term 4 6 (fun i => A4 (i.val + 1))) _
  refine BBP.Cubic.R4.congr_fun ?_
  intro n
  unfold BBP.Dimension.term
  norm_num [Fin.sum_univ_succ, A4]
  ring

private theorem first5 : HasSum (term 1 4 6 A5) (rows 4 * π) := by
  rw [← BBP.Dimension.term_equiv, value5]
  change HasSum (BBP.Dimension.term 4 6 (fun i => A5 (i.val + 1))) _
  rw [show ((2:ℝ)^(1/3:ℝ))^2 = (2:ℝ)^(2/3:ℝ) by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num]
  refine BBP.Cubic.R5.congr_fun ?_
  intro n
  unfold BBP.Dimension.term
  norm_num [Fin.sum_univ_succ, A5]
  ring


private theorem withValue {i : Fin 92} {x : ℝ} {B : ℚ} {N : ℕ} {A : ℕ → ℚ}
    (hx : rows i = x) (hs : HasSum (term 1 B N A) (x * π)) :
    HasSum (term 1 B N A) (rows i * π) := by
  rwa [hx]

/-- The actual coefficient arrays, evaluated at one, give the ordered
independent family of multiples of π. -/
theorem has92 (i : Fin 92) :
    HasSum (term 1 (base i) (len i) (num i)) (rows i * π) := by
  fin_cases i
  · exact first1
  · exact first2
  · exact first3
  · exact first4
  · exact first5
  · exact withValue value6 BBP.Trace.r6
  · exact withValue value7 BBP.Trace.r7
  · exact withValue value8 BBP.Evaluations.r8
  · exact withValue value9 BBP.Evaluations.r9
  · exact withValue value10 BBP.Evaluations.r10
  · exact withValue value11 BBP.Evaluations.r11
  · exact withValue value12 BBP.Evaluations.r12
  · exact withValue value13 BBP.Fives.r13
  · exact withValue value14 BBP.Fives.r14
  · exact withValue value15 BBP.Fives.r15
  · exact withValue value16 BBP.Fives.r16
  · exact withValue value17 BBP.Evaluations.r17_angle
  · exact withValue value18 BBP.Evaluations.r18_angle
  · exact withValue value19 BBP.Evaluations.r19
  · exact withValue value20 BBP.Evaluations.r20
  · exact withValue value21 BBP.Evaluations.r21
  · exact withValue value22 BBP.Evaluations.r22
  · exact withValue value23 BBP.Evaluations.r23
  · exact withValue value24 BBP.Evaluations.r24
  · exact withValue value25 BBP.Evaluations.r25
  · exact withValue value26 BBP.Evaluations.r26
  · exact withValue value27 BBP.Fives.r27
  · exact withValue value28 BBP.Fives.r28
  · exact withValue value29 BBP.Fives.r29
  · exact withValue value30 BBP.Fives.r30
  · exact withValue value31 BBP.Target.r31
  · exact withValue value32 BBP.Target.r32
  · exact withValue value33 BBP.Target.r33
  · exact withValue value34 BBP.Target.r34
  · exact withValue value35 BBP.Target.r35
  · exact withValue value36 BBP.Target.r36
  · exact withValue value37 BBP.Target.r37
  · exact withValue value38 BBP.Target.r38
  · exact withValue value39 BBP.Target.r39
  · exact withValue value40 BBP.Target.r40
  · exact withValue value41 BBP.Target.r41
  · exact withValue value42 BBP.Target.r42
  · exact withValue value43 BBP.Sevens.r43
  · exact withValue value44 BBP.Sevens.r44
  · exact withValue value45 BBP.Sevens.r45
  · exact withValue value46 BBP.Sevens.r46
  · exact withValue value47 BBP.Sevens.r47
  · exact withValue value48 BBP.Sevens.r48
  · exact withValue value49 BBP.Sevens.r49
  · exact withValue value50 BBP.Sevens.r50
  · exact withValue value51 BBP.Sevens.r51
  · exact withValue value52 BBP.Sevens.r52
  · exact withValue value53 BBP.Sevens.r53
  · exact withValue value54 BBP.Sevens.r54
  · exact withValue value55 BBP.Trace.r55
  · exact withValue value56 BBP.Trace.r56
  · exact withValue value57 BBP.Trace.r57
  · exact withValue value58 BBP.Trace.r58
  · exact withValue value59 BBP.Sevens.r59
  · exact withValue value60 BBP.Sevens.r60
  · exact withValue value61 BBP.Sevens.r61
  · exact withValue value62 BBP.Sevens.r62
  · exact withValue value63 BBP.Sevens.r63
  · exact withValue value64 BBP.Sevens.r64
  · exact withValue value65 BBP.Sevens.r65
  · exact withValue value66 BBP.Sevens.r66
  · exact withValue value67 BBP.Sevens.r67
  · exact withValue value68 BBP.Sevens.r68
  · exact withValue value69 BBP.Sevens.r69
  · exact withValue value70 BBP.Sevens.r70
  · exact withValue value71 BBP.Sevens.r71
  · exact withValue value72 BBP.Sevens.r72
  · exact withValue value73 BBP.Sevens.r73
  · exact withValue value74 BBP.Sevens.r74
  · exact withValue value75 BBP.Sevens.r75
  · exact withValue value76 BBP.Sevens.r76
  · exact withValue value77 BBP.Sevens.r77
  · exact withValue value78 BBP.Sevens.r78
  · exact withValue value79 BBP.Sevens.r79
  · exact withValue value80 BBP.Sevens.r80
  · exact withValue value81 BBP.Sevens.r81
  · exact withValue value82 BBP.Sevens.r82
  · exact withValue value83 BBP.Sevens.r83
  · exact withValue value84 BBP.Sevens.r84
  · exact withValue value85 BBP.Sevens.r85
  · exact withValue value86 BBP.Sevens.r86
  · exact withValue value87 BBP.Sevens.r87
  · exact withValue value88 BBP.Sevens.r88
  · exact withValue value89 BBP.Sevens.r89
  · exact withValue value90 BBP.Sevens.r90
  · exact withValue value91 BBP.Sevens.r91
  · exact withValue value92 BBP.Sevens.r92

#print axioms pos92
#print axioms big92
#print axioms radix92
#print axioms has92

end BBP.Formal94
end
