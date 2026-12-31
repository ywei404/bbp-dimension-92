import BBP1415

-- CoefTwo.lean
/-! Rational coefficients of the degree-two BBP identities, with one-based offsets. -/
namespace BBP.Evaluations

def coefD1 (j : ℕ) : ℚ :=
  (9/8) * (([16,-24,-8,-6,1,0] : List ℚ)[j-1]?).getD 0

def coefD2 (j : ℕ) : ℚ :=
  (2) * (([8,-8,-4,-8,-2,-2,1,0] : List ℚ)[j-1]?).getD 0

def coefD3 (j : ℕ) : ℚ :=
  (2/27) * (([243,-405,0,-81,-27,-72,-9,-9,0,-5,1,0] : List ℚ)[j-1]?).getD 0

def coefD4 (j : ℕ) : ℚ :=
  (27/2048) * (([1024,-512,0,-1152,-576,-1152,-432,-648,0,-162,243,0] : List ℚ)[j-1]?).getD 0

def coefD6 (j : ℕ) : ℚ :=
  (9/20) * (([32,0,-64,-48,-8,0,4,12,8,0,-1,0] : List ℚ)[j-1]?).getD 0

def coefD8 (j : ℕ) : ℚ :=
  (9/32768) * (([0,0,524288,0,0,-524288,0,0,-262144,0,0,-524288,
    0,0,-131072,0,0,-131072,0,0,65536,0,0,0,
    0,0,32768,0,0,-32768,0,0,-16384,0,0,-32768,
    0,0,-8192,0,0,-8192,0,0,4096,0,0,0,
    0,0,2048,0,0,-2048,0,0,-1024,0,0,-2048,
    0,0,-512,0,0,-512,0,0,256,0,0,0,
    0,0,128,0,0,-128,0,0,-64,0,0,-128,
    0,0,-32,0,0,-32,0,0,16,0,0,0,
    0,0,8,0,0,-8,0,0,-4,0,0,-8,
    0,0,-2,0,0,-2,0,0,1,0,0,0] : List ℚ)[j-1]?).getD 0

def coefD10 (j : ℕ) : ℚ :=
  (9/917504) * (([2097152,0,0,-8388608,0,0,1048576,0,0,3670016,0,0,
    -524288,0,0,-8388608,0,0,-262144,0,0,917504,0,0,
    950272,0,0,-524288,0,0,65536,0,0,229376,0,0,
    -32768,0,0,-319488,0,0,-16384,0,0,57344,0,0,
    8192,0,0,-32768,0,0,29696,0,0,14336,0,0,
    -2048,0,0,-32768,0,0,-1024,0,0,3584,0,0,
    512,0,0,-2048,0,0,256,0,0,896,0,0,
    -928,0,0,-2048,0,0,-64,0,0,224,0,0,
    32,0,0,-328,0,0,16,0,0,56,0,0,
    -8,0,0,-128,0,0,-29,0,0,14,0,0] : List ℚ)[j-1]?).getD 0

end BBP.Evaluations

-- LastFive.lean
noncomputable section
namespace BBP.Evaluations
open BBP.Transform

set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 5000

def coefD5 (j : ℕ) : ℚ :=
  (16/177147) * (([177147,-236196,0,-78732,78732,-104976,-52488,-104976,0,-46656,-23328,-62208,
    -15552,-20736,0,-20736,-6912,-9216,4608,-3072,0,-4096,2048,0] : List ℚ)[j-1]?).getD 0

def coefD9 (j : ℕ) : ℚ :=
  (9/458752) * (([0,3670016,0,0,-3801088,0,0,-8388608,0,0,-262144,0,
    0,917504,0,0,131072,0,0,-1343488,0,0,65536,0,
    0,229376,0,0,-32768,0,0,-524288,0,0,-118784,0,
    0,57344,0,0,8192,0,0,-32768,0,0,4096,0,
    0,14336,0,0,-2048,0,0,-32768,0,0,-1024,0,
    0,3584,0,0,3712,0,0,-2048,0,0,256,0,
    0,896,0,0,-128,0,0,-1248,0,0,-64,0,
    0,224,0,0,32,0,0,-128,0,0,116,0,
    0,56,0,0,-8,0,0,-128,0,0,-4,0,
    0,14,0,0,2,0,0,-8,0,0,1,0] : List ℚ)[j-1]?).getD 0


end BBP.Evaluations
end

-- BBPMixed.lean
/-! Exact coefficient identities in §19 and Appendix C, including all zero
offsets. The entries of R21, R22, D2 and D8–D10 include the rational h
specified in the corresponding catalogue. The two-block decomposition
below does not assume or prove the analytic value of a dilogarithm. -/
namespace BBP.Mixed
open BBP.Transform

def entry (xs : List ℤ) (j : ℕ) : ℚ := (((xs[j-1]?).getD 0 : ℤ) : ℚ)

def R21 (j : ℕ) : ℚ := 3/512 * entry [
  0,1024,0,0,768,0,0,0,0,0,256,0,
  0,-256,0,0,128,0,0,0,0,0,-64,0,
  0,64,0,0,-32,0,0,0,0,0,-24,0,
  0,-16,0,0,8,0,0,0,0,0,-4,0,
  0,-6,0,0,-2,0,0,0,0,0,1,0] j

def R22 (j : ℕ) : ℚ := 3/512 * entry [
  1024,0,0,0,0,0,-512,0,0,-768,0,0,
  -256,0,0,0,0,0,128,0,0,-128,0,0,
  -96,0,0,0,0,0,-32,0,0,32,0,0,
  -16,0,0,0,0,0,8,0,0,-8,0,0,
  4,0,0,0,0,0,3,0,0,2,0,0] j

def D2 (j : ℕ) : ℚ := 2 * entry [
  8,-8,-4,-8,-2,-2,1,0] j

def D8 (j : ℕ) : ℚ := 9/32768 * entry [
  0,0,524288,0,0,-524288,0,0,-262144,0,0,-524288,
  0,0,-131072,0,0,-131072,0,0,65536,0,0,0,
  0,0,32768,0,0,-32768,0,0,-16384,0,0,-32768,
  0,0,-8192,0,0,-8192,0,0,4096,0,0,0,
  0,0,2048,0,0,-2048,0,0,-1024,0,0,-2048,
  0,0,-512,0,0,-512,0,0,256,0,0,0,
  0,0,128,0,0,-128,0,0,-64,0,0,-128,
  0,0,-32,0,0,-32,0,0,16,0,0,0,
  0,0,8,0,0,-8,0,0,-4,0,0,-8,
  0,0,-2,0,0,-2,0,0,1,0,0,0] j

def D9 (j : ℕ) : ℚ := 9/458752 * entry [
  0,3670016,0,0,-3801088,0,0,-8388608,0,0,-262144,0,
  0,917504,0,0,131072,0,0,-1343488,0,0,65536,0,
  0,229376,0,0,-32768,0,0,-524288,0,0,-118784,0,
  0,57344,0,0,8192,0,0,-32768,0,0,4096,0,
  0,14336,0,0,-2048,0,0,-32768,0,0,-1024,0,
  0,3584,0,0,3712,0,0,-2048,0,0,256,0,
  0,896,0,0,-128,0,0,-1248,0,0,-64,0,
  0,224,0,0,32,0,0,-128,0,0,116,0,
  0,56,0,0,-8,0,0,-128,0,0,-4,0,
  0,14,0,0,2,0,0,-8,0,0,1,0] j

def D10 (j : ℕ) : ℚ := 9/917504 * entry [
  2097152,0,0,-8388608,0,0,1048576,0,0,3670016,0,0,
  -524288,0,0,-8388608,0,0,-262144,0,0,917504,0,0,
  950272,0,0,-524288,0,0,65536,0,0,229376,0,0,
  -32768,0,0,-319488,0,0,-16384,0,0,57344,0,0,
  8192,0,0,-32768,0,0,29696,0,0,14336,0,0,
  -2048,0,0,-32768,0,0,-1024,0,0,3584,0,0,
  512,0,0,-2048,0,0,256,0,0,896,0,0,
  -928,0,0,-2048,0,0,-64,0,0,224,0,0,
  32,0,0,-328,0,0,16,0,0,56,0,0,
  -8,0,0,-128,0,0,-29,0,0,14,0,0] j

def signedBlock (a : ℕ → ℚ) (j : ℕ) : ℚ :=
  32 * pack (-1024) 60 a (j+30) * (if 5 ∣ j then 232/9 else -16/3)

def correction1 (j : ℕ) : ℚ := entry [28,0,0,-68,0,0,7,0,0,-3,0,0] j
def correction2 (j : ℕ) : ℚ := entry [0,-48,0,0,28,0,0,-68,0,0,7,0] j / 2

def paired (a d : ℕ → ℚ) (j : ℕ) : ℚ :=
  pack (-1024) 60 (signedBlock a) j + pack 16 24 (pad 2 2 d) j

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem base_row : ∀ i : Fin 120,
    D8 (i.val+1) = pack 16 24 (pad 2 3 D2) (i.val+1) := by decide +kernel

theorem first_row : ∀ i : Fin 120,
    D9 (i.val+1) = 9/14 * paired R21 correction1 (i.val+1) := by decide +kernel

theorem second_row : ∀ i : Fin 120,
    D10 (i.val+1) = 9/14 * paired R22 correction2 (i.val+1) := by decide +kernel

#print axioms base_row
#print axioms first_row
#print axioms second_row

end BBP.Mixed

-- BBPMixedSum.lean
/-! The two series in Theorem 27 converge absolutely. Their sum is
14/9 times the normalized Appendix C row, before inserting Theorem 23.
In particular the analytic evaluation and the change of grid can be
checked independently. -/
namespace BBP.Mixed
open BBP.Transform
noncomputable section

theorem convergence (p N : ℕ) (B : ℚ) (A : ℕ → ℚ) (h : 1 < |(B:ℝ)|) :
    Summable (term p B N A) := by
  have hr : ‖(B:ℝ)⁻¹‖ < 1 := by
    rw [norm_inv, Real.norm_eq_abs]
    exact inv_lt_one_of_one_lt₀ h
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hr).mul_right
      (∑ j ∈ Finset.Icc 1 N, ‖(A j:ℝ)‖)) ?_
  intro n
  rw [term, norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum ?_
  intro j hj
  have h1 : 1 ≤ N * n + j := (Finset.mem_Icc.mp hj).1.trans (Nat.le_add_left _ _)
  have h2 : 1 ≤ ((N * n + j:ℕ):ℝ) := by exact_mod_cast h1
  rw [norm_div, norm_pow, Real.norm_eq_abs (↑(N*n+j) : ℝ), abs_of_pos (by linarith)]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ h2)

theorem expanded {a d v : ℕ → ℚ}
    (eq : ∀ i : Fin 120, v (i.val+1) = 9/14 * paired a d (i.val+1)) (n : ℕ) :
    term 2 1048576 120 v n =
      (9/14:ℝ) * (term 2 1048576 120 (pack (-1024) 60 (signedBlock a)) n +
        term 2 1048576 120 (pack 16 24 (pad 2 2 d)) n) := by
  unfold term
  rw [← mul_add, ← Finset.sum_add_distrib, mul_left_comm, Finset.mul_sum (s := Finset.Icc 1 120) (a := (9/14 : ℝ))]
  apply congrArg (fun y : ℝ => ((↑(1048576 : ℚ):ℝ)⁻¹)^n * y)
  refine Finset.sum_congr rfl ?_
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  have e := eq ⟨j-1, by omega⟩
  change v (j-1+1) = 9/14 * paired a d (j-1+1) at e
  rw [Nat.sub_add_cancel h₁] at e
  rw [e,paired]
  push_cast
  ring

def value (B : ℚ) (N : ℕ) (A : ℕ → ℚ) := ∑' n : ℕ, term 2 B N A n

theorem two_blocks {a d v : ℕ → ℚ}
    (eq : ∀ i : Fin 120, v (i.val+1) = 9/14 * paired a d (i.val+1)) :
    value (-1024) 60 (signedBlock a) + value 16 12 d =
      (14/9:ℝ) * value 1048576 120 v := by
  have h₁ : HasSum (term 2 1048576 120 (pack (-1024) 60 (signedBlock a)))
      (value (-1024) 60 (signedBlock a)) := by
    rw [show (1048576:ℚ) = (-1024)^2 by norm_num, show (120:ℕ) = 2*60 by decide,
      funext (pack_term 2 (-1024) (by decide : 0 < (60:ℕ)) (signedBlock a) 2)]
    exact group_hasSum (by decide : 0 < (2:ℕ))
      (convergence 2 60 (-1024) (signedBlock a) (by norm_num)).hasSum
  have h₂ : HasSum (term 2 1048576 120 (pack 16 24 (pad 2 2 d)))
      (value 16 12 d) := by
    rw [show (1048576:ℚ) = 16^5 by norm_num, show (120:ℕ) = 5*24 by decide,
      funext (pack_term 2 16 (by decide : 0 < (24:ℕ)) (pad 2 2 d) 5)]
    apply group_hasSum (by decide : 0 < (5:ℕ))
    exact (pad_iff 2 16 12 d (by decide : 0 < (2:ℕ)) _).mpr
      (convergence 2 12 16 d (by norm_num)).hasSum
  have hv : HasSum (term 2 1048576 120 v)
      ((9/14:ℝ) * (value (-1024) 60 (signedBlock a) + value 16 12 d)) := by
    refine ((h₁.add h₂).mul_left (9/14:ℝ)).congr_fun ?_
    intro n
    exact expanded eq n
  unfold value
  rw [hv.tsum_eq]
  unfold value
  ring

theorem D8_eq : value 1048576 120 D8 = value 16 8 D2 := by
  have h : HasSum (term 2 1048576 120 (pack 16 24 (pad 2 3 D2))) (value 16 8 D2) := by
    rw [show (1048576:ℚ) = 16^5 by norm_num, show (120:ℕ) = 5*24 by decide,
      funext (pack_term 2 16 (by decide : 0 < (24:ℕ)) (pad 2 3 D2) 5)]
    apply group_hasSum (by decide : 0 < (5:ℕ))
    exact (pad_iff 2 16 8 D2 (by decide : 0 < (3:ℕ)) _).mpr
      (convergence 2 8 16 D2 (by norm_num)).hasSum
  suffices h' : HasSum (term 2 1048576 120 D8) (value 16 8 D2) from h'.tsum_eq
  refine h.congr_fun ?_
  intro n
  unfold term
  apply congrArg (fun z : ℝ => ((↑(1048576 : ℚ):ℝ)⁻¹)^n * z)
  refine Finset.sum_congr rfl ?_
  intro j hj
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
  have e := base_row ⟨j-1,by omega⟩
  simp only [Nat.sub_add_cancel h₁] at e
  rw [e]

theorem D9_eq : value (-1024) 60 (signedBlock R21) + value 16 12 correction1 =
    (14/9:ℝ) * value 1048576 120 D9 := two_blocks first_row

theorem D10_eq : value (-1024) 60 (signedBlock R22) + value 16 12 correction2 =
    (14/9:ℝ) * value 1048576 120 D10 := two_blocks second_row

#print axioms convergence
#print axioms expanded
#print axioms two_blocks
#print axioms D8_eq
#print axioms D9_eq
#print axioms D10_eq
end
end BBP.Mixed

-- BBPCubicSpace.lean
/-! The arithmetic part of Theorem 36 and the common grid of §21.1.
No assertion of exhaustiveness, no evaluation of a weight-two period,
and no comparison conjecture enters the proof of the dimension of
the candidate cubic space. -/

noncomputable section
namespace BBP.Second
open BBP.Dimension BBP.Mixed BBP.Transform Module Real

def roots : Fin 3 → ℝ := ![1,u,u^2]
def cubicSpace : Submodule ℚ ℝ := Submodule.span ℚ (Set.range roots)

theorem coordinates (x : ℝ) :
    x ∈ cubicSpace ↔ ∃ a b c : ℚ, (a:ℝ) + b*u + c*u^2 = x := by
  unfold cubicSpace
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g 0,g 1,g 2,?_⟩
    simpa [roots,Fin.sum_univ_succ,Rat.smul_def,add_assoc] using h
  · rintro ⟨a,b,c,e⟩
    refine ⟨![a,b,c],?_⟩
    simpa [roots,Fin.sum_univ_succ,Rat.smul_def,add_assoc] using e

theorem independent : LinearIndependent ℚ roots := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f h i
  obtain ⟨ha,hb,hc⟩ := cubic_coordinates (f 0) (f 1) (f 2)
    (by simpa [roots,Fin.sum_univ_succ,Rat.smul_def,add_assoc] using h)
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem dimension : finrank ℚ ↥cubicSpace = 3 := by
  unfold cubicSpace
  rw [finrank_span_eq_card independent,Fintype.card_fin]

/-- The last paragraph of §22.2, with the membership premise separated. -/
theorem excludes_square_root (m : ℕ) (hm : ¬ IsSquare m) :
    √(m:ℝ) ∉ cubicSpace := by
  intro h
  obtain ⟨a,b,c,he⟩ := (coordinates _).mp h
  obtain ⟨hb,hc⟩ := rational_of_square a b c (m:ℚ) (by
    rw [he,Real.sq_sqrt (by positivity),Rat.cast_natCast])
  apply (irrational_sqrt_natCast_iff).2 hm
  exact ⟨a, by simpa [hb,hc] using he⟩

def combination (a b c : ℚ) (j : ℕ) := a*D8 j + b*D9 j + c*D10 j

private theorem mixed_term (a b c : ℚ) (n : ℕ) :
    BBP.Transform.term 2 1048576 120 (combination a b c) n =
      (a:ℝ) * BBP.Transform.term 2 1048576 120 D8 n +
      (b:ℝ) * BBP.Transform.term 2 1048576 120 D9 n +
      (c:ℝ) * BBP.Transform.term 2 1048576 120 D10 n := by
  unfold BBP.Transform.term
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold combination
  push_cast
  ring

theorem common_grid
    (base : value 16 8 D2 = π^2)
    (first : value 1048576 120 D9 = u*π^2)
    (second : value 1048576 120 D10 = u^2*π^2) (x : ℝ) (hx : x ∈ cubicSpace) :
    ∃ v : ℕ → ℚ, HasSum (BBP.Transform.term 2 1048576 120 v) (x*π^2) := by
  obtain ⟨a,b,c,rfl⟩ := (coordinates _).mp hx
  have h (A : ℕ → ℚ) : HasSum (BBP.Transform.term 2 1048576 120 A)
      (value 1048576 120 A) := (convergence 2 120 1048576 A (by norm_num)).hasSum
  have he := (((h D8).mul_left (a:ℝ)).add ((h D9).mul_left (b:ℝ))).add
    ((h D10).mul_left (c:ℝ))
  rw [D8_eq,base,first,second,show (a:ℝ)*π^2 + b*(u*π^2) + c*(u^2*π^2) =
    (a+b*u+c*u^2)*π^2 by ring] at he
  refine ⟨combination a b c,he.congr_fun ?_⟩
  intro n
  exact mixed_term a b c n

#print axioms coordinates
#print axioms independent
#print axioms dimension
#print axioms excludes_square_root
#print axioms common_grid

end BBP.Second
end

