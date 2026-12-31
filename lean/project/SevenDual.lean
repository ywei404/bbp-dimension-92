import SevenPeriod

/-! # Signed shift and sparse support certificates at radix two

On the seven-dimensional kernel we evaluate the scalar defects
C(j) − D C(j+L) and the off-support coefficients. Each displayed
combination recovers one coefficient of the kernel basis. In the
even-supported case the fourth basis vector survives.
-/
noncomputable section
namespace BBP.Seven
open BBP.Grid BBP.Mix BBP.SmallKernel
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def ZeroBlock (C : ℕ → ℚ) := HasSum (BBP.Transform.term 1 ((2:ℚ)^60) 120 C) 0

lemma zero_coefficients {C : ℕ → ℚ} (hz : ZeroBlock C) :
    ∃ x : Fin 7 → ℚ, ∑ i, x i • zeroVec i = arr C :=
  zero_representation ((value_iff (by norm_num)).mpr (by rw [zero_mul]; exact hz))

private theorem defect {C : ℕ → ℚ} {x : Fin 7 → ℚ}
    (hx : ∑ i, x i • zeroVec i = arr C)
    (L : ℕ) (D : ℚ) (s : List (ℕ × ℚ))
    (i : Fin 7)
    (ht : ∀ j : Fin 7, combination L D s (zeroVec j) = if i = j then 1 else 0)
    (hv : ∀ w ∈ s, (atJ w.1 - D • atJ (w.1+L)) (arr C) = 0) : x i = 0 := by
  have he := congrArg (combination L D s) hx
  have hu : combination L D s (arr C) = 0 := by
    clear he ht
    induction s with
    | nil => rfl
    | cons w t ih =>
      obtain ⟨j,a⟩ := w
      have hj := hv (j,a) (by simp)
      change (atJ j - D • atJ (j+L)) (arr C) = 0 at hj
      simp only [combination,LinearMap.add_apply,LinearMap.smul_apply]
      rw [hj,smul_zero,zero_add]
      exact ih fun w hw => hv w (List.mem_cons_of_mem _ hw)
  rw [hu] at he
  simpa [map_sum,map_smul,ht] using he

private theorem obstruct {C : ℕ → ℚ}
    (hc : arr C ≠ 0) (hz : ZeroBlock C)
    (L : ℕ) (D : ℚ) (s : Fin 7 → List (ℕ × ℚ))
    (ht : ∀ i j : Fin 7, combination L D (s i) (zeroVec j) = if i = j then 1 else 0)
    (hv : ∀ i, ∀ w ∈ s i, (atJ w.1 - D • atJ (w.1+L)) (arr C) = 0) : False := by
  obtain ⟨x,hx⟩ := zero_coefficients hz
  have he : x = 0 := funext fun i => defect hx L D (s i) i (ht i) (hv i)
  exact hc (by rw [← hx,he]; simp)

private theorem bad_period {C : ℕ → ℚ} {L : ℕ} {D : ℚ}
    (hc : arr C ≠ 0) (hz : ZeroBlock C) (hp : Period C L D) (hd : D ≠ 0)
    (s : Fin 7 → List (ℕ × ℚ))
    (ht : ∀ i j : Fin 7, combination L D (s i) (zeroVec j) = if i = j then 1 else 0)
    (hr : ∀ i, ∀ w ∈ s i, 0 < w.1 ∧ w.1+L ≤ 120) : False := by
  apply obstruct hc hz L D s ht
  intro i w hw
  obtain ⟨hj,hn⟩ := hr i w hw
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    atJ_arr _ _ hj (by omega),atJ_arr _ _ (by omega) hn,hp w.1 hj,
    mul_div_cancel₀ _ hd,sub_self]

private theorem bad_support {C : ℕ → ℚ} {p : ℕ}
    (hc : arr C ≠ 0) (hz : ZeroBlock C)
    (hp : ∀ j : ℕ, 0 < j → ¬ p ∣ j → C j = 0) (s : Fin 7 → List (ℕ × ℚ))
    (ht : ∀ i j : Fin 7, combination 0 0 (s i) (zeroVec j) = if i = j then 1 else 0)
    (hr : ∀ i, ∀ w ∈ s i, 0 < w.1 ∧ w.1 ≤ 120 ∧ ¬ p ∣ w.1) : False := by
  apply obstruct hc hz 0 0 s ht
  intro i w hw
  obtain ⟨hj,hn,hd⟩ := hr i w hw
  rw [zero_smul,sub_zero,atJ_arr _ _ hj hn,hp _ hj hd]

private def off2 : Fin 7 → List (ℕ × ℚ) :=
  ![[(1,2/5), (3,-4/3), (5,8/5), (7,32/15), (11,-512/15)],
    [(1,4/15), (3,2/3), (5,-8/5), (7,-32/15), (9,16/3), (11,64/5)],
    [(1,-2/3), (3,-2/3), (7,16/3), (9,-16/3)],
    [],
    [(1,1/3), (3,2/3), (9,-16/3), (11,-32/3)],
    [(1,1/3), (3,-2/3), (7,-8/3), (9,-16/3)],
    [(7,-8/3), (11,-32/3)]]

theorem sparse_two {C : ℕ → ℚ} (hz : ZeroBlock C)
    (hp : ∀ j : ℕ, 0 < j → ¬ 2 ∣ j → C j = 0) :
    ∃ a : ℚ, arr C = a • zeroVec 3 := by
  have ht : ∀ i j : Fin 7, i ≠ 3 →
      combination 0 0 (off2 i) (zeroVec j) = if i = j then 1 else 0 := by decide +kernel
  have hr : ∀ i, ∀ w ∈ off2 i, 0 < w.1 ∧ w.1 ≤ 120 ∧ ¬ 2 ∣ w.1 := by decide +kernel
  obtain ⟨x,hx⟩ := zero_coefficients hz
  have h0 (i : Fin 7) (hi : i ≠ 3) : x i = 0 := by
    apply defect hx 0 0 (off2 i) i (fun j => ht i j hi)
    intro w hw
    obtain ⟨hj,hn,hd⟩ := hr i w hw
    rw [zero_smul,sub_zero,atJ_arr _ _ hj hn,hp _ hj hd]
  refine ⟨x 3,?_⟩
  rw [← hx,Finset.sum_eq_single 3]
  · intro i _ hi
    rw [h0 i hi,zero_smul]
  · simp

#print axioms sparse_two

private def off3 : Fin 7 → List (ℕ × ℚ) :=
  ![[(1,89/85), (2,87/85), (4,-26/17), (5,456/85), (7,32/17), (8,80/17), (10,-2112/85)],
    [(1,-108/85), (2,-54/85), (4,-12/17), (5,-72/85), (7,-48/17), (8,16/17), (10,-96/85)],
    [(1,148/85), (2,74/85), (4,24/17), (5,-128/85), (7,96/17), (8,-32/17), (10,736/85)],
    [(1,43/85), (2,43/170), (4,1/17), (5,-28/85), (7,4/17), (8,-24/17), (10,416/85)],
    [(1,-81/85), (2,-83/85), (4,8/17), (5,-224/85), (7,32/17), (8,-56/17), (10,608/85)],
    [(1,233/85), (2,74/85), (4,24/17), (5,-128/85), (7,-40/17), (8,-32/17), (10,736/85)],
    [(1,-37/51), (2,-10/51), (4,-10/17), (5,32/51), (7,-40/17), (8,40/51), (10,-320/51)]]

theorem reject_off3 {C : ℕ → ℚ} (hc : arr C ≠ 0) (hz : ZeroBlock C)
    (hp : ∀ j : ℕ, 0 < j → ¬ 3 ∣ j → C j = 0) : False :=
  bad_support hc hz hp off3 (by decide +kernel) (by decide +kernel)

#print axioms reject_off3

private def off5 : Fin 7 → List (ℕ × ℚ) :=
  ![[(1,79/50), (2,27/50), (3,-42/25), (4,11/25), (6,72/25), (7,256/25), (8,-104/25)],
    [(1,84/25), (2,42/25), (3,36/25), (4,12/25), (6,24/25), (7,-48/25), (8,32/25)],
    [(1,1/50), (2,13/50), (3,2/25), (4,9/25), (6,-32/25), (7,64/25), (8,24/25)],
    [(1,-267/100), (2,-121/100), (3,-17/25), (4,-53/50), (6,-28/25), (7,-44/25), (8,-4/25)],
    [(1,7/2), (2,3/2), (3,2), (4,1)],
    [(1,51/50), (2,13/50), (3,2/25), (4,9/25), (6,-32/25), (7,-136/25), (8,24/25)],
    [(1,62/25), (2,31/25), (3,44/75), (4,16/25), (6,32/25), (7,8/75), (8,-24/25)]]

theorem reject_off5 {C : ℕ → ℚ} (hc : arr C ≠ 0) (hz : ZeroBlock C)
    (hp : ∀ j : ℕ, 0 < j → ¬ 5 ∣ j → C j = 0) : False :=
  bad_support hc hz hp off5 (by decide +kernel) (by decide +kernel)

#print axioms reject_off5

private def shiftN4 : Fin 7 → List (ℕ × ℚ) :=
  ![[(1,-19/15), (2,-6/5), (3,-2/15), (4,2/5), (5,76/15), (7,-88/15)],
    [(1,-2/5), (2,-2/5), (6,8/5), (7,-16/5)],
    [(2,2/5), (6,-8/5), (7,32/5)],
    [(1,1/10), (2,1/5), (3,-1/5), (4,-2/5), (5,-2/5), (7,16/5)],
    [(1,1/3), (3,2/3), (5,-4/3), (7,-8/3)],
    [(1,1/3), (3,-2/3), (5,-4/3)],
    [(7,-8/3)]]

theorem reject_shiftN4 {C : ℕ → ℚ} (hc : arr C ≠ 0) (hz : ZeroBlock C)
    (hp : Period C 4 (-4)) : False :=
  bad_period hc hz hp (by norm_num) shiftN4 (by decide +kernel) (by decide +kernel)

#print axioms reject_shiftN4

private def shiftP20 : Fin 7 → List (ℕ × ℚ) :=
  ![[(1,44/5), (2,-14/5), (3,-6/5), (4,8), (5,-12), (6,-16), (7,-296/5)],
    [(1,-3), (2,1), (4,-3), (5,4), (6,6), (7,20)],
    [(1,-1/5), (2,1/5), (3,4/5), (7,24/5)],
    [(1,3/10), (2,-2/15), (3,2/15), (6,-4/3), (7,-28/15)],
    [(1,53/5), (2,-18/5), (3,-2/5), (4,10), (5,-16), (6,-20), (7,-392/5)],
    [(1,-3/5), (2,-2/5), (3,-8/5), (7,-8/5)],
    [(3,-2/3), (7,-8/3)]]

theorem reject_shiftP20 {C : ℕ → ℚ} (hc : arr C ≠ 0) (hz : ZeroBlock C)
    (hp : Period C 20 (1024)) : False :=
  bad_period hc hz hp (by norm_num) shiftP20 (by decide +kernel) (by decide +kernel)

#print axioms reject_shiftP20

private def shiftP30 : Fin 7 → List (ℕ × ℚ) :=
  ![[(1,-17/220), (2,2/11), (3,-10/11), (4,5/11), (5,8/55), (6,-4/11), (7,70/11)],
    [(1,17/60), (4,-1/3), (5,-8/15), (6,4/3), (7,-2)],
    [(1,-1/5), (5,-4/5)],
    [(1,3/22), (2,1/11), (3,1/22), (4,-3/11), (5,3/11), (6,-2/11), (7,2/11)],
    [(1,17/165), (2,1/11), (3,6/11), (4,2/33), (5,-32/165), (6,16/33), (7,24/11)],
    [(1,4/5), (5,-4/5)],
    [(1,17/165), (2,1/11), (3,-4/33), (4,2/33), (5,-32/165), (6,16/33), (7,-16/33)]]

theorem reject_shiftP30 {C : ℕ → ℚ} (hc : arr C ≠ 0) (hz : ZeroBlock C)
    (hp : Period C 30 (32768)) : False :=
  bad_period hc hz hp (by norm_num) shiftP30 (by decide +kernel) (by decide +kernel)

#print axioms reject_shiftP30

private def shiftN30 : Fin 7 → List (ℕ × ℚ) :=
  ![[(1,26/19), (2,-16/19), (3,-238/57), (4,-36/19), (5,-36/19), (6,136/19), (7,1496/57)],
    [(1,-5/19), (2,6/19), (3,56/57), (4,4/19), (5,4/19), (6,-32/19), (7,-352/57)],
    [(3,-2/3), (7,16/3)],
    [(1,-59/76), (2,12/19), (3,31/19), (4,-11/19), (5,46/19), (6,-64/19), (7,-146/19)],
    [(1,1/19), (2,-5/19), (3,14/19), (4,22/19), (5,-16/19), (6,-24/19), (7,-88/19)],
    [(3,-2/3), (7,-8/3)],
    [(1,1/19), (2,-5/19), (3,-140/171), (4,-10/57), (5,-16/19), (6,80/57), (7,880/171)]]

theorem reject_shiftN30 {C : ℕ → ℚ} (hc : arr C ≠ 0) (hz : ZeroBlock C)
    (hp : Period C 30 (-32768)) : False :=
  bad_period hc hz hp (by norm_num) shiftN30 (by decide +kernel) (by decide +kernel)

#print axioms reject_shiftN30

end BBP.Seven
end
