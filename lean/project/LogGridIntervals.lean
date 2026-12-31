import LogGridHigh
import LogGridLinear

/-! # Rational interval certificates for heights 2, 3 and 5 -/
noncomputable section
namespace BBP.LogGrid
open Test
set_option maxHeartbeats 15000000
set_option maxRecDepth 65536

variable {ρ : ℝ}

private theorem rad2 (_hp : 0 < ρ) (he : ρ^(2*2) = 1/2) :
    70/100 < ρ^2 ∧ ρ^2 < 71/100 := by
  rw [pow_mul] at he
  constructor
  · by_contra! h
    nlinarith [sq_nonneg ρ]
  · by_contra! h
    nlinarith

private theorem radlt {h : ℕ} (hp : 0 < ρ) (he : ρ^(2*h) = 1/2) (d : ℕ) : ρ^d ≤ 1 := by
  have h1 : ρ ≤ 1 := by
    by_contra! hρ
    have := one_le_pow₀ (n:=2*h) hρ.le
    linarith
  exact pow_le_one₀ hp.le h1

private theorem ids_2_1_false : indices 2 1 0 false = true := by decide +kernel

private theorem c_h2a_1_false :
    checked 2 1 0 false h2a_poly (-4271574174568368046080/10000) (-4254280351999265341440/10000) = true := by
  decide +kernel

private theorem ids_2_1_true : indices 2 1 2 true = true := by decide +kernel

private theorem c_h2a_1_true :
    checked 2 1 2 true h2a_poly (-8266447188031092817920/10000) (-8249153365461990113280/10000) = true := by
  decide +kernel

theorem odd_h2a_1 (hp : 0 < ρ) (he : ρ^(2*2) = 1/2) :
    -41505174165846491136000/1000 < odd 2 1 ρ h2a ∧ odd 2 1 ρ h2a < -33204139332677192908800/1000 := by
  have h₁ := bounds hp he ids_2_1_false c_h2a_1_false
  have h₂ := bounds hp he ids_2_1_true c_h2a_1_true
  have ht := rad2 hp he
  
  rw [h2a,odd_eq (by decide)]
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms odd_h2a_1

private theorem ids_2_11_false : indices 2 11 2 false = true := by decide +kernel

private theorem c_h2a_11_false :
    checked 2 11 2 false h2a_poly (259407338536540569600/10000) (276701161105643274240/10000) = true := by
  decide +kernel

private theorem ids_2_11_true : indices 2 11 0 true = true := by decide +kernel

private theorem c_h2a_11_true :
    checked 2 11 0 true h2a_poly (3977579190893622067200/10000) (4012166836031827476480/10000) = true := by
  decide +kernel

theorem odd_h2a_11 (hp : 0 < ρ) (he : ρ^(2*2) = 1/2) :
    87160865748277631385600/1000 < odd 2 11 ρ h2a ∧ odd 2 11 ρ h2a < 95461900581446929612800/1000 := by
  have h₁ := bounds hp he ids_2_11_false c_h2a_11_false
  have h₂ := bounds hp he ids_2_11_true c_h2a_11_true
  have ht := rad2 hp he
  
  rw [h2a,odd_eq (by decide)]
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms odd_h2a_11

private theorem c_h2b_1_false :
    checked 2 1 0 false h2b_poly (-272377705463367598080/10000) (-263730794178816245760/10000) = true := by
  decide +kernel

private theorem c_h2b_1_true :
    checked 2 1 2 true h2b_poly (-7998392938210000896000/10000) (-7989746026925449543680/10000) = true := by
  decide +kernel

theorem odd_h2b_1 (hp : 0 < ρ) (he : ρ^(2*2) = 1/2) :
    -131778927976562609356800/1000 < odd 2 1 ρ h2b ∧ odd 2 1 ρ h2b < -124515522497539473408000/1000 := by
  have h₁ := bounds hp he ids_2_1_false c_h2b_1_false
  have h₂ := bounds hp he ids_2_1_true c_h2b_1_true
  have ht := rad2 hp he
  
  rw [h2b,odd_eq (by decide)]
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms odd_h2b_1

private theorem c_h2b_11_false :
    checked 2 11 2 false h2b_poly (8521531070925357711360/10000) (8534501437852184739840/10000) = true := by
  decide +kernel

private theorem c_h2b_11_true :
    checked 2 11 0 true h2b_poly (8257800276746541465600/10000) (8266447188031092817920/10000) = true := by
  decide +kernel

theorem odd_h2b_11 (hp : 0 < ρ) (he : ρ^(2*2) = 1/2) :
    50843838353161951641600/1000 < odd 2 11 ρ h2b ∧ odd 2 11 ρ h2b < 57069614478038925312000/1000 := by
  have h₁ := bounds hp he ids_2_11_false c_h2b_11_false
  have h₂ := bounds hp he ids_2_11_true c_h2b_11_true
  have ht := rad2 hp he
  
  rw [h2b,odd_eq (by decide)]
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms odd_h2b_11

private theorem ids_3_1_false : indices 3 1 0 false = true := by decide +kernel

private theorem c_h3a_1_false :
    checked 3 1 0 false h3a_poly (4323455642275676160000/10000) (4392630932552086978560/10000) = true := by
  decide +kernel

private theorem ids_3_1_true : indices 3 1 4 true = true := by decide +kernel

private theorem c_h3a_1_true :
    checked 3 1 4 true h3a_poly (2075258708292324556800/10000) (2109846353430529966080/10000) = true := by
  decide +kernel

theorem odd_h3a_1 (hp : 0 < ρ) (he : ρ^(2*3) = 1/2) :
    -174321731496555262771200/1000 < odd 3 1 ρ h3a ∧ odd 3 1 ρ h3a < -74709313498523684044800/1000 := by
  have h₁ := bounds hp he ids_3_1_false c_h3a_1_false
  have h₂ := bounds hp he ids_3_1_true c_h3a_1_true
  have ht := radlt hp he 4
  have hu : 0 < ρ^4 := by positivity
  rw [h3a,odd_eq (by decide)]
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms odd_h3a_1

private theorem ids_5_1_false : indices 5 1 0 false = true := by decide +kernel

private theorem c_h5a_1_false :
    checked 5 1 0 false h5a_poly (4946033254763373527040/10000) (5015208545039784345600/10000) = true := by
  decide +kernel

private theorem ids_5_1_true : indices 5 1 8 true = true := by decide +kernel

private theorem c_h5a_1_true :
    checked 5 1 8 true h5a_poly (933866418731546050560/10000) (1003041709007956869120/10000) = true := by
  decide +kernel

theorem odd_h5a_1 (hp : 0 < ρ) (he : ρ^(2*5) = 1/2) :
    -311288806243848683520000/1000 < odd 5 1 ρ h5a ∧ odd 5 1 ρ h5a < -207525870829232455680000/1000 := by
  have h₁ := bounds hp he ids_5_1_false c_h5a_1_false
  have h₂ := bounds hp he ids_5_1_true c_h5a_1_true
  have ht := radlt hp he 8
  have hu : 0 < ρ^8 := by positivity
  rw [h5a,odd_eq (by decide)]
  norm_num at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms odd_h5a_1
end BBP.LogGrid
end
