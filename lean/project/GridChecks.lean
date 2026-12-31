import GridDual

/-! # Dual certificates for the short periods and sparse supports -/
namespace BBP.Grid
open BBP.SmallKernel BBP.Mix
set_option maxHeartbeats 12000000
set_option maxRecDepth 22000

theorem test8_p6 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : Period C 12 (2^6)) :
    test8 (arr C) = 0 :=
  test_period hc hp (by norm_num)
    [(1,15), (4,-60), (7,120)]
    (by decide +kernel) (by decide +kernel)
#print axioms test8_p6

theorem test8_n2 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : Period C 4 (-4)) :
    test8 (arr C) = 0 :=
  test_period hc hp (by norm_num)
    [(1,-916/59), (2,3112/59), (3,2600/59), (4,-25224/295), (5,5232/59),
      (6,-4992/295), (7,-91264/295), (8,17056/59), (9,-66432/295), (10,-382592/295),
      (11,148480/59), (12,-196736/295)]
    (by decide +kernel) (by decide +kernel)
#print axioms test8_n2

theorem test8_s2 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : ∀ j : ℕ, 0 < j → ¬ 2 ∣ j → C j = 0) :
    test8 (arr C) = 0 :=
  test_sparse hc hp
    [(1,11), (3,8), (5,-96), (7,72), (9,320),
      (11,-640), (13,-576), (15,3072), (17,-1024), (19,-5632)]
    (by decide +kernel) (by decide +kernel)
#print axioms test8_s2

theorem test8_s3 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : ∀ j : ℕ, 0 < j → ¬ 3 ∣ j → C j = 0) :
    test8 (arr C) = 0 :=
  test_sparse hc hp
    [(1,15), (4,-60), (7,120), (13,-960), (16,3840),
      (19,-7680)]
    (by decide +kernel) (by decide +kernel)
#print axioms test8_s3

theorem test8_s5 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : ∀ j : ℕ, 0 < j → ¬ 5 ∣ j → C j = 0) :
    test8 (arr C) = 0 :=
  test_sparse hc hp
    [(4,-12), (6,-96), (7,48), (8,192), (9,384),
      (11,-768), (12,-768), (13,-384), (14,1536), (16,768)]
    (by decide +kernel) (by decide +kernel)
#print axioms test8_s5

theorem testL_p12 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : Period C 24 (2^12)) :
    testL (arr C) = 0 :=
  test_period hc hp (by norm_num)
    [(1,-1)]
    (by decide +kernel) (by decide +kernel)
#print axioms testL_p12

theorem testL_p10 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : Period C 20 (2^10)) :
    testL (arr C) = 0 :=
  test_period hc hp (by norm_num)
    [(1,-331/886), (2,119/443), (3,67/443), (4,-18/443), (5,890/443),
      (6,-1708/443), (7,100/443), (8,1168/443), (9,1016/443), (10,-576/443),
      (11,48/443), (12,-12800/443), (13,13312/443)]
    (by decide +kernel) (by decide +kernel)
#print axioms testL_p10

theorem testL_s2 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : ∀ j : ℕ, 0 < j → ¬ 2 ∣ j → C j = 0) :
    testL (arr C) = 0 :=
  test_sparse hc hp
    [(1,-1), (25,4096)]
    (by decide +kernel) (by decide +kernel)
#print axioms testL_s2

theorem testL_s3 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : ∀ j : ℕ, 0 < j → ¬ 3 ∣ j → C j = 0) :
    testL (arr C) = 0 :=
  test_sparse hc hp
    [(1,-1), (25,4096)]
    (by decide +kernel) (by decide +kernel)
#print axioms testL_s3

theorem testL_s5 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : ∀ j : ℕ, 0 < j → ¬ 5 ∣ j → C j = 0) :
    testL (arr C) = 0 :=
  test_sparse hc hp
    [(1,-533/484), (2,325/484), (3,-8/121), (4,419/363), (6,-1660/363),
      (7,-402/121), (8,3500/363), (9,664/121), (11,-1600/121), (12,-14144/363),
      (13,3568/121), (14,13120/363), (16,-28256/363)]
    (by decide +kernel) (by decide +kernel)
#print axioms testL_s5

theorem testR_p12 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : Period C 24 (2^12)) :
    testR (arr C) = 0 :=
  test_period hc hp (by norm_num)
    [(15,128)]
    (by decide +kernel) (by decide +kernel)
#print axioms testR_p12

theorem testR_p10 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : Period C 20 (2^10)) :
    testR (arr C) = 0 :=
  test_period hc hp (by norm_num)
    [(1,367/1772), (2,-413/886), (3,1331/886), (4,-1402/443), (5,410/443),
      (6,358/443), (7,1390/443), (8,-2548/443), (9,1364/443), (10,-9424/443),
      (11,15552/443), (12,-720/443), (13,-10592/443)]
    (by decide +kernel) (by decide +kernel)
#print axioms testR_p10

theorem testR_s2 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : ∀ j : ℕ, 0 < j → ¬ 2 ∣ j → C j = 0) :
    testR (arr C) = 0 :=
  test_sparse hc hp
    [(15,128), (39,-524288)]
    (by decide +kernel) (by decide +kernel)
#print axioms testR_s2

theorem testR_s3 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : ∀ j : ℕ, 0 < j → ¬ 3 ∣ j → C j = 0) :
    testR (arr C) = 0 :=
  test_sparse hc hp
    [(1,11/8), (2,-13/10), (4,3), (5,-36/5), (7,9),
      (8,-32/5), (10,224/5), (11,-264/5), (13,-24/5), (14,96),
      (16,192/5), (17,-64), (19,-576/5)]
    (by decide +kernel) (by decide +kernel)
#print axioms testR_s3

theorem testR_s5 {C : ℕ → ℚ} (hc : arr C ∈ admissible)
    (hp : ∀ j : ℕ, 0 < j → ¬ 5 ∣ j → C j = 0) :
    testR (arr C) = 0 :=
  test_sparse hc hp
    [(1,283/484), (2,-25/484), (3,103/121), (4,-1321/726), (6,1468/363),
      (7,124/121), (8,-716/363), (9,-1168/121), (11,2208/121), (12,1088/363),
      (13,-3104/121), (14,4352/363), (16,24512/363)]
    (by decide +kernel) (by decide +kernel)
#print axioms testR_s5

end BBP.Grid
