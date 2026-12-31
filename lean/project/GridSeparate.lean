import GridInputs
import GridPeriods
import GridChecks

/-! # Separation from all shorter inputs, including zero relations -/
noncomputable section
namespace BBP.Grid
open BBP.Formal94 BBP.Transform BBP.SmallKernel BBP.Mix
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

def samples : Assertion →ₗ[ℚ] (Fin 120 → ℚ) where
  toFun p := arr (pos p.1)
  map_add' p q := by
    funext i
    simp only [arr,array,pos,Prod.fst_add,Pi.add_apply,mul_add]
  map_smul' r p := by
    funext i
    simp only [arr,array,pos,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

def observe (T : Dual) := T.comp samples

theorem observe_germ {b N : ℕ} (hb : 0 < b) (he : N = 2*b)
    (T : Dual) (B : ℚ) (A : ℕ → ℚ) (x : ℝ) :
    observe T (germ 2 b B N A,x) = T (arr (pack B N A)) := by
  change T (arr (pos (germ 2 b B N A))) = _
  congr 1
  funext i
  exact pos_self hb he (i.val+1) (by omega)

theorem observe8_zero {p : Assertion} (h : p ∈ generated 8) : observe test8 p = 0 := by
  suffices he : generated 8 ≤ LinearMap.ker (observe test8) from he h
  apply Submodule.span_le.mpr
  intro q hq
  change test8 (arr (pos q.1)) = 0
  rcases short_grid hq with hz|⟨b,N,B,hb,hn,hm,ha,hp,hs,h120,hc⟩
  · rw [hz,show arr (0 : ℕ → ℚ) = 0 from rfl,map_zero]
  rcases sparse_or_full hs h120 with hd | ⟨p,hp',hs'⟩
  · have := Nat.le_of_dvd hn hd
    rcases eight_period hb ha hp (by omega) with e|e
    · exact test8_p6 hc e
    · exact test8_n2 hc e
  rcases hp' with rfl|rfl|rfl
  · exact test8_s2 hc hs'
  · exact test8_s3 hc hs'
  · exact test8_s5 hc hs'

theorem observe20_short {q : Assertion} (hq : q ∈ shorter 20) :
    observe testL q = 0 ∧ observe testR q = 0 := by
  change testL (arr (pos q.1)) = 0 ∧ testR (arr (pos q.1)) = 0
  rcases short_grid hq with hz|⟨b,N,B,hb,hn,hm,ha,hp,hs,h120,hc⟩
  · rw [hz,show arr (0 : ℕ → ℚ) = 0 from rfl,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  rcases sparse_or_full hs h120 with hd | ⟨p,hp',hs'⟩
  · have := Nat.le_of_dvd hn hd
    rcases twenty_period hb ha hp h120 (by omega) with e|e
    · exact ⟨testL_p12 hc e,testR_p12 hc e⟩
    · exact ⟨testL_p10 hc e,testR_p10 hc e⟩
  rcases hp' with rfl|rfl|rfl
  · exact ⟨testL_s2 hc hs',testR_s2 hc hs'⟩
  · exact ⟨testL_s3 hc hs',testR_s3 hc hs'⟩
  · exact ⟨testL_s5 hc hs',testR_s5 hc hs'⟩

theorem observe20_zero {p : Assertion} (h : p ∈ generated 20) :
    observe testL p = 0 ∧ observe testR p = 0 := by
  have he : generated 20 ≤ (observe testL).ker ⊓ (observe testR).ker := by
    apply Submodule.span_le.mpr
    exact fun _ => observe20_short
  exact he h

theorem generated_mono {n m : ℕ} (hn : n ≤ m) : generated n ≤ generated m := by
  apply Submodule.span_mono
  rintro p ⟨c,b,D,L,A,hc,hb,hD,he,hL,hl,hp,ha,hs⟩
  exact ⟨c,b,D,L,A,hc,hb,hD,he,hL,lt_of_lt_of_le hl hn,hp,ha,hs⟩

#print axioms observe8_zero
#print axioms observe20_zero
end BBP.Grid
end
