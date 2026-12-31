import Normalize
import CoordProject
import ZeroPad
import CoordPad

/-! A signed block, before and after each radical projection.
The original offset divisibility and the signed shift are retained. -/
noncomputable section
namespace BBP.Second
open BBP.Prime13 BBP.Transform BBP.Mix BBP.Grid BBP.LogGrid BBP.SmallKernel
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

variable {N b : ℕ} {B c : ℚ} {A : ℕ → ℚ}

def padded (B : ℚ) (N b : ℕ) (A : ℕ → ℚ) := pad 2 (2*b) (pack B N A)
def chosen (B : ℚ) (N b r : ℕ) (A : ℕ → ℚ) := filterResidue N r (padded B N b A)

theorem square_base (hB : |B| = c^b) : B^2 = c^(2*b) := by
  rw [Nat.mul_comm 2 b,pow_mul,← hB,sq_abs]

theorem padded_period (hb : 0 < b) (hn : 0 < N) :
    Period (padded B N b A) (2*b*N) B :=
  period_pad (by omega) (period_pack hn B A)

theorem choose_period (hb : 0 < b) (hn : 0 < N) (s : ℕ) :
    Period (chosen B N b s A) (2*b*N) B := by
  intro j hj
  simp only [chosen,filterResidue,Nat.add_mul_mod_self_right,padded_period hb hn j hj]
  split <;> simp

theorem double_period (hB : |B| = c^b) {h : ℕ} (hp : Period A (2*b*h) B) :
    Period A (2*(2*b)*h) (c^(2*b)) := by
  rw [mul_assoc,← square_base hB]
  exact hp.iterate 2

theorem choose_zero (hc : PrimitiveRadix c) (hb : 0 < b) (hn : 0 < N)
    (hB : |B| = c^b) (hz : HasSum (term 1 B N A) 0) (s : ℕ) :
    HasSum (term 1 (c^(2*b)) (2*(2*b)*N) (chosen B N b s A)) 0 := by
  have hF : HasSum (term 1 (c^(2*b)) (2*(2*b)*N) (padded B N b A)) (0*Real.pi) := by
    rw [zero_mul,← square_base hB,show 2*(2*b)*N=2*b*(2*N) by ring,padded,
      zero_pad (by omega),funext (pack_term 1 B hn A 2)]
    exact group_hasSum (by decide) hz
  have h2 : 0 < 2*b := by omega
  have hD : 1 < c^(2*b) := one_lt_pow₀ hc.1 h2.ne'
  have hDa : |c^(2*b)| = c^(2*b) := abs_of_pos (by linarith)
  let u := (c:ℝ)^(((2*N:ℕ):ℝ)⁻¹)
  have hpc : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c from lt_trans zero_lt_one hc.1)
  have hpu : 0 < u := by unfold u;positivity
  have he : u^(2*N) = (c:ℝ) := by
    unfold u
    rw [← Real.rpow_mul_natCast hpc.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have he' : u^(2*(2*b)*N) = ((|c^(2*b)|:ℚ):ℝ) := by
    rw [show 2*(2*b)*N = (2*N)*(2*b) by ring,pow_mul,he,hDa,Rat.cast_pow]

  obtain ⟨y,_,hy,hys⟩ := RadicalSlice.each_residue
    (hDa.symm ▸ hD : 1 < |c^(2*b)|) (by positivity) hpu he' hn he (hc.least hn u hpu he)
      isAlgebraic_zero hF s
  rw [hy rfl,zero_mul] at hys
  exact hys

theorem choose_cert {x : ℂ} (hc : PrimitiveRadix c) (hb : 0 < b) (hn : 0 < N)
    (hB : |B| = c^b) (hs : Cert (fun n => (pack B N A n : ℂ)) x) (s : ℕ) :
    ∃ y : ℂ, (s=0 → ∀ q : ℚ, x=q → y=q) ∧ Cert (fun n => (chosen B N b s A n : ℂ)) y := by
  have h2 : 0 < 2*b := by omega
  have hD : 1 < c^(2*b) := one_lt_pow₀ hc.1 h2.ne'
  have hDa : |c^(2*b)| = c^(2*b) := abs_of_pos (by linarith)
  let u := (c:ℝ)^(((2*N:ℕ):ℝ)⁻¹)
  have hpc : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c from lt_trans zero_lt_one hc.1)
  have hpu : 0 < u := by unfold u;positivity
  have he : u^(2*N) = (c:ℝ) := by
    unfold u
    rw [← Real.rpow_mul_natCast hpc.le,inv_mul_cancel₀ (by positivity),Real.rpow_one]
  have he' : u^(2*(2*b)*N) = ((|c^(2*b)|:ℚ):ℝ) := by
    rw [show 2*(2*b)*N = (2*N)*(2*b) by ring,pow_mul,he,hDa,Rat.cast_pow]

  have hB1 : 1 < |B| := by rw [hB]; exact one_lt_pow₀ hc.1 hb.ne'
  have hp := double_period hB (padded_period (B:=B) (A:=A) hb hn)
  have ht : Cert (fun n => (pack (c^(2*b)) (2*(2*b)*N) (padded B N b A) n:ℂ)) x := by
    have h := (Cert.pad_iff (by omega : 0 < 2*b) hn hB1 (period_pack hn B A)).mpr hs
    exact h.congr fun n hn' => congrArg (fun q : ℚ => (q:ℂ)) (period_eq_pack (by positivity) hp n hn')
  obtain ⟨y,hy,hys⟩ := each_C (hDa.symm ▸ hD : 1 < |c^(2*b)|) (by positivity) hpu he'
    hn he (hc.least hn u hpu he) ht s
  refine ⟨y,hy,hys.congr ?_⟩
  intro n hn'
  exact congrArg (fun q : ℚ => (q:ℂ)) (period_eq_pack (by positivity)
    (double_period hB (choose_period (A:=A) hb hn s)) n hn').symm

structure Part (B : ℚ) (N b s : ℕ) (A : ℕ → ℚ) where
  h : ℕ
  r : ℕ
  d : ℕ
  C : ℕ → ℚ
  hh : 0 < h
  hd : 0 < d
  hn : d*h=N
  hr : r.Coprime h
  index : 0 < r ∧ r ≤ h
  one : h=1 ↔ s=0
  coeff : pad 2 d C = chosen B N b s A
  hper : Period C (2*b*h) B
  div : ∀ j : ℕ, 0 < j → C j ≠ 0 → 2*b*h ∣ N*j
  res : ∀ j : ℕ, 0 < j → C j ≠ 0 → (j:ZMod h) = r

theorem part_exists (hb : 0 < b) (hn : 0 < N) {i : ℕ} (hi : i < N) :
    Nonempty (Part B N b i A) := by
  let s := if i=0 then N else i
  have hs : 0 < s := by unfold s; split <;> omega
  have hle : s ≤ N := by unfold s; split <;> omega
  have hmod : i%N = s%N := by unfold s;split <;> simp_all
  let d := Nat.gcd s N
  let h := N / d
  let r := s / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hs
  have hn : d * h = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right s N)
  have hr : d * r = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s N)
  have hp : 0 < h := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hn;omega)
  have hrp : 0 < r := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hr;omega)
  have hdvd : h ∣ N := ⟨d,by rw [Nat.mul_comm,hn]⟩
  let X := chosen B N b i A
  let C := fun j : ℕ => X (d*j) / (d:ℚ)^2
  have keep (j : ℕ) (hj : X j ≠ 0) : j%N = s%N := by
    by_contra e
    exact hj (by simp [X,chosen,filterResidue,hmod,e])
  have hd' (i : ℕ) (hi : X i ≠ 0) : d ∣ i := by
    have e : s % N = d * (r % h) := by rw [← Nat.mul_mod_mul_left,hr,hn]
    rw [← Nat.mod_add_div i N, keep i hi,e]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right s N) _)
  have eq : pad 2 d C = X := by
    funext i
    by_cases hi : d ∣ i
    · obtain ⟨k,rfl⟩ := hi
      rw [pad_at 2 hd]
      exact mul_div_cancel₀ _ (by positivity : (d:ℚ)^2 ≠ 0)
    rw [pad,ite_eq_right hi]
    by_contra e
    exact hi (hd' i (Ne.symm e))

  refine ⟨⟨h,r,d,C,hp,hd,hn,Nat.coprime_div_gcd_div_gcd hd,
    ⟨hrp,Nat.div_le_div_right hle⟩,?_,eq,?_,?_,?_⟩⟩
  · constructor
    · intro he
      have hr1 : r=1 := le_antisymm ((Nat.div_le_div_right hle : r ≤ h).trans_eq he) hrp
      rw [hr1,mul_one] at hr
      rw [he,mul_one] at hn
      unfold s at hr
      split at hr <;> omega
    · intro he
      have es : s = N := by simp [s,he]
      simp [h,d,es,Nat.div_self (show 0 < N by omega)]
  · intro j hj
    have e := choose_period (A:=A) (B:=B) hb (show 0 < N by omega) i (d*j) (by positivity)
    change X _ = X _ / B at e
    rw [← eq,show d*j+2*b*N = d*(j+2*b*h) by rw [← hn];ring,pad_at 2 hd,pad_at 2 hd,
      mul_div_assoc] at e
    exact mul_left_cancel₀ (by positivity : (d:ℚ)^2 ≠ 0) e
  · intro j _ hj
    have h1 : X (d*j) ≠ 0 := fun e => hj (by simp [C,e])
    have hdj : 2*b ∣ d*j := by
      by_contra e
      exact h1 (by simp [X,chosen,filterResidue,padded,pad,e])
    rw [← hn,show d*h*j=d*j*h by ring]
    exact mul_dvd_mul hdj (dvd_refl h)
  · intro j _ hj
    have hj' : X (d*j) ≠ 0 := fun e => hj (by simp [C,e])
    have he : (d*j) % (d*h) = (d*r) % (d*h) := by rw [hn,hr]; exact keep _ hj'
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at he
    have eq' := Nat.eq_of_mul_eq_mul_left hd he
    rw [← ZMod.natCast_mod j h,eq',ZMod.natCast_mod]

#print axioms choose_zero
#print axioms choose_cert
#print axioms part_exists
end BBP.Second
end
