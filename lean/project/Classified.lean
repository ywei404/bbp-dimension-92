import High
import SevenTheorem
import FullReduction

/-! Reassembly of the individual certified projections. -/
noncomputable section
namespace BBP.Second
open BBP.Prime13 BBP.Transform BBP.Mix BBP.Grid BBP.SmallKernel BBP.LogGrid BBP.Seven
open BBP.Dimension (u)
set_option maxHeartbeats 1050000
set_option maxRecDepth 12000

def Moves : Prop := ∀ {h r : ℕ}, (h=2 ∨ h=3 ∨ h=5) → r.Coprime h → FamilyMap h r

variable {N b s U V : ℕ} {B : ℚ} {A : ℕ → ℚ} {x : ℝ}

def Classified (N : ℕ) (B : ℚ) (y : ℝ) : Prop :=
  y ∈ cubicSpace ∧ (¬ Lifts 120 1048576 N B → ∃ q : ℚ, y = q)

theorem rat_classified (q : ℚ) : Classified N B q :=
  ⟨(coordinates _).mpr ⟨q,0,0,by simp⟩,fun _ => ⟨q,rfl⟩⟩

theorem piece_classified (mv : Moves) (hv : 0 < V) (hu : V < U) (hcop : U.Coprime V)
    (hc : PrimitiveRadix ((U:ℚ)/V)) (hb : 0 < b) (hn : 0 < N)
    (hB : |B| = ((U:ℚ)/V)^b) (hz : HasSum (term 1 B N A) 0)
    (p : Part B N b s A) {y : ℝ} (hs : Cert (fun j => (p.C j:ℂ)) (y:ℂ)) :
    Classified N B y := by
  by_cases h0 : y=0
  · simpa [h0] using (rat_classified (N:=N) (B:=B) 0)
  have ha := cert_active (by exact_mod_cast h0) hs
  obtain ⟨hl,hnz,hp,hm⟩ := p.normalized hv hu hcop hc hb hn hB hz ha
  have hpos := (Small.period_data hl).1
  have he := (one_lt_pow₀ hc.1 hpos.ne').trans_le (le_abs_self _)
  obtain ⟨hr,hz'⟩ := (mem_compact he).mp hm
  rcases high_or_one hl p.hh hnz with h1|⟨rfl,rfl,hh⟩
  · rw [h1,mul_one] at hp hz'
    obtain ⟨q,rfl⟩ := unit_rat hl hz' (hs.congr fun n hn => by
      rw [← period_eq_pack (by positivity) hp n hn])
    exact rat_classified q
  have hb2 : |B| = 2^b := by simpa using hB
  rw [show (↑(2:ℕ):ℚ)/↑(1:ℕ) = 2 by norm_num] at hp hz'
  obtain ⟨h3,t,q,ht,hq,hc',hy⟩ := classify_high hh p.hr (mv hh p.hr) ha hp hr hz' hs
  have hper := p.hper
  have hdiv := p.div
  rw [show 2*b*p.h=6*b by rw [h3];ring] at hper hdiv
  have hg := cubic_lift ht hb hn hb2 hper hdiv hq hc'
  refine ⟨(coordinates y).mpr ?_,fun h => (h hg).elim⟩
  rw [hy]
  rcases ht with rfl|rfl
  · refine ⟨0,q*(14/9),0,?_⟩
    push_cast
    ring
  · refine ⟨0,0,q*(14/9),?_⟩
    push_cast
    ring

theorem reassemble (hn : 0 < N) {F : ℕ → ℚ} (y : Fin N → ℝ)
    (h : Cert (fun n => (F n:ℂ)) (x:ℂ))
    (hy : ∀ i : Fin N, Cert (fun n => (filterResidue N i.val F n:ℂ)) (y i)) :
    x = ∑ i, y i := by
  have he := hasSum_sum (s:=Finset.univ) (fun i _ => (hy i).sum)
  have hs : HasSum (fun n : ℕ => (F n:ℂ)/(n:ℂ)^2)
      (((∑ i, y i:ℝ):ℂ)*(Real.pi:ℂ)^2) := by
    rw [Complex.ofReal_sum,Finset.sum_mul]
    refine he.congr_fun ?_
    intro n
    rw [Finset.sum_eq_single_of_mem (⟨n%N,Nat.mod_lt _ hn⟩:Fin N) (Finset.mem_univ _)]
    · simp [filterResidue]
    intro i _ hi
    have hne : n%N ≠ i.val%N := by
      rw [Nat.mod_eq_of_lt i.isLt]
      exact fun hh => hi (Fin.ext hh.symm)
    simp [filterResidue,hne]
  exact Complex.ofReal_injective (mul_right_cancel₀
    (by exact_mod_cast pow_ne_zero 2 Real.pi_ne_zero : (Real.pi:ℂ)^2 ≠ 0) (h.sum.unique hs))

theorem classification (mv : Moves) (h : Represents x N B) : Classified N B x := by
  obtain ⟨hn,hbig,A,hz,hs⟩ := h
  obtain ⟨U,V,b,hv,hu,hcop,hc,hb,hB⟩ := primitive_base hbig
  have parts (i : Fin N) : ∃ y : ℝ, Classified N B y ∧
      Cert (fun n => (chosen B N b i.val A n:ℂ)) y := by
    obtain ⟨p⟩ := part_exists (A:=A) (B:=B) hb hn i.isLt
    obtain ⟨y,_,ht,hf⟩ := p.coord hc hb hn hB hs
    exact ⟨y,piece_classified mv hv hu hcop hc hb hn hB hz p ht,hf⟩
  choose y hy ht using parts
  have hF := (Cert.pad_iff (by omega : 0 < 2*b) hn hbig (period_pack hn B A)).mpr hs
  have eq := reassemble (F:=padded B N b A) hn y hF ht
  rw [eq]
  refine ⟨cubicSpace.sum_mem (fun i _ => (hy i).1),?_⟩
  intro hh
  choose q hq using fun i => (hy i).2 hh
  exact ⟨∑ i, q i,by rw [Rat.cast_sum]; exact Finset.sum_congr rfl fun i _ => hq i⟩

#print axioms reassemble
#print axioms classification
end BBP.Second
end

