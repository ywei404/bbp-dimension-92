import Split
import OddCert
import SevenCover
import SevenCarried

/-! From the original signed block to the rational projection. -/
noncomputable section
namespace BBP.Second
open BBP.Prime13 BBP.Mix BBP.Transform BBP.LogGrid BBP.Grid BBP.SmallKernel
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {N b s U V : ℕ} {c B : ℚ} {A : ℕ → ℚ} {x : ℂ}

theorem cert_active (hx : x ≠ 0) (hs : Cert (fun n => (A n:ℂ)) x) : Mix.Active A := by
  by_contra h
  have he : HasSum (fun n : ℕ => (A n:ℂ)/(n:ℂ)^2) 0 := by
    convert (hasSum_zero (β:=ℕ) (α:=ℂ)) using 1
    funext n
    by_cases hn : n=0
    · simp [hn]
    have e : A n = 0 := by_contra fun ha => h ⟨n,Nat.pos_of_ne_zero hn,ha⟩
    simp [e]
  exact mul_ne_zero hx (by exact_mod_cast pow_ne_zero 2 Real.pi_ne_zero) (hs.sum.unique he)

theorem cert_real (hs : Cert (fun n => (A n:ℂ)) x) : ∃ y : ℝ, x = y := by
  have h : HasSum (fun n : ℕ => (A n:ℂ)/(n:ℂ)^2) (starRingEnd ℂ (x*(Real.pi:ℂ)^2)) := by
    simpa [Function.comp_def] using hs.sum.map (starRingEnd ℂ) (by exact Complex.continuous_conj)
  have e := h.unique hs.sum
  rw [map_mul,map_pow,Complex.conj_ofReal] at e
  have he := mul_right_cancel₀ (by exact_mod_cast pow_ne_zero 2 Real.pi_ne_zero :
    (Real.pi:ℂ)^2 ≠ 0) e
  exact ⟨x.re,(Complex.conj_eq_iff_re.mp he).symm⟩

namespace Part
variable (p : Part B N b s A)
theorem zero (hc : PrimitiveRadix c) (hb : 0 < b) (hn : 0 < N) (hB : |B| = c^b)
    (hz : HasSum (term 1 B N A) 0) :
    HasSum (term 1 (c^(2*b)) (2*(2*b)*p.h) p.C) 0 := by
  apply (zero_pad p.hd).mp
  rw [p.coeff, show p.d*(2*(2*b)*p.h) = 2*(2*b)*N by rw [mul_left_comm,p.hn]]
  exact choose_zero hc hb hn hB hz s

theorem coord (hc : PrimitiveRadix c) (hb : 0 < b) (hn : 0 < N) (hB : |B| = c^b)
    (hs : Cert (fun n => (pack B N A n:ℂ)) x) :
    ∃ y : ℝ, (s=0 → ∀ q : ℚ, x=q → y=q) ∧ Cert (fun n => (p.C n:ℂ)) y ∧
      Cert (fun n => (chosen B N b s A n:ℂ)) y := by
  obtain ⟨z,hz,ht⟩ := choose_cert hc hb hn hB hs s
  obtain ⟨y,rfl⟩ := cert_real ht
  refine ⟨y,?_,?_,ht⟩
  · intro e q heq
    exact_mod_cast hz e q heq
  have h0 : 1 < |B| := by rw [hB]; exact one_lt_pow₀ hc.1 hb.ne'
  have hh := p.hh
  apply (Cert.pad_iff p.hd (by positivity) h0 p.hper).mp
  rwa [p.coeff]

theorem normalized (hv : 0 < V) (hu : V < U) (hcop : U.Coprime V)
    (hc : PrimitiveRadix ((U:ℚ)/V)) (hb : 0 < b) (hn : 0 < N)
    (hB : |B| = ((U:ℚ)/V)^b) (hz : HasSum (term 1 B N A) 0)
    (ha : Mix.Active p.C) :
    Small.Listed U V ∧ Z U p.h ≠ 0 ∧
    Period p.C (2*Small.period U*p.h) (((U:ℚ)/V)^(Small.period U)) ∧
    array (2*Small.period U*p.h) p.C ∈ compact U V p.h (Small.period U) p.r :=
  normalize hv hu hcop hc p.hh p.hr (by omega) (dvd_mul_right 2 b)
    (double_period hB p.hper) ha (fun j hj _ h => p.res j hj h) (p.zero hc hb hn hB hz)
end Part

theorem even_nonzero (hc : 1 < c) (hp : Period A 24 (c^12)) {y : ℝ} (hy : y ≠ 0)
    (hs : Cert (fun n => (A n:ℂ)) y) : Seven.EvenPart c A := by
  by_contra h
  unfold Seven.EvenPart at h
  push Not at h
  have hc0 := zero_lt_one.trans hc
  apply hy
  refine odd_zero (by decide : 0 < 24) hc ((one_lt_pow₀ hc (by decide : (12:ℕ) ≠ 0)).trans_le
    (le_abs_self _)) (by rw [← pow_mul]) h.1 ?_ (hs.congr ?_)
  · intro j hj hu
    by_cases hle : j ≤ 12
    · have ht := congrArg (fun t => t*c^j) (h.2 j hj hle)
      rw [add_mul,mul_right_comm (c^(12-j)),← pow_add,Nat.sub_add_cancel hle,zero_mul] at ht
      exact ht
    have ht := h.2 (24-j) (by omega) (by omega)
    rw [show 24-(24-j)=j by omega] at ht
    have he := congrArg (fun t => c^12*t) ht
    rw [mul_add,← mul_assoc,← pow_add,show 12+(12-(24-j))=j by omega,mul_zero] at he
    rw [mul_comm (A j),add_comm]
    exact he
  · intro n hn
    rw [← period_eq_pack (by decide) hp n hn]

theorem rational_necessity (hn : 0 < N) (hbig : 1 < |B|) {q : ℚ} (hq : q ≠ 0)
    (hs : Seven.Carried N B (q:ℂ)) : Seven.Supplied N B := by
  obtain ⟨A,hz,hc⟩ := hs
  obtain ⟨U,V,b,hv,hu,hcop,hp,hb,he⟩ := primitive_base hbig
  obtain ⟨p⟩ := part_exists (A:=A) (B:=B) hb hn hn
  obtain ⟨y,hy,ht,_⟩ := p.coord hp hb hn he hc
  have hy0 : y ≠ 0 := by rw [hy rfl q rfl]; exact_mod_cast hq
  have ha := cert_active (by exact_mod_cast hy0) ht
  obtain ⟨hl,_,hper,hm⟩ := p.normalized hv hu hcop hp hb hn he hz ha
  have hi := p.one.mpr rfl
  have hpos := (Small.period_data hl).1
  have hbase := (one_lt_pow₀ hp.1 hpos.ne').trans_le (le_abs_self _)
  have hz' := ((mem_compact hbase).mp hm).2
  have hdiv := p.div
  have hperiod := p.hper
  rw [hi,mul_one] at hper hz' hdiv hperiod
  have hx : Small.period U = Seven.E ((U:ℚ)/V) := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  rw [hx] at hper hz'
  refine Seven.coverage (C:=p.C) ?_ hb hn he hperiod hdiv ha hper hz' ?_
  · rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
  intro h
  have htwelve : Seven.E ((U:ℚ)/V) = 12 := by
    rcases h with h|h <;> rw [h] <;> decide +kernel
  rw [htwelve] at hper
  exact even_nonzero hp.1 hper hy0 ht

#print axioms Part.normalized
#print axioms Part.coord
#print axioms rational_necessity
end BBP.Second
end

