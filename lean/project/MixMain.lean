import MixDyadic

/-!
## Separating rational growth rates

A label (i,w) gives the signed-block period 24w with multiplier (qᵢ)^12.
The first family has q₀ = 4. Width w there means dilation w of D1,
or dilation w/2 of D2 and D6 if w is even. The other three families
have qᵢ = 3, 4/3, 3/2 and use the original dilation as their width.
-/
namespace BBP.Mix

structure Label where
  kind : Fin 4
  w : ℕ
  pos : 0 < w
  deriving DecidableEq

def q : Fin 4 → ℚ := ![4,3,4/3,3/2]
def Label.step (t : Label) := 24*t.w
def Label.ratio (t : Label) := (q t.kind)^12
def Homogeneous (t : Label) (f : Seq) : Prop := Period f t.step t.ratio

private theorem v2 (k : Fin 4) :
    padicValRat 2 (q k) = ![2,0,2,-1] k := by
  have h₂ : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < (2:ℕ))
  have h₃ : padicValRat 2 3 = 0 := by
    rw [show (3:ℚ) = ((3:ℕ):ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide)]
    rfl
  have h₄ : padicValRat 2 4 = 2 := by
    rw [show (4:ℚ) = 2^2 by norm_num,padicValRat.pow,h₂]
    norm_num
  fin_cases k
  · exact h₄
  · exact h₃
  · change padicValRat 2 (4/3) = 2
    rw [padicValRat.div (by decide) (by decide),h₄,h₃]
    norm_num
  · change padicValRat 2 (3/2) = -1
    rw [padicValRat.div (by decide) (by decide),h₃,h₂]
    norm_num

private theorem v3 (k : Fin 4) :
    padicValRat 3 (q k) = ![0,1,-1,1] k := by
  have h₃ : padicValRat 3 3 = 1 := padicValRat.self (by decide : 1 < (3:ℕ))
  have h₂ : padicValRat 3 2 = 0 := by
    rw [show (2:ℚ) = ((2:ℕ):ℚ) by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide)]
    rfl
  have h₄ : padicValRat 3 4 = 0 := by
    rw [show (4:ℚ) = 2^2 by norm_num,padicValRat.pow,h₂]
    norm_num
  fin_cases k
  · exact h₄
  · exact h₃
  · change padicValRat 3 (4/3) = -1
    rw [padicValRat.div (by decide) (by decide),h₄,h₃]
    norm_num
  · change padicValRat 3 (3/2) = 1
    rw [padicValRat.div (by decide) (by decide),h₃,h₂]
    norm_num

theorem unique_label {t u : Label} {f : Seq} (ha : Active f)
    (ht : Homogeneous t f) (hu : Homogeneous u f) : t = u := by
  obtain ⟨i,n,hn⟩ := t
  obtain ⟨j,m,hm⟩ := u
  have e : ((q i)^12)^(24*m) = ((q j)^12)^(24*n) := Period.cross ha ht hu
  have h := congrArg (padicValRat 2) e
  have g := congrArg (padicValRat 3) e
  simp only [padicValRat.pow,v2,v3,Nat.cast_mul,Nat.cast_ofNat] at h g
  fin_cases i <;> fin_cases j <;> norm_num at h g <;>
    first | omega | (subst m; rfl)

def kill (n : ℕ) (B : ℚ) (f : Seq) (j : ℕ) : ℚ := f (j+n) - f j/B

theorem Homogeneous.kill {t : Label} {f : Seq} (h : Homogeneous t f) (N : ℕ) (B : ℚ) :
    Homogeneous t (Mix.kill N B f) := by
  intro j hj
  change Period f _ _ at h
  unfold Mix.kill
  rw [show j + t.step + N = j + N + t.step by omega, h (j+N) (by omega),h j hj]
  ring

private theorem sum_kill {s : Finset Label} (f : Label → Seq) (n : ℕ) (B : ℚ) (j : ℕ) :
    ∑ t ∈ s, kill n B (f t) j = (∑ t ∈ s, f t (j+n)) - (∑ t ∈ s, f t j) / B := by
  simp only [kill,Finset.sum_sub_distrib,Finset.sum_div]

/-- Remove one label by its own shift. No nonzero sequence can satisfy
the shifts of two different labels. -/
theorem separate (s : Finset Label) (f : Label → Seq)
    (h : ∀ t, Homogeneous t (f t))
    (hz : ∀ j : ℕ, 0 < j → ∑ t ∈ s, f t j = 0) :
    ∀ t ∈ s, ∀ j : ℕ, 0 < j → f t j = 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert t s ht ih =>
    let g := fun u => kill t.step t.ratio (f u)
    have hg : ∀ u, Homogeneous u (g u) := fun u => (h u).kill _ _
    have e (j : ℕ) (hj : 0 < j) : ∑ u ∈ s, g u j = 0 := by
      have h₀ := hz j hj
      have h₁ := hz (j+t.step) (by omega)
      rw [Finset.sum_insert ht] at h₀ h₁
      dsimp only [g]
      rw [sum_kill,eq_neg_of_add_eq_zero_right h₀,eq_neg_of_add_eq_zero_right h₁,
        show f t (j+t.step) = f t j / t.ratio from h t j hj,neg_div,sub_self]
    have hi := ih g hg e
    have hs (u : Label) (hu : u ∈ s) (j : ℕ) (hj : 0 < j) : f u j = 0 := by
      by_contra hn
      have he : Homogeneous t (f u) := fun r hr => sub_eq_zero.mp (hi u hu r hr)
      have eq := unique_label ⟨j,hj,hn⟩ he (h u)
      exact ht (eq.symm ▸ hu)
    intro u hu j hj
    rcases Finset.mem_insert.mp hu with rfl | h'
    · have he := hz j hj
      rw [Finset.sum_insert ht,Finset.sum_eq_zero (fun v hv => hs v hv j hj),add_zero] at he
      exact he
    · exact hs u h' j hj

theorem each_period {s : Finset Label} (f : Label → Seq) {N : ℕ} {B : ℚ}
    (h : ∀ t, Homogeneous t (f t))
    (hp : Period (∑ t ∈ s, f t) N B) :
    ∀ t ∈ s, Period (f t) N B := by
  have h0 (j : ℕ) (hj : 0 < j) : ∑ t ∈ s, kill N B (f t) j = 0 := by
    rw [sum_kill,← Finset.sum_apply,← Finset.sum_apply,hp j hj,sub_self]
  have hi := separate s (fun t => kill N B (f t)) (fun t => (h t).kill _ _) h0
  exact fun t ht j hj => sub_eq_zero.mp (hi t ht j hj)

#print axioms unique_label
#print axioms each_period
end BBP.Mix

/-! ## A rational subspace for each growth label -/
namespace BBP.Mix
open BBP.Transform

abbrev Term := Seq × ℚ

def idx : Fin 4 → Row := ![0,2,3,4]

def form (t : Label) (a b c : ℚ) : Term :=
  if t.kind = 0 ∧ 2 ∣ t.w then
    (dil (t.w/2) (tri a b c), a+b+c)
  else (a • dil t.w (seq (idx t.kind)), a)

def Band (t : Label) (p : Term) := ∃ a b c : ℚ, p = form t a b c

theorem band_zero (t : Label) : Band t 0 := by
  refine ⟨0,0,0,?_⟩
  unfold form
  split
  · have h0 : dil (t.w/2) 0 = 0 := by
      funext j
      simp [dil,pad]
    simp [tri,h0]
    rfl
  · simp
    rfl

theorem Band.add {t : Label} {p r : Term} (hp : Band t p) (hr : Band t r) :
    Band t (p + r) := by
  obtain ⟨a,b,c,rfl⟩ := hp
  obtain ⟨d,e,f,rfl⟩ := hr
  refine ⟨a+d,b+e,c+f,?_⟩
  unfold form
  split
  · have ht : tri (a+d) (b+e) (c+f) = tri a b c + tri d e f := by
      unfold tri
      module
    rw [ht,dil_add]
    exact Prod.ext rfl (by dsimp; ring)
  · simp only [add_smul]
    rfl

theorem Band.scale {t : Label} {p : Term} (hp : Band t p) (x : ℚ) :
    Band t (x • p) := by
  obtain ⟨a,b,c,rfl⟩ := hp
  refine ⟨x*a,x*b,x*c,?_⟩
  unfold form
  split
  · have ht : tri (x*a) (x*b) (x*c) = x • tri a b c := by
      unfold tri
      module
    rw [ht,dil_scale]
    exact Prod.ext rfl (by dsimp; ring)
  · rw [mul_smul]
    rfl

private theorem idx_period (i : Fin 4) : Period (seq (idx i)) 24 ((q i)^12) := by
  have he : ∀ k : Fin 4, ∃ e : Fin 5,
      e.val * len (idx k) = 24 ∧ base (idx k) ^ e.val = (q k)^12 := by decide +kernel
  obtain ⟨e,hn,hb⟩ := he i
  rw [← hn,← hb]
  exact (seq_period (idx i)).iterate e.val

theorem Band.hom {t : Label} {p : Term} (hp : Band t p) : Homogeneous t p.1 := by
  obtain ⟨a,b,c,rfl⟩ := hp
  unfold form
  split
  next h =>
    have he : t.w = 2 * (t.w/2) := (Nat.mul_div_cancel' h.2).symm
    have hw := t.pos
    have hl : (t.w/2)*24*2 = 24*t.w := by omega
    have hb : 4096^2 = (q t.kind)^12 := by rw [h.1]; decide +kernel
    have ha := ((tri_period a b c).dilate (by omega : 0 < t.w/2)).iterate 2
    rw [Nat.mul_comm 2,hl,hb] at ha
    exact ha
  next h =>
    have ha := ((idx_period t.kind).dilate t.pos).scale a
    rw [Nat.mul_comm t.w 24] at ha
    exact ha

theorem Band.active {t : Label} {p : Term} (hp : Band t p) (hne : p.2 ≠ 0) :
    Active p.1 := by
  obtain ⟨a,b,c,rfl⟩ := hp
  unfold form at *
  by_cases h : t.kind = 0 ∧ 2 ∣ t.w
  · rw [ite_eq_left h] at hne ⊢
    change a+b+c ≠ 0 at hne
    have ht : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      by_contra! he
      simp [he] at hne
    have hw := t.pos
    exact (tri_active ht).dilate (by omega : 0 < t.w/2)
  · rw [ite_eq_right h] at hne ⊢
    obtain ⟨j,hj,hf⟩ := (seq_active (idx t.kind)).dilate t.pos
    exact ⟨j,hj,mul_ne_zero (show a ≠ 0 from hne) hf⟩

theorem Band.classify {t : Label} {p : Term} (hp : Band t p) (ha : Active p.1)
    {B : ℚ} {N : ℕ} (h : Period p.1 N B) (hn : 0 < N) (hb : 1 < |B|) :
    ∃ i : Row, Lifts (len i) (base i) N B := by
  obtain ⟨a,b,c,rfl⟩ := hp
  unfold form at *
  by_cases he : t.kind = 0 ∧ 2 ∣ t.w
  · rw [ite_eq_left he] at ha h
    have hm := t.pos
    have ht : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      by_contra! hx
      obtain ⟨j,hj,hf⟩ := ha
      simp [hx,tri,dil,pad] at hf
    obtain ⟨k,hk,rfl,hq⟩ := h.remove (by omega : 0 < t.w/2) hn (not_zero hb) (tri_active ht)
    obtain ⟨i,hi⟩ := dyadic_lift hk ht hq
    exact ⟨i,transfer hi (by omega)⟩
  · rw [ite_eq_right he] at ha h
    have hne : a ≠ 0 := by
      intro hx
      obtain ⟨j,hj,hf⟩ := ha
      simp [hx] at hf
    exact ⟨idx t.kind,single_padded _ t.pos hn hb (h.unscale hne)⟩

#print axioms Band.hom
#print axioms Band.classify
end BBP.Mix

/-! ## Collecting finitely many dilations by their common growth rate -/
namespace BBP.Mix

theorem in_band (i : Row) {m : ℕ} (hm : 0 < m) :
    ∃ t : Label, Band t (dil m (pair i),1) := by
  fin_cases i
  · change ∃ t : Label, Band t (dil m (pair 0),1)
    refine ⟨⟨0,m,hm⟩,1,0,0,?_⟩
    have hp : pair 0 = seq 0 := by funext j; simp [pair]
    by_cases hd : 2 ∣ m
    · have h2 : 0 < m/2 := by omega
      have eq : m/2 * 2 = m := by omega
      have e := dil_nested (k := 2) h2 (seq 0)
      rw [eq] at e
      simp [form,hd,tri,e,hp]
    · simp [form,hd,hp]
      rfl
  · change ∃ t : Label, Band t (dil m (pair 1),1)
    refine ⟨⟨0,2*m,by omega⟩,0,1,0,?_⟩
    have hp : pair 1 = seq 1 := by funext j; simp [pair]
    simp [form,tri,hp]
  · change ∃ t : Label, Band t (dil m (pair 2),1)
    refine ⟨⟨1,m,hm⟩,1,0,0,?_⟩
    have hp : pair 2 = seq 2 := by funext j; simp [pair]
    simp [form,hp,idx]
  · change ∃ t : Label, Band t (dil m (pair 3),1)
    refine ⟨⟨2,m,hm⟩,1,0,0,?_⟩
    have hp : pair 3 = seq 3 := by funext j; simp [pair]
    simp [form,hp,idx]
  · change ∃ t : Label, Band t (dil m (pair 4),1)
    refine ⟨⟨3,m,hm⟩,1,0,0,?_⟩
    have hp : pair 4 = seq 4 := by funext j; simp [pair]
    simp [form,hp,idx]
  · change ∃ t : Label, Band t (dil m (pair 5),1)
    refine ⟨⟨0,2*m,by omega⟩,0,9/4,-5/4,?_⟩
    have hp : pair 5 = tri 0 (9/4) (-5/4) := by
      funext j
      simp only [pair,ite_true,tri,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    simp only [form,hp,Nat.mul_div_cancel_left m (by decide : 0 < (2:ℕ)),
      dvd_mul_right, and_self, ite_true]
    norm_num

def Collected (p : Term) : Prop :=
  ∃ (s : Finset Label) (F : Label → Term), (∀ t, Band t (F t)) ∧
    (∀ t, t ∉ s → F t = 0) ∧ ∑ t ∈ s, F t = p

theorem collect {f : Seq} {v : ℚ} (h : Combination f v) : Collected (f,v) := by
  unfold Combination at h
  generalize (f,v) = p at h ⊢
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,m,hm,rfl⟩ := hp
    obtain ⟨t,ht⟩ := in_band i hm
    refine ⟨{t},fun u => if t = u then (dil m (pair i),1) else 0,?_,?_,?_⟩
    · intro u
      dsimp only
      split
      next e => subst u; exact ht
      next => exact band_zero u
    · intro u hu
      simp only [Finset.mem_singleton] at hu
      simp [Ne.symm hu]
    · simp
  | zero => exact ⟨∅,fun _ => 0, band_zero,fun _ _ => rfl,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,F,hF,hs,rfl⟩ := hx
    obtain ⟨u,G,hG,hu,rfl⟩ := hy
    refine ⟨s ∪ u,fun t => F t + G t,fun t => (hF t).add (hG t),?_,?_⟩
    · intro t ht
      simp only [Finset.mem_union,not_or] at ht
      dsimp only
      rw [hs t ht.1, hu t ht.2, add_zero]
    · have ef : ∑ t ∈ s, F t = ∑ t ∈ s ∪ u, F t :=
        Finset.sum_subset Finset.subset_union_left (fun t _ => hs t)
      have eg : ∑ t ∈ u, G t = ∑ t ∈ s ∪ u, G t :=
        Finset.sum_subset Finset.subset_union_right (fun t _ => hu t)
      rw [Finset.sum_add_distrib,ef,eg]
  | smul r x _ hx =>
    obtain ⟨s,F,hF,hs,rfl⟩ := hx
    refine ⟨s, fun t => r • F t, fun t => (hF t).scale r,?_,?_⟩
    · intro t ht
      dsimp only
      rw [hs t ht,smul_zero]
    · exact (Finset.smul_sum).symm

#print axioms collect
end BBP.Mix

/-!
# Primitive types in the paired construction

The conclusion allows any finite rational mixture, with no bound on
dilations or intermediate lengths. The normalizing coordinate records
the sum of the scalar weights. The necessity argument only needs a
nonzero positive-index coefficient, even without a normalization.
-/
namespace BBP.Mix
open BBP.Transform

private theorem exists_band {f : Seq} {v : ℚ} {N : ℕ} {B : ℚ}
    (hc : Combination f v) (hp : Period f N B) (ht : v ≠ 0 ∨ Active f) :
    ∃ t p, Band t p ∧ Period p.1 N B ∧ Active p.1 := by
  obtain ⟨s,F,hF,_,hs⟩ := collect hc
  have hf : ∑ t ∈ s, (F t).1 = f := by rw [← Prod.fst_sum,hs]
  have hv : ∑ t ∈ s, (F t).2 = v := by rw [← Prod.snd_sum,hs]
  obtain ⟨t,hmt,ha⟩ : ∃ t ∈ s, Active (F t).1 := by
    by_contra! h0
    rcases ht with h|⟨j,hj,e⟩
    · apply h
      rw [← hv]
      exact Finset.sum_eq_zero fun t hmt => by
        by_contra hz
        exact h0 t hmt ((hF t).active hz)
    · apply e
      rw [← hf,Finset.sum_apply]
      exact Finset.sum_eq_zero fun t hmt => by
        by_contra hz
        exact h0 t hmt ⟨j,hj,hz⟩
  rw [← hf] at hp
  exact ⟨t,F t,hF t,each_period (fun u => (F u).1) (fun u => (hF u).hom) hp t hmt,ha⟩

theorem necessity {f : Seq} {v : ℚ} {N : ℕ} {B : ℚ} (hn : 0 < N) (hb : 1 < |B|)
    (hc : Combination f v) (hp : Period f N B) (ht : v ≠ 0 ∨ Active f) :
    ∃ i : Row, Lifts (len i) (base i) N B := by
  obtain ⟨_,_,hw,hq,ha⟩ := exists_band hc hp ht
  exact hw.classify ha hq hn hb

theorem pair_input {m : ℕ} (hm : 0 < m) (i : Row) :
    Combination (dil m (pair i)) 1 :=
  Submodule.subset_span ⟨i,m,hm,rfl⟩

theorem input {m : ℕ} (hm : 0 < m) (i : Row) :
    Combination (dil m (seq i)) 1 := by
  by_cases he : i = 5
  · subst i
    let W : Submodule ℚ Term := Submodule.span ℚ {p : Term |
      ∃ i : Row, ∃ m : ℕ, 0 < m ∧ p = (dil m (pair i), 1)}
    have h1 : (dil m (pair 1), (1:ℚ)) ∈ W := pair_input hm 1
    have h5 : (dil m (pair 5), (1:ℚ)) ∈ W := pair_input hm 5
    have e : (dil m (seq 5),(1:ℚ)) =
        (9/5 : ℚ) • (dil m (pair 1),(1:ℚ)) - (4/5 : ℚ) • (dil m (pair 5),(1:ℚ)) := by
      apply Prod.ext
      · funext j
        simp only [Prod.fst_sub,Prod.smul_fst,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,dil,pad,
          pair,ite_true,show (1:Row) ≠ 5 by decide,ite_false]
        split <;> ring
      · norm_num
    change (dil m (seq 5), (1:ℚ)) ∈ W
    rw [e]
    exact W.sub_mem (W.smul_mem _ h1) (W.smul_mem _ h5)
  · have e : pair i = seq i := by funext j; simp [pair,he]
    rw [← e]
    exact pair_input hm i

theorem sufficiency {N : ℕ} {B : ℚ} {i : Row}
    (h : Lifts (len i) (base i) N B) : Realized N B := by
  obtain ⟨k,m,hk,hm,rfl,rfl⟩ := h
  have ht := row_specs i
  refine ⟨mul_pos (mul_pos hk hm) ht.1,?_,dil m (seq i),input hm i,
    lift_period (seq_period i) hm k⟩
  rw [abs_pow]
  exact one_lt_pow₀ ht.2.1 hk.ne'

theorem paired_types {N : ℕ} {B : ℚ} :
    Realized N B ↔ ∃ i : Row, Lifts (len i) (base i) N B := by
  constructor
  · rintro ⟨hn,hb,f,hc,hp⟩
    exact necessity hn hb hc hp (.inl one_ne_zero)
  · rintro ⟨i,h⟩
    exact sufficiency h

/-- A nonzero sum of weights cannot have an identically zero sequence. -/
theorem Combination.active {f : Seq} {v : ℚ} (hc : Combination f v) (hv : v ≠ 0) :
    Active f := by
  obtain ⟨s,F,hF,_,hs⟩ := collect hc
  by_contra hn
  have hz (j : ℕ) (hj : 0 < j) : ∑ t ∈ s, (F t).1 j = 0 := by
    rw [← Finset.sum_apply,← Prod.fst_sum,hs]
    by_contra he
    exact hn ⟨j,hj,he⟩
  have he := separate s (fun t => (F t).1) (fun t => (hF t).hom) hz
  apply hv
  have h : ∑ t ∈ s, (F t).2 = v := by rw [← Prod.snd_sum,hs]
  rw [← h]
  refine Finset.sum_eq_zero ?_
  intro t ht
  by_contra hne
  obtain ⟨j,hj,ha⟩ := (hF t).active hne
  exact ha (he t ht j hj)

theorem nonzero_target {N : ℕ} {B : ℚ} (hn : 0 < N) (hb : 1 < |B|) :
    (∃ f v, Combination f v ∧ v ≠ 0 ∧ Period f N B) ↔
      ∃ i : Row, Lifts (len i) (base i) N B := by
  constructor
  · rintro ⟨f,v,hc,hv,hp⟩
    exact necessity hn hb hc hp (.inl hv)
  · intro h
    obtain ⟨_,_,f,hc,hp⟩ := paired_types.mpr h
    exact ⟨f,1,hc,one_ne_zero,hp⟩

/-- Exactly the six displayed types have no shorter paired predecessor. -/
def Primitive (N : ℕ) (B : ℚ) :=
  Realized N B ∧ ¬ ∃ L D, Realized L D ∧ L < N ∧ Lifts L D N B

theorem primitive_types {N : ℕ} {B : ℚ} :
    Primitive N B ↔ ∃ i : Row, N = len i ∧ B = base i := by
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨i,hi⟩ := paired_types.mp h
    have hr : Realized (len i) (base i) := sufficiency ((antichain i i).mpr rfl)
    have hle : N ≤ len i := by
      by_contra! hl
      exact hn ⟨_,_,hr,hl,hi⟩
    obtain ⟨k,m,hk,hm,rfl,rfl⟩ := hi
    have hp := hr.1
    have h' : k*m ≤ 1 := Nat.le_of_mul_le_mul_right (by rw [one_mul]; exact hle) hp
    have h'' := Nat.mul_le_mul_left k (show 1 ≤ m from hm)
    rw [Nat.mul_one] at h''
    exact ⟨i,by rw [show k*m = 1 by have := mul_pos hk hm; omega,one_mul],
      by rw [show k = 1 by omega,pow_one]⟩
  · rintro ⟨i,rfl,rfl⟩
    refine ⟨sufficiency ((antichain i i).mpr rfl),?_⟩
    rintro ⟨L,D,h,hl,hh⟩
    obtain ⟨j,hj⟩ := paired_types.mp h
    obtain rfl := (antichain j i).mp (Lifts.trans hj hh)
    obtain ⟨k,m,hk,hm,_,rfl⟩ := hj
    have he := Nat.mul_le_mul_right (len j) (show 1 ≤ k*m from mul_pos hk hm)
    rw [one_mul] at he
    exact (not_lt_of_ge he) hl

#print axioms necessity
#print axioms sufficiency
#print axioms paired_types
#print axioms primitive_types
#print axioms Combination.active
#print axioms nonzero_target
end BBP.Mix
