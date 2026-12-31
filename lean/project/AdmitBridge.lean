import AdmitRows

/-!
# Arbitrary finite mixtures of the actual normalized Taylor sequences

The value at index n of a sequence in this module represents the positive
offset n+1. The target coordinate is kept when taking the rational span.
-/
noncomputable section
namespace BBP.Pairs
open BBP.Mix BBP.Transform Submodule

/-- Dilation by m inserts zeros and multiplies the old numerators by m². -/
def dilatedRaw (β δ : ℝ) (m n : ℕ) : ℝ :=
  if m ∣ n+1 then (m : ℝ)^2 * raw β δ ((n+1)/m) else 0

def generators : Set ((ℕ → ℝ) × ℚ) :=
  {p | ∃ (β δ : ℝ) (m : ℕ), Domain β δ ∧ Admissible β δ ∧ 0 < m ∧
    p = (dilatedRaw β δ m, 1)}

/-- A finite rational combination of the normalized pairs, with total
multiplier one and a signed rational shift of the resulting coefficients. -/
def PairedRealized (N : ℕ) (B : ℚ) : Prop :=
  0 < N ∧ 1 < |B| ∧ ∃ f : ℕ → ℝ, (f, (1:ℚ)) ∈ span ℚ generators ∧
    ∀ j : ℕ, f (j+N) = f j / B

/-- Ignore offset zero, which has no meaning in the one-based pack array. -/
def view : ((ℕ → ℚ) × ℚ) →ₗ[ℚ] ((ℕ → ℝ) × ℚ) where
  toFun p := (fun n => (p.1 (n+1) : ℝ), p.2)
  map_add' := by
    intro a b
    apply Prod.ext
    · funext n
      exact Rat.cast_add (a.1 (n+1)) (b.1 (n+1))
    · rfl
  map_smul' := by
    intro t p
    apply Prod.ext
    · funext n
      change ((t * p.1 (n+1) : ℚ) : ℝ) = t • (p.1 (n+1) : ℝ)
      rw [Rat.cast_mul, Rat.smul_def]
    · rfl

private theorem view_dilation (i : Row) (m : ℕ) :
    view (dil m (BBP.Mix.pair i), 1) = (dilatedRaw (beta i) (delta i) m, 1) := by
  refine Prod.ext ?_ rfl
  funext n
  change (dil m (BBP.Mix.pair i) (n+1) : ℝ) = dilatedRaw (beta i) (delta i) m n
  unfold dil pad dilatedRaw
  by_cases hd : m ∣ (n+1)
  · have hp : 0 < (n+1) / m := by
      obtain ⟨k,hk⟩ := hd
      have hmk : 0 < m * k := hk ▸ Nat.succ_pos n
      rw [hk,Nat.mul_div_cancel_left _ (Nat.pos_of_mul_pos_right hmk)]
      exact Nat.pos_of_mul_pos_left hmk
    rw [ite_eq_left hd, ite_eq_left hd, raw_pair i _ hp, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_natCast]
  · simp [hd]

theorem actual_generators :
    view '' {p : (ℕ → ℚ) × ℚ | ∃ i : Row, ∃ m : ℕ, 0 < m ∧
      p = (dil m (BBP.Mix.pair i), 1)} = generators := by
  ext p
  constructor
  · rintro ⟨_,⟨i,m,hm,rfl⟩,rfl⟩
    exact ⟨beta i,delta i,m,row_domain i,row_admissible i,hm,view_dilation i m⟩
  · rintro ⟨β,δ,m,h,a,hm,rfl⟩
    obtain ⟨i,rfl,rfl⟩ := six_iff_rows.mp (six_of_admissible h a)
    exact ⟨_,⟨i,m,hm,rfl⟩,view_dilation i m⟩

theorem in_span_iff (f : ℕ → ℝ) (v : ℚ) :
    (f,v) ∈ span ℚ generators ↔
      ∃ g : ℕ → ℚ, Combination g v ∧ ∀ n, (g (n+1) : ℝ) = f n := by
  rw [← actual_generators, ← map_span, mem_map]
  constructor
  · rintro ⟨⟨g,t⟩,hg,he⟩
    have e : t = v := congrArg Prod.snd he
    subst t
    exact ⟨g, hg, fun n => congrFun (congrArg Prod.fst he) n⟩
  · rintro ⟨g,hg,h⟩
    exact ⟨(g,v),hg,Prod.ext (funext h) rfl⟩

/-- The finite table describes exactly the allowed mixtures of genuine
admissible pairs, including all cancellations and dilations. -/
theorem paired_realized_iff (N : ℕ) (B : ℚ) : PairedRealized N B ↔ BBP.Mix.Realized N B := by
  constructor
  · rintro ⟨hn,hb,f,hf,hp⟩
    obtain ⟨g,hg,he⟩ := (in_span_iff f 1).mp hf
    refine ⟨hn,hb,g,hg,?_⟩
    intro j hj
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    apply Rat.cast_injective (α := ℝ)
    rw [Nat.succ_eq_add_one, show n+1+N = n+N+1 by omega,
      Rat.cast_div, he, he, hp]
  · rintro ⟨hn,hb,g,hg,hp⟩
    let f := fun n => (g (n+1) : ℝ)
    refine ⟨hn,hb,f,(in_span_iff _ _).mpr ⟨g,hg,fun _ => rfl⟩,?_⟩
    intro j
    unfold f
    rw [show j+N+1 = j+1+N by omega, hp (j+1) (Nat.succ_pos j), Rat.cast_div]

#print axioms actual_generators
#print axioms in_span_iff
#print axioms paired_realized_iff

end BBP.Pairs
end
