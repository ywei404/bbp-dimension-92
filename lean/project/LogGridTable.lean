import BBP1415

/-! # Equality in the local rank estimates

The exact dimensions of the four families force every estimate in the
finite sum over heights to be sharp. Replacing a single certified kernel
bound by its true dimension therefore recovers the full kernel, including
for a sector whose value space vanishes.
-/
noncomputable section
namespace BBP.LogGrid
open Module Polynomial BBP.Prime13 BBP.Prime13.Small.Orbit
open BBP.Upper BBP.Upper.Sheets BBP.Upper.Mod BBP.Upper.Endpoint
open BBP.Upper.QReduction BBP.Upper.QReduction.Projections
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

def Z (U h : ℕ) : ℕ :=
  if U = 2 then
    if h = 1 then 7 else if h = 2 ∨ h = 3 then 2 else if h = 5 then 1 else 0
  else if h = 1 then (if U = 3 then 2 else 1) else 0

def supports (U V : ℕ) : List Grid :=
  if U = 2 then support21 else if U = 3 then
    (if V = 1 then support31 else support32) else support43

def Sharp (U V : ℕ) (g : Grid) : Prop :=
  ∃ (ρ : ℝ) (ζ : ℂ) (Q : ℚ[X]), IsPrimitiveRoot ζ (2*g.E*g.h) ∧
    ((ρ:ℂ)⁻¹)^(2*g.h) = (((U:ℚ)/V:ℚ):ℂ) ∧
    X^(2*g.E) - C (((U:ℚ)/V)^g.E) = G g.support * Q ∧
    finrank ℚ (model g.E g.h g.D ρ ζ Q).ker = Z U g.h

variable {U V : ℕ}

private theorem tighten (hc : 1 < (U:ℚ)/V) (ls : List Row)
    (hs : ∀ a ∈ ls, Row.valid U V a) {a : Row} (ha : a ∈ ls) {m : ℕ}
    (hm : Estimate (plane U V a) m) :
    ∃ k, Estimate (collection U V ls) k ∧ k + a.score = total ls + m := by
  induction ls with
  | nil => simp at ha
  | cons b bs ih =>
    have htail := fun (x : Row) (hx : x ∈ bs) => hs x (List.mem_cons_of_mem b hx)
    rw [collection,show total (b::bs) = b.score + total bs by rfl]
    rcases List.mem_cons.mp ha with hb|hb
    · subst b
      exact ⟨_,hm.join (collection_bound hc bs htail),by omega⟩
    obtain ⟨k,hk,he⟩ := ih htail hb
    exact ⟨_,(row_estimate hc (hs b (List.mem_cons_self ..))).join hk,by omega⟩

private theorem saturation {ls : List Row} (ht : LocalTests U V ls)
    (hv : 0 < V) (hu : V < U) (hc : U.Coprime V) (hp : PrimitiveRadix ((U:ℚ)/V))
    (hw : finrank ℚ (BBP.Dimension.family ((U:ℚ)/V)) = total ls)
    {a : Row} (ha : a ∈ ls) {m : ℕ} (hm : Estimate (plane U V a) m) :
    a.score ≤ m := by
  obtain ⟨k,hk,he⟩ := tighten hp.1 ls ht.2 ha hm
  have cover : BBP.Dimension.family ((U:ℚ)/V) ≤ collection U V ls := by
    refine by_slices hv hu hc hp _ ?_
    intro s
    obtain ⟨b,hb,he⟩ := ht.1 s
    apply plane_in ls hb
    unfold plane
    rw [← he]
    apply Finset.le_sup (f := sector U V s.h) (sector_index s)
    exact Submodule.subset_span (show ∃ a : Slice U V, a.h = s.h ∧
      a.r % a.h = s.r % s.h ∧ a.y = s.y from ⟨s,rfl,rfl,rfl⟩)
  have := (hk.mono cover).2
  omega

private theorem score_formula (a : Row) : a.score = a.h.totient * a.net := by
  unfold Row.score
  split
  next h0 => simp [h0]
  next => rfl

private theorem exact_kernel {a : Row} {L : (Fin a.D → ℚ) →ₗ[ℚ] ℂ}
    {A : Matrix (Fin a.r) (Fin a.D) (ZMod a.q)} [Fact a.q.Prime]
    (hc : 1 < (U:ℚ)/V) (hh : 0 < a.h) (hr : a.r ≤ A.rank)
    (hl : a.z ≤ finrank ℚ L.ker) (hm : Congruences a L A)
    (hvalid : Row.valid U V {a with z := finrank ℚ L.ker})
    (hs : ∀ {m : ℕ}, Estimate (plane U V a) m → a.score ≤ m) :
    finrank ℚ L.ker = a.z := by
  have hk : L.ker ≤ piAlg.comap L := by
    intro x hx
    change L x ∈ piAlg
    rw [LinearMap.mem_ker.mp hx]
    exact piAlg.zero_mem
  have hb := value_bound _ L hk le_rfl A hr hm
  have h := hs (row_estimate (a := {a with z := finrank ℚ L.ker}) hc hvalid)
  rw [score_formula,score_formula] at h
  have ht : 0 < a.h.totient := Nat.totient_pos.mpr hh
  have he := Nat.le_of_mul_le_mul_left h ht
  change a.D - (a.r + a.z) ≤ a.D - (a.r + finrank ℚ L.ker) at he
  omega

private theorem sharp_table {U V want : ℕ} {b : List Cert} {gr : List Grid}
    (hl : Small.Listed U V) (ht : test U V b gr want = true)
    (hc : ∀ c ∈ b, c.check = true)
    (hi : ∀ g ∈ gr, Eligible U V g)
    (hd : ∀ g ∈ gr, ∀ {Q : ℚ[X]},
      X^(2*g.E) - C (((U:ℚ)/V)^g.E) = G g.support * Q →
      (G g.support).natDegree = g.D ∧ Q.natDegree + g.D = 2*g.E)
    (hq : Equations U V b gr) (hz : Deduction U V b gr) 
    (hw : finrank ℚ (BBP.Dimension.family ((U:ℚ)/V)) = want) :
    ∀ g ∈ gr, Sharp U V g := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨hk,hb,period,noneLeft,score⟩ := ht
  have ha : ResidualExcluded U V (b.map row) := by
    intro p hp
    rw [noneLeft] at hp
    exact (List.not_mem_nil hp).elim
  have hs : 0 < V ∧ V < U ∧ U.Coprime V ∧ PrimitiveRadix ((U:ℚ)/V) := by
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      exact ⟨by decide,by decide,by decide,small_primitive (by norm_num) (by norm_num)⟩
  have ht : LocalTests U V (b.map row) := by
    refine ⟨heights_of_excluded hl ha,?_⟩
    intro a hmem
    obtain ⟨c,hm,rfl⟩ := List.mem_map.mp hmem
    have hkey : label c ∈ gr.map (slot U V) := by
      rw [← hk]
      exact List.mem_map.mpr ⟨c,hm,rfl⟩
    obtain ⟨hU,hV,S,hS⟩ := matched hkey
    have h0 := List.all_eq_true.mp hb c hm
    rw [basic,decide_eq_true_eq] at h0
    have hprime : Nat.Prime c.q := by
      rcases h0.2.2.1 with e|e <;> rw [e] <;> norm_num
    let inst : Fact (Nat.Prime c.q) := ⟨hprime⟩
    obtain ⟨Q,eq,rep⟩ := hi _ hS
    obtain ⟨⟨J,hJ⟩,ρ,ζ,hζ,hρ,hA⟩ :=
      hq c hm hU hV inst S hS Q eq (hd _ hS eq).2
    exact ⟨h0.1,h0.2.1,hprime,period_of_mem hl period (row c) (List.mem_map.mpr ⟨c,hm,rfl⟩),
      ρ,ζ,model c.E c.h c.D ρ ζ Q,c.projected (reduction c.q (normalizedQ S Q)),
      hζ,hρ,rep ρ ζ hζ hρ,hz c hm hU hV S hS Q eq ρ ζ hζ hρ,
      c.rank_le (hc c hm) _ J hJ,hA⟩
  rw [← score] at hw
  rintro ⟨h,E,D,S⟩ hg
  have hkey : slot U V ⟨h,E,D,S⟩ ∈ b.map label := by
    rw [hk]
    exact List.mem_map.mpr ⟨_,hg,rfl⟩
  obtain ⟨c,hm,he⟩ := List.mem_map.mp hkey
  simp only [BBP.Upper.Sheets.slot,BBP.Upper.Sheets.label,Prod.mk.injEq] at he
  obtain ⟨hU,hV,hh,hE,hD⟩ := he
  subst h
  subst E
  subst D
  have h0 := List.all_eq_true.mp hb c hm
  rw [basic,decide_eq_true_eq] at h0
  have hprime : Nat.Prime c.q := by
    rcases h0.2.2.1 with e|e <;> rw [e] <;> norm_num
  let inst : Fact (Nat.Prime c.q) := ⟨hprime⟩
  obtain ⟨Q,eq,rep⟩ := hi _ hg
  obtain ⟨⟨J,hJ⟩,ρ,ζ,hζ,hρ,hA⟩ :=
    hq c hm hU hV inst S hg Q eq (hd _ hg eq).2

  have hlo := hz c hm hU hV S hg Q eq ρ ζ hζ hρ
  have hrank := c.rank_le (hc c hm) _ J hJ
  have hmem : row c ∈ b.map row := List.mem_map.mpr ⟨c,hm,rfl⟩
  refine ⟨ρ,ζ,Q,hζ,hρ,eq,?_⟩
  change finrank ℚ (model c.E c.h c.D ρ ζ Q).ker = Z U c.h
  rw [← hU]
  letI : Fact (row c).q.Prime := ⟨hprime⟩
  exact exact_kernel (a := row c) (L := model c.E c.h c.D ρ ζ Q)
    (A := c.projected (reduction c.q (normalizedQ S Q))) hs.2.2.2.1 h0.1 hrank hlo hA
    ⟨h0.1,h0.2.1,hprime,period_of_mem hl period (row c) hmem,
     ρ,ζ,model c.E c.h c.D ρ ζ Q,c.projected (reduction c.q (normalizedQ S Q)),hζ,hρ,rep ρ ζ hζ hρ,le_rfl,hrank,hA⟩
    (fun h => saturation ht hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 hw hmem h)

theorem sharp (hl : Small.Listed U V) :
    ∀ g ∈ supports U V, Sharp U V g := by
  obtain ⟨e2,e3,e32,e43⟩ := BBP.Dimension.four_exact
  rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact sharp_table (Or.inl ⟨rfl,rfl⟩) test21 checks21 image21 degree21
      (equations21 matches21) (deduction21 all_high_zeros) (by rw [show (↑(2:ℕ):ℚ)/↑(1:ℕ) = 2 by norm_num];exact e2)
  · exact sharp_table (Or.inr (Or.inl ⟨rfl,rfl⟩)) test31 checks31 image31 degree31
      (equations31 matches31) deduction31 (by rw [show (↑(3:ℕ):ℚ)/↑(1:ℕ) = 3 by norm_num];exact e3)
  · exact sharp_table (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) test32 checks32 image32 degree32
      (equations32 matches32) deduction32 e32
  · exact sharp_table (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))) test43 checks43 image43 degree43
      (equations43 matches43) deduction43 e43

#print axioms sharp
end BBP.LogGrid
end
