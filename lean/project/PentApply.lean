import PentBalance
import PentLift
import LogLift
import AbelFinal

namespace BBP.Pent
noncomputable section
open BBP.Abel Complex
set_option maxHeartbeats 2700000

theorem laws (L : Logs) : Identities L :=
  ⟨fun ha hc => Abel.reflect L ha hc,fun ha hc => Abel.inv L ha hc,
   fun ha hb hc hd hh => Abel.pent L ha hb hc hd hh⟩

def Row.nodes (x : Row) : List V :=
  [x.a.pt,x.b.pt,x.c.pt] ++ x.marks.map Mark.rep
def Seed.nodes (x : Seed) : List V := [x.a.rep,x.b.rep,x.a.pt,x.b.pt]
def nodes (xs : List Row) (ys : List Seed) : List V :=
  xs.flatMap Row.nodes ++ ys.flatMap Seed.nodes

def Direct (u j : ℂ) (L : Logs) (x : Row) : Prop :=
  let e := V.ev u j
  R L (e x.a.pt) + R L (e x.b.pt) - R L (e x.c.pt) -
    R L (e x.p.pt) - R L (e x.q.pt) = 0

theorem row_direct {u : ℂ} (hu : u^3=2) {L : Logs} {x : Row}
    (hx : x.check = true) (h : Available u L x.nodes) {j : ℂ}
    (hj : j = I ∨ j = -I) : Direct u j L x := by
  have hj' : j^2 = -1 := by rcases hj with rfl|rfl <;> simp
  obtain ⟨_,_,_,_,_,_,_,_,hc,hp,hq⟩ := Row.shape hu hj' hx
  simp only [Row.check,Bool.and_eq_true] at hx
  obtain ⟨⟨⟨⟨⟨⟨_,ha⟩,hb⟩,hd⟩,_⟩,_⟩,_⟩ := hx
  obtain ⟨a,b⟩ := h x.a.pt (by simp [Row.nodes]) ha j hj
  obtain ⟨c,d⟩ := h x.b.pt (by simp [Row.nodes]) hb j hj
  have e := (h x.c.pt (by simp [Row.nodes]) hd j hj).2
  rw [hc] at e
  unfold Direct
  dsimp only
  rw [hc,hp,hq]
  exact (laws L).pent a c b d e

theorem row_valid {u : ℂ} {L : Logs} {x : Row} (hx : x.check = true)
    (h : Available u L x.nodes) : x.valid u (R L) := by
  intro m hm
  simp only [Row.check,Bool.and_eq_true] at hx
  have e := List.all_eq_true.mp hx.1.1.1.1.1.1.1.1 m hm
  simp only [Mark.ok,Bool.and_eq_true] at e
  exact sym_at (laws L) (h m.rep (List.mem_append.mpr
    (.inr (List.mem_map.mpr ⟨m,hm,rfl⟩))) e.1.1.1)

theorem seed_valid {u : ℂ} {L : Logs} {x : Seed} (hx : x.check = true)
    (h : Available u L x.nodes) : x.valid u (R L) := by
  simp only [Seed.check,Mark.ok,Bool.and_eq_true] at hx
  exact ⟨sym_at (laws L) (h x.a.rep (by simp [Seed.nodes]) hx.1.1.1.1.1.1.1),
    sym_at (laws L) (h x.b.rep (by simp [Seed.nodes]) hx.1.1.1.2.1.1.1)⟩

theorem no_effect {u : ℂ} {L : Logs} {x : Row}
    (h : Direct u I L x) (k : Direct u (-I) L x) : x.effect u (R L) = 0 := by
  unfold Direct at h k
  dsimp only at h k
  unfold Row.effect twoV val
  have h' := congrArg₂ (· + ·) h k
  rw [add_zero] at h'
  have hz := congrArg (fun y => y + y) h'
  simp only [add_zero] at hz
  rw [← smul_zero x.w]
  apply congrArg (fun y : BBP.Abel.Q => x.w • y)
  simp only [two_zsmul]
  convert hz using 1
  abel

def encompasses (u : ℂ) (L : Logs) : Prop :=
  ∀ z ∈ needed u (nodes table seeds), z ≠ 0 → L.G z

/-- One logarithmic choice works simultaneously for both signs of i, all
34 pairs and all seven terms. Specialization to any such choice. -/
theorem apply_all {u : ℂ} (hu : u^3 = 2) {L : Logs} (h : encompasses u L) :
    (∀ x ∈ table, Direct u I L x ∧ Direct u (-I) L x) ∧
    (seeds.map (Seed.effect u (R L))).sum = 0 := by
  have ok := available hu _ L h
  have rows (x) (hx : x ∈ table) : Available u L x.nodes :=
    fun v hv => ok v (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨x,hx,hv⟩)))
  have seed (x) (hx : x ∈ seeds) : Available u L x.nodes :=
    fun v hv => ok v (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x,hx,hv⟩)))
  have pairs (x) (hx : x ∈ table) : Direct u I L x ∧ Direct u (-I) L x :=
    ⟨row_direct hu (List.all_eq_true.mp row_checks x hx) (rows x hx) (.inl rfl),
     row_direct hu (List.all_eq_true.mp row_checks x hx) (rows x hx) (.inr rfl)⟩
  refine ⟨pairs,?_⟩
  rw [finite_certificate hu (R L)
    (fun x h => row_valid (List.all_eq_true.mp row_checks x h) (rows x h))
    (fun x h => seed_valid (List.all_eq_true.mp seed_checks x h) (seed x h))]
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  exact no_effect (pairs x hx).1 (pairs x hx).2

theorem simultaneous {u : ℂ} (hu : u^3 = 2) :
    ∃ L : Logs, encompasses u L ∧
      (∀ x ∈ table, Direct u I L x ∧ Direct u (-I) L x) ∧
      (seeds.map (Seed.effect u (R L))).sum = 0 := by
  obtain ⟨L,h⟩ := logs_exist u hu _ (needed_mem u (nodes table seeds))
  exact ⟨L,h,apply_all hu h⟩

#print axioms row_direct
#print axioms apply_all
#print axioms simultaneous
end
end BBP.Pent
