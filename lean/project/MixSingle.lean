import MixPeriod

/-! ## Proportional shifts of individual periodic blocks -/
namespace BBP.Mix
open BBP.Transform

theorem Period.rem {f : Seq} {N L : ℕ} {B D : ℚ} (h : Period f N B)
    (hp : Period f L D) (hd : D ≠ 0) :
    Period f (N % L) (B / D^(N/L)) := by
  intro j hj
  have he := hp.iterate (N/L) (j+N%L) (by omega)
  rw [Nat.add_assoc, Nat.mul_comm (N/L), Nat.mod_add_div, h _ hj] at he
  have he' := (eq_div_iff (pow_ne_zero _ hd)).mp he
  rw [← he',div_div_eq_mul_div]
  ring

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- All incorrect residues have a witness at offset 2 or 3. -/
private theorem check_short : ∀ (i : Row) (r : Fin 24), 0 < r.val → r.val < len i →
    seq i (2+r.val) * seq i 1 ≠ seq i (1+r.val) * seq i 2 ∨
    seq i (3+r.val) * seq i 1 ≠ seq i (1+r.val) * seq i 3 := by
  decide +kernel

theorem seq_active (i : Row) : Active (seq i) := ⟨1, by decide, (row_specs i).2.2⟩

theorem single_lift {N : ℕ} {B : ℚ} (i : Row) (hn : 0 < N)
    (h : Period (seq i) N B) : Lifts (len i) (base i) N B := by
  have hL := (row_specs i).1
  have hu := h.rem (seq_period i) (not_zero (row_specs i).2.1)
  have h0 : N % len i = 0 := by
    by_contra h1
    have ht : ∀ i, len i ≤ 24 := by decide +kernel
    have hlt := Nat.mod_lt N hL
    have hlt' := ht i
    have test (j : ℕ) (hj : 0 < j) :
        seq i (j+N%len i) * seq i 1 = seq i (1+N%len i) * seq i j := by
      rw [hu j hj, hu 1 (by decide)]
      ring
    have hw := check_short i ⟨N%len i,by omega⟩ (by change 0 < N%len i; omega) hlt
    exact hw.elim (fun e => e (test 2 (by decide))) (fun e => e (test 3 (by decide)))
  have eq := Nat.mod_add_div N (len i)
  rw [h0, zero_add, Nat.mul_comm] at eq
  have ha := (seq_period i).iterate (N/len i)
  rw [eq] at ha
  have hk : 0 < N/len i := Nat.pos_of_mul_pos_right (show 0 < N/len i * len i by rw [eq]; exact hn)
  exact ⟨N/len i,1, hk,
    by decide, Period.unique (seq_active i) h ha, by rw [mul_one,eq]⟩

theorem single_padded {m N : ℕ} {B : ℚ} (i : Row) (hm : 0 < m)
    (hn : 0 < N) (hb : 1 < |B|)
    (h : Period (dil m (seq i)) N B) : Lifts (len i) (base i) N B := by
  obtain ⟨k,hk,rfl,hp⟩ := h.remove hm hn (not_zero hb) (seq_active i)
  exact transfer (single_lift i hk hp) hm

private theorem compare_base : ∀ i j : Row, ∀ k : Fin 4,
    (base i)^(k.val+1) = base j → i = j := by decide +kernel

theorem antichain (i j : Row) :
    Lifts (len i) (base i) (len j) (base j) ↔ i = j := by
  constructor
  · rintro ⟨k,m,hk,hm,hb,hl⟩
    have ht : ∀ i, 6 ≤ len i ∧ len i ≤ 24 := by decide +kernel
    have hi := (ht i).1
    have hj := (ht j).2
    have e := Nat.mul_le_mul_left (k*m) hi
    have em := Nat.mul_le_mul_left k (show 1 ≤ m from hm)
    rw [Nat.mul_one] at em
    have hh := compare_base i j ⟨k-1, by omega⟩
    apply hh
    simpa only [Nat.sub_add_cancel hk] using hb.symm
  · rintro rfl
    exact ⟨1,1,by decide,by decide,by simp,by simp⟩

#print axioms single_padded
#print axioms antichain
end BBP.Mix
