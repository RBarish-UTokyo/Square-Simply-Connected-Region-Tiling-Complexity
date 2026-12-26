module

public import SquareTiling.FollowEvB
import Lean.Elab.Tactic.Omega

/-!
# The balance at the bottom of the slot of a stack of `B`'s

On the bottom line `t` of the slot of a stack `S` of `B`'s in a lower branch, every slot left of
it has ended, so the column left of the slot is outside the region in both rows. The block of
`t` that contains the slot is a run of row `t - 1` in the lower branch; by the lemma on widths it
loses exactly one square `B`, which belongs to `S` (`ev_bbot`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- Every non-separator column lies in a block. -/
theorem block_around {P : Plan} {L : List PRect} (T : Tiles (region P) L) (_D : RowDisj L)
    {t z : Int} (hz : ¬ Sep P L t z) : ∃ a b, IsBlock P L t a b ∧ a < z ∧ z < b := by
  obtain ⟨X0, h0⟩ := exists_lower_bound L
  obtain ⟨X1, h1⟩ := exists_right_bound L
  have hreg : ∀ x y, region P (x, y) → X0 ≤ x ∧ x < X1 := by
    intro x y h
    obtain ⟨r, hr, ⟨hx1, hx2⟩, _⟩ := T.rect_of_mem h
    have := h0 r hr
    have := h1 r hr
    omega
  have hzr : X0 ≤ z ∧ z < X1 := by
    unfold Sep at hz
    by_cases h : region P (z, t - 1)
    · exact hreg z _ h
    · by_cases h' : region P (z, t)
      · exact hreg z _ h'
      · exact absurd (Or.inr ⟨h, h'⟩) hz
  have s0 : Sep P L t (X0 - 1) := Or.inr ⟨fun h => by have := hreg _ _ h; omega,
    fun h => by have := hreg _ _ h; omega⟩
  have s1 : Sep P L t X1 := Or.inr ⟨fun h => by have := hreg _ _ h; omega,
    fun h => by have := hreg _ _ h; omega⟩
  obtain ⟨a, a1, a2, a3, a4⟩ := exists_greatest (Sep P L t) (X0 - 1) (z - X0).toNat (z - 1)
    (by omega) (by omega) s0
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_least (Sep P L t) (z + 1) (X1 - z).toNat X1
    (by omega) (by omega) s1
  refine ⟨a, b, ⟨a3, b3, by omega, ?_⟩, by omega, by omega⟩
  intro x hx1 hx2 hs
  rcases Int.lt_trichotomy x z with h | h | h
  · exact a4 x hx1 (by omega) hs
  · subst h; exact hz hs
  · exact b4 x (by omega) hx2 hs

section

variable {P : Plan} {i e q : Nat} {t : Int}

/-- The line facts of the bottom of the slot of a stack of `B`'s. -/
theorem bbot_lines (hs : LSlot P i e q) (hq7 : q < 7) (ht : lowerBot P i e q = t) :
    splitLine P i ≤ t - 1 ∧ t < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
  obtain ⟨hi, he, _, h6⟩ := hs
  have hL1 := Lb_succ P i
  have hr3 := remAt_le P i
  have hbot : lowerBot P i e q = (base P i + 424) * 2126 + 57402 * (Lb P i + e) + dq q := by
    rw [lowerBot_eq]; unfold slotBot; rw [ite_eq_right (by omega)]; omega
  have hb1 := (dq_bounds q).1
  constructor
  · unfold splitLine; rw [← ht, hbot]; omega
  · rw [← ht, hbot]
    have : dq q ≤ 55188 := by
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dq]
    omega

/-- On the bottom line of the slot of a stack of `B`'s, no cell left of the slot lies in the
region, in the rows `t - 1` and `t`. -/
theorem bbot_left (hP : Valid P) (hs : LSlot P i e q) (hq7 : q < 7) (ht : lowerBot P i e q = t)
    {x y : Int} (hy : y = t - 1 ∨ y = t)
    (hx : x < xi P (Lb P i + e) (nPlus P i) + slotOff q) : ¬ region P (x, y) := by
  intro h
  obtain ⟨l1, l2⟩ := bbot_lines hs hq7 ht
  have hi := hs.1
  have r0 := lower_rows hi (y := y) (by omega) (by omega)
  have hb := slot_bounds q (by omega)
  have hxa := xi_add P (Lb P i) e (nPlus P i)
  have he := hs.2.1
  have hL1 := Lb_succ P i
  rcases zone h with ⟨hl, _⟩ | ⟨_, h1, _⟩ | ⟨hu, h1⟩
  · obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hl
    have hf := lower_facts (x := x) (y := y) hi' he' hq' h6' hx1' hx2' hy1' hy2'
    have hii : i = i' := lower_step_unique (by omega) (by omega) hy1' hf.2.2.2.2
    subst hii
    have hxa' := xi_add P (Lb P i) e' (nPlus P i)
    have hord := slot_left_bottom (e := e) (q := q) (e' := e') (q' := q') hq7 hq'
      (by unfold lbX at r0; omega)
    have hb2 : y < lowerBot P i e' q' := hy2'
    rw [lowerBot_eq] at hb2 ht
    push_cast at hb2 ht
    clear hf hy2' hy1' hx1' hx2' h
    omega
  · unfold lbX at r0; omega
  · obtain ⟨i', -, -, hi', -, -, -, -, -, -, hy2'⟩ := hu
    have hm := main_of_lower_upper hP hi' (show splitLine P i ≤ y by omega) hy2'
    have := mainL_lt_mainR hP hm.1 hm.2
    unfold lbX at r0
    omega

end

theorem eq_of_countP_le_one {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup)
    {p : α → Bool}
    (h : l.countP p ≤ 1) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (pa : p a = true)
    (pb : p b = true) : a = b := by
  apply Classical.byContradiction
  intro hne
  have h1 : (l.filter (fun x => decide (x = a))).countP p = 1 := by
    rw [List.countP_filter]
    apply Nat.le_antisymm
    · apply countP_le_one hl
      intro x hx y hy px py
      simp only [Bool.and_eq_true, decide_eq_true_eq] at px py
      rw [px.2, py.2]
    · apply List.countP_pos_iff.mpr
      exact ⟨a, ha, by simp [pa]⟩
  have h2 : 0 < (l.filter (fun x => !decide (x = a))).countP p := by
    apply List.countP_pos_iff.mpr
    exact ⟨b, List.mem_filter.mpr ⟨hb, by simp; exact fun h => hne h.symm⟩, pb⟩
  have hs : l.countP p = (l.filter (fun x => decide (x = a))).countP p +
      (l.filter (fun x => !decide (x = a))).countP p := by
    rw [List.countP_filter, List.countP_filter]
    apply countP_or_mem
    · intro x _
      by_cases hx : x = a <;> simp [hx]
    · intro x _ hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hx
      exact hx.2.2 hx.1.2
  omega

/-- Every column of the piece of a stored bit in a lower branch lies in one of its slots. -/
theorem lb_slot_of {P : Plan} {i : Nat} (hi : i < P.length) {e : Nat} (he : e < remAt P i)
    {x : Int} (h1 : lbX P i + 15562 * e ≤ x) (h2 : x < lbX P i + 15562 * e + 13436) :
    ∃ q', LSlot P i e q' ∧ xi P (Lb P i + e) (nPlus P i) + slotOff q' ≤ x ∧
      x < xi P (Lb P i + e) (nPlus P i) + slotOff q' + slotWidth q' := by
  obtain ⟨o, ho, ho1, ho2⟩ : ∃ o : Int, x = lbX P i + 15562 * e + o ∧ 0 ≤ o ∧ o < 13436 :=
    ⟨x - lbX P i - 15562 * e, by omega, by omega, by omega⟩
  obtain ⟨s1, s2, s3, s4⟩ := slotOf_spec o ho1 (by omega)
  have hxa := xi_add P (Lb P i) e (nPlus P i)
  refine ⟨slotOf o, ⟨hi, he, s1, s4 ho2⟩, ?_, ?_⟩
  · unfold lbX at ho; omega
  · unfold lbX at ho; omega

end Tiling.Sq3
