module

public import SquareTiling.FollowLow
import Lean.Elab.Tactic.Omega

/-!
# The bottom of the slot of a storage stack

On the bottom line `t` of the slot of the storage stack `C^j` in the lower branch of step `i`,
the cells of the slot leave the region. They are covered in row `t - 1` by squares that end on
`t`, and among the stacks of the lower branch only `C^j` has a line on `t`, so a single square
of `C^j` covers exactly the slot (`cbot_rect`). The neighboring slots of the markers `2` and `3`
are present in both rows and their squares cross `t`, so the slot is a block of `t`, in which
one square ends together with its stack and nothing begins (`ev_cbot`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

section

variable {P : Plan} {L : List PRect} {t : Int} {i e : Nat}

/-- The line facts of the bottom of a storage slot. -/
theorem cbot_lines (hs : LSlot P i e 7) (ht : lowerBot P i e 7 = t) :
    splitLine P i ≤ t - 1 ∧ t < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 ∧
      t = (base P i + 423) * 2126 + 57402 * (Lb P i + e) + 29 := by
  obtain ⟨hi, he, _, _⟩ := hs
  have hL1 := Lb_succ P i
  have hr3 := remAt_le P i
  have hbot : lowerBot P i e 7 = (base P i + 423) * 2126 + 57402 * (Lb P i + e) + 29 := by
    rw [lowerBot_eq]; simp only [slotBot, ite_true]
  refine ⟨?_, ?_, by rw [← ht, hbot]⟩
  · unfold splitLine; rw [← ht, hbot]; push_cast; omega
  · rw [← ht, hbot]; push_cast; omega

/-- A slot `q` of the same stored bit as a storage slot, with its bottom below that of the
storage slot, is present in the rows `t - 1` and `t`. -/
theorem cbot_neighbor (hP : Valid P) (hs : LSlot P i e 7) (ht : lowerBot P i e 7 = t) {q : Nat}
    (hq : q = 2 ∨ q = 3) {x : Int}
    (hx1 : xi P (Lb P i + e) (nPlus P i) + slotOff q ≤ x)
    (hx2 : x < xi P (Lb P i + e) (nPlus P i) + slotOff q + slotWidth q) :
    region P (x, t - 1) ∧ region P (x, t) := by
  obtain ⟨l1, l2, l3⟩ := cbot_lines hs ht
  have hs' : LSlot P i e q := ⟨hs.1, hs.2.1, by omega, by omega⟩
  have hbq : t < lowerBot P i e q := by
    rw [lowerBot_eq, l3]
    rcases hq with rfl | rfl <;> simp only [slotBot, dq] <;> push_cast <;> omega
  exact ⟨(lower_slot_iff hP hs' hx1 hx2 l1 (by omega)).mpr (by omega),
    (lower_slot_iff hP hs' hx1 hx2 (by omega) l2).mpr hbq⟩

/-- The cells of a storage slot leave the region on its bottom line. -/
theorem cbot_cells (hP : Valid P) (hs : LSlot P i e 7) (ht : lowerBot P i e 7 = t) {x : Int}
    (hx1 : xi P (Lb P i + e) (nPlus P i) + 6378 ≤ x)
    (hx2 : x < xi P (Lb P i + e) (nPlus P i) + 7058) :
    region P (x, t - 1) ∧ ¬ region P (x, t) := by
  obtain ⟨l1, l2, _⟩ := cbot_lines hs ht
  have e1 : slotOff 7 = 6378 := rfl
  have e2 : slotWidth 7 = 680 := rfl
  constructor
  · exact (lower_slot_iff hP hs (by omega) (by omega) l1 (by omega)).mpr (by omega)
  · rw [lower_slot_iff hP hs (by omega) (by omega) (by omega) l2]
    omega

/-- **The square of `C^j` in its last row covers exactly its slot.** -/
theorem cbot_rect (hP : Valid P) (T : Tiles (region P) L) (D : RowDisj L) (I : Inv P L (t - 1))
    (hs : LSlot P i e 7) (ht : lowerBot P i e 7 = t) :
    ∃ r0 ∈ L, r0.Covers (t - 1) ∧ r0.y + r0.h = t ∧ labOf P L r0 = .c (Lb P i + e) ∧
      r0.x = xi P (Lb P i + e) (nPlus P i) + 6378 ∧ r0.w = 680 ∧
      ∀ r ∈ L, r.Covers (t - 1) → r.y + r.h = t →
        (∃ x, r.x ≤ x ∧ x < r.x + r.w ∧ lowerBranch P (x, t - 1)) → r = r0 := by
  obtain ⟨l1, l2, l3⟩ := cbot_lines hs ht
  obtain ⟨s, hsdef⟩ : ∃ s, s = xi P (Lb P i + e) (nPlus P i) + 6378 := ⟨_, rfl⟩
  -- every square of a cell of the lower branch that ends on `t` belongs to `C^j`
  have only : ∀ r ∈ L, r.Covers (t - 1) → r.y + r.h = t →
      (∃ x, r.x ≤ x ∧ x < r.x + r.w ∧ lowerBranch P (x, t - 1)) →
      labOf P L r = .c (Lb P i + e) := by
    intro r hr hc he ⟨x, hx1, hx2, hx⟩
    exact lower_line_only_c hP hs ht (lab_lower' hP I hr hc hx1 hx2 hx) (line_end T I hr hc he)
  have hlb : ∀ x, s ≤ x → x < s + 680 → lowerBranch P (x, t - 1) := by
    intro x h1 h2
    exact ⟨i, e, 7, hs.1, hs.2.1, by omega, by omega, by simp only [slotOff]; omega,
      by simp only [slotOff, slotWidth, ite_true]; omega, l1, by rw [ht]; omega⟩
  have cover : ∀ x, s ≤ x → x < s + 680 → ∃ r ∈ L, r.Covers (t - 1) ∧ r.y + r.h = t ∧
      r.x ≤ x ∧ x < r.x + r.w ∧ labOf P L r = .c (Lb P i + e) := by
    intro x h1 h2
    have hc := cbot_cells hP hs ht (x := x) (by omega) (by omega)
    obtain ⟨r, hr, ⟨hx1, hx2⟩, hcov⟩ := T.rect_of_mem hc.1
    have he : r.y + r.h = t := by
      by_cases h : r.Covers t
      · exact absurd (T.cell_mem hr hx1 hx2 h) hc.2
      · unfold PRect.Covers at hcov h; omega
    exact ⟨r, hr, hcov, he, hx1, hx2, only r hr hcov he ⟨x, hx1, hx2, hlb x h1 h2⟩⟩
  obtain ⟨r0, h0, c0, e0, x01, x02, lab0⟩ := cover s (Int.le_refl _) (by omega)
  obtain ⟨r1, h1, c1, e1, x11, x12, lab1⟩ := cover (s + 679) (by omega) (by omega)
  have h01 : r1 = r0 := RankOK.eq_of_lab D h1 h0 c1 c0 (I.row.rank r1 h1 c1)
    (I.row.rank r0 h0 c0) (by rw [lab0, lab1])
  subst h01
  have hk := (I.row.rank r1 h1 c1).kind
  rw [lab1] at hk
  have hw := (T.size r1 h1).1
  rw [← hk] at hw
  simp only [Stk.kind, Kd.width] at hw
  refine ⟨r1, h1, c1, e1, lab1, by omega, hw, ?_⟩
  intro r hr hc he hx
  exact RankOK.eq_of_lab D hr h1 hc c1 (I.row.rank r hr hc) (I.row.rank r1 h1 c1)
    (by rw [only r hr hc he hx, lab1])

end

end Tiling.Sq3
