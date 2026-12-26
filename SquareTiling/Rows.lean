module

public import SquareTiling.Pos
import Lean.Elab.Tactic.Omega

/-!
# The rows of the main part

A stored bit `j` belongs to the main part from the join line of the step that creates it to
the row above the split line of the step that removes it, and a signal from its entry line to
the row above its exit line. This file also computes the first and the last lines of the
markers and of the storage stacks, and shows that they lie above the join line and below the
split line of the corresponding steps.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Bits in the main part -/

theorem joinLine_pairwise (P : Plan) :
    (List.range P.length).Pairwise (fun a b => joinLine P a < joinLine P b) :=
  List.pairwise_lt_range.imp (fun h => joinLine_lt P h)

theorem splitLine_pairwise (P : Plan) :
    (List.range P.length).Pairwise (fun a b => splitLine P a < splitLine P b) :=
  List.pairwise_lt_range.imp (fun h => splitLine_lt P h)

/-- The main part of row `y` contains stored bits beyond `j` exactly from the join line of the
step that creates `j` on. -/
theorem lt_Rrow_iff (P : Plan) {j : Nat} (hj : j < nBits P) (y : Int) :
    j < Rrow P y ↔ joinLine P (creator P j) ≤ y := by
  obtain ⟨h1, h2, h3⟩ := creator_spec P hj
  have hs := countP_sorted (joinLine P) y (List.range P.length) (joinLine_pairwise P)
    (creator P j) (creator P j) (List.getElem?_range h1)
  unfold Rrow
  constructor
  · intro h
    apply hs.mp
    rcases Nat.lt_or_ge (creator P j)
      ((List.range P.length).countP fun a => decide (joinLine P a ≤ y)) with h' | h'
    · exact h'
    · have := Rb_mono P h'
      omega
  · intro h
    have := Rb_mono P (show creator P j + 1 ≤ _ from hs.mpr h)
    omega

/-- The main part of row `y` contains stored bits up to `j` exactly above the split line of
the step that removes `j`. -/
theorem Lrow_le_iff (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nBits P) (y : Int) :
    Lrow P y ≤ j ↔ y < splitLine P (remover P j) := by
  obtain ⟨h1, h2, h3⟩ := remover_spec P hP hj
  have hs := countP_sorted (splitLine P) y (List.range P.length) (splitLine_pairwise P)
    (remover P j) (remover P j) (List.getElem?_range h1)
  unfold Lrow
  constructor
  · intro h
    rcases Int.lt_or_le y (splitLine P (remover P j)) with h' | h'
    · exact h'
    · have := Lb_mono P (show remover P j + 1 ≤ _ from hs.mpr h')
      omega
  · intro h
    rcases Nat.lt_or_ge (remover P j)
      ((List.range P.length).countP fun a => decide (splitLine P a ≤ y)) with h' | h'
    · have := hs.mp h'
      omega
    · have := Lb_mono P h'
      omega

/-- A stored bit is in the main part of row `y` exactly between the join line of its creator
and the split line of its remover. -/
theorem bit_main_iff (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nBits P) (y : Int) :
    (Lrow P y ≤ j ∧ j < Rrow P y) ↔
      (joinLine P (creator P j) ≤ y ∧ y < splitLine P (remover P j)) := by
  rw [lt_Rrow_iff P hj, Lrow_le_iff P hP hj]
  exact And.comm

theorem marker_div (j q : Nat) (hq : q ≤ 5) : (7 * j + q) / 7 = j ∧ (7 * j + q) % 7 = q := by
  omega

theorem isMain_marker_iff (P : Plan) (hP : Valid P) {j q : Nat} (hj : j < nBits P) (hq : q ≤ 5)
    (y : Int) : IsMain P y (.b (7 * j + q)) ↔
      (joinLine P (creator P j) ≤ y ∧ y < splitLine P (remover P j)) := by
  obtain ⟨h1, h2⟩ := marker_div j q hq
  simp only [IsMain]
  rw [h1, h2, ite_eq_right (by omega), Nat.add_zero]
  exact bit_main_iff P hP hj y

theorem isMain_storage_iff (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nBits P) (y : Int) :
    IsMain P y (.c j) ↔ (joinLine P (creator P j) ≤ y ∧ y < splitLine P (remover P j)) :=
  bit_main_iff P hP hj y

/-! ## Signals -/

theorem sigAt_get (P : Plan) {k : Nat} (hk : k < nSigs P) :
    (signals P)[k]? = some (sigAt P k) := by
  unfold sigAt
  rw [List.getElem?_eq_getElem hk]
  rfl

theorem sigAt_mem (P : Plan) {k : Nat} (hk : k < nSigs P) : sigAt P k ∈ signals P :=
  List.mem_iff_getElem?.mpr ⟨k, sigAt_get P hk⟩

theorem isMain_signal_iff (P : Plan) {k : Nat} (hk : k < nSigs P) (y : Int) :
    IsMain P y (.a k) ↔ ((sigAt P k).entry ≤ y ∧ y < (sigAt P k).exit) :=
  present_iff P y (sigAt_get P hk)

theorem present_signal_iff (P : Plan) {k : Nat} (hk : k < nSigs P) (y : Int) :
    Present P (.a k) y ↔ ((sigAt P k).entry ≤ y ∧ y < (sigAt P k).exit) := by
  unfold Present first last Stk.Valid
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨hk, h1, h2⟩

/-! ## Lines of markers and storage stacks -/

theorem ce_add (P : Plan) {j : Nat} (hj : j < nBits P) : Rb P (creator P j) + ce P j = j := by
  have := (creator_spec P hj).2.1
  unfold ce; omega

theorem re_add (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    Lb P (remover P j) + re P j = j := by
  have := (remover_spec P hP hj).2.1
  unfold re; omega

theorem first_marker (P : Plan) {j q : Nat} (hj : j < nBits P) (hq : q ≤ 5) :
    first P (.b (7 * j + q)) = (base P (creator P j) + 20) * 2126 + 57402 * j + dq q := by
  obtain ⟨h1, h2⟩ := marker_div j q hq
  have := ce_add P hj
  simp only [first, firstB, h1, h2]
  rw [ite_eq_right (by omega)]
  unfold upperTop slotTop
  rw [ite_eq_right (by omega)]
  push_cast
  omega

theorem last_marker (P : Plan) (hP : Valid P) {j q : Nat} (hj : j < nBits P) (hq : q ≤ 5) :
    last P (.b (7 * j + q)) = (base P (remover P j) + 424) * 2126 + 57402 * j + dq q := by
  obtain ⟨h1, h2⟩ := marker_div j q hq
  have := re_add P hP hj
  simp only [last, lastB, h1, h2]
  rw [ite_eq_right (by omega)]
  unfold lowerBot slotBot
  rw [ite_eq_right (by omega)]
  push_cast
  omega

theorem first_storage (P : Plan) {j : Nat} (hj : j < nBits P) :
    first P (.c j) = (base P (creator P j) + 20) * 2126 + 57402 * j + 57467 := by
  have := ce_add P hj
  simp only [first]
  unfold upperTop slotTop
  rw [ite_eq_left rfl]
  push_cast
  omega

theorem last_storage (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    last P (.c j) = (base P (remover P j) + 423) * 2126 + 57402 * j + 29 := by
  have := re_add P hP hj
  simp only [last]
  unfold lowerBot slotBot
  rw [ite_eq_left rfl]
  push_cast
  omega

theorem phase_marker (P : Plan) {j q : Nat} (hq : q ≤ 5) :
    phase P (.b (7 * j + q)) = 57402 * j + dq q := by
  obtain ⟨h1, h2⟩ := marker_div j q hq
  simp only [phase, h1, h2]

/-- The stored bits created by a step lie close to the first of them. -/
theorem creator_near (P : Plan) {j : Nat} (hj : j < nBits P) :
    Rb P (creator P j) ≤ j ∧ j ≤ Rb P (creator P j) + 1 := by
  obtain ⟨_, h2, h3⟩ := creator_spec P hj
  have := creAt_le P (creator P j)
  rw [Rb_succ] at h3
  omega

/-- The stored bits removed by a step lie close to the last of them. -/
theorem remover_near (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    j < Lb P (remover P j + 1) ∧ Lb P (remover P j + 1) ≤ j + 3 := by
  obtain ⟨_, h2, h3⟩ := remover_spec P hP hj
  have := remAt_le P (remover P j)
  rw [Lb_succ] at h3 ⊢
  omega

/-- A marker begins above the join line of the step that creates its stored bit. -/
theorem first_marker_lt (P : Plan) {j q : Nat} (hj : j < nBits P) (hq : q ≤ 5) :
    first P (.b (7 * j + q)) < joinLine P (creator P j) := by
  rw [first_marker P hj hq]
  have := creator_near P hj
  have := (dq_bounds q).2
  unfold joinLine
  omega

/-- A marker ends below the split line of the step that removes its stored bit. -/
theorem split_lt_last_marker (P : Plan) (hP : Valid P) {j q : Nat} (hj : j < nBits P)
    (hq : q ≤ 5) : splitLine P (remover P j) < last P (.b (7 * j + q)) := by
  rw [last_marker P hP hj hq]
  have := remover_near P hP hj
  have := (dq_bounds q).1
  unfold splitLine
  omega

theorem first_storage_lt (P : Plan) {j : Nat} (hj : j < nBits P) :
    first P (.c j) < joinLine P (creator P j) := by
  rw [first_storage P hj]
  have := creator_near P hj
  unfold joinLine
  omega

theorem split_lt_last_storage (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    splitLine P (remover P j) < last P (.c j) := by
  rw [last_storage P hP hj]
  have := remover_near P hP hj
  unfold splitLine
  omega

/-- A marker of a stored bit in the main part is present. -/
theorem present_marker (P : Plan) (hP : Valid P) {j q : Nat} (hj : j < nBits P) (hq : q ≤ 5)
    {y : Int} (h : IsMain P y (.b (7 * j + q))) : Present P (.b (7 * j + q)) y := by
  rw [isMain_marker_iff P hP hj hq] at h
  have h1 := first_marker_lt P hj hq
  have h2 := split_lt_last_marker P hP hj hq
  exact ⟨by unfold Stk.Valid; omega, by omega, by omega⟩

theorem present_storage (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nBits P) {y : Int}
    (h : IsMain P y (.c j)) : Present P (.c j) y := by
  rw [isMain_storage_iff P hP hj] at h
  have h1 := first_storage_lt P hj
  have h2 := split_lt_last_storage P hP hj
  exact ⟨by unfold Stk.Valid; omega, by omega, by omega⟩

/-- No marker of a new stored bit ends on the join line of the step that creates it. -/
theorem marker_not_join (P : Plan) {j q : Nat} (hj : j < nBits P) (hq : q ≤ 5) :
    (joinLine P (creator P j) - phase P (.b (7 * j + q))) % ((Stk.b (7 * j + q)).kind.height : Int)
      ≠ 0 := by
  rw [phase_marker P hq]
  have := creator_near P hj
  simp only [Stk.kind, Kd.height]
  unfold joinLine
  intro h0
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
  clear h0
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dq] at hk <;> omega

/-- No marker of a removed stored bit ends on the split line of the step that removes it. -/
theorem marker_not_split (P : Plan) (hP : Valid P) {j q : Nat} (hj : j < nBits P) (hq : q ≤ 5) :
    (splitLine P (remover P j) - phase P (.b (7 * j + q))) %
      ((Stk.b (7 * j + q)).kind.height : Int) ≠ 0 := by
  rw [phase_marker P hq]
  have := remover_near P hP hj
  simp only [Stk.kind, Kd.height]
  unfold splitLine
  intro h0
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
  clear h0
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dq] at hk <;> omega

end Tiling.Sq3
