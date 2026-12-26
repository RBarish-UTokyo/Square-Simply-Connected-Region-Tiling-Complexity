module

public import SquareTiling.ShapeLines
import Lean.Elab.Tactic.Omega

/-!
# The shape of the region of a plan: the cells of the branches

A cell of the upper branch of step `i` lies in the rows from the highest top line of the branch
to the row above the join line, and in the columns of the stored bits that the step creates; on
the join line these columns belong to the main interval. A cell of the lower branch of step `i`
lies in the rows from the split line to the row above the lowest bottom line, and in the
columns of the stored bits that the step removes, which contain the pieces of the branch and
the empty columns between them; in the row above the split line these columns belong to the
main interval. Upper branches lie to the right of the main interval and lower
branches to its left, at a distance of at least `2099` columns.

The file also bounds the region: it lies strictly inside the square `[0, boxN P]²`, and all
its cells have positive coordinates.
-/

@[expose] public section

namespace Tiling.Sq3.Shape

open Tiling

/-! ## Slots -/

theorem slot_facts (q : Nat) (hq : q < 8) :
    0 ≤ slotOff q ∧ (q ≠ 6 → slotOff q + slotWidth q ≤ 13436) ∧
      (q = 6 → slotOff q = 13436 ∧ slotWidth q = 2126) ∧ 0 < slotWidth q ∧
      0 ≤ slotTop q ∧ (q ≠ 6 → slotBot q ≤ 57314) ∧ (q = 6 → slotBot q = 59474) := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## The cells of the branches -/

/-- A cell of an upper branch lies in the rows of the branch of some step that creates stored
bits, and in the columns of these stored bits. -/
theorem upper_cell {P : Plan} {c : Cell} (h : upperBranch P c) :
    ∃ i, i < P.length ∧ 1 ≤ creAt P i ∧ topLine P i ≤ c.2 ∧ c.2 < joinLine P i ∧
      uLeft P i ≤ c.1 ∧ c.1 < uRight P i := by
  obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  have hs := slot_facts q hq
  refine ⟨i, hi, by omega, ?_, hy2, ?_, ?_⟩
  · unfold upperTop at hy1
    unfold topLine
    omega
  · unfold uLeft
    unfold xi at hx1 ⊢
    omega
  · unfold uRight
    unfold xi at hx2 ⊢
    rw [Rb_succ]
    by_cases hq6 : q = 6
    · have := h6 hq6
      have := hs.2.2.1 hq6
      omega
    · have := hs.2.1 hq6
      omega

/-- A cell of a lower branch lies in the rows of the branch of some step that removes stored
bits, and in the columns of these stored bits. -/
theorem lower_cell {P : Plan} {c : Cell} (h : lowerBranch P c) :
    ∃ i, i < P.length ∧ 1 ≤ remAt P i ∧ splitLine P i ≤ c.2 ∧ c.2 < botLine P i ∧
      lLeft P i ≤ c.1 ∧ c.1 < lRight P i := by
  obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  have hs := slot_facts q hq
  refine ⟨i, hi, by omega, hy1, ?_, ?_, ?_⟩
  · unfold lowerBot at hy2
    unfold botLine
    rw [Lb_succ]
    have := hs.2.2.2.2.2.1 h6
    omega
  · unfold lLeft
    unfold xi at hx1 ⊢
    omega
  · unfold lRight
    unfold xi at hx2 ⊢
    rw [Lb_succ]
    have := hs.2.1 h6
    omega

/-- A cell of an upper branch stays in the branch in the rows below it, up to the join line. -/
theorem upper_mono {P : Plan} {x y y' : Int} (h : upperBranch P (x, y')) (hy : y' ≤ y)
    (hc : joinCount P y' = joinCount P y) : upperBranch P (x, y) := by
  obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  have ht : topLine P i ≤ y' := by
    have := (slot_facts q hq).2.2.2.2.1
    unfold upperTop at hy1
    unfold topLine
    dsimp only at hy1
    omega
  have hj := joinCount_of_upper hi (show topLine P i - 1 ≤ y' by omega) hy2
  have hy2' : y < joinLine P i := by
    apply Int.lt_of_not_ge
    intro hge
    have := (lt_joinCount_iff P y hi).mpr hge
    omega
  exact ⟨i, e, q, hi, he, hq, h6, hx1, hx2, by dsimp only at hy1 ⊢; omega, hy2'⟩

/-- A cell of a lower branch stays in the branch in the rows above it, up to the split line. -/
theorem lower_mono {P : Plan} {x y y' : Int} (h : lowerBranch P (x, y')) (hy : y ≤ y')
    (hc : splitCount P y = splitCount P y') : lowerBranch P (x, y) := by
  obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  dsimp only at hx1 hx2 hy1 hy2
  have hb : y' ≤ botLine P i := by
    unfold lowerBot at hy2
    unfold botLine
    rw [Lb_succ]
    have := (slot_facts q hq).2.2.2.2.2.1 h6
    omega
  have hs := splitCount_of_lower hi hy1 hb
  have hy1' : splitLine P i ≤ y := by
    apply Int.le_of_not_gt
    intro hlt
    have := (lt_splitCount_iff P y hi).mp (by omega)
    omega
  exact ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1', by dsimp only at hy2 ⊢; omega⟩

/-- The step of an upper branch cell is the number of join lines above its row. -/
theorem upper_row {P : Plan} {x y : Int} (h : upperBranch P (x, y)) :
    joinCount P y < P.length ∧ topLine P (joinCount P y) ≤ y ∧ y < joinLine P (joinCount P y) ∧
      uLeft P (joinCount P y) ≤ x ∧ x < uRight P (joinCount P y) := by
  obtain ⟨i, hi, _, h1, h2, h3, h4⟩ := upper_cell h
  have := joinCount_of_upper hi (show topLine P i - 1 ≤ y by dsimp only at h1; omega) h2
  rw [this]
  exact ⟨hi, h1, h2, h3, h4⟩

/-- The step of a lower branch cell is one less than the number of split lines above its
row. -/
theorem lower_row {P : Plan} {x y : Int} (h : lowerBranch P (x, y)) :
    1 ≤ splitCount P y ∧ splitCount P y - 1 < P.length ∧
      splitLine P (splitCount P y - 1) ≤ y ∧ y < botLine P (splitCount P y - 1) ∧
      lLeft P (splitCount P y - 1) ≤ x ∧ x < lRight P (splitCount P y - 1) := by
  obtain ⟨i, hi, _, h1, h2, h3, h4⟩ := lower_cell h
  have := splitCount_of_lower hi h1 (Int.le_of_lt h2)
  rw [this]
  exact ⟨by omega, by simpa using hi, h1, h2, h3, h4⟩

/-! ## Lines of valid plans -/

/-- The discard removes the last bit: the bits removed by all steps are the bits created
before the discard. -/
theorem Lb_last_succ {P : Plan} (hP : Valid P) :
    Lb P (P.length - 1 + 1) = Rb P (P.length - 1) := by
  have h := hP.Lb_last
  have h2 := hP.remAt_last
  rw [Lb_succ, h2]
  omega

theorem joinLine_lt_splitLast {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) :
    joinLine P i < splitLine P (P.length - 1) := by
  have h1 := joinLine_le P (show i ≤ P.length - 1 by omega)
  have h2 := Lb_last_succ hP
  have : joinLine P (P.length - 1) < splitLine P (P.length - 1) := by
    unfold joinLine splitLine
    rw [h2]
    omega
  omega

theorem splitLine_le_last (P : Plan) {i : Nat} (hi : i < P.length) :
    splitLine P i ≤ splitLine P (P.length - 1) :=
  splitLine_le P (by omega)

/-! ## The branches are attached to the main part -/

/-- On the join line of step `i`, the columns of the upper branch belong to the main
interval. -/
theorem main_at_join {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {x : Int}
    (h1 : uLeft P i ≤ x) (h2 : x < uRight P i) : mainPart P (x, joinLine P i) := by
  rw [mainPart_iff]
  dsimp only
  have hnin : nMinus P i ≤ nIn P (joinLine P i) := by
    have := nOut_join P i (y := joinLine P i) (by omega) (Int.le_refl _)
    have := nOut_le_nIn hP (joinLine P i)
    omega
  have hL : Lrow P (joinLine P i) ≤ Rb P i := by
    rw [Lrow_eq_splitCount]
    rcases Nat.eq_zero_or_pos (splitCount P (joinLine P i)) with h0 | h0
    · rw [h0, Lb_zero]
      omega
    · obtain ⟨k, hk⟩ : ∃ k, splitCount P (joinLine P i) = k + 1 :=
        ⟨splitCount P (joinLine P i) - 1, by omega⟩
      have hkl : k < P.length := by have := splitCount_le P (joinLine P i); omega
      have hs := (lt_splitCount_iff P (joinLine P i) hkl).mp (by omega)
      rw [hk]
      exact lb_le_rb_of_split_le_join hP hi hs
  have hR : Rrow P (joinLine P i) = Rb P (i + 1) :=
    Rrow_join P hi (Int.le_refl _) (fun _ => joinLine_lt P (by omega))
  have hO : nOut P (joinLine P i) = nMinus P i := nOut_join P i (by omega) (Int.le_refl _)
  refine ⟨joinLine_le P (Nat.zero_le i), joinLine_lt_splitLast hP hi, ?_, ?_⟩
  · unfold mLeft xi
    unfold uLeft xi at h1
    omega
  · unfold mRight xi
    rw [hR, hO]
    unfold uRight xi at h2
    exact h2

/-- In the row above the split line of step `i`, the columns of the lower branch belong to the
main interval. -/
theorem main_above_split {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {x : Int}
    (h1 : lLeft P i ≤ x) (h2 : x < lRight P i) : mainPart P (x, splitLine P i - 1) := by
  rw [mainPart_iff]
  dsimp only
  have hV0 := joinLine_lt_splitLine P i
  have hVm := splitLine_le_last P hi
  have hL : Lrow P (splitLine P i - 1) = Lb P i := by
    apply Lrow_before P hi _ (by omega)
    intro k hk
    subst hk
    have := splitLine_lt P (show k < k + 1 by omega)
    omega
  have hI : nIn P (splitLine P i - 1) = nPlus P i := nIn_split P i (by omega) (by omega)
  have hR : Lb P (i + 1) ≤ Rrow P (splitLine P i - 1) := by
    rw [Rrow_eq_joinCount]
    rcases Nat.lt_or_ge i (joinCount P (splitLine P i - 1)) with hc | hc
    · have := Rb_mono P (show i + 1 ≤ joinCount P (splitLine P i - 1) by omega)
      have := hP.fits i hi
      have := Rb_mono P (Nat.le_add_right i 1)
      omega
    · have hcl : joinCount P (splitLine P i - 1) < P.length := by omega
      have hj : ¬ (joinLine P (joinCount P (splitLine P i - 1)) ≤ splitLine P i - 1) := by
        rw [← lt_joinCount_iff P _ hcl]
        omega
      have := lb_lt_rb_of_split_le_join' (P := P) hc
        (show splitLine P i ≤ joinLine P (joinCount P (splitLine P i - 1)) by omega)
      omega
  have hO := nOut_le_nIn hP (splitLine P i - 1)
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold mLeft xi
    rw [hL, hI]
    unfold lLeft xi at h1
    exact h1
  · unfold mRight xi
    unfold lRight xi at h2
    omega

/-! ## Branches and the main part are apart -/

/-- In a row of the main part, the cells of an upper branch lie at least `2099` columns to
the right of the main interval. -/
theorem upper_right_of_main {P : Plan} {x y : Int} (h : upperBranch P (x, y))
    (_hy : joinLine P 0 ≤ y) : mRight P y + 2099 ≤ uLeft P (joinCount P y) := by
  obtain ⟨hi, h1, h2, _, _⟩ := upper_row h
  exact mRight_upper hi (by omega) h2

/-- In a row of the main part, the cells of a lower branch lie at least `2099` columns to the
left of the main interval. -/
theorem lower_left_of_main {P : Plan} {x y : Int} (h : lowerBranch P (x, y))
    (hy : y < splitLine P (P.length - 1)) :
    splitCount P y < P.length ∧ lRight P (splitCount P y - 1) + 2099 ≤ mLeft P y := by
  obtain ⟨h0, hi, h1, h2, _, _⟩ := lower_row h
  have hlt : splitCount P y < P.length := by
    apply Nat.lt_of_not_ge
    intro hge
    have : splitCount P y - 1 = P.length - 1 := by have := splitCount_le P y; omega
    rw [this] at h1
    omega
  exact ⟨hlt, lRight_lt_mLeft (by omega) h1 (Int.le_of_lt h2)⟩

theorem not_main_of_upper {P : Plan} {c : Cell} (h : upperBranch P c) : ¬ mainPart P c := by
  obtain ⟨x, y⟩ := c
  intro hm
  rw [mainPart_iff] at hm
  dsimp only at hm
  have := upper_right_of_main h hm.1
  have := upper_row h
  omega

theorem not_main_of_lower {P : Plan} {c : Cell} (h : lowerBranch P c) : ¬ mainPart P c := by
  obtain ⟨x, y⟩ := c
  intro hm
  rw [mainPart_iff] at hm
  dsimp only at hm
  have := lower_left_of_main h hm.2.1
  have := lower_row h
  omega

/-! ## Bounds -/

/-- The side of a square that contains the region strictly inside. -/
def boxN (P : Plan) : Nat := 100000000 * (P.length + 1)

theorem xi_bounds (P : Plan) {j n : Nat} (hj : j ≤ 2 * P.length) (hn : n ≤ 9 * P.length) :
    54 ≤ xi P j n ∧ xi P j n + 15562 ≤ 31394 * P.length + 15616 := by
  unfold xi
  omega

theorem Lrow_le (P : Plan) (hP : Valid P) (y : Int) : Lrow P y ≤ 2 * P.length := by
  rw [Lrow_eq_splitCount]
  have h1 := Lb_le_Rb hP (splitCount_le P y)
  have h2 := Rb_le P (splitCount P y)
  have h3 := splitCount_le P y
  omega

theorem Rrow_le (P : Plan) (y : Int) : Rrow P y ≤ 2 * P.length := by
  rw [Rrow_eq_joinCount]
  have h2 := Rb_le P (joinCount P y)
  have h3 := joinCount_le P y
  omega

theorem lines_bounds {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) :
    (219 * 2126 - 54 : Int) ≤ joinLine P i ∧ 20 * 2126 ≤ topLine P i ∧
      (340 * 2126 - 54 : Int) ≤ splitLine P i ∧
      joinLine P i + 2 < boxN P ∧ botLine P i + 2 < boxN P ∧ splitLine P i + 2 < boxN P := by
  have h1 := base_le P i
  have h2 := Rb_le P i
  have h3 := Lb_le_Rb hP (show i + 1 ≤ P.length by omega)
  have h4 := Rb_le P (i + 1)
  unfold joinLine topLine botLine splitLine boxN
  omega

/-- **Every cell of the region lies strictly inside the square `[0, boxN P]²`, and its column
is at least `54`.** -/
theorem region_bounds {P : Plan} (hP : Valid P) {c : Cell} (h : region P c) :
    54 ≤ c.1 ∧ c.1 + 2 < boxN P ∧ 1 ≤ c.2 ∧ c.2 + 2 < boxN P := by
  have hlen := hP.two
  have hbox : (31394 * P.length + 15616 : Int) + 2 < boxN P := by unfold boxN; omega
  rcases h with hm | hu | hl
  · rw [mainPart_iff] at hm
    obtain ⟨h1, h2, h3, h4⟩ := hm
    have hb := lines_bounds hP (show 0 < P.length by omega)
    have hb' := lines_bounds hP (show P.length - 1 < P.length by omega)
    have x1 := xi_bounds P (Lrow_le P hP c.2) (nIn_le_length P c.2)
    have x2 := xi_bounds P (Rrow_le P c.2) (nOut_le_length P c.2)
    unfold mLeft at h3
    unfold mRight at h4
    omega
  · obtain ⟨i, hi, _, h1, h2, h3, h4⟩ := upper_cell hu
    have hb := lines_bounds hP hi
    have x1 := xi_bounds P (show Rb P i ≤ 2 * P.length by have := Rb_le P i; omega)
      (nMinus_le_length P i)
    have x2 := xi_bounds P (show Rb P (i + 1) ≤ 2 * P.length by have := Rb_le P (i + 1); omega)
      (nMinus_le_length P i)
    unfold uLeft at h3
    unfold uRight at h4
    omega
  · obtain ⟨i, hi, _, h1, h2, h3, h4⟩ := lower_cell hl
    have hb := lines_bounds hP hi
    have hL1 := Lb_le_Rb hP (show i ≤ P.length by omega)
    have hL2 := Lb_le_Rb hP (show i + 1 ≤ P.length by omega)
    have x1 := xi_bounds P (show Lb P i ≤ 2 * P.length by have := Rb_le P i; omega)
      (nPlus_le_length P i)
    have x2 := xi_bounds P (show Lb P (i + 1) ≤ 2 * P.length by have := Rb_le P (i + 1); omega)
      (nPlus_le_length P i)
    have := splitLine_lt_botLine P i
    unfold lLeft at h3
    unfold lRight at h4
    omega

end Tiling.Sq3.Shape

namespace Tiling.Sq3

open Tiling Tiling.Sq3.Shape

/-- **Every cell of the region of a valid plan has positive coordinates.** -/
theorem region_pos (P : Plan) (hP : Valid P) (c : Cell) (h : region P c) : 1 ≤ c.1 ∧ 1 ≤ c.2 := by
  have := region_bounds hP h
  omega

end Tiling.Sq3
