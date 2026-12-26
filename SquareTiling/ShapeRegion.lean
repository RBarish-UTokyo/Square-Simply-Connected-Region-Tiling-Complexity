module

public import SquareTiling.ShapeCells
public import Tiling.Grid.Box
public import SquareTiling.Classes
import Lean.Elab.Tactic.Omega

/-!
# The region of a valid plan is a region

The region of a valid plan lies strictly inside the square `[0, boxN P]²`. It is a region by
the criterion of ranks: every cell of the region other than a root has a neighbor in the region
of smaller rank, and every other cell of the square other than the corner `(0, 0)` has a
neighbor outside the region of smaller rank.

* Inside the region, a cell of the main interval moves along its row to the spine column of the
  row, a column that the main interval shares with the row above, and then up; the root is the
  left end of the first row of the main part. A cell of an upper branch moves down to the join
  line, where its columns belong to the main interval; a cell of a lower branch moves up to the
  row above the split line.
* Outside the region, a cell moves along the border of the square toward `(0, 0)`, or up if it
  lies above the main part, or down if it lies below it. To the left of the main interval it
  moves left, except in the rows of a lower branch: between the branch and the main interval it
  moves left to the free column after the branch, and below the slots of the branch or between
  two of its pieces it moves down to the lowest bottom line of the branch, below which the row
  is free to the left. To the
  right of the main interval it moves right, except in the rows of an upper branch: between the
  main interval and the branch it moves right to the free column before the branch, and above
  the slots of the branch it moves up to the row above the highest top line, which is free to
  the right.
-/

@[expose] public section

namespace Tiling.Sq3.Shape

open Tiling

/-! ## The left end of the main interval moves by bounded steps -/

theorem splitCount_step (P : Plan) (y : Int) : splitCount P y ≤ splitCount P (y - 1) + 1 := by
  rcases Nat.lt_or_ge (splitCount P y) 2 with h | h
  · omega
  · have hl := splitCount_le P y
    have h1 : splitLine P (splitCount P y - 1) ≤ y :=
      (lt_splitCount_iff P y (by omega)).mp (by omega)
    have h2 := splitLine_lt P (show splitCount P y - 2 < splitCount P y - 1 by omega)
    have h3 := (lt_splitCount_iff P (y - 1) (show splitCount P y - 2 < P.length by omega)).mpr
      (by omega)
    omega

theorem mLeft_step (P : Plan) (y : Int) :
    mLeft P (y - 1) ≤ mLeft P y + 27 ∧ mLeft P y ≤ mLeft P (y - 1) + 46686 := by
  have h1 := splitCount_step P y
  have h2 := splitCount_mono P (show y - 1 ≤ y by omega)
  have h3 := nIn_step P y
  have h4 := nIn_mono P (show y - 1 ≤ y by omega)
  have h5 : Lb P (splitCount P y) ≤ Lb P (splitCount P (y - 1)) + 3 := by
    have := Lb_mono P h1
    rw [Lb_succ] at this
    have := remAt_le P (splitCount P (y - 1))
    omega
  have h6 := Lb_mono P h2
  unfold mLeft xi
  rw [Lrow_eq_splitCount, Lrow_eq_splitCount]
  omega

/-! ## Ranks of the cells of the region -/

/-- The spine column of row `y`: a column of the main interval of row `y` that also belongs to
the main interval of the row above. -/
def spineCol (P : Plan) (y : Int) : Int :=
  if y ≤ joinLine P 0 then mLeft P y
  else if mLeft P y ≤ mLeft P (y - 1) then mLeft P (y - 1) else mLeft P y

theorem spine_main {P : Plan} (hP : Valid P) {y : Int} (h1 : joinLine P 0 ≤ y)
    (h2 : y < splitLine P (P.length - 1)) :
    mLeft P y ≤ spineCol P y ∧ spineCol P y < mRight P y ∧
      (joinLine P 0 < y → mLeft P (y - 1) ≤ spineCol P y ∧ spineCol P y < mRight P (y - 1)) := by
  have hm := mLeft_lt_mRight hP h1 h2
  unfold spineCol
  by_cases hy : y ≤ joinLine P 0
  · rw [ite_eq_left hy]
    exact ⟨Int.le_refl _, by omega, fun h => absurd h (by omega)⟩
  · rw [ite_eq_right hy]
    have hov := main_overlap hP (show joinLine P 0 < y by omega) h2
    have hm' := mLeft_lt_mRight hP (show joinLine P 0 ≤ y - 1 by omega) (by omega)
    by_cases hc : mLeft P y ≤ mLeft P (y - 1)
    · rw [ite_eq_left hc]
      exact ⟨hc, by omega, fun _ => ⟨Int.le_refl _, by omega⟩⟩
    · rw [ite_eq_right hc]
      exact ⟨Int.le_refl _, by omega, fun _ => ⟨by omega, by omega⟩⟩

theorem spine_step (P : Plan) {y : Int} (h1 : joinLine P 0 < y) :
    spineCol P (y - 1) ≤ spineCol P y + 600000 ∧ spineCol P y ≤ spineCol P (y - 1) + 600000 := by
  have s1 := mLeft_step P y
  have s2 := mLeft_step P (y - 1)
  unfold spineCol
  rw [ite_eq_right (show ¬ y ≤ joinLine P 0 by omega)]
  by_cases hy : y - 1 ≤ joinLine P 0
  · rw [ite_eq_left hy]
    split <;> omega
  · rw [ite_eq_right hy]
    split <;> split <;> omega

/-- The rank of a cell of the region. -/
def rankS (P : Plan) (x y : Int) : Nat :=
  if joinLine P 0 ≤ y ∧ y < splitLine P (P.length - 1) ∧ mLeft P y ≤ x ∧ x < mRight P y then
    (1000000 * (y - joinLine P 0)).toNat + (x - spineCol P y).toNat +
      (spineCol P y - x).toNat
  else if y < joinLine P 0 ∨ (y < splitLine P (P.length - 1) ∧ mRight P y ≤ x) then
    (1000001 * (boxN P : Int) + 1 + joinLine P (joinCount P y) - y).toNat
  else (1000001 * (boxN P : Int) + 1 + y - splitLine P (splitCount P y - 1)).toNat

theorem rankS_main {P : Plan} {x y : Int} (h : mainPart P (x, y)) :
    rankS P x y =
      (1000000 * (y - joinLine P 0)).toNat + (x - spineCol P y).toNat + (spineCol P y - x).toNat := by
  rw [mainPart_iff] at h
  unfold rankS
  rw [ite_eq_left h]

theorem rankS_upper {P : Plan} (hP : Valid P) {x y : Int} (h : upperBranch P (x, y)) :
    rankS P x y = (1000001 * (boxN P : Int) + 1 + joinLine P (joinCount P y) - y).toNat := by
  have hm := not_main_of_upper h
  rw [mainPart_iff] at hm
  unfold rankS
  rw [ite_eq_right hm]
  have hc : y < joinLine P 0 ∨ (y < splitLine P (P.length - 1) ∧ mRight P y ≤ x) := by
    by_cases hy : y < joinLine P 0
    · exact Or.inl hy
    · right
      have h1 := upper_right_of_main h (by omega)
      have h2 := upper_row h
      have h3 := joinLine_lt_splitLast hP h2.1
      omega
  rw [ite_eq_left hc]

theorem rankS_lower {P : Plan} (hP : Valid P) {x y : Int} (h : lowerBranch P (x, y)) :
    rankS P x y = (1000001 * (boxN P : Int) + 1 + y - splitLine P (splitCount P y - 1)).toNat := by
  have hm := not_main_of_lower h
  rw [mainPart_iff] at hm
  unfold rankS
  rw [ite_eq_right hm]
  have h2 := lower_row h
  have h4 := joinLine_lt_splitLine P (splitCount P y - 1)
  have hc : ¬ (y < joinLine P 0 ∨ (y < splitLine P (P.length - 1) ∧ mRight P y ≤ x)) := by
    intro hc
    rcases hc with hc | ⟨hc1, hc2⟩
    · omega
    · have h1 := (lower_left_of_main h hc1).2
      have h3 := mLeft_lt_mRight hP (show joinLine P 0 ≤ y by omega) hc1
      omega
  rw [ite_eq_right hc]

theorem main_rank_lt {P : Plan} (hP : Valid P) {x y : Int} (h : mainPart P (x, y)) :
    rankS P x y < 1000001 * boxN P := by
  rw [rankS_main h]
  have hb := region_bounds hP (Or.inl h)
  rw [mainPart_iff] at h
  dsimp only at hb h
  have hs := spine_main hP h.1 h.2.1
  have hl := lines_bounds hP (show 0 < P.length by have := hP.two; omega)
  have hl' := lines_bounds hP (show P.length - 1 < P.length by have := hP.two; omega)
  have hs1 := region_bounds hP (Or.inl (show mainPart P (spineCol P y, y) by
    rw [mainPart_iff]; exact ⟨h.1, h.2.1, hs.1, hs.2.1⟩))
  dsimp only at hs1
  omega

theorem adj_west (x y : Int) : Adjacent (x - 1, y) (x, y) := by
  unfold Adjacent; dsimp only; omega

theorem adj_east (x y : Int) : Adjacent (x + 1, y) (x, y) := by
  unfold Adjacent; dsimp only; omega

theorem adj_north (x y : Int) : Adjacent (x, y - 1) (x, y) := by
  unfold Adjacent; dsimp only; omega

theorem adj_south (x y : Int) : Adjacent (x, y + 1) (x, y) := by
  unfold Adjacent; dsimp only; omega

/-- **Every cell of the region other than the root has a neighbor in the region of smaller
rank.** -/
theorem rankS_parent {P : Plan} (hP : Valid P) :
    ∀ c, region P c → c ≠ (mLeft P (joinLine P 0), joinLine P 0) →
      ∃ c', region P c' ∧ Adjacent c' c ∧ rankS P c'.1 c'.2 < rankS P c.1 c.2 := by
  rintro ⟨x, y⟩ hr hne
  dsimp only
  rcases hr with hm | hu | hl
  · -- a cell of the main interval
    have hm' := hm
    rw [mainPart_iff] at hm'
    dsimp only at hm'
    have hs := spine_main hP hm'.1 hm'.2.1
    rw [rankS_main hm]
    rcases Int.lt_trichotomy x (spineCol P y) with hx | hx | hx
    · have hm2 : mainPart P (x + 1, y) := by
        rw [mainPart_iff]; dsimp only; omega
      refine ⟨(x + 1, y), Or.inl hm2, adj_east x y, ?_⟩
      dsimp only
      rw [rankS_main hm2]
      omega
    · -- the spine column: move up
      have hy : joinLine P 0 < y := by
        apply Int.lt_of_not_ge
        intro hcon
        apply hne
        have he : y = joinLine P 0 := by omega
        have : spineCol P y = mLeft P y := by
          unfold spineCol; rw [ite_eq_left (by omega)]
        rw [Prod.mk.injEq]
        constructor
        · rw [hx, this, he]
        · exact he
      have hs' := hs.2.2 hy
      have hm2 : mainPart P (x, y - 1) := by
        rw [mainPart_iff]; dsimp only; omega
      refine ⟨(x, y - 1), Or.inl hm2, adj_north x y, ?_⟩
      dsimp only
      rw [rankS_main hm2]
      have := spine_step P hy
      omega
    · have hm2 : mainPart P (x - 1, y) := by
        rw [mainPart_iff]; dsimp only; omega
      refine ⟨(x - 1, y), Or.inl hm2, adj_west x y, ?_⟩
      dsimp only
      rw [rankS_main hm2]
      omega
  · -- a cell of an upper branch: move down
    have hrow := upper_row hu
    rw [rankS_upper hP hu]
    by_cases hy : y + 1 < joinLine P (joinCount P y)
    · have hu2 : upperBranch P (x, y + 1) :=
        upper_mono hu (by omega)
          (by rw [joinCount_of_upper hrow.1 (by omega) hrow.2.2.1,
            joinCount_of_upper hrow.1 (by omega) hy])
      refine ⟨(x, y + 1), Or.inr (Or.inl hu2), adj_south x y, ?_⟩
      dsimp only
      rw [rankS_upper hP hu2, joinCount_of_upper hrow.1 (by omega) hy]
      omega
    · have hy' : y + 1 = joinLine P (joinCount P y) := by omega
      have hm2 := main_at_join hP hrow.1 hrow.2.2.2.1 hrow.2.2.2.2
      rw [← hy'] at hm2
      refine ⟨(x, y + 1), Or.inl hm2, adj_south x y, ?_⟩
      dsimp only
      have := main_rank_lt hP hm2
      omega
  · -- a cell of a lower branch: move up
    have hrow := lower_row hl
    rw [rankS_lower hP hl]
    by_cases hy : splitLine P (splitCount P y - 1) < y
    · have hsc : splitCount P (y - 1) = splitCount P y := by
        rw [splitCount_of_lower hrow.2.1 (by omega) (by omega)]
        omega
      have hl2 : lowerBranch P (x, y - 1) := lower_mono hl (by omega) hsc
      refine ⟨(x, y - 1), Or.inr (Or.inr hl2), adj_north x y, ?_⟩
      dsimp only
      rw [rankS_lower hP hl2, hsc]
      omega
    · have hy' : y = splitLine P (splitCount P y - 1) := by omega
      have hm2 := main_above_split hP hrow.2.1 hrow.2.2.2.2.1 hrow.2.2.2.2.2
      rw [← hy'] at hm2
      refine ⟨(x, y - 1), Or.inl hm2, adj_north x y, ?_⟩
      dsimp only
      have := main_rank_lt hP hm2
      omega

/-! ## Ranks of the other cells of the square -/

/-- The cells that move along the border of the square or up: the border itself and the rows
above the main part. -/
abbrev Outer (P : Plan) (x y : Int) : Prop :=
  x ≤ 0 ∨ y ≤ 0 ∨ (boxN P : Int) ≤ x ∨ (boxN P : Int) ≤ y ∨ y < joinLine P 0

/-- The row `y` lies in the rows of the lower branch of the step `splitCount P y - 1`. -/
abbrev LZ (P : Plan) (y : Int) : Prop := 1 ≤ splitCount P y ∧ y < botLine P (splitCount P y - 1)

/-- The row `y` lies in the rows of the upper branch of the step `joinCount P y`. -/
abbrev UZ (P : Plan) (y : Int) : Prop :=
  joinCount P y < P.length ∧ topLine P (joinCount P y) ≤ y

/-- The rank of a cell of the square outside the region. -/
def rankC (P : Plan) (x y : Int) : Nat :=
  if Outer P x y then (x + y).toNat
  else if splitLine P (P.length - 1) ≤ y then (3 * (boxN P : Int) + 1 - y + x).toNat
  else if x < mLeft P y then
    (if LZ P y then
      (if x < lLeft P (splitCount P y - 1) then (x + y).toNat
       else if x ≤ lRight P (splitCount P y - 1) then
         (2 * (boxN P : Int) + 1 + botLine P (splitCount P y - 1) - y).toNat
       else (3 * (boxN P : Int) + 2 + x - lRight P (splitCount P y - 1)).toNat)
    else (x + y).toNat)
  else
    (if UZ P y then
      (if uRight P (joinCount P y) ≤ x then (3 * (boxN P : Int) + 1 - x).toNat
       else if uLeft P (joinCount P y) - 1 ≤ x then
         (3 * (boxN P : Int) + 3 + y - topLine P (joinCount P y)).toNat
       else (4 * (boxN P : Int) + 4 + uLeft P (joinCount P y) - 1 - x).toNat)
    else (3 * (boxN P : Int) + 1 - x).toNat)

theorem rankC_outer {P : Plan} {x y : Int} (h : Outer P x y) : rankC P x y = (x + y).toNat := by
  unfold rankC; rw [ite_eq_left h]

theorem rankC_below {P : Plan} {x y : Int} (h0 : ¬ Outer P x y)
    (h1 : splitLine P (P.length - 1) ≤ y) :
    rankC P x y = (3 * (boxN P : Int) + 1 - y + x).toNat := by
  unfold rankC; rw [ite_eq_right h0, ite_eq_left h1]

theorem rankC_west {P : Plan} {x y : Int} (h0 : ¬ Outer P x y)
    (h1 : ¬ splitLine P (P.length - 1) ≤ y) (h2 : x < mLeft P y)
    (h3 : LZ P y → x < lLeft P (splitCount P y - 1)) : rankC P x y = (x + y).toNat := by
  unfold rankC
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
  by_cases h4 : LZ P y
  · rw [ite_eq_left h4, ite_eq_left (h3 h4)]
  · rw [ite_eq_right h4]

theorem rankC_lowSouth {P : Plan} {x y : Int} (h0 : ¬ Outer P x y)
    (h1 : ¬ splitLine P (P.length - 1) ≤ y) (h2 : x < mLeft P y) (h3 : LZ P y)
    (h4 : lLeft P (splitCount P y - 1) ≤ x) (h5 : x ≤ lRight P (splitCount P y - 1)) :
    rankC P x y = (2 * (boxN P : Int) + 1 + botLine P (splitCount P y - 1) - y).toNat := by
  unfold rankC
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3,
    ite_eq_right (show ¬ x < lLeft P (splitCount P y - 1) by omega), ite_eq_left h5]

theorem rankC_lowWest {P : Plan} {x y : Int} (h0 : ¬ Outer P x y)
    (h1 : ¬ splitLine P (P.length - 1) ≤ y) (h2 : x < mLeft P y) (h3 : LZ P y)
    (h4 : lLeft P (splitCount P y - 1) ≤ x) (h5 : lRight P (splitCount P y - 1) < x) :
    rankC P x y = (3 * (boxN P : Int) + 2 + x - lRight P (splitCount P y - 1)).toNat := by
  unfold rankC
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2, ite_eq_left h3,
    ite_eq_right (show ¬ x < lLeft P (splitCount P y - 1) by omega),
    ite_eq_right (show ¬ x ≤ lRight P (splitCount P y - 1) by omega)]

theorem rankC_east {P : Plan} {x y : Int} (h0 : ¬ Outer P x y)
    (h1 : ¬ splitLine P (P.length - 1) ≤ y) (h2 : ¬ x < mLeft P y)
    (h3 : UZ P y → uRight P (joinCount P y) ≤ x) :
    rankC P x y = (3 * (boxN P : Int) + 1 - x).toNat := by
  unfold rankC
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]
  by_cases h4 : UZ P y
  · rw [ite_eq_left h4, ite_eq_left (h3 h4)]
  · rw [ite_eq_right h4]

theorem rankC_upNorth {P : Plan} {x y : Int} (h0 : ¬ Outer P x y)
    (h1 : ¬ splitLine P (P.length - 1) ≤ y) (h2 : ¬ x < mLeft P y) (h3 : UZ P y)
    (h4 : x < uRight P (joinCount P y)) (h5 : uLeft P (joinCount P y) - 1 ≤ x) :
    rankC P x y = (3 * (boxN P : Int) + 3 + y - topLine P (joinCount P y)).toNat := by
  unfold rankC
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
    ite_eq_right (show ¬ uRight P (joinCount P y) ≤ x by omega), ite_eq_left h5]

theorem rankC_upEast {P : Plan} {x y : Int} (h0 : ¬ Outer P x y)
    (h1 : ¬ splitLine P (P.length - 1) ≤ y) (h2 : ¬ x < mLeft P y) (h3 : UZ P y)
    (h4 : x < uRight P (joinCount P y)) (h5 : x < uLeft P (joinCount P y) - 1) :
    rankC P x y = (4 * (boxN P : Int) + 4 + uLeft P (joinCount P y) - 1 - x).toNat := by
  unfold rankC
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
    ite_eq_right (show ¬ uRight P (joinCount P y) ≤ x by omega),
    ite_eq_right (show ¬ uLeft P (joinCount P y) - 1 ≤ x by omega)]

/-! ## Cells outside the region -/

theorem not_region_of_bounds {P : Plan} (hP : Valid P) {x y : Int}
    (h : x ≤ 0 ∨ y ≤ 0 ∨ (boxN P : Int) ≤ x + 2 ∨ (boxN P : Int) ≤ y + 2) :
    ¬ region P (x, y) := by
  intro hr
  have := region_bounds hP hr
  dsimp only at this
  omega

theorem not_main_of {P : Plan} {x y : Int}
    (h : y < joinLine P 0 ∨ splitLine P (P.length - 1) ≤ y ∨ x < mLeft P y ∨ mRight P y ≤ x) :
    ¬ mainPart P (x, y) := by
  rw [mainPart_iff]
  dsimp only
  omega

theorem not_upper_of_le {P : Plan} {x y : Int} (hy : joinLine P 0 ≤ y) (hx : x ≤ mRight P y) :
    ¬ upperBranch P (x, y) := by
  intro hu
  have h1 := upper_right_of_main hu hy
  have h2 := (upper_row hu).2.2.2.1
  omega

theorem not_lower_of_ge {P : Plan} {x y : Int} (hy : y < splitLine P (P.length - 1))
    (hx : mLeft P y ≤ x + 1) : ¬ lowerBranch P (x, y) := by
  intro hl
  have h1 := (lower_left_of_main hl hy).2
  have h2 := (lower_row hl).2.2.2.2.2
  omega

/-- Above the main part, a cell outside the region has its upper neighbor outside the region. -/
theorem not_region_above {P : Plan} {x y : Int} (hy : y < joinLine P 0)
    (hn : ¬ region P (x, y)) : ¬ region P (x, y - 1) := by
  have h0 : ∀ y', y' < joinLine P 0 → joinCount P y' = 0 := by
    intro y' hy'
    exact joinCount_eq P y' 0 (Nat.zero_le _) (fun k hk => absurd hk (Nat.not_lt_zero k))
      (fun _ => hy')
  rintro (hm | hu | hl)
  · exact not_main_of (Or.inl (by omega)) hm
  · apply hn
    right; left
    exact upper_mono hu (by omega) (by rw [h0 (y - 1) (by omega), h0 y hy])
  · have h1 := lower_row hl
    have h2 := joinLine_lt_splitLine P (splitCount P (y - 1) - 1)
    omega

/-- Below the main part, a cell outside the region has its lower neighbor outside the
region. -/
theorem not_region_below {P : Plan} (hP : Valid P) {x y : Int}
    (hy : splitLine P (P.length - 1) ≤ y) (hn : ¬ region P (x, y)) : ¬ region P (x, y + 1) := by
  have hc : ∀ y', splitLine P (P.length - 1) ≤ y' → splitCount P y' = P.length := by
    intro y' hy'
    apply splitCount_eq P y' P.length (Nat.le_refl _)
    · intro k hk
      exact Int.le_trans (splitLine_le P (by omega)) hy'
    · intro h
      omega
  rintro (hm | hu | hl)
  · exact not_main_of (Or.inr (Or.inl (by omega))) hm
  · have h1 := upper_row hu
    have := joinLine_lt_splitLast hP h1.1
    omega
  · apply hn
    right; right
    exact lower_mono hl (by omega) (by rw [hc y hy, hc (y + 1) (by omega)])

/-! ## Every other cell of the square has a neighbor outside the region of smaller rank -/

theorem rankC_parent {P : Plan} (hP : Valid P) :
    ∀ c, InBox (boxN P) c → ¬ region P c → c ≠ (0, 0) →
      ∃ c', InBox (boxN P) c' ∧ ¬ region P c' ∧ Adjacent c' c ∧
        rankC P c'.1 c'.2 < rankC P c.1 c.2 := by
  rintro ⟨x, y⟩ hbox hn hne
  unfold InBox at hbox
  dsimp only at hbox hn ⊢
  have hne' : ¬ (x = 0 ∧ y = 0) := fun h => hne (by rw [h.1, h.2])
  have hlen := hP.two
  have hU0 := lines_bounds hP (show 0 < P.length by omega)
  have hVm := lines_bounds hP (show P.length - 1 < P.length by omega)
  have hUV := joinLine_lt_splitLast hP (show 0 < P.length by omega)
  have hNb : (31394 * P.length + 15616 : Int) < boxN P := by unfold boxN; omega
  by_cases h0 : Outer P x y
  · rw [rankC_outer h0]
    by_cases hy0 : y ≤ 0
    · refine ⟨(x - 1, y), ⟨by omega, by omega, by omega, by omega⟩,
        not_region_of_bounds hP (by omega), adj_west x y, ?_⟩
      dsimp only
      rw [rankC_outer (by unfold Outer; omega)]
      omega
    by_cases hx0 : x ≤ 0
    · refine ⟨(x, y - 1), ⟨by omega, by omega, by omega, by omega⟩,
        not_region_of_bounds hP (by omega), adj_north x y, ?_⟩
      dsimp only
      rw [rankC_outer (by unfold Outer; omega)]
      omega
    by_cases hxN : (boxN P : Int) ≤ x
    · refine ⟨(x, y - 1), ⟨by omega, by omega, by omega, by omega⟩,
        not_region_of_bounds hP (by omega), adj_north x y, ?_⟩
      dsimp only
      rw [rankC_outer (by unfold Outer; omega)]
      omega
    by_cases hyN : (boxN P : Int) ≤ y
    · refine ⟨(x - 1, y), ⟨by omega, by omega, by omega, by omega⟩,
        not_region_of_bounds hP (by omega), adj_west x y, ?_⟩
      dsimp only
      rw [rankC_outer (by unfold Outer; omega)]
      omega
    · -- above the main part: move up
      have hyU : y < joinLine P 0 := by unfold Outer at h0; omega
      refine ⟨(x, y - 1), ⟨by omega, by omega, by omega, by omega⟩,
        not_region_above hyU hn, adj_north x y, ?_⟩
      dsimp only
      rw [rankC_outer (by unfold Outer; omega)]
      omega
  have hO : 0 < x ∧ 0 < y ∧ x < (boxN P : Int) ∧ y < (boxN P : Int) ∧ joinLine P 0 ≤ y := by
    unfold Outer at h0
    omega
  by_cases h1 : splitLine P (P.length - 1) ≤ y
  · -- below the main part: move down
    rw [rankC_below h0 h1]
    refine ⟨(x, y + 1), ⟨by omega, by omega, by omega, by omega⟩,
      not_region_below hP h1 hn, adj_south x y, ?_⟩
    dsimp only
    by_cases hyN : (boxN P : Int) ≤ y + 1
    · rw [rankC_outer (by unfold Outer; omega)]
      omega
    · rw [rankC_below (by unfold Outer; omega) (by omega)]
      omega
  have hmm := mLeft_lt_mRight hP hO.2.2.2.2 (by omega)
  by_cases h2 : x < mLeft P y
  · -- to the left of the main interval
    by_cases h3 : LZ P y
    · have h3' := h3
      obtain ⟨h3a, h3b⟩ := h3'
      have hsl : splitLine P (splitCount P y - 1) ≤ y :=
        (lt_splitCount_iff P y (show splitCount P y - 1 < P.length by
          have := splitCount_le P y; omega)).mp (by omega)
      have hil : splitCount P y < P.length := by
        apply Nat.lt_of_not_ge
        intro hge
        have : splitCount P y - 1 = P.length - 1 := by have := splitCount_le P y; omega
        rw [this] at hsl
        omega
      have hsc : splitCount P y = splitCount P y - 1 + 1 := by omega
      have hbV := botLine_lt_splitLine P (splitCount P y - 1)
      rw [← hsc] at hbV
      have hbV' := splitLine_le_last P hil
      have hlr := lRight_lt_mLeft (P := P) (i := splitCount P y - 1) (by omega) hsl
        (Int.le_of_lt h3b)
      have hlb1 := xi_bounds P (j := Lb P (splitCount P y - 1)) (n := nPlus P (splitCount P y - 1))
        (by have := Lb_le_Rb hP (show splitCount P y - 1 ≤ P.length by omega)
            have := Rb_le P (splitCount P y - 1); omega)
        (nPlus_le_length P _)
      have hlb2 := xi_bounds P (j := Lb P (splitCount P y - 1 + 1))
        (n := nPlus P (splitCount P y - 1))
        (by have := Lb_le_Rb hP (show splitCount P y - 1 + 1 ≤ P.length by omega)
            have := Rb_le P (splitCount P y - 1 + 1); omega)
        (nPlus_le_length P _)
      have hll : lLeft P (splitCount P y - 1) ≥ 54 := by unfold lLeft; omega
      have hlr0 : lRight P (splitCount P y - 1) ≥ -2072 := by unfold lRight; omega
      by_cases h4 : x < lLeft P (splitCount P y - 1)
      · -- to the left of the lower branch: move left
        rw [rankC_west h0 h1 h2 (fun _ => h4)]
        refine ⟨(x - 1, y), ⟨by omega, by omega, by omega, by omega⟩, ?_, adj_west x y, ?_⟩
        · rintro (hm | hu | hl)
          · exact not_main_of (Or.inr (Or.inr (Or.inl (by omega)))) hm
          · exact not_upper_of_le (by omega) (by omega) hu
          · have := (lower_row hl).2.2.2.2.1
            omega
        · dsimp only
          by_cases hx1 : x - 1 ≤ 0
          · rw [rankC_outer (by unfold Outer; omega)]
            omega
          · rw [rankC_west (by unfold Outer; omega) h1 (by omega) (fun _ => by omega)]
            omega
      by_cases h5 : x ≤ lRight P (splitCount P y - 1)
      · -- below a slot of the lower branch, between two of its pieces, or in the free column
        -- after it: move down
        rw [rankC_lowSouth h0 h1 h2 h3 (by omega) h5]
        have hml := lRight_lt_mLeft (P := P) (i := splitCount P y - 1) (y := y + 1) (by omega)
          (by omega) (by omega)
        have hmm1 := mLeft_lt_mRight hP (show joinLine P 0 ≤ y + 1 by omega) (by omega)
        have hnot : ¬ region P (x, y + 1) := by
          rintro (hm | hu | hl)
          · exact not_main_of (Or.inr (Or.inr (Or.inl (by omega)))) hm
          · exact not_upper_of_le (by omega) (by omega) hu
          · apply hn
            right; right
            apply lower_mono hl (by omega)
            rw [hsc, splitCount_of_lower (show splitCount P y - 1 < P.length by omega)
              (show splitLine P (splitCount P y - 1) ≤ y + 1 by omega)
              (show y + 1 ≤ botLine P (splitCount P y - 1) by omega)]
        refine ⟨(x, y + 1), ⟨by omega, by omega, by omega, by omega⟩, hnot, adj_south x y, ?_⟩
        dsimp only
        have hsc1 : splitCount P (y + 1) = splitCount P y := by
          rw [hsc, splitCount_of_lower (show splitCount P y - 1 < P.length by omega)
            (show splitLine P (splitCount P y - 1) ≤ y + 1 by omega)
            (show y + 1 ≤ botLine P (splitCount P y - 1) by omega)]
        by_cases hyb : y + 1 < botLine P (splitCount P y - 1)
        · rw [rankC_lowSouth (by unfold Outer; omega) (by omega) (by omega)
            (by unfold LZ; rw [hsc1]; exact ⟨h3a, hyb⟩) (by rw [hsc1]; omega)
            (by rw [hsc1]; omega), hsc1]
          omega
        · rw [rankC_west (by unfold Outer; omega) (by omega) (by omega)
            (by intro hz; unfold LZ at hz; rw [hsc1] at hz; omega)]
          omega
      · -- between the lower branch and the main interval: move left
        rw [rankC_lowWest h0 h1 h2 h3 (by omega) (by omega)]
        refine ⟨(x - 1, y), ⟨by omega, by omega, by omega, by omega⟩, ?_, adj_west x y, ?_⟩
        · rintro (hm | hu | hl)
          · exact not_main_of (Or.inr (Or.inr (Or.inl (by omega)))) hm
          · exact not_upper_of_le (by omega) (by omega) hu
          · have := (lower_row hl).2.2.2.2.2
            omega
        · dsimp only
          by_cases hx0 : x - 1 < lLeft P (splitCount P y - 1)
          · rw [rankC_west (by unfold Outer; omega) h1 (by omega) (fun _ => hx0)]
            omega
          by_cases hx1 : x - 1 ≤ lRight P (splitCount P y - 1)
          · rw [rankC_lowSouth (by unfold Outer; omega) h1 (by omega) h3 (by omega) hx1]
            omega
          · rw [rankC_lowWest (by unfold Outer; omega) h1 (by omega) h3 (by omega) (by omega)]
            omega
    · -- to the left of the main interval, not in the rows of a lower branch: move left
      rw [rankC_west h0 h1 h2 (fun h => absurd h h3)]
      refine ⟨(x - 1, y), ⟨by omega, by omega, by omega, by omega⟩, ?_, adj_west x y, ?_⟩
      · rintro (hm | hu | hl)
        · exact not_main_of (Or.inr (Or.inr (Or.inl (by omega)))) hm
        · exact not_upper_of_le (by omega) (by omega) hu
        · have := lower_row hl
          exact h3 ⟨this.1, this.2.2.2.1⟩
      · dsimp only
        by_cases hx1 : x - 1 ≤ 0
        · rw [rankC_outer (by unfold Outer; omega)]
          omega
        · rw [rankC_west (by unfold Outer; omega) h1 (by omega) (fun h => absurd h h3)]
          omega
  · -- to the right of the main interval
    have hxr : mRight P y ≤ x := by
      apply Int.le_of_not_gt
      intro hc
      apply hn
      left
      rw [mainPart_iff]
      dsimp only
      exact ⟨hO.2.2.2.2, by omega, by omega, hc⟩
    by_cases h3 : UZ P y
    · have h3' := h3
      obtain ⟨h3a, h3b⟩ := h3'
      have hj1 : y < joinLine P (joinCount P y) := by
        apply Int.lt_of_not_ge
        intro hge
        have := (lt_joinCount_iff P y h3a).mpr hge
        omega
      have hjpos : 0 < joinCount P y := (lt_joinCount_iff P y (by omega)).mpr hO.2.2.2.2
      have hmu := mRight_upper h3a (show topLine P (joinCount P y) - 1 ≤ y by omega) hj1
      have hjm := joinLine_lt_splitLast hP h3a
      have hub := xi_bounds P (j := Rb P (joinCount P y)) (n := nMinus P (joinCount P y))
        (by have := Rb_le P (joinCount P y); omega) (nMinus_le_length P _)
      have hul : uLeft P (joinCount P y) ≥ 54 := by unfold uLeft; omega
      have hul' : uLeft P (joinCount P y) + 15562 ≤ 31394 * P.length + 15616 := by
        unfold uLeft; omega
      have htop : joinLine P 0 < topLine P (joinCount P y) := by
        obtain ⟨k, hk⟩ : ∃ k, joinCount P y = k + 1 := ⟨joinCount P y - 1, by omega⟩
        rw [hk]
        have := joinLine_lt_topLine P k
        have := joinLine_le P (Nat.zero_le k)
        omega
      by_cases h4 : uRight P (joinCount P y) ≤ x
      · -- to the right of the upper branch: move right
        rw [rankC_east h0 h1 h2 (fun _ => h4)]
        refine ⟨(x + 1, y), ⟨by omega, by omega, by omega, by omega⟩, ?_, adj_east x y, ?_⟩
        · rintro (hm | hu | hl)
          · exact not_main_of (Or.inr (Or.inr (Or.inr (by omega)))) hm
          · have := (upper_row hu).2.2.2.2
            omega
          · exact not_lower_of_ge (by omega) (by omega) hl
        · dsimp only
          by_cases hx1 : (boxN P : Int) ≤ x + 1
          · rw [rankC_outer (by unfold Outer; omega)]
            omega
          · rw [rankC_east (by unfold Outer; omega) h1 (by omega) (fun _ => by omega)]
            omega
      by_cases h5 : uLeft P (joinCount P y) - 1 ≤ x
      · -- above a slot of the upper branch, or in the free column before it: move up
        rw [rankC_upNorth h0 h1 h2 h3 (by omega) h5]
        have hjc : joinCount P (y - 1) = joinCount P y :=
          joinCount_of_upper h3a (by omega) (by omega)
        have hmu' := mRight_upper h3a (show topLine P (joinCount P y) - 1 ≤ y - 1 by omega)
          (show y - 1 < joinLine P (joinCount P y) by omega)
        have hmm' := mLeft_lt_mRight hP (show joinLine P 0 ≤ y - 1 by omega) (by omega)
        have hnot : ¬ region P (x, y - 1) := by
          rintro (hm | hu | hl)
          · exact not_main_of (Or.inr (Or.inr (Or.inr (by omega)))) hm
          · by_cases hyt : topLine P (joinCount P y) ≤ y - 1
            · exact hn (Or.inr (Or.inl (upper_mono hu (by omega) hjc)))
            · have := upper_row hu
              rw [hjc] at this
              omega
          · exact not_lower_of_ge (by omega) (by omega) hl
        refine ⟨(x, y - 1), ⟨by omega, by omega, by omega, by omega⟩, hnot, adj_north x y, ?_⟩
        dsimp only
        by_cases hyt : topLine P (joinCount P y) ≤ y - 1
        · rw [rankC_upNorth (by unfold Outer; omega) (by omega) (by omega)
            (by unfold UZ; rw [hjc]; exact ⟨h3a, hyt⟩) (by rw [hjc]; omega)
            (by rw [hjc]; omega), hjc]
          omega
        · rw [rankC_east (by unfold Outer; omega) (by omega) (by omega)
            (by intro hz; unfold UZ at hz; rw [hjc] at hz; omega)]
          omega
      · -- between the main interval and the upper branch: move right
        rw [rankC_upEast h0 h1 h2 h3 (by omega) (by omega)]
        refine ⟨(x + 1, y), ⟨by omega, by omega, by omega, by omega⟩, ?_, adj_east x y, ?_⟩
        · rintro (hm | hu | hl)
          · exact not_main_of (Or.inr (Or.inr (Or.inr (by omega)))) hm
          · have := (upper_row hu).2.2.2.1
            omega
          · exact not_lower_of_ge (by omega) (by omega) hl
        · dsimp only
          by_cases hx1 : uRight P (joinCount P y) ≤ x + 1
          · rw [rankC_east (by unfold Outer; omega) h1 (by omega) (fun _ => hx1)]
            omega
          by_cases hx2 : uLeft P (joinCount P y) - 1 ≤ x + 1
          · rw [rankC_upNorth (by unfold Outer; omega) h1 (by omega) h3 (by omega) hx2]
            omega
          · rw [rankC_upEast (by unfold Outer; omega) h1 (by omega) h3 (by omega) (by omega)]
            omega
    · -- to the right of the main interval, not in the rows of an upper branch: move right
      rw [rankC_east h0 h1 h2 (fun h => absurd h h3)]
      refine ⟨(x + 1, y), ⟨by omega, by omega, by omega, by omega⟩, ?_, adj_east x y, ?_⟩
      · rintro (hm | hu | hl)
        · exact not_main_of (Or.inr (Or.inr (Or.inr (by omega)))) hm
        · have := upper_row hu
          exact h3 ⟨this.1, this.2.1⟩
        · exact not_lower_of_ge (by omega) (by omega) hl
      · dsimp only
        by_cases hx1 : (boxN P : Int) ≤ x + 1
        · rw [rankC_outer (by unfold Outer; omega)]
          omega
        · rw [rankC_east (by unfold Outer; omega) h1 (by omega) (fun h => absurd h h3)]
          omega

end Tiling.Sq3.Shape

/-! ## The region lemma -/

namespace Tiling.Sq3

open Tiling Tiling.Sq3.Shape

/-- **The region of a valid plan is a region**: it is finite and nonempty, and both the region
and its complement are connected. -/
theorem isRegion_of_valid (P : Plan) (hP : Valid P) : IsRegion (region P) := by
  have hin : ∀ c, region P c → 1 ≤ c.1 ∧ c.1 < (boxN P : Int) ∧ 1 ≤ c.2 ∧ c.2 < boxN P := by
    intro c hc
    have := region_bounds hP hc
    omega
  have hlen := hP.two
  have hroot : region P (mLeft P (joinLine P 0), joinLine P 0) := by
    left
    rw [mainPart_iff]
    dsimp only
    have h1 := joinLine_lt_splitLast hP (show 0 < P.length by omega)
    have h2 := mLeft_lt_mRight hP (Int.le_refl (joinLine P 0)) h1
    exact ⟨Int.le_refl _, h1, Int.le_refl _, by omega⟩
  exact isRegion_of_ranks (region P) (boxN P) hin _ hroot (fun c => rankS P c.1 c.2)
    (fun c => rankC P c.1 c.2) (rankS_parent hP) (rankC_parent hP)

/-- **The region of the swept program of a fitting addressed program is a region.** -/
theorem region_isRegion (Q : List AStep) (hQ : AFitting Q) : IsRegion (region (plan Q)) :=
  isRegion_of_valid (plan Q) (valid_plan Q hQ)

end Tiling.Sq3
