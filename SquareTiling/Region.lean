module

public import SquareTiling.Signals
import Lean.Elab.Tactic.Omega

/-!
# The region of a plan

For an integer `t`, line `t` is the horizontal line between the rows `t - 1` and `t`. A stored
bit is `13436` columns wide: three markers, the storage stack, and three more markers, in slots
of widths `2126, 2126, 2126, 680, 2126, 2126, 2126`; with the bridge to the next stored
bit it is `15562` columns wide. The column `xi P j n` is the left end of stored bit `j` below
the rows in which `n` signals have passed it; every signal moves the stacks that it passes
`27` columns to the left.

The region of a plan consists of a main part and of branches.

* The main part has one interval in every row between the join line of step `0` and the split
  line of the discard. It contains the stored bits of the string, side by side, and the signals
  that have entered and not left. Its left end moves left by `27` on the entry line of a
  signal and right on a split line, where the stored bits that a step removes leave it; its
  right end moves left by `27` on the exit line of a signal and right on a join line, where the
  stored bits that a step creates are added.
* The upper branch of a step holds the stored bits that the step creates, from the top lines
  of their slots down to the join line of the step.
* The lower branch of a step holds the stored bits that the step removes, from the split line
  of the step down to the bottom lines of their slots. It has no slots for bridges: the bridges
  after the removed stored bits end on the split line, so that the lower branch consists of
  one piece of `13436` columns for every removed stored bit, and two such pieces are `2126`
  columns apart.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Lines of the steps -/

/-- The join line of step `i`: the line on which the stored bits that the step creates are
joined to the main part. It lies `54` rows above the line of the marker `0` of the stored bit
`Rb P i` on the level `base P i + 219`; the value is written without a subtraction. -/
def joinLine (P : Plan) (i : Nat) : Int := (base P i + 218) * 2126 + 57402 * Rb P i + 2072

/-- The split line of step `i`: the line on which the stored bits that the step removes are
split off from the main part. It lies `54` rows above the line of the marker `0` of the stored
bit `Lb P (i + 1)` on the level `base P i + 340`; the value is written without a
subtraction. -/
def splitLine (P : Plan) (i : Nat) : Int :=
  (base P i + 339) * 2126 + 57402 * Lb P (i + 1) + 2072

theorem joinLine_eq (P : Plan) (i : Nat) :
    joinLine P i = (base P i + 219) * 2126 + 57402 * Rb P i - 54 := by
  unfold joinLine; omega

theorem splitLine_eq (P : Plan) (i : Nat) :
    splitLine P i = (base P i + 340) * 2126 + 57402 * Lb P (i + 1) - 54 := by
  unfold splitLine; omega

/-! ## The main part -/

/-- The stored bits of the main part in row `y` end before the stored bit `Rrow P y`: this is
`Rb P (i + 1)` for the last step `i` whose join line is at most `y`. -/
def Rrow (P : Plan) (y : Int) : Nat :=
  Rb P ((List.range P.length).countP fun i => joinLine P i ≤ y)

/-- The stored bits of the main part in row `y` begin with the stored bit `Lrow P y`: this is
`Lb P (i + 1)` for the last step `i` whose split line is at most `y`, and `0` if there is no
such step. -/
def Lrow (P : Plan) (y : Int) : Nat :=
  Lb P ((List.range P.length).countP fun i => splitLine P i ≤ y)

/-- The number of signals whose entry line is at most `y`. -/
def nIn (P : Plan) (y : Int) : Nat := (signals P).countP fun s => s.entry ≤ y

/-- The number of signals whose exit line is at most `y`. -/
def nOut (P : Plan) (y : Int) : Nat := (signals P).countP fun s => s.exit ≤ y

/-- The number of signals up to the last guard of step `i`: the signals of level less than
`base P i + 219`. -/
def nMinus (P : Plan) (i : Nat) : Nat := (signals P).countP fun s => s.level < base P i + 219

/-- The number of signals up to the signals of step `i`: the signals of level less than
`base P i + 340`. -/
def nPlus (P : Plan) (i : Nat) : Nat := (signals P).countP fun s => s.level < base P i + 340

/-- The left end of stored bit `j` below the rows in which `n` signals have passed it. -/
def xi (P : Plan) (j n : Nat) : Int := 27 * (10 * P.length + 2) + 15562 * j - 27 * n

/-- The main part: in every row `y` from the join line of step `0` to the row above the split
line of the last step, the columns from `xi P (Lrow P y) (nIn P y)` to the column before
`xi P (Rrow P y) (nOut P y) - 2126`. -/
def mainPart (P : Plan) (c : Cell) : Prop :=
  joinLine P 0 ≤ c.2 ∧ c.2 < splitLine P (P.length - 1) ∧
    xi P (Lrow P c.2) (nIn P c.2) ≤ c.1 ∧ c.1 < xi P (Rrow P c.2) (nOut P c.2) - 2126

/-! ## Slots and branches -/

/-- The first column of a slot, relative to the left end of its stored bit. The slots `0` to
`5` are those of the markers, the slot `6` is the slot of the bridge to the next stored bit,
and the slot `7` is the slot of the storage stack, which lies between the markers `2`
and `3`. -/
def slotOff : Nat → Int
  | 0 => 0
  | 1 => 2126
  | 2 => 4252
  | 3 => 7058
  | 4 => 9184
  | 5 => 11310
  | 6 => 13436
  | _ => 6378

/-- The width of a slot. -/
def slotWidth (q : Nat) : Int := if q = 7 then 680 else 2126

/-- The top line of a slot in an upper branch, relative to the line of the marker `0` on the
level `20` levels below the base level of the step. -/
def slotTop (q : Nat) : Int := if q = 7 then 57467 else dq q

/-- The bottom line of a slot in a lower branch, relative to the line of the marker `0` on
the level `423` levels below the base level of the step: the slot of the storage stack ends
`29` rows below that line, and the slots of the markers end on their lines of the next level.
A lower branch has no slot `6`. The values are written without a subtraction. -/
def slotBot (q : Nat) : Int := if q = 7 then 29 else 2126 + dq q

/-- The top line of the slot `q` of the stored bit `Rb P i + e`, which step `i` creates. -/
def upperTop (P : Plan) (i e q : Nat) : Int :=
  (base P i + 20) * 2126 + 57402 * (Rb P i + e) + slotTop q

/-- The bottom line of the slot `q` of the stored bit `Lb P i + e`, which step `i` removes. -/
def lowerBot (P : Plan) (i e q : Nat) : Int :=
  (base P i + 423) * 2126 + 57402 * (Lb P i + e) + slotBot q

/-- The upper branches: for every step `i` and every stored bit `Rb P i + e` that it creates,
the slots of the six markers and of the storage stack, and the slot of the bridge to the next
stored bit if the step creates that one as well; every slot from its top line down to the row
above the join line of the step. -/
def upperBranch (P : Plan) (c : Cell) : Prop :=
  ∃ i e q, i < P.length ∧ e < creAt P i ∧ q < 8 ∧ (q = 6 → e + 1 < creAt P i) ∧
    xi P (Rb P i + e) (nMinus P i) + slotOff q ≤ c.1 ∧
    c.1 < xi P (Rb P i + e) (nMinus P i) + slotOff q + slotWidth q ∧
    upperTop P i e q ≤ c.2 ∧ c.2 < joinLine P i

/-- The lower branches: for every step `i` and every stored bit `Lb P i + e` that it removes,
the slots of the six markers and of the storage stack, and no slot of a bridge; every slot from
the split line of the step down to the row above its bottom line. -/
def lowerBranch (P : Plan) (c : Cell) : Prop :=
  ∃ i e q, i < P.length ∧ e < remAt P i ∧ q < 8 ∧ q ≠ 6 ∧
    xi P (Lb P i + e) (nPlus P i) + slotOff q ≤ c.1 ∧
    c.1 < xi P (Lb P i + e) (nPlus P i) + slotOff q + slotWidth q ∧
    splitLine P i ≤ c.2 ∧ c.2 < lowerBot P i e q

/-- **The region of a plan**: the main part, the upper branches and the lower branches. -/
def region (P : Plan) (c : Cell) : Prop :=
  mainPart P c ∨ upperBranch P c ∨ lowerBranch P c

end Tiling.Sq3
