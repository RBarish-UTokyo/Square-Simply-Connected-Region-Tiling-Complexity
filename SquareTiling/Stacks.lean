module

public import SquareTiling.Order
public import SquareTiling.Tiles
import Lean.Elab.Tactic.Omega

/-!
# The prescribed stacks

The prescribed stacks of the region of a plan are

* the stacks of `B`'s: `b n` with `n = 7 j + q` is the marker `q` of stored bit `j` for
  `q ≤ 5`, and the bridge between the stored bits `j` and `j + 1` for `q = 6`;
* the storage stacks `c j`;
* the signals `a k`, where `k` is the number of the signal in the list `signals P`.

Each stack has a kind, a first line and a last line, and its lines are the lines between them
that are congruent to them modulo the height of its kind. The first line of a marker or a
storage stack is the top line of its slot in the upper branch of the step that creates its
stored bit, and its last line is the bottom line of its slot in the lower branch of the step
that removes it. A bridge begins on the top line of its slot if one step creates both stored
bits next to it, and otherwise on the join line of the step that creates the right one; it
ends on the split line of the step that removes the left one, since a lower branch has no
slots for bridges. A signal begins on its entry line and ends on its exit line.

The structure `Follows` collects what it means that a labeling of the squares of a tiling
by prescribed stacks follows the stacks; every tiling of the region has such a labeling.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Creators and removers of bits -/

/-- The number of bits that the plan creates. -/
def nBits (P : Plan) : Nat := Rb P P.length

/-- The step that creates bit `j`. -/
def creator (P : Plan) (j : Nat) : Nat := (List.range P.length).countP fun i => Rb P (i + 1) ≤ j

/-- The step that removes bit `j`. -/
def remover (P : Plan) (j : Nat) : Nat := (List.range P.length).countP fun i => Lb P (i + 1) ≤ j

/-- The position of bit `j` among the bits that its creator creates. -/
def ce (P : Plan) (j : Nat) : Nat := j - Rb P (creator P j)

/-- The position of bit `j` among the bits that its remover removes. -/
def re (P : Plan) (j : Nat) : Nat := j - Lb P (remover P j)

theorem countP_range_nat (p : Nat → Bool) (n c : Nat) (hc : c ≤ n) (h1 : ∀ i, i < c → p i = true)
    (h2 : ∀ i, c ≤ i → i < n → p i = false) : (List.range n).countP p = c := by
  induction n generalizing c with
  | zero => simp at hc; simp [hc]
  | succ n ih =>
    rw [List.range_succ, List.countP_append]
    rcases Nat.lt_or_ge n c with h | h
    · have hcn : c = n + 1 := by omega
      subst hcn
      rw [ih n (Nat.le_refl n) (fun i hi => h1 i (by omega)) (fun i hi1 hi2 => by omega)]
      simp [h1 n (by omega)]
    · rw [ih c h h1 (fun i hi1 hi2 => h2 i hi1 (by omega))]
      simp [h2 n h (by omega)]

/-- The creator of a bit creates it. -/
theorem creator_spec (P : Plan) {j : Nat} (hj : j < nBits P) :
    creator P j < P.length ∧ Rb P (creator P j) ≤ j ∧ j < Rb P (creator P j + 1) := by
  obtain ⟨c, hc, h1, h2⟩ := creator_exists P j P.length hj
  have : creator P j = c := by
    unfold creator
    apply countP_range_nat _ _ c (Nat.le_of_lt hc)
    · intro i hi
      have := Rb_mono P (show i + 1 ≤ c by omega)
      simp only [decide_eq_true_eq]; omega
    · intro i hi1 _
      have := Rb_mono P (show c + 1 ≤ i + 1 by omega)
      simp only [decide_eq_false_iff_not]; omega
  rw [this]
  exact ⟨hc, h1, h2⟩

/-- The creator of a bit is the only step that creates it. -/
theorem creator_eq (P : Plan) {j i : Nat} (hi : i < P.length) (h1 : Rb P i ≤ j)
    (h2 : j < Rb P (i + 1)) : creator P j = i := by
  unfold creator
  apply countP_range_nat _ _ i (Nat.le_of_lt hi)
  · intro k hk
    have := Rb_mono P (show k + 1 ≤ i by omega)
    simp only [decide_eq_true_eq]; omega
  · intro k hk1 _
    have := Rb_mono P (show i + 1 ≤ k + 1 by omega)
    simp only [decide_eq_false_iff_not]; omega

/-- The remover of a bit removes it. -/
theorem remover_spec (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    remover P j < P.length ∧ Lb P (remover P j) ≤ j ∧ j < Lb P (remover P j + 1) := by
  have hj' : j < Lb P P.length := by unfold nBits at hj; rw [hP.fin]; exact hj
  obtain ⟨c, hc, h1, h2⟩ := remover_exists P j P.length hj'
  have : remover P j = c := by
    unfold remover
    apply countP_range_nat _ _ c (Nat.le_of_lt hc)
    · intro i hi
      have := Lb_mono P (show i + 1 ≤ c by omega)
      simp only [decide_eq_true_eq]; omega
    · intro i hi1 _
      have := Lb_mono P (show c + 1 ≤ i + 1 by omega)
      simp only [decide_eq_false_iff_not]; omega
  rw [this]
  exact ⟨hc, h1, h2⟩

theorem remover_eq (P : Plan) {j i : Nat} (hi : i < P.length) (h1 : Lb P i ≤ j)
    (h2 : j < Lb P (i + 1)) : remover P j = i := by
  unfold remover
  apply countP_range_nat _ _ i (Nat.le_of_lt hi)
  · intro k hk
    have := Lb_mono P (show k + 1 ≤ i by omega)
    simp only [decide_eq_true_eq]; omega
  · intro k hk1 _
    have := Lb_mono P (show i + 1 ≤ k + 1 by omega)
    simp only [decide_eq_false_iff_not]; omega

/-! ## Stacks -/

/-- A prescribed stack: `b n` a stack of `B`'s, `c j` a storage stack, `a k` a signal. -/
inductive Stk where
  | b (n : Nat)
  | c (j : Nat)
  | a (k : Nat)
  deriving DecidableEq, Repr

/-- The kind of a stack. -/
def Stk.kind : Stk → Kd
  | .b _ => .b
  | .c _ => .c
  | .a _ => .a

/-- The signal number `k` (a default signal if there is none). -/
def sigAt (P : Plan) (k : Nat) : Signal := (signals P)[k]?.getD ⟨0, 0, 0, 0⟩

/-- The number of signals. -/
def nSigs (P : Plan) : Nat := (signals P).length

/-- The stack exists in the region of the plan. -/
def Stk.Valid (P : Plan) : Stk → Prop
  | .b n => n + 1 < 7 * nBits P
  | .c j => j < nBits P
  | .a k => k < nSigs P

/-- The first line of a stack of `B`'s. -/
def firstB (P : Plan) (n : Nat) : Int :=
  if n % 7 = 6 ∧ creator P (n / 7 + 1) ≠ creator P (n / 7) then joinLine P (creator P (n / 7 + 1))
  else upperTop P (creator P (n / 7)) (ce P (n / 7)) (n % 7)

/-- The last line of a stack of `B`'s: a bridge ends on the split line of the step that
removes the stored bit on its left, a marker on the bottom line of its slot. -/
def lastB (P : Plan) (n : Nat) : Int :=
  if n % 7 = 6 then splitLine P (remover P (n / 7))
  else lowerBot P (remover P (n / 7)) (re P (n / 7)) (n % 7)

/-- The first line of a stack. -/
def first (P : Plan) : Stk → Int
  | .b n => firstB P n
  | .c j => upperTop P (creator P j) (ce P j) 7
  | .a k => (sigAt P k).entry

/-- The last line of a stack. -/
def last (P : Plan) : Stk → Int
  | .b n => lastB P n
  | .c j => lowerBot P (remover P j) (re P j) 7
  | .a k => (sigAt P k).exit

/-- The residue of the lines of a stack modulo the height of its kind. A signal of level `m`
has the residue of `20 * m`, since `2126` is congruent to `20` modulo `27`. -/
def phase (P : Plan) : Stk → Int
  | .b n => 57402 * (n / 7 : Nat) + dq (n % 7)
  | .c j => 57402 * j + 18387 + 340 * cls P j
  | .a k => 20 * (sigAt P k).level

/-- The line `t` is a line of the stack: it lies between the first and the last line and is
congruent to them modulo the height. -/
def IsLine (P : Plan) (S : Stk) (t : Int) : Prop :=
  (t - phase P S) % (S.kind.height : Int) = 0 ∧ first P S ≤ t ∧ t ≤ last P S

/-- The stack is present in row `y`: one of its squares covers this row. -/
def Present (P : Plan) (S : Stk) (y : Int) : Prop :=
  S.Valid P ∧ first P S ≤ y ∧ y < last P S

/-- The order of the stacks of one kind from left to right: stacks of `B`'s and storage
stacks by their numbers, signals by decreasing levels. -/
def StkLt : Stk → Stk → Prop
  | .b n, .b n' => n < n'
  | .c j, .c j' => j < j'
  | .a k, .a k' => k' < k
  | _, _ => False

/-- The stored bit to whose upper branch a stack belongs: the bridge between `j` and `j + 1`
is created with `j + 1`. -/
def upBit : Stk → Nat
  | .b n => n / 7 + (if n % 7 = 6 then 1 else 0)
  | .c j => j
  | .a _ => 0

/-- The stored bit to whose lower branch a stack belongs; the bridge between `j` and `j + 1`
ends on the split line of the step that removes `j` and stands in no lower branch. -/
def lowBit : Stk → Nat
  | .b n => n / 7
  | .c j => j
  | .a _ => 0

/-- The stack stands in the main part in row `y`. -/
def IsMain (P : Plan) (y : Int) : Stk → Prop
  | .b n => Lrow P y ≤ n / 7 ∧ n / 7 + (if n % 7 = 6 then 1 else 0) < Rrow P y
  | .c j => Lrow P y ≤ j ∧ j < Rrow P y
  | .a k => nOut P y ≤ k ∧ k < nIn P y

/-- The stack stands in an upper branch in row `y`. -/
def IsUpper (P : Plan) (y : Int) (S : Stk) : Prop :=
  S.kind ≠ .a ∧ Present P S y ∧ y < joinLine P (creator P (upBit S))

/-- The stack stands in a lower branch in row `y`. -/
def IsLower (P : Plan) (y : Int) (S : Stk) : Prop :=
  S.kind ≠ .a ∧ Present P S y ∧ splitLine P (remover P (lowBit S)) ≤ y

/-- The first column of the main interval of row `y`. -/
def mainL (P : Plan) (y : Int) : Int := xi P (Lrow P y) (nIn P y)

/-- The column after the main interval of row `y`. -/
def mainR (P : Plan) (y : Int) : Int := xi P (Rrow P y) (nOut P y) - 2126

/-! ## Following the stacks -/

/-- A labeling `lab` of the squares of a tiling by prescribed stacks follows the stacks.

* Every square has the kind of its stack and begins on a line of it, and it ends at the
  latest on the last line of its stack; in every row in which a stack is present exactly one
  square of the stack covers the row.
* In every row the stacks of one kind stand in their order.
* The stacks of the main part stand in the main interval, those of the upper branches to the
  right of it, those of the lower branches to the left of it.
* A stack whose square ends on a line `t` and goes on stays on the same side of every
  square that crosses `t`.
* A storage stack stands between the outer markers of its stored bit, and in its first and in
  its last row between the markers `2` and `3`.
* A signal is the leftmost stack of the main interval in its first row and the rightmost one
  in its last row. -/
structure Follows (P : Plan) (placed : List PRect) (lab : PRect → Stk) : Prop where
  kind : ∀ r ∈ placed, kindOf r = (lab r).kind
  valid : ∀ r ∈ placed, (lab r).Valid P
  line : ∀ r ∈ placed, IsLine P (lab r) r.y ∧ r.y + r.h ≤ last P (lab r)
  ex : ∀ S y, Present P S y → ∃ r ∈ placed, r.Covers y ∧ lab r = S
  uniq : ∀ r ∈ placed, ∀ r' ∈ placed, ∀ y, r.Covers y → r'.Covers y → lab r = lab r' → r = r'
  order : ∀ r ∈ placed, ∀ r' ∈ placed, ∀ y, r.Covers y → r'.Covers y →
    StkLt (lab r) (lab r') → r.x < r'.x
  main : ∀ r ∈ placed, ∀ y, r.Covers y → IsMain P y (lab r) →
    mainL P y ≤ r.x ∧ r.x + r.w ≤ mainR P y
  upper : ∀ r ∈ placed, ∀ y, r.Covers y → IsUpper P y (lab r) → mainR P y < r.x
  lower : ∀ r ∈ placed, ∀ y, r.Covers y → IsLower P y (lab r) → r.x + r.w < mainL P y
  block : ∀ r ∈ placed, ∀ r' ∈ placed, ∀ c ∈ placed, r.y + r.h = r'.y → lab r = lab r' →
    c.Covers (r'.y - 1) → c.Covers r'.y → (c.x < r.x ↔ c.x < r'.x)
  between : ∀ r ∈ placed, ∀ r' ∈ placed, ∀ y j q, r.Covers y → r'.Covers y → lab r = .c j →
    lab r' = .b (7 * j + q) → q ≤ 5 → (q = 0 → r'.x < r.x) ∧ (q = 5 → r.x < r'.x)
  topF : ∀ r ∈ placed, ∀ r' ∈ placed, ∀ j q, r.Covers (first P (.c j)) →
    r'.Covers (first P (.c j)) → lab r = .c j → lab r' = .b (7 * j + q) → q ≤ 5 →
    (q ≤ 2 → r'.x < r.x) ∧ (3 ≤ q → r.x < r'.x)
  botF : ∀ r ∈ placed, ∀ r' ∈ placed, ∀ j q, r.Covers (last P (.c j) - 1) →
    r'.Covers (last P (.c j) - 1) → lab r = .c j → lab r' = .b (7 * j + q) → q ≤ 5 →
    (q ≤ 2 → r'.x < r.x) ∧ (3 ≤ q → r.x < r'.x)
  entryLeft : ∀ r ∈ placed, ∀ k, lab r = .a k → r.y = first P (.a k) → r.x = mainL P r.y
  exitRight : ∀ r ∈ placed, ∀ k, lab r = .a k → r.y + r.h = last P (.a k) →
    r.x + r.w = mainR P (r.y + r.h - 1)

end Tiling.Sq3
