module

public import SquareTiling.FollowCases
import Lean.Elab.Tactic.Omega

/-!
# The invariant of the induction over the rows

The invariant `Inv P L y` of row `y` says that the squares of row `y` have correct labels
(`RowOK`), that every square begins on a line of its stack, that the stacks of the main part
stand in the main interval, those of upper branches right of it and those of lower branches left
of it (`Loc`), that every storage stack stands between the outer markers of its stored bit, and
that while an upper branch is filled every stack of it stands exactly at its home column, the
first column of its slot.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The location of the square `r` of the stack `S` in row `y`. -/
def Loc (P : Plan) (y : Int) (S : Stk) (r : PRect) : Prop :=
  (IsMain P y S → mainL P y ≤ r.x ∧ r.x + r.w ≤ mainR P y) ∧
  (IsUpper P y S → mainR P y < r.x) ∧ (IsLower P y S → r.x + r.w < mainL P y)

/-- The line from which on the upper branch of step `i` is no longer being filled. -/
def fillEnd (P : Plan) (i : Nat) : Int := (base P i + 75) * 2126 + 57402 * Rb P i

/-- The home column of a stack: for a signal the left end of the main interval on its entry
line, for the other stacks the first column of their slot in the upper branch of the step that
creates them (for the bridge before the first stored bit of a step, the column of the bridge
slot between the main interval and the upper branch). -/
def home (P : Plan) : Stk → Int
  | .a k => mainL P (sigAt P k).entry
  | .b n => xi P (n / 7) (nMinus P (creator P (upBit (.b n)))) + slotOff (n % 7)
  | .c j => xi P j (nMinus P (creator P j)) + slotOff 7

/-- **The invariant of row `y`.** -/
structure Inv (P : Plan) (L : List PRect) (y : Int) : Prop where
  row : RowOK P L y
  line : ∀ r ∈ L, r.Covers y → IsLine P (labOf P L r) r.y
  loc : ∀ r ∈ L, r.Covers y → Loc P y (labOf P L r) r
  betw : ∀ r ∈ L, ∀ r' ∈ L, r.Covers y → r'.Covers y → ∀ j q, labOf P L r = .c j →
    labOf P L r' = .b (7 * j + q) → q ≤ 5 → (q = 0 → r'.x < r.x) ∧ (q = 5 → r.x < r'.x)
  exact : ∀ r ∈ L, r.Covers y → IsUpper P y (labOf P L r) →
    y < fillEnd P (creator P (upBit (labOf P L r))) → r.x = home P (labOf P L r)

/-! ## Zones of the stacks -/

/-- A present stack stands in a lower branch, in the main part, or in an upper branch. -/
theorem zone_stack {P : Plan} (hP : Valid P) {S : Stk} {y : Int} (h : Present P S y) :
    IsLower P y S ∨ IsMain P y S ∨ IsUpper P y S := by
  cases S with
  | a k =>
    right; left
    have hk : k < nSigs P := h.1
    exact (isMain_signal_iff P hk y).mpr ((present_signal_iff P hk y).mp h)
  | c j =>
    have hj : j < nBits P := h.1
    by_cases hu : y < joinLine P (creator P j)
    · exact Or.inr (Or.inr ⟨by simp [Stk.kind], h, hu⟩)
    · by_cases hl : splitLine P (remover P j) ≤ y
      · exact Or.inl ⟨by simp [Stk.kind], h, hl⟩
      · exact Or.inr (Or.inl ((isMain_storage_iff P hP hj y).mpr ⟨by omega, by omega⟩))
  | b n =>
    have hn : n + 1 < 7 * nBits P := h.1
    by_cases hu : y < joinLine P (creator P (upBit (.b n)))
    · exact Or.inr (Or.inr ⟨by simp [Stk.kind], h, hu⟩)
    · by_cases hl : splitLine P (remover P (lowBit (.b n))) ≤ y
      · exact Or.inl ⟨by simp [Stk.kind], h, hl⟩
      · right; left
        simp only [upBit, lowBit] at hu hl
        have hj : n / 7 < nBits P := by omega
        have hj' : n / 7 + (if n % 7 = 6 then 1 else 0) < nBits P := by split <;> omega
        exact ⟨(Lrow_le_iff P hP hj y).mpr (by omega),
          (lt_Rrow_iff P hj' y).mpr (by omega)⟩

/-- No upper branch exists in a row of a lower branch outside the main part. -/
theorem isLower_row {P : Plan} {S : Stk} {y : Int} (h : IsLower P y S) :
    splitLine P 0 ≤ y := by
  obtain ⟨_, _, h3⟩ := h
  exact Int.le_trans (splitLine_le P (Nat.zero_le _)) h3

theorem isUpper_row {P : Plan} (hP : Valid P) {S : Stk} {y : Int} (h : IsUpper P y S) :
    y < splitLine P (P.length - 1) := by
  obtain ⟨hk, ⟨hv, _, _⟩, h3⟩ := h
  have hc : creator P (upBit S) < P.length := by
    cases S with
    | a k => simp [Stk.kind] at hk
    | b n =>
      unfold Stk.Valid at hv
      exact (creator_spec P (j := upBit (.b n)) (by simp only [upBit]; split <;> omega)).1
    | c j => exact (creator_spec P hv).1
  have := joinLine_le P (show creator P (upBit S) ≤ P.length - 1 by omega)
  have := joinLine_last_lt P hP
  omega

/-- The square of a cell of the main interval belongs to a stack of the main part. -/
theorem lab_main {P : Plan} (hP : Valid P) {L : List PRect} {y : Int} (I : Inv P L y)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers y) (h1 : mainL P y ≤ r.x) (h2 : r.x < mainR P y) :
    IsMain P y (labOf P L r) := by
  have hp := (I.row.rank r hr hc).present
  obtain ⟨l1, l2, l3⟩ := I.loc r hr hc
  rcases zone_stack hP hp with h | h | h
  · have := l3 h; omega
  · exact h
  · have := l2 h; omega

/-- The square of a cell of a lower branch belongs to a stack of a lower branch. -/
theorem lab_lower {P : Plan} (hP : Valid P) {L : List PRect} {y : Int} (I : Inv P L y)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers y) (h : lowerBranch P (r.x, y)) :
    IsLower P y (labOf P L r) := by
  have hp := (I.row.rank r hr hc).present
  obtain ⟨l1, l2, l3⟩ := I.loc r hr hc
  obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  have hf := lower_facts (x := r.x) (y := y) hi he hq h6 hx1 hx2 hy1 hy2
  rcases zone_stack hP hp with h | h | h
  · exact h
  · have := (l1 h).1; omega
  · have hrow := isUpper_row hP h
    have hm1 : joinLine P 0 ≤ y := by
      have := joinLine_zero_lt P hP
      have := splitLine_le P (Nat.zero_le i)
      omega
    have := mainL_lt_mainR hP hm1 hrow
    have := l2 h
    omega

/-- The square of a cell of an upper branch belongs to a stack of an upper branch. -/
theorem lab_upper {P : Plan} (hP : Valid P) {L : List PRect} {y : Int} (I : Inv P L y)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers y) (h : upperBranch P (r.x, y)) :
    IsUpper P y (labOf P L r) := by
  have hp := (I.row.rank r hr hc).present
  obtain ⟨l1, l2, l3⟩ := I.loc r hr hc
  obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  have hf := upper_facts (x := r.x) (y := y) hi he hq h6 hx1 hx2 hy1 hy2
  rcases zone_stack hP hp with h | h | h
  · have hrow := isLower_row h
    have hm1 : joinLine P 0 ≤ y := by
      have := joinLine_zero_lt P hP
      omega
    have hm2 : y < splitLine P (P.length - 1) := by
      have := joinLine_le P (show i ≤ P.length - 1 by omega)
      have := joinLine_last_lt P hP
      omega
    have := mainL_lt_mainR hP hm1 hm2
    have := l3 h
    have := hf.2.2.2.1
    have := hf.1
    omega
  · have := (l1 h).2
    have := hf.2.2.2.1
    have := hf.1
    omega
  · exact h

end Tiling.Sq3
