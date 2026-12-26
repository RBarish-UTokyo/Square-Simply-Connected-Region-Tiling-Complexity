module

public import SquareTiling.FollowSig
import Lean.Elab.Tactic.Omega

/-!
# The zones of a row of the region

In every row the region consists of at most one lower branch, the main interval and at most one
upper branch, from left to right, separated by columns outside the region: every cell of a lower
branch lies at least `2100` columns left of the main interval, and every cell of an upper branch at
least `2099` columns right of it (`zone`). Inside a branch, a cell of the column range of a slot
lies in the region exactly when the slot is present in its row (`upper_slot_iff`,
`lower_slot_iff`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The left end of the upper branch of step `i`. -/
def ubX (P : Plan) (i : Nat) : Int := xi P (Rb P i) (nMinus P i)

/-- The left end of the lower branch of step `i`. -/
def lbX (P : Plan) (i : Nat) : Int := xi P (Lb P i) (nPlus P i)

theorem xi_add (P : Plan) (j e n : Nat) : xi P (j + e) n = xi P j n + 15562 * e := by
  unfold xi; push_cast; omega

theorem xi_sub (P : Plan) (j n n' : Nat) : xi P j n' = xi P j n + 27 * n - 27 * n' := by
  unfold xi; omega

/-- The slots: offsets, widths, top lines and bottom lines. -/
theorem slot_bounds (q : Nat) (hq : q < 8) :
    0 ≤ slotOff q ∧ slotOff q + slotWidth q ≤ 15562 ∧ (q ≠ 6 → slotOff q + slotWidth q ≤ 13436) ∧
      0 ≤ slotTop q ∧ slotTop q ≤ 57467 ∧ 29 ≤ slotBot q ∧ slotBot q ≤ 59474 ∧
      (slotWidth q = 2126 ∨ slotWidth q = 680) := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [slotOff, slotWidth, slotTop, slotBot, dq]

/-- The slot that contains a column at offset `o` from the left end of its stored bit. -/
def slotOf (o : Int) : Nat :=
  if o < 2126 then 0 else if o < 4252 then 1 else if o < 6378 then 2 else if o < 7058 then 7 else
  if o < 9184 then 3 else if o < 11310 then 4 else if o < 13436 then 5 else 6

theorem slotOf_eq (q : Nat) (hq : q < 8) (o : Int) (h1 : slotOff q ≤ o)
    (h2 : o < slotOff q + slotWidth q) : slotOf o = q := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [slotOff, slotWidth, Nat.reduceEqDiff, ite_false, ite_true] at h1 h2 <;>
    unfold slotOf <;> (repeat' split) <;>
    first | rfl | omega

/-- Two slots of a branch that share a column are equal. -/
theorem slot_unique {e e' q q' : Nat} (hq : q < 8) (hq' : q' < 8) {o : Int}
    (h1 : 15562 * e + slotOff q ≤ o) (h2 : o < 15562 * e + slotOff q + slotWidth q)
    (h3 : 15562 * e' + slotOff q' ≤ o) (h4 : o < 15562 * e' + slotOff q' + slotWidth q') :
    e = e' ∧ q = q' := by
  have b1 := slot_bounds q hq
  have b2 := slot_bounds q' hq'
  have he : e = e' := by omega
  subst he
  refine ⟨rfl, ?_⟩
  rw [← slotOf_eq q hq (o - 15562 * e) (by omega) (by omega),
    ← slotOf_eq q' hq' (o - 15562 * e) (by omega) (by omega)]

theorem upperTop_zero (P : Plan) (i : Nat) :
    upperTop P i 0 0 = (base P i + 20) * 2126 + 57402 * Rb P i := by
  unfold upperTop slotTop dq; simp

theorem upperTop_eq (P : Plan) (i e q : Nat) :
    upperTop P i e q = (base P i + 20) * 2126 + 57402 * (Rb P i + e) + slotTop q := by
  unfold upperTop; rfl

theorem lowerBot_eq (P : Plan) (i e q : Nat) :
    lowerBot P i e q = (base P i + 423) * 2126 + 57402 * (Lb P i + e) + slotBot q := by
  unfold lowerBot; rfl

theorem upperTop_ge (P : Plan) (i e q : Nat) (hq : q < 8) : upperTop P i 0 0 ≤ upperTop P i e q := by
  rw [upperTop_zero, upperTop_eq]
  have := slot_bounds q hq
  push_cast
  omega

/-! ## Upper branches -/

/-- In the rows of the upper branch of step `i`, the main part ends before the stored bit
`Rb P i`, and at least `2099` columns before the left end of the branch. -/
theorem upper_rows {P : Plan} {i : Nat} {y : Int} (hi : i < P.length)
    (h1 : upperTop P i 0 0 ≤ y) (h2 : y < joinLine P i) :
    Rrow P y = Rb P i ∧ mainR P y + 2099 ≤ ubX P i := by
  rw [upperTop_zero] at h1
  have hR : Rrow P y = Rb P i := by
    apply Rrow_before P hi
    · intro k hk
      subst hk
      have := (base_succ P k).1
      have := Rb_mono P (show k ≤ k + 1 by omega)
      unfold joinLine
      omega
    · exact h2
  have hout := nMinus_le_nOut P i (y := y) (by omega)
  refine ⟨hR, ?_⟩
  unfold mainR ubX
  rw [hR, xi_sub P (Rb P i) (nMinus P i) (nOut P y)]
  omega

/-- The facts about a cell of the upper branch of step `i`. -/
theorem upper_facts {P : Plan} {i e q : Nat} {x y : Int} (hi : i < P.length)
    (he : e < creAt P i) (hq : q < 8) (h6 : q = 6 → e + 1 < creAt P i)
    (hx1 : xi P (Rb P i + e) (nMinus P i) + slotOff q ≤ x)
    (hx2 : x < xi P (Rb P i + e) (nMinus P i) + slotOff q + slotWidth q)
    (hy1 : upperTop P i e q ≤ y) (hy2 : y < joinLine P i) :
    ubX P i ≤ x ∧ x < ubX P i + 15562 * creAt P i - 2126 ∧ Rrow P y = Rb P i ∧
      mainR P y + 2099 ≤ ubX P i ∧ upperTop P i 0 0 ≤ y := by
  have hb := slot_bounds q hq
  have hxa := xi_add P (Rb P i) e (nMinus P i)
  have htop : upperTop P i 0 0 ≤ y := Int.le_trans (upperTop_ge P i e q hq) hy1
  have ⟨hR, hR'⟩ := upper_rows hi htop hy2
  refine ⟨by unfold ubX; omega, ?_, hR, ?_, htop⟩
  · unfold ubX
    by_cases h : q = 6
    · have := h6 h; omega
    · have := hb.2.2.1 h; omega
  · exact hR'

/-! ## Lower branches -/

/-- The facts about a cell of the lower branch of step `i`. -/
theorem lower_facts {P : Plan} {i e q : Nat} {x y : Int} (hi : i < P.length)
    (he : e < remAt P i) (hq : q < 8) (h6 : q ≠ 6)
    (hx1 : xi P (Lb P i + e) (nPlus P i) + slotOff q ≤ x)
    (hx2 : x < xi P (Lb P i + e) (nPlus P i) + slotOff q + slotWidth q)
    (hy1 : splitLine P i ≤ y) (hy2 : y < lowerBot P i e q) :
    lbX P i ≤ x ∧ x < lbX P i + 15562 * remAt P i - 2126 ∧ Lrow P y = Lb P (i + 1) ∧
      lbX P i + 15562 * remAt P i - 27 ≤ mainL P y ∧
      y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
  have hb := slot_bounds q hq
  have hxa := xi_add P (Lb P i) e (nPlus P i)
  have hL1 := Lb_succ P i
  have hbot : y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
    unfold lowerBot at hy2
    push_cast at hy2 hL1 ⊢
    omega
  have hL : Lrow P y = Lb P (i + 1) := by
    apply Lrow_split P hi hy1
    intro _
    have := (base_succ P i).1
    have := Lb_mono P (show i + 1 ≤ i + 1 + 1 by omega)
    unfold splitLine
    omega
  have hin := nIn_le_nPlus P i (y := y) (by omega)
  refine ⟨by unfold lbX; omega, ?_, hL, ?_, hbot⟩
  · unfold lbX
    have := hb.2.2.1 h6; omega
  · unfold mainL lbX
    rw [hL, xi_sub P (Lb P (i + 1)) (nPlus P i) (nIn P y), hL1, xi_add]
    omega

/-! ## The zones -/

/-- The main interval of a row of the main part of a valid plan is not empty. -/
theorem mainL_lt_mainR {P : Plan} (hP : Valid P) {y : Int} (h1 : joinLine P 0 ≤ y)
    (h2 : y < splitLine P (P.length - 1)) : mainL P y + 13436 ≤ mainR P y := by
  have hlr := Lrow_lt_Rrow hP h1 h2
  have hio := nOut_le_nIn hP y
  unfold mainL mainR xi
  omega

theorem zone_aux_lower {x a c : Int} (h1 : x < a - 2126) (h2 : a - 27 ≤ c) : x + 2100 ≤ c := by
  omega

/-- **The zones of a row.** A cell of the region lies in a lower branch at least `2100` columns
left of the main interval, in the main interval, or in an upper branch at least `2099` columns right
of the main interval. -/
theorem zone {P : Plan} {x y : Int} (h : region P (x, y)) :
    (lowerBranch P (x, y) ∧ x + 2100 ≤ mainL P y) ∨
    (mainPart P (x, y) ∧ mainL P y ≤ x ∧ x < mainR P y) ∨
    (upperBranch P (x, y) ∧ mainR P y + 2099 ≤ x) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl ⟨h, h.2.2.1, h.2.2.2⟩)
  · refine Or.inr (Or.inr ⟨h, ?_⟩)
    obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
    have hf := upper_facts (x := x) (y := y) hi he hq h6 hx1 hx2 hy1 hy2
    exact Int.le_trans hf.2.2.2.1 hf.1
  · refine Or.inl ⟨h, ?_⟩
    obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
    have hf := lower_facts (x := x) (y := y) hi he hq h6 hx1 hx2 hy1 hy2
    exact zone_aux_lower hf.2.1 hf.2.2.2.1

theorem joinLine_zero_lt (P : Plan) (hP : Valid P) : joinLine P 0 < splitLine P 0 := by
  have h0 := hP.base_zero
  have h01 : Rb P 0 = 0 := rfl
  unfold joinLine splitLine
  rw [h01, h0]
  omega

theorem joinLine_last_lt (P : Plan) (hP : Valid P) :
    joinLine P (P.length - 1) < splitLine P (P.length - 1) := by
  have h2 := hP.two
  have hl := hP.Lb_last
  have h3 := Rb_succ P (P.length - 1)
  have hc := hP.creAt_last
  have hf := hP.fin
  rw [show P.length - 1 + 1 = P.length by omega] at h3
  unfold joinLine splitLine
  rw [show P.length - 1 + 1 = P.length by omega]
  omega

/-- A row that meets a lower branch and an upper branch is a row of the main part. -/
theorem main_of_lower_upper {P : Plan} (hP : Valid P) {i i' : Nat} {y : Int} (hi : i < P.length)
    (h1 : splitLine P i' ≤ y) (h2 : y < joinLine P i) :
    joinLine P 0 ≤ y ∧ y < splitLine P (P.length - 1) := by
  have a1 := splitLine_le P (Nat.zero_le i')
  have a2 := joinLine_le P (show i ≤ P.length - 1 by omega)
  have a3 := joinLine_zero_lt P hP
  have a4 := joinLine_last_lt P hP
  constructor <;> omega

/-- Upper branches of different steps occupy different rows. -/
theorem upper_step_unique {P : Plan} {i i' : Nat} {y : Int} (h1 : upperTop P i 0 0 ≤ y)
    (h2 : y < joinLine P i) (h1' : upperTop P i' 0 0 ≤ y) (h2' : y < joinLine P i') : i = i' := by
  have key : ∀ a b, a < b → upperTop P b 0 0 ≤ y → y < joinLine P a → False := by
    intro a b hab hb ha
    have := base_lt P hab
    have := Rb_mono P (Nat.le_of_lt hab)
    rw [upperTop_zero] at hb
    unfold joinLine at ha
    omega
  rcases Nat.lt_trichotomy i i' with h | h | h
  · exact (key i i' h h1' h2).elim
  · exact h
  · exact (key i' i h h1 h2').elim

/-- Lower branches of different steps occupy different rows. -/
theorem lower_step_unique {P : Plan} {i i' : Nat} {y : Int} (h1 : splitLine P i ≤ y)
    (h2 : y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54) (h1' : splitLine P i' ≤ y)
    (h2' : y < (base P i' + 424) * 2126 + 57402 * Lb P (i' + 1) - 54) : i = i' := by
  have key : ∀ a b, a < b → splitLine P b ≤ y →
      y < (base P a + 424) * 2126 + 57402 * Lb P (a + 1) - 54 → False := by
    intro a b hab hb ha
    have := base_lt P hab
    have := Lb_mono P (show a + 1 ≤ b + 1 by omega)
    unfold splitLine at hb
    omega
  rcases Nat.lt_trichotomy i i' with h | h | h
  · exact (key i i' h h1' h2).elim
  · exact h
  · exact (key i' i h h1 h2').elim

theorem slot_aux_false {x mL mR u : Int} (h1 : x + 2100 ≤ mL) (h2 : mL + 13436 ≤ mR)
    (h3 : mR + 2099 ≤ u) (h4 : u ≤ x) : False := by
  omega

/-- **Cells of a slot of an upper branch.** In a row of the upper branch of step `i`, a cell in
the columns of one of its slots lies in the region exactly if the slot has begun. -/
theorem upper_slot_iff {P : Plan} (hP : Valid P) {i e q : Nat} {x y : Int} (hi : i < P.length)
    (he : e < creAt P i) (hq : q < 8) (h6 : q = 6 → e + 1 < creAt P i)
    (hx1 : xi P (Rb P i + e) (nMinus P i) + slotOff q ≤ x)
    (hx2 : x < xi P (Rb P i + e) (nMinus P i) + slotOff q + slotWidth q)
    (hy1 : upperTop P i 0 0 ≤ y) (hy2 : y < joinLine P i) :
    region P (x, y) ↔ upperTop P i e q ≤ y := by
  constructor
  · intro h
    have hxa := xi_add P (Rb P i) e (nMinus P i)
    have hb := slot_bounds q hq
    have hR : mainR P y + 2099 ≤ ubX P i := (upper_rows hi hy1 hy2).2
    have hux : ubX P i ≤ x := by unfold ubX; omega
    rcases zone h with ⟨hl, hlx⟩ | ⟨_, _, h2⟩ | ⟨hu, _⟩
    · exfalso
      obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hl
      have hm := main_of_lower_upper hP hi hy1' hy2
      exact slot_aux_false hlx (mainL_lt_mainR hP hm.1 hm.2) hR hux
    · exfalso
      exact Int.lt_irrefl _ (Int.lt_of_lt_of_le (Int.lt_of_lt_of_le h2
        (Int.le_trans (Int.le_add_of_nonneg_right (by decide)) hR)) hux)
    · obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hu
      have hf := upper_facts (x := x) (y := y) hi' he' hq' h6' hx1' hx2' hy1' hy2'
      have hii : i = i' := upper_step_unique hy1 hy2 hf.2.2.2.2 hy2'
      subst hii
      have hb' := slot_bounds q' hq'
      have hxa' := xi_add P (Rb P i) e' (nMinus P i)
      clear hf hy2' hR hux h hy1 hy2 h6 h6'
      have hs := slot_unique (e := e) (e' := e') hq hq' (o := x - ubX P i)
        (by unfold ubX; omega) (by unfold ubX; omega) (by unfold ubX; omega)
        (by unfold ubX; omega)
      obtain ⟨rfl, rfl⟩ := hs
      exact hy1'
  · intro h
    exact Or.inr (Or.inl ⟨i, e, q, hi, he, hq, h6, hx1, hx2, h, hy2⟩)

end Tiling.Sq3
