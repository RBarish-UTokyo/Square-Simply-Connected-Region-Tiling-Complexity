module

public import SquareTiling.FollowOrd
import Lean.Elab.Tactic.Omega

/-!
# Cells of the slots of the branches

In a row of the lower branch of step `i`, a cell in the columns of one of its slots lies in the
region exactly if the row lies above the end of the slot (`lower_slot_iff`); in a row near the upper branch
of step `i` (from the exit of the guard before its last guard on), a cell in the columns of one
of its slots lies in the region exactly if the slot has begun (`upper_slot_iff'`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The rows of a lower branch. -/
theorem lower_rows {P : Plan} {i : Nat} (hi : i < P.length) {y : Int} (h1 : splitLine P i ≤ y)
    (h2 : y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54) :
    Lrow P y = Lb P (i + 1) ∧ lbX P i + 15562 * remAt P i - 27 ≤ mainL P y := by
  have hL1 := Lb_succ P i
  have hL : Lrow P y = Lb P (i + 1) := by
    apply Lrow_split P hi h1
    intro _
    have := (base_succ P i).1
    have := Lb_mono P (show i + 1 ≤ i + 1 + 1 by omega)
    unfold splitLine
    omega
  have hin := nIn_le_nPlus P i (y := y) (by omega)
  refine ⟨hL, ?_⟩
  unfold mainL lbX
  rw [hL, xi_sub P (Lb P (i + 1)) (nPlus P i) (nIn P y), hL1, xi_add]
  omega

/-- The rows near an upper branch. -/
theorem upper_rows' {P : Plan} {i : Nat} (hi : i < P.length) {y : Int}
    (h1 : (base P i + 14) * 2126 + 57402 * Rb P i - 81 ≤ y) (h2 : y < joinLine P i) :
    Rrow P y = Rb P i ∧ mainR P y + 2099 ≤ ubX P i := by
  have hR : Rrow P y = Rb P i := by
    apply Rrow_before P hi
    · intro k hk
      subst hk
      have := (base_succ P k).1
      have := Rb_mono P (show k ≤ k + 1 by omega)
      unfold joinLine
      omega
    · exact h2
  have hout := nMinus_le_nOut P i (y := y) h1
  refine ⟨hR, ?_⟩
  unfold mainR ubX
  rw [hR, xi_sub P (Rb P i) (nMinus P i) (nOut P y)]
  omega

/-- **Cells of a slot of a lower branch.** -/
theorem lower_slot_iff {P : Plan} (hP : Valid P) {i e q : Nat} {x y : Int} (hs : LSlot P i e q)
    (hx1 : xi P (Lb P i + e) (nPlus P i) + slotOff q ≤ x)
    (hx2 : x < xi P (Lb P i + e) (nPlus P i) + slotOff q + slotWidth q)
    (hy1 : splitLine P i ≤ y) (hy2 : y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54) :
    region P (x, y) ↔ y < lowerBot P i e q := by
  obtain ⟨hi, he, hq, h6⟩ := hs
  constructor
  · intro h
    have hb := slot_bounds q hq
    have hxa := xi_add P (Lb P i) e (nPlus P i)
    have hr := lower_rows hi hy1 hy2
    have hlx : x < lbX P i + 15562 * remAt P i - 2126 := by
      unfold lbX
      have := hb.2.2.1 h6; omega
    rcases zone h with ⟨hl, _⟩ | ⟨_, h1, _⟩ | ⟨hu, hux⟩
    · obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hl
      have hf := lower_facts (x := x) (y := y) hi' he' hq' h6' hx1' hx2' hy1' hy2'
      have hii : i = i' := lower_step_unique hy1 hy2 hy1' hf.2.2.2.2
      subst hii
      have hb' := slot_bounds q' hq'
      have hxa' := xi_add P (Lb P i) e' (nPlus P i)
      clear hf hlx hr
      have hs := slot_unique (e := e) (e' := e') hq hq' (o := x - lbX P i)
        (by unfold lbX; omega) (by unfold lbX; omega) (by unfold lbX; omega)
        (by unfold lbX; omega)
      obtain ⟨rfl, rfl⟩ := hs
      exact hy2'
    · exfalso; omega
    · exfalso
      obtain ⟨i', -, -, hi', -, -, -, -, -, -, hy2'⟩ := hu
      have hm := main_of_lower_upper hP hi' hy1 hy2'
      have := mainL_lt_mainR hP hm.1 hm.2
      omega
  · intro h
    exact Or.inr (Or.inr ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, h⟩)

/-- **Cells of a slot of an upper branch**, from the exit of the guard before the last guard of
the step on. -/
theorem upper_slot_iff' {P : Plan} (hP : Valid P) {i e q : Nat} {x y : Int} (hs : USlot P i e q)
    (hx1 : xi P (Rb P i + e) (nMinus P i) + slotOff q ≤ x)
    (hx2 : x < xi P (Rb P i + e) (nMinus P i) + slotOff q + slotWidth q)
    (hy1 : (base P i + 14) * 2126 + 57402 * Rb P i - 81 ≤ y) (hy2 : y < joinLine P i) :
    region P (x, y) ↔ upperTop P i e q ≤ y := by
  obtain ⟨hi, he, hq, h6⟩ := hs
  constructor
  · intro h
    have hb := slot_bounds q hq
    have hxa := xi_add P (Rb P i) e (nMinus P i)
    have hR : mainR P y + 2099 ≤ ubX P i := (upper_rows' hi hy1 hy2).2
    have hux : ubX P i ≤ x := by unfold ubX; omega
    rcases zone h with ⟨hl, hlx⟩ | ⟨_, _, h2⟩ | ⟨hu, _⟩
    · exfalso
      obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hl
      have hm := main_of_lower_upper hP hi hy1' hy2
      exact slot_aux_false hlx (mainL_lt_mainR hP hm.1 hm.2) hR hux
    · exfalso; omega
    · obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hu
      have hf := upper_facts (x := x) (y := y) hi' he' hq' h6' hx1' hx2' hy1' hy2'
      have hii : i = i' := by
        rcases Nat.lt_trichotomy i i' with hlt | heq | hlt
        · exfalso
          have := upperTop_ge P i' 0 0 (by omega)
          have := hf.2.2.2.2
          have := base_lt P hlt
          have := Rb_mono P (Nat.le_of_lt hlt)
          rw [upperTop_zero] at *
          unfold joinLine at hy2
          omega
        · exact heq
        · exfalso
          have := base_lt P hlt
          have := Rb_mono P (Nat.le_of_lt hlt)
          unfold joinLine at hy2'
          omega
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
