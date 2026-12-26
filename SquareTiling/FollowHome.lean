module

public import SquareTiling.FollowEvC
import Lean.Elab.Tactic.Omega

/-!
# The homes of the stacks that begin on a line

A stack that begins on line `t` is a signal, whose home is the left end of the main interval of
row `t`; the stack of a slot of an upper branch, whose home is the first column of its slot, at
least `2099` columns right of the main interval in the rows `t - 1` and `t`; or the bridge before the
first stored bit of a step, whose home is the right end of the main interval of row `t - 1`
(`new_home_cases`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem home_uslot {P : Plan} {i e q : Nat} (hs : USlot P i e q) :
    home P (slotStk (Rb P i + e) q) = xi P (Rb P i + e) (nMinus P i) + slotOff q := by
  obtain ⟨hn, hc, _⟩ := creator_of_uslot hs
  obtain ⟨hi, he, hq, h6⟩ := hs
  unfold slotStk
  by_cases h7 : q = 7
  · subst h7
    simp only [ite_true, home, hc]
  · rw [ite_eq_right h7]
    simp only [home, upBit]
    rw [show (7 * (Rb P i + e) + q) / 7 = Rb P i + e by omega,
      show (7 * (Rb P i + e) + q) % 7 = q by omega]
    by_cases h6' : q = 6
    · subst h6'
      have := h6 rfl
      have h1 := Rb_succ P i
      rw [ite_eq_left rfl, creator_eq P hi (j := Rb P i + e + 1) (by omega) (by omega)]
    · rw [ite_eq_right h6', Nat.add_zero, hc]

/-- **The homes of the new stacks.** -/
theorem new_home_cases {P : Plan} (hP : Valid P) {S : Stk} (hS : S.Valid P) {t : Int}
    (h : first P S = t) :
    (∃ k, S = .a k ∧ (sigAt P k).entry = t ∧ home P S = mainL P t) ∨
    (∃ i e q, USlot P i e q ∧ upperTop P i e q = t ∧ S = slotStk (Rb P i + e) q ∧
      home P S = xi P (Rb P i + e) (nMinus P i) + slotOff q ∧ ubX P i ≤ home P S ∧
      mainR P t + 2099 ≤ ubX P i ∧ mainR P (t - 1) + 2099 ≤ ubX P i ∧
      t < splitLine P (P.length - 1)) ∨
    (∃ i, 1 ≤ i ∧ i < P.length ∧ Rb P i < Rb P (i + 1) ∧ joinLine P i = t ∧
      home P S = ubX P i - 2126 ∧ mainR P (t - 1) = ubX P i - 2126) := by
  rcases first_cases hS h with ⟨k, rfl, _, hk⟩ | ⟨i, e, q, hs, rfl, ht⟩ | ⟨i, hi, h1, h2, rfl, ht⟩
  · left
    exact ⟨k, rfl, hk, by simp only [home, hk]⟩
  · right; left
    subst ht
    have hh := home_uslot hs
    obtain ⟨hi, he, hq, h6⟩ := hs
    have hb := slot_bounds q hq
    have hxa := xi_add P (Rb P i) e (nMinus P i)
    have htop := upperTop_ge P i e q hq
    have htj : upperTop P i e q < joinLine P i := by
      rw [upperTop_eq]
      unfold joinLine
      have := creAt_le P i
      have := Rb_succ P i
      push_cast
      omega
    have hl : (base P i + 14) * 2126 + 57402 * Rb P i - 81 ≤ upperTop P i e q - 1 := by
      rw [upperTop_zero] at htop; omega
    have r1 := upper_rows' hi (y := upperTop P i e q) (by omega) htj
    have r2 := upper_rows' hi (y := upperTop P i e q - 1) hl (by omega)
    refine ⟨i, e, q, ⟨hi, he, hq, h6⟩, rfl, rfl, hh, ?_, r1.2, r2.2, ?_⟩
    · rw [hh]; unfold ubX; omega
    · have := joinLine_le P (show i ≤ P.length - 1 by omega)
      have := joinLine_last_lt P hP
      omega
  · right; right
    subst ht
    have hi1 : 1 ≤ i := by
      apply Nat.pos_of_ne_zero
      intro h0
      subst h0
      have : Rb P 0 = 0 := rfl
      omega
    have hc : creator P (Rb P i) = i := creator_eq P hi (Nat.le_refl _) h2
    have hhome : home P (.b (7 * (Rb P i - 1) + 6)) = ubX P i - 2126 := by
      simp only [home, upBit]
      rw [show (7 * (Rb P i - 1) + 6) / 7 = Rb P i - 1 by omega,
        show (7 * (Rb P i - 1) + 6) % 7 = 6 by omega, ite_eq_left rfl,
        show Rb P i - 1 + 1 = Rb P i by omega, hc]
      unfold ubX xi
      simp only [slotOff]
      push_cast
      omega
    refine ⟨i, hi1, hi, h2, rfl, hhome, ?_⟩
    have hR : Rrow P (joinLine P i - 1) = Rb P i := by
      apply Rrow_before P hi
      · intro k hk
        subst hk
        have := joinLine_lt P (show k < k + 1 by omega)
        omega
      · omega
    have hO : nOut P (joinLine P i - 1) = nMinus P i := nOut_join P i (by omega) (by omega)
    unfold mainR ubX
    rw [hR, hO]

end Tiling.Sq3
