module

public import SquareTiling.CompleteLines
import Lean.Elab.Tactic.Omega

/-!
# The stacks of the branches

In the upper branch of a step, above its join line, the signals that have passed a stack of a
new bit are exactly the signals up to the last guard of the step (`Ncnt_upper`); in the lower
branch of a step, from its split line on, they are the signals up to the signals of the step
(`Ncnt_lower`). The storage stack of a bit stands in the middle gap or in the inner gap of its
side in the upper branch (`gap_upper`), and in the middle gap or, for a bit on the right, in the
gap `3` in the lower branch (`gap_lower`). No bridge stands in a lower branch: the bridge after
a bit ends on the split line of the step that removes the bit (`lower_stack`).

Hence in a branch every stack of a bit stands in its slot, except that in the gaps `1` and `3`
the storage stack and the marker `2` or `3` have swapped places; the two swapped stacks cover
the same columns as their two slots (`slot_cover`, `slot_in`).
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-! ## Signals before and after a step -/

theorem base_le_of_le (P : Plan) {i k : Nat} (h : i ≤ k) : base P i ≤ base P k := by
  have := base_mono P h; omega

theorem hi_le_of_level {P : Plan} {s : Signal} (hs : s ∈ signals P) {c : Nat}
    (h : s.level < base P c + 219) : s.hi ≤ Rb P c := by
  rcases sig_cases hs with ⟨k, hk, a1, a2, a3, a4, a5⟩ | ⟨i, hi, a1, a2, a3, a4, a5⟩
  · rw [a5]
    rcases Nat.lt_or_ge c (k + 1) with h' | h'
    · have := base_le_of_le P (show c ≤ k by omega); omega
    · exact Rb_mono P h'
  · rw [a4]
    rcases Nat.lt_or_ge c (i + 1) with h' | h'
    · have := base_le_of_le P (show c ≤ i by omega); omega
    · exact Rb_mono P h'

theorem hi_ge_of_level {P : Plan} {s : Signal} (hs : s ∈ signals P) {c : Nat}
    (h : base P c + 219 ≤ s.level) : Rb P (c + 1) ≤ s.hi := by
  rcases sig_cases hs with ⟨k, hk, a1, a2, a3, a4, a5⟩ | ⟨i, hi, a1, a2, a3, a4, a5⟩
  · rw [a5]
    rcases Nat.lt_or_ge (k + 1) (c + 1) with h' | h'
    · have := base_le_of_le P (show k + 1 ≤ c by omega); omega
    · exact Rb_mono P h'
  · rw [a4]
    rcases Nat.lt_or_ge i c with h' | h'
    · have := base_lt P h'; omega
    · exact Rb_mono P (by omega)

theorem lo_le_of_level {P : Plan} {s : Signal} (hs : s ∈ signals P) {r : Nat}
    (h : s.level < base P r + 340) : s.lo ≤ Lb P r := by
  rcases sig_cases hs with ⟨k, hk, a1, a2, a3, a4, a5⟩ | ⟨i, hi, a1, a2, a3, a4, a5⟩
  · rw [a4]
    rcases Nat.lt_or_ge r (k + 1) with h' | h'
    · have := base_le_of_le P (show r ≤ k by omega); omega
    · exact Lb_mono P h'
  · rw [a3]
    rcases Nat.lt_or_ge r i with h' | h'
    · have := base_lt P h'; omega
    · exact Lb_mono P h'

theorem lo_ge_of_level {P : Plan} {s : Signal} (hs : s ∈ signals P) {r : Nat}
    (h : base P r + 340 ≤ s.level) : Lb P (r + 1) ≤ s.lo := by
  rcases sig_cases hs with ⟨k, hk, a1, a2, a3, a4, a5⟩ | ⟨i, hi, a1, a2, a3, a4, a5⟩
  · rw [a4]
    rcases Nat.lt_or_ge (k + 1) (r + 1) with h' | h'
    · have := base_le_of_le P (show k + 1 ≤ r by omega); omega
    · exact Lb_mono P h'
  · rw [a3]
    rcases Nat.lt_or_ge r i with h' | h'
    · exact Lb_mono P h'
    · have := base_le_of_le P h'; omega

/-! ## The number of signals that have passed a stack in a branch -/

/-- In the upper branch of the step that creates a bit, the signals that have passed a stack of
the bit are the signals up to the last guard of the step. -/
theorem Ncnt_upper {P : Plan} (hP : Valid P) (val : Nat → Bool) {j q : Nat} (hj : j < nbits P)
    (hq : q < 8) (h6 : q = 6 → j + 1 < Rb P (crt P j + 1)) {y : Int}
    (hy : y < joinLine P (crt P j)) : Ncnt P val j q y = nMinus P (crt P j) := by
  unfold Ncnt nMinus
  apply countP_decide_congr
  intro s hs
  obtain ⟨c1, c2, c3⟩ := crt_spec P hj
  constructor
  · intro hp
    apply Classical.byContradiction
    intro hl
    have hhi := hi_ge_of_level hs (show base P (crt P j) + 219 ≤ s.level by omega)
    rcases hp with hb | ⟨hlo, _⟩
    · exact not_endsBefore (by omega) (fun h => by have := h6 h; omega) hb
    · have := join_lt_PL hP hs hlo (by omega) val hq
      omega
  · intro hl
    left
    have := hi_le_of_level hs hl
    unfold endsBefore; split <;> omega

/-- In the lower branch of the step that removes a bit, the signals that have passed a stack
of the bit are the signals up to the signals of the step. -/
theorem Ncnt_lower {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {j q : Nat}
    (hj : j < nbits P) (hq : q < 8) {y : Int} (hy : splitLine P (rmv P j) ≤ y) :
    Ncnt P val j q y = nPlus P (rmv P j) := by
  unfold Ncnt nPlus
  apply countP_decide_congr
  intro s hs
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP hj
  have hlh := lo_lt_hi hP hs
  constructor
  · intro hp
    apply Classical.byContradiction
    intro hl
    have hlo := lo_ge_of_level hs (show base P (rmv P j) + 340 ≤ s.level by omega)
    rcases hp with hb | ⟨hlo', _⟩
    · exact not_endsBefore (by omega) (fun _ => by omega) hb
    · omega
  · intro hl
    have hlo := lo_le_of_level hs hl
    by_cases hb : endsBefore s j q
    · exact Or.inl hb
    · right
      refine ⟨by omega, ?_⟩
      have hhi : j < s.hi := by unfold endsBefore at hb; split at hb <;> omega
      have := PL_lt_split hP hv hs (by omega) hhi hq
      omega

/-! ## The gap of the storage stack in a branch -/

theorem gap_upper {P : Plan} (val : Nat → Bool) {j : Nat} (hj : j < nbits P)
    {y : Int} (hy : y < joinLine P (crt P j)) :
    (y < chg1 P val j ∧ gapAt P val j y = 2) ∨
      (chg1 P val j ≤ y ∧ gapAt P val j y = gIn P val j) := by
  have c2 := (crt_spec P hj).2.1
  have h2 : y < chg2 P val j := by
    unfold chg2 lam bC
    unfold joinLine at hy
    cases isRight P val j <;> simp only [dq, Bool.false_eq_true, ↓reduceIte] <;> omega
  unfold gapAt
  by_cases h1 : y < chg1 P val j
  · left; exact ⟨h1, by rw [ite_eq_left h1]⟩
  · right; exact ⟨by omega, by rw [ite_eq_right h1, ite_eq_left h2]⟩

theorem gap_lower {P : Plan} (hP : Valid P) (val : Nat → Bool) {j : Nat} (hj : j < nbits P)
    {y : Int} (hy : splitLine P (rmv P j) ≤ y) :
    (chg4 P val j ≤ y ∧ gapAt P val j y = 2) ∨
      (y < chg4 P val j ∧ isRight P val j = true ∧ gapAt P val j y = 3) := by
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP hj
  obtain ⟨o1, o2, o3⟩ := chg_order hP val hj
  have h3 : chg3 P val j ≤ y := by
    unfold chg3 lam bR
    unfold splitLine at hy
    cases isRight P val j <;> simp only [dq, Bool.false_eq_true, ↓reduceIte] <;> omega
  unfold gapAt
  rw [ite_eq_right (show ¬ y < chg1 P val j by omega), ite_eq_right (show ¬ y < chg2 P val j by omega),
    ite_eq_right (show ¬ y < chg3 P val j by omega)]
  by_cases h4 : y < chg4 P val j
  · right
    rw [ite_eq_left h4]
    cases hr : isRight P val j
    · exfalso
      unfold chg4 lam bR at h4
      unfold splitLine at hy
      simp only [hr, Bool.false_eq_true, ↓reduceIte, dq] at h4
      omega
    · exact ⟨h4, rfl, by unfold gIn; simp only [hr, ↓reduceIte]⟩
  · left; exact ⟨by omega, by rw [ite_eq_right h4]⟩

/-! ## Slots and stacks of a bit -/

theorem off_slot_two : ∀ q, q < 8 → off q 2 = slotOff q := by decide

theorem off_slot_one : ∀ q, q < 8 → q ≠ 2 → q ≠ 7 → off q 1 = slotOff q := by decide

theorem off_slot_three : ∀ q, q < 8 → q ≠ 3 → q ≠ 7 → off q 3 = slotOff q := by decide

theorem off_disj : ∀ q, q < 8 → ∀ q', q' < 8 → ∀ g, g < 5 → q ≠ q' →
    off q g + wid q ≤ off q' g ∨ off q' g + wid q' ≤ off q g := by decide

theorem off_range : ∀ q, q < 8 → ∀ g, g < 5 →
    0 ≤ off q g ∧ off q g + wid q ≤ 15562 ∧ (q ≠ 6 → off q g + wid q ≤ 13436) := by decide

theorem slot_vals : slotOff 2 = 4252 ∧ slotWidth 2 = 2126 ∧ slotOff 3 = 7058 ∧
    slotWidth 3 = 2126 ∧ slotOff 7 = 6378 ∧ slotWidth 7 = 680 ∧ off 7 1 = 4252 ∧
    off 2 1 = 4932 ∧ off 3 3 = 6378 ∧ off 7 3 = 8504 ∧ wid 2 = 2126 ∧ wid 3 = 2126 ∧
    wid 7 = 680 := by decide

/-- **The stacks of a bit cover its slots.** In the gaps `1`, `2` and `3`, the columns of the
slot `q'` lie in the stack `q'` or in one of two swapped stacks, which are not bridges. -/
theorem slot_cover {g q' : Nat} (hg : g = 1 ∨ g = 2 ∨ g = 3) (hq' : q' < 8) {t : Int}
    (h1 : slotOff q' ≤ t) (h2 : t < slotOff q' + slotWidth q') :
    ∃ q, q < 8 ∧ (q = q' ∨ (g ≠ 2 ∧ q ≠ 6 ∧ q' ≠ 6)) ∧ off q g ≤ t ∧ t < off q g + wid q := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := slot_vals
  have hw : wid q' = slotWidth q' := rfl
  rcases hg with rfl | rfl | rfl
  · by_cases hp : q' = 2 ∨ q' = 7
    · have ht : 4252 ≤ t ∧ t < 7058 := by rcases hp with rfl | rfl <;> omega
      by_cases h3 : t < 4932
      · exact ⟨7, by decide, Or.inr ⟨by decide, by decide, by omega⟩, by omega, by omega⟩
      · exact ⟨2, by decide, Or.inr ⟨by decide, by decide, by omega⟩, by omega, by omega⟩
    · have := off_slot_one q' hq' (by omega) (by omega)
      exact ⟨q', hq', Or.inl rfl, by omega, by omega⟩
  · have := off_slot_two q' hq'
    exact ⟨q', hq', Or.inl rfl, by omega, by omega⟩
  · by_cases hp : q' = 3 ∨ q' = 7
    · have ht : 6378 ≤ t ∧ t < 9184 := by rcases hp with rfl | rfl <;> omega
      by_cases h3 : t < 8504
      · exact ⟨3, by decide, Or.inr ⟨by decide, by decide, by omega⟩, by omega, by omega⟩
      · exact ⟨7, by decide, Or.inr ⟨by decide, by decide, by omega⟩, by omega, by omega⟩
    · have := off_slot_three q' hq' (by omega) (by omega)
      exact ⟨q', hq', Or.inl rfl, by omega, by omega⟩

/-- **The stacks of a bit lie in its slots.** -/
theorem slot_in {g q : Nat} (hg : g = 1 ∨ g = 2 ∨ g = 3) (hq : q < 8) {t : Int}
    (h1 : off q g ≤ t) (h2 : t < off q g + wid q) :
    ∃ q', q' < 8 ∧ (q' = q ∨ (g ≠ 2 ∧ q ≠ 6 ∧ q' ≠ 6)) ∧ slotOff q' ≤ t ∧
      t < slotOff q' + slotWidth q' := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := slot_vals
  have hw : wid q = slotWidth q := rfl
  rcases hg with rfl | rfl | rfl
  · by_cases hp : q = 2 ∨ q = 7
    · have ht : 4252 ≤ t ∧ t < 7058 := by rcases hp with rfl | rfl <;> omega
      by_cases h3 : t < 6378
      · exact ⟨2, by decide, Or.inr ⟨by decide, by omega, by decide⟩, by omega, by omega⟩
      · exact ⟨7, by decide, Or.inr ⟨by decide, by omega, by decide⟩, by omega, by omega⟩
    · have := off_slot_one q hq (by omega) (by omega)
      exact ⟨q, hq, Or.inl rfl, by omega, by omega⟩
  · have := off_slot_two q hq
    exact ⟨q, hq, Or.inl rfl, by omega, by omega⟩
  · by_cases hp : q = 3 ∨ q = 7
    · have ht : 6378 ≤ t ∧ t < 9184 := by rcases hp with rfl | rfl <;> omega
      by_cases h3 : t < 7058
      · exact ⟨7, by decide, Or.inr ⟨by decide, by omega, by decide⟩, by omega, by omega⟩
      · exact ⟨3, by decide, Or.inr ⟨by decide, by omega, by decide⟩, by omega, by omega⟩
    · have := off_slot_three q hq (by omega) (by omega)
      exact ⟨q, hq, Or.inl rfl, by omega, by omega⟩

/-! ## First and last lines in the branches -/

theorem slotTop_bounds (q : Nat) : 0 ≤ slotTop q ∧ slotTop q ≤ 57467 := by
  have := dq_bounds q
  unfold slotTop; split <;> omega

theorem slotBot_bounds (q : Nat) : 29 ≤ slotBot q ∧ slotBot q ≤ 59474 := by
  have := dq_bounds q
  unfold slotBot; split <;> omega

theorem slotBot_le : ∀ q, q < 8 → q ≠ 6 → slotBot q ≤ 57314 := by decide

theorem firstB_up (P : Plan) {j q : Nat} (h : q = 6 → crt P (j + 1) = crt P j) :
    firstB P j q = upperTop P (crt P j) (j - Rb P (crt P j)) q := by
  unfold firstB
  by_cases hq : q = 6
  · subst hq; rw [ite_eq_left rfl, ite_eq_left (h rfl)]
  · rw [ite_eq_right hq]

theorem lastB_low (P : Plan) {j q : Nat} (hq : q ≠ 6) :
    lastB P j q = lowerBot P (rmv P j) (j - Lb P (rmv P j)) q := by
  unfold lastB
  rw [ite_eq_right hq]

theorem upperTop_lt_chg1 (P : Plan) (val : Nat → Bool) {j : Nat} (hj : j < nbits P) (q : Nat) :
    upperTop P (crt P j) (j - Rb P (crt P j)) q < chg1 P val j := by
  have c2 := (crt_spec P hj).2.1
  have := slotTop_bounds q
  unfold upperTop chg1 lam bC
  cases isRight P val j <;> simp only [dq, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> omega

theorem chg4_lt_lowerBot {P : Plan} (hP : Valid P) (val : Nat → Bool) {j : Nat}
    (hj : j < nbits P) (hr : isRight P val j = true) (q : Nat) :
    chg4 P val j < lowerBot P (rmv P j) (j - Lb P (rmv P j)) q := by
  have r2 := (rmv_spec P hP hj).2.1
  have := slotBot_bounds q
  unfold lowerBot chg4 lam bR
  simp only [hr, dq, ↓reduceIte]
  push_cast
  omega

theorem posB_eq_xi (P : Plan) (val : Nat → Bool) (j q : Nat) (y : Int) :
    posB P val j q y = xi P j (Ncnt P val j q y) + off q (gapAt P val j y) := by
  unfold posB xi; omega

/-! ## The stacks of the upper branch of a step -/

/-- A stack of a bit that is present in a row above the join line of the step that creates
the bit belongs to the upper branch of that step. -/
theorem upper_stack {P : Plan} (hP : Valid P) (val : Nat → Bool) {j q : Nat}
    (hst : isStack P j q) {y : Int} (hf : firstB P j q ≤ y) (hy : y < joinLine P (crt P j)) :
    crt P j < P.length ∧ Rb P (crt P j) ≤ j ∧ j < Rb P (crt P j + 1) ∧
      (q = 6 → crt P (j + 1) = crt P j ∧ j + 1 < Rb P (crt P j + 1)) ∧
      topLine P (crt P j) ≤ y ∧ joinCount P y = crt P j ∧ y < lastB P j q ∧
      Ncnt P val j q y = nMinus P (crt P j) ∧
      ((y < chg1 P val j ∧ gapAt P val j y = 2) ∨
        (chg1 P val j ≤ y ∧ gapAt P val j y = gIn P val j)) := by
  obtain ⟨hj, hq, h6⟩ := hst
  obtain ⟨c1, c2, c3⟩ := crt_spec P hj
  have hord := bC_add_le_bR hP hj
  have hb6 : q = 6 → crt P (j + 1) = crt P j ∧ j + 1 < Rb P (crt P j + 1) := by
    intro hq6
    subst hq6
    have hj1 := h6 rfl
    obtain ⟨s1, s2⟩ := crt_succ P hj1
    have he : crt P (j + 1) = crt P j := by
      apply Classical.byContradiction
      intro hne
      have hf' : firstB P j 6 = joinLine P (crt P (j + 1)) := by
        unfold firstB; rw [ite_eq_left rfl, ite_eq_right hne]
      have := joinLine_le P s1
      omega
    refine ⟨he, ?_⟩
    have := (crt_spec P hj1).2.2
    rw [he] at this
    exact this
  have htop : topLine P (crt P j) ≤ y := by
    have hT := slotTop_bounds q
    rw [firstB_up P (fun h => (hb6 h).1)] at hf
    unfold upperTop at hf
    unfold topLine
    push_cast at hf
    omega
  have hlast : y < lastB P j q := by
    have hy' := hy
    unfold joinLine at hy'
    unfold bC at hord
    by_cases hq6 : q = 6
    · subst hq6
      obtain ⟨w, hw, w1, _⟩ := lastB_six P hP (h6 rfl)
      rw [hw, show lam j 6 w = w * 2126 + 57402 * j + 57348 from rfl]
      omega
    · rw [lastB_eq P hP hj hq6]
      have := slotBot_bounds q
      omega
  refine ⟨c1, c2, c3, hb6, htop, joinCount_of_upper c1 (by omega) hy, hlast,
    Ncnt_upper hP val hj hq (fun h => (hb6 h).2) hy, gap_upper val hj hy⟩

/-- A stack of a bit that is present in a row from the split line of the step that removes the
bit on belongs to the lower branch of that step; it is not a bridge, since the bridge after the
bit ends on that split line. -/
theorem lower_stack {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {j q : Nat}
    (hst : isStack P j q) {y : Int} (hl : y < lastB P j q) (hy : splitLine P (rmv P j) ≤ y) :
    rmv P j < P.length ∧ Lb P (rmv P j) ≤ j ∧ j < Lb P (rmv P j + 1) ∧ q ≠ 6 ∧
      y < botLine P (rmv P j) ∧ splitCount P y = rmv P j + 1 ∧ firstB P j q ≤ y ∧
      Ncnt P val j q y = nPlus P (rmv P j) ∧
      ((chg4 P val j ≤ y ∧ gapAt P val j y = 2) ∨
        (y < chg4 P val j ∧ isRight P val j = true ∧ gapAt P val j y = 3)) := by
  obtain ⟨hj, hq, h6⟩ := hst
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP hj
  have hord := bC_add_le_bR hP hj
  have hq6 : q ≠ 6 := by
    rintro rfl
    have hl' : lastB P j 6 = splitLine P (rmv P j) := by
      unfold lastB; rw [ite_eq_left rfl]
    omega
  have hbot : y < botLine P (rmv P j) := by
    have hB' : slotBot q ≤ 57314 := slotBot_le q hq hq6
    rw [lastB_low P hq6] at hl
    unfold lowerBot at hl
    unfold botLine
    push_cast at hl
    omega
  have hfirst : firstB P j q ≤ y := by
    rw [firstB_eq P hj hq6]
    have := slotTop_bounds q
    have hy' := hy
    unfold splitLine at hy'
    unfold bR at hord
    omega
  refine ⟨r1, r2, r3, hq6, hbot, splitCount_of_lower r1 hy (by omega), hfirst,
    Ncnt_lower hP hv hj hq hy, gap_lower hP val hj hy⟩

end Tiling.Sq3.Complete
