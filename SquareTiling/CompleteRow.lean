module

public import SquareTiling.CompleteBranch
import Lean.Elab.Tactic.Omega

/-!
# The stacks of a row

A stack of a bit that is present in a row belongs to the upper branch of the step that creates
the bit (above its join line), to the lower branch of the step that removes it (from its split
line on), or to the main part. In the main part it is the stack of a place of the frame
(`main_place_of_stack`); conversely the stack of every place of the frame is present
(`main_stack`). Every present signal lies in a row of the main part (`present_main`).

In a branch, the stacks of the bits cover the slots of the branch (`upper_cover`,
`lower_cover`) and lie in them (`upper_in`, `lower_in`); a lower branch has neither slots nor
stacks of bridges. The stacks lie to the right of the main interval in an upper branch
(`upper_left`) and to its left in a lower branch (`lower_right`).
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-! ## Signals lie in rows of the main part -/

theorem level_lt_last {P : Plan} (hP : Valid P) {s : Signal} (hs : s ∈ signals P) :
    s.level < base P (P.length - 1) + 219 := by
  rcases sig_cases hs with ⟨k, hk, a1, a2, a3, a4, a5⟩ | ⟨i, hi, a1, a2, a3, a4, a5⟩
  · have := base_le_of_le P (show k + 1 ≤ P.length - 1 by omega); omega
  · rcases Nat.lt_or_ge i (P.length - 1) with h | h
    · have := base_lt P h; omega
    · exfalso
      rw [show i = P.length - 1 by omega, stepSigs_dis hP.last] at a5
      exact a5 rfl

/-- Every present signal lies in a row of the main part. -/
theorem present_main {P : Plan} (hP : Valid P) {s : Signal} (hs : s ∈ signals P) {y : Int}
    (hp : Present s y) : MainRow P y := by
  obtain ⟨hp1, hp2⟩ := hp
  have h1 : joinLine P 0 < s.entry := by
    have hb := hP.base_zero
    unfold joinLine Signal.entry
    rw [hb, Rb_zero]
    rcases sig_cases hs with ⟨k, hk, a1, a2, a3, a4, a5⟩ | ⟨i, hi, a1, a2, a3, a4, a5⟩
    · omega
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, stepSigs_zero hP] at a5; exact absurd rfl a5
      · have := base_lt P h0; omega
  have h2 := exit_lt_join hs (P.length - 1) (level_lt_last hP hs)
  have h3 := joinLine_lt_splitLast hP (show P.length - 1 < P.length by have := hP.two; omega)
  exact ⟨by omega, by omega⟩

/-! ## First and last lines of the stacks of the main part -/

theorem firstB_le_main {P : Plan} {j q : Nat} (hst : isStack P j q) {y : Int}
    (h1 : joinLine P (crt P j) ≤ y) (h2 : q = 6 → joinLine P (crt P (j + 1)) ≤ y) :
    firstB P j q ≤ y := by
  obtain ⟨hj, hq, h6⟩ := hst
  obtain ⟨c1, c2, c3⟩ := crt_spec P hj
  have hc := Rb_succ P (crt P j)
  have hcr := creAt_le P (crt P j)
  by_cases hq6 : q = 6 ∧ crt P (j + 1) ≠ crt P j
  · obtain ⟨rfl, hne⟩ := hq6
    have : firstB P j 6 = joinLine P (crt P (j + 1)) := by
      unfold firstB; rw [ite_eq_left rfl, ite_eq_right hne]
    rw [this]; exact h2 rfl
  · rw [firstB_up P (fun h => by omega)]
    have := slotTop_bounds q
    unfold upperTop
    unfold joinLine at h1
    push_cast
    omega

theorem split_le_lastB {P : Plan} (hP : Valid P) {j q : Nat} (hst : isStack P j q) :
    splitLine P (rmv P j) ≤ lastB P j q := by
  obtain ⟨hj, hq, h6⟩ := hst
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP hj
  have hl := Lb_succ P (rmv P j)
  have hr := remAt_le P (rmv P j)
  by_cases hq6 : q = 6
  · subst hq6
    have : lastB P j 6 = splitLine P (rmv P j) := by
      unfold lastB; rw [ite_eq_left rfl]
    rw [this]; exact Int.le_refl _
  · rw [lastB_low P hq6]
    have := slotBot_bounds q
    unfold lowerBot splitLine
    push_cast
    omega

/-- The stack of a place of the frame of a row of the main part is present in the row. -/
theorem main_stack {P : Plan} (hP : Valid P) {val : Nat → Bool} {y : Int} {Φ : Nat} (h1 : 8 * Lrow P y ≤ Φ) (h2 : Φ < 8 * Rrow P y - 1) :
    isStack P (Φ / 8) (fs P val Φ y) ∧ firstB P (Φ / 8) (fs P val Φ y) ≤ y ∧
      y < lastB P (Φ / 8) (fs P val Φ y) ∧ joinLine P (crt P (Φ / 8)) ≤ y ∧
      y < splitLine P (rmv P (Φ / 8)) := by
  have hR := Rrow_lt_nbits_or (P := P) y
  have hj : Φ / 8 < nbits P := by omega
  have hst : isStack P (Φ / 8) (fs P val Φ y) :=
    ⟨hj, fs_lt P val Φ y, fun h => by rw [fs_six] at h; omega⟩
  have hjoin := joinLine_crt_le (P := P) (show Φ / 8 < Rrow P y by omega) hj
  have hsplit := lt_splitLine_rmv hP (show Lrow P y ≤ Φ / 8 by omega) hj
  refine ⟨hst, firstB_le_main hst hjoin ?_, ?_, hjoin, hsplit⟩
  · intro h
    rw [fs_six] at h
    exact joinLine_crt_le (P := P) (show Φ / 8 + 1 < Rrow P y by omega) (by omega)
  · have := split_le_lastB hP hst; omega

theorem rankOf_lt (q g : Nat) (hg : g ≤ 4) (hq : q < 8) : rankOf q g < 8 := by
  unfold rankOf; (repeat' split) <;> omega

/-- A present stack of a bit between the join line of its creating step and the split line of
its removing step is the stack of a place of the frame. -/
theorem main_place_of_stack {P : Plan} (hP : Valid P) (val : Nat → Bool) {j q : Nat}
    (hst : isStack P j q) {y : Int} (hf : firstB P j q ≤ y) (h1 : joinLine P (crt P j) ≤ y)
    (h2 : y < splitLine P (rmv P j)) :
    MainRow P y ∧ 8 * Lrow P y ≤ 8 * j + rankOf q (gapAt P val j y) ∧
      8 * j + rankOf q (gapAt P val j y) < 8 * Rrow P y - 1 ∧
      (8 * j + rankOf q (gapAt P val j y)) / 8 = j ∧
      fs P val (8 * j + rankOf q (gapAt P val j y)) y = q := by
  obtain ⟨hj, hq, h6⟩ := hst
  have hm : MainRow P y := by
    have := joinLine_le P (Nat.zero_le (crt P j))
    have := splitLine_le P (show rmv P j ≤ P.length - 1 by
      have := (rmv_spec P hP hj).1; omega)
    exact ⟨by omega, by omega⟩
  have hL : Lrow P y ≤ j := by
    apply Nat.le_of_not_lt
    intro h
    have := splitLine_rmv_le hP h
    omega
  have hR : j < Rrow P y := by
    apply Nat.lt_of_not_le
    intro h
    have := lt_joinLine_crt h hj
    omega
  have hg := gapAt_le P val j y
  have hR6 : q = 6 → j + 1 < Rrow P y := by
    intro hq6
    subst hq6
    have hj1 := h6 rfl
    apply Nat.lt_of_not_le
    intro h
    have := lt_joinLine_crt h hj1
    by_cases he : crt P (j + 1) = crt P j
    · rw [he] at this; omega
    · have : firstB P j 6 = joinLine P (crt P (j + 1)) := by
        unfold firstB; rw [ite_eq_left rfl, ite_eq_right he]
      omega
  have hΦ : 8 * j + rankOf q (gapAt P val j y) < 8 * Rrow P y - 1 := by
    by_cases hq6 : q = 6
    · have := hR6 hq6
      subst hq6
      rw [show rankOf 6 (gapAt P val j y) = 7 from rfl]; omega
    · have := rankOf_le q _ hg hq hq6; omega
  have hrk := rankOf_lt q (gapAt P val j y) hg hq
  have hdiv : (8 * j + rankOf q (gapAt P val j y)) / 8 = j := by omega
  refine ⟨hm, by omega, hΦ, hdiv, ?_⟩
  unfold fs
  rw [hdiv, show (8 * j + rankOf q (gapAt P val j y)) % 8 = rankOf q (gapAt P val j y) by omega]
  exact stackAt_rankOf q _ hg hq

/-! ## The upper branches -/

theorem gap_branch_upper {P : Plan} (val : Nat → Bool) {j : Nat}
    (hj : j < nbits P) {y : Int} (hy : y < joinLine P (crt P j)) :
    (gapAt P val j y = 1 ∨ gapAt P val j y = 2 ∨ gapAt P val j y = 3) ∧
      (gapAt P val j y ≠ 2 → chg1 P val j ≤ y) := by
  have hgin : gIn P val j = 1 ∨ gIn P val j = 3 := by
    unfold gIn; cases isRight P val j <;> simp
  rcases gap_upper val hj hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by omega, fun h => absurd h2 h⟩
  · exact ⟨by omega, fun _ => h1⟩

/-- **The stacks cover the upper branches.** -/
theorem upper_cover {P : Plan} (hP : Valid P) (val : Nat → Bool) {x y : Int}
    (h : upperBranch P (x, y)) :
    ∃ j q, isStack P j q ∧ firstB P j q ≤ y ∧ y < joinLine P (crt P j) ∧
      posB P val j q y ≤ x ∧ x < posB P val j q y + wid q := by
  obtain ⟨i, e, q', hi, he, hq', h6', hx1, hx2, ht1, ht2⟩ := h
  dsimp only at hx1 hx2 ht1 ht2
  have hcre := Rb_succ P i
  have hRn : Rb P (i + 1) ≤ nbits P := Rb_mono P (by omega)
  have hj : Rb P i + e < nbits P := by omega
  have hcrt : crt P (Rb P i + e) = i := crt_eq P hi (by omega) (by omega)
  have hy : y < joinLine P (crt P (Rb P i + e)) := by rw [hcrt]; exact ht2
  obtain ⟨hg, hgc⟩ := gap_branch_upper val hj hy
  obtain ⟨q, hq, hqq, hq1, hq2⟩ := slot_cover hg hq'
    (t := x - xi P (Rb P i + e) (nMinus P i)) (by omega) (by omega)
  have hq6 : q = 6 → q' = 6 := by
    intro h; rcases hqq with h' | h'
    · rw [← h', h]
    · omega
  have hb6 : q = 6 → crt P (Rb P i + e + 1) = crt P (Rb P i + e) ∧
      Rb P i + e + 1 < Rb P (crt P (Rb P i + e) + 1) := by
    intro h
    have := h6' (hq6 h)
    rw [hcrt]
    exact ⟨crt_eq P hi (by omega) (by omega), by omega⟩
  have hst : isStack P (Rb P i + e) q := ⟨hj, hq, fun h => by have := (hb6 h).2; rw [hcrt] at this; omega⟩
  have hN := Ncnt_upper hP val hj hq (fun h => (hb6 h).2) hy
  have hpos := posB_eq_xi P val (Rb P i + e) q y
  rw [hN, hcrt] at hpos
  refine ⟨Rb P i + e, q, hst, ?_, hy, by omega, by omega⟩
  rw [firstB_up P (fun h => (hb6 h).1)]
  rcases hqq with h' | ⟨hg2, hq6', _⟩
  · subst h'
    rw [hcrt, show Rb P i + e - Rb P i = e by omega]
    exact ht1
  · have := upperTop_lt_chg1 P val hj q
    have := hgc hg2
    omega

/-- **The stacks of the upper branches lie in them.** -/
theorem upper_in {P : Plan} (hP : Valid P) (val : Nat → Bool) {j q : Nat} (hst : isStack P j q)
    {x y : Int} (hf : firstB P j q ≤ y) (hy : y < joinLine P (crt P j))
    (hx1 : posB P val j q y ≤ x) (hx2 : x < posB P val j q y + wid q) :
    upperBranch P (x, y) := by
  obtain ⟨c1, c2, c3, hb6, htop, hjc, hlast, hN, _⟩ := upper_stack hP val hst hf hy
  obtain ⟨hj, hq, h6⟩ := hst
  obtain ⟨hg, hgc⟩ := gap_branch_upper val hj hy
  have hpos := posB_eq_xi P val j q y
  rw [hN] at hpos
  obtain ⟨q', hq', hqq, hs1, hs2⟩ := slot_in hg hq
    (t := x - xi P j (nMinus P (crt P j))) (by omega) (by omega)
  have hcre := Rb_succ P (crt P j)
  have hxi : xi P (Rb P (crt P j) + (j - Rb P (crt P j))) (nMinus P (crt P j)) =
      xi P j (nMinus P (crt P j)) := by
    rw [Nat.add_sub_cancel' c2]
  refine ⟨crt P j, j - Rb P (crt P j), q', c1, by omega, hq', ?_, ?_, ?_, ?_, hy⟩
  · intro h
    rcases hqq with h' | h'
    · subst h'; have := (hb6 h).2; omega
    · omega
  · dsimp only; rw [hxi]; omega
  · dsimp only; rw [hxi]; omega
  · dsimp only
    rcases hqq with h' | ⟨hg2, _, hq6'⟩
    · subst h'
      rw [← firstB_up P (fun h => (hb6 h).1)]
      exact hf
    · have := upperTop_lt_chg1 P val hj q'
      have := hgc hg2
      omega

/-- The stacks of the upper branch of a step lie to the right of its left end. -/
theorem upper_left {P : Plan} (hP : Valid P) (val : Nat → Bool) {j q : Nat} (hst : isStack P j q)
    {y : Int} (hf : firstB P j q ≤ y) (hy : y < joinLine P (crt P j)) :
    uLeft P (crt P j) ≤ posB P val j q y := by
  obtain ⟨c1, c2, c3, hb6, htop, hjc, hlast, hN, _⟩ := upper_stack hP val hst hf hy
  have hpos := posB_eq_xi P val j q y
  rw [hN] at hpos
  have := (off_range q hst.2.1 (gapAt P val j y) (by have := gapAt_le P val j y; omega)).1
  unfold uLeft
  unfold xi at hpos ⊢
  omega

/-! ## The lower branches -/

theorem gap_branch_lower {P : Plan} (hP : Valid P) (val : Nat → Bool) {j : Nat}
    (hj : j < nbits P) {y : Int} (hy : splitLine P (rmv P j) ≤ y) :
    (gapAt P val j y = 1 ∨ gapAt P val j y = 2 ∨ gapAt P val j y = 3) ∧
      (gapAt P val j y ≠ 2 → y < chg4 P val j ∧ isRight P val j = true) := by
  rcases gap_lower hP val hj hy with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact ⟨by omega, fun h => absurd h2 h⟩
  · exact ⟨by omega, fun _ => ⟨h1, h2⟩⟩

/-- **The stacks cover the lower branches.** -/
theorem lower_cover {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {x y : Int} (h : lowerBranch P (x, y)) :
    ∃ j q, isStack P j q ∧ y < lastB P j q ∧ splitLine P (rmv P j) ≤ y ∧
      posB P val j q y ≤ x ∧ x < posB P val j q y + wid q := by
  obtain ⟨i, e, q', hi, he, hq', h6', hx1, hx2, ht1, ht2⟩ := h
  dsimp only at hx1 hx2 ht1 ht2
  have hrem := Lb_succ P i
  have hLn : Lb P (i + 1) ≤ nbits P := by
    have := Lb_mono P (show i + 1 ≤ P.length by omega)
    have := hP.fin
    unfold nbits; omega
  have hj : Lb P i + e < nbits P := by omega
  have hrmv : rmv P (Lb P i + e) = i := rmv_eq P hP hi (by omega) (by omega)
  have hy : splitLine P (rmv P (Lb P i + e)) ≤ y := by rw [hrmv]; exact ht1
  obtain ⟨hg, hgc⟩ := gap_branch_lower hP val hj hy
  obtain ⟨q, hq, hqq, hq1, hq2⟩ := slot_cover hg hq'
    (t := x - xi P (Lb P i + e) (nPlus P i)) (by omega) (by omega)
  have hq6 : q ≠ 6 := by
    rcases hqq with h' | h'
    · rw [h']; exact h6'
    · exact h'.2.1
  have hst : isStack P (Lb P i + e) q := ⟨hj, hq, fun h => absurd h hq6⟩
  have hN := Ncnt_lower hP hv hj hq hy
  have hpos := posB_eq_xi P val (Lb P i + e) q y
  rw [hN, hrmv] at hpos
  refine ⟨Lb P i + e, q, hst, ?_, hy, by omega, by omega⟩
  rw [lastB_low P hq6]
  rcases hqq with h' | ⟨hg2, hq6', _⟩
  · subst h'
    rw [hrmv, show Lb P i + e - Lb P i = e by omega]
    exact ht2
  · obtain ⟨h4, hr⟩ := hgc hg2
    have := chg4_lt_lowerBot hP val hj hr q
    omega

/-- **The stacks of the lower branches lie in them.** -/
theorem lower_in {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {j q : Nat}
    (hst : isStack P j q) {x y : Int} (hl : y < lastB P j q) (hy : splitLine P (rmv P j) ≤ y)
    (hx1 : posB P val j q y ≤ x) (hx2 : x < posB P val j q y + wid q) :
    lowerBranch P (x, y) := by
  obtain ⟨r1, r2, r3, hq6, hbot, hsc, hfirst, hN, _⟩ := lower_stack hP hv hst hl hy
  obtain ⟨hj, hq, h6⟩ := hst
  obtain ⟨hg, hgc⟩ := gap_branch_lower hP val hj hy
  have hpos := posB_eq_xi P val j q y
  rw [hN] at hpos
  obtain ⟨q', hq', hqq, hs1, hs2⟩ := slot_in hg hq
    (t := x - xi P j (nPlus P (rmv P j))) (by omega) (by omega)
  have hrem := Lb_succ P (rmv P j)
  have hxi : xi P (Lb P (rmv P j) + (j - Lb P (rmv P j))) (nPlus P (rmv P j)) =
      xi P j (nPlus P (rmv P j)) := by
    rw [Nat.add_sub_cancel' r2]
  refine ⟨rmv P j, j - Lb P (rmv P j), q', r1, by omega, hq', ?_, ?_, ?_, hy, ?_⟩
  · rcases hqq with h' | h'
    · rw [h']; exact hq6
    · exact h'.2.2
  · dsimp only; rw [hxi]; omega
  · dsimp only; rw [hxi]; omega
  · dsimp only
    rcases hqq with h' | ⟨hg2, _, hq6'⟩
    · subst h'
      rw [← lastB_low P hq6]
      exact hl
    · obtain ⟨h4, hr⟩ := hgc hg2
      have := chg4_lt_lowerBot hP val hj hr q'
      omega

/-- The stacks of the lower branch of a step lie to the left of its right end. -/
theorem lower_right {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {j q : Nat}
    (hst : isStack P j q) {y : Int} (hl : y < lastB P j q) (hy : splitLine P (rmv P j) ≤ y) :
    posB P val j q y + wid q ≤ lRight P (rmv P j) := by
  obtain ⟨r1, r2, r3, hq6, hbot, hsc, hfirst, hN, _⟩ := lower_stack hP hv hst hl hy
  have hpos := posB_eq_xi P val j q y
  rw [hN] at hpos
  obtain ⟨o1, o2, o3⟩ := off_range q hst.2.1 (gapAt P val j y)
    (by have := gapAt_le P val j y; omega)
  unfold lRight
  unfold xi at hpos ⊢
  have := o3 hq6
  omega

/-! ## Stacks of the same branch -/

/-- Two different stacks of bits that have been passed by the same number of signals do not
overlap. -/
theorem block_disj (P : Plan) (val : Nat → Bool) {j q j' q' : Nat} (hq : q < 8) (hq' : q' < 8)
    {y : Int} (hN : Ncnt P val j q y = Ncnt P val j' q' y) (hne : ¬ (j = j' ∧ q = q')) :
    posB P val j q y + wid q ≤ posB P val j' q' y ∨
      posB P val j' q' y + wid q' ≤ posB P val j q y := by
  have p1 := posB_eq_xi P val j q y
  have p2 := posB_eq_xi P val j' q' y
  have hg := gapAt_le P val j y
  have hg' := gapAt_le P val j' y
  obtain ⟨a1, a2, _⟩ := off_range q hq (gapAt P val j y) (by omega)
  obtain ⟨b1, b2, _⟩ := off_range q' hq' (gapAt P val j' y) (by omega)
  unfold xi at p1 p2
  rcases Nat.lt_trichotomy j j' with h | h | h
  · left; omega
  · subst h
    have hqq : q ≠ q' := fun e => hne ⟨rfl, e⟩
    have := off_disj q hq q' hq' (gapAt P val j y) (by omega) hqq
    omega
  · right; omega

end Tiling.Sq3.Complete
