module

public import SquareTiling.FollowFlux
import Lean.Elab.Tactic.Omega

/-!
# First and last lines of the stacks

Every stored bit is created before it is removed, and a stored bit is created no later than the
step that removes the stored bit before it. Consequently the join line of the step that creates a
stored bit (or the stored bit after a bridge) lies above the split line of the step that removes
it (or the stored bit before the bridge), and every prescribed stack begins above its last line
(`first_lt_last`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem lb_le_rb {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) : Lb P i ≤ Rb P i := by
  have := hP.fits i hi
  have := Lb_mono P (show i ≤ i + 1 by omega)
  omega

/-- A stored bit is created no later than it is removed. -/
theorem creator_le_remover {P : Plan} (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    creator P j ≤ remover P j := by
  obtain ⟨c1, c2, c3⟩ := creator_spec P hj
  obtain ⟨r1, r2, r3⟩ := remover_spec P hP hj
  apply Nat.le_of_not_lt
  intro h
  have := Lb_mono P (show remover P j + 1 ≤ creator P j by omega)
  have := lb_le_rb hP c1
  omega

/-- The stored bit after a bridge is created no later than the stored bit before it is
removed. -/
theorem creator_succ_le_remover {P : Plan} (hP : Valid P) {j : Nat} (hj : j + 1 < nBits P) :
    creator P (j + 1) ≤ remover P j := by
  obtain ⟨c1, c2, c3⟩ := creator_spec P hj
  obtain ⟨r1, r2, r3⟩ := remover_spec P hP (show j < nBits P by omega)
  apply Nat.le_of_not_lt
  intro h
  have := Rb_mono P (show remover P j + 1 ≤ creator P (j + 1) by omega)
  have := hP.pos (remover P j) (by omega)
  omega

theorem join_lt_split_bit {P : Plan} (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    joinLine P (creator P j) < splitLine P (remover P j) := by
  have h := creator_le_remover hP hj
  have := base_mono P h
  obtain ⟨_, c2, _⟩ := creator_spec P hj
  obtain ⟨_, _, r3⟩ := remover_spec P hP hj
  unfold joinLine splitLine
  omega

theorem join_lt_split_bridge {P : Plan} (hP : Valid P) {j : Nat} (hj : j + 1 < nBits P) :
    joinLine P (creator P (j + 1)) < splitLine P (remover P j) := by
  have h := creator_succ_le_remover hP hj
  have := base_mono P h
  obtain ⟨_, c2, _⟩ := creator_spec P hj
  obtain ⟨_, _, r3⟩ := remover_spec P hP (show j < nBits P by omega)
  unfold joinLine splitLine
  omega

theorem bridge_div (j : Nat) : (7 * j + 6) / 7 = j ∧ (7 * j + 6) % 7 = 6 := by omega

/-- A bridge begins at the latest on the join line of the step that creates the stored bit after
it. -/
theorem firstB_bridge_le {P : Plan} {j : Nat} (hj : j + 1 < nBits P) :
    firstB P (7 * j + 6) ≤ joinLine P (creator P (j + 1)) := by
  obtain ⟨h1, h2⟩ := bridge_div j
  unfold firstB
  rw [h1, h2]
  by_cases hc : creator P (j + 1) = creator P j
  · rw [ite_eq_right (by omega), hc]
    obtain ⟨_, c2, c3⟩ := creator_spec P hj
    obtain ⟨_, d2, _⟩ := creator_spec P (show j < nBits P by omega)
    have := creAt_le P (creator P j)
    rw [hc, Rb_succ] at c3
    rw [hc] at c2
    have := ce_add P (show j < nBits P by omega)
    rw [upperTop_eq]
    unfold joinLine
    simp only [slotTop, dq]
    push_cast
    omega
  · rw [ite_eq_left ⟨rfl, hc⟩]
    exact Int.le_refl _

/-- A bridge ends on the split line of the step that removes the stored bit before it. -/
theorem lastB_bridge (P : Plan) (j : Nat) :
    lastB P (7 * j + 6) = splitLine P (remover P j) := by
  obtain ⟨h1, h2⟩ := bridge_div j
  unfold lastB
  rw [h1, h2, ite_eq_left rfl]

/-- A bridge ends at the earliest on the split line of the step that removes the stored bit
before it. -/
theorem splitLine_le_lastB {P : Plan} (_hP : Valid P) {j : Nat} (_hj : j + 1 < nBits P) :
    splitLine P (remover P j) ≤ lastB P (7 * j + 6) := by
  rw [lastB_bridge]
  exact Int.le_refl _

/-- **Every prescribed stack begins above its last line.** -/
theorem first_lt_last {P : Plan} (hP : Valid P) {S : Stk} (hS : S.Valid P) :
    first P S < last P S := by
  cases S with
  | b n =>
    unfold Stk.Valid at hS
    by_cases hq : n % 7 ≤ 5
    · obtain ⟨j, q, rfl, hq'⟩ : ∃ j q, n = 7 * j + q ∧ q ≤ 5 := ⟨n / 7, n % 7, by omega, hq⟩
      have hj : j < nBits P := by omega
      have := first_marker_lt P hj hq'
      have := split_lt_last_marker P hP hj hq'
      have := join_lt_split_bit hP hj
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, n = 7 * j + 6 := ⟨n / 7, by omega⟩
      have hj : j + 1 < nBits P := by omega
      have := firstB_bridge_le hj
      have := splitLine_le_lastB hP hj
      have := join_lt_split_bridge hP hj
      simp only [first, last]
      omega
  | c j =>
    unfold Stk.Valid at hS
    have := first_storage_lt P hS
    have := split_lt_last_storage P hP hS
    have := join_lt_split_bit hP hS
    omega
  | a k =>
    unfold Stk.Valid at hS
    exact entry_lt_exit hP (sigAt_mem P hS)

/-- A stack is present in row `t` exactly if it is present in row `t - 1` and does not end on
`t`, or begins on `t`. -/
theorem present_step {P : Plan} (hP : Valid P) (S : Stk) (t : Int) :
    Present P S t ↔ (Present P S (t - 1) ∧ last P S ≠ t) ∨ (S.Valid P ∧ first P S = t) := by
  unfold Present
  constructor
  · rintro ⟨hv, h1, h2⟩
    by_cases h : first P S = t
    · exact Or.inr ⟨hv, h⟩
    · exact Or.inl ⟨⟨hv, by omega, by omega⟩, by omega⟩
  · rintro (⟨⟨hv, h1, h2⟩, h3⟩ | ⟨hv, h⟩)
    · exact ⟨hv, by omega, by omega⟩
    · have := first_lt_last hP hv
      exact ⟨hv, by omega, by omega⟩

end Tiling.Sq3
