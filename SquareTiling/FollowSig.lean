module

public import SquareTiling.FollowCells
import Lean.Elab.Tactic.Omega

/-!
# Signals near the branches

Between the top of the upper branch of step `i` and its join line exactly one signal leaves the
main part, the last guard of step `i`; between the split line of step `i` and the bottom of its
lower branch exactly one signal enters, the first guard of step `i + 1`. This file proves the
two bounds on the numbers of signals that have left and entered which follow from this
(`nMinus_le_nOut`, `nIn_le_nPlus`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The finer cases of a signal: a guard of a step after the first, or a signal of a step. -/
theorem sig_cases' {P : Plan} {s : Signal} (hs : s ∈ signals P) :
    (∃ k e, k + 1 < P.length ∧ e < nGuards P (k + 1) ∧ s = guard P (k + 1) e) ∨
    (∃ i, i < P.length ∧ base P i + 220 ≤ s.level ∧ s.level + 27 * s.allow ≤ base P i + 321 ∧
        s.lo = Lb P i ∧ s.hi = Rb P (i + 1) ∧ s ∈ stepSigs P i) := by
  obtain ⟨i, hi, h | h⟩ := mem_signals.mp hs
  · left
    obtain ⟨e, he, rfl⟩ := mem_guards.mp h
    cases i with
    | zero => simp [nGuards] at he
    | succ k => exact ⟨k, e, hi, he, rfl⟩
  · right
    refine ⟨i, hi, ?_⟩
    have hmem := h
    rcases stepSigs_cases P i with h' | h' | ⟨a, ha, h' | h'⟩ <;> rw [h'] at h
    · simp at h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl <;> refine ⟨?_, ?_, rfl, rfl, hmem⟩ <;> dsimp only <;> omega
    · simp only [List.mem_singleton] at h
      subst h
      refine ⟨?_, ?_, rfl, rfl, hmem⟩ <;> dsimp only <;> omega
    · simp only [List.mem_singleton] at h
      subst h
      refine ⟨?_, ?_, rfl, rfl, hmem⟩ <;> dsimp only <;> omega

theorem guard_fields (P : Plan) (k e : Nat) :
    (guard P (k + 1) e).allow = 0 ∧ (guard P (k + 1) e).lo = Lb P (k + 1) ∧
      (guard P (k + 1) e).hi = Rb P (k + 1) := ⟨rfl, rfl, rfl⟩

/-- A signal of level below `base P i + 219` other than the last guard of step `i` leaves on a
line above the top of the upper branch of step `i`. -/
theorem exit_early {P : Plan} {s : Signal} (hs : s ∈ signals P) (i : Nat)
    (h1 : s.level < base P i + 219) (h2 : s.level ≠ base P i + 184) :
    s.exit ≤ (base P i + 14) * 2126 + 57402 * Rb P i - 81 := by
  unfold Signal.exit
  rcases sig_cases' hs with ⟨k, e, hk, he, rfl⟩ | ⟨j, hj, a1, a2, _, a4, _⟩
  · obtain ⟨f1, _, f3⟩ := guard_fields P k e
    rw [f1, f3]
    have hb := guard_level_bounds P k e he
    rcases Nat.lt_trichotomy (k + 1) i with h | h | h
    · have := base_lt P h
      have := Rb_mono P (Nat.le_of_lt h)
      omega
    · subst h
      have hlast : e + 1 < nGuards P (k + 1) := by
        apply Classical.byContradiction
        intro hn
        exact h2 (hb.2.2.1 (by omega))
      have := hb.2.2.2 hlast
      omega
    · have := base_mono P (show i ≤ k by omega)
      omega
  · rw [a4]
    rcases Nat.lt_or_ge j i with h | h
    · have := base_lt P h
      have := Rb_mono P (show j + 1 ≤ i by omega)
      omega
    · have := base_mono P h
      omega

/-- A signal of level at least `base P i + 340` other than the first guard of step `i + 1`
enters on a line below the bottom of the lower branch of step `i`. -/
theorem entry_late {P : Plan} {s : Signal} (hs : s ∈ signals P) (i : Nat)
    (h1 : base P i + 340 ≤ s.level) (h2 : s.level ≠ base P i + 356) :
    (base P i + 524) * 2126 + 57402 * Lb P (i + 1) - 27 ≤ s.entry := by
  unfold Signal.entry
  rcases sig_cases' hs with ⟨k, e, hk, he, rfl⟩ | ⟨j, hj, a1, a2, a3, _, _⟩
  · obtain ⟨_, f2, _⟩ := guard_fields P k e
    rw [f2]
    have hb := guard_level_bounds P k e he
    rcases Nat.lt_trichotomy k i with h | h | h
    · have := base_mono P (show k + 1 ≤ i by omega)
      omega
    · subst h
      cases e with
      | zero => rw [guard_level_zero] at h2; omega
      | succ e =>
        rw [guard_level_succ]
        omega
    · have := base_lt P h
      have := Lb_mono P (show i + 1 ≤ k + 1 by omega)
      omega
  · rw [a3]
    rcases Nat.lt_or_ge i j with h | h
    · have := base_lt P h
      have := Lb_mono P (show i + 1 ≤ j by omega)
      omega
    · have := base_mono P h
      omega

/-- Different signals have different levels. -/
theorem level_count_le_one (P : Plan) (v : Nat) :
    (signals P).countP (fun s => decide (s.level = v)) ≤ 1 := by
  have hpw := signals_pairwise P
  have hnd : (signals P).Nodup := hpw.imp (fun h e => by subst e; unfold SigLt at h; omega)
  apply countP_le_one hnd
  intro a ha b hb h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  apply Classical.byContradiction
  intro hne
  have hpw' := List.pairwise_iff_getElem.mp hpw
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨hi1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj1, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := hpw' i j hi1 hj1 h; unfold SigLt at this; omega
  · subst h; exact hne rfl
  · have := hpw' j i hj1 hi1 h; unfold SigLt at this; omega

/-- **Signals that have left, near an upper branch.** From the top of the upper branch of step
`i` on, all signals up to the last guard of step `i` except possibly that guard have left. -/
theorem nMinus_le_nOut (P : Plan) (i : Nat) {y : Int}
    (hy : (base P i + 14) * 2126 + 57402 * Rb P i - 81 ≤ y) : nMinus P i ≤ nOut P y + 1 := by
  unfold nMinus nOut
  have e1 := countP_or (signals P) (fun s => s.level < base P i + 219)
    (fun s => s.level < base P i + 219 ∧ s.level ≠ base P i + 184)
    (fun s => s.level < base P i + 219 ∧ s.level = base P i + 184)
    (fun s => by omega) (fun s => by omega)
  have e2 : (signals P).countP (fun s => decide (s.level < base P i + 219 ∧ s.level ≠ base P i + 184))
      ≤ (signals P).countP (fun s => decide (s.exit ≤ y)) := by
    apply List.countP_mono_left
    intro s hs h
    simp only [decide_eq_true_eq] at h ⊢
    have := exit_early hs i h.1 h.2
    omega
  have e3 : (signals P).countP (fun s => decide (s.level < base P i + 219 ∧ s.level = base P i + 184))
      ≤ (signals P).countP (fun s => decide (s.level = base P i + 184)) := by
    apply List.countP_mono_left
    intro s _ h
    simp only [decide_eq_true_eq] at h ⊢
    exact h.2
  have e4 := level_count_le_one P (base P i + 184)
  omega

/-- **Signals that have entered, near a lower branch.** Up to the line on which the second
signal after the signals of step `i` enters, at most one signal more than those up to the
signals of step `i` has entered. -/
theorem nIn_le_nPlus (P : Plan) (i : Nat) {y : Int}
    (hy : y < (base P i + 524) * 2126 + 57402 * Lb P (i + 1) - 27) : nIn P y ≤ nPlus P i + 1 := by
  unfold nIn nPlus
  have e1 := countP_or (signals P) (fun s => s.entry ≤ y)
    (fun s => s.entry ≤ y ∧ s.level < base P i + 340)
    (fun s => s.entry ≤ y ∧ base P i + 340 ≤ s.level)
    (fun s => by omega) (fun s => by omega)
  have e2 : (signals P).countP (fun s => decide (s.entry ≤ y ∧ s.level < base P i + 340))
      ≤ (signals P).countP (fun s => decide (s.level < base P i + 340)) := by
    apply List.countP_mono_left
    intro s _ h
    simp only [decide_eq_true_eq] at h ⊢
    exact h.2
  have e3 : (signals P).countP (fun s => decide (s.entry ≤ y ∧ base P i + 340 ≤ s.level))
      ≤ (signals P).countP (fun s => decide (s.level = base P i + 356)) := by
    apply List.countP_mono_left
    intro s hs h
    simp only [decide_eq_true_eq] at h ⊢
    apply Classical.byContradiction
    intro hne
    have := entry_late hs i h.2 hne
    omega
  have e4 := level_count_le_one P (base P i + 356)
  omega

end Tiling.Sq3
