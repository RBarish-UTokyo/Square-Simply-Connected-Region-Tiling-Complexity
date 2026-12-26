module

public import SquareTiling.FollowRun
import Lean.Elab.Tactic.Omega

/-!
# The bottom of the slot of a stack of `B`'s in a lower branch

The slots of a lower branch that lie left of the slot of a stack of `B`'s end above it
(`slot_left_bottom`), the bottoms of the slots of a lower branch are pairwise different
(`lowerBot_inj`), and on the bottom line of the slot of the marker `q` of a stored bit only the
markers `q` of the stored bits of the lower branch have a line (`lower_line_only_b`): the
origins of the stored bits differ by multiples of `2126`, and the offsets of the markers are
pairwise different modulo `2126`.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem slotBot_values (q : Nat) (hq : q < 8) :
    slotBot q = 2126 ∨ slotBot q = 20513 ∨ slotBot q = 29693 ∨ slotBot q = 29747 ∨
      slotBot q = 38927 ∨ slotBot q = 57314 ∨ slotBot q = 59474 ∨ slotBot q = 29 := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slotBot, dq]

theorem slotBot_inj {q q' : Nat} (hq : q < 8) (hq' : q' < 8) (h : slotBot q = slotBot q') :
    q = q' := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  have h' : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 ∨ q' = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [slotBot, dq] at h ⊢

/-- The bottoms of the slots of a lower branch are pairwise different. -/
theorem lowerBot_inj {P : Plan} {i e q e' q' : Nat} (hq : q < 8) (hq' : q' < 8) (_he : e ≤ 2)
    (he' : e' ≤ 2) (h : lowerBot P i e q = lowerBot P i e' q') : e = e' ∧ q = q' := by
  rw [lowerBot_eq, lowerBot_eq] at h
  have v := slotBot_values q hq
  have v' := slotBot_values q' hq'
  have hee : e = e' := by
    push_cast at h
    rcases v with v | v | v | v | v | v | v | v <;> rcases v' with v' | v' | v' | v' | v' | v' |
      v' | v' <;> omega
  subst hee
  refine ⟨rfl, slotBot_inj hq hq' ?_⟩
  push_cast at h
  omega

/-- The slots of a lower branch left of the slot of a stack of `B`'s end above it. -/
theorem slot_left_bottom {e q e' q' : Nat} (hq : q < 7) (hq' : q' < 8)
    (h : 15562 * e' + slotOff q' < 15562 * e + slotOff q) :
    57402 * (e' : Int) + slotBot q' < 57402 * e + slotBot q := by
  have b1 := slot_bounds q (by omega)
  have b2 := slot_bounds q' hq'
  rcases Nat.lt_or_ge e' e with he | he
  · have : (e' : Int) + 1 ≤ e := by omega
    have := (dq_bounds q).1
    have hb : slotBot q = 2126 + dq q := by unfold slotBot; rw [ite_eq_right (by omega)]
    omega
  · have he' : e' = e := by omega
    subst he'
    clear b1 b2 he
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    have h' : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 ∨ q' = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [slotOff, slotBot, dq] at h ⊢ <;> omega

theorem dq_res_list : ∀ d ∈ [(0 : Int), 18387, 27567, 27621, 36801, 55188, 57348],
    ∀ d' ∈ [(0 : Int), 18387, 27567, 27621, 36801, 55188, 57348],
      (d - d') % 2126 = 0 → d = d' := by
  decide

theorem dq_mem (q : Nat) (hq : q < 7) : dq q ∈ [(0 : Int), 18387, 27567, 27621, 36801, 55188, 57348] := by
  rcases dq_values q hq with h | h | h | h | h | h | h <;> rw [h] <;> simp

theorem dq_inj {q q' : Nat} (hq : q < 7) (hq' : q' < 7) (h : dq q = dq q') : q = q' := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  have h' : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dq] at h ⊢

/-- On the bottom line of the slot of the marker `q` of a stored bit in a lower branch, a
stack of `B`'s of that lower branch with a line is the marker `q` of a stored bit of the
branch. -/
theorem lower_line_only_b {P : Plan} (hP : Valid P) {i e q : Nat} (hs : LSlot P i e q)
    (hq7 : q < 7) {t : Int} (ht : lowerBot P i e q = t) {n : Nat} (hS : IsLower P (t - 1) (.b n))
    (hl : (t - phase P (.b n)) % 2126 = 0) : n % 7 = q ∧ remover P (n / 7) = i := by
  obtain ⟨hi, he, _, h6⟩ := hs
  have hL1 := Lb_succ P i
  have hr3 := remAt_le P i
  have hb := (dq_bounds q).2
  have hbot : lowerBot P i e q = (base P i + 424) * 2126 + 57402 * (Lb P i + e) + dq q := by
    rw [lowerBot_eq]; unfold slotBot; rw [ite_eq_right (by omega)]; omega
  have hV : splitLine P i ≤ t - 1 := by
    unfold splitLine; rw [← ht, hbot]; have := (dq_bounds q).1; omega
  have hB : t - 1 < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
    rw [← ht, hbot]
    have : dq q ≤ 55188 := by
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dq]
    omega
  obtain ⟨c1, c2, c3, c4⟩ := isLower_b hP hS
  have hrs := remover_spec P hP c1
  have := (dq_bounds (n % 7)).2
  have hii : remover P (n / 7) = i := lower_step_unique c3 (by omega) hV hB
  have hph : phase P (.b n) = 57402 * ((n / 7 : Nat) : Int) + dq (n % 7) := rfl
  rw [hph, ← ht, hbot] at hl
  have hmod : (dq q - dq (n % 7)) % 2126 = 0 := by
    have e1 : (base P i + 424) * 2126 + 57402 * ((Lb P i : Int) + e) + dq q -
        (57402 * ((n / 7 : Nat) : Int) + dq (n % 7)) =
        (dq q - dq (n % 7)) +
          2126 * (base P i + 424 + 27 * ((Lb P i : Int) + e) - 27 * ((n / 7 : Nat) : Int)) := by
      omega
    rw [e1, Int.add_mul_emod_self_left] at hl
    exact hl
  have hres := dq_res_list _ (dq_mem q hq7) _ (dq_mem (n % 7) (by omega)) hmod
  have hq := dq_inj (by omega) hq7 hres.symm
  exact ⟨hq, hii⟩

end Tiling.Sq3
