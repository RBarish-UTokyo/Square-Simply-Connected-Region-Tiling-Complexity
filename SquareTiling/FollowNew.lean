module

public import SquareTiling.FollowPlace
import Lean.Elab.Tactic.Omega

/-!
# The stacks that begin or end on a line

A prescribed stack begins on the top line of its slot in an upper branch, on the join line of a
step (the bridge before the first stored bit that the step creates), or on its entry line (a
signal). It ends on the bottom line of its slot in a lower branch, on the split line of a step
(the bridge after a stored bit that the step removes), or on its exit line (a signal).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The stack of the slot `q` of stored bit `j`: the marker `q` for `q ≤ 5`, the bridge after
`j` for `q = 6`, the storage stack for `q = 7`. -/
def slotStk (j q : Nat) : Stk := if q = 7 then .c j else .b (7 * j + q)

/-- The slot conditions of an upper branch. -/
def USlot (P : Plan) (i e q : Nat) : Prop :=
  i < P.length ∧ e < creAt P i ∧ q < 8 ∧ (q = 6 → e + 1 < creAt P i)

/-- The slot conditions of a lower branch, which has no slots for bridges. -/
def LSlot (P : Plan) (i e q : Nat) : Prop :=
  i < P.length ∧ e < remAt P i ∧ q < 8 ∧ q ≠ 6

theorem creator_of_uslot {P : Plan} {i e q : Nat} (h : USlot P i e q) :
    Rb P i + e < nBits P ∧ creator P (Rb P i + e) = i ∧ ce P (Rb P i + e) = e := by
  obtain ⟨hi, he, _, _⟩ := h
  have h1 := Rb_succ P i
  have h2 := Rb_mono P (show i + 1 ≤ P.length by omega)
  have hc := creator_eq P hi (j := Rb P i + e) (by omega) (by omega)
  refine ⟨by unfold nBits; omega, hc, ?_⟩
  unfold ce; rw [hc]; omega

theorem remover_of_lslot {P : Plan} (hP : Valid P) {i e q : Nat} (h : LSlot P i e q) :
    Lb P i + e < nBits P ∧ remover P (Lb P i + e) = i ∧ re P (Lb P i + e) = e := by
  obtain ⟨hi, he, _, _⟩ := h
  have h1 := Lb_succ P i
  have h2 := Lb_mono P (show i + 1 ≤ P.length by omega)
  have hr := remover_eq P hi (j := Lb P i + e) (by omega) (by omega)
  refine ⟨by unfold nBits; rw [← hP.fin]; omega, hr, ?_⟩
  unfold re; rw [hr]; omega

/-- The stack of a slot of an upper branch begins on the top line of the slot. -/
theorem first_uslot {P : Plan} {i e q : Nat} (h : USlot P i e q) :
    (slotStk (Rb P i + e) q).Valid P ∧ first P (slotStk (Rb P i + e) q) = upperTop P i e q := by
  obtain ⟨hn, hc, hce⟩ := creator_of_uslot h
  obtain ⟨hi, he, hq, h6⟩ := h
  unfold slotStk
  by_cases h7 : q = 7
  · subst h7
    simp only [ite_true, Stk.Valid, first]
    rw [hc, hce]
    exact ⟨hn, rfl⟩
  · rw [ite_eq_right h7]
    have hd : (7 * (Rb P i + e) + q) / 7 = Rb P i + e ∧ (7 * (Rb P i + e) + q) % 7 = q := by omega
    have hval : 7 * (Rb P i + e) + q + 1 < 7 * nBits P := by
      by_cases h6' : q = 6
      · have := h6 h6'
        have h1 := Rb_succ P i
        have h2 := Rb_mono P (show i + 1 ≤ P.length by omega)
        unfold nBits; omega
      · omega
    refine ⟨hval, ?_⟩
    simp only [first, firstB, hd.1, hd.2]
    by_cases h6' : q = 6
    · subst h6'
      have := h6 rfl
      have hc' : creator P (Rb P i + e + 1) = i := by
        have h1 := Rb_succ P i
        exact creator_eq P hi (by omega) (by omega)
      rw [ite_eq_right (by omega), hc, hce]
    · rw [ite_eq_right (by omega), hc, hce]

/-- The stack of a slot of a lower branch ends on the bottom line of the slot. -/
theorem last_lslot {P : Plan} (hP : Valid P) {i e q : Nat} (h : LSlot P i e q) :
    (slotStk (Lb P i + e) q).Valid P ∧ last P (slotStk (Lb P i + e) q) = lowerBot P i e q := by
  obtain ⟨hn, hr, hre⟩ := remover_of_lslot hP h
  obtain ⟨hi, he, hq, h6⟩ := h
  unfold slotStk
  by_cases h7 : q = 7
  · subst h7
    simp only [ite_true, Stk.Valid, last]
    rw [hr, hre]
    exact ⟨hn, rfl⟩
  · rw [ite_eq_right h7]
    have hd : (7 * (Lb P i + e) + q) / 7 = Lb P i + e ∧ (7 * (Lb P i + e) + q) % 7 = q := by omega
    have hval : 7 * (Lb P i + e) + q + 1 < 7 * nBits P := by omega
    refine ⟨hval, ?_⟩
    simp only [last, lastB, hd.1, hd.2]
    rw [ite_eq_right h6, hr, hre]

/-- **The stacks that begin on a line**: a signal on its entry line, the stack of a slot of an
upper branch on its top line, or the bridge before the first stored bit of a step on the join
line of that step. -/
theorem first_cases {P : Plan} {S : Stk} (hS : S.Valid P) {t : Int} (h : first P S = t) :
    (∃ k, S = .a k ∧ k < nSigs P ∧ (sigAt P k).entry = t) ∨
    (∃ i e q, USlot P i e q ∧ S = slotStk (Rb P i + e) q ∧ upperTop P i e q = t) ∨
    (∃ i, i < P.length ∧ 1 ≤ Rb P i ∧ Rb P i < Rb P (i + 1) ∧ S = .b (7 * (Rb P i - 1) + 6) ∧
      joinLine P i = t) := by
  cases S with
  | a k => exact Or.inl ⟨k, rfl, hS, h⟩
  | c j =>
    right; left
    unfold Stk.Valid at hS
    obtain ⟨c1, c2, c3⟩ := creator_spec P hS
    have hce := ce_add P hS
    refine ⟨creator P j, ce P j, 7, ⟨c1, ?_, by omega, by omega⟩, ?_, h⟩
    · have := Rb_succ P (creator P j); omega
    · unfold slotStk; simp only [ite_true]; rw [hce]
  | b n =>
    unfold Stk.Valid at hS
    obtain ⟨j, q, rfl, hq⟩ : ∃ j q, n = 7 * j + q ∧ q < 7 := ⟨n / 7, n % 7, by omega, by omega⟩
    have hd : (7 * j + q) / 7 = j ∧ (7 * j + q) % 7 = q := by omega
    have hj : j < nBits P := by omega
    obtain ⟨c1, c2, c3⟩ := creator_spec P hj
    have hce := ce_add P hj
    simp only [first, firstB, hd.1, hd.2] at h
    by_cases hb : q = 6 ∧ creator P (j + 1) ≠ creator P j
    · right; right
      rw [ite_eq_left hb] at h
      have hj1 : j + 1 < nBits P := by omega
      obtain ⟨d1, d2, d3⟩ := creator_spec P hj1
      have hR : Rb P (creator P (j + 1)) = j + 1 := by
        apply Nat.le_antisymm d2
        apply Nat.le_of_not_lt
        intro hlt
        apply hb.2
        exact (creator_eq P d1 (by omega) (by omega)).symm
      refine ⟨creator P (j + 1), d1, by omega, by omega, ?_, h⟩
      rw [hR, hb.1, Nat.add_sub_cancel]
    · right; left
      rw [ite_eq_right hb] at h
      have hlt : ce P j < creAt P (creator P j) := by
        have := Rb_succ P (creator P j); omega
      refine ⟨creator P j, ce P j, q, ⟨c1, hlt, by omega, ?_⟩, ?_, h⟩
      · intro h6
        have hj1 : j + 1 < nBits P := by omega
        have hc : creator P (j + 1) = creator P j := by
          apply Classical.byContradiction; intro hne; exact hb ⟨h6, hne⟩
        obtain ⟨_, _, d3⟩ := creator_spec P hj1
        rw [hc] at d3
        have := Rb_succ P (creator P j)
        omega
      · unfold slotStk; rw [ite_eq_right (by omega), hce]

/-- **The stacks that end on a line**: a signal on its exit line, the stack of a slot of a lower
branch on its bottom line, or the bridge after a stored bit that a step removes on the split
line of that step. -/
theorem last_cases {P : Plan} (hP : Valid P) {S : Stk} (hS : S.Valid P) {t : Int}
    (h : last P S = t) :
    (∃ k, S = .a k ∧ k < nSigs P ∧ (sigAt P k).exit = t) ∨
    (∃ i e q, LSlot P i e q ∧ S = slotStk (Lb P i + e) q ∧ lowerBot P i e q = t) ∨
    (∃ i e, i + 1 < P.length ∧ e < remAt P i ∧ S = .b (7 * (Lb P i + e) + 6) ∧
      splitLine P i = t) := by
  cases S with
  | a k => exact Or.inl ⟨k, rfl, hS, h⟩
  | c j =>
    right; left
    unfold Stk.Valid at hS
    obtain ⟨c1, c2, c3⟩ := remover_spec P hP hS
    have hre := re_add P hP hS
    refine ⟨remover P j, re P j, 7, ⟨c1, ?_, by omega, by omega⟩, ?_, h⟩
    · have := Lb_succ P (remover P j); omega
    · unfold slotStk; simp only [ite_true]; rw [hre]
  | b n =>
    unfold Stk.Valid at hS
    obtain ⟨j, q, rfl, hq⟩ : ∃ j q, n = 7 * j + q ∧ q < 7 := ⟨n / 7, n % 7, by omega, by omega⟩
    have hd : (7 * j + q) / 7 = j ∧ (7 * j + q) % 7 = q := by omega
    have hj : j < nBits P := by omega
    obtain ⟨c1, c2, c3⟩ := remover_spec P hP hj
    have hre := re_add P hP hj
    simp only [last, lastB, hd.1, hd.2] at h
    have hlt : re P j < remAt P (remover P j) := by
      have := Lb_succ P (remover P j); omega
    by_cases hb : q = 6
    · right; right
      rw [ite_eq_left hb] at h
      have hlen : remover P j + 1 < P.length := by
        apply Nat.lt_of_not_ge
        intro hge
        have e2 : remover P j = P.length - 1 := by omega
        have hr1 := hP.remAt_last
        have hL1 := Lb_succ P (P.length - 1)
        have hf := hP.fin
        rw [e2] at c2 c3
        rw [show P.length - 1 + 1 = P.length by omega] at hL1 c3
        unfold nBits at hS
        omega
      refine ⟨remover P j, re P j, hlen, hlt, ?_, h⟩
      rw [hre, hb]
    · right; left
      rw [ite_eq_right hb] at h
      refine ⟨remover P j, re P j, q, ⟨c1, hlt, by omega, hb⟩, ?_, h⟩
      unfold slotStk; rw [ite_eq_right (by omega), hre]

end Tiling.Sq3
