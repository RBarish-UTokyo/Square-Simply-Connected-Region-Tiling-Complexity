module

public import SquareTiling.FollowSlots
import Lean.Elab.Tactic.Omega

/-!
# Stacks of a lower branch near the bottom of a storage slot

On the bottom line of the slot of the storage stack `C^j` in the lower branch of step `i`, no
other stack of that lower branch has a line (`lower_line_only_c`): the markers of
the at most three removed stored bits end on lines that differ from it by `29 - d_q` modulo
`2126`, and the other storage stacks, which have the same class, by `57402 Δ` modulo `680`,
with `Δ` between `-2` and `2`; none of these numbers is a multiple of the modulus unless the
stack is `C^j` itself.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem dq_values (q : Nat) (hq : q < 7) :
    dq q = 0 ∨ dq q = 18387 ∨ dq q = 27567 ∨ dq q = 27621 ∨ dq q = 36801 ∨ dq q = 55188 ∨
      dq q = 57348 := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dq]

theorem arith_b (B j m d : Int) (hjm : -2 ≤ j - m ∧ j - m ≤ 2)
    (hd : d = 0 ∨ d = 18387 ∨ d = 27567 ∨ d = 27621 ∨ d = 36801 ∨ d = 55188 ∨ d = 57348)
    (h : ((B + 423) * 2126 + 57402 * j + 29 - (57402 * m + d)) % 2126 = 0) : False := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h
  clear h
  have hΔ : j - m = -2 ∨ j - m = -1 ∨ j - m = 0 ∨ j - m = 1 ∨ j - m = 2 := by omega
  rcases hΔ with h | h | h | h | h <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem arith_c (t a b ca cb : Int)
    (h1 : (t - (57402 * a + 18387 + 340 * ca)) % 680 = 0)
    (h2 : (t - (57402 * b + 18387 + 340 * cb)) % 680 = 0) (hc : ca = cb)
    (hab : -2 ≤ a - b ∧ a - b ≤ 2) : a = b := by
  subst hc
  obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero h2
  clear h1 h2
  have hΔ : a - b = -2 ∨ a - b = -1 ∨ a - b = 0 ∨ a - b = 1 ∨ a - b = 2 := by omega
  rcases hΔ with h | h | h | h | h <;> omega

/-- The square covering a cell of a lower branch belongs to a stack of a lower branch. -/
theorem lab_lower' {P : Plan} (hP : Valid P) {L : List PRect} {y : Int} (I : Inv P L y)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers y) {x : Int} (hx1 : r.x ≤ x) (_hx2 : x < r.x + r.w)
    (h : lowerBranch P (x, y)) : IsLower P y (labOf P L r) := by
  have hp := (I.row.rank r hr hc).present
  obtain ⟨l1, l2, l3⟩ := I.loc r hr hc
  obtain ⟨i, e, q, hi, he, hq, h6, hx1', hx2', hy1, hy2⟩ := h
  have hf := lower_facts (x := x) (y := y) hi he hq h6 hx1' hx2' hy1 hy2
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

/-- The square covering a cell of the main interval belongs to a stack of the main part. -/
theorem lab_main' {P : Plan} (hP : Valid P) {L : List PRect} {y : Int} (I : Inv P L y)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers y) {x : Int} (hx1 : r.x ≤ x) (hx2 : x < r.x + r.w)
    (h1 : mainL P y ≤ x) (h2 : x < mainR P y) : IsMain P y (labOf P L r) := by
  have hp := (I.row.rank r hr hc).present
  obtain ⟨l1, l2, l3⟩ := I.loc r hr hc
  rcases zone_stack hP hp with h | h | h
  · have := l3 h; omega
  · exact h
  · have := l2 h; omega

/-- The last line of a storage stack is one of its lines. -/
theorem last_storage_line {P : Plan} (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    (last P (.c j) - phase P (.c j)) % 680 = 0 := by
  rw [last_storage P hP hj]
  obtain ⟨r1, r2, r3⟩ := remover_spec P hP hj
  have hc := hP.classes (remover P j) j r1 r2 r3
  have ht := tagAt_le P (remover P j)
  simp only [phase]
  unfold base
  refine Int.emod_eq_zero_of_dvd ⟨531 * (6 * (remover P j : Int) + tagAt P (remover P j)) +
    3 * (remover P j : Int) + tagAt P (remover P j) + 1295, ?_⟩
  omega

/-- On the bottom line of the slot of a storage stack in a lower branch, no other stack of that
lower branch has a line. -/
theorem lower_line_only_c {P : Plan} (hP : Valid P) {i e : Nat} (hs : LSlot P i e 7) {t : Int}
    (ht : lowerBot P i e 7 = t) {S : Stk} (hS : IsLower P (t - 1) S)
    (hl : (t - phase P S) % (S.kind.height : Int) = 0) : S = .c (Lb P i + e) := by
  obtain ⟨hi, he, _, _⟩ := hs
  have hL1 := Lb_succ P i
  have hr3 := remAt_le P i
  have hbot : lowerBot P i e 7 = (base P i + 423) * 2126 + 57402 * (Lb P i + e) + 29 := by
    rw [lowerBot_eq]; simp only [slotBot, ite_true]
  have hV : splitLine P i ≤ t - 1 := by
    unfold splitLine; rw [← ht, hbot]; push_cast; omega
  have hB : t - 1 < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
    rw [← ht, hbot]; push_cast; omega
  cases S with
  | a k => exact absurd hS.1 (by simp [Stk.kind])
  | b n =>
    exfalso
    obtain ⟨c1, c2, c3, c4⟩ := isLower_b hP hS
    have hrs := remover_spec P hP c1
    have hb := (dq_bounds (n % 7)).2
    have hii : remover P (n / 7) = i := lower_step_unique c3 (by omega) hV hB
    rw [hii] at hrs
    have hph : phase P (.b n) = 57402 * ((n / 7 : Nat) : Int) + dq (n % 7) := rfl
    have hjm : -2 ≤ ((Lb P i : Int) + e) - ((n / 7 : Nat) : Int) ∧
        ((Lb P i : Int) + e) - ((n / 7 : Nat) : Int) ≤ 2 := by
      clear hl
      omega
    rw [hph] at hl
    simp only [Stk.kind, Kd.height] at hl
    rw [← ht, hbot] at hl
    exact arith_b _ _ _ _ hjm (dq_values (n % 7) (by omega)) hl
  | c j' =>
    obtain ⟨_, ⟨hv, _, h2⟩, h3⟩ := hS
    unfold Stk.Valid at hv
    simp only [lowBit] at h3
    rw [last_storage P hP hv] at h2
    have hrs := remover_spec P hP hv
    have hii : remover P j' = i := lower_step_unique h3 (by omega) hV hB
    rw [hii] at hrs h2
    have hj : Lb P i + e < nBits P := (remover_of_lslot hP ⟨hi, he, by omega, by omega⟩).1
    have hl2 := last_storage_line hP hj
    have hr' := (remover_of_lslot hP ⟨hi, he, by omega, by omega⟩).2.1
    have hc1 := hP.classes i j' hi hrs.2.1 hrs.2.2
    have hc2 := hP.classes i (Lb P i + e) hi (by omega) (by omega)
    have hlast : last P (.c (Lb P i + e)) = t := by
      rw [← ht]; exact (last_lslot hP ⟨hi, he, by omega, by omega⟩).2
    rw [hlast] at hl2
    simp only [Stk.kind, Kd.height, phase] at hl hl2
    have hcc : (cls P j' : Int) = cls P (Lb P i + e) := by clear hl hl2; omega
    have hab : -2 ≤ (j' : Int) - ((Lb P i + e : Nat) : Int) ∧
        (j' : Int) - ((Lb P i + e : Nat) : Int) ≤ 2 := by clear hl hl2; omega
    have := arith_c t _ _ _ _ hl hl2 hcc hab
    clear hl hl2
    rw [show j' = Lb P i + e by omega]

end Tiling.Sq3
