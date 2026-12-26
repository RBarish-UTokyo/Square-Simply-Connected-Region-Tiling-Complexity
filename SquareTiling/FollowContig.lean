module

public import SquareTiling.FollowPhase
import Lean.Elab.Tactic.Omega

/-!
# The stacks of a zone are consecutive

In every row, the stacks of one kind in the main part, in a lower branch, or in an upper branch
are consecutive in the order of that kind: a stack between two stacks of one zone is present in
that row as well, or it is a bridge between two stored bits of a lower branch (`contig`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem creator_mono' (P : Plan) {j j' : Nat} (h : j ≤ j') : creator P j ≤ creator P j' := by
  unfold creator
  apply countP_decide_mono
  intro i _ hi
  omega

theorem remover_mono' (P : Plan) {j j' : Nat} (h : j ≤ j') : remover P j ≤ remover P j' := by
  unfold remover
  apply countP_decide_mono
  intro i _ hi
  omega

/-- The first line of a stack of `B`'s that begins in an upper branch. -/
theorem firstB_eq (P : Plan) {n : Nat} (hn : n / 7 < nBits P)
    (h : ¬ (n % 7 = 6 ∧ creator P (n / 7 + 1) ≠ creator P (n / 7))) :
    firstB P n = (base P (creator P (n / 7)) + 20) * 2126 + 57402 * (n / 7) + dq (n % 7) := by
  unfold firstB
  rw [ite_eq_right h, upperTop_eq]
  have := ce_add P hn
  unfold slotTop
  rw [ite_eq_right (by omega)]
  push_cast
  omega

/-- The last line of a stack of `B`'s that ends in a lower branch. -/
theorem lastB_eq (P : Plan) (hP : Valid P) {n : Nat} (hn : n / 7 < nBits P)
    (h : n % 7 ≠ 6) :
    lastB P n = (base P (remover P (n / 7)) + 424) * 2126 + 57402 * (n / 7) + dq (n % 7) := by
  unfold lastB
  rw [ite_eq_right h, lowerBot_eq]
  have := re_add P hP hn
  unfold slotBot
  rw [ite_eq_right (by omega)]
  push_cast
  omega

theorem dq_mono {q q' : Nat} (hq : q < q') (hq' : q' ≤ 6) : dq q < dq q' := by
  have h1 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  have h2 : q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dq] at hq ⊢

theorem dq_le_57348 (q : Nat) : dq q ≤ 57348 := (dq_bounds q).2

/-- The lines `57402 j + dq q` increase with the number `7 j + q` of a stack of `B`'s. -/
theorem lineB_mono {n n' : Nat} (h : n < n') :
    57402 * ((n / 7 : Nat) : Int) + dq (n % 7) < 57402 * ((n' / 7 : Nat) : Int) + dq (n' % 7) := by
  have b1 := dq_bounds (n % 7)
  have b2 := dq_bounds (n' % 7)
  rcases Nat.lt_or_ge (n / 7) (n' / 7) with hj | hj
  · have : ((n / 7 : Nat) : Int) + 1 ≤ ((n' / 7 : Nat) : Int) := by omega
    omega
  · have hj' : n / 7 = n' / 7 := by omega
    have := dq_mono (show n % 7 < n' % 7 by omega) (by omega)
    rw [hj']
    omega

/-- A stack of the main part is present. -/
theorem isMain_present {P : Plan} (hP : Valid P) {S : Stk} {y : Int} (hv : S.Valid P)
    (h : IsMain P y S) : Present P S y := by
  cases S with
  | a k =>
    exact (present_signal_iff P hv y).mpr ((isMain_signal_iff P hv y).mp h)
  | c j => exact present_storage P hP hv h
  | b n =>
    unfold Stk.Valid at hv
    by_cases hq : n % 7 ≤ 5
    · obtain ⟨j, q, rfl, hq'⟩ : ∃ j q, n = 7 * j + q ∧ q ≤ 5 := ⟨n / 7, n % 7, by omega, hq⟩
      exact present_marker P hP (by omega) hq' h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 7 * j + 6 := ⟨n / 7, by omega⟩
      have hj : j + 1 < nBits P := by omega
      obtain ⟨h1, h2⟩ := h
      simp only [bridge_div j, ite_true] at h1 h2
      have a1 := (lt_Rrow_iff P hj y).mp h2
      have a2 := (Lrow_le_iff P hP (show j < nBits P by omega) y).mp h1
      have := firstB_bridge_le hj
      have := splitLine_le_lastB hP hj
      exact ⟨by unfold Stk.Valid; omega, by simp only [first]; omega, by simp only [last]; omega⟩

/-- In a lower branch, the last line of a stack of `B`'s is given by the formula of its slot. -/
theorem isLower_b {P : Plan} (hP : Valid P) {n : Nat} {y : Int} (h : IsLower P y (.b n)) :
    n / 7 < nBits P ∧ n % 7 ≠ 6 ∧
      splitLine P (remover P (n / 7)) ≤ y ∧
      y < (base P (remover P (n / 7)) + 424) * 2126 + 57402 * (n / 7) + dq (n % 7) := by
  obtain ⟨_, ⟨hv, h1, h2⟩, h3⟩ := h
  unfold Stk.Valid at hv
  simp only [lowBit] at h3
  have hn : n / 7 < nBits P := by omega
  have hnb : n % 7 ≠ 6 := by
    intro hb
    simp only [last, lastB] at h2
    rw [ite_eq_left hb] at h2
    omega
  refine ⟨hn, hnb, h3, ?_⟩
  simp only [last] at h2
  rw [lastB_eq P hP hn hnb] at h2
  exact h2

/-- In an upper branch, the first line of a stack of `B`'s is given by the formula of its
slot. -/
theorem isUpper_b {P : Plan} {n : Nat} {y : Int} (h : IsUpper P y (.b n)) :
    n / 7 < nBits P ∧ ¬ (n % 7 = 6 ∧ creator P (n / 7 + 1) ≠ creator P (n / 7)) ∧
      creator P (upBit (.b n)) = creator P (n / 7) ∧
      (base P (creator P (n / 7)) + 20) * 2126 + 57402 * (n / 7) + dq (n % 7) ≤ y ∧
      y < joinLine P (creator P (n / 7)) := by
  obtain ⟨_, ⟨hv, h1, h2⟩, h3⟩ := h
  unfold Stk.Valid at hv
  have hn : n / 7 < nBits P := by omega
  have hnb : ¬ (n % 7 = 6 ∧ creator P (n / 7 + 1) ≠ creator P (n / 7)) := by
    intro hb
    simp only [first, firstB] at h1
    rw [ite_eq_left hb] at h1
    simp only [upBit, hb.1, ite_true] at h3
    omega
  have hc : creator P (upBit (.b n)) = creator P (n / 7) := by
    simp only [upBit]
    split
    · apply Classical.byContradiction
      intro hne
      exact hnb ⟨by assumption, hne⟩
    · rfl
  refine ⟨hn, hnb, hc, ?_, by rw [← hc]; exact h3⟩
  simp only [first] at h1
  rw [firstB_eq P hn hnb] at h1
  exact h1

theorem first_lt_split_b {P : Plan} (hP : Valid P) {n : Nat} (hv : (Stk.b n).Valid P) :
    first P (.b n) < splitLine P (remover P (n / 7)) := by
  unfold Stk.Valid at hv
  by_cases hq : n % 7 ≤ 5
  · obtain ⟨j, q, rfl, hq'⟩ : ∃ j q, n = 7 * j + q ∧ q ≤ 5 := ⟨n / 7, n % 7, by omega, hq⟩
    have hj : j < nBits P := by omega
    have := first_marker_lt P hj hq'
    have := join_lt_split_bit hP hj
    rw [(marker_div j q hq').1]
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = 7 * j + 6 := ⟨n / 7, by omega⟩
    have hj : j + 1 < nBits P := by omega
    have := firstB_bridge_le hj
    have := join_lt_split_bridge hP hj
    rw [(bridge_div j).1]
    simp only [first]
    omega

theorem join_lt_last_b {P : Plan} (hP : Valid P) {n : Nat} (hv : (Stk.b n).Valid P) :
    joinLine P (creator P (upBit (.b n))) < last P (.b n) := by
  unfold Stk.Valid at hv
  by_cases hq : n % 7 ≤ 5
  · obtain ⟨j, q, rfl, hq'⟩ : ∃ j q, n = 7 * j + q ∧ q ≤ 5 := ⟨n / 7, n % 7, by omega, hq⟩
    have hj : j < nBits P := by omega
    have := split_lt_last_marker P hP hj hq'
    have := join_lt_split_bit hP hj
    simp only [upBit, (marker_div j q hq').1, (marker_div j q hq').2]
    rw [ite_eq_right (by omega), Nat.add_zero]
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, n = 7 * j + 6 := ⟨n / 7, by omega⟩
    have hj : j + 1 < nBits P := by omega
    have := splitLine_le_lastB hP hj
    have := join_lt_split_bridge hP hj
    simp only [upBit, (bridge_div j).1, (bridge_div j).2, ite_true, last]
    omega

/-- **The stacks of a zone are consecutive.** A stack between two stacks of one kind that stand
in the same zone of a row is present in that row, or it is a bridge: the bridges between the
stored bits of a lower branch have ended on the split line. -/
theorem contig {P : Plan} (hP : Valid P) {S1 S2 S3 : Stk} {y : Int} (h12 : StkLt S1 S2)
    (h23 : StkLt S2 S3) (hv3 : S3.Valid P)
    (hz : (IsMain P y S1 ∧ IsMain P y S3) ∨ (IsLower P y S1 ∧ IsLower P y S3) ∨
      (IsUpper P y S1 ∧ IsUpper P y S3)) :
    Present P S2 y ∨ ∃ n, S2 = .b n ∧ n % 7 = 6 := by
  cases S1 <;> cases S2 <;> cases S3 <;> simp only [StkLt] at h12 h23
  case b.b.b n1 n2 n3 =>
    have hv2 : (Stk.b n2).Valid P := by unfold Stk.Valid at hv3 ⊢; omega
    rcases hz with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ | ⟨z1, z3⟩ | ⟨z1, z3⟩
    · left
      apply isMain_present hP hv2
      refine ⟨by omega, ?_⟩
      have : n2 / 7 + (if n2 % 7 = 6 then 1 else 0) ≤ n3 / 7 + (if n3 % 7 = 6 then 1 else 0) := by
        split <;> split <;> omega
      omega
    · by_cases hnb : n2 % 7 = 6
      · exact Or.inr ⟨n2, rfl, hnb⟩
      left
      obtain ⟨c1, c2, c3, c4⟩ := isLower_b hP z1
      obtain ⟨d1, d2, d3, d4⟩ := isLower_b hP z3
      have hb1 := (dq_bounds (n1 % 7)).2
      have hb3 := (dq_bounds (n3 % 7)).2
      have r1 := remover_spec P hP c1
      have r3 := remover_spec P hP d1
      have hi : remover P (n1 / 7) = remover P (n3 / 7) := lower_step_unique c3
        (by omega) d3 (by omega)
      have m1 := remover_mono' P (show n1 / 7 ≤ n2 / 7 by omega)
      have m2 := remover_mono' P (show n2 / 7 ≤ n3 / 7 by omega)
      have hi2 : remover P (n2 / 7) = remover P (n1 / 7) := by omega
      have hl := lineB_mono h12
      have hf := first_lt_split_b hP hv2
      rw [hi2] at hf
      refine ⟨hv2, by omega, ?_⟩
      simp only [last]
      rw [lastB_eq P hP (by omega) hnb, hi2]
      omega
    · left
      obtain ⟨c1, c2, c3, c4, c5⟩ := isUpper_b z1
      obtain ⟨d1, d2, d3, d4, d5⟩ := isUpper_b z3
      have s1 := creator_spec P c1
      have s3 := creator_spec P d1
      have hb1 := (dq_bounds (n1 % 7)).1
      have hb3 := (dq_bounds (n3 % 7)).1
      have hi : creator P (n1 / 7) = creator P (n3 / 7) := upper_step_unique
        (by rw [upperTop_zero]; omega) c5 (by rw [upperTop_zero]; omega) d5
      have m1 := creator_mono' P (show n1 / 7 ≤ n2 / 7 by omega)
      have m2 := creator_mono' P (show n2 / 7 ≤ n3 / 7 by omega)
      have hi2 : creator P (n2 / 7) = creator P (n1 / 7) := by omega
      have hnb : ¬ (n2 % 7 = 6 ∧ creator P (n2 / 7 + 1) ≠ creator P (n2 / 7)) := by
        rintro ⟨h6, hne⟩
        have : n2 / 7 + 1 ≤ upBit (Stk.b n3) := by simp only [upBit]; split <;> omega
        have := creator_mono' P this
        have := creator_mono' P (show n2 / 7 ≤ n2 / 7 + 1 by omega)
        rw [d3] at *
        omega
      have hl := lineB_mono h23
      have hc2 : creator P (upBit (Stk.b n2)) = creator P (n1 / 7) := by
        simp only [upBit]
        split
        · rw [← hi2]
          apply Classical.byContradiction
          intro hne
          exact hnb ⟨by assumption, hne⟩
        · rw [Nat.add_zero, hi2]
      have hj := join_lt_last_b hP hv2
      rw [hc2] at hj
      refine ⟨hv2, ?_, by omega⟩
      simp only [first]
      rw [firstB_eq P (by omega) hnb, hi2]
      rw [hi] at c4 ⊢
      omega
  case c.c.c j1 j2 j3 =>
    have hv2 : (Stk.c j2).Valid P := by unfold Stk.Valid at hv3 ⊢; omega
    unfold Stk.Valid at hv2 hv3
    left
    rcases hz with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ | ⟨z1, z3⟩ | ⟨z1, z3⟩
    · exact present_storage P hP hv2 ⟨by omega, by omega⟩
    · obtain ⟨_, ⟨v1, _, e1⟩, f1⟩ := z1
      obtain ⟨_, ⟨v3, _, e3⟩, f3⟩ := z3
      unfold Stk.Valid at v1 v3
      simp only [lowBit] at f1 f3
      rw [last_storage P hP v1] at e1
      rw [last_storage P hP v3] at e3
      have r1 := remover_spec P hP v1
      have r3 := remover_spec P hP v3
      have hi : remover P j1 = remover P j3 := lower_step_unique f1 (by omega) f3 (by omega)
      have m1 := remover_mono' P (show j1 ≤ j2 by omega)
      have m2 := remover_mono' P (show j2 ≤ j3 by omega)
      have hf := first_storage_lt P hv2
      have hjs := join_lt_split_bit hP hv2
      have : remover P j2 = remover P j1 := by omega
      rw [this] at hjs
      refine ⟨hv2, by omega, ?_⟩
      rw [last_storage P hP hv2, this]
      omega
    · obtain ⟨_, ⟨v1, e1, _⟩, f1⟩ := z1
      obtain ⟨_, ⟨v3, e3, _⟩, f3⟩ := z3
      unfold Stk.Valid at v1 v3
      simp only [upBit] at f1 f3
      rw [first_storage P v1] at e1
      rw [first_storage P v3] at e3
      have s1 := creator_spec P v1
      have s3 := creator_spec P v3
      have hi : creator P j1 = creator P j3 := upper_step_unique
        (by rw [upperTop_zero]; omega) f1 (by rw [upperTop_zero]; omega) f3
      have m1 := creator_mono' P (show j1 ≤ j2 by omega)
      have m2 := creator_mono' P (show j2 ≤ j3 by omega)
      have hl := split_lt_last_storage P hP hv2
      have hjs := join_lt_split_bit hP hv2
      have : creator P j2 = creator P j1 := by omega
      refine ⟨hv2, ?_, by
        rw [this] at hjs
        generalize last P (Stk.c j2) = V at *
        omega⟩
      rw [first_storage P hv2, this, hi]
      omega
  case a.a.a k1 k2 k3 =>
    rcases hz with ⟨a1, a2⟩ | ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩
    · obtain ⟨a11, a12⟩ := a1
      obtain ⟨a21, a22⟩ := a2
      have hin := List.countP_le_length (p := fun s => decide (s.entry ≤ y)) (l := signals P)
      have hk : k2 < nSigs P := by unfold nIn at a12; unfold nSigs; omega
      exact Or.inl (isMain_present hP hk ⟨by omega, by omega⟩)
    · simp [Stk.kind] at h
    · simp [Stk.kind] at h

end Tiling.Sq3
