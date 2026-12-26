module

public import SquareTiling.FollowMove
import Lean.Elab.Tactic.Omega

/-!
# Where the region changes from one row to the next

On a line `t`, a column belongs to the region in exactly one of the rows `t - 1` and `t` only in
six situations (`change_cases`): a signal enters (the `27` columns left of the main interval), a
signal leaves (its last `27` columns), a step joins its new stored bits (the slot of the bridge
between the main interval and the upper branch), a step splits off its removed stored bits (the
slots of the bridges after them), a slot of an upper branch begins, or a slot of a lower branch
ends. The upper branch of a step becomes part of the main interval on its join line, and the
lower branch is part of the main interval above its split line.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Transitions between the parts of the region -/

theorem xi_le_of (P : Plan) {j j' n n' : Nat} (h1 : j ≤ j') (h2 : n' ≤ n) :
    xi P j n ≤ xi P j' n' := by
  unfold xi; omega

theorem xi_succ_eq (P : Plan) (i : Nat) (n : Nat) :
    xi P (Rb P (i + 1)) n = xi P (Rb P i) n + 15562 * creAt P i := by
  rw [Rb_succ, xi_add]

theorem xi_succ_eq' (P : Plan) (i : Nat) (n : Nat) :
    xi P (Lb P (i + 1)) n = xi P (Lb P i) n + 15562 * remAt P i := by
  rw [Lb_succ, xi_add]

/-- On its join line, the columns of the upper branch of a step belong to the main interval. -/
theorem upper_to_main {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {z : Int}
    (h1 : ubX P i ≤ z) (h2 : z < ubX P i + 15562 * creAt P i - 2126) :
    mainPart P (z, joinLine P i) := by
  have hc : 1 ≤ creAt P i := by
    apply Nat.pos_of_ne_zero; intro h0; rw [h0] at h2; omega
  have hR1 := Rb_succ P i
  have hRn : Rb P i < nBits P := by
    have := Rb_mono P (show i + 1 ≤ P.length by omega)
    unfold nBits; omega
  have hcr : creator P (Rb P i) = i := creator_eq P hi (Nat.le_refl _) (by omega)
  have hL : Lrow P (joinLine P i) ≤ Rb P i := by
    rw [Lrow_le_iff P hP hRn]
    have := join_lt_split_bit hP hRn
    rw [hcr] at this
    exact this
  have hout := nOut_join P i (y := joinLine P i) (by omega) (Int.le_refl _)
  have hio := nOut_le_nIn hP (joinLine P i)
  have hRr : Rrow P (joinLine P i) = Rb P (i + 1) := by
    apply Rrow_join P hi (Int.le_refl _)
    intro _
    exact joinLine_lt P (show i < i + 1 by omega)
  refine ⟨joinLine_le P (Nat.zero_le i), ?_, ?_, ?_⟩
  · have := joinLine_le P (show i ≤ P.length - 1 by omega)
    have := joinLine_last_lt P hP
    omega
  · show mainL P (joinLine P i) ≤ z
    have := xi_le_of P hL (show nMinus P i ≤ nIn P (joinLine P i) by omega)
    unfold mainL
    unfold ubX at h1
    omega
  · show z < mainR P (joinLine P i)
    unfold mainR
    rw [hRr, hout, xi_succ_eq]
    unfold ubX at h2
    omega

theorem nIn_join_zero (P : Plan) : nIn P (joinLine P 0) = 0 := by
  unfold nIn
  rw [List.countP_eq_zero]
  intro s hs h
  simp only [decide_eq_true_eq] at h
  have h0 : Rb P 0 = 0 := rfl
  rcases sig_cases' hs with ⟨k, e, _, _, rfl⟩ | ⟨j, _, a1, _, _, _, _⟩
  · have := (guard_level_bounds P k e (by assumption)).1
    have := base_mono P (Nat.zero_le k)
    unfold Signal.entry joinLine at h
    rw [h0] at h
    obtain ⟨_, f2, _⟩ := guard_fields P k e
    rw [f2] at h
    omega
  · have := base_mono P (Nat.zero_le j)
    unfold Signal.entry joinLine at h
    rw [h0] at h
    omega

theorem nMinus_zero {P : Plan} (hP : Valid P) : nMinus P 0 = 0 := by
  unfold nMinus
  rw [List.countP_eq_zero]
  intro s hs h
  simp only [decide_eq_true_eq] at h
  have hb := hP.base_zero
  rcases sig_cases' hs with ⟨k, e, _, he, rfl⟩ | ⟨j, _, a1, _, _, _, _⟩
  · have := (guard_level_bounds P k e he).1
    have := base_mono P (Nat.zero_le k)
    omega
  · have := base_mono P (Nat.zero_le j)
    omega

/-- On the line above the join line of step `0`, the upper branch of step `0` covers the main
interval of the join line. -/
theorem main_to_upper_zero {P : Plan} (hP : Valid P) {z : Int}
    (h : mainPart P (z, joinLine P 0)) : upperBranch P (z, joinLine P 0 - 1) := by
  obtain ⟨_, _, h3, h4⟩ := h
  simp only at h3 h4
  have h0 : Rb P 0 = 0 := rfl
  have hl : Lrow P (joinLine P 0) = 0 := by
    rw [Lrow_eq P _ 0 (Nat.zero_le _) (fun k hk => by omega)
      (fun _ => joinLine_zero_lt P hP)]
    rfl
  have hr : Rrow P (joinLine P 0) = Rb P 1 :=
    Rrow_join P (by have := hP.two; omega) (Int.le_refl _)
      (fun _ => joinLine_lt P (show 0 < 1 by omega))
  have hout := nOut_join P 0 (y := joinLine P 0) (by omega) (Int.le_refl _)
  have hin := nIn_join_zero P
  have hm := nMinus_zero hP
  have hc := hP.creAt_zero
  rw [hl, hin] at h3
  rw [hr, hout, hm, hP.Rb_one] at h4
  have := upper_full (P := P) (i := 0) (by have := hP.two; omega) (z := z)
    (by unfold ubX; rw [h0, hm]; exact h3)
    (by unfold ubX; rw [h0, hm, hc]; unfold xi at h4 ⊢; omega)
  exact this

/-- Above its split line, the columns of the lower branch of a step belong to the main
interval. -/
theorem lower_to_main {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {z : Int}
    (h1 : lbX P i ≤ z) (h2 : z < lbX P i + 15562 * remAt P i - 2126) :
    mainPart P (z, splitLine P i - 1) := by
  have hL1 := Lb_succ P i
  have hLb : Lrow P (splitLine P i - 1) = Lb P i := by
    apply Lrow_before P hi
    · intro k hk
      subst hk
      have := splitLine_lt P (show k < k + 1 by omega)
      omega
    · omega
  have hin := nIn_split P i (y := splitLine P i - 1) (Int.le_refl _) (by omega)
  have hio := nOut_le_nIn hP (splitLine P i - 1)
  have hRr : Lb P (i + 1) ≤ Rrow P (splitLine P i - 1) := by
    by_cases hlast : i + 1 < P.length
    · have hpos := hP.pos i hlast
      have hj : Lb P (i + 1) < nBits P := by
        have := Rb_mono P (show i + 1 ≤ P.length by omega)
        unfold nBits; omega
      have hlt := (lt_Rrow_iff P hj (splitLine P i - 1)).mpr (by
        obtain ⟨c1, c2, c3⟩ := creator_spec P hj
        have hci : creator P (Lb P (i + 1)) ≤ i := by
          apply Nat.le_of_not_lt
          intro hlt
          have := Rb_mono P (show i + 1 ≤ creator P (Lb P (i + 1)) by omega)
          omega
        have := base_mono P hci
        unfold joinLine splitLine
        omega)
      omega
    · have hm : i = P.length - 1 := by omega
      subst hm
      have := hP.fin
      rw [show P.length - 1 + 1 = P.length by omega]
      rw [Rrow_join P hi (by
          have := joinLine_last_lt P hP
          omega) (fun h => by omega)]
      rw [show P.length - 1 + 1 = P.length by omega]
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := splitLine_le P (Nat.zero_le i)
    have := joinLine_zero_lt P hP
    omega
  · have := splitLine_le P (show i ≤ P.length - 1 by omega)
    omega
  · show mainL P (splitLine P i - 1) ≤ z
    unfold mainL
    rw [hLb, hin]
    exact h1
  · show z < mainR P (splitLine P i - 1)
    have hx := xi_le_of P hRr (show nOut P (splitLine P i - 1) ≤ nPlus P i by omega)
    have hx2 := xi_succ_eq' P i (nPlus P i)
    unfold mainR
    unfold lbX at h2
    omega

theorem exit_lt_last_split {P : Plan} (hP : Valid P) {s : Signal} (hs : s ∈ signals P) :
    s.exit < splitLine P (P.length - 1) := by
  have h2 := hP.two
  rcases sig_cases' hs with ⟨k, e, hk, he, rfl⟩ | ⟨j, hj, a1, a2, a3, a4, a5⟩
  · obtain ⟨f1, _, f3⟩ := guard_fields P k e
    have hb := guard_level_bounds P k e he
    have := base_mono P (show k + 1 ≤ P.length - 1 by omega)
    have := Rb_mono P (show k + 1 ≤ P.length by omega)
    have hf := hP.fin
    have hl := Lb_mono P (show P.length - 1 + 1 ≤ P.length by omega)
    unfold Signal.exit splitLine
    rw [f1, f3, show P.length - 1 + 1 = P.length by omega]
    unfold nBits at *
    omega
  · have hjm : j < P.length - 1 := by
      apply Nat.lt_of_le_of_ne (by omega)
      intro hje
      rw [hje, stepSigs_dis hP.last] at a5
      simp at a5
    have := base_lt P hjm
    have := Rb_mono P (show j + 1 ≤ P.length by omega)
    have hf := hP.fin
    unfold Signal.exit splitLine
    rw [a4, show P.length - 1 + 1 = P.length by omega]
    omega

end Tiling.Sq3
