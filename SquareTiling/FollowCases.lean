module

public import SquareTiling.FollowChange
import Lean.Elab.Tactic.Omega

/-!
# The six kinds of changes of the region

A column that belongs to the region in row `t - 1` but not in row `t` lies in the last `27`
columns of the main interval on the exit line of a signal, in the slot of the bridge after a
stored bit that a step removes on its split line, or in a slot of a lower branch on its bottom
line (`out_cases`). A column that belongs to the region in row `t` but not in row `t - 1` lies
in the `27` columns left of the main interval on the entry line of a signal, in the slot of the
bridge before the stored bits that a step creates on its join line, or in a slot of an upper
branch on its top line (`in_cases`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem nPlus_last {P : Plan} (hP : Valid P) : nPlus P (P.length - 1) = nSigs P := by
  unfold nPlus nSigs
  rw [List.countP_eq_length]
  intro s hs
  simp only [decide_eq_true_eq]
  have h2 := hP.two
  rcases sig_cases' hs with ⟨k, e, hk, he, rfl⟩ | ⟨j, hj, a1, a2, a3, a4, a5⟩
  · have hb := guard_level_bounds P k e he
    have := base_mono P (show k + 1 ≤ P.length - 1 by omega)
    omega
  · have hjm : j < P.length - 1 := by
      apply Nat.lt_of_le_of_ne (by omega)
      intro hje
      rw [hje, stepSigs_dis hP.last] at a5
      simp at a5
    have := base_lt P hjm
    omega

theorem nOut_last {P : Plan} (hP : Valid P) :
    nOut P (splitLine P (P.length - 1) - 1) = nSigs P := by
  unfold nOut nSigs
  rw [List.countP_eq_length]
  intro s hs
  simp only [decide_eq_true_eq]
  have := exit_lt_last_split hP hs
  omega

/-- On the split line of the discard, the main interval of the row above is its lower
branch. -/
theorem main_to_lower_last {P : Plan} (hP : Valid P) {z : Int}
    (h : mainPart P (z, splitLine P (P.length - 1) - 1)) :
    lowerBranch P (z, splitLine P (P.length - 1)) := by
  obtain ⟨_, _, h3, h4⟩ := h
  simp only at h3 h4
  have h2 := hP.two
  have hm : P.length - 1 < P.length := by omega
  have hLb : Lrow P (splitLine P (P.length - 1) - 1) = Lb P (P.length - 1) := by
    apply Lrow_before P hm
    · intro k hk
      have := splitLine_lt P (show k < P.length - 1 by omega)
      omega
    · omega
  have hin := nIn_split P (P.length - 1) (y := splitLine P (P.length - 1) - 1)
    (Int.le_refl _) (by omega)
  have hRr : Rrow P (splitLine P (P.length - 1) - 1) = Rb P (P.length - 1 + 1) :=
    Rrow_join P hm (by have := joinLine_last_lt P hP; omega) (fun h => by omega)
  rw [show P.length - 1 + 1 = P.length by omega] at hRr
  have hf := hP.fin
  have hl := hP.Lb_last
  have hr1 := hP.remAt_last
  have hL1 := Lb_succ P (P.length - 1)
  rw [show P.length - 1 + 1 = P.length by omega] at hL1
  have hout := nOut_last hP
  have hpl := nPlus_last hP
  rw [hLb, hin] at h3
  rw [hRr, hout] at h4
  apply lower_full hm (e := 0) (by omega)
  · unfold lbX; simp only [Int.natCast_zero, Int.mul_zero, Int.add_zero]; exact h3
  · unfold lbX
    unfold xi at h4 ⊢
    rw [hpl]
    push_cast at hL1 hf ⊢
    omega

/-- The left end of the main interval moves right only on a split line, by the stored bits that
the step removes. -/
theorem mainL_up {P : Plan} {t z : Int} (h1 : mainL P (t - 1) ≤ z) (h2 : z < mainL P t) :
    ∃ i, i < P.length ∧ splitLine P i = t ∧ mainL P (t - 1) = lbX P i ∧
      mainL P t = lbX P i + 15562 * remAt P i := by
  rcases mainL_cases P t with h | ⟨k, _, _, h, _⟩ | ⟨i, hi, hs, ha, hb, hc, hd⟩
  · omega
  · omega
  · refine ⟨i, hi, hs, ?_, ?_⟩
    · unfold mainL lbX; rw [ha, hd]
    · unfold mainL lbX; rw [hb, hc, xi_succ_eq']

/-- The right end of the main interval moves left only on an exit line, by `27` columns. -/
theorem mainR_down {P : Plan} {t z : Int} (h1 : mainR P t ≤ z) (h2 : z < mainR P (t - 1)) :
    ∃ k, k < nSigs P ∧ (sigAt P k).exit = t ∧ mainR P t + 27 = mainR P (t - 1) := by
  rcases mainR_cases P t with h | ⟨k, hk, hx, h, _⟩ | ⟨i, hi, hs, ha, hb, hc, hd⟩
  · omega
  · exact ⟨k, hk, hx, h⟩
  · exfalso
    have : mainR P (t - 1) ≤ mainR P t := by
      unfold mainR; rw [ha, hb, hc, hd, xi_succ_eq]; omega
    omega

/-- The left end of the main interval moves left only on an entry line, by `27` columns. -/
theorem mainL_down {P : Plan} {t z : Int} (h1 : mainL P t ≤ z) (h2 : z < mainL P (t - 1)) :
    ∃ k, k < nSigs P ∧ (sigAt P k).entry = t ∧ mainL P t + 27 = mainL P (t - 1) := by
  rcases mainL_cases P t with h | ⟨k, hk, hx, h, _⟩ | ⟨i, hi, hs, ha, hb, hc, hd⟩
  · omega
  · exact ⟨k, hk, hx, h⟩
  · exfalso
    have : mainL P (t - 1) ≤ mainL P t := by
      unfold mainL; rw [ha, hb, hc, hd, xi_succ_eq']; omega
    omega

/-- The right end of the main interval moves right only on a join line, by the stored bits that
the step creates. -/
theorem mainR_up {P : Plan} {t z : Int} (h1 : mainR P (t - 1) ≤ z) (h2 : z < mainR P t) :
    ∃ i, i < P.length ∧ joinLine P i = t ∧ mainR P (t - 1) = ubX P i - 2126 ∧
      mainR P t = ubX P i + 15562 * creAt P i - 2126 := by
  rcases mainR_cases P t with h | ⟨k, _, _, h, _⟩ | ⟨i, hi, hs, ha, hb, hc, hd⟩
  · omega
  · omega
  · refine ⟨i, hi, hs, ?_, ?_⟩
    · unfold mainR ubX; rw [ha, hd]
    · unfold mainR ubX; rw [hb, hc, xi_succ_eq]

/-- **Columns that leave the region on a line.** -/
theorem out_cases {P : Plan} (hP : Valid P) {t z : Int} (h1 : region P (z, t - 1))
    (h2 : ¬ region P (z, t)) :
    (∃ k, k < nSigs P ∧ (sigAt P k).exit = t ∧ mainR P t ≤ z ∧ z < mainR P t + 27) ∨
    (∃ i e, i + 1 < P.length ∧ e < remAt P i ∧ splitLine P i = t ∧
      lbX P i + 15562 * e + 13436 ≤ z ∧ z < lbX P i + 15562 * (e + 1)) ∨
    (∃ i e q, LSlot P i e q ∧ lowerBot P i e q = t ∧ xi P (Lb P i + e) (nPlus P i) + slotOff q ≤ z ∧
      z < xi P (Lb P i + e) (nPlus P i) + slotOff q + slotWidth q) := by
  rcases zone h1 with ⟨hl, _⟩ | ⟨hm, hm1, hm2⟩ | ⟨hu, _⟩
  · obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := hl
    by_cases hb : lowerBot P i e q = t
    · exact Or.inr (Or.inr ⟨i, e, q, ⟨hi, he, hq, h6⟩, hb, hx1, hx2⟩)
    · exfalso
      have hy1' : splitLine P i ≤ t - 1 := hy1
      have hy2' : t - 1 < lowerBot P i e q := hy2
      exact h2 (Or.inr (Or.inr ⟨i, e, q, hi, he, hq, h6, hx1, hx2,
        (show splitLine P i ≤ t by omega), (show t < lowerBot P i e q by omega)⟩))
  · obtain ⟨r1, r2, -, -⟩ := id hm
    simp only at r1 r2
    by_cases hV : t = splitLine P (P.length - 1)
    · exfalso
      subst hV
      exact h2 (Or.inr (Or.inr (main_to_lower_last hP hm)))
    · have hrow : joinLine P 0 ≤ t ∧ t < splitLine P (P.length - 1) := by omega
      have hnot : ¬ (mainL P t ≤ z ∧ z < mainR P t) := by
        intro h; exact h2 (Or.inl ⟨hrow.1, hrow.2, h.1, h.2⟩)
      by_cases hz : mainL P t ≤ z
      · left
        have hz2 : mainR P t ≤ z := by
          apply Classical.byContradiction; intro h; exact hnot ⟨hz, by omega⟩
        obtain ⟨k, hk, hx, h⟩ := mainR_down hz2 hm2
        exact ⟨k, hk, hx, hz2, by omega⟩
      · right; left
        obtain ⟨i, hi, hs, ha, hb⟩ := mainL_up hm1 (by omega)
        have hi1 : i + 1 < P.length := by
          apply Nat.lt_of_not_ge; intro hge
          have := splitLine_le P (show P.length - 1 ≤ i by omega)
          omega
        obtain ⟨e, he1, he2⟩ : ∃ e : Nat, lbX P i + 15562 * e ≤ z ∧
            z < lbX P i + 15562 * (e + 1) :=
          ⟨((z - lbX P i) / 15562).toNat, by omega, by omega⟩
        have her : e < remAt P i := by
          apply Nat.lt_of_not_ge; intro hge
          have : (15562 : Int) * remAt P i ≤ 15562 * e :=
            Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hge) (by decide)
          omega
        have hz3 : lbX P i + 15562 * e + 13436 ≤ z := by
          apply Classical.byContradiction; intro hlt
          exact h2 (by rw [← hs]; exact Or.inr (Or.inr (lower_full hi her he1 (by omega))))
        exact ⟨i, e, hi1, her, hs, hz3, he2⟩
  · exfalso
    obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := hu
    have hf := upper_facts (x := z) (y := t - 1) hi he hq h6 hx1 hx2 hy1 hy2
    by_cases hj : t = joinLine P i
    · subst hj
      exact h2 (Or.inl (upper_to_main hP hi hf.1 hf.2.1))
    · have hy1' : upperTop P i e q ≤ t - 1 := hy1
      have hy2' : t - 1 < joinLine P i := hy2
      exact h2 (Or.inr (Or.inl ⟨i, e, q, hi, he, hq, h6, hx1, hx2,
        (show upperTop P i e q ≤ t by omega), (show t < joinLine P i by omega)⟩))

/-- **Columns that enter the region on a line.** -/
theorem in_cases {P : Plan} (hP : Valid P) {t z : Int} (h1 : ¬ region P (z, t - 1))
    (h2 : region P (z, t)) :
    (∃ k, k < nSigs P ∧ (sigAt P k).entry = t ∧ mainL P t ≤ z ∧ z < mainL P t + 27) ∨
    (∃ i, 1 ≤ i ∧ i < P.length ∧ Rb P i < Rb P (i + 1) ∧ joinLine P i = t ∧
      ubX P i - 2126 ≤ z ∧ z < ubX P i) ∨
    (∃ i e q, USlot P i e q ∧ upperTop P i e q = t ∧ xi P (Rb P i + e) (nMinus P i) + slotOff q ≤ z ∧
      z < xi P (Rb P i + e) (nMinus P i) + slotOff q + slotWidth q) := by
  rcases zone h2 with ⟨hl, _⟩ | ⟨hm, hm1, hm2⟩ | ⟨hu, _⟩
  · exfalso
    obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := hl
    have hf := lower_facts (x := z) (y := t) hi he hq h6 hx1 hx2 hy1 hy2
    by_cases hs : t = splitLine P i
    · subst hs
      exact h1 (Or.inl (lower_to_main hP hi hf.1 hf.2.1))
    · have hy1' : splitLine P i ≤ t := hy1
      have hy2' : t < lowerBot P i e q := hy2
      exact h1 (Or.inr (Or.inr ⟨i, e, q, hi, he, hq, h6, hx1, hx2,
        (show splitLine P i ≤ t - 1 by omega), (show t - 1 < lowerBot P i e q by omega)⟩))
  · obtain ⟨r1, r2, -, -⟩ := id hm
    simp only at r1 r2
    by_cases hU : t = joinLine P 0
    · exfalso
      subst hU
      exact h1 (Or.inr (Or.inl (main_to_upper_zero hP hm)))
    · have hrow : joinLine P 0 ≤ t - 1 ∧ t - 1 < splitLine P (P.length - 1) := by omega
      have hnot : ¬ (mainL P (t - 1) ≤ z ∧ z < mainR P (t - 1)) := by
        intro h; exact h1 (Or.inl ⟨hrow.1, hrow.2, h.1, h.2⟩)
      by_cases hz : mainL P (t - 1) ≤ z
      · right; left
        have hz2 : mainR P (t - 1) ≤ z := by
          apply Classical.byContradiction; intro h; exact hnot ⟨hz, by omega⟩
        obtain ⟨i, hi, hs, ha, hb⟩ := mainR_up hz2 hm2
        have hz3 : z < ubX P i := by
          apply Classical.byContradiction; intro hle
          exact h1 (by rw [← hs]; exact Or.inr (Or.inl (upper_full hi (by omega) (by omega))))
        have hi1 : 1 ≤ i := by
          apply Nat.pos_of_ne_zero; intro h0; subst h0; exact hU hs.symm
        refine ⟨i, hi1, hi, ?_, hs, by omega, hz3⟩
        have := Rb_succ P i
        have hr : 0 < creAt P i := by
          apply Nat.pos_of_ne_zero; intro h0; rw [h0] at hb; omega
        omega
      · left
        obtain ⟨k, hk, hx, h⟩ := mainL_down hm1 (by omega)
        exact ⟨k, hk, hx, hm1, by omega⟩
  · obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := hu
    by_cases ht : upperTop P i e q = t
    · exact Or.inr (Or.inr ⟨i, e, q, ⟨hi, he, hq, h6⟩, ht, hx1, hx2⟩)
    · exfalso
      have hy1' : upperTop P i e q ≤ t := hy1
      have hy2' : t < joinLine P i := hy2
      exact h1 (Or.inr (Or.inl ⟨i, e, q, hi, he, hq, h6, hx1, hx2,
        (show upperTop P i e q ≤ t - 1 by omega), (show t - 1 < joinLine P i by omega)⟩))

end Tiling.Sq3
