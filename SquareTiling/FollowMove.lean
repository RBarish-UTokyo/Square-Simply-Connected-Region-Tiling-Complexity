module

public import SquareTiling.FollowNew
import Lean.Elab.Tactic.Omega

/-!
# How the ends of the main interval move

The left end of the main interval moves only on entry lines (by `27` columns to the left) and on
split lines (to the right, by the stored bits that the step removes); the right end moves only on
exit lines (by `27` columns to the left) and on join lines (to the right, by the stored bits that
the step creates). On the line above its join line an upper branch has all its slots, and on its
split line a lower branch has all its slots.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem sig_index {P : Plan} {s : Signal} (hs : s ∈ signals P) :
    ∃ k, k < nSigs P ∧ sigAt P k = s ∧ (signals P)[k]? = some s := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
  have hlt : k < nSigs P := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨k, hlt, ?_, hk⟩
  unfold sigAt; rw [hk]; rfl

/-- The moves of the left end of the main interval. -/
theorem mainL_cases (P : Plan) (t : Int) :
    mainL P t = mainL P (t - 1) ∨
    (∃ k, k < nSigs P ∧ (sigAt P k).entry = t ∧ mainL P t + 27 = mainL P (t - 1) ∧
      nIn P (t - 1) = k) ∨
    (∃ i, i < P.length ∧ splitLine P i = t ∧ Lrow P (t - 1) = Lb P i ∧ Lrow P t = Lb P (i + 1) ∧
      nIn P t = nPlus P i ∧ nIn P (t - 1) = nPlus P i) := by
  by_cases he : ∃ s ∈ signals P, s.entry = t
  · obtain ⟨s, hs, hst⟩ := he
    obtain ⟨k, hk, hks, hget⟩ := sig_index hs
    right; left
    have hn := nIn_entry P hget
    rw [hst] at hn
    have hL : Lrow P t = Lrow P (t - 1) := by
      apply Lrow_stable
      intro i _ h
      have := (join_split_even P i).2
      have := (entry_exit_odd s).1
      omega
    refine ⟨k, hk, by rw [hks, hst], ?_, hn.1⟩
    unfold mainL xi
    rw [hL, hn.1, hn.2]
    push_cast
    omega
  · by_cases hs : ∃ i, i < P.length ∧ splitLine P i = t
    · obtain ⟨i, hi, hit⟩ := hs
      right; right
      have hb1 : Lrow P (t - 1) = Lb P i := by
        apply Lrow_before P hi
        · intro k hk
          subst hk
          have := splitLine_lt P ((show k < k + 1 by omega))
          omega
        · omega
      have hb2 : Lrow P t = Lb P (i + 1) := by
        apply Lrow_split P hi (by omega)
        intro _
        have := splitLine_lt P ((show i < i + 1 by omega))
        omega
      exact ⟨i, hi, hit, hb1, hb2, nIn_split P i (by omega) (by omega),
        nIn_split P i (by omega) (by omega)⟩
    · left
      have hL : Lrow P t = Lrow P (t - 1) := by
        apply Lrow_stable
        intro i hi h
        exact hs ⟨i, hi, h⟩
      have hN : nIn P t = nIn P (t - 1) := by
        apply nIn_stable
        intro s hsm h
        exact he ⟨s, hsm, h⟩
      unfold mainL
      rw [hL, hN]

/-- The moves of the right end of the main interval. -/
theorem mainR_cases (P : Plan) (t : Int) :
    mainR P t = mainR P (t - 1) ∨
    (∃ k, k < nSigs P ∧ (sigAt P k).exit = t ∧ mainR P t + 27 = mainR P (t - 1) ∧
      nOut P (t - 1) = k) ∨
    (∃ i, i < P.length ∧ joinLine P i = t ∧ Rrow P (t - 1) = Rb P i ∧ Rrow P t = Rb P (i + 1) ∧
      nOut P t = nMinus P i ∧ nOut P (t - 1) = nMinus P i) := by
  by_cases he : ∃ s ∈ signals P, s.exit = t
  · obtain ⟨s, hs, hst⟩ := he
    obtain ⟨k, hk, hks, hget⟩ := sig_index hs
    right; left
    have hn := nOut_exit P hget
    rw [hst] at hn
    have hR : Rrow P t = Rrow P (t - 1) := by
      apply Rrow_stable
      intro i _ h
      have := (join_split_even P i).1
      have := (entry_exit_odd s).2
      omega
    refine ⟨k, hk, by rw [hks, hst], ?_, hn.1⟩
    unfold mainR xi
    rw [hR, hn.1, hn.2]
    push_cast
    omega
  · by_cases hs : ∃ i, i < P.length ∧ joinLine P i = t
    · obtain ⟨i, hi, hit⟩ := hs
      right; right
      have hb1 : Rrow P (t - 1) = Rb P i := by
        apply Rrow_before P hi
        · intro k hk
          subst hk
          have := joinLine_lt P ((show k < k + 1 by omega))
          omega
        · omega
      have hb2 : Rrow P t = Rb P (i + 1) := by
        apply Rrow_join P hi (by omega)
        intro _
        have := joinLine_lt P ((show i < i + 1 by omega))
        omega
      exact ⟨i, hi, hit, hb1, hb2, nOut_join P i (by omega) (by omega),
        nOut_join P i (by omega) (by omega)⟩
    · left
      have hR : Rrow P t = Rrow P (t - 1) := by
        apply Rrow_stable
        intro i hi h
        exact hs ⟨i, hi, h⟩
      have hN : nOut P t = nOut P (t - 1) := by
        apply nOut_stable
        intro s hsm h
        exact he ⟨s, hsm, h⟩
      unfold mainR
      rw [hR, hN]

/-! ## Slots of a full branch -/

theorem slotOf_spec (o : Int) (h1 : 0 ≤ o) (h2 : o < 15562) :
    slotOf o < 8 ∧ slotOff (slotOf o) ≤ o ∧ o < slotOff (slotOf o) + slotWidth (slotOf o) ∧
      (o < 13436 → slotOf o ≠ 6) := by
  unfold slotOf
  repeat' split
  all_goals simp [slotOff, slotWidth] <;> omega

/-- On the line above its join line, the upper branch of step `i` covers all its columns. -/
theorem upper_full {P : Plan} {i : Nat} (hi : i < P.length) {z : Int} (h1 : ubX P i ≤ z)
    (h2 : z < ubX P i + 15562 * creAt P i - 2126) : upperBranch P (z, joinLine P i - 1) := by
  have hc := creAt_le P i
  obtain ⟨e, o, he, ho1, ho2⟩ : ∃ (e : Nat) (o : Int), z = ubX P i + 15562 * e + o ∧ 0 ≤ o ∧
      o < 15562 := ⟨((z - ubX P i) / 15562).toNat, (z - ubX P i) % 15562, by omega, by omega, by omega⟩
  obtain ⟨s1, s2, s3, s4⟩ := slotOf_spec o ho1 ho2
  have hb := slot_bounds (slotOf o) s1
  have hxa := xi_add P (Rb P i) e (nMinus P i)
  have hec : e < creAt P i := by
    apply Nat.lt_of_not_ge; intro hge
    omega
  refine ⟨i, e, slotOf o, hi, hec, s1, fun h6 => ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.lt_of_not_ge; intro hge
    have := s4
    rw [h6] at this
    have : e + 1 = creAt P i := by omega
    have : o < 13436 := by omega
    exact s4 this h6
  · simp only; unfold ubX at he; omega
  · simp only; unfold ubX at he; omega
  · simp only
    rw [upperTop_eq]
    unfold joinLine
    have := Rb_succ P i
    push_cast
    omega
  · simp only; omega

/-- On its split line, the lower branch of step `i` covers the columns of the six markers and
of the storage stack of every stored bit that the step removes. -/
theorem lower_full {P : Plan} {i : Nat} (hi : i < P.length) {e : Nat} (hec : e < remAt P i)
    {z : Int} (h1 : lbX P i + 15562 * e ≤ z) (h2 : z < lbX P i + 15562 * e + 13436) :
    lowerBranch P (z, splitLine P i) := by
  have hc := remAt_le P i
  obtain ⟨o, he, ho1, ho2⟩ : ∃ o : Int, z = lbX P i + 15562 * e + o ∧ 0 ≤ o ∧ o < 13436 :=
    ⟨z - lbX P i - 15562 * e, by omega, by omega, by omega⟩
  obtain ⟨s1, s2, s3, s4⟩ := slotOf_spec o ho1 (by omega)
  have hb := slot_bounds (slotOf o) s1
  have hxa := xi_add P (Lb P i) e (nPlus P i)
  refine ⟨i, e, slotOf o, hi, hec, s1, s4 ho2, ?_, ?_, ?_, ?_⟩
  · simp only; unfold lbX at he; omega
  · simp only; unfold lbX at he; omega
  · simp only; omega
  · simp only
    rw [lowerBot_eq]
    unfold splitLine
    have := Lb_succ P i
    push_cast
    omega

end Tiling.Sq3
