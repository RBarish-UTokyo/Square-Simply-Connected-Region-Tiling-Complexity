module

public import SquareTiling.FollowEvX
import Lean.Elab.Tactic.Omega

/-!
# The balance on the entry line of a signal

On the entry line `t` of a signal `k`, the left end of the main part moves left by `27`. The
right end stays, unless another signal leaves on the same line; then it moves left by `27` as
well, and the block of that exit lies right of a square of the main part that crosses `t`
(`main_cross`). The column left of the new left end is outside the region in the rows `t - 1`
and `t` (`entry_cells`). The block of the entry begins left of the new cells, ends at the latest
at the crossing square, and is a run that gains `27` cells, so exactly one more square `A`
begins in it than ends, and the new stack of the block is the signal `k` (`ev_entry`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The slots of a lower branch end above the last row of the lower branch. -/
theorem lowerBot_lt {P : Plan} {i e q : Nat} (hs : LSlot P i e q) :
    lowerBot P i e q < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
  obtain ⟨_, he, hq, h6⟩ := hs
  have hL1 := Lb_succ P i
  rw [lowerBot_eq]
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [slotBot, dq] <;> omega

/-- The rows around the entry line of a signal. The right end of the main interval stays, or
it moves left by `27` if another signal leaves on the same line. -/
theorem entry_rows {P : Plan} (hP : Valid P) {k : Nat} (hk : k < nSigs P) {t : Int}
    (ht : (sigAt P k).entry = t) :
    nIn P (t - 1) = k ∧ mainL P t + 27 = mainL P (t - 1) ∧
      (mainR P t ≤ mainR P (t - 1) ∧ mainR P (t - 1) ≤ mainR P t + 27) ∧
      joinLine P 0 ≤ t - 1 ∧ t < splitLine P (P.length - 1) := by
  have hs := sigAt_mem P hk
  have hn := nIn_entry P (sigAt_get P hk)
  rw [ht] at hn
  have hodd := (entry_exit_odd (sigAt P k)).1
  have hL : Lrow P t = Lrow P (t - 1) := by
    apply Lrow_stable
    intro i _ h
    have := (join_split_even P i).2
    omega
  have hR : Rrow P t = Rrow P (t - 1) := by
    apply Rrow_stable
    intro i _ h
    have := (join_split_even P i).1
    omega
  refine ⟨hn.1, ?_, ?_, ?_, ?_⟩
  · unfold mainL xi
    rw [hL, hn.1, hn.2]
    push_cast
    omega
  · rcases mainR_cases P t with h | ⟨k', _, _, h, _⟩ | ⟨i, _, hs', _⟩
    · omega
    · omega
    · have := (join_split_even P i).1
      omega
  · have h0 := hP.base_zero
    have hl := sig_level_ge hs
    have hR0 : Rb P 0 = 0 := rfl
    have he : (sigAt P k).entry = (sigAt P k).level * 2126 + 57402 * (sigAt P k).lo - 27 := rfl
    unfold joinLine
    omega
  · have := entry_lt_exit hP hs
    have := exit_lt_last_split hP hs
    omega

/-- The cells of the rows `t - 1` and `t` from the column left of the new left end of the main
part to the right end of the main part of row `t - 1`, on the entry line `t` of a signal. -/
theorem entry_cells {P : Plan} (hP : Valid P) {k : Nat} (hk : k < nSigs P) {t : Int}
    (ht : (sigAt P k).entry = t) {x : Int} (hx1 : mainL P t - 1 ≤ x)
    (hx2 : x ≤ mainR P (t - 1)) :
    (region P (x, t - 1) ↔ mainL P t + 27 ≤ x ∧ x < mainR P (t - 1)) ∧
    (region P (x, t) ↔ mainL P t ≤ x ∧ x < mainR P t) := by
  obtain ⟨_, hL, hR, j0, jl⟩ := entry_rows hP hk ht
  constructor
  · constructor
    · intro h
      rcases zone h with ⟨_, h1⟩ | ⟨_, h1, h2⟩ | ⟨_, h1⟩ <;> omega
    · intro h
      exact region_of_main j0 (by omega) (by omega) h.2
  · constructor
    · intro h
      rcases zone h with ⟨_, h1⟩ | ⟨_, h1, h2⟩ | ⟨_, h1⟩ <;> omega
    · intro h
      exact region_of_main (by omega) jl h.1 h.2

/-- **The balance on the entry line of a signal.** -/
theorem ev_entry {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {k : Nat} (hk : k < nSigs P)
    (ht : (sigAt P k).entry = t) {a b z : Int} (hb : IsBlock P L t a b) (hz : a < z ∧ z < b)
    (hz1 : mainL P t ≤ z) (hz2 : z < mainL P t + 27) : Balanced P L (home P) t a b := by
  obtain ⟨hI, hL, hR, j0, jl⟩ := entry_rows hP hk ht
  have hm2 := mainL_lt_mainR hP (show joinLine P 0 ≤ t by omega) jl
  have hodd := (entry_exit_odd (sigAt P k)).1
  have hc : ∀ x, mainL P t - 1 ≤ x → x ≤ mainR P (t - 1) →
      (region P (x, t - 1) ↔ mainL P t + 27 ≤ x ∧ x < mainR P (t - 1)) ∧
      (region P (x, t) ↔ mainL P t ≤ x ∧ x < mainR P t) :=
    fun x h1 h2 => entry_cells hP hk ht h1 h2
  -- a square of the main part that crosses `t`
  obtain ⟨c, hcL, cc1, cc2, cx1, cx2⟩ := main_cross hP T D I j0 (by omega)
  have hwc := T.width_pos hcL
  have hsepC : Sep P L t c.x := Or.inl ⟨c, hcL, cc1, cc2, Int.le_refl _, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, M = mainL P t := ⟨_, rfl⟩
  have hsepM : Sep P L t (M - 1) := Or.inr
    ⟨fun h => by have := (hc _ (by omega) (by omega)).1.mp h; omega,
     fun h => by have := (hc _ (by omega) (by omega)).2.mp h; omega⟩
  have nonsep : ∀ x, M ≤ x → x < M + 27 → ¬ Sep P L t x := by
    intro x h1 h2 hs
    rcases hs with ⟨c, hcm, c1, _, c3, c4⟩ | ⟨_, n2⟩
    · have := (hc x (by omega) (by omega)).1.mp (T.cell_mem hcm c3 c4 c1); omega
    · exact n2 ((hc x (by omega) (by omega)).2.mpr ⟨by omega, by omega⟩)
  have ha : a = M - 1 := by
    rcases Int.lt_trichotomy a (M - 1) with h | h | h
    · exact absurd hsepM (hb.2.2.2 _ h (by omega))
    · exact h
    · exact absurd hb.1 (nonsep a (by omega) (by omega))
  subst a
  have hbC : b ≤ c.x := by
    apply Classical.byContradiction
    intro h
    exact hb.2.2.2 _ (by omega) (by omega) hsepC
  have hbN : b ≤ mainR P t := by omega
  have hbM : M + 27 ≤ b := by
    apply Classical.byContradiction
    intro h
    exact nonsep b (by omega) (by omega) hb.2.1
  obtain ⟨hone, hwid⟩ := run_block_in hP T D I hb (p := M + 27) ⟨by omega, hbM⟩
    (fun x h1 h2 => by rw [(hc x (by omega) (by omega)).1]; omega)
    (fun x h1 h2 => (hc x (by omega) (by omega)).2.mpr ⟨by omega, by omega⟩)
  unfold wsum at hwid
  have hw1 := widths_in (cntBetween L (t - 1) .a (M - 1 + 1) b)
    (cntBetween L (t - 1) .b (M - 1 + 1) b) (cntBetween L (t - 1) .c (M - 1 + 1) b)
    (cntBetween L t .a (M - 1 + 1) b) (cntBetween L t .b (M - 1 + 1) b)
    (cntBetween L t .c (M - 1 + 1) b) (by omega) (hone .a) (hone .b) (hone .c)
  -- no stack ends in the block
  have cont : ∀ r ∈ L, r.Covers (t - 1) → M - 1 < r.x → r.x < b →
      last P (labOf P L r) ≠ t := by
    intro r hr hcr hxr hxb hl
    have hw := T.width_pos hr
    rcases stop_cases hP I hr hcr hl with ⟨k', h1, hk', h3⟩ | ⟨i, e, q, -, -, -, h4⟩ |
        ⟨i, e, -, -, -, h4⟩
    · -- a signal that leaves on `t` stands right of the square `c`, in the block of its exit
      have hmR := mainR_exit P (sigAt_mem P hk') h3
      have hns : ¬ Sep P L t (mainR P t) := by
        have hx := exit_cells hP hk' h3 (x := mainR P t) (by omega) (by omega)
        rintro (⟨c', hc', _, c2, c3, c4⟩ | ⟨n1, _⟩)
        · have := hx.2.mp (T.cell_mem hc' c3 c4 c2); omega
        · exact n1 (hx.1.mpr (by omega))
      obtain ⟨a', b', hb', hz'⟩ := block_around T D hns
      have hx := (ev_exit hP T D I hk' h3 hb' hz' (Int.le_refl _) (by omega)).2 r hr hcr h1
      have : c.x ≤ a' := by
        apply Classical.byContradiction
        intro h
        exact hb'.2.2.2 c.x (by omega) (by omega) hsepC
      omega
    · omega
    · have := (join_split_even P i).2
      omega
  have hE : ∀ K, cE P L t K (M - 1) b = cntBetween L (t - 1) K (M - 1 + 1) b := by
    intro K
    rw [← cEnd_block T D hb K]
    unfold cE
    apply List.countP_congr
    intro r hr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨c1, c2, c3, _, c5, c6⟩
      exact ⟨c1, c2, c3, c5, c6⟩
    · rintro ⟨c1, c2, c3, c5, c6⟩
      refine ⟨c1, c2, c3, ?_, c5, c6⟩
      have hxa : r.x ≠ M - 1 := fun hx => block_left T hb (Or.inl rfl) hr c1 hx
        (fun h => by unfold PRect.Covers at h; omega)
      exact cont r hr c1 (by omega) c6
  -- the new stacks of the block
  have uniqA : ∀ S, S ∈ allStk P .a → first P S = t → S = .a k := by
    intro S hS hf
    obtain ⟨hkS, hvS⟩ := mem_allStk.mp hS
    cases S with
    | a k' =>
      have h1 := (nIn_entry P (sigAt_get P hvS)).1
      have hf' : (sigAt P k').entry = t := hf
      rw [hf', hI] at h1
      rw [h1]
    | b n => simp [Stk.kind] at hkS
    | c j => simp [Stk.kind] at hkS
  have hNa : cN P (home P) t .a (M - 1) b = 1 := by
    unfold cN
    apply Nat.le_antisymm
    · apply countP_le_one (allStk_nodup P .a)
      intro S1 g1 S2 g2 p1 p2
      simp only [decide_eq_true_eq] at p1 p2
      exact (uniqA S1 g1 p1.1).trans (uniqA S2 g2 p2.1).symm
    · apply List.countP_pos_iff.mpr
      refine ⟨.a k, mem_allStk.mpr ⟨rfl, hk⟩, ?_⟩
      simp only [decide_eq_true_eq]
      have hh : home P (.a k) = mainL P t := by
        show mainL P (sigAt P k).entry = mainL P t
        rw [ht]
      exact ⟨ht, by rw [hh]; omega, by rw [hh]; omega⟩
  have hNbc : ∀ K, K ≠ .a → cN P (home P) t K (M - 1) b = 0 := by
    intro K hK
    unfold cN
    rw [List.countP_eq_zero]
    intro S hS h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hf, h1, h2⟩ := h
    obtain ⟨hkS, hvS⟩ := mem_allStk.mp hS
    rcases new_home_cases hP hvS hf with ⟨k', hS', -, -⟩ |
        ⟨i, e, q, -, -, -, -, hh, hR1, -, -⟩ | ⟨i, -, -, -, hj, -, -⟩
    · rw [hS'] at hkS
      exact hK hkS.symm
    · omega
    · have := (join_split_even P i).1
      omega
  intro K
  rw [cB_block T D hb K, hE K]
  cases K with
  | a => rw [hNa]; exact hw1.1
  | b => rw [hNbc .b (by simp)]; exact hw1.2.1
  | c => rw [hNbc .c (by simp)]; exact hw1.2.2

end Tiling.Sq3
