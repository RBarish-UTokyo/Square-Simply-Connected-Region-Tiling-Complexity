module

public import SquareTiling.FollowStepC
import Lean.Elab.Tactic.Omega

/-!
# Storage stacks in their first rows, and signals at the ends of the main interval

In the first row of a storage stack its upper branch is filled, so the storage stack and the
markers of its stored bit stand at their homes, and the storage stack stands between the
markers `2` and `3` (`top_mid`).

In its first row a signal is the leftmost stack of the main interval (`entry_left`): the
square at the left end of the main interval begins on the entry line; a signal there would be
older than the new one and stand right of it, and a stack of `B`'s or a storage stack there would
stand left of the marker `0` of the leftmost stored bit, which crosses the entry line. In the
same way a signal is the rightmost stack of the main interval in its last row (`exit_right`),
where the marker `5` of the rightmost stored bit crosses the exit line.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

section

variable {P : Plan} {L : List PRect}

/-- In its first row, a storage stack stands between the markers `2` and `3` of its stored
bit. -/
theorem top_mid (_hP : Valid P) {y : Int} (I : Inv P L y) {r r' : PRect} (hr : r ∈ L)
    (hr' : r' ∈ L) {j q : Nat} (hy : y = first P (.c j)) (hc : r.Covers y) (hc' : r'.Covers y)
    (hl : labOf P L r = .c j) (hl' : labOf P L r' = .b (7 * j + q)) (hq : q ≤ 5) :
    (q ≤ 2 → r'.x < r.x) ∧ (3 ≤ q → r.x < r'.x) := by
  have hp := (I.row.rank r hr hc).present
  rw [hl] at hp
  have hp' := (I.row.rank r' hr' hc').present
  rw [hl'] at hp'
  have hj : j < nBits P := hp.1
  obtain ⟨c1, c2, c3⟩ := creator_spec P hj
  have hce := ce_add P hj
  have hsl : USlot P (creator P j) (ce P j) 7 :=
    ⟨c1, by have := Rb_succ P (creator P j); omega, by omega, by omega⟩
  obtain ⟨u1, u2, u3⟩ := utop_rows hsl
  have hft : first P (.c j) = upperTop P (creator P j) (ce P j) 7 := rfl
  have hup' : upBit (.b (7 * j + q)) = j := by
    simp only [upBit]
    rw [show (7 * j + q) / 7 = j by omega, ite_eq_right (by omega), Nat.add_zero]
  have e1 := I.exact r hr hc (by rw [hl]; exact ⟨by simp [Stk.kind], hp, by
      show y < joinLine P (creator P j); omega⟩) (by rw [hl]; show y < fillEnd P (creator P j); omega)
  have e2 := I.exact r' hr' hc' (by rw [hl']; exact ⟨by simp [Stk.kind], hp', by
      rw [hup']; omega⟩) (by rw [hl', hup']; omega)
  rw [hl] at e1
  rw [hl'] at e2
  have h1 : home P (.c j) = xi P j (nMinus P (creator P j)) + 6378 := rfl
  have h2 : home P (.b (7 * j + q)) = xi P j (nMinus P (creator P j)) + slotOff q := by
    simp only [home, hup']
    rw [show (7 * j + q) / 7 = j by omega, show (7 * j + q) % 7 = q by omega]
  rw [h1] at e1
  rw [h2] at e2
  rcases slotOff_vals q (by omega) with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] at e2 <;> constructor <;> intro _ <;> omega

/-- A cell of the region lies in a square of the tiling. -/
theorem rect_at {y x : Int} (T : Tiles (region P) L) (h : region P (x, y)) :
    ∃ r ∈ L, r.Covers y ∧ r.x ≤ x ∧ x < r.x + r.w := by
  obtain ⟨r, hr, ⟨h1, h2⟩, hc⟩ := T.rect_of_mem h
  exact ⟨r, hr, hc, h1, h2⟩

theorem width_le (T : Tiles (region P) L) {r : PRect} (hr : r ∈ L) : r.w ≤ 2126 := by
  have := (T.size r hr).1
  cases h : kindOf r <;> rw [h] at this <;> simp only [Kd.width] at this <;> omega

theorem rrow_le_bits (P : Plan) (y : Int) : Rrow P y ≤ nBits P := by
  unfold Rrow nBits
  apply Rb_mono
  have := List.countP_le_length (p := fun i => decide (joinLine P i ≤ y)) (l := List.range P.length)
  simp only [List.length_range] at this
  exact this

/-- A marker of a stored bit of the main part in a row has a square there. -/
theorem marker_rect (hP : Valid P) {y : Int} (I : Inv P L y) (D : RowDisj L) {j q : Nat}
    (hq : q ≤ 5) (h1 : Lrow P y ≤ j) (h2 : j < Rrow P y) :
    ∃ s ∈ L, s.Covers y ∧ labOf P L s = .b (7 * j + q) ∧ IsMain P y (.b (7 * j + q)) := by
  have hj : j < nBits P := Nat.lt_of_lt_of_le h2 (rrow_le_bits P y)
  have hm : IsMain P y (.b (7 * j + q)) :=
    (isMain_marker_iff P hP hj hq y).mpr ((bit_main_iff P hP hj y).mp ⟨h1, h2⟩)
  obtain ⟨s, hs, hcs, -, hls⟩ := I.row.ex D (K := .b)
    (mem_expK.mpr ⟨rfl, present_marker P hP hj hq hm⟩)
  exact ⟨s, hs, hcs, hls, hm⟩

/-- **A signal is the leftmost stack in its first row.** -/
theorem entry_left (hP : Valid P) (T : Tiles (region P) L) (D : RowDisj L)
    (Iall : ∀ y, Inv P L y) {r : PRect} (hr : r ∈ L) {k : Nat}
    (hl : labOf P L r = .a k) (hy : r.y = first P (.a k)) : r.x = mainL P r.y := by
  generalize ht : r.y = t at hy ⊢
  have I := Iall t
  have I1 := Iall (t - 1)
  have hc : r.Covers t := by
    rw [← ht]; unfold PRect.Covers; have := T.height_pos hr; omega
  have hp := (I.row.rank r hr hc).present
  rw [hl] at hp
  have hk : k < nSigs P := hp.1
  have hent : (sigAt P k).entry = t := by rw [hy]; rfl
  obtain ⟨hn, hL, hR, r1', r2'⟩ := entry_rows hP hk hent
  have hm := mainL_lt_mainR hP (y := t) (by omega) r2'
  have hmain : IsMain P t (.a k) :=
    (isMain_signal_iff P hk t).mpr ((present_signal_iff P hk t).mp hp)
  have hlx := ((I.loc r hr hc).1 (by rw [hl]; exact hmain)).1
  have hcell := entry_cells hP hk hent (x := mainL P t) (by omega) (by omega)
  obtain ⟨r1, hr1, hc1, hx1, hx1'⟩ := rect_at T (hcell.2.mpr ⟨Int.le_refl _, by omega⟩)
  have hhole := (entry_cells hP hk hent (x := mainL P t - 1) (by omega) (by omega)).2
  have hr1x : r1.x = mainL P t := by
    apply Classical.byContradiction; intro h
    have := hhole.mp (T.cell_mem hr1 (by omega) (by omega) hc1)
    omega
  by_cases hrr : r1 = r
  · rw [← hrr]; exact hr1x
  · exfalso
    have hlt : r1.x < r.x := by
      rcases D.disj r1 hr1 r hr t hc1 hc hrr with h | h
      · have := D.wpos r1 hr1; omega
      · have := D.wpos r hr; omega
    have hs := (Iall t).row.rank r1 hr1 hc1
    have hm1 : IsMain P t (labOf P L r1) := lab_main hP I hr1 hc1 (by omega) (by omega)
    -- the leftmost stored bit and its marker `0`
    have hs0 := sigAt_mem P hk
    have hLo : Lrow P (t - 1) = (sigAt P k).lo := Lrow_entry hs0 (by omega) (by omega)
    have hLo' : Lrow P t = (sigAt P k).lo := Lrow_entry hs0 (by omega) (by omega)
    have hlr := Lrow_lt_Rrow hP (y := t - 1) r1' (by omega)
    obtain ⟨r0, hr0, hc0, hl0, hm0⟩ := marker_rect hP I1 D (j := (sigAt P k).lo) (q := 0)
      (by omega) (by omega) (by omega)
    have hx0 : r0.Covers t := by
      apply Classical.byContradiction
      intro hn
      have he : r0.y + r0.h = t := by unfold PRect.Covers at hc0 hn; omega
      have hline := line_end T I1 hr0 hc0 he
      rw [hl0, phase_marker P (show 0 ≤ 5 by omega)] at hline
      have e1 : ((Stk.b (7 * (sigAt P k).lo + 0)).kind.height : Int) = 2126 := rfl
      have e2 : dq 0 = 0 := rfl
      rw [e1, e2] at hline
      obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hline
      clear hline
      rw [← hent] at hw
      unfold Signal.entry at hw
      omega
    have hx0' := ((I1.loc r0 hr0 hc0).1 (by rw [hl0]; exact hm0)).1
    have hlt0 : r1.x < r0.x := by omega
    have hk0 : kindOf r0 = .b := by
      have := (I.row.rank r0 hr0 hx0).kind; rw [hl0] at this; exact this.symm
    have e1 := hs.kind
    have hp1 := hs.present
    match hS1 : labOf P L r1 with
    | .a k' =>
      rw [hS1] at e1 hp1
      have e2 := (I.row.rank r hr hc).kind
      rw [hl] at e2
      have hk1 : kindOf r1 = kindOf r := e1.symm.trans e2
      have := (RankOK.lt_iff D hr1 hr hc1 hc hk1 hs (I.row.rank r hr hc)).mp hlt
      rw [hS1, hl] at this
      simp only [StkLt] at this
      have hk'v : k' < nSigs P := hp1.1
      have := (present_iff P t (sigAt_get P hk'v)).mpr
        ((present_signal_iff P hk'v t).mp hp1)
      have := (nIn_entry P (sigAt_get P hk)).2
      rw [hent] at this
      omega
    | .b n =>
      rw [hS1] at e1 hm1
      have hk1 : kindOf r1 = kindOf r0 := e1.symm.trans hk0.symm
      have := (RankOK.lt_iff D hr1 hr0 hc1 hx0 hk1 hs (I.row.rank r0 hr0 hx0)).mp hlt0
      rw [hS1, hl0] at this
      simp only [StkLt] at this
      simp only [IsMain] at hm1
      omega
    | .c j' =>
      rw [hS1] at hm1 hp1
      simp only [IsMain] at hm1
      obtain ⟨s0, hs0', hcs0, -, hls0⟩ := I.row.ex D (K := .b)
        (mem_expK.mpr ⟨rfl, marker_present_of_storage hP (q := 0) (by omega) hp1⟩)
      have hb := (I.betw r1 hr1 s0 hs0' hc1 hcs0 j' 0 hS1 hls0 (by omega)).1 rfl
      have e3 := (I.row.rank s0 hs0' hcs0).kind
      rw [hls0] at e3
      have hk2 : kindOf s0 = kindOf r0 := e3.symm.trans hk0.symm
      rcases Nat.lt_or_ge (sigAt P k).lo j' with h | h
      · have := (RankOK.lt_iff D hr0 hs0' hx0 hcs0 hk2.symm (I.row.rank r0 hr0 hx0)
          (I.row.rank s0 hs0' hcs0)).mpr (by rw [hl0, hls0]; simp only [StkLt]; omega)
        omega
      · have hj : j' = (sigAt P k).lo := by omega
        subst hj
        have := RankOK.eq_of_lab D hs0' hr0 hcs0 hx0 (I.row.rank s0 hs0' hcs0)
          (I.row.rank r0 hr0 hx0) (by rw [hls0, hl0])
        subst this
        omega

/-- **A signal is the rightmost stack in its last row.** -/
theorem exit_right (hP : Valid P) (T : Tiles (region P) L) (D : RowDisj L)
    (Iall : ∀ y, Inv P L y) {r : PRect} (hr : r ∈ L) {k : Nat}
    (hl : labOf P L r = .a k) (hy : r.y + r.h = last P (.a k)) :
    r.x + r.w = mainR P (r.y + r.h - 1) := by
  generalize ht : r.y + r.h = t at hy ⊢
  have I1 := Iall (t - 1)
  have hc : r.Covers (t - 1) := by
    unfold PRect.Covers; have := T.height_pos hr; omega
  have hp := (I1.row.rank r hr hc).present
  rw [hl] at hp
  have hk : k < nSigs P := hp.1
  have hext : (sigAt P k).exit = t := by rw [hy]; rfl
  obtain ⟨hn, hR, hL, r1', r2'⟩ := exit_rows hP hk hext
  have hm := mainL_lt_mainR hP (y := t - 1) r1' (by omega)
  have hmain : IsMain P (t - 1) (.a k) :=
    (isMain_signal_iff P hk (t - 1)).mpr ((present_signal_iff P hk (t - 1)).mp hp)
  have hrx := ((I1.loc r hr hc).1 (by rw [hl]; exact hmain)).2
  have hcells := exit_cells hP hk hext (x := mainR P (t - 1) - 1) (by omega) (by omega)
  obtain ⟨r1, hr1, hc1, hx1, hx1'⟩ := rect_at T (hcells.1.mpr (by omega))
  have hhole := (exit_cells hP hk hext (x := mainR P (t - 1)) (by omega) (by omega)).1
  have hr1x : r1.x + r1.w = mainR P (t - 1) := by
    apply Classical.byContradiction; intro h
    have := hhole.mp (T.cell_mem hr1 (by omega) (by omega) hc1)
    omega
  by_cases hrr : r1 = r
  · rw [← hrr]; exact hr1x
  · exfalso
    have hlt : r.x < r1.x := by
      rcases D.disj r1 hr1 r hr (t - 1) hc1 hc hrr with h | h
      · have := D.wpos r hr; omega
      · have := D.wpos r hr; omega
    have hs := I1.row.rank r1 hr1 hc1
    have hw1 := width_le T hr1
    have hm1 : IsMain P (t - 1) (labOf P L r1) := lab_main hP I1 hr1 hc1 (by omega) (by
      have := D.wpos r1 hr1; omega)
    -- the rightmost stored bit and its marker `5`
    have hs0 := sigAt_mem P hk
    have hRi : Rrow P (t - 1) = (sigAt P k).hi := Rrow_exit hs0 (by omega) (by omega)
    have hlr := Lrow_lt_Rrow hP (y := t - 1) r1' (by omega)
    obtain ⟨r5, hr5, hc5, hl5, hm5⟩ := marker_rect hP I1 D (j := (sigAt P k).hi - 1) (q := 5)
      (by omega) (by omega) (by omega)
    have hx5 : r5.Covers t := by
      apply Classical.byContradiction
      intro hn
      have he : r5.y + r5.h = t := by unfold PRect.Covers at hc5 hn; omega
      have hline := line_end T I1 hr5 hc5 he
      rw [hl5, phase_marker P (show 5 ≤ 5 by omega)] at hline
      have e1 : ((Stk.b (7 * ((sigAt P k).hi - 1) + 5)).kind.height : Int) = 2126 := rfl
      have e2 : dq 5 = 55188 := rfl
      rw [e1, e2] at hline
      obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hline
      clear hline
      rw [← hext] at hw
      unfold Signal.exit at hw
      omega
    have hn1 : ¬ r1.Covers t := by
      intro h
      have := (exit_cells hP hk hext (x := mainR P (t - 1) - 1) (by omega) (by omega)).2.mp
        (T.cell_mem hr1 hx1 hx1' h)
      omega
    have hne : r5 ≠ r1 := fun h => hn1 (h ▸ hx5)
    have hx5' := ((I1.loc r5 hr5 hc5).1 (by rw [hl5]; exact hm5)).2
    have hlt5 : r5.x < r1.x := by
      rcases D.disj r5 hr5 r1 hr1 (t - 1) hc5 hc1 hne with h | h
      · have := D.wpos r5 hr5; omega
      · have := D.wpos r5 hr5; omega
    have hk5 : kindOf r5 = .b := by
      have := (I1.row.rank r5 hr5 hc5).kind; rw [hl5] at this; exact this.symm
    have e1 := hs.kind
    have hp1 := hs.present
    match hS1 : labOf P L r1 with
    | .a k' =>
      rw [hS1] at e1 hp1
      have e2 := (I1.row.rank r hr hc).kind
      rw [hl] at e2
      have hk1 : kindOf r = kindOf r1 := e2.symm.trans e1
      have := (RankOK.lt_iff D hr hr1 hc hc1 hk1 (I1.row.rank r hr hc) hs).mp hlt
      rw [hS1, hl] at this
      simp only [StkLt] at this
      have hk'v : k' < nSigs P := hp1.1
      have := (present_iff P (t - 1) (sigAt_get P hk'v)).mpr
        ((present_signal_iff P hk'v (t - 1)).mp hp1)
      omega
    | .b n =>
      rw [hS1] at e1 hm1
      have hk1 : kindOf r5 = kindOf r1 := hk5.trans e1
      have := (RankOK.lt_iff D hr5 hr1 hc5 hc1 hk1 (I1.row.rank r5 hr5 hc5) hs).mp hlt5
      rw [hS1, hl5] at this
      simp only [StkLt] at this
      simp only [IsMain] at hm1
      split at hm1 <;> omega
    | .c j' =>
      rw [hS1] at hm1 hp1
      simp only [IsMain] at hm1
      obtain ⟨s5, hs5', hcs5, -, hls5⟩ := I1.row.ex D (K := .b)
        (mem_expK.mpr ⟨rfl, marker_present_of_storage hP (q := 5) (by omega) hp1⟩)
      have hb := (I1.betw r1 hr1 s5 hs5' hc1 hcs5 j' 5 hS1 hls5 (by omega)).2 rfl
      have e3 := (I1.row.rank s5 hs5' hcs5).kind
      rw [hls5] at e3
      have hk2 : kindOf s5 = kindOf r5 := e3.symm.trans hk5.symm
      rcases Nat.lt_or_ge j' ((sigAt P k).hi - 1) with h | h
      · have := (RankOK.lt_iff D hs5' hr5 hcs5 hc5 hk2 (I1.row.rank s5 hs5' hcs5)
          (I1.row.rank r5 hr5 hc5)).mpr (by rw [hls5, hl5]; simp only [StkLt]; omega)
        omega
      · have hj : j' = (sigAt P k).hi - 1 := by omega
        subst hj
        have := RankOK.eq_of_lab D hs5' hr5 hcs5 hc5 (I1.row.rank s5 hs5' hcs5)
          (I1.row.rank r5 hr5 hc5) (by rw [hls5, hl5])
        subst this
        omega

end

end Tiling.Sq3
