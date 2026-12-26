module

public import SquareTiling.FollowLocB
import Lean.Elab.Tactic.Omega

/-!
# Zones in the next row: lower branches on split lines

On the split line `t` of a step `i` that removes `d ≥ 1` stored bits (and is not the last
step), the lower branch of the step consists of one piece of `13436` columns for every removed
stored bit, between columns outside the region; by the lemma on widths every piece holds six
squares `B`, one square `C` and no signal (`split_no_signal`). The bridge after the last
removed stored bit ends on `t`; its square in row `t - 1` lies in the block of the last bridge
slot (`SplitOK`), and the marker `5` of the last removed stored bit and the marker `0` of the
next stored bit cross `t` on both sides of it. Hence
a square of row `t` left of the block belongs to a stack of a removed stored bit, a square
right of it to a stack that is not removed, and a square inside it to a signal
(`LineCtx.lower_iff_split`).

Together with the rows strictly below a split line, the rows without lower branch and the rows of
the last step, this gives the zone equivalence for lower branches in every row
(`LineCtx.lower_iff`), and with the one for upper branches the locations of the invariant
(`LineCtx.loc`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- A storage stack present in a row has the markers of its stored bit present. -/
theorem marker_present_of_storage {P : Plan} (hP : Valid P) {j q : Nat} (hq : q ≤ 5) {y : Int}
    (h : Present P (.c j) y) : Present P (.b (7 * j + q)) y := by
  have hj : j < nBits P := h.1
  have hd := dq_bounds q
  refine ⟨show 7 * j + q + 1 < 7 * nBits P by omega, ?_, ?_⟩
  · rw [first_marker P hj hq]
    have := h.2.1
    rw [first_storage P hj] at this
    omega
  · rw [last_marker P hP hj hq]
    have := h.2.2
    rw [last_storage P hP hj] at this
    omega

/-- A column outside the region in a row is a cut of the row, and so is the column after it. -/
theorem cut_of_hole {P : Plan} {L : List PRect} (T : Tiles (region P) L) {X y : Int}
    (h : ¬ region P (X, y)) : IsCut L y X ∧ IsCut L y (X + 1) := by
  constructor
  · intro r hr hc
    by_cases h1 : r.x + r.w ≤ X
    · exact Or.inl h1
    · right
      apply Classical.byContradiction
      intro h2
      exact h (T.cell_mem hr (by omega) (by omega) hc)
  · intro r hr hc
    by_cases h1 : r.x + r.w ≤ X + 1
    · exact Or.inl h1
    · right
      apply Classical.byContradiction
      intro h2
      exact h (T.cell_mem hr (by omega) (by omega) hc)

/-- **No signal in a new lower branch.** On the split line of a step, the piece of a removed
stored bit in the lower branch of the step holds no square `A`: the piece lies between two
columns outside the region, and its `13436` columns are the widths of six squares `B` and one
square `C` only. -/
theorem split_no_signal {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {i e : Nat} (hi : i + 1 < P.length) (he : e < remAt P i) {t : Int}
    (ht : splitLine P i = t) {r : PRect} (hr : r ∈ L) (hc : r.Covers t) (hk : kindOf r = .a)
    (h1 : lbX P i + 15562 * e ≤ r.x) (h2 : r.x < lbX P i + 15562 * e + 13436) : False := by
  have hi' : i < P.length := by omega
  obtain ⟨m1, m2, r1, r2⟩ := rows_at_split hP hi ht
  have hd := remAt_le P i
  have hL1 := Lb_succ P i
  have hE : ¬ region P (lbX P i + 15562 * e + 13436, t) :=
    (split_cols hP hi he ht (Int.le_refl _) (by omega)).2
  have hb : t < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
    unfold splitLine at ht; omega
  have hlx : ¬ region P (lbX P i + 15562 * e - 1, t) := by
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      intro hreg
      rcases zone hreg with ⟨hl, _⟩ | ⟨_, h3, _⟩ | ⟨_, h3⟩
      · obtain ⟨i', e', q, hi'', he', hq, h6, hx1, hx2, hy1, hy2⟩ := hl
        have hf := lower_facts (x := lbX P i + 15562 * (0 : Nat) - 1) (y := t) hi'' he' hq h6 hx1
          hx2 hy1 hy2
        have := lower_step_unique hy1 hf.2.2.2.2 (show splitLine P i ≤ t by omega) hb
        subst this
        omega
      · omega
      · have := mainL_lt_mainR (y := t) hP (by omega) r2; omega
    · exact (split_cols hP hi (e := e - 1) (by omega) ht (by omega) (by omega)).2
  have c1 : IsCut L t (lbX P i + 15562 * e) := by
    have := (cut_of_hole T hlx).2; rwa [Int.sub_add_cancel] at this
  have c2 : IsCut L t (lbX P i + 15562 * e + (13436 : Nat)) := (cut_of_hole T hE).1
  have hw := wsum_eq_cells T D t 13436 (lbX P i + 15562 * e) c1 c2
  have hcells : cells (region P) t (lbX P i + 15562 * e) 13436 = 13436 := by
    apply cells_full
    intro k hk
    have := lower_full hi' he (z := lbX P i + 15562 * e + k) (by omega) (by omega)
    rw [ht] at this
    exact Or.inr (Or.inr this)
  rw [hcells] at hw
  unfold wsum at hw
  have hwb := widths_bc 6 1
    (cntBetween L t .a (lbX P i + 15562 * e) (lbX P i + 15562 * e + (13436 : Nat)))
    (cntBetween L t .b (lbX P i + 15562 * e) (lbX P i + 15562 * e + (13436 : Nat)))
    (cntBetween L t .c (lbX P i + 15562 * e) (lbX P i + 15562 * e + (13436 : Nat)))
    (by omega) (by omega) (by omega)
  have := cntBetween_pos hr hc hk (a := lbX P i + 15562 * e)
    (b := lbX P i + 15562 * e + (13436 : Nat)) h1 (by omega)
  omega

/-- A cell of a lower branch lies in the piece of a stored bit that the step removes. -/
theorem lb_piece_of {P : Plan} {i : Nat} {x y : Int} (h1 : splitLine P i ≤ y)
    (h2 : y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54) (h : lowerBranch P (x, y)) :
    ∃ e, e < remAt P i ∧ lbX P i + 15562 * e ≤ x ∧ x < lbX P i + 15562 * e + 13436 := by
  obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  have hf := lower_facts (x := x) (y := y) hi' he hq h6 hx1 hx2 hy1 hy2
  have := lower_step_unique hy1 hf.2.2.2.2 h1 h2
  subst this
  have hb := slot_bounds q hq
  have hxa := xi_add P (Lb P i') e (nPlus P i')
  have := hb.2.2.1 h6
  have hx1' : xi P (Lb P i' + e) (nPlus P i') + slotOff q ≤ x := hx1
  have hx2' : x < xi P (Lb P i' + e) (nPlus P i') + slotOff q + slotWidth q := hx2
  refine ⟨e, he, ?_, ?_⟩ <;> unfold lbX <;> omega

/-- A cell of a lower branch lies right of the left end of the branch. -/
theorem lb_x_ge {P : Plan} {i : Nat} {x y : Int} (h1 : splitLine P i ≤ y)
    (h2 : y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54) (h : lowerBranch P (x, y)) :
    lbX P i ≤ x := by
  obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  have hf := lower_facts (x := x) (y := y) hi' he hq h6 hx1 hx2 hy1 hy2
  have := lower_step_unique hy1 hf.2.2.2.2 h1 h2
  subst this
  exact hf.1

namespace LineCtx

variable {P : Plan} {L : List PRect} {t : Int}

/-- **Lower branches on a split line.** -/
theorem lower_iff_split (C : LineCtx P L t) (hS : SplitOK P L t) {i : Nat}
    (hi : i + 1 < P.length) (hL : Lb P i < Lb P (i + 1)) (ht : splitLine P i = t)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers t) :
    lowerBranch P (r.x, t) ↔ IsLower P t (labOf P L r) := by
  have hP := C.valid
  have T := C.tiles
  have D := C.disj
  have I := C.inv
  have hi' : i < P.length := by omega
  obtain ⟨m1, m2, r1, r2⟩ := rows_at_split hP hi ht
  have hL1 := Lb_succ P i
  have hd := remAt_le P i
  have hb' : t < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
    unfold splitLine at ht; omega
  -- the block of the bridge slot after the last removed stored bit
  have he : remAt P i - 1 < remAt P i := by omega
  have hje : Lb P i + (remAt P i - 1) = Lb P (i + 1) - 1 := by omega
  have hch := split_cols hP hi he ht (z := lbX P i + 15562 * remAt P i - 2126) (by omega)
    (by omega)
  obtain ⟨a, b, hb, ha1, hb1⟩ := block_around T D (not_sep_of_change T (Or.inl hch))
  have hSOK := hS D I C.homeOK i (remAt P i - 1) hi he ht a b _ hb ha1 hb1 (by omega) (by omega)
  rw [hje] at hSOK
  have hbE : lbX P i + 15562 * remAt P i ≤ b := by
    apply Classical.byContradiction
    intro hlt
    have := split_cols hP hi he ht (z := b) (by omega) (by omega)
    exact not_sep_of_change T (Or.inl this) hb.2.1
  -- the stored bits around the bridge
  have hnb : Lb P (i + 1) < nBits P := by
    have := hP.pos i hi
    have := Rb_mono P (show i + 1 ≤ P.length by omega)
    unfold nBits; omega
  have hrem0 : remover P (Lb P (i + 1) - 1) = i := remover_eq P hi' (by omega) (by omega)
  have hrem1 : i + 1 ≤ remover P (Lb P (i + 1)) := by
    have := remover_spec P hP hnb
    apply Classical.byContradiction
    intro h
    have := Lb_mono P (show remover P (Lb P (i + 1)) + 1 ≤ i + 1 by omega)
    omega
  have hLrow : Lrow P (t - 1) = Lb P i := by
    apply Lrow_before P hi'
    · intro k hk
      have := splitLine_lt P (show k < i by omega)
      omega
    · omega
  have hjs := join_lt_split_bridge hP (j := Lb P (i + 1) - 1) (by omega)
  rw [show Lb P (i + 1) - 1 + 1 = Lb P (i + 1) by omega, hrem0, ht] at hjs
  have hcm := creator_mono' P (show Lb P (i + 1) - 1 ≤ Lb P (i + 1) by omega)
  have hjl := joinLine_le P hcm
  -- the bridge that is split off
  have hGv : (Stk.b (7 * (Lb P (i + 1) - 1) + 6)).Valid P := by
    show 7 * (Lb P (i + 1) - 1) + 6 + 1 < 7 * nBits P; omega
  have hGl : last P (.b (7 * (Lb P (i + 1) - 1) + 6)) = t := by
    show lastB P _ = t
    rw [lastB_bridge, hrem0]
    exact ht
  have hGp : Present P (.b (7 * (Lb P (i + 1) - 1) + 6)) (t - 1) := by
    have := first_lt_last hP hGv
    exact ⟨hGv, by omega, by omega⟩
  obtain ⟨rG, hrG, hcG, hlG, -⟩ := C.old_rect hGp
  have hGx := hSOK.2 rG hrG hcG hlG
  -- the markers on both sides of the bridge cross the line
  have h5m : IsMain P (t - 1) (.b (7 * (Lb P (i + 1) - 1) + 5)) :=
    (isMain_marker_iff P hP (by omega) (by omega) (t - 1)).mpr ⟨by omega, by rw [hrem0]; omega⟩
  have h0m : IsMain P (t - 1) (.b (7 * Lb P (i + 1) + 0)) := by
    refine (isMain_marker_iff P hP hnb (by omega) (t - 1)).mpr ⟨by omega, ?_⟩
    have := splitLine_le P hrem1
    have := splitLine_lt P (show i < i + 1 by omega)
    omega
  obtain ⟨r5, hr5, hc5, hl5, -⟩ := C.old_rect (present_marker P hP (by omega) (by omega) h5m)
  obtain ⟨r0, hr0, hc0, hl0, -⟩ := C.old_rect (present_marker P hP hnb (by omega) h0m)
  have hh : ∀ n, ((Stk.b n).kind.height : Int) = 2126 := fun _ => rfl
  have hx5 : r5.Covers t := by
    apply Classical.byContradiction
    intro hn
    have he : r5.y + r5.h = t := by unfold PRect.Covers at hc5 hn; omega
    have hl := line_end T I hr5 hc5 he
    rw [hl5, phase_marker P (show 5 ≤ 5 by omega), hh] at hl
    have hdq : dq 5 = 55188 := rfl
    rw [hdq] at hl
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hl
    clear hl
    unfold splitLine at ht
    omega
  have hx0 : r0.Covers t := by
    apply Classical.byContradiction
    intro hn
    have he : r0.y + r0.h = t := by unfold PRect.Covers at hc0 hn; omega
    have hl := line_end T I hr0 hc0 he
    rw [hl0, phase_marker P (show 0 ≤ 5 by omega), hh] at hl
    have hdq : dq 0 = 0 := rfl
    rw [hdq] at hl
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hl
    clear hl
    unfold splitLine at ht
    omega
  have rk : ∀ s ∈ L, s.Covers (t - 1) → RankOK P L (t - 1) s := fun s hs hcs => I.row.rank s hs hcs
  have kd : ∀ s ∈ L, s.Covers (t - 1) → (labOf P L s).kind = kindOf s :=
    fun s hs hcs => (rk s hs hcs).kind
  -- the order of two squares of stacks of `B`'s in row `t - 1`
  have ordB : ∀ s ∈ L, ∀ s' ∈ L, s.Covers (t - 1) → s'.Covers (t - 1) → ∀ n n',
      labOf P L s = .b n → labOf P L s' = .b n' → (s.x < s'.x ↔ n < n') := by
    intro s hs s' hs' hcs hcs' n n' h1 h2
    have hk : kindOf s = kindOf s' := by
      rw [← kd s hs hcs, ← kd s' hs' hcs', h1, h2]; rfl
    rw [RankOK.lt_iff D hs hs' hcs hcs' hk (rk s hs hcs) (rk s' hs' hcs'), h1, h2]
    rfl
  have o5 : r5.x < rG.x := (ordB r5 hr5 rG hrG hc5 hcG _ _ hl5 hlG).mpr (by omega)
  have o0 : rG.x < r0.x := (ordB rG hrG r0 hr0 hcG hc0 _ _ hlG hl0).mpr (by omega)
  have ha5 : r5.x ≤ a := by
    apply Classical.byContradiction; intro h
    exact hb.2.2.2 r5.x (by omega) (by omega)
      (Or.inl ⟨r5, hr5, hc5, hx5, Int.le_refl _, by have := D.wpos r5 hr5; omega⟩)
  have hb0 : b ≤ r0.x := by
    apply Classical.byContradiction; intro h
    exact hb.2.2.2 r0.x (by omega) (by omega)
      (Or.inl ⟨r0, hr0, hc0, hx0, Int.le_refl _, by have := D.wpos r0 hr0; omega⟩)
  have hmR : r0.x + r0.w ≤ mainR P (t - 1) := ((I.loc r0 hr0 hc0).1 (by rw [hl0]; exact h0m)).2
  have hw0 := D.wpos r0 hr0
  -- storage stacks stand between their outer markers
  have hstor : ∀ rc ∈ L, rc.Covers (t - 1) → ∀ j, labOf P L rc = .c j →
      (j ≤ Lb P (i + 1) - 1 → rc.x < r5.x) ∧ (Lb P (i + 1) ≤ j → r0.x < rc.x) := by
    intro rc hrc hcc j hlc
    have hpc : Present P (.c j) (t - 1) := by rw [← hlc]; exact (rk rc hrc hcc).present
    constructor
    · intro hj
      obtain ⟨s5, hs5, hcs5, hls5, -⟩ := C.old_rect (marker_present_of_storage hP
        (q := 5) (by omega) hpc)
      have hbt := (I.betw rc hrc s5 hs5 hcc hcs5 j 5 hlc hls5 (by omega)).2 rfl
      have : s5.x ≤ r5.x := by
        rcases Nat.lt_or_ge j (Lb P (i + 1) - 1) with h | h
        · exact Int.le_of_lt ((ordB s5 hs5 r5 hr5 hcs5 hc5 _ _ hls5 hl5).mpr (by omega))
        · have hj' : j = Lb P (i + 1) - 1 := by omega
          subst hj'
          have := RankOK.eq_of_lab D hs5 hr5 hcs5 hc5 (rk s5 hs5 hcs5) (rk r5 hr5 hc5)
            (by rw [hls5, hl5])
          rw [this]; exact Int.le_refl _
      omega
    · intro hj
      obtain ⟨s0, hs0, hcs0, hls0, -⟩ := C.old_rect (marker_present_of_storage hP
        (q := 0) (by omega) hpc)
      have hbt := (I.betw rc hrc s0 hs0 hcc hcs0 j 0 hlc hls0 (by omega)).1 rfl
      have : r0.x ≤ s0.x := by
        rcases Nat.lt_or_ge (Lb P (i + 1)) j with h | h
        · exact Int.le_of_lt ((ordB r0 hr0 s0 hs0 hc0 hcs0 _ _ hl0 hls0).mpr (by omega))
        · have hj' : j = Lb P (i + 1) := by omega
          subst hj'
          have := RankOK.eq_of_lab D hs0 hr0 hcs0 hc0 (rk s0 hs0 hcs0) (rk r0 hr0 hc0)
            (by rw [hls0, hl0])
          rw [this]; exact Int.le_refl _
      omega
  -- the homes of the new stacks lie right of the block
  have hhome : ∀ S, S.Valid P → first P S = t → b < home P S := by
    intro S hv hf
    rcases new_home_cases hP hv hf with ⟨k, rfl, hk, hh⟩ |
        ⟨i', e, q, hsl, htop, rfl, hh, hub, hmr, hmr', -⟩ | ⟨i', hi1, hi'', hR, hj, hh, hmr⟩
    · exfalso
      have := (entry_exit_odd (sigAt P k)).1
      have := (join_split_even P i).2
      omega
    · omega
    · omega
  -- no stack is in a lower branch in row `t - 1`
  have hnolow : ∀ S, ¬ IsLower P (t - 1) S := by
    intro S h
    obtain ⟨i', hi'', -, h1, h2⟩ := lower_rows_of' hP h
    rcases Nat.lt_or_ge i' i with h' | h'
    · have := base_lt P h'
      have := Lb_mono P (show i' + 1 ≤ i + 1 by omega)
      unfold splitLine at ht
      omega
    · have := splitLine_le P h'
      omega
  -- a stack of row `t - 1` left of the bridge is removed by step `i`
  have hleft : ∀ r' ∈ L, r'.Covers (t - 1) → r'.x ≤ a →
      (labOf P L r').kind ≠ .a → splitLine P (remover P (lowBit (labOf P L r'))) = t := by
    intro r' hr' hc' hx' hk'
    have hp' := (rk r' hr' hc').present
    have hmain : IsMain P (t - 1) (labOf P L r') := by
      rcases zone_stack hP hp' with h | h | h
      · exact absurd h (hnolow _)
      · exact h
      · have := (I.loc r' hr' hc').2.1 h
        omega
    generalize hS' : labOf P L r' = S at hp' hmain hk'
    cases S with
    | b n =>
      have hlt := (ordB r' hr' rG hrG hc' hcG _ _ hS' hlG).mp (by omega)
      simp only [IsMain] at hmain
      simp only [lowBit]
      rw [remover_eq P hi' (j := n / 7) (by omega) (by omega)]
      exact ht
    | c j =>
      have h2 := (hstor r' hr' hc' j hS').2
      have hj : j < Lb P (i + 1) := by
        apply Classical.byContradiction; intro h; have := h2 (by omega); omega
      simp only [IsMain] at hmain
      simp only [lowBit]
      rw [remover_eq P hi' (j := j) (by omega) hj]
      exact ht
    | a k => exact absurd rfl hk'
  -- a stack of row `t - 1` right of the bridge is not removed by step `i`
  have hright : ∀ r' ∈ L, r'.Covers (t - 1) → b ≤ r'.x → ¬ IsLower P t (labOf P L r') := by
    intro r' hr' hc' hx' hlow
    obtain ⟨hk', hp', hs'⟩ := hlow
    generalize hS' : labOf P L r' = S at hk' hp' hs'
    cases S with
    | b n =>
      have hlt := (ordB rG hrG r' hr' hcG hc' _ _ hlG hS').mp (by omega)
      simp only [lowBit] at hs'
      have hnv : n / 7 < nBits P := by have := hp'.1; simp only [Stk.Valid] at this; omega
      obtain ⟨q1, q2, q3⟩ := remover_spec P hP hnv
      have : i + 1 ≤ remover P (n / 7) := by
        apply Classical.byContradiction; intro h
        have := Lb_mono P (show remover P (n / 7) + 1 ≤ i + 1 by omega)
        omega
      have := splitLine_le P this
      have := splitLine_lt P (show i < i + 1 by omega)
      omega
    | c j =>
      have h1 := (hstor r' hr' hc' j hS').1
      have hj : Lb P (i + 1) ≤ j := by
        apply Classical.byContradiction; intro h; have := h1 (by omega); omega
      simp only [lowBit] at hs'
      have hjv : j < nBits P := hp'.1
      obtain ⟨q1, q2, q3⟩ := remover_spec P hP hjv
      have : i + 1 ≤ remover P j := by
        apply Classical.byContradiction; intro h
        have := Lb_mono P (show remover P j + 1 ≤ i + 1 by omega)
        omega
      have := splitLine_le P this
      have := splitLine_lt P (show i < i + 1 by omega)
      omega
    | a k => exact hk' rfl
  -- the cells of row `t`
  have hw := D.wpos r hr
  have hreg : region P (r.x, t) := T.cell_mem hr (Int.le_refl _) (by omega) hc
  have hlbc := lb_cell_iff hP hi' (show splitLine P i ≤ t by omega) hb' hreg
  rw [hlbc]
  have hpres := (C.rank r hr hc).present
  have hkr := (C.rank r hr hc).kind
  -- an `A` of row `t` left of the bridge slot lies in the lower branch
  have hnoA : kindOf r = .a → ¬ r.x < lbX P i + 15562 * remAt P i - 2126 := by
    intro hk hlt
    obtain ⟨e', he', hx1', hx2'⟩ := lb_piece_of (show splitLine P i ≤ t by omega) hb'
      ((lb_cell_iff hP hi' (show splitLine P i ≤ t by omega) hb' hreg).mpr hlt)
    exact split_no_signal hP T D hi he' ht hr hc hk hx1' hx2'
  rcases Int.lt_or_le a r.x with hra | hra
  · rcases Int.lt_or_le r.x b with hrb | hrb
    · -- inside the block: the stack is a signal
      have hny : ¬ r.Covers (t - 1) := fun h => block_no_cross hb D hr h hc hra hrb
      have pa := C.pos hb.1 hr hc
      have pb := C.pos hb.2.1 hr hc
      have hpl := pb.mp hrb
      have hnpl : ¬ PosLeft P L (home P) t (labOf P L r) a := fun h => by
        have := pa.mpr h; omega
      unfold PosLeft at hpl hnpl
      rcases hpl with ⟨hp1, hx1⟩ | ⟨hf, hh⟩
      · obtain ⟨r', hr', hc', hl', hpa⟩ := C.old_rect hp1
        rw [hpa] at hx1
        have hx1' : a ≤ r'.x := by
          apply Classical.byContradiction; intro h
          exact hnpl (Or.inl ⟨hp1, by rw [hpa]; omega⟩)
        have hra' : a < r'.x := by
          rcases Int.lt_or_eq_of_le hx1' with h | h
          · exact h
          · exfalso
            have hcov : r'.x ≤ a ∧ a < r'.x + r'.w := ⟨by omega, by have := D.wpos r' hr'; omega⟩
            rcases hb.1 with ⟨c', hc'L, cc1, cc2, cc3, cc4⟩ | ⟨n1, _⟩
            · have hcr := T.eq_of_cover hc'L hr' ⟨cc3, cc4⟩ cc1 hcov hc'
              subst hcr
              have := RankOK.eq_of_lab D hc'L hr cc2 hc (C.rank c' hc'L cc2) (C.rank r hr hc) hl'
              subst this
              exact hny cc1
            · exact n1 (T.cell_mem hr' hcov.1 hcov.2 hc')
        have hk' := kd r' hr' hc'
        rw [hl'] at hk'
        generalize hS' : labOf P L r = S at hl' hpres hkr hk'
        cases S with
        | b n =>
          exfalso
          have q1 := (ordB r5 hr5 r' hr' hc5 hc' _ _ hl5 hl').mp (by omega)
          have q2 := (ordB r' hr' r0 hr0 hc' hc0 _ _ hl' hl0).mp (by omega)
          have hn : n = 7 * (Lb P (i + 1) - 1) + 6 := by omega
          subst hn
          have := hpres.2.2
          omega
        | c j =>
          exfalso
          have := hstor r' hr' hc' j hl'
          rcases Nat.lt_or_ge j (Lb P (i + 1)) with h | h
          · have := this.1 (by omega); omega
          · have := this.2 h; omega
        | a k =>
          have hka : kindOf r = .a := by rw [← hkr]; rfl
          constructor
          · intro h; exact absurd h (hnoA hka)
          · intro h; exact absurd rfl h.1
      · exfalso
        have := hhome _ hpres.1 hf
        omega
    · -- right of the block
      have hnlt : ¬ r.x < lbX P i + 15562 * remAt P i - 2126 := by omega
      simp only [hnlt, false_iff]
      by_cases hcr : r.Covers (t - 1)
      · exact hright r hr hcr hrb
      · have hpb := C.pos hb.2.1 hr hc
        have hnp : ¬ PosLeft P L (home P) t (labOf P L r) b := fun h => by
          have := hpb.mpr h; omega
        unfold PosLeft at hnp
        rcases C.old_or_new hpres with ⟨hp1, _⟩ | hf
        · obtain ⟨r', hr', hc', hl', hpa⟩ := C.old_rect hp1
          have hx' : b ≤ r'.x := by
            apply Classical.byContradiction; intro h
            exact hnp (Or.inl ⟨hp1, by rw [hpa]; omega⟩)
          have := hright r' hr' hc' hx'
          rw [hl'] at this
          exact this
        · exact new_not_lower hP hpres.1 hf
  · -- left of the block
    have hrE : r.x < lbX P i + 15562 * remAt P i - 2126 := by omega
    simp only [hrE, true_iff]
    -- the square of the stack in row `t - 1` lies left of the block
    obtain ⟨r', hr', hc', hl', hx'⟩ : ∃ r' ∈ L, r'.Covers (t - 1) ∧
        labOf P L r' = labOf P L r ∧ r'.x ≤ a := by
      by_cases hcr : r.Covers (t - 1)
      · exact ⟨r, hr, hcr, rfl, hra⟩
      · have hlt : r.x < a := by
          rcases Int.lt_or_eq_of_le hra with h | h
          · exact h
          · exfalso
            rcases hb.1 with ⟨c', hc'L, cc1, cc2, cc3, cc4⟩ | ⟨_, n2⟩
            · have hcr' := T.eq_of_cover hc'L hr ⟨cc3, cc4⟩ cc2 ⟨by omega, by omega⟩ hc
              subst hcr'
              exact hcr cc1
            · exact n2 (by rw [← h]; exact hreg)
        have hpl := (C.pos hb.1 hr hc).mp hlt
        unfold PosLeft at hpl
        rcases hpl with ⟨hp1, hx1⟩ | ⟨hf, hh⟩
        · obtain ⟨r', hr', hc', hl', hpa⟩ := C.old_rect hp1
          exact ⟨r', hr', hc', hl', by rw [hpa] at hx1; omega⟩
        · exfalso
          have := hhome _ hpres.1 hf
          omega
    have hk' := kd r' hr' hc'
    rw [hl'] at hk'
    by_cases hka : (labOf P L r).kind = .a
    · exfalso
      exact hnoA (by rw [← hkr, hka]) hrE
    · refine ⟨hka, hpres, ?_⟩
      have := hleft r' hr' hc' hx' (by rw [hl']; exact hka)
      rw [hl'] at this
      omega

end LineCtx

end Tiling.Sq3
