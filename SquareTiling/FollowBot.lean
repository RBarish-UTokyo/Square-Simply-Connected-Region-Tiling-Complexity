module

public import SquareTiling.FollowTop
import Lean.Elab.Tactic.Omega

/-!
# Storage stacks in their last rows

In the row above the bottom line of the slot of a storage stack `C^j`, its square covers
exactly its slot (`cbot_rect`). The pieces of the earlier stored bits of the lower branch have
ended, so no cell of the row lies left of the piece of `j`, and the columns of the piece left
of the storage slot are those of the slots of the markers `0`, `1`, `2`; by the lemma on widths
they hold exactly three squares `B`. The stacks of `B`'s before the markers of `j` have
ended as well, so these three squares belong to the markers `0`, `1`, `2` of `j`, and the
marker `3` stands right of `C^j`: the storage stack stands between the markers `2` and `3`
(`bot_mid`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The numbers of an interval among the first `N` numbers. -/
theorem countP_range_between (a : Nat) : ∀ (N b : Nat), b ≤ N → a ≤ b →
    (List.range N).countP (fun n => decide (a ≤ n ∧ n < b)) = b - a := by
  intro N
  induction N with
  | zero => intro b h1 h2; simp; omega
  | succ N ih =>
    intro b h1 h2
    rw [List.range_succ, List.countP_append]
    by_cases hb : b ≤ N
    · rw [ih b hb h2]
      simp only [List.countP_cons, List.countP_nil]
      have : ¬ (a ≤ N ∧ N < b) := by omega
      simp [this]
    · have hb' : b = N + 1 := by omega
      subst hb'
      by_cases ha : a ≤ N
      · have e : (List.range N).countP (fun n => decide (a ≤ n ∧ n < N + 1)) =
            (List.range N).countP (fun n => decide (a ≤ n ∧ n < N)) := by
          apply List.countP_congr
          intro n hn
          rw [List.mem_range] at hn
          simp only [decide_eq_true_eq]
          omega
        rw [e, ih N (Nat.le_refl _) ha]
        simp only [List.countP_cons, List.countP_nil]
        have : a ≤ N ∧ N < N + 1 := ⟨ha, by omega⟩
        simp [this]
        omega
      · have e : (List.range N).countP (fun n => decide (a ≤ n ∧ n < N + 1)) = 0 := by
          rw [List.countP_eq_zero]
          intro n hn
          rw [List.mem_range] at hn
          simp only [decide_eq_true_eq]
          omega
        rw [e]
        simp only [List.countP_cons, List.countP_nil]
        simp [ha]
        omega

/-- The present stacks of `B`'s between two numbers, when all of them are present. -/
theorem count_b_between {P : Plan} {y : Int} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ 7 * nBits P - 1) (hall : ∀ n, a ≤ n → n < b → Present P (.b n) y) :
    (expK P y .b).countP (fun S => decide (StkLt (.b a) S ∨ S = .b a) && decide (StkLt S (.b b))) =
      b - a := by
  unfold expK
  rw [List.countP_filter]
  simp only [allStk]
  rw [List.countP_map]
  rw [← countP_range_between a (7 * nBits P - 1) b hb hab]
  apply List.countP_congr
  intro n hn
  rw [List.mem_range] at hn
  simp only [Function.comp, StkLt, Bool.and_eq_true, decide_eq_true_eq, Stk.b.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; omega
  · intro h
    have hp := hall n h.1 h.2
    exact ⟨⟨by omega, h.2⟩, hp.2.1, hp.2.2⟩

/-- A slot of a lower branch in the piece of an earlier stored bit ends above the last row of
the storage slot of a stored bit. -/
theorem lbot_before {P : Plan} {i e e' q' : Nat} (hq' : q' < 8) (h6 : q' ≠ 6) (h : e' < e) :
    lowerBot P i e' q' < lowerBot P i e 7 := by
  rw [lowerBot_eq, lowerBot_eq]
  have : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 7 := by omega
  have e7 : slotBot 7 = 29 := rfl
  rw [e7]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [slotBot, dq] <;> simp <;> omega

/-- The slot of a marker of a stored bit in a lower branch ends below the storage slot of the
stored bit. -/
theorem lbot_marker {P : Plan} {i e q' : Nat} (hq' : q' < 6) :
    lowerBot P i e 7 < lowerBot P i e q' := by
  rw [lowerBot_eq, lowerBot_eq]
  have : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 := by omega
  have e7 : slotBot 7 = 29 := rfl
  rw [e7]
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [slotBot, dq] <;> simp

section

variable {P : Plan} {L : List PRect}

/-- **In its last row, a storage stack stands between the markers `2` and `3`.** -/
theorem bot_mid (hP : Valid P) (T : Tiles (region P) L) (D : RowDisj L) {y : Int}
    (I : Inv P L y) {r r' : PRect} (hr : r ∈ L) (hr' : r' ∈ L) {j q : Nat}
    (hy : y = last P (.c j) - 1) (hc : r.Covers y) (hc' : r'.Covers y)
    (hl : labOf P L r = .c j) (hl' : labOf P L r' = .b (7 * j + q)) (hq : q ≤ 5) :
    (q ≤ 2 → r'.x < r.x) ∧ (3 ≤ q → r.x < r'.x) := by
  have hp := (I.row.rank r hr hc).present
  rw [hl] at hp
  have hj : j < nBits P := hp.1
  obtain ⟨q1, q2, q3⟩ := remover_spec P hP hj
  have hre := re_add P hP hj
  have hL1 := Lb_succ P (remover P j)
  have hd := remAt_le P (remover P j)
  have hsl : LSlot P (remover P j) (re P j) 7 := ⟨q1, by omega, by omega, by omega⟩
  rw [hy] at I hc hc' hp
  clear hy
  obtain ⟨r0, hr0, hc0, -, hl0, hx0, -, -⟩ := cbot_rect hP T D I hsl
    (show lowerBot P (remover P j) (re P j) 7 = last P (.c j) from rfl)
  rw [hre] at hl0 hx0
  have hrr : r = r0 := RankOK.eq_of_lab D hr hr0 hc hc0 (I.row.rank r hr hc)
    (I.row.rank r0 hr0 hc0) (by rw [hl, hl0])
  subst hrr
  generalize hi : remover P j = i at *
  generalize he : re P j = e at *
  have hi' : i < P.length := q1
  have hlast : last P (.c j) = lowerBot P i e 7 := by rw [← hi, ← he]; rfl
  rw [hlast] at I hc hc' hp
  -- the rows of the lower branch
  have hb7 := lowerBot_lt hsl
  have hge : splitLine P i + 1 ≤ lowerBot P i e 7 := by
    rw [lowerBot_eq]; unfold splitLine
    have e7 : slotBot 7 = 29 := rfl
    rw [e7]; push_cast at hL1 ⊢; omega
  have hxa := xi_add P (Lb P i) e (nPlus P i)
  rw [← hre] at hx0
  have her : e < remAt P i := by omega
  have hrx : r.x = lbX P i + 15562 * e + (6378 : Nat) := by unfold lbX; omega
  -- no cell of the row lies left of the piece of the stored bit
  have hleft : ∀ x, x < lbX P i + 15562 * e → ¬ region P (x, lowerBot P i e 7 - 1) := by
    intro x hx hreg
    have r0' := lower_rows hi' (y := lowerBot P i e 7 - 1) (by omega) (by omega)
    rcases zone hreg with ⟨hlw, _⟩ | ⟨_, h1, _⟩ | ⟨hu, h1⟩
    · obtain ⟨i', e', q', hi'', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hlw
      have hf := lower_facts (x := x) (y := lowerBot P i e 7 - 1) hi'' he' hq' h6' hx1' hx2'
        hy1' hy2'
      have hii : i = i' := lower_step_unique (by omega) (by omega) hy1' hf.2.2.2.2
      subst hii
      have hxa' := xi_add P (Lb P i) e' (nPlus P i)
      have hb' := slot_bounds q' hq'
      have hx1'' : xi P (Lb P i + e') (nPlus P i) + slotOff q' ≤ x := hx1'
      have hee : e' < e := by
        apply Classical.byContradiction
        intro hge'
        unfold lbX at hx
        clear hf hx1' hx2' hy1' hy2'
        omega
      have := lbot_before (P := P) (i := i) hq' h6' hee
      have hy2'' : lowerBot P i e 7 - 1 < lowerBot P i e' q' := hy2'
      omega
    · omega
    · obtain ⟨i', -, -, hi'', -, -, -, -, -, -, hy2'⟩ := hu
      have hm := main_of_lower_upper hP hi'' (show splitLine P i ≤ lowerBot P i e 7 - 1 by omega)
        hy2'
      have := mainL_lt_mainR hP hm.1 hm.2
      omega
  -- the slots of the markers `0`, `1`, `2` hold exactly three squares `B`
  have c1 : IsCut L (lowerBot P i e 7 - 1) (lbX P i + 15562 * e) := by
    have := (cut_of_hole T (hleft (lbX P i + 15562 * e - 1) (by omega))).2
    rwa [Int.sub_add_cancel] at this
  have c2 : IsCut L (lowerBot P i e 7 - 1) (lbX P i + 15562 * e + (6378 : Nat)) := by
    intro r'' hr'' hc''
    by_cases hne : r'' = r
    · right; rw [hne, hrx]; exact Int.le_refl _
    · rcases D.disj r'' hr'' r hr _ hc'' hc hne with h | h
      · left; omega
      · right; have := T.width_pos hr; omega
  have hcells : cells (region P) (lowerBot P i e 7 - 1) (lbX P i + 15562 * e) 6378 = 6378 := by
    apply cells_full
    intro k hk
    obtain ⟨q', hsl', hz1, hz2⟩ := lb_slot_of hi' her (x := lbX P i + 15562 * e + k) (by omega)
      (by omega)
    rw [lower_slot_iff hP hsl' hz1 hz2 (by omega) (by omega)]
    have hq6 : q' < 6 := by
      have h8 := hsl'.2.2.1
      have h6 := hsl'.2.2.2
      have h7 : q' ≠ 7 := by
        intro h7
        subst h7
        have : slotOff 7 = 6378 := rfl
        unfold lbX at hz1
        omega
      omega
    have := lbot_marker (P := P) (i := i) (e := e) hq6
    omega
  have hws := wsum_eq_cells T D (lowerBot P i e 7 - 1) 6378 (lbX P i + 15562 * e) c1 c2
  rw [hcells] at hws
  unfold wsum at hws
  have hwb := widths_bc 3 0
    (cntBetween L (lowerBot P i e 7 - 1) .a (lbX P i + 15562 * e)
      (lbX P i + 15562 * e + (6378 : Nat)))
    (cntBetween L (lowerBot P i e 7 - 1) .b (lbX P i + 15562 * e)
      (lbX P i + 15562 * e + (6378 : Nat)))
    (cntBetween L (lowerBot P i e 7 - 1) .c (lbX P i + 15562 * e)
      (lbX P i + 15562 * e + (6378 : Nat))) (by omega) (by omega) (by omega)
  have hzero : cntLeft L (lowerBot P i e 7 - 1) .b (lbX P i + 15562 * e) = 0 := by
    unfold cntLeft
    rw [List.countP_eq_zero]
    intro r'' hr'' h
    simp only [decide_eq_true_eq] at h
    exact hleft r''.x h.2.2
      (T.cell_mem hr'' (Int.le_refl _) (by have := T.width_pos hr''; omega) h.1)
  have hcl : cntLeft L (lowerBot P i e 7 - 1) .b r.x = 3 := by
    rw [hrx, cntLeft_add L _ .b
      (show lbX P i + 15562 * e ≤ lbX P i + 15562 * e + (6378 : Nat) by omega), hzero,
      Nat.zero_add]
    exact hwb.2.1
  clear hws hwb hcells c1 c2 hzero hleft
  -- the stacks of `B`'s before the markers of the stored bit have ended
  have hnone : ∀ n', n' < 7 * j → ¬ Present P (.b n') (lowerBot P i e 7 - 1) := by
    intro n' hn' hp'
    have hv : n' / 7 < nBits P := by have := hp'.1; simp only [Stk.Valid] at this; omega
    obtain ⟨s1, s2, s3⟩ := remover_spec P hP hv
    have hri : remover P (n' / 7) ≤ i := by
      apply Classical.byContradiction
      intro h
      have := Lb_mono P (show i + 1 ≤ remover P (n' / 7) by omega)
      omega
    have hlt : lowerBot P i e 7 - 1 < last P (.b n') := hp'.2.2
    by_cases h6 : n' % 7 = 6
    · have hlb : last P (.b n') = splitLine P (remover P (n' / 7)) := by
        show lastB P n' = _
        unfold lastB
        rw [ite_eq_left h6]
      rw [hlb] at hlt
      have := splitLine_le P hri
      omega
    · have hlb : last P (.b n') = lastB P n' := rfl
      rw [hlb, lastB_eq P hP hv h6, lowerBot_eq] at hlt
      have e7 : slotBot 7 = 29 := rfl
      rw [e7] at hlt
      have hbm := base_mono P hri
      have hdq : dq (n' % 7) ≤ 55188 := by
        have : n' % 7 = 0 ∨ n' % 7 = 1 ∨ n' % 7 = 2 ∨ n' % 7 = 3 ∨ n' % 7 = 4 ∨ n' % 7 = 5 := by
          omega
        rcases this with h | h | h | h | h | h <;> rw [h] <;> simp [dq]
      generalize dq (n' % 7) = dd at hlt hdq
      clear hx0 hxa hrx hcl hb7 hge
      omega
  have h0 : (expK P (lowerBot P i e 7 - 1) .b).countP
      (fun S => decide (StkLt S (.b (7 * j)))) = 0 := by
    rw [List.countP_eq_zero]
    intro S hS h
    simp only [decide_eq_true_eq] at h
    obtain ⟨-, hpS⟩ := mem_expK.mp hS
    cases S with
    | b n' => exact hnone n' h hpS
    | c j' => exact h
    | a k' => exact h
  have hall : ∀ n', 7 * j ≤ n' → n' < 7 * j + 4 →
      Present P (.b n') (lowerBot P i e 7 - 1) := by
    intro n' h1 h2
    have := marker_present_of_storage hP (q := n' - 7 * j) (by omega) hp
    rwa [show 7 * j + (n' - 7 * j) = n' by omega] at this
  have hcnt : ∀ k, k ≤ 3 → (expK P (lowerBot P i e 7 - 1) .b).countP
      (fun S => decide (StkLt S (.b (7 * j + k)))) = k := by
    intro k hk
    have hcount := count_b_between (P := P) (y := lowerBot P i e 7 - 1) (a := 7 * j)
      (b := 7 * j + k) (by omega) (by omega) (fun n' a b => hall n' a (by omega))
    have hsplit := countP_or (expK P (lowerBot P i e 7 - 1) .b)
      (fun S => StkLt S (.b (7 * j + k))) (fun S => StkLt S (.b (7 * j)))
      (fun S => (StkLt (.b (7 * j)) S ∨ S = .b (7 * j)) ∧ StkLt S (.b (7 * j + k)))
      (by
        intro S
        cases S with
        | b n' => simp only [StkLt, Stk.b.injEq]; omega
        | c j' => simp [StkLt]
        | a k' => simp [StkLt])
      (by
        intro S
        cases S with
        | b n' => simp only [StkLt, Stk.b.injEq]; omega
        | c j' => simp [StkLt]
        | a k' => simp [StkLt])
    have e1 : (expK P (lowerBot P i e 7 - 1) .b).countP
        (fun S => decide ((StkLt (.b (7 * j)) S ∨ S = .b (7 * j)) ∧
          StkLt S (.b (7 * j + k)))) =
        (expK P (lowerBot P i e 7 - 1) .b).countP
        (fun S => decide (StkLt (.b (7 * j)) S ∨ S = .b (7 * j)) &&
          decide (StkLt S (.b (7 * j + k)))) := by
      apply List.countP_congr; intro S _; simp
    omega
  -- the markers `2` and `3` of `j`
  have hp3 := hall (7 * j + 3) (by omega) (by omega)
  obtain ⟨r3, hr3, hc3, -, hl3⟩ := I.row.ex D (K := .b) (mem_expK.mpr ⟨rfl, hp3⟩)
  have hp2 := hall (7 * j + 2) (by omega) (by omega)
  obtain ⟨r2, hr2, hc2, -, hl2⟩ := I.row.ex D (K := .b) (mem_expK.mpr ⟨rfl, hp2⟩)
  have hk3 : kindOf r3 = .b := by rw [← (I.row.rank r3 hr3 hc3).kind, hl3]; rfl
  have hk2 : kindOf r2 = .b := by rw [← (I.row.rank r2 hr2 hc2).kind, hl2]; rfl
  have rk3 := I.row.rank r3 hr3 hc3
  have rk2 := I.row.rank r2 hr2 hc2
  unfold RankOK at rk3 rk2
  rw [hk3, hl3] at rk3
  rw [hk2, hl2] at rk2
  have i3 := idx_count (expK_sorted P _ .b) rk3
  have i2 := idx_count (expK_sorted P _ .b) rk2
  rw [hcnt 3 (by omega)] at i3
  rw [hcnt 2 (by omega)] at i2
  have hx3 : r.x < r3.x := by
    have hne : r3 ≠ r := by
      intro h; subst h; rw [hl3] at hl; simp at hl
    have hge3 : r.x ≤ r3.x := by
      apply Classical.byContradiction; intro h
      have := cntLeft_lt hr3 hc3 hk3 (show r3.x < r.x by omega)
      omega
    rcases D.disj r3 hr3 r hr _ hc3 hc hne with h | h
    · have := T.width_pos hr3; omega
    · have := T.width_pos hr; omega
  have hx2 : r2.x < r.x := by
    apply Classical.byContradiction; intro h
    have := cntLeft_mono L (lowerBot P i e 7 - 1) .b (show r.x ≤ r2.x by omega)
    omega
  -- the other markers by their order
  have hk' : kindOf r' = .b := by rw [← (I.row.rank r' hr' hc').kind, hl']; rfl
  have ord : ∀ s ∈ L, s.Covers (lowerBot P i e 7 - 1) → kindOf s = .b → ∀ n1,
      labOf P L s = .b n1 → ∀ n2, labOf P L r' = .b n2 → (s.x < r'.x ↔ n1 < n2) := by
    intro s hs hcs hks n1 h1 n2 h2
    rw [RankOK.lt_iff D hs hr' hcs hc' (by rw [hks, hk']) (I.row.rank s hs hcs)
      (I.row.rank r' hr' hc'), h1, h2]
    rfl
  constructor
  · intro hq2
    rcases Nat.lt_or_ge q 2 with h | h
    · have h1 : ¬ (r2.x < r'.x) := fun h' => by
        have := (ord r2 hr2 hc2 hk2 _ hl2 _ hl').mp h'; omega
      have hne : r' ≠ r2 := by intro he; subst he; rw [hl2] at hl'; simp at hl'; omega
      rcases D.disj r' hr' r2 hr2 _ hc' hc2 hne with h' | h'
      · have := T.width_pos hr'; omega
      · have := T.width_pos hr2; omega
    · have hq' : q = 2 := by omega
      subst hq'
      have := RankOK.eq_of_lab D hr' hr2 hc' hc2 (I.row.rank r' hr' hc') (I.row.rank r2 hr2 hc2)
        (by rw [hl', hl2])
      subst this
      exact hx2
  · intro hq3
    rcases Nat.lt_or_ge 3 q with h | h
    · have := (ord r3 hr3 hc3 hk3 _ hl3 _ hl').mpr (by omega)
      omega
    · have hq' : q = 3 := by omega
      subst hq'
      have := RankOK.eq_of_lab D hr' hr3 hc' hc3 (I.row.rank r' hr' hc') (I.row.rank r3 hr3 hc3)
        (by rw [hl', hl3])
      subst this
      omega

end

end Tiling.Sq3
