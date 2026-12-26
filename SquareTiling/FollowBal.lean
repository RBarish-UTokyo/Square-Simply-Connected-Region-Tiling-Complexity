module

public import SquareTiling.FollowJS
import Lean.Elab.Tactic.Omega

/-!
# The balance of every block of a line

A column changes on line `t` if its cell lies in the region in exactly one of the rows `t - 1`
and `t`; such a column is never a separator. Every event of a line has a change column: the last
`27` columns of the old main interval at an exit, the first `27` of the new one at an entry, the
bridge slot at a join or a split, and the first column of a slot at its top or bottom line.

A block that contains a change column is the block of an event, and its balance is given by the
lemma on that event (the joins and splits by `JoinOK` and `SplitOK`). A block without a change
column is ordinary: no stack ends in it, because the square of a stack that ends lies in the
block of its event, and no stack has its home in it, because every home of a new stack is a
change column (`block_balance`). By induction over the separators, the balance then holds from
the left end up to every separator (`balance_all`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- A column that changes on line `t` is not a separator. -/
theorem not_sep_of_change {P : Plan} {L : List PRect} (T : Tiles (region P) L) {t z : Int}
    (h : (region P (z, t - 1) ∧ ¬ region P (z, t)) ∨ (¬ region P (z, t - 1) ∧ region P (z, t))) :
    ¬ Sep P L t z := by
  rintro (⟨c, hc, c1, c2, c3, c4⟩ | ⟨n1, n2⟩)
  · have r1 := T.cell_mem hc c3 c4 c1
    have r2 := T.cell_mem hc c3 c4 c2
    rcases h with h | h
    · exact h.2 r2
    · exact h.1 r1
  · rcases h with h | h
    · exact n1 h.1
    · exact n2 h.2

/-- The rows around the split line of a step that is not the last one. -/
theorem rows_at_split {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) :
    mainL P (t - 1) = lbX P i ∧ mainL P t = lbX P i + 15562 * remAt P i ∧
      joinLine P 0 ≤ t - 1 ∧ t < splitLine P (P.length - 1) := by
  have hi' : i < P.length := by omega
  have hLb : Lrow P (t - 1) = Lb P i := by
    apply Lrow_before P hi'
    · intro k hk
      have := splitLine_lt P (show k < i by omega)
      omega
    · omega
  have hLt : Lrow P t = Lb P (i + 1) := by
    apply Lrow_split P hi' (by omega)
    intro _
    have := splitLine_lt P (show i < i + 1 by omega)
    omega
  have hI1 : nIn P (t - 1) = nPlus P i := nIn_split P i (by omega) (by omega)
  have hI2 : nIn P t = nPlus P i := nIn_split P i (by omega) (by omega)
  have a1 := splitLine_le P (Nat.zero_le i)
  have a2 := joinLine_zero_lt P hP
  have a3 := splitLine_lt P (show i < P.length - 1 by omega)
  refine ⟨?_, ?_, by omega, by omega⟩
  · unfold mainL lbX; rw [hLb, hI1]
  · unfold mainL lbX; rw [hLt, hI2, xi_succ_eq']

/-- **The columns of a split.** On the split line of a step that is not the last one, the
columns of the bridge slot after a stored bit that the step removes lie in the region in the
row above the line and outside it in the row below. -/
theorem split_cols {P : Plan} (hP : Valid P) {i e : Nat} (hi : i + 1 < P.length)
    (he : e < remAt P i) {t z : Int} (ht : splitLine P i = t)
    (hz1 : lbX P i + 15562 * e + 13436 ≤ z) (hz2 : z < lbX P i + 15562 * (e + 1)) :
    region P (z, t - 1) ∧ ¬ region P (z, t) := by
  obtain ⟨m1, m2, r1, r2⟩ := rows_at_split hP hi ht
  have hi' : i < P.length := by omega
  have hL1 := Lb_succ P i
  have hL : Lb P i < Lb P (i + 1) := by omega
  have hz3 : z < lbX P i + 15562 * remAt P i := by
    have : (15562 : Int) * (e + 1) ≤ 15562 * remAt P i :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by decide)
    omega
  -- the bit after the last bridge exists and is joined above the line
  have hpos := hP.pos i hi
  have hRm := Rb_mono P (show i + 1 ≤ P.length by omega)
  have hnb : Lb P (i + 1) < nBits P := by unfold nBits; omega
  have hrem : remover P (Lb P (i + 1) - 1) = i :=
    remover_eq P hi' (by omega) (by omega)
  have hjs := join_lt_split_bridge hP (j := Lb P (i + 1) - 1) (by omega)
  rw [show Lb P (i + 1) - 1 + 1 = Lb P (i + 1) by omega, hrem, ht] at hjs
  have hR : Lb P (i + 1) < Rrow P (t - 1) := (lt_Rrow_iff P hnb (t - 1)).mpr (by omega)
  have hio := nOut_le_nIn hP (t - 1)
  have hI1 : nIn P (t - 1) = nPlus P i := nIn_split P i (by omega) (by omega)
  have hxr : xi P (Lb P (i + 1) + 1) (nPlus P i) ≤ xi P (Rrow P (t - 1)) (nOut P (t - 1)) :=
    xi_le_of P (by omega) (by omega)
  have hxa := xi_add P (Lb P (i + 1)) 1 (nPlus P i)
  have hxs := xi_succ_eq' P i (nPlus P i)
  have hmR : z < mainR P (t - 1) := by
    unfold mainR
    unfold lbX at hz2
    push_cast at hxa
    omega
  have hm := mainL_lt_mainR hP (y := t) (by omega) r2
  refine ⟨region_of_main r1 (by omega) (by omega) hmR, ?_⟩
  intro hreg
  rcases zone hreg with ⟨hl, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1⟩
  · obtain ⟨i', e', q, hi'', he', hq, h6, hx1, hx2, hy1, hy2⟩ := hl
    have hf := lower_facts (x := z) (y := t) hi'' he' hq h6 hx1 hx2 hy1 hy2
    have hb : t < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
      unfold splitLine at ht
      omega
    have hii : i' = i := lower_step_unique hy1 hf.2.2.2.2 (show splitLine P i ≤ t by omega) hb
    subst hii
    have hb' := slot_bounds q hq
    have hxa' := xi_add P (Lb P i') e' (nPlus P i')
    have := hb'.2.2.1 h6
    unfold lbX at hz1 hz2
    clear hf hz3 hmR hxr hxa hxs
    omega
  · omega
  · omega

/-- The rows around the join line of a step `i ≥ 1`. -/
theorem rows_at_join {P : Plan} (hP : Valid P) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    {t : Int} (ht : joinLine P i = t) :
    mainR P (t - 1) = ubX P i - 2126 ∧ mainR P t = ubX P i + 15562 * creAt P i - 2126 ∧
      joinLine P 0 ≤ t - 1 ∧ t < splitLine P (P.length - 1) := by
  have hRb : Rrow P (t - 1) = Rb P i := by
    apply Rrow_before P hi
    · intro k hk
      have := joinLine_lt P (show k < i by omega)
      omega
    · omega
  have hRt : Rrow P t = Rb P (i + 1) := by
    apply Rrow_join P hi (by omega)
    intro _
    have := joinLine_lt P (show i < i + 1 by omega)
    omega
  have hO1 : nOut P (t - 1) = nMinus P i := nOut_join P i (by omega) (by omega)
  have hO2 : nOut P t = nMinus P i := nOut_join P i (by omega) (by omega)
  have a1 := joinLine_lt P (show 0 < i by omega)
  have a2 := joinLine_le P (show i ≤ P.length - 1 by omega)
  have a3 := joinLine_last_lt P hP
  refine ⟨?_, ?_, by omega, by omega⟩
  · unfold mainR ubX; rw [hRb, hO1]
  · unfold mainR ubX; rw [hRt, hO2, xi_succ_eq]

/-- **The columns of a join.** On the join line of a step `i ≥ 1` that creates stored bits, the
columns of the bridge slot lie outside the region in the row above the line and inside it in the
row below. -/
theorem join_cols {P : Plan} (hP : Valid P) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    (hR : Rb P i < Rb P (i + 1)) {t z : Int} (ht : joinLine P i = t)
    (hz1 : ubX P i - 2126 ≤ z) (hz2 : z < ubX P i) :
    ¬ region P (z, t - 1) ∧ region P (z, t) := by
  obtain ⟨m1, m2, r1, r2⟩ := rows_at_join hP hi1 hi ht
  have hc := Rb_succ P i
  have hm1 := mainL_lt_mainR hP (y := t - 1) r1 (by omega)
  constructor
  · intro hreg
    rcases zone hreg with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨hu, _⟩
    · omega
    · omega
    · obtain ⟨i', e, q, hi'', he, hq, h6, hx1, hx2, hy1, hy2⟩ := hu
      have hf := upper_facts (x := z) (y := t - 1) hi'' he hq h6 hx1 hx2 hy1 hy2
      have htop : upperTop P i 0 0 ≤ t - 1 := by
        have := upperTop_lt_join (P := P) (i := i) (e := 0) (q := 0)
          ⟨hi, by omega, by omega, by omega⟩
        omega
      have hii : i' = i := upper_step_unique hf.2.2.2.2 hy2 htop (by omega)
      subst hii
      omega
  · -- the stored bit before the bridge is still in the main part
    have hR1 : 1 ≤ Rb P i := by
      have := hP.Rb_one
      have := Rb_mono P (show 1 ≤ i by omega)
      omega
    have hRm := Rb_mono P (show i + 1 ≤ P.length by omega)
    have hnb : Rb P i < nBits P := by unfold nBits; omega
    have hcr : creator P (Rb P i) = i := creator_eq P hi (Nat.le_refl _) hR
    have hjs := join_lt_split_bridge hP (j := Rb P i - 1) (by omega)
    rw [show Rb P i - 1 + 1 = Rb P i by omega, hcr, ht] at hjs
    have hLr : Lrow P t ≤ Rb P i - 1 := (Lrow_le_iff P hP (by omega) t).mpr hjs
    have hO2 : nOut P t = nMinus P i := nOut_join P i (by omega) (by omega)
    have hio := nOut_le_nIn hP t
    have hxl : xi P (Lrow P t) (nIn P t) ≤ xi P (Rb P i - 1) (nMinus P i) :=
      xi_le_of P hLr (by omega)
    have hxa := xi_add P (Rb P i - 1) 1 (nMinus P i)
    rw [show Rb P i - 1 + 1 = Rb P i by omega] at hxa
    apply region_of_main (by omega) r2
    · unfold mainL
      unfold ubX at hz1
      push_cast at hxa
      omega
    · omega

/-- The first column of a slot of a lower branch changes on the bottom line of the slot. -/
theorem lslot_col {P : Plan} (hP : Valid P) {i e q : Nat} (hs : LSlot P i e q) {t : Int}
    (ht : lowerBot P i e q = t) :
    region P (xi P (Lb P i + e) (nPlus P i) + slotOff q, t - 1) ∧
      ¬ region P (xi P (Lb P i + e) (nPlus P i) + slotOff q, t) := by
  have hb := slot_bounds q hs.2.2.1
  have hlt := lowerBot_lt hs
  have hge : splitLine P i + 1 ≤ lowerBot P i e q := by
    obtain ⟨_, he, hq, _⟩ := hs
    have hL1 := Lb_succ P i
    have hr := remAt_le P i
    rw [lowerBot_eq]
    unfold splitLine
    push_cast at hL1 ⊢
    omega
  have w1 : slotWidth q = 2126 ∨ slotWidth q = 680 := hb.2.2.2.2.2.2.2
  constructor
  · exact (lower_slot_iff hP hs (Int.le_refl _) (by omega) (by omega) (by omega)).mpr (by omega)
  · intro h
    have := (lower_slot_iff hP hs (Int.le_refl _) (by omega) (by omega) (by omega)).mp h
    omega

/-- The first column of a slot of an upper branch changes on the top line of the slot. -/
theorem uslot_col {P : Plan} (hP : Valid P) {i e q : Nat} (hs : USlot P i e q) {t : Int}
    (ht : upperTop P i e q = t) :
    ¬ region P (xi P (Rb P i + e) (nMinus P i) + slotOff q, t - 1) ∧
      region P (xi P (Rb P i + e) (nMinus P i) + slotOff q, t) := by
  have hb := slot_bounds q hs.2.2.1
  have hlt := upperTop_lt_join hs
  have hge := upperTop_ge P i e q hs.2.2.1
  rw [upperTop_zero] at hge
  have w1 : slotWidth q = 2126 ∨ slotWidth q = 680 := hb.2.2.2.2.2.2.2
  constructor
  · intro h
    have := (upper_slot_iff' hP hs (Int.le_refl _) (by omega) (by omega) (by omega)).mp h
    omega
  · exact (upper_slot_iff' hP hs (Int.le_refl _) (by omega) (by omega) (by omega)).mpr (by omega)

/-- The columns of an exit: the first column right of the new main interval changes. -/
theorem exit_col {P : Plan} (hP : Valid P) {k : Nat} (hk : k < nSigs P) {t : Int}
    (ht : (sigAt P k).exit = t) :
    region P (mainR P t, t - 1) ∧ ¬ region P (mainR P t, t) := by
  obtain ⟨_, hR, _, r1, r2⟩ := exit_rows hP hk ht
  have hm := mainL_lt_mainR hP (y := t - 1) r1 (by omega)
  have hc := exit_cells hP hk ht (x := mainR P t) (by omega) (by omega)
  refine ⟨hc.1.mpr (by omega), fun h => ?_⟩
  have := hc.2.mp h
  omega

/-- The columns of an entry: the first column of the new main interval changes. -/
theorem entry_col {P : Plan} (hP : Valid P) {k : Nat} (hk : k < nSigs P) {t : Int}
    (ht : (sigAt P k).entry = t) :
    ¬ region P (mainL P t, t - 1) ∧ region P (mainL P t, t) := by
  obtain ⟨_, hL, hR, r1, r2⟩ := entry_rows hP hk ht
  have hm := mainL_lt_mainR hP (y := t) (by omega) r2
  have hc := entry_cells hP hk ht (x := mainL P t) (by omega) (by omega)
  refine ⟨fun h => ?_, hc.2.mpr ⟨by omega, by omega⟩⟩
  have := hc.1.mp h
  omega

/-- A square that lies in two blocks gives the same block. -/
theorem block_of_change {P : Plan} {L : List PRect} (T : Tiles (region P) L) (D : RowDisj L)
    {t a b z x : Int} (hb : IsBlock P L t a b) (hx : a < x ∧ x < b)
    (hz : (region P (z, t - 1) ∧ ¬ region P (z, t)) ∨ (¬ region P (z, t - 1) ∧ region P (z, t)))
    (hin : ∀ a' b', IsBlock P L t a' b' → a' < z → z < b' → a' < x ∧ x < b') :
    a < z ∧ z < b := by
  obtain ⟨a', b', hb', h1, h2⟩ := block_around T D (not_sep_of_change T hz)
  have hx' := hin a' b' hb' h1 h2
  obtain ⟨rfl, rfl⟩ := block_unique hb hb' hx hx'
  exact ⟨h1, h2⟩

/-- **The balance of a block.** Given the conditions on joins and splits, every block of a line
is balanced. -/
theorem block_balance {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) (H : HomeOK P L (home P) t)
    (hJ : JoinOK P L t) (hS : SplitOK P L t) {a b : Int} (hb : IsBlock P L t a b) :
    Balanced P L (home P) t a b := by
  by_cases hch : ∃ z, a < z ∧ z < b ∧ ((region P (z, t - 1) ∧ ¬ region P (z, t)) ∨
      (¬ region P (z, t - 1) ∧ region P (z, t)))
  · obtain ⟨z, hz1, hz2, hz | hz⟩ := hch
    · rcases out_cases hP hz.1 hz.2 with ⟨k, hk, hx, h1, h2⟩ | ⟨i, e, hi, he, hs, h1, h2⟩ |
          ⟨i, e, q, hsl, hbot, h1, h2⟩
      · exact (ev_exit hP T D I hk hx hb ⟨hz1, hz2⟩ h1 h2).1
      · exact (hS D I H i e hi he hs a b z hb hz1 hz2 h1 h2).1
      · by_cases h7 : q = 7
        · subst h7
          have e1 : slotOff 7 = 6378 := rfl
          have e2 : slotWidth 7 = 680 := by unfold slotWidth; rfl
          rw [e1, e2] at h2
          rw [e1] at h1
          exact ev_cbot hP T D I hsl hbot hb ⟨hz1, hz2⟩ h1 (by omega)
        · have hq7 : q < 7 := by have := hsl.2.2.1; omega
          have hw : slotWidth q = 2126 := by unfold slotWidth; rw [ite_eq_right h7]
          rw [hw] at h2
          exact (ev_bbot hP T D I hsl hq7 hbot hb ⟨hz1, hz2⟩ h1 h2).1
    · rcases in_cases hP hz.1 hz.2 with ⟨k, hk, hx, h1, h2⟩ | ⟨i, hi1, hi, hR, hj, h1, h2⟩ |
          ⟨i, e, q, hsl, htop, h1, h2⟩
      · exact ev_entry hP T D I hk hx hb ⟨hz1, hz2⟩ h1 h2
      · exact hJ D I H i hi1 hi hR hj a b z hb hz1 hz2 h1 h2
      · exact ev_utop hP T D I hsl htop hb ⟨hz1, hz2⟩ h1 h2
  · have hno : ∀ z, a < z → z < b → ¬ ((region P (z, t - 1) ∧ ¬ region P (z, t)) ∨
        (¬ region P (z, t - 1) ∧ region P (z, t))) :=
      fun z h1 h2 h => hch ⟨z, h1, h2, h⟩
    have hnc : ∀ z, a < z → z < b → region P (z, t - 1) ∧ region P (z, t) := by
      intro z h1 h2
      have hs := hb.2.2.2 z h1 h2
      have hn := hno z h1 h2
      by_cases r1 : region P (z, t - 1)
      · by_cases r2 : region P (z, t)
        · exact ⟨r1, r2⟩
        · exact (hn (Or.inl ⟨r1, r2⟩)).elim
      · by_cases r2 : region P (z, t)
        · exact (hn (Or.inr ⟨r1, r2⟩)).elim
        · exact (hs (Or.inr ⟨r1, r2⟩)).elim
    -- a change column in the block is impossible
    have hbad : ∀ z, a < z → z < b → ((region P (z, t - 1) ∧ ¬ region P (z, t)) ∨
        (¬ region P (z, t - 1) ∧ region P (z, t))) → False := fun z h1 h2 h => hno z h1 h2 h
    apply ordinary_block hP T D I hb hnc
    · intro r hr hc he hx1 hx2 hl
      rcases stop_cases hP I hr hc hl with ⟨k, hlab, hk, hx⟩ | ⟨i, e, q, hsl, hlab, hbot, _⟩ |
          ⟨i, e, hi, he, hlab, hs⟩
      · have hz := exit_col hP hk hx
        have := block_of_change T D hb ⟨hx1, hx2⟩ (Or.inl hz) (fun a' b' hb' h1 h2 =>
          (ev_exit hP T D I hk hx hb' ⟨h1, h2⟩ (Int.le_refl _) (by omega)).2 r hr hc hlab)
        exact hbad _ this.1 this.2 (Or.inl hz)
      · have hz := lslot_col hP hsl hbot
        by_cases h7 : q = 7
        · subst h7
          obtain ⟨r0, hr0, c0, _, l0, x0, _, _⟩ := cbot_rect hP T D I hsl hbot
          have hlab' : labOf P L r = .c (Lb P i + e) := by rw [hlab]; rfl
          have hrr : r = r0 := RankOK.eq_of_lab D hr hr0 hc c0 (I.row.rank r hr hc)
            (I.row.rank r0 hr0 c0) (by rw [hlab', l0])
          subst hrr
          have h37878 : slotOff 7 = 6378 := rfl
          rw [h37878, ← x0] at hz
          exact hbad _ hx1 hx2 (Or.inl hz)
        · have hq7 : q < 7 := by have := hsl.2.2.1; omega
          have hlab' : labOf P L r = .b (7 * (Lb P i + e) + q) := by
            rw [hlab]; unfold slotStk; rw [ite_eq_right h7]
          have hw : slotWidth q = 2126 := by unfold slotWidth; rw [ite_eq_right h7]
          have := block_of_change T D hb ⟨hx1, hx2⟩ (Or.inl hz) (fun a' b' hb' h1 h2 =>
            (ev_bbot hP T D I hsl hq7 hbot hb' ⟨h1, h2⟩ (Int.le_refl _) (by omega)).2
              r hr hc hlab')
          exact hbad _ this.1 this.2 (Or.inl hz)
      · have hz := split_cols hP hi he hs (z := lbX P i + 15562 * e + 13436)
          (Int.le_refl _) (by omega)
        have := block_of_change T D hb ⟨hx1, hx2⟩ (Or.inl hz) (fun a' b' hb' h1 h2 =>
          (hS D I H i e hi he hs a' b' _ hb' h1 h2 (Int.le_refl _) (by omega)).2 r hr hc hlab)
        exact hbad _ this.1 this.2 (Or.inl hz)
    · intro S hv hf hin
      have hreg := H.reg S hv hf
      have hsa : home P S ≠ a := by
        intro he
        have hsep := hb.1
        rw [← he] at hsep
        rcases new_home_cases hP hv hf with ⟨k, rfl, hk, hh⟩ | ⟨i, e, q, hsl, htop, rfl, hh, -⟩ |
            ⟨i, hi1, hi, hR, hj, hh, -⟩
        · have hk' : k < nSigs P := hv
          rw [hh] at hsep
          exact not_sep_of_change T (Or.inr (entry_col hP hk' hk)) hsep
        · rw [hh] at hsep
          exact not_sep_of_change T (Or.inr (uslot_col hP hsl htop)) hsep
        · rw [hh] at hsep
          exact not_sep_of_change T (Or.inr (join_cols hP hi1 hi hR hj (by omega) (by omega)))
            hsep
      have h1 : a < home P S := by omega
      rcases new_home_cases hP hv hf with ⟨k, rfl, hk, hh⟩ | ⟨i, e, q, hsl, htop, rfl, hh, -⟩ |
          ⟨i, hi1, hi, hR, hj, hh, -⟩
      · have hk' : k < nSigs P := hv
        have hz := entry_col hP hk' hk
        rw [← hh] at hz
        exact hbad _ h1 hin.2 (Or.inr hz)
      · have hz := uslot_col hP hsl htop
        rw [← hh] at hz
        exact hbad _ h1 hin.2 (Or.inr hz)
      · have hz := join_cols hP hi1 hi hR hj (z := ubX P i - 2126) (Int.le_refl _) (by omega)
        rw [← hh] at hz
        exact hbad _ h1 hin.2 (Or.inr hz)

/-- A column left of every square is a separator. -/
theorem sep_left {P : Plan} {L : List PRect} (T : Tiles (region P) L) {t X0 : Int}
    (hX0 : ∀ r ∈ L, X0 < r.x) : Sep P L t X0 := by
  right
  constructor <;> intro h <;> obtain ⟨r, hr, ⟨h1, _⟩, _⟩ := T.rect_of_mem h <;>
    have := hX0 r hr <;> omega

/-- **The balance of a line**, from a column left of every square up to every separator. -/
theorem balance_all {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) (H : HomeOK P L (home P) t)
    (hJ : JoinOK P L t) (hS : SplitOK P L t) {X0 : Int} (hX0 : ∀ r ∈ L, X0 < r.x) :
    ∀ X, Sep P L t X → X0 ≤ X → Balanced P L (home P) t X0 X :=
  sep_induction X0 (sep_left T hX0) (fun _X' _X s' s hlt hno _ =>
    block_balance hP T D I H hJ hS ⟨s', s, hlt, hno⟩)

end Tiling.Sq3
