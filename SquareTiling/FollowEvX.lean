module

public import SquareTiling.FollowEvB3
public import SquareTiling.FollowRun2
import Lean.Elab.Tactic.Omega

/-!
# The balance on the exit line of a signal

On the exit line `t` of a signal `k`, the right end of the main part moves left by `27`. The
left end stays, unless another signal enters on the same line; then it moves left by `27` as
well. The two ends are separated by the markers `0` and `1` of the first stored bit of the main
part, which do not both end on `t`, so one of their squares crosses `t` (`main_cross`). The
column of the old right end of the main part is outside the region in the rows `t - 1` and `t`
(`exit_cells`). The block of the exit is a run that loses `27` cells, so exactly one square `A`
ends in it without a square `A` beginning. The square of `k` in row `t - 1` is the rightmost
square `A` of that row, so it lies in the block and is that square (`ev_exit`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- Every signal has a level of at least `base P 0 + 219`. -/
theorem sig_level_ge {P : Plan} {s : Signal} (hs : s ∈ signals P) : base P 0 + 219 ≤ s.level := by
  rcases sig_cases' hs with ⟨k, e, -, he, rfl⟩ | ⟨i, -, a1, -, -, -, -⟩
  · have := (guard_level_bounds P k e he).1
    have := base_mono P (Nat.zero_le k)
    omega
  · have := base_mono P (Nat.zero_le i)
    omega

/-- A cell of the main interval of a row of the main part lies in the region. -/
theorem region_of_main {P : Plan} {x y : Int} (h1 : joinLine P 0 ≤ y)
    (h2 : y < splitLine P (P.length - 1)) (h3 : mainL P y ≤ x) (h4 : x < mainR P y) :
    region P (x, y) :=
  Or.inl ⟨h1, h2, h3, h4⟩

/-- On the entry line of a signal the left end of the main interval moves left by `27`. -/
theorem mainL_entry (P : Plan) {s : Signal} (hs : s ∈ signals P) {t : Int} (hst : s.entry = t) :
    mainL P t + 27 = mainL P (t - 1) := by
  obtain ⟨k, hk, hks, hget⟩ := sig_index hs
  have hn := nIn_entry P hget
  rw [hst] at hn
  have hL : Lrow P t = Lrow P (t - 1) := by
    apply Lrow_stable
    intro i _ h
    have := (join_split_even P i).2
    have := (entry_exit_odd s).1
    omega
  unfold mainL xi
  rw [hL, hn.1, hn.2]
  push_cast
  omega

/-- On the exit line of a signal the right end of the main interval moves left by `27`. -/
theorem mainR_exit (P : Plan) {s : Signal} (hs : s ∈ signals P) {t : Int} (hst : s.exit = t) :
    mainR P t + 27 = mainR P (t - 1) := by
  obtain ⟨k, hk, hks, hget⟩ := sig_index hs
  have hn := nOut_exit P hget
  rw [hst] at hn
  have hR : Rrow P t = Rrow P (t - 1) := by
    apply Rrow_stable
    intro i _ h
    have := (join_split_even P i).1
    have := (entry_exit_odd s).2
    omega
  unfold mainR xi
  rw [hR, hn.1, hn.2]
  push_cast
  omega

/-- **A square of the main part that crosses a line.** In a row `t - 1` of the main part with
correct labels, the markers `0` and `1` of the first stored bit of the main part do not both end
on line `t`, so a square of the main interval of row `t - 1` crosses `t`. It separates what
happens on `t` at the left end of the main part from what happens at its right end. -/
theorem main_cross {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) (h1 : joinLine P 0 ≤ t - 1)
    (h2 : t - 1 < splitLine P (P.length - 1)) :
    ∃ c ∈ L, c.Covers (t - 1) ∧ c.Covers t ∧ mainL P (t - 1) ≤ c.x ∧
      c.x + c.w ≤ mainR P (t - 1) := by
  have hlr := Lrow_lt_Rrow hP h1 h2
  obtain ⟨j, hjd⟩ : ∃ j, j = Lrow P (t - 1) := ⟨_, rfl⟩
  have hj : j < nBits P := by
    have : Rrow P (t - 1) ≤ nBits P := by
      unfold Rrow nBits
      apply Rb_mono
      have := List.countP_le_length (p := fun i => decide (joinLine P i ≤ t - 1))
        (l := List.range P.length)
      rw [List.length_range] at this
      exact this
    omega
  have hbm : joinLine P (creator P j) ≤ t - 1 ∧ t - 1 < splitLine P (remover P j) :=
    (bit_main_iff P hP hj (t - 1)).mp ⟨by omega, by omega⟩
  -- the square of a marker of the stored bit `j` in row `t - 1`
  have marker : ∀ q, q ≤ 5 → ∃ r ∈ L, r.Covers (t - 1) ∧ labOf P L r = .b (7 * j + q) ∧
      mainL P (t - 1) ≤ r.x ∧ r.x + r.w ≤ mainR P (t - 1) := by
    intro q hq
    have hm : IsMain P (t - 1) (.b (7 * j + q)) := (isMain_marker_iff P hP hj hq (t - 1)).mpr hbm
    have hp := present_marker P hP hj hq hm
    obtain ⟨r, hr, hc, -, hl⟩ := I.row.ex D (K := .b) (mem_expK.mpr ⟨rfl, hp⟩)
    have hloc := (I.loc r hr hc).1 (by rw [hl]; exact hm)
    exact ⟨r, hr, hc, hl, hloc.1, hloc.2⟩
  obtain ⟨r0, hr0, c0, l0, x0, y0⟩ := marker 0 (by omega)
  obtain ⟨r1, hr1, c1, l1, x1, y1⟩ := marker 1 (by omega)
  by_cases e0 : r0.y + r0.h = t
  · by_cases e1 : r1.y + r1.h = t
    · exfalso
      have a0 := line_end T I hr0 c0 e0
      have a1 := line_end T I hr1 c1 e1
      rw [l0] at a0
      rw [l1] at a1
      exact consec_b P (7 * j + 0) t a0 a1
    · exact ⟨r1, hr1, c1, by unfold PRect.Covers at c1 ⊢; omega, x1, y1⟩
  · exact ⟨r0, hr0, c0, by unfold PRect.Covers at c0 ⊢; omega, x0, y0⟩

/-- The rows around the exit line of a signal. The left end of the main interval stays, or it
moves left by `27` if another signal enters on the same line. -/
theorem exit_rows {P : Plan} (hP : Valid P) {k : Nat} (hk : k < nSigs P) {t : Int}
    (ht : (sigAt P k).exit = t) :
    nOut P (t - 1) = k ∧ mainR P t + 27 = mainR P (t - 1) ∧
      (mainL P t ≤ mainL P (t - 1) ∧ mainL P (t - 1) ≤ mainL P t + 27) ∧
      joinLine P 0 ≤ t - 1 ∧ t < splitLine P (P.length - 1) := by
  have hs := sigAt_mem P hk
  have hn := nOut_exit P (sigAt_get P hk)
  rw [ht] at hn
  have hodd := (entry_exit_odd (sigAt P k)).2
  have hR : Rrow P t = Rrow P (t - 1) := by
    apply Rrow_stable
    intro i _ h
    have := (join_split_even P i).1
    omega
  have hL : Lrow P t = Lrow P (t - 1) := by
    apply Lrow_stable
    intro i _ h
    have := (join_split_even P i).2
    omega
  refine ⟨hn.1, ?_, ?_, ?_, ?_⟩
  · unfold mainR xi
    rw [hR, hn.1, hn.2]
    push_cast
    omega
  · rcases mainL_cases P t with h | ⟨k', _, _, h, _⟩ | ⟨i, _, hs', _⟩
    · omega
    · omega
    · have := (join_split_even P i).2
      omega
  · have := join_lt_exit hs 0 (sig_level_ge hs)
    omega
  · have := exit_lt_last_split hP hs
    omega

/-- The cells of the rows `t - 1` and `t` from the left end of the main part of row `t - 1` to
its right end, on the exit line `t` of a signal. -/
theorem exit_cells {P : Plan} (hP : Valid P) {k : Nat} (hk : k < nSigs P) {t : Int}
    (ht : (sigAt P k).exit = t) {x : Int} (hx1 : mainL P (t - 1) ≤ x)
    (hx2 : x ≤ mainR P (t - 1)) :
    (region P (x, t - 1) ↔ x < mainR P (t - 1)) ∧ (region P (x, t) ↔ x < mainR P t) := by
  obtain ⟨_, hR, hL, j0, jl⟩ := exit_rows hP hk ht
  constructor
  · constructor
    · intro h
      rcases zone h with ⟨_, h1⟩ | ⟨_, h1, h2⟩ | ⟨_, h1⟩ <;> omega
    · intro h
      exact region_of_main j0 (by omega) hx1 h
  · constructor
    · intro h
      rcases zone h with ⟨_, h1⟩ | ⟨_, h1, h2⟩ | ⟨_, h1⟩ <;> omega
    · intro h
      exact region_of_main (by omega) jl (by omega) h

/-- A square of row `t - 1` whose stack ends on line `t` belongs to a signal that leaves, to
the stack of a slot of a lower branch that ends there (and then it lies left of the main part),
or to a bridge that ends on a split line. -/
theorem stop_cases {P : Plan} (hP : Valid P) {L : List PRect} {t : Int} (I : Inv P L (t - 1))
    {r : PRect} (hr : r ∈ L) (hc : r.Covers (t - 1)) (hl : last P (labOf P L r) = t) :
    (∃ k, labOf P L r = .a k ∧ k < nSigs P ∧ (sigAt P k).exit = t) ∨
    (∃ i e q, LSlot P i e q ∧ labOf P L r = slotStk (Lb P i + e) q ∧ lowerBot P i e q = t ∧
      r.x + r.w < mainL P (t - 1)) ∨
    (∃ i e, i + 1 < P.length ∧ e < remAt P i ∧
      labOf P L r = .b (7 * (Lb P i + e) + 6) ∧ splitLine P i = t) := by
  have hp := (I.row.rank r hr hc).present
  rcases last_cases hP hp.1 hl with h | ⟨i, e, q, hs, hS, hb⟩ | h
  · exact Or.inl h
  · right; left
    refine ⟨i, e, q, hs, hS, hb, ?_⟩
    apply (I.loc r hr hc).2.2
    have hq := hs.2.2.1
    refine ⟨?_, hp, ?_⟩
    · rw [hS]; unfold slotStk; split <;> simp [Stk.kind]
    · rw [hS]
      have hrm := (remover_of_lslot hP hs).2.1
      have hlow : lowBit (slotStk (Lb P i + e) q) = Lb P i + e := by
        unfold slotStk; split <;> simp only [lowBit] <;> omega
      rw [hlow, hrm]
      have hb8 := slot_bounds q hq
      have hL1 := Lb_succ P i
      have hr3 := remAt_le P i
      rw [lowerBot_eq] at hb
      unfold splitLine
      omega
  · exact Or.inr (Or.inr h)

/-- **The balance on the exit line of a signal**, and the square of the signal in the row
above the line lies in the block of the exit. -/
theorem ev_exit {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {k : Nat} (hk : k < nSigs P)
    (ht : (sigAt P k).exit = t) {a b z : Int} (hb : IsBlock P L t a b) (hz : a < z ∧ z < b)
    (hz1 : mainR P t ≤ z) (hz2 : z < mainR P t + 27) :
    Balanced P L (home P) t a b ∧
      ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .a k → a < r.x ∧ r.x < b := by
  obtain ⟨hO, hR, hL, j0, jl⟩ := exit_rows hP hk ht
  have hm2 := mainL_lt_mainR hP (show joinLine P 0 ≤ t by omega) jl
  have hodd := (entry_exit_odd (sigAt P k)).2
  have hm1 := mainL_lt_mainR hP j0 (show t - 1 < splitLine P (P.length - 1) by omega)
  have hc : ∀ x, mainL P (t - 1) ≤ x → x ≤ mainR P (t - 1) →
      (region P (x, t - 1) ↔ x < mainR P (t - 1)) ∧ (region P (x, t) ↔ x < mainR P t) :=
    fun x h1 h2 => exit_cells hP hk ht h1 h2
  obtain ⟨N, hN⟩ : ∃ N, N = mainR P (t - 1) := ⟨_, rfl⟩
  have hsepN : Sep P L t N := Or.inr
    ⟨fun h => by have := (hc N (by omega) (by omega)).1.mp h; omega,
     fun h => by have := (hc N (by omega) (by omega)).2.mp h; omega⟩
  have nonsep : ∀ x, mainR P t ≤ x → x < N → ¬ Sep P L t x := by
    intro x h1 h2 hs
    rcases hs with ⟨c, hcm, _, c2, c3, c4⟩ | ⟨n1, _⟩
    · have := (hc x (by omega) (by omega)).2.mp (T.cell_mem hcm c3 c4 c2); omega
    · exact n1 ((hc x (by omega) (by omega)).1.mpr (by omega))
  have hbN : b = N := by
    rcases Int.lt_trichotomy b N with h | h | h
    · exact absurd hb.2.1 (nonsep b (by omega) h)
    · exact h
    · exact absurd hsepN (hb.2.2.2 N (by omega) h)
  subst b
  -- a square of the main part crosses `t`, so the block does not reach the left end
  have haM : mainL P (t - 1) ≤ a := by
    obtain ⟨c, hcL, c1, c2, cx1, cx2⟩ := main_cross hP T D I j0 (by omega)
    have hwc := T.width_pos hcL
    apply Classical.byContradiction
    intro h
    exact hb.2.2.2 c.x (by omega) (by omega)
      (Or.inl ⟨c, hcL, c1, c2, Int.le_refl _, by omega⟩)
  have haR : a < mainR P t := by
    apply Classical.byContradiction
    intro h
    exact nonsep a (by omega) (by omega) hb.1
  obtain ⟨hone, hwid⟩ := run_block hP T D I hb (o1 := mainR P t) (o2 := N)
    ⟨by omega, by omega, Int.le_refl _⟩
    (fun x h1 h2 => (hc x (by omega) (by omega)).1.mpr (by omega))
    (fun x h1 h2 => by rw [(hc x (by omega) (by omega)).2]; omega)
  unfold wsum at hwid
  have hw1 := widths_one (cntBetween L (t - 1) .a (a + 1) N)
    (cntBetween L (t - 1) .b (a + 1) N) (cntBetween L (t - 1) .c (a + 1) N)
    (cntBetween L t .a (a + 1) N + 1) (cntBetween L t .b (a + 1) N)
    (cntBetween L t .c (a + 1) N) (by omega) (hone .a) (hone .b) (hone .c)
  -- the square of the signal in row `t - 1`
  have hpres : Present P (.a k) (t - 1) := (present_signal_iff P hk (t - 1)).mpr
    ⟨by have := entry_lt_exit hP (sigAt_mem P hk); omega, by omega⟩
  obtain ⟨rk, hrk, crk, kk, lk⟩ := I.row.ex D (K := .a) (mem_expK.mpr ⟨rfl, hpres⟩)
  have hright : ∀ r ∈ L, r.Covers (t - 1) → kindOf r = .a → r ≠ rk → r.x < rk.x := by
    intro r hr hcr hkr hne
    have hrr := I.row.rank r hr hcr
    have hrr' := I.row.rank rk hrk crk
    rw [RankOK.lt_iff D hr hrk hcr crk (by rw [hkr, kk]) hrr hrr', lk]
    have hkind : (labOf P L r).kind = .a := by rw [hrr.kind, hkr]
    have hpr := hrr.present
    have hne' : labOf P L r ≠ .a k := fun h =>
      hne (RankOK.eq_of_lab D hr hrk hcr crk hrr hrr' (by rw [h, lk]))
    revert hkind hpr hne'
    generalize labOf P L r = S
    intro hkind hpr hne'
    cases S with
    | a k' =>
      have hk' : k' < nSigs P := hpr.1
      have hm := (isMain_signal_iff P hk' (t - 1)).mpr ((present_signal_iff P hk' (t - 1)).mp hpr)
      simp only [IsMain] at hm
      have : k' ≠ k := fun h => hne' (by rw [h])
      show k < k'
      omega
    | b n => simp [Stk.kind] at hkind
    | c j => simp [Stk.kind] at hkind
  have hpos : 0 < cntBetween L (t - 1) .a (a + 1) N := by omega
  unfold cntBetween at hpos
  obtain ⟨rA, hrA, prA⟩ := List.countP_pos_iff.mp hpos
  simp only [decide_eq_true_eq] at prA
  obtain ⟨cA, kA, xA1, xA2⟩ := prA
  have hmk : IsMain P (t - 1) (labOf P L rk) := by
    rw [lk]
    exact (isMain_signal_iff P hk (t - 1)).mpr ((present_signal_iff P hk (t - 1)).mp hpres)
  have hlocK := (I.loc rk hrk crk).1 hmk
  have hwk := T.width_pos hrk
  have hxk : a < rk.x ∧ rk.x < N := by
    by_cases h : rA = rk
    · subst h; omega
    · have := hright rA hrA cA kA h; omega
  have hsec : ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .a k → a < r.x ∧ r.x < N := by
    intro r hr hcr hl
    have : r = rk := RankOK.eq_of_lab D hr hrk hcr crk (I.row.rank r hr hcr)
      (I.row.rank rk hrk crk) (by rw [hl, lk])
    subst this
    exact hxk
  refine ⟨?_, hsec⟩
  -- the balance
  have hN0 : ∀ K, cN P (home P) t K a N = 0 := by
    intro K
    unfold cN
    rw [List.countP_eq_zero]
    intro S hS h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hf, h1, h2⟩ := h
    rcases new_home_cases hP (mem_allStk.mp hS).2 hf with ⟨k', rfl, he, hh⟩ |
        ⟨i, e, q, -, -, -, -, hh, -, hR', -⟩ | ⟨i, -, -, -, hj, -, -⟩
    · -- a signal that enters on `t` has its home at the left end of the main part
      have := mainL_entry P (sigAt_mem P (mem_allStk.mp hS).2) he
      omega
    · omega
    · have := (join_split_even P i).1
      omega
  have cont : ∀ r ∈ L, r.Covers (t - 1) → kindOf r ≠ .a → a < r.x →
      last P (labOf P L r) ≠ t := by
    intro r hr hcr hkr hxr hl
    rcases stop_cases hP I hr hcr hl with ⟨k', h1, -, -⟩ | ⟨i, e, q, -, -, -, h4⟩ |
        ⟨i, e, -, -, -, h4⟩
    · have := (I.row.rank r hr hcr).kind
      rw [h1] at this
      exact hkr this.symm
    · omega
    · have := (join_split_even P i).2
      omega
  intro K
  rw [hN0 K, cB_block T D hb K, Nat.add_zero]
  cases K with
  | a =>
    have h0 : cE P L t .a a N = 0 := by
      unfold cE
      rw [List.countP_eq_zero]
      intro r hr h
      simp only [decide_eq_true_eq] at h
      obtain ⟨hcr, her, hkr, hlr, hx1, hx2⟩ := h
      have hxa : r.x ≠ a := fun hx => block_left T hb (Or.inl rfl) hr hcr hx
        (fun h => by unfold PRect.Covers at h; omega)
      have hone' := hone .a
      unfold cntBetween at hone'
      have hrr : r = rk := eq_of_countP_le_one D.nodup hone' hr hrk
        (by simp only [decide_eq_true_eq]; exact ⟨hcr, hkr, by omega, hx2⟩)
        (by simp only [decide_eq_true_eq]; exact ⟨crk, kk, by omega, hxk.2⟩)
      subst hrr
      rw [lk] at hlr
      exact hlr ht
    have := hone .a
    rw [h0]
    omega
  | b =>
    rw [hw1.2.1, ← cEnd_block T D hb .b]
    unfold cE
    apply List.countP_congr
    intro r hr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨c1, c2, c3, c5, c6⟩
      refine ⟨c1, c2, c3, ?_, c5, c6⟩
      have hxa : r.x ≠ a := fun hx => block_left T hb (Or.inl rfl) hr c1 hx
        (fun h => by unfold PRect.Covers at h; omega)
      exact cont r hr c1 (by rw [c3]; simp) (by omega)
    · rintro ⟨c1, c2, c3, _, c5, c6⟩
      exact ⟨c1, c2, c3, c5, c6⟩
  | c =>
    rw [hw1.2.2, ← cEnd_block T D hb .c]
    unfold cE
    apply List.countP_congr
    intro r hr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨c1, c2, c3, c5, c6⟩
      refine ⟨c1, c2, c3, ?_, c5, c6⟩
      have hxa : r.x ≠ a := fun hx => block_left T hb (Or.inl rfl) hr c1 hx
        (fun h => by unfold PRect.Covers at h; omega)
      exact cont r hr c1 (by rw [c3]; simp) (by omega)
    · rintro ⟨c1, c2, c3, _, c5, c6⟩
      exact ⟨c1, c2, c3, c5, c6⟩

end Tiling.Sq3
