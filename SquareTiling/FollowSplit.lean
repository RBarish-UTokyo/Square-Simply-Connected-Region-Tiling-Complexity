module

public import SquareTiling.FollowSplitA
import Lean.Elab.Tactic.Omega

/-!
# The balance on the split line of a step

Let `t` be the split line of a step `i` that removes `d ≥ 1` stored bits and is not the last
step, and let `x0 = lbX P i`. In row `t - 1` the main interval begins at `x0`; in row `t` the
lower branch of step `i` consists of the pieces `[x0 + 15562 e, x0 + 15562 e + 13436)` of the
removed stored bits `e < d`, the bridge slots `[x0 + 15562 e + 13436, x0 + 15562 (e + 1))`
after them lie outside the region, and the main interval begins at `x0 + 15562 d`.

* A block `(a, b)` of `t` that contains a column of the bridge slot after the removed stored
  bit `e` contains the whole slot. It lies between `x0 - 1` and the right end of the main
  interval of row `t - 1`: if no join happens on `t`, that column lies outside the region in
  both rows; if a join happens on `t`, the marker of the join that crosses `t` stands far right
  (`split_right_sep`). So its cells lie in the region in row `t - 1`, it has at most `2833`
  columns, and it meets no other bridge slot (`split_block`).
* The block is a run that loses the `2126` columns of the bridge slot, so exactly one square
  `B` ends in it without a square `B` beginning, and as many signals and storage stacks begin
  as end (`split_counts`).
* The stack of that square has a line on `t`, so it is a bridge (`split_sq_bridge`). It is not
  a bridge after a stored bit beyond `e`: the squares of the stacks of `B`'s before it need
  more columns than there are between `x0` and the block (`split_bridge_le`). It is not a bridge
  before the stored bit `e`: the blocks of the bridge slots further left hold the squares of
  other bridges (`split_bridge_ge`). So it is the bridge after the stored bit `e`, which ends
  on `t`. No other stack ends in the block, and none begins with its home there
  (`split_no_new`, `splitOK_holds`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Arithmetic -/

theorem ar_s1 {ML x0 r : Int} {d : Nat} (h1 : ML = x0) (h2 : ML + 53150 ≤ r) (h3 : d ≤ 3) :
    x0 + 15562 * d < r := by
  omega

theorem ar_s2 {r MR : Int} (h : r + 2126 ≤ MR) : r ≤ MR := by
  omega

theorem ar_x1 {X MR : Int} (h : X + 13436 ≤ MR) : X - 2126 < MR ∧ X < MR := by
  omega

theorem ar_z1 {x ML MR : Int} (h1 : x + 2100 ≤ ML) (h2 : ML + 13436 ≤ MR) (h3 : MR = x) : False := by
  omega

theorem ar_z2 {x MR : Int} (h1 : MR + 2099 ≤ x) (h2 : MR = x) : False := by
  omega

/-- The widths of a run that loses `2126` cells. -/
theorem widths_lose2126 (x y z u v w : Nat) (o1 o2 : Int)
    (h : ((27 * x + 2126 * y + 680 * z : Nat) : Int) =
      ((27 * u + 2126 * v + 680 * w : Nat) : Int) + (o2 - o1))
    (ho : o2 = o1 + 2126) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) :
    u = x ∧ v = 0 ∧ y = 1 ∧ w = z := by
  subst ho
  have := widths_one x y z u (v + 1) w (by omega) hx hy hz
  omega

/-! ## The block of a split -/

/-- In the row above the split line of a step, the main interval reaches at least `13436` columns
beyond the bridge slot. -/
theorem split_mainR {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) : lbX P i + 15562 * remAt P i + 13436 ≤ mainR P (t - 1) := by
  obtain ⟨-, -, -, -, -, hLR⟩ := split_rows hP hi ht
  have hio := nOut_le_nIn hP (t - 1)
  have hI0 : nIn P (t - 1) = nPlus P i := nIn_split P i (by omega) (by omega)
  have hL1 := Lb_succ P i
  unfold mainR lbX xi
  omega

/-- A join line that coincides with the split line of a step is the join line of a step
`i'' ≥ 1`. -/
theorem split_join_pos {P : Plan} (hP : Valid P) {i i'' : Nat} {t : Int}
    (ht : splitLine P i = t) (hj : joinLine P i'' = t) : 1 ≤ i'' := by
  apply Nat.pos_of_ne_zero
  intro h0
  subst h0
  have := joinLine_zero_lt P hP
  have := splitLine_le P (Nat.zero_le i)
  omega

/-- If no join happens on the split line `t` of a step, the column of the right end of the
main interval of row `t - 1` lies outside the region in both rows `t - 1` and `t`. -/
theorem split_sep_mainR {P : Plan} (hP : Valid P) {L : List PRect} {i : Nat}
    (hi : i + 1 < P.length) {t : Int} (ht : splitLine P i = t)
    (hj : ¬ ∃ i'', i'' < P.length ∧ joinLine P i'' = t) : Sep P L t (mainR P (t - 1)) := by
  obtain ⟨j0, jl⟩ := split_lines hP hi ht
  have hR : mainR P t = mainR P (t - 1) := by
    rcases mainR_cases P t with h | ⟨k, -, hk, -, -⟩ | ⟨i'', hi'', hj'', -⟩
    · exact h
    · exact absurd hk (ar_parity (entry_exit_odd (sigAt P k)).2
        (by rw [← ht]; exact (join_split_even P i).2))
    · exact absurd ⟨i'', hi'', hj''⟩ hj
  have hlr0 := mainL_lt_mainR hP j0 (Int.lt_trans (Int.sub_one_lt_of_le (Int.le_refl t)) jl)
  have hlr1 := mainL_lt_mainR hP (ar_le_of_le_pred j0) jl
  refine Or.inr ⟨?_, ?_⟩
  · intro h
    rcases zone h with ⟨_, h1⟩ | ⟨_, _, h2⟩ | ⟨_, h1⟩
    · exact ar_z1 h1 hlr0 rfl
    · exact Int.lt_irrefl _ h2
    · exact ar_z2 h1 rfl
  · intro h
    rcases zone h with ⟨_, h1⟩ | ⟨_, _, h2⟩ | ⟨_, h1⟩
    · exact ar_z1 h1 hlr1 hR
    · exact Int.lt_irrefl _ (hR ▸ h2)
    · exact ar_z2 h1 hR

/-- **The right end of the block of a split.** On the split line `t` of a step `i`, some
separator lies right of the bridge slot and at most at the right end of the main interval of
row `t - 1`. -/
theorem split_right_sep {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi : i + 1 < P.length)
    (ht : splitLine P i = t) :
    ∃ Y, Sep P L t Y ∧ lbX P i + 15562 * remAt P i < Y ∧ Y ≤ mainR P (t - 1) := by
  have hi0 : i < P.length := by omega
  have hrem := remAt_le P i
  have hm0 := (split_rows hP hi ht).2.1
  by_cases hj : ∃ i'', i'' < P.length ∧ joinLine P i'' = t
  · obtain ⟨i'', hi'', hj''⟩ := hj
    obtain ⟨r5, hr5, hc5, hx5, -, -, hM5, hfar⟩ :=
      join_r5 hP T D I (split_join_pos hP ht hj'') hi'' hj''
    exact ⟨r5.x, Or.inl ⟨r5, hr5, hc5, hx5, Int.le_refl _, ar_w (T.width_pos hr5)⟩,
      ar_s1 hm0 (hfar i hi0 ht) hrem, ar_s2 hM5⟩
  · exact ⟨mainR P (t - 1), split_sep_mainR hP hi ht hj, (ar_x1 (split_mainR hP hi ht)).2,
      Int.le_refl _⟩

/-- The columns of the bridge slot after a stored bit that a step removes are not separators
of the split line of the step. -/
theorem split_hole_nsep {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    {i e : Nat} (hi : i + 1 < P.length) (he : e < remAt P i) {t : Int} (ht : splitLine P i = t)
    {x : Int} (h1 : lbX P i + 15562 * e + 13436 ≤ x) (h2 : x < lbX P i + 15562 * (e + 1)) :
    ¬ Sep P L t x := by
  have hc := split_cells hP hi ht x
  have hMR := split_mainR hP hi ht
  intro hs
  rcases hs with ⟨c, hcm, c1, c2, c3, c4⟩ | ⟨n1, _⟩
  · exact hc.2.2.2.1 e he h1 h2 (T.cell_mem hcm c3 c4 c2)
  · exact n1 (hc.2.1 (by omega) (by omega))

/-- **The block of a split.** A block of the split line of a step `i` that contains a column of
the bridge slot after the removed stored bit `e` begins in the last `708` columns of the piece
of that stored bit, ends in the first `708` columns after the bridge slot, and lies in the main
interval of row `t - 1`. -/
theorem split_block {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i e : Nat} (hi : i + 1 < P.length)
    (he : e < remAt P i) (ht : splitLine P i = t) {a b z : Int} (hb : IsBlock P L t a b)
    (haz : a < z) (hzb : z < b) (hz1 : lbX P i + 15562 * e + 13436 ≤ z)
    (hz2 : z < lbX P i + 15562 * (e + 1)) :
    lbX P i + 15562 * e + 12728 ≤ a ∧ a < lbX P i + 15562 * e + 13436 ∧
      lbX P i + 15562 * (e + 1) ≤ b ∧ b ≤ lbX P i + 15562 * (e + 1) + 707 ∧
      b ≤ mainR P (t - 1) := by
  have hc := split_cells hP hi ht
  have hMR := split_mainR hP hi ht
  obtain ⟨Y, hY, hY1, hY2⟩ := split_right_sep hP T D I hi ht
  have hnsep : ∀ x, lbX P i + 15562 * e + 13436 ≤ x → x < lbX P i + 15562 * (e + 1) →
      ¬ Sep P L t x := fun x h1 h2 => split_hole_nsep hP T hi he ht h1 h2
  have hsep0 : Sep P L t (lbX P i - 1) :=
    Or.inr ((hc (lbX P i - 1)).1 (Int.sub_one_lt_of_le (Int.le_refl _)))
  have ha0 : lbX P i - 1 ≤ a := by
    apply Classical.byContradiction
    intro h
    exact hb.2.2.2 _ (by omega) (by omega) hsep0
  have ha1 : a < lbX P i + 15562 * e + 13436 := by
    apply Classical.byContradiction
    intro h
    exact hnsep a (by omega) (by omega) hb.1
  have hbM : lbX P i + 15562 * (e + 1) ≤ b := by
    apply Classical.byContradiction
    intro h
    exact hnsep b (by omega) (by omega) hb.2.1
  have hbY : b ≤ Y := by
    apply Classical.byContradiction
    intro h
    exact hb.2.2.2 Y (by omega) (by omega) hY
  have hreg : ∀ x, a < x → x < b → region P (x, t - 1) := fun x h1 h2 =>
    (hc x).2.1 (by omega) (by omega)
  have hw := block_width hP T D I hb hreg
  clear hc hreg hnsep
  refine ⟨by omega, ha1, hbM, by omega, by omega⟩

/-- **The counts of a split block.** The block of a bridge slot of a split is a run that loses
the bridge slot: exactly one square `B` ends in it and none begins, and as many squares `A`
and `C` begin as end. -/
theorem split_counts {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i e : Nat} (hi : i + 1 < P.length)
    (he : e < remAt P i) (ht : splitLine P i = t) {a b : Int} (hb : IsBlock P L t a b)
    (ha0 : lbX P i + 15562 * e + 12728 ≤ a) (ha1 : a < lbX P i + 15562 * e + 13436)
    (hbM : lbX P i + 15562 * (e + 1) ≤ b) (hb7 : b ≤ lbX P i + 15562 * (e + 1) + 707)
    (hbR : b ≤ mainR P (t - 1)) :
    cntBetween L t .a (a + 1) b = cntBetween L (t - 1) .a (a + 1) b ∧
      cntBetween L t .b (a + 1) b = 0 ∧ cntBetween L (t - 1) .b (a + 1) b = 1 ∧
      cntBetween L t .c (a + 1) b = cntBetween L (t - 1) .c (a + 1) b := by
  have hc := split_cells hP hi ht
  have hRR := mainR_le_of_even (P := P) (t := t) (by rw [← ht]; exact (join_split_even P i).2)
  have hJ1 : ∀ x, a < x → x < b → region P (x, t - 1) := fun x h1 h2 =>
    (hc x).2.1 (by omega) (by omega)
  have hJ2 : ∀ x, a < x → x < b → (region P (x, t) ↔
      ¬ (lbX P i + 15562 * e + 13436 ≤ x ∧ x < lbX P i + 15562 * (e + 1))) := by
    intro x h1 h2
    constructor
    · intro h hh
      exact (hc x).2.2.2.1 e he hh.1 hh.2 h
    · intro hh
      rcases Int.lt_or_le x (lbX P i + 15562 * e + 13436) with h3 | h3
      · exact (hc x).2.2.1 e he (by omega) h3
      · by_cases hlast : e + 1 < remAt P i
        · exact (hc x).2.2.1 (e + 1) hlast (by omega) (by omega)
        · have hd : remAt P i = e + 1 := by omega
          exact (hc x).2.2.2.2 (by rw [hd]; omega) (by omega)
  obtain ⟨hone, hwid⟩ := run_block hP T D I hb (o1 := lbX P i + 15562 * e + 13436)
    (o2 := lbX P i + 15562 * (e + 1)) ⟨by omega, by omega, hbM⟩ hJ1 hJ2
  unfold wsum at hwid
  have hw := widths_lose2126 _ _ _ _ _ _ _ _ hwid (by omega) (hone .a)
    (hone .b) (hone .c)
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩

/-! ## The bridge of a split block -/

/-- A square `B` of the main interval of the row above a split line that ends on the line
belongs to a bridge of the main part: only the bridges have lines congruent to the split
lines modulo `2126`. -/
theorem split_sq_bridge {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi : i + 1 < P.length) (ht : splitLine P i = t)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers (t - 1)) (hk : kindOf r = .b) (he : r.y + r.h = t)
    (hx1 : lbX P i ≤ r.x) (hx2 : r.x < mainR P (t - 1)) :
    ∃ j, labOf P L r = .b (7 * j + 6) ∧ Lb P i ≤ j ∧ j + 1 < Rrow P (t - 1) := by
  obtain ⟨hL0, hm0, -, -, -, -⟩ := split_rows hP hi ht
  have hmain := lab_main hP I hr hc (by rw [hm0]; exact hx1) hx2
  have hl := line_end T I hr hc he
  have hkk := (I.row.rank r hr hc).kind
  rw [hk] at hkk
  cases hS : labOf P L r with
  | a k => rw [hS] at hkk; simp [Stk.kind] at hkk
  | c j => rw [hS] at hkk; simp [Stk.kind] at hkk
  | b n =>
    rw [hS] at hl hmain
    have hph : phase P (.b n) = 57402 * ((n / 7 : Nat) : Int) + dq (n % 7) := rfl
    simp only [Stk.kind, Kd.height] at hl
    rw [hph] at hl
    obtain ⟨k, hk'⟩ := Int.dvd_of_emod_eq_zero hl
    clear hl
    have h6 : n % 7 = 6 := by
      have hq : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨
          n % 7 = 6 := by omega
      unfold splitLine at ht
      rcases hq with h | h | h | h | h | h | h <;> rw [h] at hk' <;> simp only [dq] at hk' <;>
        omega
    obtain ⟨m1, m2⟩ := hmain
    rw [hL0] at m1
    rw [ite_eq_left h6] at m2
    exact ⟨n / 7, by rw [show 7 * (n / 7) + 6 = n by omega], m1, m2⟩

/-- **The bridge of a split block is not a bridge after a later stored bit**: the squares of
the stacks of `B`'s before it stand side by side right of the left end of the main interval. -/
theorem split_bridge_le {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i e : Nat} (hi : i + 1 < P.length)
    (he : e < remAt P i) (ht : splitLine P i = t) {r : PRect} (hr : r ∈ L)
    (hc : r.Covers (t - 1)) (hx : r.x < lbX P i + 15562 * (e + 1) + 707) {j : Nat}
    (hl : labOf P L r = .b (7 * j + 6)) (hj1 : Lb P i ≤ j) (hj2 : j + 1 < Rrow P (t - 1)) :
    j ≤ Lb P i + e := by
  obtain ⟨hL0, hm0, -, -, -, -⟩ := split_rows hP hi ht
  have hd := remAt_le P i
  have hpres : ∀ m, 7 * Lb P i ≤ m → m ≤ 7 * Lb P i + (7 * (j - Lb P i) + 6) →
      Present P (.b m) (t - 1) := fun m h1 h2 =>
    present_b_main hP (by rw [hL0]; exact h1) (by omega)
  have hm1 : IsMain P (t - 1) (.b (7 * Lb P i)) :=
    isMain_b_of (by rw [hL0]; exact Nat.le_refl _) (by omega)
  obtain ⟨r1, hr1, hc1, -, hl1⟩ := I.row.ex D (mem_expK.mpr ⟨rfl, hpres _ (Nat.le_refl _)
    (Nat.le_add_right _ _)⟩)
  have hloc1 := ((I.loc r1 hr1 hc1).1 (by rw [hl1]; exact hm1)).1
  rw [hm0] at hloc1
  have hch := chain_b T D I.row hr1 hc1 hl1 (7 * (j - Lb P i) + 6) hpres r hr hc
    (by rw [hl, show 7 * Lb P i + (7 * (j - Lb P i) + 6) = 7 * j + 6 by omega])
  apply Classical.byContradiction
  intro hgt
  have hk : 7 * e + 13 ≤ 7 * (j - Lb P i) + 6 := by omega
  have : (2126 : Int) * ((7 * e + 13 : Nat) : Int) ≤
      2126 * ((7 * (j - Lb P i) + 6 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hk) (by decide)
  generalize ((7 * (j - Lb P i) + 6 : Nat) : Int) = K at hch this
  push_cast at this
  omega

/-- **The bridge of a split block is not a bridge before the stored bit of its bridge slot**:
the blocks of the bridge slots further left hold the squares of other bridges. -/
theorem split_bridge_ge {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi : i + 1 < P.length)
    (ht : splitLine P i = t) :
    ∀ e : Nat, e < remAt P i → ∀ a b z : Int, IsBlock P L t a b → a < z → z < b →
      lbX P i + 15562 * e + 13436 ≤ z → z < lbX P i + 15562 * (e + 1) →
      ∀ r ∈ L, r.Covers (t - 1) → kindOf r = .b → a + 1 ≤ r.x → r.x < b →
      ∀ j, labOf P L r = .b (7 * j + 6) → Lb P i + e ≤ j := by
  intro e
  induction e with
  | zero =>
    intro he a b z hb haz hzb hz1 hz2 r hr hc hk hx1 hx2 j hl
    obtain ⟨ha0, ha1, hbM, hb7, hbR⟩ := split_block hP T D I hi he ht hb haz hzb hz1 hz2
    obtain ⟨j', hl', hj1, -⟩ := split_sq_bridge hP T I hi ht hr hc hk
      (block_ends D hb hr hc (by omega) hx2) (by omega) (by omega)
    rw [hl] at hl'
    have := Stk.b.inj hl'
    omega
  | succ e ih =>
    intro he a b z hb haz hzb hz1 hz2 r hr hc hk hx1 hx2 j hl
    have he' : e < remAt P i := by omega
    obtain ⟨ha0, ha1, hbM, hb7, hbR⟩ := split_block hP T D I hi he ht hb haz hzb hz1 hz2
    -- the block of the bridge slot before
    obtain ⟨a', b', hb', ha1', hb1'⟩ := block_around T D
      (split_hole_nsep hP T hi he' ht (x := lbX P i + 15562 * e + 13436) (Int.le_refl _)
        (by omega))
    obtain ⟨ha0', ha1'', hbM', hb7', hbR'⟩ :=
      split_block hP T D I hi he' ht hb' ha1' hb1' (Int.le_refl _) (by omega)
    obtain ⟨-, -, hB1, -⟩ := split_counts hP T D I hi he' ht hb' ha0' ha1'' hbM' hb7' hbR'
    have hpos : 0 < cntBetween L (t - 1) .b (a' + 1) b' := by rw [hB1]; exact Nat.one_pos
    unfold cntBetween at hpos
    obtain ⟨r', hr', pr'⟩ := List.countP_pos_iff.mp hpos
    simp only [decide_eq_true_eq] at pr'
    obtain ⟨hc', hk', hx1', hx2'⟩ := pr'
    obtain ⟨j', hl', hj1', hj2'⟩ := split_sq_bridge hP T I hi ht hr' hc' hk'
      (block_ends D hb' hr' hc' (by omega) hx2') (by omega) (by omega)
    have hih := ih he' a' b' _ hb' ha1' hb1' (Int.le_refl _) (by omega) r' hr' hc' hk' hx1' hx2'
      j' hl'
    have hlt : r'.x < r.x := by
      push_cast at ha0
      omega
    have hS := (RankOK.lt_iff D hr' hr hc' hc (by rw [hk', hk]) (I.row.rank r' hr' hc')
      (I.row.rank r hr hc)).mp hlt
    rw [hl', hl] at hS
    have hS' : 7 * j' + 6 < 7 * j + 6 := hS
    omega

/-- **The bridge of a split block.** The square `B` of row `t - 1` in the block of the bridge
slot after the removed stored bit `e` belongs to the bridge after that stored bit. -/
theorem split_bridge_id {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i e : Nat} (hi : i + 1 < P.length)
    (he : e < remAt P i) (ht : splitLine P i = t) {a b z : Int} (hb : IsBlock P L t a b)
    (haz : a < z) (hzb : z < b) (hz1 : lbX P i + 15562 * e + 13436 ≤ z)
    (hz2 : z < lbX P i + 15562 * (e + 1)) {r : PRect} (hr : r ∈ L) (hc : r.Covers (t - 1))
    (hk : kindOf r = .b) (hx1 : a + 1 ≤ r.x) (hx2 : r.x < b) :
    labOf P L r = .b (7 * (Lb P i + e) + 6) := by
  obtain ⟨ha0, ha1, hbM, hb7, hbR⟩ := split_block hP T D I hi he ht hb haz hzb hz1 hz2
  obtain ⟨j, hl, hj1, hj2⟩ := split_sq_bridge hP T I hi ht hr hc hk
    (block_ends D hb hr hc (by omega) hx2) (by omega) (by omega)
  have h1 := split_bridge_le hP T D I hi he ht hr hc (by omega) hl hj1 hj2
  have h2 := split_bridge_ge hP T D I hi ht e he a b z hb haz hzb hz1 hz2 r hr hc hk hx1 hx2 j hl
  rw [hl, show j = Lb P i + e by omega]

/-- On the split line `t` of a step, no stack that begins on `t` has its home in a block that
ends at most at the right end of the main interval of row `t - 1`. -/
theorem split_no_new {P : Plan} (hP : Valid P) {i : Nat} {t : Int} (ht : splitLine P i = t)
    {a b : Int} (hbR : b ≤ mainR P (t - 1)) (K : Kd) : cN P (home P) t K a b = 0 := by
  have hev : t % 2 = 0 := by rw [← ht]; exact (join_split_even P i).2
  have hRR := mainR_le_of_even (P := P) hev
  unfold cN
  rw [List.countP_eq_zero]
  intro S hS h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hf, h1, h2⟩ := h
  rcases new_home_cases hP (mem_allStk.mp hS).2 hf with ⟨k, -, he, -⟩ |
      ⟨i'', e, q, -, -, -, -, hh, -, hR', -⟩ | ⟨i', -, -, -, -, hh, hmr⟩
  · exact ar_parity (entry_exit_odd (sigAt P k)).1 hev he
  · omega
  · omega

/-- **The condition on splits holds** for every valid plan, every tiling of its region and
every line. -/
theorem splitOK_holds (P : Plan) (L : List PRect) (t : Int) (hP : Valid P)
    (T : Tiles (region P) L) : SplitOK P L t := by
  intro D I _ i e hi he ht a b z hb haz hzb hz1 hz2
  obtain ⟨ha0, ha1, hbM, hb7, hbR⟩ := split_block hP T D I hi he ht hb haz hzb hz1 hz2
  obtain ⟨hca, hcb, hBJ, hcc⟩ := split_counts hP T D I hi he ht hb ha0 ha1 hbM hb7 hbR
  -- the square `B` of the block in row `t - 1`
  have hpos : 0 < cntBetween L (t - 1) .b (a + 1) b := by
    rw [hBJ]
    exact Nat.one_pos
  unfold cntBetween at hpos
  obtain ⟨rJ, hrJ, prJ⟩ := List.countP_pos_iff.mp hpos
  simp only [decide_eq_true_eq] at prJ
  obtain ⟨cJ, kJ, xJ1, xJ2⟩ := prJ
  have hlabJ : labOf P L rJ = .b (7 * (Lb P i + e) + 6) :=
    split_bridge_id hP T D I hi he ht hb haz hzb hz1 hz2 hrJ cJ kJ xJ1 xJ2
  have hsec : ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .b (7 * (Lb P i + e) + 6) →
      a < r.x ∧ r.x < b := by
    intro r hr hcr hl
    have : r = rJ := RankOK.eq_of_lab D hr hrJ hcr cJ (I.row.rank r hr hcr)
      (I.row.rank rJ hrJ cJ) (by rw [hl, hlabJ])
    rw [this]
    exact ⟨Int.lt_iff_add_one_le.mpr xJ1, xJ2⟩
  -- the balance
  obtain ⟨-, hlastG⟩ := split_bridge_last hP hi he
  rw [ht] at hlastG
  have hev : t % 2 = 0 := by rw [← ht]; exact (join_split_even P i).2
  have hEac : ∀ K, K ≠ .b → cE P L t K a b = cntBetween L (t - 1) K (a + 1) b := by
    intro K hK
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
      have hk := (I.row.rank r hr c1).kind
      have hv := (I.row.rank r hr c1).present.1
      exact last_ne_even hP hv (by rw [hk, c3]; exact hK) hev
  have hEb : cE P L t .b a b = 0 := by
    unfold cE
    rw [List.countP_eq_zero]
    intro r hr h
    simp only [decide_eq_true_eq] at h
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h
    have hone : L.countP (fun r => decide (r.Covers (t - 1) ∧ kindOf r = .b ∧ a + 1 ≤ r.x ∧
        r.x < b)) ≤ 1 := by
      have := hBJ
      unfold cntBetween at this
      rw [this]
      exact Nat.le_refl _
    have : r = rJ := eq_of_countP_le_one D.nodup hone hr hrJ
      (by simp only [decide_eq_true_eq]; exact ⟨c1, c3, block_x_gt T hb hr c1 c2 c5, c6⟩)
      (by simp only [decide_eq_true_eq]; exact ⟨cJ, kJ, xJ1, xJ2⟩)
    rw [this, hlabJ] at c4
    exact c4 hlastG
  refine ⟨?_, hsec⟩
  intro K
  rw [cB_block T D hb K, split_no_new hP ht hbR K, Nat.add_zero]
  cases K with
  | a =>
    rw [hEac .a (by decide)]
    exact hca
  | b =>
    rw [hEb]
    exact hcb
  | c =>
    rw [hEac .c (by decide)]
    exact hcc

end Tiling.Sq3
