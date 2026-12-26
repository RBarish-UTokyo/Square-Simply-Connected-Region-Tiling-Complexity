module

public import SquareTiling.FollowJoin
import Lean.Elab.Tactic.Omega

/-!
# The rows around a split line

Let `t` be the split line of a step `i` that removes `d ≥ 1` stored bits and is not the last
step, and let `x0 = lbX P i`.

* The lower branches of the earlier steps have ended above row `t - 1`
  (`lowerBot_lt_split`), so in the rows `t - 1` and `t` the region has no cell left of `x0`; in
  row `t - 1` the main interval begins at `x0`; in row `t` the lower branch of step `i`
  occupies, for every removed stored bit `e < d`, the piece `[x0 + 15562 e, x0 + 15562 e + 13436)`,
  the bridge slot `[x0 + 15562 e + 13436, x0 + 15562 (e + 1))` after it lies outside the region,
  and the main interval begins at `x0 + 15562 d` (`split_rows`, `split_cells`).
* The bridge after every removed stored bit ends on `t` (`split_bridge_last`).
* In a block of line `t` whose cells lie in the region in row `t - 1`, at most one square of
  each kind ends, so the block has at most `2833` columns (`block_one`, `block_width`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Lower branches around a split line -/

/-- The lower branch of a step has ended in the row above the split line of every step with a
larger number. -/
theorem lowerBot_lt_split {P : Plan} {i i' e q : Nat} (hlt : i' < i) (he : e < remAt P i')
    (hq : q < 8) : lowerBot P i' e q < splitLine P i - 1 := by
  have hb := base_lt P hlt
  have hL1 := Lb_succ P i'
  have hL2 := Lb_mono P (show i' + 1 ≤ i + 1 by omega)
  have hs := slot_bounds q hq
  rw [lowerBot_eq]
  unfold splitLine
  omega

/-- In the row above a split line and on it, a cell of a lower branch belongs to the lower
branch of the step of the split line, and lies on the split line. -/
theorem lower_at_split {P : Plan} {i : Nat} {x y : Int} (h : lowerBranch P (x, y))
    (hy : y = splitLine P i - 1 ∨ y = splitLine P i) :
    y = splitLine P i ∧ lbX P i ≤ x ∧ x < lbX P i + 15562 * remAt P i - 2126 := by
  obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  obtain ⟨f1, f2, -, -, -⟩ := lower_facts (x := x) (y := y) hi' he hq h6 hx1 hx2 hy1 hy2
  have hy1' : splitLine P i' ≤ y := hy1
  have hy2' : y < lowerBot P i' e q := hy2
  clear hx1 hx2 hy1 hy2 h6
  have hii : i' = i := by
    rcases Nat.lt_trichotomy i' i with hlt | heq | hgt
    · have := lowerBot_lt_split (P := P) hlt he hq
      clear f1 f2 hy1'
      omega
    · exact heq
    · have := splitLine_lt P hgt
      clear f1 f2 hy2'
      omega
  subst hii
  refine ⟨?_, f1, f2⟩
  clear f1 f2 hy2'
  omega

theorem Rrow_le_nBits (P : Plan) (y : Int) : Rrow P y ≤ nBits P := by
  unfold Rrow nBits
  apply Rb_mono
  have := List.countP_le_length (p := fun i => decide (joinLine P i ≤ y))
    (l := List.range P.length)
  rw [List.length_range] at this
  exact this

/-- A stack of `B`'s whose stored bits lie in the main part of row `y` is present. -/
theorem present_b_main {P : Plan} (hP : Valid P) {y : Int} {m : Nat} (h1 : 7 * Lrow P y ≤ m)
    (h2 : m + 2 ≤ 7 * Rrow P y) : Present P (.b m) y := by
  have hRn := Rrow_le_nBits P y
  apply isMain_present hP (S := .b m) (by show m + 1 < 7 * nBits P; omega)
  show Lrow P y ≤ m / 7 ∧ m / 7 + (if m % 7 = 6 then 1 else 0) < Rrow P y
  refine ⟨by omega, ?_⟩
  split <;> omega

/-- The row above the split line of a step that is not the last step, and the split line
itself, lie in the rows of the main part. -/
theorem split_lines {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) : joinLine P 0 ≤ t - 1 ∧ t < splitLine P (P.length - 1) := by
  have h1 := joinLine_zero_lt P hP
  have h2 := splitLine_le P (Nat.zero_le i)
  have h3 := splitLine_lt P (show i < P.length - 1 by omega)
  omega

/-- The stored bit after the bits that a step removes was joined to the main part above the
split line of the step. -/
theorem split_next_joined {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) : Lb P (i + 1) < Rrow P (t - 1) := by
  have hpos := hP.pos i hi
  have hRn : Rb P (i + 1) ≤ nBits P := Rb_mono P (by omega)
  have hj : Lb P (i + 1) < nBits P := by omega
  rw [lt_Rrow_iff P hj]
  obtain ⟨_, c2, _⟩ := creator_spec P hj
  have hci : creator P (Lb P (i + 1)) ≤ i := by
    apply Nat.le_of_not_lt
    intro h
    have := Rb_mono P (show i + 1 ≤ creator P (Lb P (i + 1)) by omega)
    clear hRn hj
    omega
  have hb := base_mono P hci
  unfold joinLine
  unfold splitLine at ht
  clear hRn hj hpos
  omega

/-- The rows around the split line of a step `i` that is not the last step. -/
theorem split_rows {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) :
    Lrow P (t - 1) = Lb P i ∧ mainL P (t - 1) = lbX P i ∧
      mainL P t = lbX P i + 15562 * remAt P i ∧ joinLine P 0 ≤ t - 1 ∧
      t < splitLine P (P.length - 1) ∧ Lb P (i + 1) < Rrow P (t - 1) := by
  have hi0 : i < P.length := by omega
  have e1 : splitLine P i - 1 ≤ t - 1 := by omega
  have e2 : t - 1 ≤ splitLine P i := by omega
  have e3 : splitLine P i - 1 ≤ t := by omega
  have e4 : t ≤ splitLine P i := by omega
  obtain ⟨j0, jl⟩ := split_lines hP hi ht
  have hn := split_next_joined hP hi ht
  have hL0 : Lrow P (t - 1) = Lb P i := split_Lrow hi0 ht
  have hL1 : Lrow P t = Lb P (i + 1) := Lrow_split P hi0 (Int.le_of_eq ht) (fun _ => by
      rw [← ht]
      exact splitLine_lt P (Nat.lt_succ_self i))
  have hI0 : nIn P (t - 1) = nPlus P i := nIn_split P i e1 e2
  have hI1 : nIn P t = nPlus P i := nIn_split P i e3 e4
  refine ⟨hL0, ?_, ?_, j0, jl, hn⟩
  · unfold mainL lbX
    rw [hL0, hI0]
  · unfold mainL lbX
    rw [hL1, hI1, xi_succ_eq']

/-- The cells of the rows `t - 1` and `t` around the split line `t` of a step `i`. -/
theorem split_cells {P : Plan} (hP : Valid P) {i : Nat} (hi : i + 1 < P.length) {t : Int}
    (ht : splitLine P i = t) (x : Int) :
    (x < lbX P i → ¬ region P (x, t - 1) ∧ ¬ region P (x, t)) ∧
    (lbX P i ≤ x → x < mainR P (t - 1) → region P (x, t - 1)) ∧
    (∀ e : Nat, e < remAt P i → lbX P i + 15562 * e ≤ x → x < lbX P i + 15562 * e + 13436 →
      region P (x, t)) ∧
    (∀ e : Nat, e < remAt P i → lbX P i + 15562 * e + 13436 ≤ x →
      x < lbX P i + 15562 * (e + 1) → ¬ region P (x, t)) ∧
    (lbX P i + 15562 * remAt P i ≤ x → x < mainR P t → region P (x, t)) := by
  obtain ⟨-, hm0, hm1, j0, jl, -⟩ := split_rows hP hi ht
  have hlr0 := mainL_lt_mainR hP j0 (by omega)
  have hlr1 := mainL_lt_mainR hP (show joinLine P 0 ≤ t by omega) jl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    constructor
    · intro h
      rcases zone h with ⟨hl, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1⟩
      · have := lower_at_split hl (Or.inl (by rw [ht]))
        omega
      · omega
      · omega
    · intro h
      rcases zone h with ⟨hl, _⟩ | ⟨_, h1, _⟩ | ⟨_, h1⟩
      · have := lower_at_split hl (Or.inr ht.symm)
        omega
      · omega
      · omega
  · intro h1 h2
    exact region_of_main j0 (by omega) (by omega) h2
  · intro e he h1 h2
    have := lower_full (P := P) (i := i) (by omega) he h1 h2
    rw [ht] at this
    exact Or.inr (Or.inr this)
  · intro e he h1 h2 h
    rcases zone h with ⟨hl, _⟩ | ⟨_, h3, _⟩ | ⟨_, h3⟩
    · obtain ⟨i', e', q, hi', he', hq, h6, hx1, hx2, hy1, hy2⟩ := hl
      have hii : i' = i := by
        rcases Nat.lt_trichotomy i' i with hlt | heq | hgt
        · have := lowerBot_lt_split (P := P) hlt he' hq
          have hy2' : t < lowerBot P i' e' q := hy2
          omega
        · exact heq
        · have := splitLine_lt P hgt
          have hy1' : splitLine P i' ≤ t := hy1
          omega
      subst hii
      have hb' := slot_bounds q hq
      have hxa' := xi_add P (Lb P i') e' (nPlus P i')
      have := hb'.2.2.1 h6
      have hx1' : xi P (Lb P i' + e') (nPlus P i') + slotOff q ≤ x := hx1
      have hx2' : x < xi P (Lb P i' + e') (nPlus P i') + slotOff q + slotWidth q := hx2
      unfold lbX at h1 h2
      clear hx1 hx2 hy1 hy2 hm0 hm1 hlr0 hlr1
      omega
    · have : (15562 : Int) * (e + 1) ≤ 15562 * remAt P i := by omega
      omega
    · omega
  · intro h1 h2
    exact region_of_main (by omega) jl (by omega) h2

/-- On a line that is not the exit line of a signal, the main interval does not lose columns on
the right. -/
theorem mainR_le_of_even {P : Plan} {t : Int} (ht : t % 2 = 0) : mainR P (t - 1) ≤ mainR P t := by
  rcases mainR_cases P t with h | ⟨k, -, hk, -, -⟩ | ⟨i, -, -, hR0, hR1, hO1, hO0⟩
  · omega
  · have := (entry_exit_odd (sigAt P k)).2
    omega
  · unfold mainR
    rw [hR0, hR1, hO1, hO0, xi_succ_eq]
    omega

/-! ## The bridges that end on a split line -/

/-- The bridge after a stored bit that a step removes ends on the split line of the step. -/
theorem split_bridge_last {P : Plan} (hP : Valid P) {i e : Nat} (hi : i + 1 < P.length)
    (he : e < remAt P i) :
    (Stk.b (7 * (Lb P i + e) + 6)).Valid P ∧
      last P (.b (7 * (Lb P i + e) + 6)) = splitLine P i := by
  have hpos := hP.pos i hi
  have hRn : Rb P (i + 1) ≤ nBits P := Rb_mono P (by omega)
  have hL1 := Lb_succ P i
  have hr : remover P (Lb P i + e) = i :=
    remover_eq P (by omega) (by omega) (by omega)
  refine ⟨show 7 * (Lb P i + e) + 6 + 1 < 7 * nBits P by omega, ?_⟩
  show lastB P (7 * (Lb P i + e) + 6) = splitLine P i
  rw [lastB_bridge, hr]

/-- A stack of `B`'s of a stored bit before the bits that step `i` removes has ended above the
split line of step `i`. -/
theorem lastB_lt_split {P : Plan} (hP : Valid P) {i n : Nat} (hi : i < P.length)
    (hn : n / 7 < Lb P i) : last P (.b n) < splitLine P i := by
  have hLn : Lb P i ≤ nBits P := by
    unfold nBits
    rw [← hP.fin]
    exact Lb_mono P (Nat.le_of_lt hi)
  have hjn : n / 7 < nBits P := by omega
  obtain ⟨r1, r2, r3⟩ := remover_spec P hP hjn
  have hri : remover P (n / 7) < i := by
    apply Nat.lt_of_not_ge
    intro h
    have := Lb_mono P h
    omega
  show lastB P n < splitLine P i
  by_cases hc : n % 7 = 6
  · unfold lastB
    rw [ite_eq_left hc]
    exact splitLine_lt P hri
  · rw [lastB_eq P hP hjn hc]
    have hb := base_lt P hri
    have hd := dq_le_57348 (n % 7)
    have hL1 := Lb_mono P (show remover P (n / 7) + 1 ≤ i by omega)
    have hL2 := Lb_mono P (show i ≤ i + 1 by omega)
    unfold splitLine
    omega

/-! ## Blocks of a line whose cells lie in the region in the row above -/

/-- **At most one ending square of each kind.** In a block of line `t` whose cells lie in the
region in row `t - 1`, at most one square of each kind ends. -/
theorem block_one {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {a b : Int} (hb : IsBlock P L t a b)
    (h1 : ∀ z, a < z → z < b → region P (z, t - 1)) (K : Kd) :
    cntBetween L (t - 1) K (a + 1) b ≤ 1 := by
  rcases Int.lt_or_le (a + 1) b with hab | hab
  · unfold cntBetween
    apply countP_le_one D.nodup
    intro r1 g1 r2 g2 p1 p2
    simp only [decide_eq_true_eq] at p1 p2
    apply Classical.byContradiction
    intro hne
    have key : ∀ s1 s2 : PRect, s1 ∈ L → s2 ∈ L → s1.Covers (t - 1) → s2.Covers (t - 1) →
        kindOf s1 = K → kindOf s2 = K → a + 1 ≤ s1.x → s2.x < b → s1.x < s2.x → False := by
      intro s1 s2 f1 f2 d1 d2 k1 k2 x1 x2 hlt
      apply no_two_ending hP T D I f1 f2 d1 d2 (block_ends D hb f1 d1 (by omega) (by omega))
        (by rw [k1, k2]) hlt
      intro z hz1 hz2
      refine ⟨h1 z (by omega) (by omega), ?_⟩
      intro r hr hc hx1 hx2
      have hcut := (block_cut T D hb hab (Or.inl rfl)).1 r hr hc
      exact block_ends D hb hr hc (by omega) (by omega)
    have := D.disj r1 g1 r2 g2 (t - 1) p1.1 p2.1 hne
    have w1 := D.wpos r1 g1
    have w2 := D.wpos r2 g2
    rcases Int.lt_or_le r1.x r2.x with hl | hl
    · exact key r1 r2 g1 g2 p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 p2.2.2.2 hl
    · exact key r2 r1 g2 g1 p2.1 p1.1 p2.2.1 p1.2.1 p2.2.2.1 p1.2.2.2 (by omega)
  · have : b = a + 1 := by have := hb.2.2.1; omega
    subst this
    rw [cntBetween_empty]
    omega

/-- A block of line `t` whose cells lie in the region in row `t - 1` has at most
`27 + 2126 + 680` columns. -/
theorem block_width {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {a b : Int} (hb : IsBlock P L t a b)
    (h1 : ∀ z, a < z → z < b → region P (z, t - 1)) : b - a - 1 ≤ 2833 := by
  rcases Int.lt_or_le (a + 1) b with hab | hab
  · have w1 := wsum_block T D hb hab (Or.inl rfl) h1
    have ka := block_one hP T D I hb h1 .a
    have kb := block_one hP T D I hb h1 .b
    have kc := block_one hP T D I hb h1 .c
    unfold wsum at w1
    omega
  · omega

end Tiling.Sq3
