module

public import SquareTiling.FollowJoinA
import Lean.Elab.Tactic.Omega

/-!
# The balance on the join line of a step

Let `t` be the join line of a step `i ≥ 1` that creates stored bits, and let `ubX P i` be the left
end of its upper branch. In row `t - 1` the main interval ends at `ubX P i - 2126`, the bridge slot
`[ubX P i - 2126, ubX P i)` lies outside the region, and the upper branch is complete; in row `t`
the main interval reaches over the bridge slot and the upper branch.

* The square of row `t - 1` at the column `ubX P i` belongs to a stack of the upper branch
  that has no line on `t`: the only stack of the upper branch with a line on `t` is the bridge
  between two new stored bits, which stands right of the marker `0` of the first of them. So
  the square crosses `t` (`join_sep_ubX`), and the block of the join ends at `ubX P i`.
* The square of the marker `5` of the last stored bit of the old string crosses `t` and
  stands in the main interval (`join_last_marker`, `join_mainL`); so the block of the join
  begins right of it (`join_block`), and in row `t - 1` the block holds only squares of
  signals: by their ranks no stack of `B`'s, and by the position of a storage stack between the
  outer markers of its stored bit no storage stack, stands right of this marker in the main
  interval (`join_only_signals`).
* The block is a run that gains the `2126` columns of the bridge slot; by the lemma on widths,
  exactly one square `B` begins in it, and as many signals begin as end (`join_counts`). The
  new stack of `B`'s is the bridge before the first new stored bit, whose home is the first
  column of the bridge slot, and no other stack begins with a home in the block
  (`join_new_unique`, `joinOK_holds`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Arithmetic -/

theorem ar_top {B R t : Int} (h : (B + 20) * 2126 + 57402 * R ≤ t) :
    (B + 14) * 2126 + 57402 * R - 81 ≤ t := by
  omega

theorem ar_le_of_le_pred {a t : Int} (h : a ≤ t - 1) : a ≤ t := by
  omega

theorem ar_j1 {ML r MR0 U x : Int} (h1 : ML ≤ r) (h2 : r + 2126 ≤ MR0) (h3 : MR0 = U - 2126)
    (h4 : U - 2126 ≤ x) : ML ≤ x := by
  omega

theorem ar_j2 {MR1 U x : Int} {c : Nat} (h1 : MR1 = U + 15562 * c - 2126) (h2 : 1 ≤ c) (h3 : x < U) :
    x < MR1 := by
  omega

theorem ar_j3 {r MR0 U z b : Int} (h1 : r + 2126 ≤ MR0) (h2 : MR0 = U - 2126) (h3 : U - 2126 ≤ z)
    (h4 : z < b) : r + 2125 < b := by
  omega

theorem ar_j4 {ML r a x : Int} (h1 : ML ≤ r) (h2 : r + 2125 ≤ a) (h3 : a < x) : ML ≤ x ∧ r < x := by
  omega

theorem ar_w {x : Int} {w : Nat} (h : 27 ≤ w) : x < x + w := by
  omega

theorem ar_home {MR1 U X slot : Int} {c e : Nat} (h1 : MR1 = U + 15562 * c - 2126) (h2 : 1 ≤ c)
    (h3 : MR1 + 2099 ≤ X) (h4 : 0 ≤ slot) : U < X + 15562 * e + slot := by
  omega

theorem ar_cre {R R1 c : Nat} (h1 : R < R1) (h2 : R1 = R + c) : 1 ≤ c := by
  omega

theorem ar_parity {t e : Int} (h1 : e % 2 = 1) (h2 : t % 2 = 0) : e ≠ t := by
  omega

/-- The widths of a run that gains `2126` cells and loses no square `B` or `C`. -/
theorem widths_gain2126 (x y z u v w : Nat) (b p : Int)
    (h : ((27 * x + 2126 * y + 680 * z : Nat) : Int) + (b - p) =
      ((27 * u + 2126 * v + 680 * w : Nat) : Int))
    (hp : b = p + 2126) (hx : x ≤ 1) (hy : y = 0) (hz : z = 0) : u = x ∧ v = 1 ∧ w = 0 := by
  subst hp hy hz
  have := widths_one x 1 0 u v w (by omega) hx (by omega) (by omega)
  omega

/-! ## Rows and cells around a join line -/

/-- In the row above a join line and on it, a cell of an upper branch belongs to the upper
branch of the step of the join line, in the row above the line. -/
theorem upper_at_join {P : Plan} {i : Nat} {x y : Int} (h : upperBranch P (x, y))
    (hy : y = joinLine P i - 1 ∨ y = joinLine P i) :
    y = joinLine P i - 1 ∧ ubX P i ≤ x ∧ x < ubX P i + 15562 * creAt P i - 2126 := by
  obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := h
  obtain ⟨f1, f2, -, -, f5⟩ := upper_facts (x := x) (y := y) hi' he hq h6 hx1 hx2 hy1 hy2
  have hy2' : y < joinLine P i' := hy2
  clear hx1 hx2 hy1 hy2 h6
  have hii : i' = i := by
    rcases Nat.lt_trichotomy i' i with hlt | heq | hgt
    · have := joinLine_lt P hlt
      clear f1 f2 f5
      omega
    · exact heq
    · have hb := base_lt P hgt
      have hR := Rb_mono P (Nat.le_of_lt hgt)
      rw [upperTop_zero] at f5
      unfold joinLine at hy
      clear f1 f2 hy2'
      omega
  subst hii
  refine ⟨?_, f1, f2⟩
  clear f1 f2 f5
  omega

/-- The rows around the join line of a step `i ≥ 1`. -/
theorem join_rows {P : Plan} (hP : Valid P) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    {t : Int} (ht : joinLine P i = t) :
    mainR P (t - 1) = ubX P i - 2126 ∧ mainR P t = ubX P i + 15562 * creAt P i - 2126 ∧
      joinLine P 0 ≤ t - 1 ∧ t < splitLine P (P.length - 1) := by
  have e1 : joinLine P i - 1 ≤ t - 1 := by omega
  have e2 : t - 1 ≤ joinLine P i := by omega
  have e3 : joinLine P i - 1 ≤ t := by omega
  have e4 : t ≤ joinLine P i := by omega
  obtain ⟨j0, jl⟩ := join_lines hP hi1 hi ht
  have hR0 : Rrow P (t - 1) = Rb P i := join_Rrow hi ht
  have hR1 : Rrow P t = Rb P (i + 1) := Rrow_join P hi (Int.le_of_eq ht) (fun _ => by
      rw [← ht]
      exact joinLine_lt P (Nat.lt_succ_self i))
  have hO0 : nOut P (t - 1) = nMinus P i := nOut_join P i e1 e2
  have hO1 : nOut P t = nMinus P i := nOut_join P i e3 e4
  refine ⟨?_, ?_, j0, jl⟩
  · unfold mainR ubX
    rw [hR0, hO0]
  · unfold mainR ubX
    rw [hR1, hO1, xi_succ_eq]

/-- The columns of the bridge slot of a join lie outside the region in the row above the join
line. -/
theorem join_hole {P : Plan} (hP : Valid P) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    {t : Int} (ht : joinLine P i = t) {x : Int} (hx1 : ubX P i - 2126 ≤ x) (hx2 : x < ubX P i) :
    ¬ region P (x, t - 1) := by
  obtain ⟨hR, -, j0, jl⟩ := join_rows hP hi1 hi ht
  have hm := mainL_lt_mainR hP j0 (by omega)
  intro h
  rcases zone h with ⟨_, h1⟩ | ⟨_, _, h2⟩ | ⟨hu, _⟩
  · omega
  · omega
  · have := upper_at_join hu (Or.inl (by rw [ht]))
    omega

/-- The bridge before the first stored bit that a step `i ≥ 1` creates begins on the join line
of the step, with its home at the first column of the bridge slot. -/
theorem join_bridge {P : Plan} (hP : Valid P) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    (hcre : Rb P i < Rb P (i + 1)) :
    1 ≤ Rb P i ∧ (Stk.b (7 * (Rb P i - 1) + 6)).Valid P ∧
      first P (.b (7 * (Rb P i - 1) + 6)) = joinLine P i ∧
      home P (.b (7 * (Rb P i - 1) + 6)) = ubX P i - 2126 := by
  have h1 : 1 ≤ Rb P i := by
    have := Rb_mono P hi1
    rw [hP.Rb_one] at this
    exact this
  have hRn : Rb P i < nBits P := by
    have := Rb_mono P (show i + 1 ≤ P.length by omega)
    unfold nBits
    omega
  have hcr : creator P (Rb P i) = i := creator_eq P hi (Nat.le_refl _) hcre
  have hcr' : creator P (Rb P i - 1) ≠ i := by
    intro h
    have := creator_spec P (j := Rb P i - 1) (by omega)
    rw [h] at this
    omega
  refine ⟨h1, show 7 * (Rb P i - 1) + 6 + 1 < 7 * nBits P by omega, ?_, ?_⟩
  · show firstB P (7 * (Rb P i - 1) + 6) = joinLine P i
    unfold firstB
    rw [show (7 * (Rb P i - 1) + 6) / 7 = Rb P i - 1 by omega,
      show (7 * (Rb P i - 1) + 6) % 7 = 6 by omega, show Rb P i - 1 + 1 = Rb P i by omega,
      hcr, ite_eq_left ⟨rfl, fun h => hcr' h.symm⟩]
  · simp only [home, upBit]
    rw [show (7 * (Rb P i - 1) + 6) / 7 = Rb P i - 1 by omega,
      show (7 * (Rb P i - 1) + 6) % 7 = 6 by omega, ite_eq_left rfl,
      show Rb P i - 1 + 1 = Rb P i by omega, hcr]
    unfold ubX xi
    simp only [slotOff]
    push_cast
    omega

/-- On the join line `t` of a step `i ≥ 1`, the home of a stack of a slot of an upper branch
that begins on `t` lies right of `ubX P i`. -/
theorem join_uslot_home {P : Plan} (hP : Valid P) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    (hcre : Rb P i < Rb P (i + 1)) {t : Int} (ht : joinLine P i = t) {i'' e q : Nat}
    (hs : USlot P i'' e q) (ht' : upperTop P i'' e q = t) :
    ubX P i < home P (slotStk (Rb P i'' + e) q) := by
  have hc1 := ar_cre hcre (Rb_succ P i)
  have hh := home_uslot hs
  obtain ⟨hi'', he, hq, h6⟩ := hs
  have htop := upperTop_ge P i'' e q hq
  have hlt := upperTop_lt_join (P := P) (i := i'') (e := e) (q := q) ⟨hi'', he, hq, h6⟩
  rw [upperTop_zero, ht'] at htop
  rw [ht'] at hlt
  obtain ⟨-, hr⟩ := upper_rows' hi'' (y := t) (ar_top htop) hlt
  obtain ⟨-, hR1, -, -⟩ := join_rows hP hi1 hi ht
  rw [hh, xi_add]
  unfold ubX at hr
  exact ar_home hR1 hc1 hr (slot_bounds q hq).1

/-- On the join line `t` of a step `i ≥ 1`, the only stack that begins on `t` with its home
left of `ubX P i` is the bridge before the first new stored bit. -/
theorem join_new_unique {P : Plan} (hP : Valid P) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    (hcre : Rb P i < Rb P (i + 1)) {t : Int} (ht : joinLine P i = t) {S : Stk} (hS : S.Valid P)
    (hf : first P S = t) (h2 : home P S < ubX P i) : S = .b (7 * (Rb P i - 1) + 6) := by
  rcases first_cases hS hf with ⟨k, rfl, _, hk⟩ | ⟨i'', e, q, hs, rfl, ht'⟩ |
      ⟨i', _, _, _, rfl, hj⟩
  · exact absurd hk (ar_parity (entry_exit_odd (sigAt P k)).1
      (by rw [← ht]; exact (join_split_even P i).1))
  · exact absurd (Int.lt_trans h2 (join_uslot_home hP hi1 hi hcre ht hs ht')) (Int.lt_irrefl _)
  · have : i' = i := by
      rcases Nat.lt_trichotomy i' i with h | h | h
      · exact absurd (hj.trans ht.symm) (Int.ne_of_lt (joinLine_lt P h))
      · exact h
      · exact absurd (hj.trans ht.symm) (Int.ne_of_gt (joinLine_lt P h))
    rw [this]

/-- In the row above the join line of a step `i ≥ 1`, every square right of the square of
the marker `5` of the stored bit `Rb P i - 1` and left of the bridge slot belongs to a
signal. -/
theorem join_only_signals {P : Plan} (hP : Valid P) {L : List PRect} (D : RowDisj L) {t : Int}
    (I : Inv P L (t - 1)) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    (ht : joinLine P i = t) {r5 : PRect} (hr5 : r5 ∈ L) (hc5 : r5.Covers (t - 1))
    (hl5 : labOf P L r5 = .b (7 * (Rb P i - 1) + 5)) {r : PRect} (hr : r ∈ L)
    (hc : r.Covers (t - 1)) (h1 : r5.x < r.x) (h2 : r.x < ubX P i - 2126)
    (hm5 : mainL P (t - 1) ≤ r5.x) : kindOf r = .a := by
  obtain ⟨hR0, -, -, -⟩ := join_rows hP hi1 hi ht
  have hRr : Rrow P (t - 1) = Rb P i := Rrow_before P hi (fun k hk => by
      subst hk
      have := joinLine_lt P (show k < k + 1 by omega)
      omega) (by omega)
  have hmain := lab_main hP I hr hc (by omega) (by omega)
  have hk := (I.row.rank r hr hc).kind
  have hk5 : kindOf r5 = .b := by
    have := (I.row.rank r5 hr5 hc5).kind
    rw [hl5] at this
    exact this.symm
  cases hS : labOf P L r with
  | a k =>
    rw [hS] at hk
    exact hk.symm
  | b n =>
    exfalso
    rw [hS] at hk hmain
    have hkb : kindOf r = .b := hk.symm
    have hmn : n / 7 + (if n % 7 = 6 then 1 else 0) < Rb P i := by
      have := hmain.2
      rw [hRr] at this
      exact this
    have hn : n ≤ 7 * (Rb P i - 1) + 5 := by
      revert hmn
      split <;> intro hmn <;> omega
    rcases Nat.lt_or_ge n (7 * (Rb P i - 1) + 5) with hlt | hge
    · have := (RankOK.lt_iff D hr hr5 hc hc5 (by rw [hkb, hk5]) (I.row.rank r hr hc)
        (I.row.rank r5 hr5 hc5)).mpr (by rw [hS, hl5]; exact hlt)
      omega
    · have : r = r5 := RankOK.eq_of_lab D hr hr5 hc hc5 (I.row.rank r hr hc)
        (I.row.rank r5 hr5 hc5) (by rw [hS, hl5, show n = 7 * (Rb P i - 1) + 5 by omega])
      subst this
      omega
  | c j =>
    exfalso
    rw [hS] at hmain
    have hj : j < Rb P i := by
      have := hmain.2
      rw [hRr] at this
      exact this
    have hp := join_present hP hi hRr (m := 7 * j + 5) (by have := hmain.1; omega) (by omega)
    obtain ⟨r', hr', hc', hk', hl'⟩ := I.row.ex D (mem_expK.mpr ⟨rfl, hp⟩)
    have hb := (I.betw r hr r' hr' hc hc' j 5 hS hl' (by omega)).2 rfl
    have hle : r'.x ≤ r5.x := by
      rcases Nat.lt_or_ge j (Rb P i - 1) with hlt | hge
      · have := (RankOK.lt_iff D hr' hr5 hc' hc5 (by rw [hk', hk5]; rfl) (I.row.rank r' hr' hc')
          (I.row.rank r5 hr5 hc5)).mpr
          (by rw [hl', hl5]; show 7 * j + 5 < 7 * (Rb P i - 1) + 5; omega)
        omega
      · have : r' = r5 := RankOK.eq_of_lab D hr' hr5 hc' hc5 (I.row.rank r' hr' hc')
          (I.row.rank r5 hr5 hc5) (by rw [hl', hl5, show j = Rb P i - 1 by omega])
        subst this
        omega
    omega

/-! ## The block of a join -/

/-- On the join line `t` of a step, the left end of the main interval of row `t` lies left of
the square of the marker `5` of the last stored bit of the old string. -/
theorem join_mainL {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi : i < P.length)
    (ht : joinLine P i = t) {r5 : PRect} (hr5 : r5 ∈ L) (hc5 : r5.Covers (t - 1))
    (hl5 : labOf P L r5 = .b (7 * (Rb P i - 1) + 5)) (hm5 : mainL P (t - 1) ≤ r5.x) :
    mainL P t ≤ r5.x := by
  rcases mainL_cases P t with h | ⟨k, -, hk, -, -⟩ | ⟨i', hi', hs, hL0, hL1, hI1, hI0⟩
  · rw [h]
    exact hm5
  · exact absurd hk (ar_parity (entry_exit_odd (sigAt P k)).1
      (by rw [← ht]; exact (join_split_even P i).1))
  · have hfar := join_far hP T D I hi hi' ht hs hr5 hc5 hl5
    have hrem := remAt_le P i'
    have e2 : mainL P t = mainL P (t - 1) + 15562 * remAt P i' := by
      unfold mainL
      rw [hL1, hI1, hL0, hI0, xi_succ_eq']
    rw [e2]
    clear hL0 hL1 hI1 hI0 e2 hm5
    generalize mainL P (t - 1) = M at hfar ⊢
    omega

/-- In the row above the join line of a step that creates stored bits, the marker `0` of the
first new stored bit stands in the upper branch. -/
theorem join_first_marker {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length)
    (hcre : Rb P i < Rb P (i + 1)) {t : Int} (ht : joinLine P i = t) :
    IsUpper P (t - 1) (.b (7 * Rb P i)) := by
  have hc1 := ar_cre hcre (Rb_succ P i)
  have hs : USlot P i 0 0 := ⟨hi, hc1, by decide, fun h => by omega⟩
  obtain ⟨hv, hf⟩ := first_uslot hs
  have hlt := upperTop_lt_join hs
  have hcr : creator P (Rb P i) = i := creator_eq P hi (Nat.le_refl _) hcre
  have hup : upBit (.b (7 * Rb P i)) = Rb P i := by
    simp only [upBit]
    rw [show 7 * Rb P i / 7 = Rb P i by omega, show 7 * Rb P i % 7 = 0 by omega]
    rfl
  have hv' : (Stk.b (7 * Rb P i)).Valid P := hv
  have hf' : first P (.b (7 * Rb P i)) = upperTop P i 0 0 := hf
  have hl := join_lt_last_b hP hv'
  rw [hup, hcr, ht] at hl
  refine ⟨by simp [Stk.kind], ⟨hv', ?_, ?_⟩, ?_⟩
  · rw [hf']; omega
  · omega
  · rw [hup, hcr]; omega

/-- On the join line of a step `i ≥ 1`, the square of row `t - 1` at the first column of the
upper branch crosses `t`, so that column is a separator. -/
theorem join_sep_ubX {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    (hcre : Rb P i < Rb P (i + 1)) (ht : joinLine P i = t) : Sep P L t (ubX P i) := by
  have hc1 := ar_cre hcre (Rb_succ P i)
  have hub := upper_full hi (z := ubX P i) (Int.le_refl _) (by omega)
  rw [ht] at hub
  obtain ⟨rU, hrU, ⟨hxU1, hxU2⟩, hcU⟩ := T.rect_of_mem (S := region P)
    (Or.inr (Or.inl hub) : region P (ubX P i, t - 1))
  have hwU := T.width_pos hrU
  have hxU : rU.x = ubX P i := by
    apply Classical.byContradiction
    intro hne
    exact join_hole hP hi1 hi ht (x := ubX P i - 1) (by omega) (by omega)
      (T.cell_mem hrU (by omega) (by omega) hcU)
  have hup : IsUpper P (t - 1) (labOf P L rU) := by
    apply lab_upper hP I hrU hcU
    rw [hxU]
    exact hub
  have hcr : rU.Covers t := by
    apply cross_of_not_line T I hrU hcU
    intro h
    -- a stack with a line on `t` is the bridge between two new stored bits, which stands
    -- right of the marker `0` of the first of them
    have hS := upper_no_join_line ht hup h
    have hup0 := join_first_marker hP hi hcre ht
    obtain ⟨r0, hr0, hc0, hk0, hl0⟩ := I.row.ex D (mem_expK.mpr ⟨rfl, hup0.2.1⟩)
    have hloc := (I.loc r0 hr0 hc0).2.1 (by rw [hl0]; exact hup0)
    have hkU : kindOf rU = .b := by rw [← (I.row.rank rU hrU hcU).kind, hS]; rfl
    have hlt : r0.x < rU.x :=
      (RankOK.lt_iff D hr0 hrU hc0 hcU (by rw [hk0, hkU]; rfl) (I.row.rank r0 hr0 hc0)
        (I.row.rank rU hrU hcU)).mpr (by rw [hl0, hS]; show 7 * Rb P i < 7 * Rb P i + 6; omega)
    have hw0 := (T.kind_b hr0 hk0).1
    have hdis := D.disj r0 hr0 rU hrU (t - 1) hc0 hcU (fun h => by subst h; omega)
    obtain ⟨hR0, -, -, -⟩ := join_rows hP hi1 hi ht
    omega
  exact Or.inl ⟨rU, hrU, hcU, hcr, by omega, by omega⟩

/-- **The block of a join.** A block of the join line of a step `i ≥ 1` that contains a column
of the bridge slot ends at `ubX P i` and begins right of the square of the marker `5` of the
last stored bit of the old string. -/
theorem join_block {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    (hcre : Rb P i < Rb P (i + 1)) (ht : joinLine P i = t) {a b z : Int}
    (hb : IsBlock P L t a b) (haz : a < z) (hzb : z < b) (hz1 : ubX P i - 2126 ≤ z)
    (hz2 : z < ubX P i) :
    b = ubX P i ∧ a < ubX P i - 2126 ∧ ∃ r5 ∈ L, r5.Covers (t - 1) ∧
      labOf P L r5 = .b (7 * (Rb P i - 1) + 5) ∧ mainL P (t - 1) ≤ r5.x ∧ mainL P t ≤ r5.x ∧
      r5.x + 2125 ≤ a := by
  obtain ⟨hR0, hR1, j0, jl⟩ := join_rows hP hi1 hi ht
  obtain ⟨r5, hr5, hc5, hx5, hl5, hw5, hm5, hM5⟩ := join_last_marker hP T D I hi1 hi ht
  have hL := join_mainL hP T D I hi ht hr5 hc5 hl5 hm5
  have hU := join_sep_ubX hP T D I hi1 hi hcre ht
  have hc1 := ar_cre hcre (Rb_succ P i)
  have hnsep : ∀ x, ubX P i - 2126 ≤ x → x < ubX P i → ¬ Sep P L t x := by
    intro x h1 h2 hs
    rcases hs with ⟨c, hc, c1, _, c3, c4⟩ | ⟨_, n2⟩
    · exact join_hole hP hi1 hi ht h1 h2 (T.cell_mem hc c3 c4 c1)
    · exact n2 (region_of_main (ar_le_of_le_pred j0) jl (ar_j1 hL hM5 hR0 h1) (ar_j2 hR1 hc1 h2))
  have haU' : a < ubX P i := Int.lt_trans haz hz2
  have hbU : b = ubX P i := by
    rcases Int.lt_trichotomy b (ubX P i) with h | h | h
    · exact absurd hb.2.1 (hnsep b (Int.le_trans hz1 (Int.le_of_lt hzb)) h)
    · exact h
    · exact absurd hU (hb.2.2.2 _ haU' h)
  subst hbU
  have ha5 : r5.x + 2125 ≤ a := by
    apply Classical.byContradiction
    intro h
    exact hb.2.2.2 (r5.x + 2125) (Int.not_le.mp h) (ar_j3 hM5 hR0 hz1 hzb)
      (Or.inl ⟨r5, hr5, hc5, hx5, Int.le_add_of_nonneg_right (by decide),
        by rw [hw5]; exact Int.add_lt_add_left (by decide) _⟩)
  have haU : a < ubX P i - 2126 := by
    apply Classical.byContradiction
    intro h
    exact hnsep a (Int.not_lt.mp h) haU' hb.1
  exact ⟨rfl, haU, r5, hr5, hc5, hl5, hm5, hL, ha5⟩

/-- **The counts of a join block.** In row `t - 1` the block of a join holds only squares of
signals; exactly one square `B` and no square `C` begins in it, and as many squares `A`
begin as end. -/
theorem join_counts {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    (hcre : Rb P i < Rb P (i + 1)) (ht : joinLine P i = t) {a : Int}
    (hb : IsBlock P L t a (ubX P i)) (haU : a < ubX P i - 2126) {r5 : PRect} (hr5 : r5 ∈ L)
    (hc5 : r5.Covers (t - 1)) (hl5 : labOf P L r5 = .b (7 * (Rb P i - 1) + 5))
    (hm5 : mainL P (t - 1) ≤ r5.x) (hL : mainL P t ≤ r5.x) (ha5 : r5.x + 2125 ≤ a) :
    cntBetween L t .a (a + 1) (ubX P i) = cntBetween L (t - 1) .a (a + 1) (ubX P i) ∧
      cntBetween L t .b (a + 1) (ubX P i) = 1 ∧ cntBetween L t .c (a + 1) (ubX P i) = 0 ∧
      (∀ r ∈ L, r.Covers (t - 1) → a + 1 ≤ r.x → r.x < ubX P i → kindOf r = .a) := by
  obtain ⟨hR0, hR1, j0, jl⟩ := join_rows hP hi1 hi ht
  have hc1 := ar_cre hcre (Rb_succ P i)
  have jl' : t - 1 < splitLine P (P.length - 1) :=
    Int.lt_trans (Int.sub_one_lt_of_le (Int.le_refl t)) jl
  have hcell1 : ∀ x, a < x → x < ubX P i → (region P (x, t - 1) ↔ x < ubX P i - 2126) := by
    intro x h1 h2
    constructor
    · intro h
      apply Classical.byContradiction
      intro h'
      exact join_hole hP hi1 hi ht (Int.not_lt.mp h') h2 h
    · intro h
      exact region_of_main j0 jl' (ar_j4 hm5 ha5 h1).1 (by rw [hR0]; exact h)
  have hcell2 : ∀ x, a < x → x < ubX P i → region P (x, t) := fun x h1 h2 =>
    region_of_main (ar_le_of_le_pred j0) jl (ar_j4 hL ha5 h1).1 (ar_j2 hR1 hc1 h2)
  have honlyA : ∀ r ∈ L, r.Covers (t - 1) → a + 1 ≤ r.x → r.x < ubX P i → kindOf r = .a := by
    intro r hr hc h1 h2
    have hreg := T.cell_mem hr (Int.le_refl _) (ar_w (T.width_pos hr)) hc
    have h1' : a < r.x := Int.lt_iff_add_one_le.mpr h1
    exact join_only_signals hP D I hi1 hi ht hr5 hc5 hl5 hr hc (ar_j4 hm5 ha5 h1').2
      ((hcell1 r.x h1' h2).mp hreg) hm5
  have hzero : ∀ K, K ≠ .a → cntBetween L (t - 1) K (a + 1) (ubX P i) = 0 := by
    intro K hK
    unfold cntBetween
    rw [List.countP_eq_zero]
    intro r hr h
    simp only [decide_eq_true_eq] at h
    exact hK (h.2.1.symm.trans (honlyA r hr h.1 h.2.2.1 h.2.2.2))
  obtain ⟨hone, hwid⟩ := run_block_in' hP T D I hb (p := ubX P i - 2126)
    ⟨Int.lt_iff_add_one_le.mp haU, Int.le_of_lt (Int.sub_lt_self _ (by decide))⟩ hcell1 hcell2
  unfold wsum at hwid
  have hw := widths_gain2126 _ _ _ _ _ _ _ _ hwid (Int.sub_add_cancel _ _).symm (hone .a)
    (hzero .b (by decide)) (hzero .c (by decide))
  exact ⟨hw.1, hw.2.1, hw.2.2, honlyA⟩

/-- A square of row `t - 1` that ends on `t` and begins in the columns of a block from its
first column on begins right of that column. -/
theorem block_x_gt {P : Plan} {L : List PRect} (T : Tiles (region P) L) {t a b : Int}
    (hb : IsBlock P L t a b) {r : PRect} (hr : r ∈ L) (hc : r.Covers (t - 1))
    (he : r.y + r.h = t) (hx : a ≤ r.x) : a + 1 ≤ r.x := by
  have hxa : r.x ≠ a := fun h => block_left T hb (Or.inl rfl) hr hc h
    (fun h' => by unfold PRect.Covers at h'; omega)
  omega

/-- **The condition on joins holds** for every valid plan, every tiling of its region and
every line. -/
theorem joinOK_holds (P : Plan) (L : List PRect) (t : Int) (hP : Valid P)
    (T : Tiles (region P) L) : JoinOK P L t := by
  intro D I _ i hi1 hi hcre ht a b z hb haz hzb hz1 hz2
  obtain ⟨hbU, haU, r5, hr5, hc5, hl5, hm5, hL, ha5⟩ :=
    join_block hP T D I hi1 hi hcre ht hb haz hzb hz1 hz2
  subst hbU
  -- the new stack
  obtain ⟨-, hv0, hf0, hh0⟩ := join_bridge hP hi1 hi hcre
  rw [ht] at hf0
  have hN := fun K => cN_single (home := home P) (a := a) (b := ubX P i) hv0 hf0
    (by rw [hh0]; exact Int.le_of_lt haU) (by rw [hh0]; exact Int.sub_lt_self _ (by decide))
    (fun S hS hf _ h2 => join_new_unique hP hi1 hi hcre ht hS hf h2) K
  -- the squares of the block
  obtain ⟨hca, hcb, hcc, honlyA⟩ :=
    join_counts hP T D I hi1 hi hcre ht hb haU hr5 hc5 hl5 hm5 hL ha5
  have hev : t % 2 = 0 := by rw [← ht]; exact (join_split_even P i).1
  have hEa : cE P L t .a a (ubX P i) = cntBetween L (t - 1) .a (a + 1) (ubX P i) := by
    rw [← cEnd_block T D hb .a]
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
      exact last_ne_even hP hv (by rw [hk, c3]; decide) hev
  have hE0 : ∀ K, K ≠ .a → cE P L t K a (ubX P i) = 0 := by
    intro K hK
    unfold cE
    rw [List.countP_eq_zero]
    intro r hr h
    simp only [decide_eq_true_eq] at h
    obtain ⟨c1, c2, c3, -, c5, c6⟩ := h
    exact hK (c3.symm.trans (honlyA r hr c1 (block_x_gt T hb hr c1 c2 c5) c6))
  intro K
  rw [cB_block T D hb K, hN K]
  cases K with
  | a =>
    rw [hEa, ite_eq_right (show (Stk.b (7 * (Rb P i - 1) + 6)).kind ≠ Kd.a by simp [Stk.kind]),
      Nat.add_zero]
    exact hca
  | b =>
    rw [hE0 .b (by decide), ite_eq_left (show (Stk.b (7 * (Rb P i - 1) + 6)).kind = Kd.b from rfl),
      Nat.zero_add]
    exact hcb
  | c =>
    rw [hE0 .c (by decide),
      ite_eq_right (show (Stk.b (7 * (Rb P i - 1) + 6)).kind ≠ Kd.c by simp [Stk.kind])]
    exact hcc

end Tiling.Sq3
