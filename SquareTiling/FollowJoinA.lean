module

public import SquareTiling.FollowJS
import Lean.Elab.Tactic.Omega

/-!
# Tools for the lines of joins and splits

* A join line of one step and the split line of another step can coincide, but then the join
  belongs to an earlier step and its string reaches at least `36` stored bits beyond the stored
  bits that remain after the split (`join_split_far`).
* In a row with correct labels, the squares of consecutive stacks of `B`'s stand at least
  `2126` columns apart (`chain_b`).
* On the join line of a step, the square of the marker `5` of the last stored bit of the old
  string crosses the line, stands in the main interval, and, if a split happens on the same
  line, stands at least `53150` columns right of the left end of the main interval (`join_r5`).
  This separates the two ends of the main part on such a line.
* The only stack of an upper branch with a line on the join line of its step is the bridge
  between the two stored bits that the step creates (`upper_no_join_line`), and no signal and
  no storage stack ends on an even line (`last_ne_even`).
* A block whose cells lie in the region in row `t`, and in row `t - 1` exactly left of some
  column, is a run that gains cells on the right (`run_block_in'`).

Small arithmetic steps are stated as separate lemmas about variables (`ar_…`), so that `omega`
never works in a context with the large terms of the construction, whose kernel checks are
slow.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Joins and splits on a common line -/

/-- **A join line and a split line coincide only far apart**: the join belongs to an earlier
step, and its string reaches at least `36` stored bits beyond the stored bits that remain
after the split. -/
theorem join_split_far {P : Plan} (hP : Valid P) {i i' : Nat} (hi : i < P.length)
    (h : joinLine P i' = splitLine P i) : i' < i ∧ Lb P (i + 1) + 36 ≤ Rb P i' := by
  have hfit := hP.fits i hi
  unfold joinLine splitLine at h
  rcases Nat.lt_or_ge i' i with hlt | hge
  · have hb := base_lt P hlt
    exact ⟨hlt, by omega⟩
  · exfalso
    have hR := Rb_mono P hge
    rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · subst heq
      omega
    · have hb := base_lt P hgt
      omega

/-! ## Chains of stacks of `B`'s -/

/-- **Chains of stacks of `B`'s.** In a row with correct labels, if the stacks of `B`'s from
`b n` to `b (n + k)` are all present, the square of `b (n + k)` stands at least `2126 k`
columns right of the square of `b n`. -/
theorem chain_b {S : Cell → Prop} {P : Plan} {L : List PRect} (T : Tiles S L) (D : RowDisj L)
    {y : Int} (R : RowOK P L y) {n : Nat} {r1 : PRect} (hr1 : r1 ∈ L) (hc1 : r1.Covers y)
    (hl1 : labOf P L r1 = .b n) :
    ∀ k : Nat, (∀ m, n ≤ m → m ≤ n + k → Present P (.b m) y) →
      ∀ r2 ∈ L, r2.Covers y → labOf P L r2 = .b (n + k) → r1.x + 2126 * k ≤ r2.x := by
  intro k
  induction k with
  | zero =>
    intro _ r2 hr2 hc2 hl2
    have : r2 = r1 := RankOK.eq_of_lab D hr2 hr1 hc2 hc1 (R.rank r2 hr2 hc2) (R.rank r1 hr1 hc1)
      (by rw [hl2, hl1]; rfl)
    subst this
    omega
  | succ k ih =>
    intro hp r2 hr2 hc2 hl2
    have hm : Stk.b (n + k) ∈ expK P y .b :=
      mem_expK.mpr ⟨rfl, hp (n + k) (by omega) (by omega)⟩
    obtain ⟨r', hr', hc', hk', hl'⟩ := R.ex D hm
    have h1 := ih (fun m h1 h2 => hp m h1 (by omega)) r' hr' hc' hl'
    have hk2 : kindOf r2 = .b := by
      have := (R.rank r2 hr2 hc2).kind
      rw [hl2] at this
      exact this.symm
    have hlt : r'.x < r2.x := by
      rw [RankOK.lt_iff D hr' hr2 hc' hc2 (by rw [hk', hk2]) (R.rank r' hr' hc')
        (R.rank r2 hr2 hc2), hl', hl2]
      show n + k < n + (k + 1)
      omega
    have hw' := (T.kind_b hr' hk').1
    have hne : r' ≠ r2 := fun h => by subst h; omega
    have := D.disj r' hr' r2 hr2 y hc' hc2 hne
    have := D.wpos r2 hr2
    omega

/-! ## Lines on which a stack cannot end -/

/-- No signal and no storage stack ends on an even line, such as a join line or a split line. -/
theorem last_ne_even {P : Plan} (hP : Valid P) {S : Stk} (hS : S.Valid P) (hk : S.kind ≠ .b)
    {t : Int} (ht : t % 2 = 0) : last P S ≠ t := by
  cases S with
  | b n => exact absurd rfl hk
  | a k =>
    have := (entry_exit_odd (sigAt P k)).2
    show (sigAt P k).exit ≠ t
    omega
  | c j =>
    rw [last_storage P hP hS]
    omega

/-- **A stack of an upper branch with a line on the join line of its step is the bridge
between the two stored bits that the step creates.** Every bridge ends on lines congruent to
the join lines modulo `2126`. -/
theorem upper_no_join_line {P : Plan} {i : Nat} {t : Int} (ht : joinLine P i = t) {S : Stk}
    (hS : IsUpper P (t - 1) S) (hl : (t - phase P S) % (S.kind.height : Int) = 0) :
    S = .b (7 * Rb P i + 6) := by
  have hev := (join_split_even P i).1
  cases S with
  | a k => exact absurd rfl hS.1
  | c j =>
    exfalso
    have hph : phase P (.c j) = 57402 * (j : Int) + 18387 + 340 * (cls P j : Int) := rfl
    simp only [Stk.kind, Kd.height] at hl
    rw [hph] at hl
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hl
    clear hl
    omega
  | b n =>
    obtain ⟨c1, c2, -, c4, c5⟩ := isUpper_b hS
    have hcs := creator_spec P c1
    have hdq := dq_bounds (n % 7)
    have hci : creator P (n / 7) = i := by
      rcases Nat.lt_trichotomy (creator P (n / 7)) i with hlt | heq | hgt
      · have := joinLine_lt P hlt
        omega
      · exact heq
      · have hb := base_lt P hgt
        have hR := Rb_mono P (Nat.le_of_lt hgt)
        unfold joinLine at ht
        omega
    rw [hci] at hcs
    have hR1 := Rb_succ P i
    have hc2 := creAt_le P i
    have hph : phase P (.b n) = 57402 * ((n / 7 : Nat) : Int) + dq (n % 7) := rfl
    simp only [Stk.kind, Kd.height] at hl
    rw [hph] at hl
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hl
    clear hl
    have hv := dq_values (n % 7) (by omega)
    have hΔ : n / 7 = Rb P i ∨ n / 7 = Rb P i + 1 := by omega
    unfold joinLine at ht
    have h6 : n % 7 = 6 := by
      have hq : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨
          n % 7 = 6 := by omega
      rcases hΔ with hΔ | hΔ <;> rw [hΔ] at hk <;>
        rcases hq with h | h | h | h | h | h | h <;> rw [h] at hk <;> simp only [dq] at hk <;>
        omega
    have hc' : creator P (n / 7 + 1) = i := by
      apply Classical.byContradiction
      intro hne
      exact c2 ⟨h6, by rw [hci]; exact hne⟩
    have hv' : n + 1 < 7 * nBits P := hS.2.1.1
    have hcs' := creator_spec P (j := n / 7 + 1) (by omega)
    rw [hc'] at hcs'
    have hn : n = 7 * Rb P i + 6 := by omega
    rw [hn]

/-! ## The last marker of the old string on a join line -/

theorem ar_last5 {L R : Nat} (h : L < R) :
    7 * L ≤ 7 * (R - 1) + 5 ∧ 7 * (R - 1) + 5 + 2 ≤ 7 * R := by
  omega

theorem ar_far1 {L L1 R : Nat} (h1 : L ≤ L1) (h2 : L1 + 36 ≤ R) :
    7 * L ≤ 7 * (R - 4) + 1 ∧ 7 * (R - 4) + 1 + 25 = 7 * (R - 1) + 5 := by
  omega

theorem ar_chain {m R : Nat} (h1 : 7 * (R - 4) + 1 ≤ m) (h2 : m ≤ 7 * (R - 4) + 1 + 25)
    (h3 : 4 ≤ R) : m + 2 ≤ 7 * R := by
  omega

theorem ar_valid {m R N : Nat} (h1 : m + 2 ≤ 7 * R) (h2 : R ≤ N) : m + 1 < 7 * N := by
  omega

theorem ar_far2 {M x1 x5 : Int} (h1 : M ≤ x1) (h2 : x1 + 2126 * 25 ≤ x5) : M + 53150 ≤ x5 := by
  omega

/-- A stack of `B`'s whose stored bits lie in the main part of row `y` stands in the main
part. -/
theorem isMain_b_of {P : Plan} {y : Int} {m : Nat} (h1 : 7 * Lrow P y ≤ m)
    (h2 : m + 2 ≤ 7 * Rrow P y) : IsMain P y (.b m) := by
  show Lrow P y ≤ m / 7 ∧ m / 7 + (if m % 7 = 6 then 1 else 0) < Rrow P y
  refine ⟨by omega, ?_⟩
  split <;> omega

/-- The stacks of `B`'s of the stored bits from `j0` to `Rb P i - 1` and the bridges between
them are present in the row above the join line of step `i`, if `j0` is at least the first
stored bit of the main part there. -/
theorem join_present {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {y : Int}
    (hR : Rrow P y = Rb P i) {m : Nat} (h1 : 7 * Lrow P y ≤ m) (h2 : m + 2 ≤ 7 * Rb P i) :
    Present P (.b m) y :=
  isMain_present hP (S := .b m) (ar_valid h2 (Rb_mono P (Nat.le_of_lt hi)))
    (isMain_b_of h1 (by rw [hR]; exact h2))

/-- A square of row `t - 1` whose stack has no line on `t` crosses `t`. -/
theorem cross_of_not_line {P : Plan} {L : List PRect} {t : Int} (T : Tiles (region P) L)
    (I : Inv P L (t - 1)) {r : PRect} (hr : r ∈ L) (hc : r.Covers (t - 1))
    (hn : (t - phase P (labOf P L r)) % ((labOf P L r).kind.height : Int) ≠ 0) :
    r.Covers t := by
  have h1 := hc.1
  have h2 := hc.2
  refine ⟨by omega, ?_⟩
  apply Classical.byContradiction
  intro h
  exact hn (line_end T I hr hc (by clear hn; omega))

/-- The stored bits of the main part of the row above the join line of step `i` end before
`Rb P i`. -/
theorem join_Rrow {P : Plan} {i : Nat} (hi : i < P.length) {t : Int} (ht : joinLine P i = t) :
    Rrow P (t - 1) = Rb P i :=
  Rrow_before P hi (fun k hk => by
    subst hk
    rw [← ht]
    exact Int.le_sub_one_of_lt (joinLine_lt P (show k < k + 1 by omega)))
    (by rw [← ht]; exact Int.sub_one_lt_of_le (Int.le_refl _))

/-- The row above the join line of a step `i ≥ 1` and the join line itself lie in the rows of
the main part. -/
theorem join_lines {P : Plan} (hP : Valid P) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    {t : Int} (ht : joinLine P i = t) :
    joinLine P 0 ≤ t - 1 ∧ t < splitLine P (P.length - 1) := by
  have h1 := joinLine_lt P (show 0 < i by omega)
  have h2 := joinLine_le P (show i ≤ P.length - 1 by omega)
  have h3 := joinLine_last_lt P hP
  omega

/-- The marker `5` of the last stored bit of the old string has no line on the join line. -/
theorem join_b5_not_line {P : Plan} {i : Nat} {t : Int} (ht : joinLine P i = t) :
    (t - phase P (.b (7 * (Rb P i - 1) + 5))) %
      ((Stk.b (7 * (Rb P i - 1) + 5)).kind.height : Int) ≠ 0 := by
  rw [phase_marker P (show 5 ≤ 5 by omega)]
  simp only [Stk.kind, Kd.height]
  have hd : dq 5 = 55188 := rfl
  rw [hd]
  intro h0
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
  clear h0
  unfold joinLine at ht
  omega

/-- On the join line `t` of a step `i ≥ 1`, the square of row `t - 1` of the marker `5` of
the stored bit `Rb P i - 1` crosses `t` and stands in the main interval. -/
theorem join_last_marker {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi1 : 1 ≤ i)
    (hi : i < P.length) (ht : joinLine P i = t) :
    ∃ r5 ∈ L, r5.Covers (t - 1) ∧ r5.Covers t ∧ labOf P L r5 = .b (7 * (Rb P i - 1) + 5) ∧
      r5.w = 2126 ∧ mainL P (t - 1) ≤ r5.x ∧ r5.x + 2126 ≤ mainR P (t - 1) := by
  have hR : Rrow P (t - 1) = Rb P i := join_Rrow hi ht
  obtain ⟨j0, jl⟩ := join_lines hP hi1 hi ht
  have hLR : Lrow P (t - 1) < Rb P i := by
    rw [← hR]
    exact Lrow_lt_Rrow hP j0 (Int.lt_trans (Int.sub_one_lt_of_le (Int.le_refl t)) jl)
  clear j0 jl
  obtain ⟨h7a, h7b⟩ := ar_last5 hLR
  have hp5 := join_present hP hi hR h7a h7b
  have hm5 : IsMain P (t - 1) (.b (7 * (Rb P i - 1) + 5)) :=
    isMain_b_of h7a (by rw [hR]; exact h7b)
  obtain ⟨r5, hr5, hc5, hk5, hl5⟩ := I.row.ex D (mem_expK.mpr ⟨rfl, hp5⟩)
  have hw5 := (T.kind_b hr5 hk5).1
  obtain ⟨hlo1, hlo2⟩ := (I.loc r5 hr5 hc5).1 (by rw [hl5]; exact hm5)
  have hcr : r5.Covers t := cross_of_not_line T I hr5 hc5
    (by rw [hl5]; exact join_b5_not_line ht)
  rw [hw5] at hlo2
  exact ⟨r5, hr5, hc5, hcr, hl5, hw5, hlo1, hlo2⟩

/-- The stored bits of the main part of the row above the split line of step `i` begin with
`Lb P i`. -/
theorem split_Lrow {P : Plan} {i : Nat} (hi : i < P.length) {t : Int} (ht : splitLine P i = t) :
    Lrow P (t - 1) = Lb P i :=
  Lrow_before P hi (fun k hk => by
    subst hk
    rw [← ht]
    exact Int.le_sub_one_of_lt (splitLine_lt P (show k < k + 1 by omega)))
    (by rw [← ht]; exact Int.sub_one_lt_of_le (Int.le_refl _))

/-- If a split happens on the join line `t` of a step `i`, the square of row `t - 1` of the
marker `5` of the stored bit `Rb P i - 1` stands at least `53150` columns right of the left end
of the main interval. -/
theorem join_far {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i i' : Nat} (hi : i < P.length)
    (hi' : i' < P.length) (ht : joinLine P i = t) (hs : splitLine P i' = t) {r5 : PRect}
    (hr5 : r5 ∈ L) (hc5 : r5.Covers (t - 1)) (hl5 : labOf P L r5 = .b (7 * (Rb P i - 1) + 5)) :
    mainL P (t - 1) + 53150 ≤ r5.x := by
  obtain ⟨-, hfar⟩ := join_split_far hP hi' (ht.trans hs.symm)
  have hR : Rrow P (t - 1) = Rb P i := join_Rrow hi ht
  have hL : Lrow P (t - 1) = Lb P i' := split_Lrow hi' hs
  obtain ⟨f1, f2⟩ := ar_far1 (Lb_mono P (Nat.le_succ i')) hfar
  have h4 : 4 ≤ Rb P i := by clear f1 f2 hL hR; omega
  have hpres : ∀ m, 7 * (Rb P i - 4) + 1 ≤ m → m ≤ 7 * (Rb P i - 4) + 1 + 25 →
      Present P (.b m) (t - 1) := fun m h1 h2 =>
    join_present hP hi hR (by rw [hL]; exact Nat.le_trans f1 h1) (ar_chain h1 h2 h4)
  have hm1 : IsMain P (t - 1) (.b (7 * (Rb P i - 4) + 1)) :=
    isMain_b_of (by rw [hL]; exact f1)
      (by rw [hR]; exact ar_chain (Nat.le_refl _) (Nat.le_add_right _ _) h4)
  obtain ⟨r1, hr1, hc1, -, hl1⟩ := I.row.ex D (mem_expK.mpr ⟨rfl, hpres _ (Nat.le_refl _)
    (Nat.le_add_right _ _)⟩)
  have hloc1 := ((I.loc r1 hr1 hc1).1 (by rw [hl1]; exact hm1)).1
  have hch := chain_b T D I.row hr1 hc1 hl1 25 hpres r5 hr5 hc5 (by rw [hl5, f2])
  exact ar_far2 hloc1 hch

/-- **The last marker of the old string on a join line.** On the join line `t` of a step
`i ≥ 1`, the square of row `t - 1` of the marker `5` of the stored bit `Rb P i - 1` crosses
`t` and stands in the main interval; if a split line coincides with `t`, it stands at least
`53150` columns right of the left end of the main interval. -/
theorem join_r5 {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i : Nat} (hi1 : 1 ≤ i) (hi : i < P.length)
    (ht : joinLine P i = t) :
    ∃ r5 ∈ L, r5.Covers (t - 1) ∧ r5.Covers t ∧ labOf P L r5 = .b (7 * (Rb P i - 1) + 5) ∧
      mainL P (t - 1) ≤ r5.x ∧ r5.x + 2126 ≤ mainR P (t - 1) ∧
      (∀ i', i' < P.length → splitLine P i' = t → mainL P (t - 1) + 53150 ≤ r5.x) := by
  obtain ⟨r5, hr5, hc5, hcr, hl5, -, hlo1, hlo2⟩ := join_last_marker hP T D I hi1 hi ht
  exact ⟨r5, hr5, hc5, hcr, hl5, hlo1, hlo2,
    fun i' hi' hs => join_far hP T D I hi hi' ht hs hr5 hc5 hl5⟩

/-! ## Runs that gain cells on the right -/

/-- **Runs that gain cells on the right.** In a block of line `t` whose cells lie in the region
in row `t`, and in row `t - 1` exactly left of the column `p`, at most one square of each
kind ends, and the widths of the beginning squares are those of the ending ones plus the
gained cells. -/
theorem run_block_in' {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {a b p : Int} (hb : IsBlock P L t a b)
    (hp : a + 1 ≤ p ∧ p ≤ b)
    (h1 : ∀ z, a < z → z < b → (region P (z, t - 1) ↔ z < p))
    (h2 : ∀ z, a < z → z < b → region P (z, t)) :
    (∀ K, cntBetween L (t - 1) K (a + 1) b ≤ 1) ∧
    wsum L (t - 1) (a + 1) b + (b - p) = wsum L t (a + 1) b := by
  rcases Int.lt_or_le (a + 1) b with hab | hab
  · refine ⟨?_, ?_⟩
    · intro K
      unfold cntBetween
      apply countP_le_one D.nodup
      intro r1 g1 r2 g2 p1 p2
      simp only [decide_eq_true_eq] at p1 p2
      apply Classical.byContradiction
      intro hne
      have key : ∀ s1 s2 : PRect, s1 ∈ L → s2 ∈ L → s1.Covers (t - 1) → s2.Covers (t - 1) →
          kindOf s1 = K → kindOf s2 = K → a + 1 ≤ s1.x → s2.x < b → s1.x < s2.x → False := by
        intro s1 s2 f1 f2 d1 d2 k1 k2 x1 x2 hlt
        have hp2 : s2.x < p := (h1 s2.x (by omega) (by omega)).mp
          (T.cell_mem f2 (Int.le_refl _) (by have := T.width_pos f2; omega) d2)
        apply no_two_ending hP T D I f1 f2 d1 d2 (block_ends D hb f1 d1 (by omega) (by omega))
          (by rw [k1, k2]) hlt
        intro z hz1 hz2
        refine ⟨(h1 z (by omega) (by omega)).mpr (by omega), ?_⟩
        intro r hr hc hx1 hx2
        have hcut := (block_cut T D hb hab (Or.inl rfl)).1 r hr hc
        exact block_ends D hb hr hc (by omega) (by omega)
      have := D.disj r1 g1 r2 g2 (t - 1) p1.1 p2.1 hne
      have w1 := D.wpos r1 g1
      have w2 := D.wpos r2 g2
      rcases Int.lt_or_le r1.x r2.x with hl | hl
      · exact key r1 r2 g1 g2 p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 p2.2.2.2 hl
      · exact key r2 r1 g2 g1 p2.1 p1.1 p2.2.1 p1.2.1 p2.2.2.1 p1.2.2.2 (by omega)
    · have w2 := wsum_block T D hb hab (Or.inr rfl) h2
      have hc := block_cut T D hb hab (Or.inl rfl)
      obtain ⟨n, hn⟩ : ∃ n : Nat, b = a + 1 + n := ⟨(b - a - 1).toNat, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m : Nat, p = a + 1 + m := ⟨(p - a - 1).toNat, by omega⟩
      have p1 := wsum_eq_cells T D (t - 1) n (a + 1) hc.1 (by rw [← hn]; exact hc.2)
      obtain ⟨n', hn'⟩ : ∃ n' : Nat, n = m + n' := ⟨n - m, by omega⟩
      have e1 : cells (region P) (t - 1) (a + 1) m = m :=
        cells_full (S := region P) (y := t - 1) m (a + 1) (fun k hk =>
          (h1 (a + 1 + k) (by omega) (by omega)).mpr (by omega))
      have e2 : cells (region P) (t - 1) (a + 1 + m) n' = 0 :=
        cells_empty (S := region P) (y := t - 1) n' (a + 1 + m) (fun k hk h => by
          have := (h1 _ (by omega) (by omega)).mp h; omega)
      have e3 := cells_add (region P) (t - 1) m (a + 1) n'
      rw [← hn', e1, e2] at e3
      rw [← hn, e3] at p1
      omega
  · have : b = a + 1 := by have := hb.2.2.1; omega
    subst this
    refine ⟨fun K => by rw [cntBetween_empty]; omega, ?_⟩
    rw [wsum_empty, wsum_empty]
    omega

end Tiling.Sq3
