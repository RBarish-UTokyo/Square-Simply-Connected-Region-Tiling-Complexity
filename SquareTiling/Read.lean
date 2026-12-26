module

public import SquareTiling.Units
import Lean.Elab.Tactic.Omega

/-!
# Reading a stored bit

Fix a labeling that follows the stacks and a signal of level `u` that passes the outer markers
`0` and `5` of a stored bit `j` with the same number `e` of extra units. Then it passes all six
markers with `e` extra units, on the lines `lam j q v` with `v = u + 27 e`, and between the
lines `lam j 0 v` and `lam j 5 v`, the window of the level `v`, it is to the left of the marker
`q` exactly above `lam j q v`. The window is about `26` sides of `B` long, so every marker ends
on many lines inside it; what is used is that it is shorter than one unit of `27 * 2126`
rows, in which a marker and a signal have only one common line. If no line of an inner marker
on which the storage stack can pass it lies in the window (`GoodLevel`, a condition on the
local level `v - 170 κ` modulo `340`, `κ` the class of `j`), the storage stack does not
change its gap in these rows, and the signal passes it on a common line inside that gap. The
position of this line is fixed modulo `18360` rows by the residue `11 (v - 170 κ) mod 340`,
which gives the constraints of `reading`.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The storage stack of stored bit `j` stands in gap `g` in row `y`: between the markers
`g` and `g + 1`. The gaps `0` to `4` are the outer gap on the left, the inner gap on the left,
the middle gap, the inner gap on the right, and the outer gap on the right. -/
def InGap (placed : List PRect) (lab : PRect → Stk) (j g : Nat) (y : Int) : Prop :=
  Left placed lab (.b (7 * j + g)) (.c j) y ∧ Left placed lab (.c j) (.b (7 * j + g + 1)) y

section

variable {P : Plan} {placed : List PRect} {lab : PRect → Stk}

theorem phase_storage (P : Plan) (j : Nat) :
    phase P (.c j) = 57402 * j + 18387 + 340 * cls P j := rfl

theorem phase_signal (P : Plan) (k : Nat) : phase P (.a k) = 20 * (sigAt P k).level := rfl

theorem cls_le_one (P : Plan) (j : Nat) : cls P j ≤ 1 := by
  unfold cls
  rcases h : (classes P)[j]? with _ | c
  · simp
  · have hm : c ∈ classes P := List.mem_iff_getElem?.mpr ⟨j, h⟩
    unfold classes at hm
    rw [List.mem_flatMap] at hm
    obtain ⟨s, _, hs⟩ := hm
    rw [List.eq_of_mem_replicate hs]
    simp only [Option.getD_some]
    exact Bool.toNat_le _

/-- The storage stack of a stored bit on the route of a signal stands in the main part in the
common rows. -/
theorem storage_common (hP : Valid P) {k j : Nat} (hk : k < nSigs P) (hlo : (sigAt P k).lo ≤ j)
    (hhi : j < (sigAt P k).hi) {y : Int} (h1 : rowA P k j ≤ y) (h2 : y < rowZ P k j) :
    Present P (.c j) y ∧ IsMain P y (.c j) := by
  obtain ⟨hj, -, -, -, -⟩ := route_facts hP hk hlo hhi
  obtain ⟨-, a2⟩ := (rowA_le_iff P k j y).mp h1
  obtain ⟨-, b2⟩ := (lt_rowZ_iff P k j y).mp h2
  have hm : IsMain P y (.c j) := (isMain_storage_iff P hP hj y).mpr ⟨a2, b2⟩
  exact ⟨present_storage P hP hj hm, hm⟩

/-- The storage stack never ends on a line of the outer markers of its stored bit. -/
theorem storage_not_outer (P : Plan) (j : Nat) (v : Int) (q : Nat) (hq : q = 0 ∨ q = 5) :
    (lam j q v - phase P (.c j)) % ((Stk.c j).kind.height : Int) ≠ 0 := by
  rw [phase_storage]
  have hc := cls_le_one P j
  simp only [Stk.kind, Kd.height]
  unfold lam
  rcases hq with rfl | rfl <;> simp only [dq] <;> omega

/-- The local level of the signal at the stored bit is good: no line of an inner marker on
which the storage stack of class `κ` can pass it lies in the window of the level `v`, the rows
from `lam j 0 v` to `lam j 5 v`. The storage stack can pass the markers `1`, `2`, `3`, `4` on
the local levels `0`, `170`, `201`, `31` modulo `340`, and the lines of the marker `q` in
the window have the levels from `v - 8` to `v + 17`, from `v - 12` to `v + 12` (twice), and
from `v - 17` to `v + 8`. -/
def GoodLevel (v : Int) (κ : Nat) : Prop :=
  (8 < (v - 170 * κ) % 340 ∧ (v - 170 * κ) % 340 < 23) ∨
  (48 < (v - 170 * κ) % 340 ∧ (v - 170 * κ) % 340 < 158) ∨
  (182 < (v - 170 * κ) % 340 ∧ (v - 170 * κ) % 340 < 189) ∨
  (213 < (v - 170 * κ) % 340 ∧ (v - 170 * κ) % 340 < 323)

/-- **In the window of a good level the storage stack ends on no line of an inner marker.** -/
theorem storage_inner_window (P : Plan) (j : Nat) (v t : Int) (q : Nat) (hq : 1 ≤ q ∧ q ≤ 4)
    (hgood : GoodLevel v (cls P j)) (h1 : lam j 0 v ≤ t) (h2 : t ≤ lam j 5 v)
    (hb : (t - (57402 * j + dq q)) % 2126 = 0) :
    (t - phase P (.c j)) % ((Stk.c j).kind.height : Int) ≠ 0 := by
  rw [phase_storage]
  simp only [Stk.kind, Kd.height]
  intro hc
  -- the line `t` is the line of the marker `q` on a level `w`
  obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hb
  have hc' : (w * 2126 + dq q - 18387 - 340 * (cls P j : Int)) % 680 = 0 := by
    have : t - (57402 * (j : Int) + 18387 + 340 * (cls P j : Int)) =
        w * 2126 + dq q - 18387 - 340 * (cls P j : Int) := by omega
    rw [this] at hc
    exact hc
  have hm := (storage_marker w (cls P j) q (by omega)).mp hc'
  unfold lam at h1 h2
  simp only [dq] at h1 h2
  unfold GoodLevel at hgood
  generalize (cls P j : Int) = κ at *
  clear hc hc' hb
  rcases hm with ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;> simp only [dq] at hw <;> omega

/-- Two common lines of a marker and a signal in one unit are equal: a line of the marker `q`
that is a line of the signals of level `v`, which end on the lines congruent to `20 * v` modulo
`27`, and that is less than `27 * 2126` rows away from `lam j q v` is this line. -/
theorem same_unit_line (j q : Nat) (v t : Int)
    (hb : (t - (57402 * j + dq q)) % 2126 = 0) (ha : (t - 20 * v) % 27 = 0)
    (h1 : lam j q v - 57402 < t) (h2 : t < lam j q v + 57402) : t = lam j q v := by
  obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hb
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero ha
  obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero (dq_mod_a q)
  unfold lam at *
  generalize dq q = D at *
  -- `20 (w - v) = 27 (m - 78 w - 2126 j - d)` and `|w - v| < 27`
  have hwv : 20 * (w - v) = 27 * (m - 78 * w - 2126 * j - d) := by omega
  have : w = v := by omega
  omega

/-- The order-change principle for the rows `y` and `y + 1`. -/
theorem swap_succ (T : Tiles (region P) placed) (F : Follows P placed lab) {S S' : Stk} {y : Int}
    (h1 : HasRect placed lab S y) (h2 : HasRect placed lab S (y + 1))
    (h1' : HasRect placed lab S' y) (h2' : HasRect placed lab S' (y + 1))
    (hl : Left placed lab S S' y) (hr : ¬ Left placed lab S S' (y + 1)) :
    (y + 1 - phase P S) % (S.kind.height : Int) = 0 ∧
      (y + 1 - phase P S') % (S'.kind.height : Int) = 0 := by
  have e : y + 1 - 1 = y := by omega
  have hs := swap_ends T F (t := y + 1) (by rw [e]; exact h1) h2 (by rw [e]; exact h1') h2'
    (by rw [e]; exact hl) hr
  exact ⟨line_of_ends T F (by rw [e]; exact h1) hs.1, line_of_ends T F (by rw [e]; exact h1') hs.2⟩

/-! ## The window of a stored bit -/

/-- The hypotheses of the reading lemma: the signal `k` passes the outer markers of stored bit
`j` with `e` extra units each. -/
structure ReadHyp (P : Plan) (placed : List PRect) (lab : PRect → Stk) (k j : Nat) (e : Int) :
    Prop where
  hk : k < nSigs P
  hlo : (sigAt P k).lo ≤ j
  hhi : j < (sigAt P k).hi
  e0 : units P placed lab k j 0 = e
  e5 : units P placed lab k j 5 = e

variable (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)

include hP T F in
/-- All six markers are passed with the same number of extra units. -/
theorem read_units {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e) {q : Nat} (hq : q ≤ 5) :
    units P placed lab k j q = e := by
  have m1 := units_mono hP T F R.hk (m := 6 * j) (by have := R.hlo; omega) (6 * j + q) (by omega)
    (by have := R.hhi; omega)
  have m2 := units_mono hP T F R.hk (m := 6 * j + q) (by have := R.hlo; omega) (6 * j + 5)
    (by omega) (by have := R.hhi; omega)
  have d1 : (6 * j) / 6 = j ∧ (6 * j) % 6 = 0 := by omega
  have d2 : (6 * j + q) / 6 = j ∧ (6 * j + q) % 6 = q := by omega
  have d3 : (6 * j + 5) / 6 = j ∧ (6 * j + 5) % 6 = 5 := by omega
  rw [d1.1, d1.2, d2.1, d2.2] at m1
  rw [d2.1, d2.2, d3.1, d3.2] at m2
  have := R.e0
  have := R.e5
  omega

include hP T F in
theorem read_passT {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e) {q : Nat} (hq : q ≤ 5) :
    passT P placed lab k j q = lam j q ((sigAt P k).level + 27 * e) := by
  rw [passT_eq hP T F ⟨R.hk, R.hlo, R.hhi, hq⟩, read_units hP T F R hq]

include hP T F in
/-- The rows of the window lie in the common rows. -/
theorem read_window {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e) :
    rowA P k j < lam j 0 ((sigAt P k).level + 27 * e) ∧
      lam j 5 ((sigAt P k).level + 27 * e) < rowZ P k j := by
  have p0 := passT_spec hP T F (q := 0) ⟨R.hk, R.hlo, R.hhi, by omega⟩
  have p5 := passT_spec hP T F (q := 5) ⟨R.hk, R.hlo, R.hhi, by omega⟩
  rw [read_passT hP T F R (by omega)] at p0
  rw [read_passT hP T F R (by omega)] at p5
  exact ⟨p0.1, p5.2.1⟩

include hP T F in
/-- **Inside the window, the signal is to the left of the marker `q` exactly above the line on
which it passes it.** -/
theorem read_left_iff {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e) {q : Nat}
    (hq : q ≤ 5) {y : Int} (hy1 : lam j 0 ((sigAt P k).level + 27 * e) ≤ y)
    (hy2 : y < lam j 5 ((sigAt P k).level + 27 * e)) :
    Left placed lab (.a k) (.b (7 * j + q)) y ↔ y < lam j q ((sigAt P k).level + 27 * e) := by
  have hr : OnRoute P k j q := ⟨R.hk, R.hlo, R.hhi, hq⟩
  have hp := passT_spec hP T F hr
  rw [read_passT hP T F R hq] at hp
  have hw := read_window hP T F R
  have hd := dq_bounds q
  have hlev := phase_signal P k
  generalize hv : (sigAt P k).level + 27 * e = v at *
  constructor
  · intro hl
    apply Int.lt_of_not_ge
    intro hge
    -- from the passing line on, the signal stays to the right inside the window
    have d0 : dq 0 = 0 := rfl
    have d5 : dq 5 = 55188 := rfl
    have key : ∀ n : Nat, lam j q v + n < lam j 5 v →
        ¬ Left placed lab (.a k) (.b (7 * j + q)) (lam j q v + n) := by
      intro n
      induction n with
      | zero => intro _; simpa using hp.2.2.1
      | succ n ih =>
        intro hn hl'
        have hprev := ih (by omega)
        have hy1 : lam j q v + ((n + 1 : Nat) : Int) = (lam j q v + n) + 1 := by omega
        rw [hy1] at hl' hn
        generalize hy0 : lam j q v + (n : Int) = y0 at hprev hn hl'
        have b1 : rowA P k j ≤ y0 := by unfold lam at *; omega
        have b2 : y0 + 1 < rowZ P k j := by unfold lam at *; omega
        obtain ⟨pa0, -, pb0, -⟩ := common_row hP hr (y := y0) b1 (by omega)
        obtain ⟨pa1, -, pb1, -⟩ := common_row hP hr (y := y0 + 1) (by omega) b2
        have hne := pos_ne T (F.ex _ _ pa0) (F.ex _ _ pb0) (by intro h; cases h)
        have hl0 : Left placed lab (.b (7 * j + q)) (.a k) y0 := by
          unfold Left at hprev ⊢; omega
        have hn1 : ¬ Left placed lab (.b (7 * j + q)) (.a k) (y0 + 1) := by
          unfold Left at hl' ⊢; omega
        have hs := swap_succ T F (F.ex _ _ pb0) (F.ex _ _ pb1) (F.ex _ _ pa0) (F.ex _ _ pa1) hl0 hn1
        have hb := hs.1
        have ha := hs.2
        rw [phase_marker P hq] at hb
        rw [hlev] at ha
        simp only [Stk.kind, Kd.height] at hb ha
        have ha' : (y0 + 1 - 20 * v) % 27 = 0 := by
          obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero ha
          have : y0 + 1 - 20 * v = 27 * (m - 20 * e) := by omega
          rw [this]
          exact Int.mul_emod_right 27 (m - 20 * e)
        have := same_unit_line j q v (y0 + 1) hb ha' (by omega) (by unfold lam at *; omega)
        omega
    have := key (y - lam j q v).toNat (by omega)
    rw [show lam j q v + ((y - lam j q v).toNat : Int) = y by omega] at this
    exact this hl
  · intro hlt
    exact hp.2.2.2 y (by omega) hlt

include hP T F in
theorem read_present {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e) {y : Int}
    (hy1 : lam j 0 ((sigAt P k).level + 27 * e) ≤ y) (hy2 : y ≤ lam j 5 ((sigAt P k).level + 27 * e))
    {q : Nat} (hq : q ≤ 5) :
    HasRect placed lab (.a k) y ∧ HasRect placed lab (.b (7 * j + q)) y ∧
      HasRect placed lab (.c j) y := by
  have hw := read_window hP T F R
  obtain ⟨pa, -, pb, -⟩ := common_row hP (q := q) ⟨R.hk, R.hlo, R.hhi, hq⟩ (y := y) (by omega)
    (by omega)
  obtain ⟨pc, -⟩ := storage_common hP R.hk R.hlo R.hhi (y := y) (by omega) (by omega)
  exact ⟨F.ex _ _ pa, F.ex _ _ pb, F.ex _ _ pc⟩

include hP T F in
/-- Inside the window the storage stack keeps its order with the inner markers. -/
theorem read_inner_step {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e)
    (hgood : GoodLevel ((sigAt P k).level + 27 * e) (cls P j)) {q : Nat} (hq : 1 ≤ q ∧ q ≤ 4)
    {y : Int} (hy1 : lam j 0 ((sigAt P k).level + 27 * e) ≤ y)
    (hy2 : y + 1 < lam j 5 ((sigAt P k).level + 27 * e)) :
    Left placed lab (.b (7 * j + q)) (.c j) y ↔ Left placed lab (.b (7 * j + q)) (.c j) (y + 1) := by
  obtain ⟨-, b0, c0⟩ := read_present hP T F R (y := y) hy1 (by omega) (q := q) (by omega)
  obtain ⟨-, b1, c1⟩ := read_present hP T F R (y := y + 1) (by omega) (by omega) (q := q) (by omega)
  have hne0 := pos_ne T b0 c0 (by intro h; cases h)
  have hne1 := pos_ne T b1 c1 (by intro h; cases h)
  generalize hv : (sigAt P k).level + 27 * e = v at *
  -- a change of order would happen on a common line inside the window of the level `v`
  have common : (y + 1 - phase P (.b (7 * j + q))) % ((Stk.b (7 * j + q)).kind.height : Int) = 0 →
      (y + 1 - phase P (.c j)) % ((Stk.c j).kind.height : Int) = 0 → False := by
    intro hb hc
    rw [phase_marker P (by omega)] at hb
    simp only [Stk.kind, Kd.height] at hb
    exact storage_inner_window P j v (y + 1) q hq hgood (by omega) (by omega) hb hc
  constructor
  · intro hl
    apply Classical.byContradiction
    intro hn
    have hs := swap_succ T F b0 b1 c0 c1 hl hn
    exact common hs.1 hs.2
  · intro hl
    apply Classical.byContradiction
    intro hn
    have hl' : Left placed lab (.c j) (.b (7 * j + q)) y := by unfold Left at *; omega
    have hn' : ¬ Left placed lab (.c j) (.b (7 * j + q)) (y + 1) := by unfold Left at *; omega
    have hs := swap_succ T F c0 c1 b0 b1 hl' hn'
    exact common hs.2 hs.1

include hP T F in
theorem read_inner_all {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e)
    (hgood : GoodLevel ((sigAt P k).level + 27 * e) (cls P j)) {q : Nat} (hq : 1 ≤ q ∧ q ≤ 4)
    {y : Int} (hy1 : lam j 0 ((sigAt P k).level + 27 * e) ≤ y)
    (hy2 : y < lam j 5 ((sigAt P k).level + 27 * e)) :
    Left placed lab (.b (7 * j + q)) (.c j) y ↔
      Left placed lab (.b (7 * j + q)) (.c j) (lam j 0 ((sigAt P k).level + 27 * e)) := by
  have key : ∀ n : Nat, lam j 0 ((sigAt P k).level + 27 * e) + n < lam j 5 ((sigAt P k).level + 27 * e) →
      (Left placed lab (.b (7 * j + q)) (.c j) (lam j 0 ((sigAt P k).level + 27 * e) + n) ↔
        Left placed lab (.b (7 * j + q)) (.c j) (lam j 0 ((sigAt P k).level + 27 * e))) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hs := read_inner_step hP T F R hgood hq (y := lam j 0 ((sigAt P k).level + 27 * e) + n)
        (by omega) (by omega)
      rw [show lam j 0 ((sigAt P k).level + 27 * e) + ((n + 1 : Nat) : Int) =
        lam j 0 ((sigAt P k).level + 27 * e) + n + 1 by omega]
      rw [← hs]
      exact ih (by omega)
  have := key (y - lam j 0 ((sigAt P k).level + 27 * e)).toNat (by omega)
  rwa [show lam j 0 ((sigAt P k).level + 27 * e) +
    ((y - lam j 0 ((sigAt P k).level + 27 * e)).toNat : Int) = y by omega] at this

include hP T F in
/-- In the first row of the window the signal stands to the left of the storage stack. -/
theorem read_storage_first {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e) :
    Left placed lab (.a k) (.c j) (lam j 0 ((sigAt P k).level + 27 * e)) := by
  have hr : OnRoute P k j 0 := ⟨R.hk, R.hlo, R.hhi, by omega⟩
  have hp := passT_spec hP T F hr
  rw [read_passT hP T F R (by omega)] at hp
  have hw := read_window hP T F R
  have hp1 := hp.1
  have hd : lam j 0 ((sigAt P k).level + 27 * e) < lam j 5 ((sigAt P k).level + 27 * e) := by
    unfold lam; simp only [dq]; omega
  generalize hv : (sigAt P k).level + 27 * e = v at *
  have hl : Left placed lab (.a k) (.b (7 * j + 0)) (lam j 0 v - 1) :=
    hp.2.2.2 _ (by omega) (by omega)
  obtain ⟨pa0, -, pb0, -⟩ := common_row hP hr (y := lam j 0 v - 1) (by omega) (by omega)
  obtain ⟨pc0, -⟩ := storage_common hP R.hk R.hlo R.hhi (y := lam j 0 v - 1) (by omega) (by omega)
  obtain ⟨pa1, -, -, -⟩ := common_row hP hr (y := lam j 0 v) (by omega) (by omega)
  obtain ⟨pc1, -⟩ := storage_common hP R.hk R.hlo R.hhi (y := lam j 0 v) (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := rect_present F pb0
  obtain ⟨c1, c2, c3⟩ := rect_present F pc0
  have hbc := (F.between _ c1 _ b1 _ j 0 c2 b2 c3 b3 (by omega)).1 rfl
  have hl2 : Left placed lab (.a k) (.c j) (lam j 0 v - 1) := by
    unfold Left pos at hl ⊢; omega
  apply Classical.byContradiction
  intro hn
  have e1 : lam j 0 v - 1 + 1 = lam j 0 v := by omega
  have hs := swap_succ T F (F.ex _ _ pa0) (by rw [e1]; exact F.ex _ _ pa1) (F.ex _ _ pc0)
    (by rw [e1]; exact F.ex _ _ pc1) hl2 (by rw [e1]; exact hn)
  rw [e1] at hs
  exact storage_not_outer P j v 0 (by omega) hs.2

include hP T F in
/-- In the last row of the window the signal stands to the right of the storage stack. -/
theorem read_storage_last {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e) :
    ¬ Left placed lab (.a k) (.c j) (lam j 5 ((sigAt P k).level + 27 * e) - 1) := by
  have hr : OnRoute P k j 5 := ⟨R.hk, R.hlo, R.hhi, by omega⟩
  have hp := passT_spec hP T F hr
  rw [read_passT hP T F R (by omega)] at hp
  have hw := read_window hP T F R
  have hp1 := hp.2.1
  have hd : lam j 0 ((sigAt P k).level + 27 * e) < lam j 5 ((sigAt P k).level + 27 * e) := by
    unfold lam; simp only [dq]; omega
  generalize hv : (sigAt P k).level + 27 * e = v at *
  obtain ⟨pa1, -, pb1, -⟩ := common_row hP hr (y := lam j 5 v) (by omega) hp.2.1
  obtain ⟨pc1, -⟩ := storage_common hP R.hk R.hlo R.hhi (y := lam j 5 v) (by omega) hp.2.1
  obtain ⟨pa0, -, -, -⟩ := common_row hP hr (y := lam j 5 v - 1) (by omega) (by omega)
  obtain ⟨pc0, -⟩ := storage_common hP R.hk R.hlo R.hhi (y := lam j 5 v - 1) (by omega) (by omega)
  obtain ⟨b1, b2, b3⟩ := rect_present F pb1
  obtain ⟨c1, c2, c3⟩ := rect_present F pc1
  have hcb := (F.between _ c1 _ b1 _ j 5 c2 b2 c3 b3 (by omega)).2 rfl
  have hne := pos_ne T (F.ex _ _ pa1) (F.ex _ _ pb1) (by intro h; cases h)
  have hn5 := hp.2.2.1
  have hn : ¬ Left placed lab (.a k) (.c j) (lam j 5 v) := by
    unfold Left pos at hn5 hne ⊢
    rw [rectOf_eq' F b1 b2 b3] at hn5 hne
    rw [rectOf_eq' F c1 c2 c3]
    omega
  intro hl
  have e1 : lam j 5 v - 1 + 1 = lam j 5 v := by omega
  have hs := swap_succ T F (F.ex _ _ pa0) (by rw [e1]; exact F.ex _ _ pa1) (F.ex _ _ pc0)
    (by rw [e1]; exact F.ex _ _ pc1) hl (by rw [e1]; exact hn)
  rw [e1] at hs
  exact storage_not_outer P j v 5 (by omega) hs.2

include hP T F in
/-- In the rows of the window the storage stack keeps its order with the markers `g` and
`g + 1` that bound its gap in one of these rows. -/
theorem read_gap_all {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e)
    (hgood : GoodLevel ((sigAt P k).level + 27 * e) (cls P j)) {y0 : Int}
    (hy1 : lam j 0 ((sigAt P k).level + 27 * e) ≤ y0) (hy2 : y0 < lam j 5 ((sigAt P k).level + 27 * e))
    {g : Nat} (hg : g ≤ 4) (hin : InGap placed lab j g y0) {y : Int}
    (h1 : lam j 0 ((sigAt P k).level + 27 * e) ≤ y) (h2 : y < lam j 5 ((sigAt P k).level + 27 * e)) :
    InGap placed lab j g y := by
  obtain ⟨-, b0, c0⟩ := read_present hP T F R (y := y) h1 (by omega) (q := g) (by omega)
  obtain ⟨-, b1, -⟩ := read_present hP T F R (y := y) h1 (by omega) (q := g + 1) (by omega)
  have e1 : 7 * j + g + 1 = 7 * j + (g + 1) := by omega
  unfold InGap at hin ⊢
  rw [e1] at hin ⊢
  obtain ⟨hin1, hin2⟩ := hin
  constructor
  · rcases Nat.eq_zero_or_pos g with hg0 | hg0
    · subst hg0
      obtain ⟨r1, r2, r3⟩ := rectOf_spec c0
      obtain ⟨s1, s2, s3⟩ := rectOf_spec b0
      have := (F.between _ r1 _ s1 _ j 0 r2 s2 r3 s3 (by omega)).1 rfl
      unfold Left pos; exact this
    · exact (read_inner_all hP T F R hgood (q := g) ⟨hg0, hg⟩ h1 h2).mpr
        ((read_inner_all hP T F R hgood (q := g) ⟨hg0, hg⟩ hy1 hy2).mp hin1)
  · rcases Nat.lt_or_ge g 4 with hg4 | hg4
    · have hn0 : ¬ Left placed lab (.b (7 * j + (g + 1))) (.c j) y0 := by
        unfold Left at hin2 ⊢; omega
      have hn : ¬ Left placed lab (.b (7 * j + (g + 1))) (.c j) y := by
        intro h
        exact hn0 ((read_inner_all hP T F R hgood (q := g + 1) ⟨by omega, by omega⟩ hy1 hy2).mpr
          ((read_inner_all hP T F R hgood (q := g + 1) ⟨by omega, by omega⟩ h1 h2).mp h))
      have hne := pos_ne T c0 b1 (by intro h; cases h)
      unfold Left at hn ⊢; omega
    · have hg4' : g = 4 := by omega
      subst hg4'
      obtain ⟨r1, r2, r3⟩ := rectOf_spec c0
      obtain ⟨s1, s2, s3⟩ := rectOf_spec b1
      have := (F.between _ r1 _ s1 _ j 5 r2 s2 r3 s3 (by omega)).2 rfl
      unfold Left pos; exact this

include hP T F in
/-- **Reading a stored bit.** If the signal `k` passes the outer markers of stored bit `j`
with `e` extra units each, and its local level `ql = u + 27 e - 170 κ` at the stored bit is
good, then in every row between the lines on which it passes the outer markers the storage
stack can stand in the inner gap on the left only if `11 ql mod 340 ≤ 170`, in the middle gap
only if this residue is `170` or `171`, and in the inner gap on the right only if it is at
least `171` or at most `1`. -/
theorem reading {k j : Nat} {e : Int} (R : ReadHyp P placed lab k j e)
    (hgood : GoodLevel ((sigAt P k).level + 27 * e) (cls P j)) {y0 : Int}
    (hy1 : lam j 0 ((sigAt P k).level + 27 * e) ≤ y0) (hy2 : y0 < lam j 5 ((sigAt P k).level + 27 * e))
    {g : Nat} (hg : g ≤ 4) (hin : InGap placed lab j g y0) :
    (g = 1 → (11 * ((sigAt P k).level + 27 * e - 170 * cls P j)) % 340 ≤ 170) ∧
    (g = 2 → (11 * ((sigAt P k).level + 27 * e - 170 * cls P j)) % 340 = 170 ∨
      (11 * ((sigAt P k).level + 27 * e - 170 * cls P j)) % 340 = 171) ∧
    (g = 3 → 171 ≤ (11 * ((sigAt P k).level + 27 * e - 170 * cls P j)) % 340 ∨
      (11 * ((sigAt P k).level + 27 * e - 170 * cls P j)) % 340 ≤ 1) := by
  have hd : lam j 0 ((sigAt P k).level + 27 * e) + 55188 =
      lam j 5 ((sigAt P k).level + 27 * e) := by
    unfold lam; simp only [dq]; omega
  -- the first row in which the signal is to the right of the storage stack
  have hlast := read_storage_last hP T F R
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_least (fun y => ¬ Left placed lab (.a k) (.c j) y)
    (lam j 0 ((sigAt P k).level + 27 * e)) 55188 (lam j 5 ((sigAt P k).level + 27 * e) - 1)
    (by omega) (by omega) hlast
  have hfirst := read_storage_first hP T F R
  have tne : t ≠ lam j 0 ((sigAt P k).level + 27 * e) := by
    intro h; rw [h] at t3; exact t3 hfirst
  have hlt : Left placed lab (.a k) (.c j) (t - 1) :=
    Classical.byContradiction (t4 (t - 1) (by omega) (by omega))
  obtain ⟨a0, b0', c0⟩ := read_present hP T F R (y := t - 1) (by omega) (by omega) (q := g + 1)
    (by omega)
  obtain ⟨a1, b1, c1⟩ := read_present hP T F R (y := t) (by omega) (by omega) (q := g) (by omega)
  have et : t - 1 + 1 = t := by omega
  have hs := swap_succ T F a0 (by rw [et]; exact a1) c0 (by rw [et]; exact c1) hlt
    (by rw [et]; exact t3)
  rw [et, phase_signal, phase_storage] at hs
  simp only [Stk.kind, Kd.height] at hs
  -- the gap in the rows `t - 1` and `t`
  have g0 := read_gap_all hP T F R hgood hy1 hy2 hg hin (y := t - 1) (by omega) (by omega)
  have g1 := read_gap_all hP T F R hgood hy1 hy2 hg hin (y := t) (by omega) (by omega)
  unfold InGap at g0 g1
  have e1 : 7 * j + g + 1 = 7 * j + (g + 1) := by omega
  rw [e1] at g0 g1
  -- above `t` the signal is to the left of the marker `g + 1`, in row `t` to the right of `g`
  have hA : Left placed lab (.a k) (.b (7 * j + (g + 1))) (t - 1) := by
    unfold Left at hlt g0 ⊢; omega
  have hB : ¬ Left placed lab (.a k) (.b (7 * j + g)) t := by
    have hne := pos_ne T a1 c1 (by intro h; cases h)
    unfold Left at t3 g1 hne ⊢; omega
  have u1 := (read_left_iff hP T F R (q := g + 1) (by omega) (y := t - 1) (by omega) (by omega)).mp hA
  have u2 : ¬ (t < lam j g ((sigAt P k).level + 27 * e)) := fun h =>
    hB ((read_left_iff hP T F R (q := g) (by omega) (y := t) (by omega) (by omega)).mpr h)
  -- the common line of the signal and the storage stack
  have hc := cls_le_one P j
  obtain ⟨z, hz1, hz2⟩ := (signal_storage ((sigAt P k).level + 27 * e) (cls P j)
    (t - (((sigAt P k).level + 27 * e) * 2126 + 57402 * j + 18387))).mp ⟨by omega, by omega⟩
  unfold lam at u1 u2
  generalize hr : (11 * ((sigAt P k).level + 27 * e - 170 * cls P j)) % 340 = r
  have hr1 : 0 ≤ r ∧ r < 340 := by omega
  have hzr : (z - r) % 340 = 0 := by omega
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · subst h1
    simp only [dq] at u1 u2
    exact gap_L z r hr1 hzr ⟨by omega, by omega⟩
  · subst h2
    simp only [dq] at u1 u2
    exact gap_F z r hr1 hzr ⟨by omega, by omega⟩
  · subst h3
    simp only [dq] at u1 u2
    exact gap_R z r hr1 hzr ⟨by omega, by omega⟩

end

end Tiling.Sq3
