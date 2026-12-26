module

public import SquareTiling.Gaps
import Lean.Elab.Tactic.Omega

/-!
# Guards keep a stored bit on its side

Let stored bit `j` of class `κ` be created by step `i` and removed by step `i'`, with base
levels `T` and `T'`. Its storage stack can enter or leave the middle gap only on the lines of
the marker `2` on the levels `T + 170 + 340 w` and of the marker `3` on the levels
`T + 201 + 340 w`. These lines cut the rows from `lam j 3 (T + 201)` to `lam j 2 (T' + 340)`
into parts, and every part contains the rows in which one guard passes the stored bit; the
guard reads that the storage stack is not in the middle gap. Hence the storage stack is never
in the middle gap in these rows (`not_inF`), and it stays on one side (`side_const`). Near the
steps `i` and `i'` it is moreover in one of the inner gaps (`inner_new`, `inner_old`).

The first line on which the storage stack can pass the marker `4`, on the level `T + 31`, lies
below the top of the storage stack. That the storage stack is to the left of the marker `4`
near step `i` is therefore proved in two stages: down to that line it is to the left of the
marker `3`, which it cannot pass before the level `T + 201`, and from that line on it cannot
pass the marker `4` before the level `T + 371`.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The storage stack of stored bit `j` is on the right in row `y`: in the inner or in the
outer gap on the right. -/
def OnRight (placed : List PRect) (lab : PRect → Stk) (j : Nat) (y : Int) : Prop :=
  InGap placed lab j 3 y ∨ InGap placed lab j 4 y

/-- The first row of the part number `v` of the rows of a stored bit with origin `57402 j`
created by a step with base level `T`. -/
def pstart (j : Nat) (T : Int) (v : Nat) : Int :=
  if v % 2 = 1 then lam j 3 (T + 170 * v + 31) else lam j 2 (T + 170 * v + 170)

/-! ## Arithmetic of the parts -/

theorem pstart_odd (j : Nat) (T : Int) {v : Nat} (h : v % 2 = 1) :
    pstart j T v = lam j 3 (T + 170 * v + 31) := by
  unfold pstart; rw [ite_eq_left h]

theorem pstart_even (j : Nat) (T : Int) {v : Nat} (h : v % 2 = 0) :
    pstart j T v = lam j 2 (T + 170 * v + 170) := by
  unfold pstart; rw [ite_eq_right (by omega)]

/-- A common line of the marker `q` and of the storage stack of class `κ` of a stored bit is
the line of the marker on a level `w` on which the storage stack can pass it. -/
theorem common_level (j q : Nat) (hq : q ≤ 6) (κ t : Int)
    (hb : (t - (57402 * j + dq q)) % 2126 = 0)
    (hc : (t - (57402 * j + 18387 + 340 * κ)) % 680 = 0) :
    ∃ w : Int, t = w * 2126 + 57402 * j + dq q ∧
      ((q = 1 ∧ (w - 170 * κ) % 340 = 0) ∨ (q = 2 ∧ (w - 170 * κ) % 340 = 170) ∨
        (q = 3 ∧ (w - 170 * κ) % 340 = 201) ∨ (q = 4 ∧ (w - 170 * κ) % 340 = 31)) := by
  obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hb
  refine ⟨w, by omega, ?_⟩
  apply (storage_marker w κ q hq).mp
  have : t - (57402 * (j : Int) + 18387 + 340 * κ) = w * 2126 + dq q - 18387 - 340 * κ := by
    omega
  rw [this] at hc
  exact hc

/-- No line of the marker `2` on which the storage stack can pass it lies strictly inside a
part. -/
theorem part_no_line2 (j : Nat) (T κ : Int) (hT : T % 340 = 170 * κ) (v : Nat)
    (t : Int) (h1 : pstart j T v < t) (h2 : t < pstart j T (v + 1))
    (hb : (t - (57402 * j + 27567)) % 2126 = 0)
    (hc : (t - (57402 * j + 18387 + 340 * κ)) % 680 = 0) :
    False := by
  obtain ⟨w, hw, hm⟩ := common_level j 2 (by omega) κ t hb hc
  unfold pstart lam at h1 h2
  simp only [dq] at h1 h2 hw
  clear hb hc
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · rw [ite_eq_right (by omega)] at h1
    rw [ite_eq_left (by omega)] at h2
    omega
  · rw [ite_eq_left hv] at h1
    rw [ite_eq_right (by omega)] at h2
    omega

/-- No line of the marker `3` on which the storage stack can pass it lies strictly inside a
part. -/
theorem part_no_line3 (j : Nat) (T κ : Int) (hT : T % 340 = 170 * κ) (v : Nat)
    (t : Int) (h1 : pstart j T v < t) (h2 : t < pstart j T (v + 1))
    (hb : (t - (57402 * j + 27621)) % 2126 = 0)
    (hc : (t - (57402 * j + 18387 + 340 * κ)) % 680 = 0) :
    False := by
  obtain ⟨w, hw, hm⟩ := common_level j 3 (by omega) κ t hb hc
  unfold pstart lam at h1 h2
  simp only [dq] at h1 h2 hw
  clear hb hc
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · rw [ite_eq_right (by omega)] at h1
    rw [ite_eq_left (by omega)] at h2
    omega
  · rw [ite_eq_left hv] at h1
    rw [ite_eq_right (by omega)] at h2
    omega

/-- The rows in which a guard of level `T + 170 v + 184` or `T + 170 v + 186` passes the
stored bit lie inside part `v`. -/
theorem part_window (j : Nat) (T : Int) (v : Nat) (ℓ : Int)
    (hℓ : ℓ = T + 170 * v + 184 ∨ ℓ = T + 170 * v + 186) :
    pstart j T v < lam j 0 ℓ ∧ lam j 5 ℓ < pstart j T (v + 1) := by
  unfold pstart lam
  simp only [dq]
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · rw [ite_eq_left hv, ite_eq_right (by omega)]
    omega

/-- The level of a guard at a stored bit of class `κ` created by a step with base level `T`
is good, and the guard cannot pass the storage stack in the middle gap. -/
theorem guard_good (T : Int) (κ : Nat) (hT : T % 340 = 170 * (κ : Int)) (v : Nat) (ℓ : Int)
    (hℓ : ℓ = T + 170 * v + 184 ∨ ℓ = T + 170 * v + 186) :
    GoodLevel ℓ κ ∧ (11 * (ℓ - 170 * κ)) % 340 ≠ 170 ∧ (11 * (ℓ - 170 * κ)) % 340 ≠ 171 := by
  unfold GoodLevel
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> rcases hℓ with rfl | rfl <;>
    refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Every row between the first and the last part lies in a part. -/
theorem part_of (j : Nat) (T : Int) (Δ : Nat) (hΔ : 1 ≤ Δ) (y : Int) (h1 : pstart j T 1 ≤ y)
    (h2 : y < pstart j T (Δ + 1)) :
    ∃ v, 1 ≤ v ∧ v ≤ Δ ∧ pstart j T v ≤ y ∧ y < pstart j T (v + 1) := by
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_least_nat (fun n => y < pstart j T (n + 2)) (Δ - 1)
    (by rw [show Δ - 1 + 2 = Δ + 1 by omega]; exact h2)
  refine ⟨m + 1, by omega, by omega, ?_, hm2⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; exact h1
  · have := hm3 (m - 1) (by omega)
    rw [show m - 1 + 2 = m + 1 by omega] at this
    omega

/-- No common line of the storage stack and the marker `q` (`1`, `3` or `4`) in a range of
rows, given by the levels on which the storage stack can pass that marker. -/
theorem no_line_outer (j q : Nat) (hq : q = 1 ∨ q = 3 ∨ q = 4) (κ L0 : Int)
    (hL : ∀ L : Int, (L - 170 * κ) % 340 = (if q = 1 then 0 else if q = 3 then 201 else 31) →
      L ≤ L0 ∨ L0 + 340 ≤ L)
    (t a b : Int) (ha : L0 * 2126 + 57402 * j + dq q ≤ a)
    (hb : b < (L0 + 340) * 2126 + 57402 * j + dq q)
    (h1 : a < t) (h2 : t ≤ b) (hbq : (t - (57402 * j + dq q)) % 2126 = 0)
    (hc : (t - (57402 * j + 18387 + 340 * κ)) % 680 = 0) : False := by
  obtain ⟨w, hw, hm⟩ := common_level j q (by omega) κ t hbq hc
  clear hbq hc
  rcases hq with rfl | rfl | rfl
  · have := hL w (by rw [ite_eq_left rfl]; omega)
    omega
  · have := hL w (by rw [ite_eq_right (by omega), ite_eq_left rfl]; omega)
    omega
  · have := hL w (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega)
    omega

/-! ## The storage stack is never in the middle gap -/

section

variable {P : Plan} {placed : List PRect} {lab : PRect → Stk}
variable (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)

include hP in
/-- The rows in which the storage stack and the markers of a stored bit are present. -/
theorem bit_present {j : Nat} (hj : j < nBits P) {y : Int}
    (h1 : first P (.c j) ≤ y) (h2 : y < last P (.c j)) {q : Nat} (hq : q ≤ 5) :
    Present P (.c j) y ∧ Present P (.b (7 * j + q)) y := by
  have hc : Present P (.c j) y := ⟨by unfold Stk.Valid; exact hj, h1, h2⟩
  exact ⟨hc, markers_present hP hj hc hq⟩

include hP T F in
/-- **The storage stack is not in the middle gap** in the rows from `lam j 3 (T + 201)` to
the row above `lam j 2 (T' + 340)`. -/
theorem not_inF {j : Nat} (hj : j < nBits P) {y : Int}
    (h1 : lam j 3 (base P (creator P j) + 201) ≤ y)
    (h2 : y < lam j 2 (base P (remover P j) + 340)) :
    ¬ InGap placed lab j 2 y := by
  obtain ⟨c1, c2, c3⟩ := creator_spec P hj
  obtain ⟨r1, r2, r3⟩ := remover_spec P hP hj
  obtain ⟨hlt, -⟩ := creator_lt_remover hP hj
  obtain ⟨t1, t2, t3, t4⟩ := bit_tags hP hj
  have hcl := cls_le_one P j
  have hfC := first_storage P hj
  have hlC := last_storage P hP hj
  -- the number of levels between the two steps
  have hd := base_diff P (Nat.le_of_lt hlt)
  have hb := base_lt P hlt
  generalize hΔ : (base P (remover P j) - base P (creator P j)) / 170 = Δ at hd
  have hΔodd : Δ % 2 = 1 := by omega
  have hΔ1 : 1 ≤ Δ := by omega
  have hstart1 : pstart j (base P (creator P j)) 1 = lam j 3 (base P (creator P j) + 201) := by
    unfold pstart lam; rw [ite_eq_left (by omega)]; try omega
  have hstartE : pstart j (base P (creator P j)) (Δ + 1) =
      lam j 2 (base P (remover P j) + 340) := by
    unfold pstart lam; rw [ite_eq_right (by omega)]; try omega
  obtain ⟨v, v1, v2, v3, v4⟩ := part_of j (base P (creator P j)) Δ hΔ1 y (by omega) (by omega)
  -- the guard of part `v`
  obtain ⟨k', e', a1, a2, a3, a4⟩ := guard_at_level P (creator P j) (remover P j - creator P j - 1)
    v v1 (by rw [show creator P j + 1 + (remover P j - creator P j - 1) = remover P j by omega]; omega)
  obtain ⟨kk, hkk, hsig⟩ := guard_signal P (k' := k') (e' := e') (by omega) a3
  have hlev : (sigAt P kk).level =
      base P k' + 170 * (e' + 1) + (if e' = 0 then 186 else 184) := by
    rw [hsig]; simp [guard]
  have hallow : (sigAt P kk).allow = 0 := by rw [hsig]; rfl
  have hlo : (sigAt P kk).lo ≤ j := by
    rw [hsig]
    show Lb P (k' + 1) ≤ j
    have := Lb_mono P (show k' + 1 ≤ remover P j by omega)
    omega
  have hhi : j < (sigAt P kk).hi := by
    rw [hsig]
    show j < Rb P (k' + 1)
    have := Rb_mono P (show creator P j + 1 ≤ k' + 1 by omega)
    omega
  have hℓ : ((sigAt P kk).level : Int) = base P (creator P j) + 170 * v + 184 ∨
      ((sigAt P kk).level : Int) = base P (creator P j) + 170 * v + 186 := by
    rw [hlev]
    by_cases he : e' = 0
    · rw [ite_eq_left he]; right; omega
    · rw [ite_eq_right he]; left; omega
  -- the guard passes the stored bit without extra units
  have u0 := units_bounds hP T F (k := kk) (j := j) (q := 0) ⟨hkk, hlo, hhi, by omega⟩
  have u5 := units_bounds hP T F (k := kk) (j := j) (q := 5) ⟨hkk, hlo, hhi, by omega⟩
  rw [hallow] at u0 u5
  have R : ReadHyp P placed lab kk j 0 := ⟨hkk, hlo, hhi, by omega, by omega⟩
  have e0 : ((sigAt P kk).level : Int) + 27 * 0 = (sigAt P kk).level := by omega
  have hg := guard_good (base P (creator P j)) (cls P j) t3 v _ hℓ
  have hgood : GoodLevel ((sigAt P kk).level + 27 * 0) (cls P j) := by
    rw [e0]; exact hg.1
  -- the window of the guard lies in part `v`
  have hw := part_window j (base P (creator P j)) v _ hℓ
  -- in the window the storage stack is not in the middle gap
  have hnot : ¬ InGap placed lab j 2 (lam j 0 (sigAt P kk).level) := by
    intro hin
    have hr := (reading hP T F R hgood (y0 := lam j 0 (sigAt P kk).level) (Int.le_of_eq (by rw [e0]))
      (by rw [e0]; unfold lam; simp only [dq]; omega) (by omega) hin).2.1 rfl
    rw [e0] at hr
    exact hr.elim hg.2.1 hg.2.2
  -- the storage stack does not change its order with the markers `2` and `3` inside part `v`
  have hpres : ∀ z, pstart j (base P (creator P j)) v ≤ z → z < pstart j (base P (creator P j)) (v + 1) →
      ∀ q, q ≤ 5 → HasRect placed lab (.c j) z ∧ HasRect placed lab (.b (7 * j + q)) z := by
    intro z hz1 hz2 q hq
    have hp1 : pstart j (base P (creator P j)) 1 ≤ pstart j (base P (creator P j)) v := by
      rw [pstart_odd j _ (v := 1) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv
      · rw [pstart_even j _ hv]; unfold lam; simp only [dq]; omega
      · rw [pstart_odd j _ hv]; unfold lam; simp only [dq]; omega
    have hp2 : pstart j (base P (creator P j)) (v + 1) ≤ pstart j (base P (creator P j)) (Δ + 1) := by
      rw [pstart_even j _ (v := Δ + 1) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv
      · rw [pstart_odd j _ (v := v + 1) (by omega)]; unfold lam; simp only [dq]; push_cast; omega
      · rw [pstart_even j _ (v := v + 1) (by omega)]; unfold lam; simp only [dq]; push_cast; omega
    have hb3 : first P (.c j) ≤ z := by
      rw [hfC]; rw [hstart1] at hp1; unfold lam at hp1; simp only [dq] at hp1; omega
    have hb4 : z < last P (.c j) := by
      rw [hlC]; rw [hstartE] at hp2; unfold lam at hp2; simp only [dq] at hp2; omega
    obtain ⟨pc, pb⟩ := bit_present hP hj hb3 hb4 hq
    exact ⟨F.ex _ _ pc, F.ex _ _ pb⟩
  have hκ : (0 : Int) ≤ cls P j ∧ (cls P j : Int) ≤ 1 := by omega
  have const : ∀ z1 z2, pstart j (base P (creator P j)) v ≤ z1 → z1 ≤ z2 →
      z2 < pstart j (base P (creator P j)) (v + 1) →
      (InGap placed lab j 2 z1 ↔ InGap placed lab j 2 z2) := by
    intro z1 z2 hz1 hz12 hz2
    have o2 := order_const' T F (S := .b (7 * j + 2)) (S' := .c j) (by intro e; cases e) hz12
      (fun z h1 h2 => ⟨(hpres z (Int.le_trans hz1 h1) (Int.lt_of_le_of_lt h2 hz2) 2 (by omega)).2,
        (hpres z (Int.le_trans hz1 h1) (Int.lt_of_le_of_lt h2 hz2) 2 (by omega)).1⟩)
      (fun t h1 h2 => by
        rw [phase_marker P (by omega), phase_storage]
        simp only [Stk.kind, Kd.height, dq]
        by_cases hb : (t - (57402 * (j : Int) + 27567)) % 2126 = 0
        · right; intro hc
          exact part_no_line2 j _ (cls P j) t3 v t (Int.lt_of_le_of_lt hz1 h1)
            (Int.lt_of_le_of_lt h2 hz2) hb hc
        · left; exact hb)
    have o3 := order_const' T F (S := .c j) (S' := .b (7 * j + 3)) (by intro e; cases e) hz12
      (fun z h1 h2 => ⟨(hpres z (Int.le_trans hz1 h1) (Int.lt_of_le_of_lt h2 hz2) 3 (by omega)).1,
        (hpres z (Int.le_trans hz1 h1) (Int.lt_of_le_of_lt h2 hz2) 3 (by omega)).2⟩)
      (fun t h1 h2 => by
        rw [phase_marker P (by omega), phase_storage]
        simp only [Stk.kind, Kd.height, dq]
        by_cases hb : (t - (57402 * (j : Int) + 27621)) % 2126 = 0
        · left; intro hc
          exact part_no_line3 j _ (cls P j) t3 v t (Int.lt_of_le_of_lt hz1 h1)
            (Int.lt_of_le_of_lt h2 hz2) hb hc
        · right; exact hb)
    unfold InGap
    rw [show 7 * j + 2 + 1 = 7 * j + 3 from rfl, o2, o3]
  have hw1 := hw.1
  have hw2 : lam j 0 (sigAt P kk).level < pstart j (base P (creator P j)) (v + 1) := by
    have h5 := hw.2
    have : lam j 0 (sigAt P kk).level < lam j 5 (sigAt P kk).level := by
      unfold lam; simp only [dq]; omega
    omega
  rcases Int.le_total y (lam j 0 (sigAt P kk).level) with hy | hy
  · intro hin; exact hnot ((const y _ v3 hy hw2).mp hin)
  · intro hin; exact hnot ((const _ y (Int.le_of_lt hw1) hy v4).mpr hin)

/-! ## The side of a stored bit -/

theorem inGap0 (j : Nat) (y : Int) : InGap placed lab j 0 y ↔
    pos placed lab (.b (7 * j + 0)) y < pos placed lab (.c j) y ∧
      pos placed lab (.c j) y < pos placed lab (.b (7 * j + 1)) y := Iff.rfl

theorem inGap1 (j : Nat) (y : Int) : InGap placed lab j 1 y ↔
    pos placed lab (.b (7 * j + 1)) y < pos placed lab (.c j) y ∧
      pos placed lab (.c j) y < pos placed lab (.b (7 * j + 2)) y := Iff.rfl

theorem inGap2 (j : Nat) (y : Int) : InGap placed lab j 2 y ↔
    pos placed lab (.b (7 * j + 2)) y < pos placed lab (.c j) y ∧
      pos placed lab (.c j) y < pos placed lab (.b (7 * j + 3)) y := Iff.rfl

theorem inGap3 (j : Nat) (y : Int) : InGap placed lab j 3 y ↔
    pos placed lab (.b (7 * j + 3)) y < pos placed lab (.c j) y ∧
      pos placed lab (.c j) y < pos placed lab (.b (7 * j + 4)) y := Iff.rfl

theorem inGap4 (j : Nat) (y : Int) : InGap placed lab j 4 y ↔
    pos placed lab (.b (7 * j + 4)) y < pos placed lab (.c j) y ∧
      pos placed lab (.c j) y < pos placed lab (.b (7 * j + 5)) y := Iff.rfl

include hP T F in
/-- The positions of the markers and of the storage stack of a stored bit in a row. -/
theorem bit_pos {j : Nat} (hj : j < nBits P) {y : Int} (h : Present P (.c j) y) :
    pos placed lab (.b (7 * j + 0)) y < pos placed lab (.b (7 * j + 1)) y ∧
    pos placed lab (.b (7 * j + 1)) y < pos placed lab (.b (7 * j + 2)) y ∧
    pos placed lab (.b (7 * j + 2)) y < pos placed lab (.b (7 * j + 3)) y ∧
    pos placed lab (.b (7 * j + 3)) y < pos placed lab (.b (7 * j + 4)) y ∧
    pos placed lab (.b (7 * j + 4)) y < pos placed lab (.b (7 * j + 5)) y ∧
    pos placed lab (.b (7 * j + 0)) y < pos placed lab (.c j) y ∧
    pos placed lab (.c j) y < pos placed lab (.b (7 * j + 5)) y ∧
    pos placed lab (.c j) y ≠ pos placed lab (.b (7 * j + 1)) y ∧
    pos placed lab (.c j) y ≠ pos placed lab (.b (7 * j + 2)) y ∧
    pos placed lab (.c j) y ≠ pos placed lab (.b (7 * j + 3)) y ∧
    pos placed lab (.c j) y ≠ pos placed lab (.b (7 * j + 4)) y := by
  have hb : ∀ q, q ≤ 5 → HasRect placed lab (.b (7 * j + q)) y := fun q hq =>
    F.ex _ _ (markers_present hP hj h hq)
  have hc := F.ex _ _ h
  have ord : ∀ q, q < 5 →
      pos placed lab (.b (7 * j + q)) y < pos placed lab (.b (7 * j + (q + 1))) y := by
    intro q hq
    obtain ⟨a1, a2, a3⟩ := rectOf_spec (hb q (by omega))
    obtain ⟨b1, b2, b3⟩ := rectOf_spec (hb (q + 1) (by omega))
    have := F.order _ a1 _ b1 y a2 b2 (by rw [a3, b3]; simp only [StkLt]; omega)
    unfold pos; exact this
  obtain ⟨c1, c2, c3⟩ := rectOf_spec hc
  have betw : ∀ q, q ≤ 5 → (q = 0 → pos placed lab (.b (7 * j + q)) y < pos placed lab (.c j) y) ∧
      (q = 5 → pos placed lab (.c j) y < pos placed lab (.b (7 * j + q)) y) := by
    intro q hq
    obtain ⟨a1, a2, a3⟩ := rectOf_spec (hb q hq)
    have := F.between _ c1 _ a1 y j q c2 a2 c3 a3 hq
    unfold pos; exact this
  have ne : ∀ q, q ≤ 5 → pos placed lab (.c j) y ≠ pos placed lab (.b (7 * j + q)) y :=
    fun q hq => pos_ne T hc (hb q hq) (by intro e; cases e)
  exact ⟨ord 0 (by omega), ord 1 (by omega), ord 2 (by omega), ord 3 (by omega), ord 4 (by omega),
    (betw 0 (by omega)).1 rfl, (betw 5 (by omega)).2 rfl, ne 1 (by omega), ne 2 (by omega),
    ne 3 (by omega), ne 4 (by omega)⟩

include hP T F in
set_option linter.unusedVariables false in
/-- Outside the middle gap, the storage stack is on the right exactly if it stands to the right
of the marker `3`. -/
theorem onRight_iff {j : Nat} (hj : j < nBits P) {y : Int} (h : Present P (.c j) y)
    (hnf : ¬ InGap placed lab j 2 y) :
    OnRight placed lab j y ↔ Left placed lab (.b (7 * j + 3)) (.c j) y := by
  have hp := bit_pos hP T F hj h
  unfold OnRight Left
  rw [inGap3, inGap4]
  rw [inGap2] at hnf
  omega

include hP T F in
/-- **The side of a stored bit does not change**: from row to row in the rows from
`lam j 3 (T + 201)` to the row above `lam j 2 (T' + 340)`. -/
theorem side_step {j : Nat} (hj : j < nBits P) {y : Int}
    (h1 : lam j 3 (base P (creator P j) + 201) ≤ y)
    (h2 : y + 1 < lam j 2 (base P (remover P j) + 340)) :
    OnRight placed lab j y ↔ OnRight placed lab j (y + 1) := by
  have hfC := first_storage P hj
  have hlC := last_storage P hP hj
  have hb := base_lt P (creator_lt_remover hP hj).1
  have hy0 : first P (.c j) ≤ y := by rw [hfC]; unfold lam at h1; simp only [dq] at h1; omega
  have hy1 : y + 1 < last P (.c j) := by rw [hlC]; unfold lam at h2; simp only [dq] at h2; omega
  obtain ⟨pc0, pb20⟩ := bit_present hP hj hy0 (by omega) (q := 2) (by omega)
  obtain ⟨-, pb30⟩ := bit_present hP hj hy0 (by omega) (q := 3) (by omega)
  obtain ⟨pc1, pb21⟩ := bit_present hP hj (y := y + 1) (by omega) hy1 (q := 2) (by omega)
  obtain ⟨-, pb31⟩ := bit_present hP hj (y := y + 1) (by omega) hy1 (q := 3) (by omega)
  have nf0 := not_inF hP T F hj h1 (by omega)
  have nf1 := not_inF hP T F hj (y := y + 1) (by omega) h2
  rw [onRight_iff hP T F hj pc0 nf0, onRight_iff hP T F hj pc1 nf1]
  have p0 := bit_pos hP T F hj pc0
  have p1 := bit_pos hP T F hj pc1
  rw [inGap2] at nf0 nf1
  -- both markers `2` and `3` would have to end on line `y + 1`
  have hphase : (y + 1 - phase P (.b (7 * j + 2))) % ((Stk.b (7 * j + 2)).kind.height : Int) = 0 →
      (y + 1 - phase P (.b (7 * j + 3))) % ((Stk.b (7 * j + 3)).kind.height : Int) = 0 → False := by
    intro e2 e3
    rw [phase_marker P (by omega)] at e2 e3
    simp only [Stk.kind, Kd.height, dq] at e2 e3
    obtain ⟨w2, hw2⟩ := Int.dvd_of_emod_eq_zero e2
    obtain ⟨w3, hw3⟩ := Int.dvd_of_emod_eq_zero e3
    omega
  constructor
  · intro hl
    apply Classical.byContradiction
    intro hn
    have s3 := swap_succ T F (F.ex _ _ pb30) (F.ex _ _ pb31) (F.ex _ _ pc0) (F.ex _ _ pc1) hl hn
    have hl2 : Left placed lab (.b (7 * j + 2)) (.c j) y := by unfold Left at *; omega
    have hn2 : ¬ Left placed lab (.b (7 * j + 2)) (.c j) (y + 1) := by unfold Left at *; omega
    have s2 := swap_succ T F (F.ex _ _ pb20) (F.ex _ _ pb21) (F.ex _ _ pc0) (F.ex _ _ pc1) hl2 hn2
    exact hphase s2.1 s3.1
  · intro hl
    apply Classical.byContradiction
    intro hn
    have hl3 : Left placed lab (.c j) (.b (7 * j + 3)) y := by unfold Left at *; omega
    have hn3 : ¬ Left placed lab (.c j) (.b (7 * j + 3)) (y + 1) := by unfold Left at *; omega
    have s3 := swap_succ T F (F.ex _ _ pc0) (F.ex _ _ pc1) (F.ex _ _ pb30) (F.ex _ _ pb31) hl3 hn3
    have hl2 : Left placed lab (.c j) (.b (7 * j + 2)) y := by unfold Left at *; omega
    have hn2 : ¬ Left placed lab (.c j) (.b (7 * j + 2)) (y + 1) := by unfold Left at *; omega
    have s2 := swap_succ T F (F.ex _ _ pc0) (F.ex _ _ pc1) (F.ex _ _ pb20) (F.ex _ _ pb21) hl2 hn2
    exact hphase s2.2 s3.2

/-- The reference row of a stored bit: from this row on its side does not change until the
step that removes it. -/
def refRow (P : Plan) (j : Nat) : Int := lam j 3 (base P (creator P j) + 201)

include hP T F in
/-- **The lemma on sides**: in the rows from `lam j 3 (T + 201)` to the row above
`lam j 2 (T' + 340)` the storage stack is on the right exactly if it is on the right in the
first of these rows. -/
theorem side_const {j : Nat} (hj : j < nBits P) {y : Int} (h1 : refRow P j ≤ y)
    (h2 : y < lam j 2 (base P (remover P j) + 340)) :
    OnRight placed lab j y ↔ OnRight placed lab j (refRow P j) := by
  have key : ∀ n : Nat, refRow P j + n < lam j 2 (base P (remover P j) + 340) →
      (OnRight placed lab j (refRow P j + n) ↔ OnRight placed lab j (refRow P j)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [show refRow P j + ((n + 1 : Nat) : Int) = refRow P j + n + 1 by omega]
      rw [← side_step hP T F hj (y := refRow P j + n) (by unfold refRow at *; omega) (by omega)]
      exact ih (by omega)
  have := key (y - refRow P j).toNat (by omega)
  rwa [show refRow P j + ((y - refRow P j).toNat : Int) = y by omega] at this

include hP T F in
/-- **Near the step that creates it, the storage stack is in an inner gap**: on the rows from
`lam j 3 (T + 201)` to the row above `lam j 1 (T + 340)`. -/
theorem inner_new {j : Nat} (hj : j < nBits P) {y : Int}
    (h1 : lam j 3 (base P (creator P j) + 201) ≤ y)
    (h2 : y < lam j 1 (base P (creator P j) + 340)) :
    InGap placed lab j 1 y ∨ InGap placed lab j 3 y := by
  have hfC := first_storage P hj
  have hlC := last_storage P hP hj
  have hb := base_lt P (creator_lt_remover hP hj).1
  obtain ⟨-, -, t3, -⟩ := bit_tags hP hj
  have hcl := cls_le_one P j
  generalize hT : base P (creator P j) = TT at *
  have hy0 : first P (.c j) ≤ y := by rw [hfC]; unfold lam at h1; simp only [dq] at h1; omega
  have hy1 : y < last P (.c j) := by rw [hlC]; unfold lam at h2; simp only [dq] at h2; omega
  have hpres : ∀ q, q ≤ 5 → ∀ z, first P (.c j) ≤ z → z ≤ y →
      HasRect placed lab (.c j) z ∧ HasRect placed lab (.b (7 * j + q)) z := by
    intro q hq z hz1 hz2
    obtain ⟨a, b⟩ := bit_present hP hj hz1 (by omega) hq
    exact ⟨F.ex _ _ a, F.ex _ _ b⟩
  have nf := not_inF hP T F hj (y := y) (by rw [hT]; exact h1)
    (by unfold lam at *; simp only [dq] at *; omega)
  -- the order with the markers `1`, `3` and `4` in the first row of the storage stack
  obtain ⟨pc0, pb10⟩ := bit_present hP hj (y := first P (.c j)) (Int.le_refl _) (by omega)
    (q := 1) (by omega)
  obtain ⟨-, pb30⟩ := bit_present hP hj (y := first P (.c j)) (Int.le_refl _) (by omega)
    (q := 3) (by omega)
  obtain ⟨c1, c2, c3⟩ := rectOf_spec (F.ex _ _ pc0)
  obtain ⟨b1, b2, b3⟩ := rectOf_spec (F.ex _ _ pb10)
  obtain ⟨d1, d2, d3⟩ := rectOf_spec (F.ex _ _ pb30)
  have f1 := (F.topF _ c1 _ b1 j 1 c2 b2 c3 b3 (by omega)).1 (by omega)
  have f3 := (F.topF _ c1 _ d1 j 3 c2 d2 c3 d3 (by omega)).2 (by omega)
  have l1 : Left placed lab (.b (7 * j + 1)) (.c j) (first P (.c j)) := by unfold Left pos; exact f1
  have l3 : Left placed lab (.c j) (.b (7 * j + 3)) (first P (.c j)) := by unfold Left pos; exact f3
  -- the storage stack does not pass the marker `1`
  have o1 := order_const' T F (S := .b (7 * j + 1)) (S' := .c j) (by intro e; cases e) hy0
    (fun z h1 h2 => ⟨(hpres 1 (by omega) z h1 h2).2, (hpres 1 (by omega) z h1 h2).1⟩)
    (fun t ht1 ht2 => by
      rw [phase_marker P (by omega), phase_storage]
      simp only [Stk.kind, Kd.height]
      by_cases hbq : (t - (57402 * (j : Int) + dq 1)) % 2126 = 0
      · right; intro hc
        refine no_line_outer j 1 (by omega) (cls P j) TT ?_ t (first P (.c j)) y ?_ ?_ ht1 ht2 hbq hc
        · intro L hL; rw [ite_eq_left rfl] at hL; omega
        · rw [hfC]; simp only [dq]; omega
        · unfold lam at h2; simp only [dq] at *; omega
      · left; exact hbq)
  -- the row of the first line on which the storage stack can pass the marker `4`
  have hy4a : first P (.c j) ≤ lam j 4 (TT + 31) := by
    rw [hfC]; unfold lam; simp only [dq]; omega
  have hy4b : lam j 4 (TT + 31) ≤ y := by
    unfold lam at h1 ⊢; simp only [dq] at h1 ⊢; omega
  -- down to that row the storage stack does not pass the marker `3`
  have o3 := order_const' T F (S := .c j) (S' := .b (7 * j + 3)) (by intro e; cases e) hy4a
    (fun z h1 h2 => ⟨(hpres 3 (by omega) z h1 (by omega)).1, (hpres 3 (by omega) z h1 (by omega)).2⟩)
    (fun t ht1 ht2 => by
      rw [phase_marker P (by omega), phase_storage]
      simp only [Stk.kind, Kd.height]
      by_cases hbq : (t - (57402 * (j : Int) + dq 3)) % 2126 = 0
      · left; intro hc
        refine no_line_outer j 3 (by omega) (cls P j) (TT - 139) ?_ t (first P (.c j))
          (lam j 4 (TT + 31)) ?_ ?_ ht1 ht2 hbq hc
        · intro L hL; rw [ite_eq_right (by omega), ite_eq_left rfl] at hL; omega
        · rw [hfC]; simp only [dq]; omega
        · unfold lam; simp only [dq]; omega
      · right; exact hbq)
  have r3 := o3.mp l3
  have hp4 := bit_pos hP T F hj (y := lam j 4 (TT + 31))
    ⟨by unfold Stk.Valid; exact hj, hy4a, by omega⟩
  have l4 : Left placed lab (.c j) (.b (7 * j + 4)) (lam j 4 (TT + 31)) := by
    unfold Left at r3 ⊢; omega
  -- from that row on the storage stack does not pass the marker `4`
  have o4 := order_const' T F (S := .c j) (S' := .b (7 * j + 4)) (by intro e; cases e) hy4b
    (fun z h1 h2 => ⟨(hpres 4 (by omega) z (by omega) h2).1, (hpres 4 (by omega) z (by omega) h2).2⟩)
    (fun t ht1 ht2 => by
      rw [phase_marker P (by omega), phase_storage]
      simp only [Stk.kind, Kd.height]
      by_cases hbq : (t - (57402 * (j : Int) + dq 4)) % 2126 = 0
      · left; intro hc
        refine no_line_outer j 4 (by omega) (cls P j) (TT + 31) ?_ t (lam j 4 (TT + 31)) y ?_ ?_
          ht1 ht2 hbq hc
        · intro L hL; rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hL; omega
        · unfold lam; exact Int.le_refl _
        · unfold lam at h2; simp only [dq] at *; omega
      · right; exact hbq)
  have r1 := o1.mp l1
  have r4 := o4.mp l4
  have hp := bit_pos hP T F hj ⟨by unfold Stk.Valid; exact hj, hy0, hy1⟩
  unfold Left at r1 r4
  rw [inGap1, inGap3]
  rw [inGap2] at nf
  omega

include hP T F in
/-- **Near the step that removes it, the storage stack is in an inner gap**: on the rows from
`lam j 4 (T' + 201)` to the row above `lam j 2 (T' + 340)`. -/
theorem inner_old {j : Nat} (hj : j < nBits P) {y : Int}
    (h1 : lam j 4 (base P (remover P j) + 201) ≤ y)
    (h2 : y < lam j 2 (base P (remover P j) + 340)) :
    InGap placed lab j 1 y ∨ InGap placed lab j 3 y := by
  have hfC := first_storage P hj
  have hlC := last_storage P hP hj
  have hb := base_lt P (creator_lt_remover hP hj).1
  obtain ⟨-, -, t3, t4⟩ := bit_tags hP hj
  have hcl := cls_le_one P j
  have nf := not_inF hP T F hj (y := y) (by unfold lam at *; simp only [dq] at *; omega) h2
  generalize hT' : base P (remover P j) = TT at *
  have hy0 : first P (.c j) ≤ y := by rw [hfC]; unfold lam at h1; simp only [dq] at h1; omega
  have hy1 : y < last P (.c j) - 1 := by rw [hlC]; unfold lam at h2; simp only [dq] at h2; omega
  have hpres : ∀ q, q ≤ 5 → ∀ z, y ≤ z → z ≤ last P (.c j) - 1 →
      HasRect placed lab (.c j) z ∧ HasRect placed lab (.b (7 * j + q)) z := by
    intro q hq z hz1 hz2
    obtain ⟨a, b⟩ := bit_present hP hj (y := z) (by omega) (by omega) hq
    exact ⟨F.ex _ _ a, F.ex _ _ b⟩
  -- the order with the markers `1` and `4` in the last row of the storage stack
  obtain ⟨pc0, pb10⟩ := bit_present hP hj (y := last P (.c j) - 1) (by omega) (by omega)
    (q := 1) (by omega)
  obtain ⟨-, pb40⟩ := bit_present hP hj (y := last P (.c j) - 1) (by omega) (by omega)
    (q := 4) (by omega)
  obtain ⟨c1, c2, c3⟩ := rectOf_spec (F.ex _ _ pc0)
  obtain ⟨b1, b2, b3⟩ := rectOf_spec (F.ex _ _ pb10)
  obtain ⟨d1, d2, d3⟩ := rectOf_spec (F.ex _ _ pb40)
  have f1 := (F.botF _ c1 _ b1 j 1 c2 b2 c3 b3 (by omega)).1 (by omega)
  have f4 := (F.botF _ c1 _ d1 j 4 c2 d2 c3 d3 (by omega)).2 (by omega)
  have l1 : Left placed lab (.b (7 * j + 1)) (.c j) (last P (.c j) - 1) := by
    unfold Left pos; exact f1
  have l4 : Left placed lab (.c j) (.b (7 * j + 4)) (last P (.c j) - 1) := by
    unfold Left pos; exact f4
  have o1 := order_const' T F (S := .b (7 * j + 1)) (S' := .c j) (by intro e; cases e)
    (a := y) (b := last P (.c j) - 1) (by omega)
    (fun z h1 h2 => ⟨(hpres 1 (by omega) z h1 h2).2, (hpres 1 (by omega) z h1 h2).1⟩)
    (fun t ht1 ht2 => by
      rw [phase_marker P (by omega), phase_storage]
      simp only [Stk.kind, Kd.height]
      by_cases hbq : (t - (57402 * (j : Int) + dq 1)) % 2126 = 0
      · right; intro hc
        refine no_line_outer j 1 (by omega) (cls P j) (TT + 170) ?_ t y (last P (.c j) - 1) ?_ ?_
          ht1 ht2 hbq hc
        · intro L hL; rw [ite_eq_left rfl] at hL; omega
        · unfold lam at h1; simp only [dq] at *; omega
        · rw [hlC]; simp only [dq]; omega
      · left; exact hbq)
  have o4 := order_const' T F (S := .c j) (S' := .b (7 * j + 4)) (by intro e; cases e)
    (a := y) (b := last P (.c j) - 1) (by omega)
    (fun z h1 h2 => ⟨(hpres 4 (by omega) z h1 h2).1, (hpres 4 (by omega) z h1 h2).2⟩)
    (fun t ht1 ht2 => by
      rw [phase_marker P (by omega), phase_storage]
      simp only [Stk.kind, Kd.height]
      by_cases hbq : (t - (57402 * (j : Int) + dq 4)) % 2126 = 0
      · left; intro hc
        refine no_line_outer j 4 (by omega) (cls P j) (TT + 201) ?_ t y (last P (.c j) - 1) ?_ ?_
          ht1 ht2 hbq hc
        · intro L hL; rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hL; omega
        · unfold lam at h1; simp only [dq] at *; omega
        · rw [hlC]; simp only [dq]; omega
      · right; exact hbq)
  have r1 := o1.mpr l1
  have r4 := o4.mpr l4
  have hp := bit_pos hP T F hj ⟨by unfold Stk.Valid; exact hj, hy0, by omega⟩
  unfold Left at r1 r4
  rw [inGap1, inGap3]
  rw [inGap2] at nf
  omega

end

end Tiling.Sq3
