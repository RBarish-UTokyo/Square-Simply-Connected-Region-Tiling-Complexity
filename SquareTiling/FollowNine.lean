module

public import SquareTiling.FollowContig
import Lean.Elab.Tactic.Omega

/-!
# Runs contain at most one stack of each kind, and ordinary blocks

A run of a line `t` (squares of row `t - 1` that end on `t`, side by side without a gap)
contains at most one square of each kind: two of one kind would contain two that are
consecutive among the present stacks of their kind, in one zone, hence consecutive in the order
of their kind or separated only by a bridge that has ended, and such stacks never end on a
common line (`no_two_ending`). Consequently, in a
block of a line in which the region does not change, no stack ends and no stack begins, the
squares that begin on `t` have the kinds of those that end there (`ordinary_block`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- A square with a correct label ends on a line of its stack. -/
theorem line_end {P : Plan} {L : List PRect} {t : Int} (T : Tiles (region P) L)
    (I : Inv P L (t - 1)) {r : PRect} (hr : r ∈ L) (hc : r.Covers (t - 1))
    (he : r.y + r.h = t) :
    (t - phase P (labOf P L r)) % ((labOf P L r).kind.height : Int) = 0 := by
  have hl := (I.line r hr hc).1
  have hk := (I.row.rank r hr hc).kind
  have hs := (T.size r hr).2
  rw [← hk] at hs
  rw [← he, hs]
  have : r.y + ((labOf P L r).kind.height : Int) - phase P (labOf P L r) =
      (r.y - phase P (labOf P L r)) + ((labOf P L r).kind.height : Int) := by omega
  rw [this, Int.add_emod_right]
  exact hl

/-- The zone of a cell of a row decides the zone of the stack of the square that covers it,
and two cells of one row without a column outside the region between them lie in one zone. -/
theorem same_zone {P : Plan} (hP : Valid P) {L : List PRect} {y : Int} (I : Inv P L y)
    {r1 r3 : PRect} (h1 : r1 ∈ L) (h3 : r3 ∈ L) (c1 : r1.Covers y) (c3 : r3.Covers y)
    (hlt : r1.x < r3.x) (hreg : ∀ z, r1.x ≤ z → z ≤ r3.x → region P (z, y)) :
    (IsMain P y (labOf P L r1) ∧ IsMain P y (labOf P L r3)) ∨
    (IsLower P y (labOf P L r1) ∧ IsLower P y (labOf P L r3)) ∨
    (IsUpper P y (labOf P L r1) ∧ IsUpper P y (labOf P L r3)) := by
  have z1 := zone (hreg r1.x (Int.le_refl _) (by omega))
  have z3 := zone (hreg r3.x (by omega) (Int.le_refl _))
  -- a column outside the region between two zones
  have hole : ∀ z, r1.x ≤ z → z ≤ r3.x → (z = mainL P y - 1 ∨ z = mainR P y) →
      mainL P y + 13436 ≤ mainR P y → False := by
    intro z hz1 hz2 hz hm
    rcases zone (hreg z hz1 hz2) with ⟨_, h⟩ | ⟨_, h1, h2⟩ | ⟨_, h⟩ <;> omega
  have hmain : ∀ i i', i < P.length → splitLine P i' ≤ y → y < joinLine P i →
      mainL P y + 13436 ≤ mainR P y := by
    intro i i' hi h1 h2
    have := main_of_lower_upper hP hi h1 h2
    exact mainL_lt_mainR hP this.1 this.2
  rcases z1 with ⟨l1, x1⟩ | ⟨m1, x1, x1'⟩ | ⟨u1, x1⟩ <;>
    rcases z3 with ⟨l3, x3⟩ | ⟨m3, x3, x3'⟩ | ⟨u3, x3⟩
  · exact Or.inr (Or.inl ⟨lab_lower hP I h1 c1 l1, lab_lower hP I h3 c3 l3⟩)
  · exfalso
    exact hole (mainL P y - 1) (by omega) (by omega) (Or.inl rfl)
      (mainL_lt_mainR hP m3.1 m3.2.1)
  · exfalso
    obtain ⟨i, e, q, hi, -, -, -, -, -, -, hy2⟩ := u3
    obtain ⟨i', -, -, -, -, -, -, -, -, hy1', -⟩ := l1
    have hm := hmain i i' hi hy1' hy2
    exact hole (mainL P y - 1) (by omega) (by omega) (Or.inl rfl) hm
  · exfalso; omega
  · exact Or.inl ⟨lab_main hP I h1 c1 x1 x1', lab_main hP I h3 c3 x3 x3'⟩
  · exfalso
    exact hole (mainR P y) (by omega) (by omega) (Or.inr rfl)
      (mainL_lt_mainR hP m1.1 m1.2.1)
  · exfalso
    obtain ⟨i, e, q, hi, -, -, -, -, -, -, hy2⟩ := u1
    obtain ⟨i', -, -, -, -, -, -, -, -, hy1', -⟩ := l3
    have hm := hmain i i' hi hy1' hy2
    omega
  · exfalso
    have := mainL_lt_mainR hP m3.1 m3.2.1
    omega
  · exact Or.inr (Or.inr ⟨lab_upper hP I h1 c1 u1, lab_upper hP I h3 c3 u3⟩)

/-- **A run contains at most one stack of each kind.** -/
theorem no_two_ending {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {r1 r2 : PRect} (h1 : r1 ∈ L) (h2 : r2 ∈ L)
    (c1 : r1.Covers (t - 1)) (c2 : r2.Covers (t - 1)) (e1 : r1.y + r1.h = t)
    (hk : kindOf r1 = kindOf r2) (hlt : r1.x < r2.x)
    (hrun : ∀ z, r1.x ≤ z → z ≤ r2.x → region P (z, t - 1) ∧
      ∀ r ∈ L, r.Covers (t - 1) → r.x ≤ z → z < r.x + r.w → r.y + r.h = t) : False := by
  have hi12 := cntLeft_lt h1 c1 rfl (show r1.x < r2.x from hlt)
  have hrow := cntLeft_le_row L (t - 1) (kindOf r1) r2.x
  obtain ⟨r3, h3, c3, k3, i3⟩ := exists_rank D (t - 1) (kindOf r1)
    (i := cntLeft L (t - 1) (kindOf r1) r1.x + 1) (by
      have := cntLeft_lt h2 c2 hk.symm (show r2.x < r2.x + 1 by omega)
      have := cntLeft_le_row L (t - 1) (kindOf r1) (r2.x + 1)
      omega)
  have x13 : r1.x < r3.x := by
    apply Classical.byContradiction
    intro hge
    have := cntLeft_mono L (t - 1) (kindOf r1) (show r3.x ≤ r1.x by omega)
    omega
  have x32 : r3.x ≤ r2.x := by
    apply Classical.byContradiction
    intro hgt
    have := cntLeft_lt h2 c2 hk.symm (show r2.x < r3.x by omega)
    omega
  have e3 : r3.y + r3.h = t := by
    have hw := D.wpos r3 h3
    exact (hrun r3.x (by omega) x32).2 r3 h3 c3 (Int.le_refl _) (by omega)
  have hz := same_zone hP I h1 h3 c1 c3 x13 (fun z hz1 hz2 => (hrun z hz1 (by omega)).1)
  -- the labels are consecutive present stacks
  have rk1 := I.row.rank r1 h1 c1
  have rk3 := I.row.rank r3 h3 c3
  unfold RankOK at rk1 rk3
  rw [k3, i3] at rk3
  have hS13 := (idx_lt_iff (expK_sorted P (t - 1) _) rk1 rk3).mp (by omega)
  have hnone : ∀ S2, StkLt (labOf P L r1) S2 → StkLt S2 (labOf P L r3) →
      (∀ n, S2 = .b n → n % 7 ≠ 6) → False := by
    intro S2 a b hnb
    have hv3 := (rk3 |> fun h => (mem_expK.mp (List.mem_iff_getElem?.mpr ⟨_, h⟩)).2.1)
    have hp : Present P S2 (t - 1) := by
      rcases contig hP a b hv3 hz with hp | ⟨n, hn, h6⟩
      · exact hp
      · exact absurd h6 (hnb n hn)
    have hm : S2 ∈ expK P (t - 1) (kindOf r1) :=
      mem_expK.mpr ⟨by rw [← StkLt.kind a, RankOK.kind (I.row.rank r1 h1 c1)], hp⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    have := (idx_lt_iff (expK_sorted P (t - 1) _) rk1 hj).mpr a
    have := (idx_lt_iff (expK_sorted P (t - 1) _) hj rk3).mpr b
    omega
  have l1 := line_end T I h1 c1 e1
  have l3 := line_end T I h3 c3 e3
  have hv3 : (labOf P L r3).Valid P :=
    (mem_expK.mp (List.mem_iff_getElem?.mpr ⟨_, rk3⟩)).2.1
  have hv1 : (labOf P L r1).Valid P :=
    (mem_expK.mp (List.mem_iff_getElem?.mpr ⟨_, rk1⟩)).2.1
  revert hS13 hnone l1 l3 hv3 hv1
  generalize labOf P L r1 = S1
  generalize labOf P L r3 = S3
  intro hS13 hnone l1 l3 hv3 hv1
  cases S1 <;> cases S3 <;> simp only [StkLt] at hS13
  case b.b n1 n3 =>
    by_cases hn : n3 = n1 + 1
    · subst hn
      exact consec_b P n1 t l1 l3
    · -- the stack between the two is a bridge of a lower branch
      have h5 : n1 % 7 = 5 := by
        apply Classical.byContradiction
        intro hne
        exact hnone (.b (n1 + 1)) (by simp only [StkLt]; omega) (by simp only [StkLt]; omega)
          (fun n hn => by cases hn; omega)
      have hn2 : n3 = n1 + 2 := by
        apply Classical.byContradiction
        intro hne
        exact hnone (.b (n1 + 2)) (by simp only [StkLt]; omega) (by simp only [StkLt]; omega)
          (fun n hn => by cases hn; omega)
      subst hn2
      exact consec_b5 P n1 h5 t l1 l3
  case c.c j1 j3 =>
    have hn : j3 = j1 + 1 := by
      apply Classical.byContradiction
      intro hne
      exact hnone (.c (j1 + 1)) (by simp only [StkLt]; omega) (by simp only [StkLt]; omega)
        (fun n hn => by cases hn)
    subst hn
    exact consec_c P j1 t l1 l3
  case a.a k1 k3 =>
    have hn : k1 = k3 + 1 := by
      apply Classical.byContradiction
      intro hne
      exact hnone (.a (k3 + 1)) (by simp only [StkLt]; omega) (by simp only [StkLt]; omega)
        (fun n hn => by cases hn)
    subst hn
    unfold Stk.Valid at hv1
    exact consec_a P (k := k3) hv1 t l3 l1

end Tiling.Sq3
