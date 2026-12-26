module

public import SquareTiling.Sides
import Lean.Elab.Tactic.Omega

/-!
# Rotation, duplication and match

The side of a stored bit is the side of its storage stack in its reference row; by the lemma
on sides it is the same in all rows until the step that removes the stored bit.

* Rotation and duplication: every stored bit that the step creates is on the other side than
  the stored bit that it removes (`rot_sides`). One of the two signals of the step can pass
  the removed stored bit without an extra unit only if the storage stack is on the other side
  of the inner gaps than the one it reads; hence it takes its extra unit at the removed stored
  bit and passes the new stored bits with one extra unit, which reads the opposite side.
* Match: at least one of the removed stored bits is on the wanted side (`match_side`): at
  every stored bit on the other side the signal of the step needs an extra unit, and it has
  one unit less than the number of removed stored bits.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

section

variable {P : Plan} {placed : List PRect} {lab : PRect → Stk}
variable (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)

/-- A signal of a step is a signal of the plan. -/
theorem stepSig_index (P : Plan) {i : Nat} (hi : i < P.length) {s : Signal}
    (hs : s ∈ stepSigs P i) : ∃ k, k < nSigs P ∧ sigAt P k = s := by
  have hm := stepSig_mem P i hi s hs
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hm
  have hlt : k < nSigs P := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨k, hlt, ?_⟩
  unfold sigAt
  rw [hk]
  rfl

include hP T F in
/-- In an inner gap the storage stack is on the right exactly in the inner gap on the right. -/
theorem inGap1_not_right {j : Nat} (hj : j < nBits P) {y : Int} (h : Present P (.c j) y)
    (h1 : InGap placed lab j 1 y) : ¬ OnRight placed lab j y := by
  have hp := bit_pos hP T F hj h
  unfold OnRight
  rw [inGap3, inGap4]
  rw [inGap1] at h1
  omega

/-- The rows of the window of a signal at a stored bit. -/
theorem window_row (j : Nat) (v : Int) : lam j 0 v < lam j 5 v := by
  unfold lam; simp only [dq]; omega

include hP T F in
/-- **The gap of a removed stored bit** in the first row in which a signal of the removing step
passes it: the inner gap on the left if the stored bit is on the left, and the inner gap on
the right if it is on the right. -/
theorem removed_gap {i j : Nat} (hj : j < nBits P) (hr : remover P j = i) {v : Int}
    (hv : (base P i : Int) + 219 ≤ v ∧ v ≤ base P i + 321) :
    (InGap placed lab j 1 (lam j 0 v) ∧ ¬ OnRight placed lab j (refRow P j)) ∨
      (InGap placed lab j 3 (lam j 0 v) ∧ OnRight placed lab j (refRow P j)) := by
  have hc := creator_lt_remover hP hj
  have hb := base_lt P hc.1
  rw [hr] at hc hb
  have hin := inner_old hP T F hj (y := lam j 0 v) (by rw [hr]; unfold lam; simp only [dq]; omega)
    (by rw [hr]; unfold lam; simp only [dq]; omega)
  have hs := side_const hP T F hj (y := lam j 0 v) (by unfold refRow lam; simp only [dq]; omega)
    (by rw [hr]; unfold lam; simp only [dq]; omega)
  have hpres : Present P (.c j) (lam j 0 v) := by
    refine ⟨by unfold Stk.Valid; exact hj, ?_, ?_⟩
    · rw [first_storage P hj]; unfold lam; simp only [dq]; omega
    · rw [last_storage P hP hj, hr]; unfold lam; simp only [dq]; omega
  rcases hin with h1 | h3
  · left
    exact ⟨h1, fun h => inGap1_not_right hP T F hj hpres h1 (hs.mpr h)⟩
  · right
    exact ⟨h3, hs.mp (Or.inl h3)⟩

include hP T F in
/-- **The gap of a new stored bit** in the first row in which a signal of the creating step
passes it. -/
theorem new_gap {i j : Nat} (hj : j < nBits P) (hc : creator P j = i) {v : Int}
    (hv : (base P i : Int) + 219 ≤ v ∧ v ≤ base P i + 321) :
    (InGap placed lab j 1 (lam j 0 v) ∧ ¬ OnRight placed lab j (refRow P j)) ∨
      (InGap placed lab j 3 (lam j 0 v) ∧ OnRight placed lab j (refRow P j)) := by
  have hcr := creator_lt_remover hP hj
  have hb := base_lt P hcr.1
  rw [hc] at hcr hb
  have hin := inner_new hP T F hj (y := lam j 0 v) (by rw [hc]; unfold lam; simp only [dq]; omega)
    (by rw [hc]; unfold lam; simp only [dq]; omega)
  have hs := side_const hP T F hj (y := lam j 0 v) (by unfold refRow lam; rw [hc]; simp only [dq]; omega)
    (by unfold lam; simp only [dq]; omega)
  have hpres : Present P (.c j) (lam j 0 v) := by
    refine ⟨by unfold Stk.Valid; exact hj, ?_, ?_⟩
    · rw [first_storage P hj, hc]; unfold lam; simp only [dq]; omega
    · rw [last_storage P hP hj]; unfold lam; simp only [dq]; omega
  rcases hin with h1 | h3
  · left
    exact ⟨h1, fun h => inGap1_not_right hP T F hj hpres h1 (hs.mpr h)⟩
  · right
    exact ⟨h3, hs.mp (Or.inl h3)⟩

include hP T F in
/-- Extra units do not decrease along the markers of a route. -/
theorem units_le_of {k j q j' q' : Nat} (hr : OnRoute P k j q) (hr' : OnRoute P k j' q')
    (hle : 6 * j + q ≤ 6 * j' + q') :
    units P placed lab k j q ≤ units P placed lab k j' q' := by
  have hm := units_mono hP T F hr.1 (m := 6 * j + q) (by have := hr.2.1; have := hr.2.2.2; omega)
    (6 * j' + q') hle (by have := hr'.2.2.1; have := hr'.2.2.2; omega)
  have d1 : (6 * j + q) / 6 = j ∧ (6 * j + q) % 6 = q := by have := hr.2.2.2; omega
  have d2 : (6 * j' + q') / 6 = j' ∧ (6 * j' + q') % 6 = q' := by have := hr'.2.2.2; omega
  rw [d1.1, d1.2, d2.1, d2.2] at hm
  exact hm

/-- The facts about a step that removes one stored bit and creates one or two: the removed
stored bit is the first of the string, and the new ones follow the string. -/
theorem rot_facts (hP : Valid P) {i : Nat} (hi : i < P.length) {κd : Kind} {τ : Bool}
    (hk : P[i]? = some ⟨κd, τ⟩) (hκ : κd = .rot ∨ κd = .dup) {j1 : Nat}
    (h1 : Rb P i ≤ j1) (h2 : j1 < Rb P (i + 1)) :
    1 ≤ i ∧ Lb P (i + 1) = Lb P i + 1 ∧ Lb P i < Rb P i ∧ Lb P i < nBits P ∧ j1 < nBits P ∧
      remover P (Lb P i) = i ∧ creator P j1 = i ∧ tagAt P i = τ.toNat := by
  have hi1 : 1 ≤ i := by
    apply Nat.pos_of_ne_zero
    intro h0; subst h0
    rw [hP.head] at hk
    cases hk
    rcases hκ with h | h <;> cases h
  have hrem : remAt P i = 1 := by
    rw [remAt_of_get hk]; rcases hκ with rfl | rfl <;> rfl
  have hL : Lb P (i + 1) = Lb P i + 1 := by rw [Lb_succ, hrem]
  have hne := hP.lb_lt_rb hi1 hi
  have hRm := Rb_mono P (show i + 1 ≤ P.length by omega)
  have hRi := Rb_mono P (show i ≤ i + 1 by omega)
  refine ⟨hi1, hL, hne, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nBits; omega
  · unfold nBits; omega
  · exact remover_eq P hi (Nat.le_refl _) (by omega)
  · exact creator_eq P hi h1 h2
  · exact tagAt_of_get hk

include hP T F in
/-- **Rotation and duplication**: every stored bit that the step creates is on the other side
than the stored bit that it removes. -/
theorem rot_sides {i : Nat} (hi : i < P.length) {κd : Kind} {τ : Bool}
    (hk : P[i]? = some ⟨κd, τ⟩) (hκ : κd = .rot ∨ κd = .dup) {j1 : Nat}
    (h1 : Rb P i ≤ j1) (h2 : j1 < Rb P (i + 1)) :
    OnRight placed lab j1 (refRow P j1) ↔ ¬ OnRight placed lab (Lb P i) (refRow P (Lb P i)) := by
  obtain ⟨hi1, hL, hne, hj0, hj1, hr0, hc1, htag⟩ := rot_facts hP hi hk hκ h1 h2
  obtain ⟨-, k0, -, -⟩ := bit_tags hP hj0
  obtain ⟨c1, -, -, -⟩ := bit_tags hP hj1
  rw [hr0] at k0
  rw [hc1] at c1
  have hbase : (base P i : Int) = 170 * (6 * i + tagAt P i) := by unfold base; omega
  have ht := tagAt_le P i
  -- the two signals of the step
  have hsig : stepSigs P i = [⟨base P i + 220, 1, Lb P i, Rb P (i + 1)⟩,
      ⟨base P i + 294, 1, Lb P i, Rb P (i + 1)⟩] := by
    rcases hκ with rfl | rfl
    · exact stepSigs_rot hk
    · exact stepSigs_dup hk
  obtain ⟨k1, hk1, hs1⟩ := stepSig_index P hi (s := ⟨base P i + 220, 1, Lb P i, Rb P (i + 1)⟩)
    (by rw [hsig]; simp)
  obtain ⟨k2, hk2, hs2⟩ := stepSig_index P hi (s := ⟨base P i + 294, 1, Lb P i, Rb P (i + 1)⟩)
    (by rw [hsig]; simp)
  have hRi := Rb_mono P (show i ≤ i + 1 by omega)
  have route : ∀ kk, (sigAt P kk).lo = Lb P i → (sigAt P kk).hi = Rb P (i + 1) → kk < nSigs P →
      (∀ q, q ≤ 5 → OnRoute P kk (Lb P i) q) ∧ (∀ q, q ≤ 5 → OnRoute P kk j1 q) := by
    intro kk hlo hhi hkk
    exact ⟨fun q hq => ⟨hkk, by rw [hlo]; exact Nat.le_refl _, by rw [hhi]; omega, hq⟩,
      fun q hq => ⟨hkk, by rw [hlo]; omega, by rw [hhi]; exact h2, hq⟩⟩
  obtain ⟨r10, r11⟩ := route k1 (by rw [hs1]) (by rw [hs1]) hk1
  obtain ⟨r20, r21⟩ := route k2 (by rw [hs2]) (by rw [hs2]) hk2
  have a1 : (sigAt P k1).allow = 1 := by rw [hs1]
  have a2 : (sigAt P k2).allow = 1 := by rw [hs2]
  have lev1 : (sigAt P k1).level = base P i + 220 := by rw [hs1]
  have lev2 : (sigAt P k2).level = base P i + 294 := by rw [hs2]
  -- extra units: at most one at each marker
  have bnd : ∀ kk, (∀ q, q ≤ 5 → OnRoute P kk (Lb P i) q) → (∀ q, q ≤ 5 → OnRoute P kk j1 q) →
      (sigAt P kk).allow = 1 → units P placed lab kk (Lb P i) 5 = 1 →
      units P placed lab kk j1 0 = 1 ∧ units P placed lab kk j1 5 = 1 := by
    intro kk ra rb ha he
    have m1 := units_le_of hP T F (ra 5 (by omega)) (rb 0 (by omega)) (by omega)
    have m2 := units_le_of hP T F (rb 0 (by omega)) (rb 5 (by omega)) (by omega)
    have b2 := units_bounds hP T F (rb 5 (by omega))
    rw [ha] at b2
    push_cast at b2
    omega
  have zero : ∀ kk, (∀ q, q ≤ 5 → OnRoute P kk (Lb P i) q) → (sigAt P kk).allow = 1 →
      units P placed lab kk (Lb P i) 5 ≠ 1 →
      units P placed lab kk (Lb P i) 0 = 0 ∧ units P placed lab kk (Lb P i) 5 = 0 := by
    intro kk ra ha hne1
    have m1 := units_le_of hP T F (ra 0 (by omega)) (ra 5 (by omega)) (by omega)
    have b0 := units_bounds hP T F (ra 0 (by omega))
    have b5 := units_bounds hP T F (ra 5 (by omega))
    rw [ha] at b0 b5
    push_cast at b0 b5
    omega
  by_cases hside : OnRight placed lab (Lb P i) (refRow P (Lb P i))
  · -- the removed stored bit is on the right: the second signal reads it
    have e5 : units P placed lab k2 (Lb P i) 5 = 1 := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨z0, z5⟩ := zero k2 r20 a2 hn
      have R : ReadHyp P placed lab k2 (Lb P i) 0 := ⟨hk2, (r20 0 (by omega)).2.1,
        (r20 0 (by omega)).2.2.1, z0, z5⟩
      have hg := removed_gap hP T F hj0 hr0 (v := (sigAt P k2).level + 27 * 0)
        (by rw [lev2]; omega)
      rcases hg with ⟨_, hn'⟩ | ⟨h3, _⟩
      · exact hn' hside
      · have hgood : GoodLevel ((sigAt P k2).level + 27 * 0) (cls P (Lb P i)) := by
          unfold GoodLevel; rw [lev2]; omega
        have := (reading hP T F R hgood (Int.le_refl _) (window_row _ _) (by omega) h3).2.2 rfl
        rw [lev2] at this
        omega
    obtain ⟨u0, u5⟩ := bnd k2 r20 r21 a2 e5
    have R : ReadHyp P placed lab k2 j1 1 := ⟨hk2, (r21 0 (by omega)).2.1,
      (r21 0 (by omega)).2.2.1, u0, u5⟩
    have hg := new_gap hP T F hj1 hc1 (v := (sigAt P k2).level + 27 * 1)
      (by rw [lev2]; omega)
    rcases hg with ⟨_, hn'⟩ | ⟨h3, _⟩
    · exact ⟨fun h => absurd h hn', fun h => absurd hside h⟩
    · have hgood : GoodLevel ((sigAt P k2).level + 27 * 1) (cls P j1) := by
        unfold GoodLevel; rw [lev2]; omega
      have := (reading hP T F R hgood (Int.le_refl _) (window_row _ _) (by omega) h3).2.2 rfl
      rw [lev2] at this
      omega
  · -- the removed stored bit is on the left: the first signal reads it
    have e5 : units P placed lab k1 (Lb P i) 5 = 1 := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨z0, z5⟩ := zero k1 r10 a1 hn
      have R : ReadHyp P placed lab k1 (Lb P i) 0 := ⟨hk1, (r10 0 (by omega)).2.1,
        (r10 0 (by omega)).2.2.1, z0, z5⟩
      have hg := removed_gap hP T F hj0 hr0 (v := (sigAt P k1).level + 27 * 0)
        (by rw [lev1]; omega)
      rcases hg with ⟨h1', _⟩ | ⟨_, hs'⟩
      · have hgood : GoodLevel ((sigAt P k1).level + 27 * 0) (cls P (Lb P i)) := by
          unfold GoodLevel; rw [lev1]; omega
        have := (reading hP T F R hgood (Int.le_refl _) (window_row _ _) (by omega) h1').1 rfl
        rw [lev1] at this
        omega
      · exact hside hs'
    obtain ⟨u0, u5⟩ := bnd k1 r10 r11 a1 e5
    have R : ReadHyp P placed lab k1 j1 1 := ⟨hk1, (r11 0 (by omega)).2.1,
      (r11 0 (by omega)).2.2.1, u0, u5⟩
    have hg := new_gap hP T F hj1 hc1 (v := (sigAt P k1).level + 27 * 1)
      (by rw [lev1]; omega)
    rcases hg with ⟨h1', _⟩ | ⟨_, hr'⟩
    · have hgood : GoodLevel ((sigAt P k1).level + 27 * 1) (cls P j1) := by
        unfold GoodLevel; rw [lev1]; omega
      have := (reading hP T F R hgood (Int.le_refl _) (window_row _ _) (by omega) h1').1 rfl
      rw [lev1] at this
      omega
    · exact ⟨fun _ => hside, fun _ => hr'⟩

include hP T F in
/-- **Match**: at least one of the stored bits that a match step removes is on the wanted
side, which is the right exactly if the bit of the step equals its tag. -/
theorem match_side {i : Nat} (hi : i < P.length) {long β τ : Bool}
    (hk : P[i]? = some ⟨.mat long β, τ⟩) :
    ∃ m, m < blockLen long ∧
      (OnRight placed lab (Lb P i + m) (refRow P (Lb P i + m)) ↔ β = τ) := by
  have hi1 : 1 ≤ i := by
    apply Nat.pos_of_ne_zero
    intro h0; subst h0
    rw [hP.head] at hk
    cases hk
  have hrem : remAt P i = blockLen long := by rw [remAt_of_get hk]; rfl
  have hfit := hP.fits i hi
  have hL : Lb P (i + 1) = Lb P i + blockLen long := by rw [Lb_succ, hrem]
  have hRi := Rb_mono P (show i ≤ i + 1 by omega)
  have hRm := Rb_mono P (show i + 1 ≤ P.length by omega)
  have hk2 : 2 ≤ blockLen long ∧ blockLen long ≤ 3 := by cases long <;> simp [blockLen]
  have htag : tagAt P i = τ.toNat := tagAt_of_get hk
  have ht := tagAt_le P i
  -- the signal of the step
  have hsig := stepSigs_mat hk
  obtain ⟨kk, hkk, hs⟩ := stepSig_index P hi
    (s := ⟨base P i + (if β = τ then 262 else 247), blockLen long - 1, Lb P i, Rb P (i + 1)⟩)
    (by rw [hsig]; simp)
  have hlo : (sigAt P kk).lo = Lb P i := by rw [hs]
  have hhi : (sigAt P kk).hi = Rb P (i + 1) := by rw [hs]
  have hal : (sigAt P kk).allow = blockLen long - 1 := by rw [hs]
  have hlev : (sigAt P kk).level = base P i + (if β = τ then 262 else 247) := by rw [hs]
  -- the removed stored bits
  have bits : ∀ m, m < blockLen long →
      Lb P i + m < nBits P ∧ remover P (Lb P i + m) = i ∧
        cls P (Lb P i + m) + tagAt P i = 1 ∧ ∀ q, q ≤ 5 → OnRoute P kk (Lb P i + m) q := by
    intro m hm
    have hj : Lb P i + m < nBits P := by unfold nBits; omega
    have hr : remover P (Lb P i + m) = i := remover_eq P hi (by omega) (by omega)
    obtain ⟨-, k0, -, -⟩ := bit_tags hP hj
    rw [hr] at k0
    exact ⟨hj, hr, k0, fun q hq => ⟨hkk, by rw [hlo]; omega, by rw [hhi]; omega, hq⟩⟩
  apply Classical.byContradiction
  intro hnone
  have wrong : ∀ m, m < blockLen long →
      ¬ (OnRight placed lab (Lb P i + m) (refRow P (Lb P i + m)) ↔ β = τ) :=
    fun m hm h => hnone ⟨m, hm, h⟩
  -- at every removed stored bit the signal takes an extra unit
  have incr : ∀ m, m < blockLen long →
      units P placed lab kk (Lb P i + m) 0 < units P placed lab kk (Lb P i + m) 5 := by
    intro m hm
    obtain ⟨hj, hr, k0, hroute⟩ := bits m hm
    have hle := units_le_of hP T F (hroute 0 (by omega)) (hroute 5 (by omega)) (by omega)
    apply Int.lt_iff_le_and_ne.mpr ⟨hle, ?_⟩
    intro heq
    have b0 := units_bounds hP T F (hroute 0 (by omega))
    rw [hal] at b0
    generalize he : units P placed lab kk (Lb P i + m) 0 = e at heq b0
    have R : ReadHyp P placed lab kk (Lb P i + m) e :=
      ⟨hkk, (hroute 0 (by omega)).2.1, (hroute 0 (by omega)).2.2.1, he, heq.symm⟩
    have hbase : (base P i : Int) = 170 * (6 * i + tagAt P i) := by unfold base; omega
    have hwr := wrong m hm
    have hk3 : (blockLen long : Int) ≤ 3 := by omega
    by_cases hb : β = τ
    · -- wanted side: the right; the stored bit is on the left
      have hlevI : ((sigAt P kk).level : Int) = base P i + 262 := by
        rw [hlev, ite_eq_left hb]; omega
      have hgap := removed_gap hP T F hj hr (v := (sigAt P kk).level + 27 * e) (by omega)
      rcases hgap with ⟨h1, _⟩ | ⟨_, hr'⟩
      · have hgood : GoodLevel ((sigAt P kk).level + 27 * e) (cls P (Lb P i + m)) := by
          unfold GoodLevel
          have he3 : e = 0 ∨ e = 1 ∨ e = 2 := by omega
          rcases he3 with h | h | h <;> rw [h] <;> omega
        have := (reading hP T F R hgood (Int.le_refl _) (window_row _ _) (by omega) h1).1 rfl
        have he3 : e = 0 ∨ e = 1 ∨ e = 2 := by omega
        rcases he3 with rfl | rfl | rfl <;> omega
      · exact hwr ⟨fun _ => hb, fun _ => hr'⟩
    · -- wanted side: the left; the stored bit is on the right
      have hlevI : ((sigAt P kk).level : Int) = base P i + 247 := by
        rw [hlev, ite_eq_right hb]; omega
      have hgap := removed_gap hP T F hj hr (v := (sigAt P kk).level + 27 * e) (by omega)
      rcases hgap with ⟨_, hn'⟩ | ⟨h3, _⟩
      · exact hwr ⟨fun h => absurd h hn', fun h => absurd h hb⟩
      · have hgood : GoodLevel ((sigAt P kk).level + 27 * e) (cls P (Lb P i + m)) := by
          unfold GoodLevel
          have he3 : e = 0 ∨ e = 1 ∨ e = 2 := by omega
          rcases he3 with h | h | h <;> rw [h] <;> omega
        have := (reading hP T F R hgood (Int.le_refl _) (window_row _ _) (by omega) h3).2.2 rfl
        have he3 : e = 0 ∨ e = 1 ∨ e = 2 := by omega
        rcases he3 with rfl | rfl | rfl <;> omega
  -- the increases add up
  have sum : ∀ m, m < blockLen long → (m : Int) + 1 ≤ units P placed lab kk (Lb P i + m) 5 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 := incr 0 hm
      have b0 := units_bounds hP T F ((bits 0 hm).2.2.2 0 (by omega))
      simp only [Nat.add_zero] at h0 b0 ⊢
      omega
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := incr (m + 1) hm
      have h3 := units_le_of hP T F ((bits m (by omega)).2.2.2 5 (by omega))
        ((bits (m + 1) hm).2.2.2 0 (by omega)) (by omega)
      rw [show Lb P i + (m + 1) = Lb P i + m + 1 by omega] at h2 h3 ⊢
      push_cast
      omega
  have last := sum (blockLen long - 1) (by omega)
  have b5 := units_bounds hP T F ((bits (blockLen long - 1) (by omega)).2.2.2 5 (by omega))
  rw [hal] at b5
  have : ((blockLen long - 1 : Nat) : Int) = (blockLen long : Int) - 1 := by omega
  rw [this] at last b5
  omega

end

end Tiling.Sq3
