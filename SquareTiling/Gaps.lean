module

public import SquareTiling.Read
import Lean.Elab.Tactic.Omega

/-!
# Gaps of storage stacks and guards

Tools for the lemma on the sides of the stored bits:

* two stacks keep their order on an interval of rows in which no line is a line of both
  (`order_const`);
* in every row the storage stack of a stored bit stands in exactly one of the five gaps
  (`gap_exists`);
* the guards: for a stored bit created by step `i` and removed by step `i'`, and every
  `v = 1, …, Δ`, where `base i' = base i + 170 Δ`, there is a guard with the stored bit on its
  route whose level is `base i + 170 v + 184` or `base i + 170 v + 186` (`guard_at_level`);
  it passes all markers of the stored bit without extra units.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

section

variable {P : Plan} {placed : List PRect} {lab : PRect → Stk}

/-- **Two stacks keep their order** on rows `a, …, a + n` if no line `a < t ≤ a + n` is a line
of both. -/
theorem order_const (T : Tiles (region P) placed) (F : Follows P placed lab) {S S' : Stk}
    (hne : S ≠ S') {a : Int} (n : Nat)
    (hpres : ∀ y, a ≤ y → y ≤ a + n → HasRect placed lab S y ∧ HasRect placed lab S' y)
    (hno : ∀ t, a < t → t ≤ a + n →
      (t - phase P S) % (S.kind.height : Int) ≠ 0 ∨ (t - phase P S') % (S'.kind.height : Int) ≠ 0) :
    Left placed lab S S' a ↔ Left placed lab S S' (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih (fun y h1 h2 => hpres y h1 (by omega)) (fun t h1 h2 => hno t h1 (by omega))]
    obtain ⟨p0, p0'⟩ := hpres (a + n) (by omega) (by omega)
    obtain ⟨p1, p1'⟩ := hpres (a + n + 1) (by omega) (by omega)
    have e : a + ((n + 1 : Nat) : Int) = a + n + 1 := by omega
    rw [e]
    have hn := hno (a + n + 1) (by omega) (by omega)
    have d0 := pos_ne T p0 p0' hne
    have d1 := pos_ne T p1 p1' hne
    constructor
    · intro hl
      apply Classical.byContradiction
      intro hr
      have hs := swap_succ T F p0 p1 p0' p1' hl hr
      rcases hn with h | h
      · exact h hs.1
      · exact h hs.2
    · intro hl
      apply Classical.byContradiction
      intro hr
      have hl' : Left placed lab S' S (a + n) := by unfold Left at *; omega
      have hr' : ¬ Left placed lab S' S (a + n + 1) := by unfold Left at *; omega
      have hs := swap_succ T F p0' p1' p0 p1 hl' hr'
      rcases hn with h | h
      · exact h hs.2
      · exact h hs.1

/-- The same for an interval given by its two ends. -/
theorem order_const' (T : Tiles (region P) placed) (F : Follows P placed lab) {S S' : Stk}
    (hne : S ≠ S') {a b : Int} (hab : a ≤ b)
    (hpres : ∀ y, a ≤ y → y ≤ b → HasRect placed lab S y ∧ HasRect placed lab S' y)
    (hno : ∀ t, a < t → t ≤ b →
      (t - phase P S) % (S.kind.height : Int) ≠ 0 ∨ (t - phase P S') % (S'.kind.height : Int) ≠ 0) :
    Left placed lab S S' a ↔ Left placed lab S S' b := by
  have := order_const T F hne (a := a) (b - a).toNat (fun y h1 h2 => hpres y h1 (by omega))
    (fun t h1 h2 => hno t h1 (by omega))
  rwa [show a + ((b - a).toNat : Int) = b by omega] at this

/-- The markers and the storage stack of a stored bit are present together. -/
theorem markers_present (hP : Valid P) {j : Nat} (hj : j < nBits P) {y : Int}
    (h : Present P (.c j) y) {q : Nat} (hq : q ≤ 5) : Present P (.b (7 * j + q)) y := by
  obtain ⟨_, h1, h2⟩ := h
  rw [first_storage P hj] at h1
  rw [last_storage P hP hj] at h2
  refine ⟨by unfold Stk.Valid; omega, ?_, ?_⟩
  · rw [first_marker P hj hq]; have := dq_bounds q; omega
  · rw [last_marker P hP hj hq]; have := dq_bounds q; omega

/-- **The storage stack stands in one of the five gaps.** -/
theorem gap_exists (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {j : Nat} (hj : j < nBits P) {y : Int} (h : Present P (.c j) y) :
    ∃ g, g ≤ 4 ∧ InGap placed lab j g y := by
  have hb : ∀ q, q ≤ 5 → HasRect placed lab (.b (7 * j + q)) y := fun q hq =>
    F.ex _ _ (markers_present hP hj h hq)
  have hc := F.ex _ _ h
  -- the markers stand in their order
  have ord : ∀ q, q < 5 → pos placed lab (.b (7 * j + q)) y < pos placed lab (.b (7 * j + q + 1)) y := by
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
  have ne : ∀ q, q ≤ 5 → pos placed lab (.b (7 * j + q)) y ≠ pos placed lab (.c j) y :=
    fun q hq => pos_ne T (hb q hq) hc (by intro e; cases e)
  have o0 := ord 0 (by omega)
  have o1 := ord 1 (by omega)
  have o2 := ord 2 (by omega)
  have o3 := ord 3 (by omega)
  have o4 := ord 4 (by omega)
  have b0 := (betw 0 (by omega)).1 rfl
  have b5 := (betw 5 (by omega)).2 rfl
  have n1 := ne 1 (by omega)
  have n2 := ne 2 (by omega)
  have n3 := ne 3 (by omega)
  have n4 := ne 4 (by omega)
  simp only [Nat.add_zero] at o0 b0
  unfold InGap Left
  have e1 : 7 * j + 0 + 1 = 7 * j + 1 := rfl
  by_cases g0 : pos placed lab (.c j) y < pos placed lab (.b (7 * j + 1)) y
  · exact ⟨0, by omega, by simpa using b0, by simpa using g0⟩
  by_cases g1 : pos placed lab (.c j) y < pos placed lab (.b (7 * j + 2)) y
  · exact ⟨1, by omega, by omega, g1⟩
  by_cases g2 : pos placed lab (.c j) y < pos placed lab (.b (7 * j + 3)) y
  · exact ⟨2, by omega, by omega, g2⟩
  by_cases g3 : pos placed lab (.c j) y < pos placed lab (.b (7 * j + 4)) y
  · exact ⟨3, by omega, by omega, g3⟩
  · exact ⟨4, by omega, by omega, b5⟩

/-! ## Guards -/

/-- A least element of a predicate on the natural numbers. -/
theorem exists_least_nat (p : Nat → Prop) (n : Nat) (hn : p n) :
    ∃ m, m ≤ n ∧ p m ∧ ∀ m', m' < m → ¬ p m' := by
  induction n with
  | zero => exact ⟨0, Nat.le_refl _, hn, fun m' h => by omega⟩
  | succ n ih =>
    by_cases h : ∃ m, m ≤ n ∧ p m
    · obtain ⟨m, hm1, hm2⟩ := h
      obtain ⟨m0, a1, a2, a3⟩ := ih' m hm2
      exact ⟨m0, by omega, a2, a3⟩
    · exact ⟨n + 1, Nat.le_refl _, hn, fun m' h' hp => h ⟨m', by omega, hp⟩⟩
where
  ih' (m : Nat) (hm : p m) : ∃ m0, m0 ≤ m ∧ p m0 ∧ ∀ m', m' < m0 → ¬ p m' := by
    induction m using Nat.strongRecOn with
    | _ m ih2 =>
      by_cases h : ∃ m', m' < m ∧ p m'
      · obtain ⟨m', h1, h2⟩ := h
        obtain ⟨m0, a1, a2, a3⟩ := ih2 m' h1 h2
        exact ⟨m0, by omega, a2, a3⟩
      · exact ⟨m, Nat.le_refl _, hm, fun m' h' hp => h ⟨m', h', hp⟩⟩

theorem base_diff (P : Plan) {i i' : Nat} (h : i ≤ i') :
    170 * ((base P i' - base P i) / 170) = base P i' - base P i := by
  have := base_mono P h
  have h1 := tagAt_le P i
  have h2 := tagAt_le P i'
  unfold base at *
  omega

/-- **Guards cover all levels between two steps.** -/
theorem guard_at_level (P : Plan) (i : Nat) :
    ∀ d v : Nat, 1 ≤ v → 170 * v ≤ base P (i + 1 + d) - base P i →
      ∃ k' e', i ≤ k' ∧ k' < i + 1 + d ∧ e' < nGuards P (k' + 1) ∧
        base P k' + 170 * (e' + 1) = base P i + 170 * v := by
  intro d
  induction d with
  | zero =>
    intro v hv1 hv2
    rw [show i + 1 + 0 = i + 1 from rfl] at hv2 ⊢
    obtain ⟨g1, g2, g3⟩ := nGuards_bounds P i
    exact ⟨i, v - 1, Nat.le_refl _, by omega, by omega, by omega⟩
  | succ d ih =>
    intro v hv1 hv2
    by_cases h : 170 * v ≤ base P (i + 1 + d) - base P i
    · obtain ⟨k', e', a1, a2, a3, a4⟩ := ih v hv1 h
      exact ⟨k', e', a1, by omega, a3, a4⟩
    · have hd := base_diff P (show i ≤ i + 1 + d by omega)
      have hm := base_mono P (show i ≤ i + 1 + d by omega)
      obtain ⟨g1, g2, g3⟩ := nGuards_bounds P (i + 1 + d)
      rw [show i + 1 + (d + 1) = i + 1 + d + 1 by omega] at hv2
      refine ⟨i + 1 + d, v - (base P (i + 1 + d) - base P i) / 170 - 1, by omega, by omega,
        by omega, by omega⟩

/-- A guard of a step after the first is a signal of the plan. -/
theorem guard_signal (P : Plan) {k' e' : Nat} (hk : k' + 1 < P.length)
    (he : e' < nGuards P (k' + 1)) :
    ∃ kk, kk < nSigs P ∧ sigAt P kk = guard P (k' + 1) e' := by
  have hm := guard_mem P k' e' hk he
  obtain ⟨kk, hkk⟩ := List.mem_iff_getElem?.mp hm
  have hlt : kk < nSigs P := (List.getElem?_eq_some_iff.mp hkk).1
  refine ⟨kk, hlt, ?_⟩
  unfold sigAt
  rw [hkk]
  rfl

/-- The tags of the steps that create and remove a stored bit, and their base levels modulo
`340`. -/
theorem bit_tags (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    cls P j = tagAt P (creator P j) ∧ cls P j + tagAt P (remover P j) = 1 ∧
      (base P (creator P j) : Int) % 340 = 170 * (cls P j : Int) ∧
      (base P (remover P j) : Int) % 340 = 170 * (1 - (cls P j : Int)) := by
  obtain ⟨c1, c2, c3⟩ := creator_spec P hj
  obtain ⟨r1, r2, r3⟩ := remover_spec P hP hj
  have h1 := cls_eq_tag P (creator P j) j c1 c2 c3
  have h2 := hP.classes (remover P j) j r1 r2 r3
  have t1 := tagAt_le P (creator P j)
  have t2 := tagAt_le P (remover P j)
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold base; omega
  · unfold base; omega

end

end Tiling.Sq3
