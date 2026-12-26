module

public import SquareTiling.Stacks
import Lean.Elab.Tactic.Omega

/-!
# Positions of the stacks

Given a labeling that follows the stacks, every stack that is present in a row has exactly one
square in that row; its first column is the position of the stack in the row. Two stacks
can change their order only on a line on which squares of both end
(`swap_ends`): a stack whose square goes on keeps its place, and a stack whose square
ends stays on the same side of every square that goes on.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The square of the stack `S` in row `y` exists. -/
def HasRect (placed : List PRect) (lab : PRect → Stk) (S : Stk) (y : Int) : Prop :=
  ∃ r ∈ placed, r.Covers y ∧ lab r = S

/-- The square of the stack `S` in row `y` (a default rectangle if there is none). -/
noncomputable def rectOf (placed : List PRect) (lab : PRect → Stk) (S : Stk) (y : Int) : PRect :=
  open Classical in
  if h : HasRect placed lab S y then Classical.choose h else (0, 0, (0, 0))

/-- The position of the stack `S` in row `y`: the first column of its square. -/
noncomputable def pos (placed : List PRect) (lab : PRect → Stk) (S : Stk) (y : Int) : Int :=
  (rectOf placed lab S y).x

section

variable {P : Plan} {placed : List PRect} {lab : PRect → Stk}

theorem rectOf_spec {S : Stk} {y : Int} (h : HasRect placed lab S y) :
    rectOf placed lab S y ∈ placed ∧ (rectOf placed lab S y).Covers y ∧
      lab (rectOf placed lab S y) = S := by
  unfold rectOf
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

theorem hasRect_of_present (F : Follows P placed lab) {S : Stk} {y : Int} (h : Present P S y) :
    HasRect placed lab S y :=
  F.ex S y h

/-- Every square of a stack in a row is the square of the stack in that row. -/
theorem rectOf_eq (F : Follows P placed lab) {r : PRect} (hr : r ∈ placed) {y : Int}
    (hc : r.Covers y) : rectOf placed lab (lab r) y = r := by
  have h : HasRect placed lab (lab r) y := ⟨r, hr, hc, rfl⟩
  obtain ⟨h1, h2, h3⟩ := rectOf_spec h
  exact F.uniq _ h1 r hr y h2 hc h3

theorem pos_eq (F : Follows P placed lab) {r : PRect} (hr : r ∈ placed) {y : Int}
    (hc : r.Covers y) {S : Stk} (hS : lab r = S) : pos placed lab S y = r.x := by
  subst hS
  unfold pos
  rw [rectOf_eq F hr hc]

/-- A square that covers a row and has the label of a stack is the square of that stack
in the row. -/
theorem rectOf_eq' (F : Follows P placed lab) {r : PRect} (hr : r ∈ placed) {y : Int}
    (hc : r.Covers y) {S : Stk} (hS : lab r = S) : rectOf placed lab S y = r := by
  subst hS; exact rectOf_eq F hr hc

/-- The stack `S` stands to the left of the stack `S'` in row `y`. -/
def Left (placed : List PRect) (lab : PRect → Stk) (S S' : Stk) (y : Int) : Prop :=
  pos placed lab S y < pos placed lab S' y

/-- Two different stacks present in a row have different positions. -/
theorem pos_ne (T : Tiles (region P) placed) {S S' : Stk} {y : Int}
    (h : HasRect placed lab S y) (h' : HasRect placed lab S' y) (hne : S ≠ S') :
    pos placed lab S y ≠ pos placed lab S' y := by
  obtain ⟨a1, a2, a3⟩ := rectOf_spec h
  obtain ⟨b1, b2, b3⟩ := rectOf_spec h'
  have hr : rectOf placed lab S y ≠ rectOf placed lab S' y := by
    intro e; apply hne; rw [← a3, ← b3, e]
  have := T.disjoint_row a1 b1 a2 b2 hr
  have w1 := T.width_pos a1
  have w2 := T.width_pos b1
  unfold pos
  omega

theorem left_or_left (T : Tiles (region P) placed) {S S' : Stk}
    {y : Int} (h : HasRect placed lab S y) (h' : HasRect placed lab S' y) (hne : S ≠ S') :
    Left placed lab S S' y ∨ Left placed lab S' S y := by
  have := pos_ne T h h' hne
  unfold Left
  omega

/-- If the square of a stack in row `t - 1` goes on into row `t`, it is also its square
in row `t`; otherwise it ends on line `t`, and the square of the stack in row `t` begins on
line `t`. -/
theorem goes_on_or_ends (F : Follows P placed lab) {S : Stk} {t : Int}
    (h1 : HasRect placed lab S (t - 1)) (h2 : HasRect placed lab S t) :
    rectOf placed lab S t = rectOf placed lab S (t - 1) ∨
      ((rectOf placed lab S (t - 1)).y + (rectOf placed lab S (t - 1)).h = t ∧
        (rectOf placed lab S t).y = t) := by
  obtain ⟨a1, a2, a3⟩ := rectOf_spec h1
  obtain ⟨b1, b2, b3⟩ := rectOf_spec h2
  by_cases hc : (rectOf placed lab S (t - 1)).Covers t
  · left
    exact F.uniq _ b1 _ a1 t b2 hc (by rw [b3, a3])
  · right
    unfold PRect.Covers at a2 b2 hc
    refine ⟨by omega, ?_⟩
    by_cases hc' : (rectOf placed lab S t).Covers (t - 1)
    · have := F.uniq _ b1 _ a1 (t - 1) hc' (by unfold PRect.Covers; omega) (by rw [b3, a3])
      rw [this] at b2
      omega
    · unfold PRect.Covers at hc'
      omega

/-- **Two stacks change their order only on a line on which squares of both end.** -/
theorem swap_ends (T : Tiles (region P) placed) (F : Follows P placed lab) {S S' : Stk} {t : Int}
    (h1 : HasRect placed lab S (t - 1)) (h2 : HasRect placed lab S t)
    (h1' : HasRect placed lab S' (t - 1)) (h2' : HasRect placed lab S' t)
    (hl : Left placed lab S S' (t - 1)) (hr : ¬ Left placed lab S S' t) :
    (rectOf placed lab S (t - 1)).y + (rectOf placed lab S (t - 1)).h = t ∧
      (rectOf placed lab S' (t - 1)).y + (rectOf placed lab S' (t - 1)).h = t := by
  have hne : S ≠ S' := by intro e; subst e; unfold Left at hl; omega
  have hpos := pos_ne T h2 h2' hne
  unfold Left pos at hl hr hpos
  obtain ⟨a1, a2, a3⟩ := rectOf_spec h1
  obtain ⟨b1, b2, b3⟩ := rectOf_spec h2
  obtain ⟨c1, c2, c3⟩ := rectOf_spec h1'
  obtain ⟨d1, d2, d3⟩ := rectOf_spec h2'
  rcases goes_on_or_ends F h1 h2 with e | ⟨e1, e2⟩ <;>
    rcases goes_on_or_ends F h1' h2' with e' | ⟨e1', e2'⟩
  · rw [e, e'] at hr; exact absurd hl hr
  · -- `S` goes on, `S'` ends
    exfalso
    have hb := F.block _ c1 _ d1 _ a1 (by rw [e1', e2']) (by rw [c3, d3])
      (by rw [e2']; unfold PRect.Covers at a2 ⊢; omega)
      (by rw [e2', ← e]; exact b2)
    rw [e] at hr hpos
    exact hr (hb.mp hl)
  · -- `S` ends, `S'` goes on
    exfalso
    have hb := F.block _ a1 _ b1 _ c1 (by rw [e1, e2]) (by rw [a3, b3])
      (by rw [e2]; unfold PRect.Covers at c2 ⊢; omega)
      (by rw [e2, ← e']; exact d2)
    rw [e'] at hr hpos
    have h3 : ¬ ((rectOf placed lab S' (t - 1)).x < (rectOf placed lab S (t - 1)).x) := by omega
    have h4 : ¬ ((rectOf placed lab S' (t - 1)).x < (rectOf placed lab S t).x) := by
      intro h; exact h3 (hb.mpr h)
    omega
  · exact ⟨e1, e1'⟩

/-- If line `t` is not a line of the stack `S`, the square of `S` in row `t - 1` goes on
into row `t`. -/
theorem goes_on (T : Tiles (region P) placed) (F : Follows P placed lab) {S : Stk} {t : Int}
    (h1 : HasRect placed lab S (t - 1)) (h2 : HasRect placed lab S t)
    (hne : (t - phase P S) % (S.kind.height : Int) ≠ 0) :
    rectOf placed lab S t = rectOf placed lab S (t - 1) := by
  rcases goes_on_or_ends F h1 h2 with e | ⟨e1, _⟩
  · exact e
  · exfalso
    obtain ⟨a1, _, a3⟩ := rectOf_spec h1
    have hl := (F.line _ a1).1.1
    have hk := F.kind _ a1
    have hs := (T.size _ a1).2
    rw [a3] at hl hk
    rw [hk] at hs
    apply hne
    rw [← e1, hs]
    have : ((rectOf placed lab S (t - 1)).y + (S.kind.height : Int) - phase P S) =
        ((rectOf placed lab S (t - 1)).y - phase P S) + (S.kind.height : Int) := by omega
    rw [this, Int.add_emod_right]
    exact hl

/-- The stack `S` keeps its position from row `t - 1` to row `t` if `t` is not one of its
lines. -/
theorem pos_goes_on (T : Tiles (region P) placed) (F : Follows P placed lab) {S : Stk} {t : Int}
    (h1 : HasRect placed lab S (t - 1)) (h2 : HasRect placed lab S t)
    (hne : (t - phase P S) % (S.kind.height : Int) ≠ 0) :
    pos placed lab S t = pos placed lab S (t - 1) := by
  unfold pos; rw [goes_on T F h1 h2 hne]

/-- If the square of `S` ends on line `t`, then `t` is a line of `S`. -/
theorem line_of_ends (T : Tiles (region P) placed) (F : Follows P placed lab) {S : Stk} {t : Int}
    (h1 : HasRect placed lab S (t - 1))
    (he : (rectOf placed lab S (t - 1)).y + (rectOf placed lab S (t - 1)).h = t) :
    (t - phase P S) % (S.kind.height : Int) = 0 := by
  obtain ⟨a1, _, a3⟩ := rectOf_spec h1
  have hl := (F.line _ a1).1.1
  have hk := F.kind _ a1
  have hs := (T.size _ a1).2
  rw [a3] at hl hk
  rw [hk] at hs
  rw [← he, hs]
  have : ((rectOf placed lab S (t - 1)).y + (S.kind.height : Int) - phase P S) =
      ((rectOf placed lab S (t - 1)).y - phase P S) + (S.kind.height : Int) := by omega
  rw [this, Int.add_emod_right]
  exact hl

end

/-- A least element of a predicate on an interval of integers. -/
theorem exists_least (p : Int → Prop) (a : Int) (n : Nat) :
    ∀ b, a ≤ b → b ≤ a + n → p b → ∃ t, a ≤ t ∧ t ≤ b ∧ p t ∧ ∀ y, a ≤ y → y < t → ¬ p y := by
  induction n with
  | zero =>
    intro b h1 h2 hb
    have : b = a := by omega
    subst this
    exact ⟨b, Int.le_refl _, Int.le_refl _, hb, fun y h1 h2 => by omega⟩
  | succ n ih =>
    intro b h1 h2 hb
    by_cases hbn : b ≤ a + n
    · exact ih b h1 hbn hb
    · by_cases h' : ∃ y, a ≤ y ∧ y < b ∧ p y
      · obtain ⟨y, hy1, hy2, hy⟩ := h'
        obtain ⟨t, t1, t2, t3, t4⟩ := ih y hy1 (by omega) hy
        exact ⟨t, t1, by omega, t3, t4⟩
      · exact ⟨b, h1, Int.le_refl _, hb, fun y hy1 hy2 hy => h' ⟨y, hy1, hy2, hy⟩⟩

end Tiling.Sq3
