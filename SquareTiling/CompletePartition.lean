module

public import SquareTiling.CompleteRow
import Lean.Elab.Tactic.Omega

/-!
# The stacks partition every row of the region

A stack covers a cell if the row of the cell lies between the first and the last line of the
stack and the column of the cell lies between the column of the stack in that row and its right
end. Every cell of the region is covered by a stack (`row_cover`), every cell covered by a stack
belongs to the region (`row_in_B`, `row_in_S`), and no cell is covered by two stacks
(`row_disj_BB`, `row_disj_BS`, `row_disj_SS`).

In a row, the stacks of the main part lie in the main interval, the stacks of an upper branch
to its right and the stacks of a lower branch to its left; within the main part the frame and
the signals partition the main interval, and within a branch the stacks of a bit lie in the
slots of the bit.
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-- The stack `q` of bit `j` covers the cell `c`. -/
def CovB (P : Plan) (val : Nat → Bool) (j q : Nat) (c : Cell) : Prop :=
  isStack P j q ∧ firstB P j q ≤ c.2 ∧ c.2 < lastB P j q ∧ posB P val j q c.2 ≤ c.1 ∧
    c.1 < posB P val j q c.2 + wid q

/-- The signal `s` covers the cell `c`. -/
def CovS (P : Plan) (val : Nat → Bool) (s : Signal) (c : Cell) : Prop :=
  s ∈ signals P ∧ s.entry ≤ c.2 ∧ c.2 < s.exit ∧ posS P val s c.2 ≤ c.1 ∧
    c.1 < posS P val s c.2 + 27

/-! ## Bounds of the stacks of a row -/

theorem zone (P : Plan) (j : Nat) (y : Int) :
    y < joinLine P (crt P j) ∨ splitLine P (rmv P j) ≤ y ∨
      (joinLine P (crt P j) ≤ y ∧ y < splitLine P (rmv P j)) := by
  by_cases h : y < joinLine P (crt P j)
  · exact Or.inl h
  · by_cases h' : splitLine P (rmv P j) ≤ y
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem upper_bounds {P : Plan} (hP : Valid P) (val : Nat → Bool) {j q : Nat}
    (hst : isStack P j q) {y : Int} (hf : firstB P j q ≤ y) (hu : y < joinLine P (crt P j)) :
    joinCount P y < P.length ∧ topLine P (joinCount P y) - 1 ≤ y ∧
      y < joinLine P (joinCount P y) ∧ uLeft P (joinCount P y) ≤ posB P val j q y ∧
      Ncnt P val j q y = nMinus P (joinCount P y) := by
  obtain ⟨c1, _, _, _, htop, hjc, _, hN, _⟩ := upper_stack hP val hst hf hu
  have hL := upper_left hP val hst hf hu
  rw [hjc]
  exact ⟨c1, by omega, hu, hL, hN⟩

theorem lower_bounds {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {j q : Nat} (hst : isStack P j q) {y : Int} (hl : y < lastB P j q)
    (hd : splitLine P (rmv P j) ≤ y) :
    splitCount P y - 1 < P.length ∧ splitLine P (splitCount P y - 1) ≤ y ∧
      y ≤ botLine P (splitCount P y - 1) ∧
      posB P val j q y + wid q ≤ lRight P (splitCount P y - 1) ∧
      Ncnt P val j q y = nPlus P (splitCount P y - 1) := by
  obtain ⟨r1, _, _, _, hbot, hsc, _, hN, _⟩ := lower_stack hP hv hst hl hd
  have hR := lower_right hP hv hst hl hd
  rw [hsc, Nat.add_sub_cancel]
  exact ⟨r1, hd, by omega, hR, hN⟩

theorem main_bounds {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {j q : Nat} (hst : isStack P j q) {y : Int} (hf : firstB P j q ≤ y)
    (h1 : joinLine P (crt P j) ≤ y) (h2 : y < splitLine P (rmv P j)) :
    MainRow P y ∧ mLeft P y ≤ posB P val j q y ∧ posB P val j q y + wid q ≤ mRight P y ∧
      ∃ Φ, 8 * Lrow P y ≤ Φ ∧ Φ < 8 * Rrow P y - 1 ∧ xP P val Φ y = posB P val j q y ∧
        fs P val Φ y = q ∧ Φ / 8 = j := by
  obtain ⟨hm, p1, p2, p3, p4⟩ := main_place_of_stack hP val hst hf h1 h2
  have hx := main_in_place hP hv hm p1 p2
  have hxP : xP P val (8 * j + rankOf q (gapAt P val j y)) y = posB P val j q y := by
    unfold xP; rw [p3, p4]
  rw [hxP, p4] at hx
  exact ⟨hm, hx.1, hx.2, _, p1, p2, hxP, p4, p3⟩

theorem lower_main_sep {P : Plan} {y : Int} (hm : MainRow P y) {r : Nat}
    (h1 : splitLine P r ≤ y) (h2 : y ≤ botLine P r) : lRight P r + 2099 ≤ mLeft P y := by
  have hr1 : r + 1 < P.length := by
    apply Nat.lt_of_not_le
    intro h
    have := splitLine_le P (show P.length - 1 ≤ r by omega)
    have := hm.2
    omega
  exact lRight_lt_mLeft hr1 h1 h2

/-! ## Covering -/

/-- **Every cell of the region is covered by a stack.** -/
theorem row_cover {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {c : Cell}
    (h : region P c) : (∃ j q, CovB P val j q c) ∨ (∃ s, CovS P val s c) := by
  obtain ⟨x, y⟩ := c
  rcases h with hm | hu | hl
  · rw [mainPart_iff] at hm
    obtain ⟨m1, m2, m3, m4⟩ := hm
    dsimp only at m1 m2 m3 m4
    have hy : MainRow P y := ⟨m1, m2⟩
    rcases main_cover hP hv hy m3 m4 with ⟨Φ, h1, h2, h3, h4⟩ | ⟨s, hs, hp, h3, h4⟩
    · left
      obtain ⟨hst, hf, hl, _, _⟩ := main_stack hP (val := val) h1 h2
      exact ⟨Φ / 8, fs P val Φ y, hst, hf, hl, h3, h4⟩
    · right
      exact ⟨s, hs, hp.1, hp.2, h3, h4⟩
  · left
    obtain ⟨j, q, hst, hf, hy, h3, h4⟩ := upper_cover hP val hu
    obtain ⟨_, _, _, _, _, _, hl, _⟩ := upper_stack hP val hst hf hy
    exact ⟨j, q, hst, hf, hl, h3, h4⟩
  · left
    obtain ⟨j, q, hst, hl, hy, h3, h4⟩ := lower_cover hP hv hl
    obtain ⟨_, _, _, _, _, _, hf, _⟩ := lower_stack hP hv hst hl hy
    exact ⟨j, q, hst, hf, hl, h3, h4⟩

/-- **The stacks of bits lie in the region.** -/
theorem row_in_B {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {j q : Nat}
    {c : Cell} (h : CovB P val j q c) : region P c := by
  obtain ⟨x, y⟩ := c
  obtain ⟨hst, hf, hl, h3, h4⟩ := h
  dsimp only at hf hl h3 h4
  rcases zone P j y with hu | hd | ⟨hm1, hm2⟩
  · exact Or.inr (Or.inl (upper_in hP val hst hf hu h3 h4))
  · exact Or.inr (Or.inr (lower_in hP hv hst hl hd h3 h4))
  · obtain ⟨hm, a2, a3, _⟩ := main_bounds hP hv hst hf hm1 hm2
    left
    refine (mainPart_iff P (x, y)).mpr ⟨hm.1, hm.2, ?_, ?_⟩ <;> dsimp only <;> omega

/-- **The signals lie in the region.** -/
theorem row_in_S {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {s : Signal}
    {c : Cell} (h : CovS P val s c) : region P c := by
  obtain ⟨x, y⟩ := c
  obtain ⟨hs, he, hx, h3, h4⟩ := h
  dsimp only at he hx h3 h4
  have hm := present_main hP hs ⟨he, hx⟩
  obtain ⟨a1, a2⟩ := main_in_sig hP hv hs hm ⟨he, hx⟩
  left
  refine (mainPart_iff P (x, y)).mpr ⟨hm.1, hm.2, ?_, ?_⟩ <;> dsimp only <;> omega

/-! ## No overlaps -/

/-- **Two stacks of bits do not overlap.** -/
theorem row_disj_BB {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {j q j' q' : Nat} {c : Cell} (h : CovB P val j q c) (h' : CovB P val j' q' c) :
    j = j' ∧ q = q' := by
  obtain ⟨x, y⟩ := c
  obtain ⟨hst, hf, hl, h3, h4⟩ := h
  obtain ⟨hst', hf', hl', h3', h4'⟩ := h'
  dsimp only at hf hl h3 h4 hf' hl' h3' h4'
  apply Classical.byContradiction
  intro hne
  rcases zone P j y with hu | hd | ⟨hm1, hm2⟩ <;>
    rcases zone P j' y with hu' | hd' | ⟨hm1', hm2'⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := upper_bounds hP val hst hf hu
    obtain ⟨b1, b2, b3, b4, b5⟩ := upper_bounds hP val hst' hf' hu'
    rcases block_disj P val hst.2.1 hst'.2.1 (by rw [a5, b5]) hne with h | h <;> omega
  · obtain ⟨a1, a2, a3, a4, a5⟩ := upper_bounds hP val hst hf hu
    obtain ⟨b1, b2, b3, b4, b5⟩ := lower_bounds hP hv hst' hl' hd'
    have hm : MainRow P y := ⟨by have := joinLine_lt_splitLine P (splitCount P y - 1); omega,
      by have := joinLine_lt_splitLast hP a1; omega⟩
    have := mRight_upper a1 a2 a3
    have := lower_main_sep hm b2 b3
    have := mLeft_lt_mRight hP hm.1 hm.2
    omega
  · obtain ⟨a1, a2, a3, a4, a5⟩ := upper_bounds hP val hst hf hu
    obtain ⟨_, b2, b3, _⟩ := main_bounds hP hv hst' hf' hm1' hm2'
    have := mRight_upper a1 a2 a3
    omega
  · obtain ⟨a1, a2, a3, a4, a5⟩ := lower_bounds hP hv hst hl hd
    obtain ⟨b1, b2, b3, b4, b5⟩ := upper_bounds hP val hst' hf' hu'
    have hm : MainRow P y := ⟨by have := joinLine_lt_splitLine P (splitCount P y - 1); omega,
      by have := joinLine_lt_splitLast hP b1; omega⟩
    have := mRight_upper b1 b2 b3
    have := lower_main_sep hm a2 a3
    have := mLeft_lt_mRight hP hm.1 hm.2
    omega
  · obtain ⟨a1, a2, a3, a4, a5⟩ := lower_bounds hP hv hst hl hd
    obtain ⟨b1, b2, b3, b4, b5⟩ := lower_bounds hP hv hst' hl' hd'
    rcases block_disj P val hst.2.1 hst'.2.1 (by rw [a5, b5]) hne with h | h <;> omega
  · obtain ⟨a1, a2, a3, a4, a5⟩ := lower_bounds hP hv hst hl hd
    obtain ⟨hm, b2, b3, _⟩ := main_bounds hP hv hst' hf' hm1' hm2'
    have := lower_main_sep hm a2 a3
    omega
  · obtain ⟨_, a2, a3, _⟩ := main_bounds hP hv hst hf hm1 hm2
    obtain ⟨b1, b2, b3, b4, b5⟩ := upper_bounds hP val hst' hf' hu'
    have := mRight_upper b1 b2 b3
    omega
  · obtain ⟨hm, a2, a3, _⟩ := main_bounds hP hv hst hf hm1 hm2
    obtain ⟨b1, b2, b3, b4, b5⟩ := lower_bounds hP hv hst' hl' hd'
    have := lower_main_sep hm b2 b3
    omega
  · obtain ⟨hm, a2, a3, Φ, p1, p2, p3, p4, p5⟩ := main_bounds hP hv hst hf hm1 hm2
    obtain ⟨_, b2, b3, Φ', p1', p2', p3', p4', p5'⟩ := main_bounds hP hv hst' hf' hm1' hm2'
    rcases Nat.lt_trichotomy Φ Φ' with hΦ | hΦ | hΦ
    · have := main_disj_pp hP hv hm p1 hΦ p2'
      rw [p3, p4, p3'] at this; omega
    · subst hΦ
      exact hne ⟨by omega, by rw [← p4, ← p4']⟩
    · have := main_disj_pp hP hv hm p1' hΦ p2
      rw [p3', p4', p3] at this; omega

/-- **A stack of a bit and a signal do not overlap.** -/
theorem row_disj_BS {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {j q : Nat} {s : Signal} {c : Cell} (h : CovB P val j q c) (h' : CovS P val s c) : False := by
  obtain ⟨x, y⟩ := c
  obtain ⟨hst, hf, hl, h3, h4⟩ := h
  obtain ⟨hs, he, hx, h3', h4'⟩ := h'
  dsimp only at hf hl h3 h4 he hx h3' h4'
  have hm := present_main hP hs ⟨he, hx⟩
  obtain ⟨s1, s2⟩ := main_in_sig hP hv hs hm ⟨he, hx⟩
  rcases zone P j y with hu | hd | ⟨hm1, hm2⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := upper_bounds hP val hst hf hu
    have := mRight_upper a1 a2 a3
    omega
  · obtain ⟨a1, a2, a3, a4, a5⟩ := lower_bounds hP hv hst hl hd
    have := lower_main_sep hm a2 a3
    omega
  · obtain ⟨_, a2, a3, Φ, p1, p2, p3, p4, p5⟩ := main_bounds hP hv hst hf hm1 hm2
    rcases main_disj_ps hP hv hm p1 p2 hs ⟨he, hx⟩ with h | h
    · rw [p3, p4] at h; omega
    · rw [p3] at h; omega

/-- **Two signals do not overlap.** -/
theorem row_disj_SS {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s s' : Signal} {c : Cell} (h : CovS P val s c) (h' : CovS P val s' c) : s = s' := by
  obtain ⟨x, y⟩ := c
  obtain ⟨hs, he, hx, h3, h4⟩ := h
  obtain ⟨hs', he', hx', h3', h4'⟩ := h'
  dsimp only at he hx h3 h4 he' hx' h3' h4'
  apply Classical.byContradiction
  intro hne
  have hm := present_main hP hs ⟨he, hx⟩
  rcases main_disj_ss hP hv hm hs hs' hne ⟨he, hx⟩ ⟨he', hx'⟩ with h | h <;> omega

end Tiling.Sq3.Complete
