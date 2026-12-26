module

public import SquareTiling.Final
public import Tiling.Thresholds
public import Tiling.Rect2.AtMostTwo

/-!
# Three squares are least possible

For a list of sides, the tiling problem for the squares with these sides is the tiling problem
for rectangles whose widths equal their heights. It is in NP for every list of sides, and in P
for every list of at most two sides, as the tiling problem for every list of at most two
rectangles.

A number `k` is least possible for the squares if some list of `k` distinct positive sides gives
an NP-complete tiling problem, while every list of fewer sides gives a problem that is in P and
not NP-complete. Three is least possible exactly if `P ≠ NP`:

* if `P ≠ NP`, the three squares of sides `27`, `2126` and `680` give an NP-complete problem,
  and a problem in P is not NP-complete;
* if `P = NP`, the tiling problem for the unit square alone is NP-complete, since it is in NP
  and has a yes-instance (one cell) and a no-instance (the empty word).
-/

@[expose] public section

namespace Tiling

open Complexity

/-- The squares with the sides `sides`, as rectangles: the square of side `s` has width `s`
and height `s`. -/
def squares (sides : List Nat) : List (Nat × Nat) := sides.map fun s => (s, s)

/-- The three squares are the squares with the sides `27`, `2126` and `680`. -/
theorem threeSquares_eq_squares : threeSquares = squares [27, 2126, 680] := rfl

/-- **For every finite list of squares, the tiling problem for regions is in NP.** -/
theorem squareTiling_inNP (sides : List Nat) : InNP (RectTiling (squares sides)) :=
  rectTiling_inNP (squares sides)

/-- **For every list of at most two squares, the tiling problem for regions is in P.** -/
theorem squareTiling_inP_of_length_le_two (sides : List Nat) (h : sides.length ≤ 2) :
    InP (RectTiling (squares sides)) :=
  rectTiling_inP_of_length_le_two (squares sides) (by rw [squares, List.length_map]; exact h)

/-- `k` is least possible for the number of squares: some list of `k` distinct positive sides
gives an NP-complete tiling problem, and every list of fewer sides gives a problem that is in P
and not NP-complete. -/
def LeastSquares (k : Nat) : Prop :=
  (∃ sides : List Nat, sides.Nodup ∧ sides.length = k ∧ (∀ s ∈ sides, 0 < s) ∧
      NPComplete (RectTiling (squares sides))) ∧
    ∀ sides : List Nat, sides.length < k →
      InP (RectTiling (squares sides)) ∧ ¬ NPComplete (RectTiling (squares sides))

/-- **Three squares are least possible.** Unless P = NP, three is the least number of squares
for which the tiling problem is NP-complete. -/
theorem leastSquares : ¬ PEqualsNP ↔ LeastSquares 3 := by
  constructor
  · intro hP
    refine ⟨⟨[27, 2126, 680], by decide, rfl, by decide, threeSquares_np_complete⟩,
      fun sides hs => ?_⟩
    have hIn : InP (RectTiling (squares sides)) :=
      squareTiling_inP_of_length_le_two sides (Nat.le_of_lt_succ hs)
    exact ⟨hIn, not_npComplete_of_inP hP hIn⟩
  · intro hL hP
    exact (hL.2 [1] (by decide)).2
      (npComplete_of_pEqualsNP hP (squareTiling_inNP [1]) rectTiling_unitCellWord
        (not_rectTiling_nil _))

end Tiling
