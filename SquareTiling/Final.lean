module

public import SquareTiling.EmitHard
public import SquareTiling.FollowSound
public import SquareTiling.CompleteTiling
public import SquareTiling.ShapeRegion

/-!
# Tiling with three squares is NP-complete

The region of the plan of the swept program of a fitting addressed program is a region
(`Sq3.region_isRegion`); it has a tiling by the squares of sides `27`, `2126` and `680`
exactly if the swept program is feasible (`Sq3.soundness`, `Sq3.completeness`). Together with
the polynomial-time computation of the word of the region of the swept program of an
occurrence table (`Sq3.threeSquares_reduction`), this makes the tiling problem for the three
squares NP-hard, and with membership in NP it is NP-complete.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- **The tiling problem for the three squares of sides `27`, `2126` and `680` is
NP-hard.** -/
theorem threeSquares_np_hard : NPHard (RectTiling threeSquares) :=
  Sq3.threeSquares_np_hard_of Sq3.soundness Sq3.completeness Sq3.region_isRegion

/-- **The tiling problem for the three squares of sides `27`, `2126` and `680` is
NP-complete.** -/
theorem threeSquares_np_complete : NPComplete (RectTiling threeSquares) :=
  ⟨threeSquares_inNP, threeSquares_np_hard⟩

end Tiling
