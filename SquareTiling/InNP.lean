module

public import Tiling.Rect.Member
public import SquareTiling.Defs

/-!
# The three squares: membership in NP

The tiling problem for the three squares of sides `27`, `2126` and `680` is in NP, as the
tiling problem for every finite list of rectangles.
-/

@[expose] public section

namespace Tiling

open Complexity

/-- The tiling problem for the three squares is in NP. -/
theorem threeSquares_inNP : InNP (RectTiling threeSquares) :=
  rectTiling_inNP threeSquares

end Tiling
