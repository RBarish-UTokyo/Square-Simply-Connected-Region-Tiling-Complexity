module

public import Tiling.Rect.Defs

/-!
# The three squares

The list of the three squares of sides `27`, `2126` and `680` for which the tiling problem
for simply connected regions is NP-complete.
-/

@[expose] public section

namespace Tiling

/-- The three squares of sides `27`, `2126` and `680`. -/
def threeSquares : List (Nat × Nat) := [(27, 27), (2126, 2126), (680, 680)]

end Tiling
