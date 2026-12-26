module

public import SquareTiling.FollowMain
public import SquareTiling.Sound
import Lean.Elab.Tactic.Omega

/-!
# Soundness of the reduction to tilings by three squares

Every tiling of the region of a valid plan by the three squares follows the stacks
(`follows_of_tiling`), and a labeling that follows the stacks gives a run of the program of the
plan (`sound_of_valid_of`). Hence the program of a valid plan whose region has a tiling is
feasible (`sound_of_valid`), and so is the swept program of a fitting addressed program whose
plan has a tiled region (`soundness`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- **Soundness for valid plans.** If the region of a valid plan has a tiling by the three
squares, the program of the plan is feasible. -/
theorem sound_of_valid (P : Plan) (hP : Valid P) (placed : List PRect)
    (h : IsRectTiling threeSquares (region P) placed) : Feasible (prog P) :=
  sound_of_valid_of (fun _ _ hP T => follows_of_tiling hP T) P hP placed h

/-- **Soundness.** If the region of the plan of a fitting addressed program has a tiling by the
three squares, its swept program is feasible. -/
theorem soundness (Q : List AStep) (hQ : AFitting Q) (placed : List PRect)
    (h : IsRectTiling threeSquares (region (plan Q)) placed) : Feasible (swept Q) :=
  soundness_of (fun _ _ hP T => follows_of_tiling hP T) Q hQ placed h

end Tiling.Sq3
