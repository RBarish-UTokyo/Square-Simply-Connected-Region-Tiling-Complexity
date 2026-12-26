module

public import SquareTiling.FollowEvU2
import Lean.Elab.Tactic.Omega

/-!
# The conditions on joins and splits

On the join line `t` of a step `i ≥ 1` that creates stored bits, the bridge slot
`[ubX P i - 2126, ubX P i)` between the main interval and the upper branch of the step joins the
region; on the split line `t` of a step `i` that is not the last step, the bridge slot
`[lbX P i + 15562 * e + 13436, lbX P i + 15562 * (e + 1))` after every stored bit `Lb P i + e`
that the step removes leaves it. The two propositions of this file state what
the induction over the rows needs on these lines:

* `JoinOK`: every block of the join line that contains a column of the bridge slot is balanced;
* `SplitOK`: every block of the split line that contains a column of the bridge slot is
  balanced, and the square of row `t - 1` of the bridge that ends there (the bridge after the
  stored bit) lies inside this block.

Both are stated for a line `t` whose row `t - 1` satisfies the invariant of the induction
(`Inv`), for a list of squares without repetitions (`RowDisj`), and with the homes of the
stacks that begin on `t` on the correct sides (`HomeOK`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- **The condition on joins** for the line `t`: if the squares are disjoint in every row,
the invariant holds in row `t - 1`, and the homes of the stacks that begin on `t` are correct,
then on the join line `t` of a step `i ≥ 1` that creates stored bits every block that contains a
column of the bridge slot `[ubX P i - 2126, ubX P i)` is balanced. -/
def JoinOK (P : Plan) (L : List PRect) (t : Int) : Prop :=
  RowDisj L → Inv P L (t - 1) → HomeOK P L (home P) t →
    ∀ i : Nat, 1 ≤ i → i < P.length → Rb P i < Rb P (i + 1) → joinLine P i = t →
    ∀ a b z : Int, IsBlock P L t a b → a < z → z < b → ubX P i - 2126 ≤ z → z < ubX P i →
      Balanced P L (home P) t a b

/-- **The condition on splits** for the line `t`: if the squares are disjoint in every row,
the invariant holds in row `t - 1`, and the homes of the stacks that begin on `t` are correct,
then on the split line `t` of a step `i` with `i + 1 < P.length`, for every stored bit
`Lb P i + e` that the step removes, every block that contains a column of the bridge slot
`[lbX P i + 15562 * e + 13436, lbX P i + 15562 * (e + 1))` after it is balanced, and the square
of row `t - 1` of the bridge after it, `b (7 * (Lb P i + e) + 6)`, lies inside the block. -/
def SplitOK (P : Plan) (L : List PRect) (t : Int) : Prop :=
  RowDisj L → Inv P L (t - 1) → HomeOK P L (home P) t →
    ∀ i e : Nat, i + 1 < P.length → e < remAt P i → splitLine P i = t →
    ∀ a b z : Int, IsBlock P L t a b → a < z → z < b →
      lbX P i + 15562 * e + 13436 ≤ z → z < lbX P i + 15562 * (e + 1) →
      Balanced P L (home P) t a b ∧
        ∀ r ∈ L, r.Covers (t - 1) → labOf P L r = .b (7 * (Lb P i + e) + 6) →
          a < r.x ∧ r.x < b

end Tiling.Sq3
