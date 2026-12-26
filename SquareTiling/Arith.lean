module

public import Tiling.Rect.Defs
import Lean.Elab.Tactic.Omega

/-!
# Arithmetic of the three squares

The squares of sides `27`, `2126` and `680` are called `A`, `B` and `C`. This file collects
the arithmetic facts about their sides on which the reduction from rewriting programs rests.

* Short sums of the widths `27`, `2126`, `680` can be read in only one way (`widths_bc`,
  `widths_one`); here `2126 = 4 * 680 - 22 * 27`.
* A stored bit consists of six stacks of `B`'s, its markers, and one stack of `C`'s, its
  storage stack. On the level `u` of a stored bit with origin `X`, the marker `q` ends on the
  line `u * 2126 + X + dq q`. The offsets `dq q` are larger than the side of `B`, so a level
  is an index of the lines of a marker and not a band of rows; all lines of one level lie
  within `27 * 2126` rows, and the origins of consecutive stored bits differ by exactly this
  number of rows. The storage stack of class `κ` ends on the lines congruent to
  `X + 18387 + 340 * κ` modulo `680`. The lemma `storage_marker` says on which levels the
  storage stack and a marker end on a common line.
* A signal is a stack of `A`'s; a signal of level `m` ends on the lines congruent to `20 * m`
  modulo `27`, as do the markers on the level `m`, since `2126` is congruent to `20` modulo
  `27`. The lemma `signal_storage` describes the common lines of a signal and a storage
  stack, and `gap_L`, `gap_F`, `gap_R` say in which gap between two markers such a line lies.
-/

@[expose] public section

namespace Tiling.Sq3

/-! ## Widths -/

/-- **The lemma on widths, for the stacks of one stored bit.** A sum of at most six widths
`2126` and at most one width `680` is a sum of widths `27`, `2126` and `680` in only one
way. -/
theorem widths_bc (y z u v w : Nat) (h : 2126 * y + 680 * z = 27 * u + 2126 * v + 680 * w)
    (h1 : y ≤ 6) (h2 : z ≤ 1) : u = 0 ∧ v = y ∧ w = z := by
  -- `680 * (4 * (y - v) + (z - w)) = 27 * (u + 22 * (y - v))`, so `27` divides the first factor
  have hk : ∃ k : Int, 4 * ((y : Int) - v) + ((z : Int) - w) = 27 * k ∧
      (u : Int) + 22 * ((y : Int) - v) = 680 * k :=
    ⟨(4 * ((y : Int) - v) + ((z : Int) - w)) / 27, by omega, by omega⟩
  obtain ⟨k, hk1, hk2⟩ := hk
  have hk0 : k = 0 := by omega
  subst hk0
  omega

/-- **The lemma on widths, for at most one square of each kind.** A sum of the widths `27`,
`2126` and `680` in which every width occurs at most once is a sum of such widths in only
one way. -/
theorem widths_one (x y z u v w : Nat)
    (h : 27 * x + 2126 * y + 680 * z = 27 * u + 2126 * v + 680 * w)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) : u = x ∧ v = y ∧ w = z := by
  have hk : ∃ k : Int, 4 * ((y : Int) - v) + ((z : Int) - w) = 27 * k ∧
      22 * ((y : Int) - v) - ((x : Int) - u) = 680 * k :=
    ⟨(4 * ((y : Int) - v) + ((z : Int) - w)) / 27, by omega, by omega⟩
  obtain ⟨k, hk1, hk2⟩ := hk
  have hk0 : k = 0 := by omega
  subst hk0
  omega

/-! ## Heights -/

/-- The congruences between the sides `27`, `2126` and `680`. The number `57402` is the
difference of the origins of consecutive stored bits. -/
theorem heights : 2126 % 27 = 20 ∧ 170 * 2126 % 680 = 340 ∧ 27 * 680 = 18360 ∧
    57402 = 27 * 2126 ∧ 57402 % 680 = 282 := by decide

/-- The offsets of the lines of the six markers of a stored bit on a level. The value at `6`
is the offset of the bridge to the next stored bit. -/
def dq : Nat → Int
  | 0 => 0
  | 1 => 18387
  | 2 => 27567
  | 3 => 27621
  | 4 => 36801
  | 5 => 55188
  | _ => 57348

/-- The offsets of the markers are multiples of the side of `A`. -/
theorem dq_mod_a (q : Nat) : dq q % 27 = 0 := by
  unfold dq; split <;> rfl

theorem dq_bounds (q : Nat) : 0 ≤ dq q ∧ dq q ≤ 57348 := by
  unfold dq; split <;> decide

/-- **Storage stack and markers.** On the level `u`, the storage stack of class `κ` and the
marker `q` of the same stored bit end on a common line exactly if `(q, u - 170 κ mod 340)`
is one of `(1, 0)`, `(2, 170)`, `(3, 201)`, `(4, 31)`. In particular this never happens for
the outer markers `0` and `5` and for the bridge to the next stored bit. -/
theorem storage_marker (u κ : Int) (q : Nat) (hq : q ≤ 6) :
    (u * 2126 + dq q - 18387 - 340 * κ) % 680 = 0 ↔
      (q = 1 ∧ (u - 170 * κ) % 340 = 0) ∨ (q = 2 ∧ (u - 170 * κ) % 340 = 170) ∨
      (q = 3 ∧ (u - 170 * κ) % 340 = 201) ∨ (q = 4 ∧ (u - 170 * κ) % 340 = 31) := by
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [dq, Nat.reduceEqDiff, true_and, false_and, or_false, false_or, iff_false] <;>
    omega

/-- The storage stack never ends on a line on which the bridge before its stored bit ends. -/
theorem storage_bridge (u κ : Int) :
    (u * 2126 - 54 - 18387 - 340 * κ) % 680 ≠ 0 := by
  omega

/-! ## Signals and storage stacks -/

/-- **Signal and storage stack.** Let the line `u * 2126 + X + 18387 + y` lie `y` rows below
the line of the marker `1` on the level `u` of a stored bit with origin `X` and class `κ`. It
is a line of the signals whose level is congruent to `u` modulo `27` and a line of the storage
stack exactly if `y = 54 z` for an integer `z` that is congruent to `11 (u - 170 κ)` modulo
`340`. -/
theorem signal_storage (u κ y : Int) :
    (y % 27 = 0 ∧ (u * 2126 + y - 340 * κ) % 680 = 0) ↔
      ∃ z, y = 54 * z ∧ (z - 11 * (u - 170 * κ)) % 340 = 0 := by
  constructor
  · rintro ⟨h3, h148⟩
    refine ⟨y / 54, by omega, by omega⟩
  · rintro ⟨z, rfl, hz⟩
    constructor <;> omega

/-- The residue `11 q mod 340` of a local level `q`: a signal passes the storage stack of a
stored bit on the local level `q` on a line that lies `54 z` rows below the line of the marker
`1`, where `z` is congruent to `rho q` modulo `340`. -/
def rho (q : Nat) : Nat := 11 * q % 340

/-- If the common line of a signal and the storage stack lies in the inner gap on the left,
between the lines of the markers `1` and `2`, then the residue is at most `170`. -/
theorem gap_L (z r : Int) (hr : 0 ≤ r ∧ r < 340) (hz : (z - r) % 340 = 0)
    (h : 0 ≤ 54 * z ∧ 54 * z ≤ 9180) : r ≤ 170 := by
  omega

/-- If the common line of a signal and the storage stack lies in the middle gap, between the
lines of the markers `2` and `3`, then the residue is `170` or `171`. -/
theorem gap_F (z r : Int) (hr : 0 ≤ r ∧ r < 340) (hz : (z - r) % 340 = 0)
    (h : 9180 ≤ 54 * z ∧ 54 * z ≤ 9234) : r = 170 ∨ r = 171 := by
  omega

/-- If the common line of a signal and the storage stack lies in the inner gap on the right,
between the lines of the markers `3` and `4`, then the residue is at least `171` or at most
`1`. -/
theorem gap_R (z r : Int) (hr : 0 ≤ r ∧ r < 340) (hz : (z - r) % 340 = 0)
    (h : 9234 ≤ 54 * z ∧ 54 * z ≤ 18414) : 171 ≤ r ∨ r ≤ 1 := by
  omega

/-- **The table of local levels.** The residues of the local levels on which the signals of
the construction pass a stored bit: guards (`184`, `186`, `14`, `16`), the two signals of a
rotation or duplication at the removed stored bit (`50`, `77` and `124`, `151`) and at a new
stored bit (`220`, `247` and `294`, `321`), and the signal of a match step (`92`, `119`,
`146` if the wanted side is the right, `77`, `104`, `131` if it is the left). No residue is
`170` or `171`, so no such level admits the middle gap; a residue between `2` and `169`
admits only the inner gap on the left and a residue of at least `172` only the inner gap on
the right. -/
theorem rho_table :
    rho 184 = 324 ∧ rho 186 = 6 ∧ rho 14 = 154 ∧ rho 16 = 176 ∧
    rho 50 = 210 ∧ rho 77 = 167 ∧ rho 124 = 4 ∧ rho 151 = 301 ∧
    rho 220 = 40 ∧ rho 247 = 337 ∧ rho 294 = 174 ∧ rho 321 = 131 ∧
    rho 92 = 332 ∧ rho 119 = 289 ∧ rho 146 = 246 ∧ rho 104 = 124 ∧ rho 131 = 81 := by
  decide

end Tiling.Sq3
