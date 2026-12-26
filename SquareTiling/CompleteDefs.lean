module

public import SquareTiling.ShapeRegion
public import SquareTiling.CompleteRun
import Lean.Elab.Tactic.Omega

/-!
# The tiling of the region of a feasible plan: definitions

Fix a valid plan and values of its bits that obey the rules of its steps. The tiling of the
region consists of stacks of squares.

* Stored bit `j` has six markers `0, …, 5` (stacks of squares of side `2126`) and a storage
  stack (a stack of squares of side `680`, numbered `7`); between the stored bits `j` and
  `j + 1` there is a bridge (a stack of squares of side `2126`, numbered `6` at bit `j`). A
  marker or a storage stack runs from the top line of its slot in the upper branch of the step
  that creates its bit to the bottom line of its slot in the lower branch of the step that
  removes it. A bridge begins on the top line of its slot if one step creates both bits, and
  otherwise on the join line of the later bit; it ends on the split line of the step that
  removes the bit on its left.
* Every signal is a stack of squares of side `27` from its entry line to its exit line.

A stored bit is on the right if its value differs from its class, and on the left otherwise.
Its storage stack begins in the middle gap; on the left it passes the marker `2` and later the
marker `1` (and comes back the same way), on the right the markers `3` and `4`. The gap of the
storage stack in every row is `gapAt`.

Every signal passes the stacks of its route from left to right; it passes a marker or a bridge
on a line of the level of the signal plus `27` times its number of extra units, and the
storage stack on the first common line after the marker before it. The lines of a signal of
level `m` are congruent to `20 m` modulo `27`, since `2126` is congruent to `20`. A guard has no extra units;
of the two signals of a rotation or duplication one has one extra unit, according to the side
of the removed bit; the signal of a match step gains one extra unit inside every removed bit on
the wrong side. The column of a stack of a stored bit in a row is its column in the reference
arrangement, shifted by the gap of the storage stack and by `27` for every signal that has
passed it; a signal stands directly to the left of the stack that it passes next.
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-! ## The creator and the remover of a bit -/

theorem countP_succ_le (f : Nat → Nat) (hf : ∀ a b, a ≤ b → f a ≤ f b) (j : Nat) :
    ∀ n, (List.range n).countP (fun i => decide (f (i + 1) ≤ j)) ≤ n ∧
      (∀ i, i < (List.range n).countP (fun i => decide (f (i + 1) ≤ j)) → f (i + 1) ≤ j) ∧
      ((List.range n).countP (fun i => decide (f (i + 1) ≤ j)) < n →
        j < f ((List.range n).countP (fun i => decide (f (i + 1) ≤ j)) + 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append]
    by_cases hn : f (n + 1) ≤ j
    · have hall : (List.range n).countP (fun i => decide (f (i + 1) ≤ j)) = n := by
        have : (List.range n).countP (fun i => decide (f (i + 1) ≤ j)) =
            (List.range n).length := by
          rw [List.countP_eq_length]
          intro i hi
          have := hf (i + 1) (n + 1) (by have := List.mem_range.mp hi; omega)
          simp only [decide_eq_true_eq]
          omega
        rw [this, List.length_range]
      have h1 : [n].countP (fun i => decide (f (i + 1) ≤ j)) = 1 := by simp [hn]
      rw [hall, h1]
      refine ⟨Nat.le_refl _, ?_, fun h => absurd h (by omega)⟩
      intro i hi
      have := hf (i + 1) (n + 1) (by omega)
      omega
    · have h1 : [n].countP (fun i => decide (f (i + 1) ≤ j)) = 0 := by simp [hn]
      rw [h1, Nat.add_zero]
      obtain ⟨a, b, c⟩ := ih
      refine ⟨by omega, b, ?_⟩
      intro hlt
      rcases Nat.lt_or_ge ((List.range n).countP (fun i => decide (f (i + 1) ≤ j))) n with h | h
      · exact c h
      · have : (List.range n).countP (fun i => decide (f (i + 1) ≤ j)) = n := by omega
        rw [this]
        omega

/-- The step that creates bit `j`. -/
def crt (P : Plan) (j : Nat) : Nat := (List.range P.length).countP fun i => Rb P (i + 1) ≤ j

/-- The step that removes bit `j`. -/
def rmv (P : Plan) (j : Nat) : Nat := (List.range P.length).countP fun i => Lb P (i + 1) ≤ j

/-- The number of bits of a plan. -/
def nbits (P : Plan) : Nat := Rb P P.length

theorem crt_spec (P : Plan) {j : Nat} (hj : j < nbits P) :
    crt P j < P.length ∧ Rb P (crt P j) ≤ j ∧ j < Rb P (crt P j + 1) := by
  obtain ⟨h1, h2, h3⟩ := countP_succ_le (Rb P) (fun a b h => Rb_mono P h) j P.length
  unfold crt
  unfold nbits at hj
  have hlt : (List.range P.length).countP (fun i => decide (Rb P (i + 1) ≤ j)) < P.length := by
    apply Nat.lt_of_le_of_ne h1
    intro he
    have hpos : 0 < P.length := by
      rcases Nat.eq_zero_or_pos P.length with h0 | h0
      · rw [h0] at hj; simp at hj
      · exact h0
    have := h2 (P.length - 1) (by omega)
    rw [show P.length - 1 + 1 = P.length by omega] at this
    omega
  refine ⟨hlt, ?_, h3 hlt⟩
  rcases Nat.eq_zero_or_pos ((List.range P.length).countP (fun i => decide (Rb P (i + 1) ≤ j)))
    with h0 | h0
  · rw [h0]; simp
  · have := h2 (((List.range P.length).countP (fun i => decide (Rb P (i + 1) ≤ j))) - 1)
      (by omega)
    rwa [Nat.sub_add_cancel h0] at this

theorem rmv_spec (P : Plan) (hP : Valid P) {j : Nat} (hj : j < nbits P) :
    rmv P j < P.length ∧ Lb P (rmv P j) ≤ j ∧ j < Lb P (rmv P j + 1) := by
  obtain ⟨h1, h2, h3⟩ := countP_succ_le (Lb P) (fun a b h => Lb_mono P h) j P.length
  unfold rmv
  unfold nbits at hj
  have hfin := hP.fin
  have hlt : (List.range P.length).countP (fun i => decide (Lb P (i + 1) ≤ j)) < P.length := by
    apply Nat.lt_of_le_of_ne h1
    intro he
    have hpos := hP.length_pos
    have := h2 (P.length - 1) (by omega)
    rw [show P.length - 1 + 1 = P.length by omega] at this
    omega
  refine ⟨hlt, ?_, h3 hlt⟩
  rcases Nat.eq_zero_or_pos ((List.range P.length).countP (fun i => decide (Lb P (i + 1) ≤ j)))
    with h0 | h0
  · rw [h0]; simp
  · have := h2 (((List.range P.length).countP (fun i => decide (Lb P (i + 1) ≤ j))) - 1)
      (by omega)
    rwa [Nat.sub_add_cancel h0] at this

theorem crt_eq (P : Plan) {i j : Nat} (hi : i < P.length) (h1 : Rb P i ≤ j)
    (h2 : j < Rb P (i + 1)) : crt P j = i := by
  have hj : j < nbits P := by
    have := Rb_mono P (show i + 1 ≤ P.length by omega)
    unfold nbits; omega
  obtain ⟨a, b, c⟩ := crt_spec P hj
  rcases Nat.lt_trichotomy (crt P j) i with h | h | h
  · have := Rb_mono P (show crt P j + 1 ≤ i by omega); omega
  · exact h
  · have := Rb_mono P (show i + 1 ≤ crt P j by omega); omega

theorem rmv_eq (P : Plan) (hP : Valid P) {i j : Nat} (hi : i < P.length) (h1 : Lb P i ≤ j)
    (h2 : j < Lb P (i + 1)) : rmv P j = i := by
  have hj : j < nbits P := by
    have := Lb_mono P (show i + 1 ≤ P.length by omega)
    have := hP.fin
    unfold nbits; omega
  obtain ⟨a, b, c⟩ := rmv_spec P hP hj
  rcases Nat.lt_trichotomy (rmv P j) i with h | h | h
  · have := Lb_mono P (show rmv P j + 1 ≤ i by omega); omega
  · exact h
  · have := Lb_mono P (show i + 1 ≤ rmv P j by omega); omega

/-! ## Sides and gaps of the storage stacks -/

/-- The line of the marker `q` of stored bit `j` on the level `v` (for `q = 6`, the line of the
bridge to the next stored bit). -/
def lam (j q : Nat) (v : Int) : Int := v * 2126 + 57402 * j + dq q

/-- Stored bit `j` is on the right: its value differs from its class. -/
def isRight (P : Plan) (val : Nat → Bool) (j : Nat) : Bool := val j != decide (cls P j = 1)

/-- The base level of the step that creates bit `j`. -/
def bC (P : Plan) (j : Nat) : Int := base P (crt P j)

/-- The base level of the step that removes bit `j`. -/
def bR (P : Plan) (j : Nat) : Int := base P (rmv P j)

/-- The line on which the storage stack of bit `j` leaves the middle gap. -/
def chg1 (P : Plan) (val : Nat → Bool) (j : Nat) : Int :=
  if isRight P val j then lam j 3 (bC P j + 201) else lam j 2 (bC P j + 170)

/-- The line on which the storage stack of bit `j` enters an outer gap. -/
def chg2 (P : Plan) (val : Nat → Bool) (j : Nat) : Int :=
  if isRight P val j then lam j 4 (bC P j + 371) else lam j 1 (bC P j + 340)

/-- The line on which the storage stack of bit `j` comes back to an inner gap. -/
def chg3 (P : Plan) (val : Nat → Bool) (j : Nat) : Int :=
  if isRight P val j then lam j 4 (bR P j + 201) else lam j 1 (bR P j + 170)

/-- The line on which the storage stack of bit `j` comes back to the middle gap. -/
def chg4 (P : Plan) (val : Nat → Bool) (j : Nat) : Int :=
  if isRight P val j then lam j 3 (bR P j + 371) else lam j 2 (bR P j + 340)

/-- The inner gap of the side of bit `j`: `1` on the left, `3` on the right. -/
def gIn (P : Plan) (val : Nat → Bool) (j : Nat) : Nat := if isRight P val j then 3 else 1

/-- The outer gap of the side of bit `j`: `0` on the left, `4` on the right. -/
def gOut (P : Plan) (val : Nat → Bool) (j : Nat) : Nat := if isRight P val j then 4 else 0

/-- The gap of the storage stack of bit `j` in row `y`: the gap `g` lies between the markers
`g` and `g + 1`; the middle gap is `2`. -/
def gapAt (P : Plan) (val : Nat → Bool) (j : Nat) (y : Int) : Nat :=
  if y < chg1 P val j then 2
  else if y < chg2 P val j then gIn P val j
  else if y < chg3 P val j then gOut P val j
  else if y < chg4 P val j then gIn P val j
  else 2

/-- The column of the stack `q` of a stored bit, relative to its left end, when the storage
stack stands in the gap `g`. -/
def off (q g : Nat) : Int :=
  if q = 7 then 2126 * (g + 1) else if q = 6 then 13436
  else if g < q then 2126 * q + 680 else 2126 * q

/-- The width of the stack `q`. -/
def wid (q : Nat) : Int := if q = 7 then 680 else 2126

/-- The height of the stack `q`. -/
def hgt (q : Nat) : Int := if q = 7 then 680 else 2126

/-- The stack at the place `r` (counted from `0`) of a stored bit when the storage stack stands
in the gap `g`. -/
def stackAt (r g : Nat) : Nat :=
  if r = 7 then 6 else if r = g + 1 then 7 else if r ≤ g then r else r - 1

/-! ## Extra units and passing lines -/

/-- The step of a signal of a step (its level lies between `220` and `294` above the base
level of the step). -/
def stepOf (s : Signal) : Nat := s.level / 1020

/-- The kind of step `i`. -/
def kindAt (P : Plan) (i : Nat) : Kind :=
  match P[i]? with
  | some s => s.kind
  | none => .dis

/-- The extra units of a signal of a rotation or duplication: one for the first signal if the
removed bit is on the left, and one for the second signal if it is on the right. -/
def rdUnits (P : Plan) (val : Nat → Bool) (s : Signal) : Nat :=
  if (s.level = base P (stepOf s) + 220) ↔ (isRight P val (Lb P (stepOf s)) = false) then 1 else 0

/-- The number of bits on the wrong side among the bits before `j` that the match step `i`
with the bit `bit` removes. -/
def wrongBefore (P : Plan) (val : Nat → Bool) (i j : Nat) (bit : Bool) : Nat :=
  (List.range' (Lb P i) (j - Lb P i)).countP fun j' => decide (j' < Lb P (i + 1)) && (val j' != bit)

/-- The extra units of a signal when it passes the marker `0` of bit `j`. -/
def units0 (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat) : Nat :=
  if s.allow = 0 then 0 else
  match kindAt P (stepOf s) with
  | .rot => rdUnits P val s
  | .dup => rdUnits P val s
  | .mat _ bit => wrongBefore P val (stepOf s) j bit
  | _ => 0

/-- The signal gains an extra unit inside bit `j`: it is the signal of a match step and bit `j`
is a removed bit on the wrong side. -/
def raiseB (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat) : Bool :=
  s.allow != 0 &&
  match kindAt P (stepOf s) with
  | .mat _ bit => decide (Lb P (stepOf s) ≤ j ∧ j < Lb P (stepOf s + 1)) && (val j != bit)
  | _ => false

/-- The gap of the storage stack of bit `j` while the signal passes the bit. -/
def gapPass (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat) : Nat :=
  gapAt P val j (lam j 0 (s.level + 27 * units0 P val s j))

/-- The extra units of a signal when it passes the marker or bridge `q` of bit `j`. -/
def units (P : Plan) (val : Nat → Bool) (s : Signal) (j q : Nat) : Nat :=
  units0 P val s j +
    if raiseB P val s j && (q == 6 || decide (gapPass P val s j < q)) then 1 else 0

/-- The top line of the slot of the storage stack of bit `j`: its first line. -/
def firstC (P : Plan) (j : Nat) : Int := upperTop P (crt P j) (j - Rb P (crt P j)) 7

/-- The first line after `a` that is congruent to `c` modulo `18360`, the product of the sides
`27` and `680`. -/
def fAfter (a c : Int) : Int := a + 1 + (c - a - 1) % 18360

/-- The line on which a signal passes the stack `q` of bit `j`. For the storage stack it is the
first line after the marker before it that is congruent to the top line of the storage stack
modulo `680` and to `20` times the level of the signal modulo `27`; the multiples of `680`
above the top line run through all residues modulo `27`, and `11 * 680` is congruent to `1`. -/
def PL (P : Plan) (val : Nat → Bool) (s : Signal) (j q : Nat) : Int :=
  if q = 7 then
    fAfter (lam j (gapPass P val s j) (s.level + 27 * units P val s j (gapPass P val s j)))
      (firstC P j + 680 * ((11 * (20 * s.level - firstC P j)) % 27))
  else lam j q (s.level + 27 * units P val s j q)

/-- The route of the signal ends before the stack `q` of bit `j`. -/
def endsBefore (s : Signal) (j q : Nat) : Prop := if q = 6 then s.hi ≤ j + 1 else s.hi ≤ j

instance (s : Signal) (j q : Nat) : Decidable (endsBefore s j q) := by
  unfold endsBefore; split <;> infer_instance

/-- The signal has passed the stack `q` of bit `j` in row `y`, or its route ended before this
stack. -/
def passed (P : Plan) (val : Nat → Bool) (s : Signal) (j q : Nat) (y : Int) : Prop :=
  endsBefore s j q ∨ (s.lo ≤ j ∧ PL P val s j q ≤ y)

instance (P : Plan) (val : Nat → Bool) (s : Signal) (j q : Nat) (y : Int) :
    Decidable (passed P val s j q y) := by
  unfold passed; infer_instance

/-- The number of signals that have passed the stack `q` of bit `j` in row `y`. -/
def Ncnt (P : Plan) (val : Nat → Bool) (j q : Nat) (y : Int) : Nat :=
  (signals P).countP fun s => decide (passed P val s j q y)

/-- The column of the stack `q` of bit `j` in row `y`. -/
def posB (P : Plan) (val : Nat → Bool) (j q : Nat) (y : Int) : Int :=
  27 * (10 * P.length + 2) + 15562 * j + off q (gapAt P val j y) - 27 * Ncnt P val j q y

/-! ## The columns of the signals -/

/-- The stack at the place `Φ` of the route of a signal, counted over all stored bits with
eight places per bit. -/
def routeStack (P : Plan) (val : Nat → Bool) (s : Signal) (Φ : Nat) : Nat :=
  stackAt (Φ % 8) (gapPass P val s (Φ / 8))

/-- The number of places of its route that a signal has passed in row `y`. -/
def progress (P : Plan) (val : Nat → Bool) (s : Signal) (y : Int) : Nat :=
  (List.range' (8 * s.lo) (8 * s.hi - 1 - 8 * s.lo)).countP fun Φ =>
    decide (PL P val s (Φ / 8) (routeStack P val s Φ) ≤ y)

/-- The column of a signal in row `y`: directly to the left of the stack that it passes next,
or at the right end of the main interval if it has passed its whole route. -/
def posS (P : Plan) (val : Nat → Bool) (s : Signal) (y : Int) : Int :=
  if 8 * s.lo + progress P val s y < 8 * s.hi - 1 then
    posB P val ((8 * s.lo + progress P val s y) / 8)
      (routeStack P val s (8 * s.lo + progress P val s y)) y - 27
  else mRight P y - 27

/-! ## First and last lines of the stacks of stored bits -/

/-- The first line of the stack `q` of bit `j`. -/
def firstB (P : Plan) (j q : Nat) : Int :=
  if q = 6 then
    (if crt P (j + 1) = crt P j then upperTop P (crt P j) (j - Rb P (crt P j)) 6
     else joinLine P (crt P (j + 1)))
  else upperTop P (crt P j) (j - Rb P (crt P j)) q

/-- The last line of the stack `q` of bit `j`: a bridge ends on the split line of the step that
removes the bit on its left. -/
def lastB (P : Plan) (j q : Nat) : Int :=
  if q = 6 then splitLine P (rmv P j) else lowerBot P (rmv P j) (j - Lb P (rmv P j)) q

/-- The stacks of stored bits: the markers and the storage stack of every bit, and the bridges
between consecutive bits. -/
def isStack (P : Plan) (j q : Nat) : Prop := j < nbits P ∧ q < 8 ∧ (q = 6 → j + 1 < nbits P)

end Tiling.Sq3.Complete
