module

public import Init

/-!
# Tiling simply connected regions with three squares: the statements

The theorems at the end state that the tiling problem for the three squares of sides `27`,
`2126` and `680`, on simply connected regions given cell by cell, is NP-complete; that the
tiling problem for every finite list of squares is in NP; that it is in P for every list of at
most two squares; and that, unless P = NP, three is the least number of squares for which the
tiling problem is NP-complete.

* Machines, polynomial time, P, NP and NP-completeness are those of the Cook–Levin development
  on which the proofs build: deterministic single-tape Turing machines over
  {blank, 0, 1, separator}, polynomial bounds `c * (n + 1) ^ k`, P by machines that halt,
  accepting or rejecting, within a polynomial number of steps on every input and accept exactly
  the words of the language, NP by verifiers and polynomially bounded certificates, and
  polynomial-time many-one reductions. The namespace `Complexity`
  below repeats these definitions word for word.
* A region is a nonempty finite set of cells of the square grid such that the set and its
  complement are connected. The input word describes a region by a bitmap; a word that does
  not describe a region is not in the language. A square of side `s` is the rectangle of
  width `s` and height `s`; a tiling covers the region with pairwise disjoint translates of
  the given squares.
* Only Lean core is imported. The definitions of the namespace `Tiling` below are those of the
  library and of the library of tilings by rectangles on which it builds, word for word;
  `SquareTilingSolution.lean` proves the theorems without importing this file.
-/

@[expose] public section

namespace Complexity

/-- Tape symbols: the blank, the two bits, and a separator `sep` (a work symbol). -/
inductive Symbol where
  | blank | bit (value : Bool) | sep

/-- A head movement: one cell left, none, or one cell right. -/
inductive Move where
  | left | stay | right

/-- A two-way infinite tape: `right` is the scanned cell and the cells to its right,
`left` the cells to its left, nearest first; all other cells are blank. -/
structure Tape where
  left : List Symbol
  right : List Symbol

namespace Tape

/-- The scanned symbol (blank beyond the stored cells). -/
def read (t : Tape) : Symbol := t.right.headD .blank

/-- Overwrite the scanned cell with `a`. -/
def write (a : Symbol) (t : Tape) : Tape :=
  { t with right := a :: t.right.drop 1 }

/-- Move the head by `d`, storing a blank cell when it moves past the stored cells. -/
def move (d : Move) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
    match t.left with
    | [] => ⟨[], .blank :: t.right⟩
    | a :: rest => ⟨rest, a :: t.right⟩
  | .right =>
    match t.right with
    | [] => ⟨.blank :: t.left, []⟩
    | a :: rest => ⟨a :: t.left, rest⟩

/-- The tape holding `input` as bits, head on its first cell, blank elsewhere. -/
def ofInput (input : List Bool) : Tape := ⟨[], input.map Symbol.bit⟩

/-- The longest prefix of a symbol list made of bits, as a binary word. -/
def bits : List Symbol → List Bool
  | .bit b :: rest => b :: bits rest
  | _ => []

/-- The output: the bits from the head rightward, up to the first non-bit cell. -/
def output (t : Tape) : List Bool := bits t.right

end Tape

/-- An instruction: `halt b` (`true` accepts), or write, move, and enter state `next`. -/
inductive Instruction (states : Nat) where
  | halt (decision : Bool)
  | step (write : Symbol) (move : Move) (next : Fin states)

/-- A deterministic single-tape Turing machine: control states `Fin (states + 1)`,
a start state, and an instruction for every control state and scanned symbol. -/
structure Machine where
  states : Nat
  start : Fin (states + 1)
  code : Fin (states + 1) → Symbol → Instruction (states + 1)

/-- A configuration of `M`: control state and tape (with head). -/
structure Config (M : Machine) where
  state : Fin (M.states + 1)
  tape : Tape

/-- The initial configuration on `input`: start state, input tape (`Tape.ofInput`). -/
def initial (M : Machine) (input : List Bool) : Config M :=
  ⟨M.start, Tape.ofInput input⟩

/-- One step from `c`: `.inl (b, tape)` on `halt b`, else the next configuration. -/
def step (M : Machine) (c : Config M) : (Bool × Tape) ⊕ Config M :=
  match M.code c.state c.tape.read with
  | .halt b => .inl (b, c.tape)
  | .step a d q => .inr ⟨q, (c.tape.write a).move d⟩

/-- `run M fuel c` executes at most `fuel` steps from `c`. It is `some (b, t)` if
the machine executes `halt b` within these steps (halting counts as a step),
`t` being the final tape, and `none` if it has not halted after `fuel` steps. -/
def run (M : Machine) : Nat → Config M → Option (Bool × Tape)
  | 0, _ => none
  | fuel + 1, c =>
    match M.code c.state c.tape.read with
    | .halt b => some (b, c.tape)
    | .step a d q => run M fuel ⟨q, (c.tape.write a).move d⟩

/-- `run` from the initial configuration on `input`. -/
def runInput (M : Machine) (fuel : Nat) (input : List Bool) :
    Option (Bool × Tape) := run M fuel (initial M input)

/-- Binary words. -/
abbrev Word := List Bool
/-- A language (decision problem): a set of binary words. -/
abbrev Language := Word → Prop

/-- The bound `c * (n + 1) ^ k`. Every polynomial in `n` with natural coefficients
is at most such a bound, so these bounds express polynomial time and length.
`Nat.pow` is written out so that this term is the same when Mathlib is imported. -/
def powerBound (coefficient exponent inputSize : Nat) : Nat :=
  coefficient * Nat.pow (inputSize + 1) exponent

/-- The pair `(x, y)` as one word, `|x|` ones, a zero, `x`, `y`: how NP verifiers get input. -/
def pairWords (x y : Word) : Word :=
  List.replicate x.length true ++ false :: (x ++ y)

/-- `M` accepts `input`: its run on `input` halts with decision `true`. -/
def Accepts (M : Machine) (input : Word) : Prop :=
  ∃ time tape, runInput M time input = some (true, tape)

/-- `M` halts, accepting or rejecting, within `c * (n + 1) ^ k` steps on every input. -/
def PolynomialTimeMachine (M : Machine) : Prop :=
  ∃ coefficient exponent, ∀ input : Word,
    ∃ time decision tape,
      time ≤ powerBound coefficient exponent input.length ∧
      runInput M time input = some (decision, tape)

/-- Deterministic polynomial-time decision of a binary-word language. -/
def InP (L : Language) : Prop :=
  ∃ M : Machine, PolynomialTimeMachine M ∧
    ∀ input, L input ↔ Accepts M input

/-- `f` is computable in polynomial time: one machine, on every input `x` of
length `n`, halts with decision `true` within `c * (n + 1) ^ k` steps, with
`f x` as the output (`Tape.output`) of its final tape. -/
def PolyTime (f : Word → Word) : Prop :=
  ∃ M : Machine, ∃ coefficient exponent, ∀ input : Word,
    ∃ time tape,
      time ≤ powerBound coefficient exponent input.length ∧
      runInput M time input = some (true, tape) ∧
      tape.output = f input

/-- NP, in its certificate (verifier) form: some polynomial-time machine `M` and
bound `p n = c * (n + 1) ^ k` satisfy, for every word `x`: `x ∈ L` iff `M`
accepts `pairWords x w` for some certificate `w` with `|w| ≤ p |x|`. -/
def InNP (L : Language) : Prop :=
  ∃ M : Machine, ∃ coefficient exponent,
    PolynomialTimeMachine M ∧
    ∀ input, L input ↔
      ∃ witness : Word,
        witness.length ≤ powerBound coefficient exponent input.length ∧
        Accepts M (pairWords input witness)

/-- Karp reducibility: a polynomial-time `f` with `x ∈ A ↔ f x ∈ B` for every word `x`. -/
def PolyRed (A B : Language) : Prop :=
  ∃ f : Word → Word, PolyTime f ∧ ∀ input, A input ↔ B (f input)

/-- `L` is NP-hard: every language in NP reduces to `L`. -/
def NPHard (L : Language) : Prop :=
  ∀ A : Language, InNP A → PolyRed A L

/-- `L` is NP-complete: `L` is in NP and is NP-hard. -/
def NPComplete (L : Language) : Prop :=
  InNP L ∧ NPHard L

end Complexity

namespace Tiling

/-- A cell of the square grid. The cell `(x, y)` is the unit square `[x, x + 1] × [y, y + 1]`;
`x` increases to the east and `y` increases to the south. -/
abbrev Cell := Int × Int

/-- Two cells are adjacent: they share a side. -/
def Adjacent (c d : Cell) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

/-- `Joined S c d`: the cell `d` is reached from the cell `c` by a sequence of cells in which
consecutive cells are adjacent and every cell after `c` belongs to `S`. -/
inductive Joined (S : Cell → Prop) : Cell → Cell → Prop where
  | refl (c : Cell) : Joined S c c
  | step {c d e : Cell} (path : Joined S c d) (adjacent : Adjacent d e) (mem : S e) : Joined S c e

/-- A set of cells is connected: any two of its cells are joined by a sequence of cells of the
set in which consecutive cells are adjacent. -/
def Connected (S : Cell → Prop) : Prop :=
  ∀ c d, S c → S d → Joined S c d

/-- A region: a nonempty finite set of cells such that both the set and its complement in the
grid are connected (a finite simply connected region). -/
def IsRegion (S : Cell → Prop) : Prop :=
  (∃ c, S c) ∧ (∃ cells : List Cell, ∀ c, S c → c ∈ cells) ∧
    Connected S ∧ Connected (fun c => ¬ S c)

/-- The pairing `(a + b)² + a` of two natural numbers, which is injective. -/
def pair (a b : Nat) : Nat := (a + b) * (a + b) + a

/-- The set of cells that a binary word describes: the cell `(x, y)` with `x, y ≥ 1` belongs
to the set if and only if the bit of the word at the position `2 ((x + y)² + x)` is `1`. Bits
beyond the end of the word count as `0`. -/
def wordCells (u : List Bool) (c : Cell) : Prop :=
  1 ≤ c.1 ∧ 1 ≤ c.2 ∧ u[2 * pair c.1.toNat c.2.toNat]? = some true

/-- The cell `c` lies in the rectangle of width `w` and height `h` whose north-west cell is
`p`: the rectangle consists of the cells `(p.1 + i, p.2 + j)` with `0 ≤ i < w`, `0 ≤ j < h`. -/
def InRect (w h : Nat) (p c : Cell) : Prop :=
  p.1 ≤ c.1 ∧ c.1 < p.1 + w ∧ p.2 ≤ c.2 ∧ c.2 < p.2 + h

/-- A tiling of the set `S` by rectangles with sizes in `sizes`: a list of placed rectangles
`(w, h, p)`, with width `w`, height `h` and north-west cell `p`, that have sizes in `sizes`,
are pairwise disjoint, and whose union is `S`. -/
def IsRectTiling (sizes : List (Nat × Nat)) (S : Cell → Prop)
    (placed : List (Nat × Nat × Cell)) : Prop :=
  (∀ t, t ∈ placed → (t.1, t.2.1) ∈ sizes) ∧
  placed.Pairwise (fun t t' => ∀ c, ¬ (InRect t.1 t.2.1 t.2.2 c ∧ InRect t'.1 t'.2.1 t'.2.2 c)) ∧
  ∀ c, S c ↔ ∃ t, t ∈ placed ∧ InRect t.1 t.2.1 t.2.2 c

/-- The tiling problem for a fixed set of rectangles: the words that describe a region which
has a tiling by rectangles with sizes in `sizes`. A word that does not describe a region is
not in the language. -/
def RectTiling (sizes : List (Nat × Nat)) (u : List Bool) : Prop :=
  IsRegion (wordCells u) ∧ ∃ placed, IsRectTiling sizes (wordCells u) placed

/-- The three squares of sides `27`, `2126` and `680`. -/
def threeSquares : List (Nat × Nat) := [(27, 27), (2126, 2126), (680, 680)]

/-- The squares with the sides `sides`, as rectangles: the square of side `s` has width `s`
and height `s`. -/
def squares (sides : List Nat) : List (Nat × Nat) := sides.map fun s => (s, s)

open Complexity

/-- `P = NP`: every language in NP is in P. -/
def PEqualsNP : Prop := ∀ L : Language, InNP L → InP L

/-- `k` is least possible for the number of squares: some list of `k` distinct positive sides
gives an NP-complete tiling problem, and every list of fewer sides gives a problem that is in P
and not NP-complete. -/
def LeastSquares (k : Nat) : Prop :=
  (∃ sides : List Nat, sides.Nodup ∧ sides.length = k ∧ (∀ s ∈ sides, 0 < s) ∧
      NPComplete (RectTiling (squares sides))) ∧
    ∀ sides : List Nat, sides.length < k →
      InP (RectTiling (squares sides)) ∧ ¬ NPComplete (RectTiling (squares sides))

/-- **The tiling problem for the three squares of sides `27`, `2126` and `680` is
NP-complete.** -/
theorem threeSquares_np_complete : NPComplete (RectTiling threeSquares) := by sorry

/-- **For every finite list of squares, the tiling problem for regions is in NP.** -/
theorem squareTiling_inNP (sides : List Nat) : InNP (RectTiling (squares sides)) := by sorry

/-- **For every list of at most two squares, the tiling problem for regions is in P.** -/
theorem squareTiling_inP_of_length_le_two (sides : List Nat) (h : sides.length ≤ 2) :
    InP (RectTiling (squares sides)) := by sorry

/-- **Three squares are least possible.** Unless P = NP, three is the least number of squares
for which the tiling problem is NP-complete. -/
theorem leastSquares : ¬ PEqualsNP ↔ LeastSquares 3 := by sorry

end Tiling
