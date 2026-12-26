module

public import SquareTiling.FollowZone
import Lean.Elab.Tactic.Omega

/-!
# The balance of squares and stacks on a line

Fix a line `t`. A square crosses `t` if it covers the rows `t - 1` and `t`. A column is a
separator of `t` if a square that crosses `t` covers it, or if its cells in the rows `t - 1`
and `t` both lie outside the region. Between two consecutive separators lies a block: there the
squares of row `t - 1` end on `t` and the squares of row `t` begin on `t`.

For a kind `K` and columns `a ≤ b`, `cB` counts the squares of kind `K` that begin on `t` in
the columns from `a` to `b - 1`, `cE` those that end on `t` there and whose stack goes on below
`t`, and `cN` the stacks of kind `K` that begin on `t` and whose home column lies there. The
balance says that `cB = cE + cN`; it holds from the left end up to every separator whenever it
holds in every block (`sep_induction`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The column `X` is a separator of line `t`. -/
def Sep (P : Plan) (L : List PRect) (t X : Int) : Prop :=
  (∃ c ∈ L, c.Covers (t - 1) ∧ c.Covers t ∧ c.x ≤ X ∧ X < c.x + c.w) ∨
    (¬ region P (X, t - 1) ∧ ¬ region P (X, t))

/-- The squares of kind `K` that begin on line `t` in the columns `a, …, b - 1`. -/
def cB (L : List PRect) (t : Int) (K : Kd) (a b : Int) : Nat :=
  L.countP fun r => decide (r.y = t ∧ kindOf r = K ∧ a ≤ r.x ∧ r.x < b)

/-- The squares of kind `K` that end on line `t` in the columns `a, …, b - 1` and whose
stack goes on below `t`. -/
def cE (P : Plan) (L : List PRect) (t : Int) (K : Kd) (a b : Int) : Nat :=
  L.countP fun r => decide (r.Covers (t - 1) ∧ r.y + r.h = t ∧ kindOf r = K ∧
    last P (labOf P L r) ≠ t ∧ a ≤ r.x ∧ r.x < b)

/-- The stacks of kind `K` that begin on line `t` and whose home column lies in the columns
`a, …, b - 1`. -/
def cN (P : Plan) (home : Stk → Int) (t : Int) (K : Kd) (a b : Int) : Nat :=
  (allStk P K).countP fun S => decide (first P S = t ∧ a ≤ home S ∧ home S < b)

/-- The balance of line `t` in the columns `a, …, b - 1`. -/
def Balanced (P : Plan) (L : List PRect) (home : Stk → Int) (t a b : Int) : Prop :=
  ∀ K, cB L t K a b = cE P L t K a b + cN P home t K a b

theorem cB_split (L : List PRect) (t : Int) (K : Kd) {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) :
    cB L t K a c = cB L t K a b + cB L t K b c := by
  unfold cB
  apply countP_or
  · intro r
    constructor
    · rintro ⟨e1, e2, e3, e4⟩
      rcases Int.lt_or_le r.x b with h | h
      · exact Or.inl ⟨e1, e2, e3, h⟩
      · exact Or.inr ⟨e1, e2, h, e4⟩
    · rintro (⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩)
      · exact ⟨e1, e2, e3, by omega⟩
      · exact ⟨e1, e2, by omega, e4⟩
  · rintro r ⟨⟨_, _, _, e1⟩, _, _, e2, _⟩; omega

theorem cE_split (P : Plan) (L : List PRect) (t : Int) (K : Kd) {a b c : Int} (h1 : a ≤ b)
    (h2 : b ≤ c) : cE P L t K a c = cE P L t K a b + cE P L t K b c := by
  unfold cE
  apply countP_or
  · intro r
    constructor
    · rintro ⟨e1, e2, e3, e4, e5, e6⟩
      rcases Int.lt_or_le r.x b with h | h
      · exact Or.inl ⟨e1, e2, e3, e4, e5, h⟩
      · exact Or.inr ⟨e1, e2, e3, e4, h, e6⟩
    · rintro (⟨e1, e2, e3, e4, e5, e6⟩ | ⟨e1, e2, e3, e4, e5, e6⟩)
      · exact ⟨e1, e2, e3, e4, e5, by omega⟩
      · exact ⟨e1, e2, e3, e4, by omega, e6⟩
  · rintro r ⟨⟨_, _, _, _, _, e1⟩, _, _, _, _, e2, _⟩; omega

theorem cN_split (P : Plan) (home : Stk → Int) (t : Int) (K : Kd) {a b c : Int} (h1 : a ≤ b)
    (h2 : b ≤ c) : cN P home t K a c = cN P home t K a b + cN P home t K b c := by
  unfold cN
  apply countP_or
  · intro S
    constructor
    · rintro ⟨e1, e2, e3⟩
      rcases Int.lt_or_le (home S) b with h | h
      · exact Or.inl ⟨e1, e2, h⟩
      · exact Or.inr ⟨e1, h, e3⟩
    · rintro (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩)
      · exact ⟨e1, e2, by omega⟩
      · exact ⟨e1, by omega, e3⟩
  · rintro S ⟨⟨_, _, e1⟩, _, e2, _⟩; omega

theorem balanced_split {P : Plan} {L : List PRect} {home : Stk → Int} {t a b c : Int}
    (h1 : a ≤ b) (h2 : b ≤ c) (hab : Balanced P L home t a b) (hbc : Balanced P L home t b c) :
    Balanced P L home t a c := by
  intro K
  rw [cB_split L t K h1 h2, cE_split P L t K h1 h2, cN_split P home t K h1 h2, hab K, hbc K]
  omega

theorem balanced_empty (P : Plan) (L : List PRect) (home : Stk → Int) (t a : Int) :
    Balanced P L home t a a := by
  intro K
  have h1 : cB L t K a a = 0 := by
    unfold cB; rw [List.countP_eq_zero]; intro r _ h; simp only [decide_eq_true_eq] at h; omega
  have h2 : cE P L t K a a = 0 := by
    unfold cE; rw [List.countP_eq_zero]; intro r _ h; simp only [decide_eq_true_eq] at h; omega
  have h3 : cN P home t K a a = 0 := by
    unfold cN; rw [List.countP_eq_zero]; intro S _ h; simp only [decide_eq_true_eq] at h; omega
  omega

/-- A greatest element of a predicate on an interval of integers. -/
theorem exists_greatest (p : Int → Prop) (a : Int) (n : Nat) :
    ∀ b, a ≤ b → b ≤ a + n → p a → ∃ t, a ≤ t ∧ t ≤ b ∧ p t ∧ ∀ y, t < y → y ≤ b → ¬ p y := by
  induction n with
  | zero =>
    intro b h1 h2 ha
    have : b = a := by omega
    subst this
    exact ⟨b, Int.le_refl _, Int.le_refl _, ha, fun y h1 h2 => by omega⟩
  | succ n ih =>
    intro b h1 h2 ha
    by_cases hb : p b
    · exact ⟨b, h1, Int.le_refl _, hb, fun y h1 h2 => by omega⟩
    · rcases Int.lt_or_le a b with hlt | hle
      · obtain ⟨t, t1, t2, t3, t4⟩ := ih (b - 1) (by omega) (by omega) ha
        refine ⟨t, t1, by omega, t3, fun y hy1 hy2 hy => ?_⟩
        rcases Int.lt_or_le y b with h | h
        · exact t4 y hy1 (by omega) hy
        · have : y = b := by omega
          subst this
          exact hb hy
      · have : b = a := by omega
        subst this
        exact absurd ha hb

/-- **Induction over the separators.** If the balance holds in every block, given that it holds
from the left end up to the separator before the block, then it holds from the left end up to
every separator. -/
theorem sep_induction {P : Plan} {L : List PRect} {home : Stk → Int} {t : Int} (X0 : Int)
    (hX0 : Sep P L t X0)
    (hblock : ∀ X' X, Sep P L t X' → Sep P L t X → X' < X →
      (∀ z, X' < z → z < X → ¬ Sep P L t z) → Balanced P L home t X0 X' →
      Balanced P L home t X' X) :
    ∀ X, Sep P L t X → X0 ≤ X → Balanced P L home t X0 X := by
  intro X hX hle
  obtain ⟨n, hn⟩ : ∃ n : Nat, X = X0 + n := ⟨(X - X0).toNat, by omega⟩
  induction n using Nat.strongRecOn generalizing X with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have : X = X0 := by omega
      subst this
      exact balanced_empty P L home t X
    · obtain ⟨X', h1, h2, h3, h4⟩ := exists_greatest (Sep P L t) X0 (n - 1) (X - 1) (by omega)
        (by omega) hX0
      have hb := ih (X' - X0).toNat (by omega) X' h3 h1 (by omega)
      exact balanced_split h1 (by omega) hb
        (hblock X' X h3 hX (by omega) (fun z hz1 hz2 => h4 z hz1 (by omega)) hb)

end Tiling.Sq3
