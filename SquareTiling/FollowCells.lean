module

public import SquareTiling.FollowCount
import Lean.Elab.Tactic.Omega

/-!
# Widths of the squares in an interval of a row

A column `X` is a cut of row `y` if no square of the row covers both the column `X - 1` and
the column `X`. Between two cuts, the squares of a tiling that cover row `y` cover exactly
the cells of the tiled set in these columns, so the sum of their widths is the number of these
cells (`wsum_eq_cells`). Together with the lemma on widths this determines how many squares
of each kind stand between two cuts.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The number of the cells `(a, y), …, (a + n - 1, y)` that lie in `S`. -/
noncomputable def cells (S : Cell → Prop) (y a : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => (@ite Nat (S (a, y)) (Classical.propDecidable _) 1 0) + cells S y (a + 1) n

theorem cells_succ_pos {S : Cell → Prop} {y a : Int} {n : Nat} (h : S (a, y)) :
    cells S y a (n + 1) = 1 + cells S y (a + 1) n := by
  simp only [cells]
  rw [ite_eq_left h]

theorem cells_succ_neg {S : Cell → Prop} {y a : Int} {n : Nat} (h : ¬ S (a, y)) :
    cells S y a (n + 1) = cells S y (a + 1) n := by
  simp only [cells]
  rw [ite_eq_right h]
  omega

theorem cells_add (S : Cell → Prop) (y : Int) (m : Nat) :
    ∀ (a : Int) (n : Nat), cells S y a (m + n) = cells S y a m + cells S y (a + m) n := by
  induction m with
  | zero => intro a n; simp [cells]
  | succ m ih =>
    intro a n
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [cells]
    rw [ih (a + 1) n, show a + 1 + (m : Int) = a + ((m + 1 : Nat) : Int) by omega]
    omega

theorem cells_full {S : Cell → Prop} {y : Int} (n : Nat) :
    ∀ a, (∀ i : Nat, i < n → S (a + i, y)) → cells S y a n = n := by
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a h
    rw [cells_succ_pos (by simpa using h 0 (by omega)),
      ih (a + 1) (fun i hi => by rw [show a + 1 + (i : Int) = a + ((i + 1 : Nat) : Int) by omega]
                                 exact h (i + 1) (by omega))]
    omega

theorem cells_empty {S : Cell → Prop} {y : Int} (n : Nat) :
    ∀ a, (∀ i : Nat, i < n → ¬ S (a + i, y)) → cells S y a n = 0 := by
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a h
    rw [cells_succ_neg (by simpa using h 0 (by omega)),
      ih (a + 1) (fun i hi => by rw [show a + 1 + (i : Int) = a + ((i + 1 : Nat) : Int) by omega]
                                 exact h (i + 1) (by omega))]

theorem cells_le (S : Cell → Prop) (y : Int) (n : Nat) : ∀ a, cells S y a n ≤ n := by
  induction n with
  | zero => intro a; simp [cells]
  | succ n ih =>
    intro a
    have := ih (a + 1)
    simp only [cells]
    split <;> omega

/-- The squares of row `y` that begin in the columns from `a` to `c - 1` are those that
begin from `a` to `b - 1` and those that begin from `b` to `c - 1`. -/
theorem cntBetween_split (L : List PRect) (y : Int) (K : Kd) {a b c : Int} (h1 : a ≤ b)
    (h2 : b ≤ c) : cntBetween L y K a c = cntBetween L y K a b + cntBetween L y K b c := by
  unfold cntBetween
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

theorem cntBetween_empty (L : List PRect) (y : Int) (K : Kd) (a : Int) :
    cntBetween L y K a a = 0 := by
  unfold cntBetween
  rw [List.countP_eq_zero]
  intro r _ h
  simp only [decide_eq_true_eq] at h
  omega

/-- The weighted count of the squares of row `y` that begin in the columns from `a` to
`b - 1`: the sum of their widths. -/
def wsum (L : List PRect) (y a b : Int) : Nat :=
  27 * cntBetween L y .a a b + 2126 * cntBetween L y .b a b + 680 * cntBetween L y .c a b

/-- The column `X` is a cut of row `y`: no square of the row covers both `X - 1` and `X`. -/
def IsCut (L : List PRect) (y X : Int) : Prop :=
  ∀ r ∈ L, r.Covers y → r.x + r.w ≤ X ∨ X ≤ r.x

theorem width_of_kind {S : Cell → Prop} {L : List PRect} (T : Tiles S L) {r : PRect}
    (hr : r ∈ L) :
    (kindOf r = .a ∧ r.w = 27) ∨ (kindOf r = .b ∧ r.w = 2126) ∨ (kindOf r = .c ∧ r.w = 680) := by
  have := (T.size r hr).1
  cases hk : kindOf r <;> rw [hk] at this <;> simp only [Kd.width] at this
  · exact Or.inl ⟨rfl, this⟩
  · exact Or.inr (Or.inl ⟨rfl, this⟩)
  · exact Or.inr (Or.inr ⟨rfl, this⟩)

/-- The squares of the row that begin in the columns of one square `r` of the row. -/
theorem cntBetween_one {L : List PRect} (D : RowDisj L) {r : PRect}
    (hr : r ∈ L) {y : Int} (hc : r.Covers y) (K : Kd) :
    cntBetween L y K r.x (r.x + r.w) = if kindOf r = K then 1 else 0 := by
  have huniq : ∀ r' ∈ L, r'.Covers y → r.x ≤ r'.x → r'.x < r.x + r.w → r' = r := by
    intro r' hr' hc' h1 h2
    apply Classical.byContradiction
    intro hne
    have := D.disj r' hr' r hr y hc' hc hne
    have := D.wpos r' hr'
    omega
  split
  · rename_i hk
    have hle : cntBetween L y K r.x (r.x + r.w) ≤ 1 := by
      unfold cntBetween
      apply countP_le_one D.nodup
      intro a ha b hb h1 h2
      simp only [decide_eq_true_eq] at h1 h2
      rw [huniq a ha h1.1 h1.2.2.1 h1.2.2.2, huniq b hb h2.1 h2.2.2.1 h2.2.2.2]
    have hpos := cntBetween_pos (a := r.x) (b := r.x + r.w) hr hc hk (Int.le_refl r.x)
      (by have := D.wpos r hr; omega)
    omega
  · rename_i hk
    unfold cntBetween
    rw [List.countP_eq_zero]
    intro r' hr' h
    simp only [decide_eq_true_eq] at h
    have := huniq r' hr' h.1 h.2.2.1 h.2.2.2
    subst this
    exact hk h.2.1

/-- **The widths of the squares between two cuts** add up to the number of cells of the
tiled set between them. -/
theorem wsum_eq_cells {S : Cell → Prop} {L : List PRect} (T : Tiles S L) (D : RowDisj L)
    (y : Int) (n : Nat) :
    ∀ a, IsCut L y a → IsCut L y (a + n) → wsum L y a (a + n) = cells S y a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha hb
    cases n with
    | zero =>
      simp only [Int.natCast_zero, Int.add_zero, cells]
      unfold wsum
      simp only [cntBetween_empty]
    | succ n =>
      by_cases hS : S (a, y)
      · obtain ⟨r, hr, ⟨hx1, hx2⟩, hcov⟩ := T.rect_of_mem hS
        have hrx : r.x = a := by
          rcases ha r hr hcov with h | h <;> omega
        have hW := width_of_kind T hr
        have hWn : r.w ≤ n + 1 := by
          rcases hb r hr hcov with h | h
          · omega
          · push_cast at h; omega
        -- the columns of `r`
        have hfull : cells S y a r.w = r.w :=
          cells_full r.w a (fun i hi => T.cell_mem hr (by omega) (by omega) hcov)
        have hsplit := cells_add S y r.w a (n + 1 - r.w)
        rw [show r.w + (n + 1 - r.w) = n + 1 by omega, hfull] at hsplit
        -- the cut after `r`
        have hcut : IsCut L y (a + r.w) := by
          intro r' hr' hc'
          by_cases he : r' = r
          · subst he; omega
          · rcases D.disj r' hr' r hr y hc' hcov he with h | h <;> omega
        have hrest := ih (n + 1 - r.w) (by have := D.wpos r hr; omega) (a + r.w) hcut
          (by rw [show a + (r.w : Int) + ((n + 1 - r.w : Nat) : Int) = a + ((n + 1 : Nat) : Int)
                by omega]; exact hb)
        rw [show a + (r.w : Int) + ((n + 1 - r.w : Nat) : Int) = a + ((n + 1 : Nat) : Int)
          by omega] at hrest
        have hs : ∀ K, cntBetween L y K a (a + ((n + 1 : Nat) : Int)) =
            (if kindOf r = K then 1 else 0) + cntBetween L y K (a + r.w) (a + ((n + 1 : Nat) : Int)) := by
          intro K
          rw [cntBetween_split L y K (show a ≤ a + r.w by omega) (by omega), ← hrx,
            cntBetween_one D hr hcov K]
        unfold wsum at hrest ⊢
        rw [hs .a, hs .b, hs .c]
        rw [hsplit, ← hrest]
        rcases hW with ⟨hk, hw⟩ | ⟨hk, hw⟩ | ⟨hk, hw⟩ <;> rw [hk] <;> simp only [hw] <;> simp <;>
          omega
      · have hcut : IsCut L y (a + 1) := by
          intro r' hr' hc'
          rcases ha r' hr' hc' with h | h
          · left; omega
          · rcases Int.lt_or_le a r'.x with h' | h'
            · right; omega
            · exfalso
              apply hS
              exact T.cell_mem hr' (by omega) (by have := D.wpos r' hr'; omega) hc'
        have hrest := ih n (by omega) (a + 1) hcut
          (by rw [show a + 1 + (n : Int) = a + ((n + 1 : Nat) : Int) by omega]; exact hb)
        rw [show a + 1 + (n : Int) = a + ((n + 1 : Nat) : Int) by omega] at hrest
        have hs : ∀ K, cntBetween L y K a (a + ((n + 1 : Nat) : Int)) =
            cntBetween L y K (a + 1) (a + ((n + 1 : Nat) : Int)) := by
          intro K
          rw [cntBetween_split L y K (show a ≤ a + 1 by omega) (by omega)]
          have h0 : cntBetween L y K a (a + 1) = 0 := by
            unfold cntBetween
            rw [List.countP_eq_zero]
            intro r' hr' h
            simp only [decide_eq_true_eq] at h
            apply hS
            exact T.cell_mem hr' (by omega) (by have := D.wpos r' hr'; omega) h.1
          omega
        unfold wsum at hrest ⊢
        rw [hs .a, hs .b, hs .c, cells_succ_neg hS, hrest]

end Tiling.Sq3
