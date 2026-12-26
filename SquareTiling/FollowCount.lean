module

public import SquareTiling.Rows
import Lean.Elab.Tactic.Omega

/-!
# Counting squares in a row, and the labels by rank

For a list of placed rectangles, `cntLeft L y K X` is the number of squares of kind `K` that
cover row `y` and begin left of column `X`, and `cntRow L y K` the number of squares of kind
`K` that cover row `y`. In a list without repetitions whose squares are disjoint in every
row, these numbers increase by at most one from a column to the next, so every number below
`cntRow L y K` is the rank of exactly one square (`exists_rank`).

The stacks of a kind present in row `y`, from left to right, form the list `expK P y K`. The
label of a square is the stack of its kind whose rank in the row of its top line is the rank
of the square among the squares of its kind (`labOf`). The proposition that every tiling
follows the stacks says, among other things, that in every row the labels of the squares of
each kind are exactly the present stacks of that kind, in their order (`RankOK`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Counting with `countP` -/

theorem countP_or {α : Type} (L : List α) (p q s : α → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred s] (h : ∀ a, p a ↔ q a ∨ s a) (hx : ∀ a, ¬ (q a ∧ s a)) :
    L.countP (fun a => decide (p a)) =
      L.countP (fun a => decide (q a)) + L.countP (fun a => decide (s a)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.countP_cons, ih]
    have h1 := h a
    have h2 := hx a
    by_cases hq : q a <;> by_cases hs : s a <;> simp_all <;> omega

theorem countP_le_one {α : Type} {L : List α} (hL : L.Nodup) (p : α → Bool)
    (h : ∀ a ∈ L, ∀ b ∈ L, p a = true → p b = true → a = b) : L.countP p ≤ 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.countP_cons]
    by_cases ha : p a = true
    · have h0 : L.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro b hb hpb
        have e := h a List.mem_cons_self b (List.mem_cons_of_mem _ hb) ha hpb
        subst e
        exact hL.1 hb
      simp [ha, h0]
    · have := ih hL.2 (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      simp [ha]
      omega

/-! ## Lists of squares that are disjoint in every row -/

/-- A list of placed rectangles without repetitions, of positive widths, any two of which are
side by side in every row that both cover. -/
structure RowDisj (L : List PRect) : Prop where
  nodup : L.Nodup
  disj : ∀ r ∈ L, ∀ r' ∈ L, ∀ y, r.Covers y → r'.Covers y → r ≠ r' →
    r.x + r.w ≤ r'.x ∨ r'.x + r'.w ≤ r.x
  wpos : ∀ r ∈ L, 1 ≤ r.w

/-- The squares of a tiling without repetitions are disjoint in every row. -/
theorem RowDisj.of_tiles {S : Cell → Prop} {L : List PRect} (T : Tiles S L) (hL : L.Nodup) :
    RowDisj L where
  nodup := hL
  disj := fun _ hr _ hr' _ h1 h2 hne => T.disjoint_row hr hr' h1 h2 hne
  wpos := fun _ hr => by have := T.width_pos hr; omega

/-- The number of squares of kind `K` of the list that cover row `y` and begin left of
column `X`. -/
def cntLeft (L : List PRect) (y : Int) (K : Kd) (X : Int) : Nat :=
  L.countP fun r => decide (r.Covers y ∧ kindOf r = K ∧ r.x < X)

/-- The number of squares of kind `K` of the list that cover row `y` and begin on column
`X`. -/
def cntAt (L : List PRect) (y : Int) (K : Kd) (X : Int) : Nat :=
  L.countP fun r => decide (r.Covers y ∧ kindOf r = K ∧ r.x = X)

/-- The number of squares of kind `K` of the list that cover row `y` and begin in the
columns from `a` to `b - 1`. -/
def cntBetween (L : List PRect) (y : Int) (K : Kd) (a b : Int) : Nat :=
  L.countP fun r => decide (r.Covers y ∧ kindOf r = K ∧ a ≤ r.x ∧ r.x < b)

/-- The number of squares of kind `K` of the list that cover row `y`. -/
def cntRow (L : List PRect) (y : Int) (K : Kd) : Nat :=
  L.countP fun r => decide (r.Covers y ∧ kindOf r = K)

theorem cntLeft_add (L : List PRect) (y : Int) (K : Kd) {a b : Int} (h : a ≤ b) :
    cntLeft L y K b = cntLeft L y K a + cntBetween L y K a b := by
  unfold cntLeft cntBetween
  apply countP_or
  · intro r
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Int.lt_or_le r.x a with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, h, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, _, h4⟩)
      · exact ⟨h1, h2, by omega⟩
      · exact ⟨h1, h2, h4⟩
  · rintro r ⟨⟨_, _, h1⟩, _, _, h2, _⟩; omega

theorem cntLeft_succ (L : List PRect) (y : Int) (K : Kd) (X : Int) :
    cntLeft L y K (X + 1) = cntLeft L y K X + cntAt L y K X := by
  unfold cntLeft cntAt
  apply countP_or
  · intro r
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Int.lt_or_le r.x X with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, by omega⟩
      · exact ⟨h1, h2, by omega⟩
  · rintro r ⟨⟨_, _, h1⟩, _, _, h2⟩; omega

theorem cntLeft_mono (L : List PRect) (y : Int) (K : Kd) {a b : Int} (h : a ≤ b) :
    cntLeft L y K a ≤ cntLeft L y K b := by
  rw [cntLeft_add L y K h]; omega

theorem cntLeft_le_row (L : List PRect) (y : Int) (K : Kd) (X : Int) :
    cntLeft L y K X ≤ cntRow L y K := by
  unfold cntLeft cntRow
  apply List.countP_mono_left
  intro r _ h
  simp only [decide_eq_true_eq] at h ⊢
  exact ⟨h.1, h.2.1⟩

theorem cntAt_le_one {L : List PRect} (D : RowDisj L) (y : Int) (K : Kd) (X : Int) :
    cntAt L y K X ≤ 1 := by
  unfold cntAt
  apply countP_le_one D.nodup
  intro a ha b hb h1 h2
  simp only [decide_eq_true_eq] at h1 h2
  apply Classical.byContradiction
  intro hne
  have := D.disj a ha b hb y h1.1 h2.1 hne
  have := D.wpos a ha
  have := D.wpos b hb
  omega

theorem cntAt_pos {L : List PRect} {y : Int} {K : Kd} {X : Int} (h : 0 < cntAt L y K X) :
    ∃ r ∈ L, r.Covers y ∧ kindOf r = K ∧ r.x = X := by
  unfold cntAt at h
  obtain ⟨r, hr, h⟩ := List.countP_pos_iff.mp h
  simp only [decide_eq_true_eq] at h
  exact ⟨r, hr, h⟩

theorem cntBetween_pos {L : List PRect} {y : Int} {K : Kd} {r : PRect} (hr : r ∈ L)
    (hc : r.Covers y) (hk : kindOf r = K) {a b : Int} (h1 : a ≤ r.x) (h2 : r.x < b) :
    0 < cntBetween L y K a b := by
  unfold cntBetween
  apply List.countP_pos_iff.mpr
  exact ⟨r, hr, by simp only [decide_eq_true_eq]; exact ⟨hc, hk, h1, h2⟩⟩

/-- A square of the row lies left of a column: the count up to that column is greater than
its rank. -/
theorem cntLeft_lt {L : List PRect} {y : Int} {K : Kd} {r : PRect} (hr : r ∈ L)
    (hc : r.Covers y) (hk : kindOf r = K) {X : Int} (h : r.x < X) :
    cntLeft L y K r.x < cntLeft L y K X := by
  rw [cntLeft_add L y K (Int.le_of_lt h)]
  have := cntBetween_pos hr hc hk (Int.le_refl _) h
  omega

/-- The count is `0` left of all squares. -/
theorem cntLeft_zero {L : List PRect} {y : Int} {K : Kd} {X : Int} (h : ∀ r ∈ L, X ≤ r.x) :
    cntLeft L y K X = 0 := by
  unfold cntLeft
  rw [List.countP_eq_zero]
  intro r hr hp
  simp only [decide_eq_true_eq] at hp
  have := h r hr
  omega

/-- The count is the number in the row right of all squares. -/
theorem cntLeft_full {L : List PRect} {y : Int} {K : Kd} {X : Int} (h : ∀ r ∈ L, r.x < X) :
    cntLeft L y K X = cntRow L y K := by
  unfold cntLeft cntRow
  apply List.countP_congr
  intro r hr
  have := h r hr
  simp only [decide_eq_true_eq]
  constructor
  · intro h; exact ⟨h.1, h.2.1⟩
  · intro h; exact ⟨h.1, h.2, this⟩

theorem exists_lower_bound (L : List PRect) : ∃ X, ∀ r ∈ L, X ≤ r.x := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨X, hX⟩ := ih
    refine ⟨if a.x ≤ X then a.x else X, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · split <;> omega
    · have := hX r hr
      split <;> omega

theorem exists_upper_bound (L : List PRect) : ∃ X, ∀ r ∈ L, r.x < X := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨X, hX⟩ := ih
    refine ⟨if a.x < X then X else a.x + 1, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · split <;> omega
    · have := hX r hr
      split <;> omega

/-- **Every rank in a row belongs to a square.** -/
theorem exists_rank {L : List PRect} (D : RowDisj L) (y : Int) (K : Kd) {i : Nat}
    (hi : i < cntRow L y K) : ∃ r ∈ L, r.Covers y ∧ kindOf r = K ∧ cntLeft L y K r.x = i := by
  obtain ⟨X0, h0⟩ := exists_lower_bound L
  obtain ⟨X1, h1⟩ := exists_upper_bound L
  have f0 : cntLeft L y K X0 = 0 := cntLeft_zero h0
  have f1 : cntLeft L y K X1 = cntRow L y K := cntLeft_full h1
  have hX : X0 ≤ X1 := by
    apply Classical.byContradiction
    intro hlt
    have := cntLeft_mono L y K (show X1 ≤ X0 by omega)
    omega
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := exists_least (fun X => i < cntLeft L y K (X + 1)) X0
    (X1 - X0).toNat X1 hX (by omega)
    (by have := cntLeft_mono L y K (show X1 ≤ X1 + 1 by omega); omega)
  have hle : cntLeft L y K t ≤ i := by
    rcases Int.lt_or_le X0 t with h | h
    · have := ht4 (t - 1) (by omega) (by omega)
      simp only [Int.sub_add_cancel] at this
      omega
    · have : t = X0 := by omega
      subst this
      omega
  have hs := cntLeft_succ L y K t
  have hat := cntAt_le_one D y K t
  have hpos : 0 < cntAt L y K t := by omega
  obtain ⟨r, hr, hc, hk, hx⟩ := cntAt_pos hpos
  exact ⟨r, hr, hc, hk, by rw [hx]; omega⟩

/-! ## The order of the stacks -/

instance (S S' : Stk) : Decidable (StkLt S S') := by
  cases S <;> cases S' <;> unfold StkLt <;> infer_instance

theorem StkLt.irrefl (S : Stk) : ¬ StkLt S S := by
  cases S <;> simp [StkLt]

theorem StkLt.asymm {S S' : Stk} (h : StkLt S S') : ¬ StkLt S' S := by
  cases S <;> cases S' <;> simp_all [StkLt] <;> omega

theorem StkLt.trans' {S S' S'' : Stk} (h1 : StkLt S S') (h2 : StkLt S' S'') : StkLt S S'' := by
  cases S <;> cases S' <;> cases S'' <;> simp_all [StkLt] <;> omega

theorem StkLt.kind {S S' : Stk} (h : StkLt S S') : S.kind = S'.kind := by
  cases S <;> cases S' <;> simp_all [StkLt, Stk.kind]

/-- In a list sorted strictly by `StkLt`, the order of the indices is the order of the
stacks. -/
theorem idx_lt_iff {l : List Stk} (hl : l.Pairwise StkLt) {i j : Nat} {S S' : Stk}
    (hi : l[i]? = some S) (hj : l[j]? = some S') : i < j ↔ StkLt S S' := by
  have hpw := List.pairwise_iff_getElem.mp hl
  obtain ⟨hi1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj1, rfl⟩ := List.getElem?_eq_some_iff.mp hj
  constructor
  · intro h; exact hpw i j hi1 hj1 h
  · intro h
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · exact h'
    · subst h'; exact absurd h (StkLt.irrefl _)
    · exact absurd (hpw j i hj1 hi1 h') (StkLt.asymm h)

theorem idx_eq_iff {l : List Stk} (hl : l.Pairwise StkLt) {i j : Nat} {S S' : Stk}
    (hi : l[i]? = some S) (hj : l[j]? = some S') : i = j ↔ S = S' := by
  constructor
  · intro h; subst h; rw [hi] at hj; exact Option.some.inj hj
  · intro h
    subst h
    rcases Nat.lt_trichotomy i j with h' | h' | h'
    · exact absurd ((idx_lt_iff hl hi hj).mp h') (StkLt.irrefl _)
    · exact h'
    · exact absurd ((idx_lt_iff hl hj hi).mp h') (StkLt.irrefl _)

/-- The index of an element of a sorted list is the number of smaller elements. -/
theorem idx_count {l : List Stk} (hl : l.Pairwise StkLt) {i : Nat} {S : Stk}
    (hi : l[i]? = some S) : l.countP (fun S' => decide (StkLt S' S)) = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rw [List.countP_cons_of_neg (by simp [StkLt.irrefl])]
      rw [List.countP_eq_zero]
      intro b hb h
      simp only [decide_eq_true_eq] at h
      exact StkLt.asymm (hl.1 b hb) h
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      have hS : S ∈ l := List.mem_iff_getElem?.mpr ⟨i, hi⟩
      rw [List.countP_cons_of_pos (by simpa using hl.1 S hS), ih hl.2 hi]

/-- An element of a sorted list sits at the index given by the number of smaller elements. -/
theorem get_count {l : List Stk} (hl : l.Pairwise StkLt) {S : Stk} (hS : S ∈ l) :
    l[l.countP (fun S' => decide (StkLt S' S))]? = some S := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hS
  rw [idx_count hl hi]
  exact hi

/-! ## Stacks present in a row -/

/-- All stacks of a kind, from left to right. -/
def allStk (P : Plan) : Kd → List Stk
  | .b => (List.range (7 * nBits P - 1)).map Stk.b
  | .c => (List.range (nBits P)).map Stk.c
  | .a => ((List.range (nSigs P)).map Stk.a).reverse

theorem mem_allStk {P : Plan} {K : Kd} {S : Stk} : S ∈ allStk P K ↔ S.kind = K ∧ S.Valid P := by
  cases K <;> cases S <;> simp [allStk, Stk.kind, Stk.Valid] <;> omega

theorem allStk_sorted (P : Plan) (K : Kd) : (allStk P K).Pairwise StkLt := by
  cases K
  · simp only [allStk, List.pairwise_reverse, List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => by simp [StkLt]; omega)
  · simp only [allStk, List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => by simp [StkLt]; omega)
  · simp only [allStk, List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h => by simp [StkLt]; omega)

/-- The stacks of kind `K` present in row `y`, from left to right. -/
def expK (P : Plan) (y : Int) (K : Kd) : List Stk :=
  (allStk P K).filter fun S => decide (first P S ≤ y ∧ y < last P S)

theorem mem_expK {P : Plan} {y : Int} {K : Kd} {S : Stk} :
    S ∈ expK P y K ↔ S.kind = K ∧ Present P S y := by
  unfold expK Present
  rw [List.mem_filter, mem_allStk]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b⟩, c, d⟩

theorem expK_sorted (P : Plan) (y : Int) (K : Kd) : (expK P y K).Pairwise StkLt :=
  (allStk_sorted P K).filter _

/-! ## Labels by rank -/

/-- The label of a square: the stack of its kind whose rank among the stacks present in the
row of its top line is the rank of the square among the squares of its kind there. -/
def labOf (P : Plan) (L : List PRect) (r : PRect) : Stk :=
  ((expK P r.y (kindOf r))[cntLeft L r.y (kindOf r) r.x]?).getD (.b 0)

/-- The square `r` has, in row `y`, the label of the present stack whose rank is its rank. -/
def RankOK (P : Plan) (L : List PRect) (y : Int) (r : PRect) : Prop :=
  (expK P y (kindOf r))[cntLeft L y (kindOf r) r.x]? = some (labOf P L r)

/-- In the row of its top line, a square has the label of its rank if the rank is small
enough. -/
theorem rankOK_top (P : Plan) (L : List PRect) (r : PRect)
    (h : cntLeft L r.y (kindOf r) r.x < (expK P r.y (kindOf r)).length) : RankOK P L r.y r := by
  unfold RankOK labOf
  rw [List.getElem?_eq_getElem h]
  rfl

theorem RankOK.mem {P : Plan} {L : List PRect} {y : Int} {r : PRect} (h : RankOK P L y r) :
    labOf P L r ∈ expK P y (kindOf r) :=
  List.mem_iff_getElem?.mpr ⟨_, h⟩

theorem RankOK.kind {P : Plan} {L : List PRect} {y : Int} {r : PRect} (h : RankOK P L y r) :
    (labOf P L r).kind = kindOf r :=
  (mem_expK.mp h.mem).1

theorem RankOK.present {P : Plan} {L : List PRect} {y : Int} {r : PRect} (h : RankOK P L y r) :
    Present P (labOf P L r) y :=
  (mem_expK.mp h.mem).2

/-- Two squares of one kind in a row with correct labels stand in the order of their
labels. -/
theorem RankOK.lt_iff {P : Plan} {L : List PRect} {y : Int} {r r' : PRect} (_D : RowDisj L)
    (hr : r ∈ L) (hr' : r' ∈ L) (hc : r.Covers y) (hc' : r'.Covers y) (hk : kindOf r = kindOf r')
    (h : RankOK P L y r) (h' : RankOK P L y r') :
    r.x < r'.x ↔ StkLt (labOf P L r) (labOf P L r') := by
  unfold RankOK at h h'
  rw [← hk] at h'
  rw [← idx_lt_iff (expK_sorted P y _) h h']
  constructor
  · intro hlt
    exact cntLeft_lt hr hc rfl hlt
  · intro hlt
    apply Classical.byContradiction
    intro hge
    rcases Int.lt_or_le r'.x r.x with h1 | h1
    · have := cntLeft_lt hr' hc' hk.symm h1
      omega
    · have : r.x = r'.x := by omega
      rw [this] at hlt
      omega

/-- Two squares of a row with correct labels that have the same label are equal. -/
theorem RankOK.eq_of_lab {P : Plan} {L : List PRect} {y : Int} {r r' : PRect} (D : RowDisj L)
    (hr : r ∈ L) (hr' : r' ∈ L) (hc : r.Covers y) (hc' : r'.Covers y)
    (h : RankOK P L y r) (h' : RankOK P L y r') (he : labOf P L r = labOf P L r') : r = r' := by
  have hk : kindOf r = kindOf r' := by rw [← h.kind, ← h'.kind, he]
  have e1 := not_congr (RankOK.lt_iff D hr hr' hc hc' hk h h')
  have e2 := not_congr (RankOK.lt_iff D hr' hr hc' hc hk.symm h' h)
  rw [he] at e1 e2
  have n1 := e1.mpr (StkLt.irrefl _)
  have n2 := e2.mpr (StkLt.irrefl _)
  apply Classical.byContradiction
  intro hne
  have := D.disj r hr r' hr' y hc hc' hne
  have := D.wpos r hr
  have := D.wpos r' hr'
  omega

end Tiling.Sq3
