module

public import SquareTiling.FollowNine
import Lean.Elab.Tactic.Omega

/-!
# Blocks of a line, and the balance of ordinary blocks

A block of line `t` is an interval of columns between two separators that contains no
separator. Its squares of row `t - 1` end on `t`, its squares of row `t` begin on `t`, and
the ends of the block are cuts of both rows. In an ordinary block, where the region does not
change, no stack ends and no stack begins, the balance holds by the lemma on widths
(`ordinary_block`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The columns `a` and `b` bound a block of line `t`. -/
def IsBlock (P : Plan) (L : List PRect) (t a b : Int) : Prop :=
  Sep P L t a ∧ Sep P L t b ∧ a < b ∧ ∀ z, a < z → z < b → ¬ Sep P L t z

/-- Two blocks that share a column are equal. -/
theorem block_unique {P : Plan} {L : List PRect} {t a b a' b' z : Int} (h : IsBlock P L t a b)
    (h' : IsBlock P L t a' b') (hz : a < z ∧ z < b) (hz' : a' < z ∧ z < b') : a = a' ∧ b = b' := by
  obtain ⟨s1, s2, _, h4⟩ := h
  obtain ⟨s1', s2', _, h4'⟩ := h'
  constructor
  · rcases Int.lt_trichotomy a a' with hl | hl | hl
    · exact absurd s1' (h4 a' hl (by omega))
    · exact hl
    · exact absurd s1 (h4' a hl (by omega))
  · rcases Int.lt_trichotomy b b' with hl | hl | hl
    · exact absurd s2 (h4' b (by omega) hl)
    · exact hl
    · exact absurd s2' (h4 b' (by omega) hl)

section

variable {P : Plan} {L : List PRect}

/-- A crossing square does not begin inside a block. -/
theorem block_no_cross {t a b : Int} (hb : IsBlock P L t a b) (D : RowDisj L) {r : PRect}
    (hr : r ∈ L) (h1 : r.Covers (t - 1)) (h2 : r.Covers t) (ha : a < r.x) (hbx : r.x < b) :
    False :=
  hb.2.2.2 r.x ha hbx (Or.inl ⟨r, hr, h1, h2, Int.le_refl _, by have := D.wpos r hr; omega⟩)

/-- A square of row `y ∈ {t - 1, t}` that covers a separator `a` of line `t` crosses `t`. -/
theorem sep_cover_cross (T : Tiles (region P) L) {t a y : Int} (ha : Sep P L t a)
    (hy : y = t - 1 ∨ y = t) {r : PRect} (hr : r ∈ L) (hc : r.Covers y) (hx1 : r.x ≤ a)
    (hx2 : a < r.x + r.w) : r.Covers (t - 1) ∧ r.Covers t := by
  rcases ha with ⟨c, hc', c1, c2, c3, c4⟩ | ⟨n1, n2⟩
  · have hcy : c.Covers y := by rcases hy with rfl | rfl <;> assumption
    have := T.eq_of_cover hr hc' ⟨hx1, hx2⟩ hc ⟨c3, c4⟩ hcy
    subst this
    exact ⟨c1, c2⟩
  · exfalso
    have := T.cell_mem hr hx1 hx2 hc
    rcases hy with rfl | rfl
    · exact n1 this
    · exact n2 this

/-- The ends of a block are cuts of the rows `t - 1` and `t`. -/
theorem block_cut (T : Tiles (region P) L) (_D : RowDisj L) {t a b : Int} (hb : IsBlock P L t a b)
    (hab : a + 1 < b) {y : Int} (hy : y = t - 1 ∨ y = t) :
    IsCut L y (a + 1) ∧ IsCut L y b := by
  obtain ⟨s1, s2, _, h4⟩ := hb
  constructor
  · intro r hr hc
    rcases Int.lt_or_le a r.x with h | h
    · right; omega
    · left
      apply Classical.byContradiction
      intro hn
      have hx := sep_cover_cross T s1 hy hr hc h (by omega)
      exact h4 (a + 1) (by omega) hab (Or.inl ⟨r, hr, hx.1, hx.2, by omega, by omega⟩)
  · intro r hr hc
    by_cases h1 : b ≤ r.x
    · right; exact h1
    · by_cases h2 : r.x + r.w ≤ b
      · left; exact h2
      · exfalso
        have hx := sep_cover_cross T s2 hy hr hc (by omega) (by omega)
        exact h4 (b - 1) (by omega) (by omega)
          (Or.inl ⟨r, hr, hx.1, hx.2, by omega, by omega⟩)

/-- No square begins on the first column of a block. -/
theorem block_left (T : Tiles (region P) L) {t a b : Int} (hb : IsBlock P L t a b)
    {y : Int} (hy : y = t - 1 ∨ y = t) {r : PRect} (hr : r ∈ L) (hc : r.Covers y)
    (hx : r.x = a) (hnc : ¬ (r.Covers (t - 1) ∧ r.Covers t)) : False := by
  have hw := T.width_pos hr
  exact hnc (sep_cover_cross T hb.1 hy hr hc (by omega) (by omega))

end

/-- The squares of kind `K` that begin on `t` in a block are those of row `t` that begin in
it. -/
theorem cB_block {P : Plan} {L : List PRect} (T : Tiles (region P) L) (D : RowDisj L)
    {t a b : Int} (hb : IsBlock P L t a b) (K : Kd) :
    cB L t K a b = cntBetween L t K (a + 1) b := by
  unfold cB cntBetween
  apply List.countP_congr
  intro r hr
  have hh := T.height_pos hr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hc : r.Covers t := by unfold PRect.Covers; omega
    have : r.x ≠ a := fun hx => block_left T hb (Or.inr rfl) hr hc hx
      (fun h => by unfold PRect.Covers at h; omega)
    exact ⟨hc, h2, by omega, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, by omega, h4⟩
    by_cases h0 : r.Covers (t - 1)
    · exact (block_no_cross hb D hr h0 h1 (by omega) h4).elim
    · unfold PRect.Covers at h0 h1; omega

/-- The squares of kind `K` that end on `t` in a block are those of row `t - 1` that begin in
it. -/
theorem cEnd_block {P : Plan} {L : List PRect} (T : Tiles (region P) L) (D : RowDisj L)
    {t a b : Int} (hb : IsBlock P L t a b) (K : Kd) :
    L.countP (fun r => decide (r.Covers (t - 1) ∧ r.y + r.h = t ∧ kindOf r = K ∧ a ≤ r.x ∧
      r.x < b)) = cntBetween L (t - 1) K (a + 1) b := by
  unfold cntBetween
  apply List.countP_congr
  intro r hr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have : r.x ≠ a := fun hx => block_left T hb (Or.inl rfl) hr h1 hx
      (fun h => by unfold PRect.Covers at h; omega)
    exact ⟨h1, h3, by omega, h5⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ?_, h2, by omega, h4⟩
    by_cases h0 : r.Covers t
    · exact (block_no_cross hb D hr h1 h0 (by omega) h4).elim
    · unfold PRect.Covers at h0 h1; omega

/-- A square of row `t - 1` that begins inside a block ends on `t`. -/
theorem block_ends {P : Plan} {L : List PRect} (D : RowDisj L) {t a b : Int}
    (hb : IsBlock P L t a b) {r : PRect} (hr : r ∈ L) (hc : r.Covers (t - 1)) (h1 : a < r.x)
    (h2 : r.x < b) : r.y + r.h = t := by
  by_cases h : r.Covers t
  · exact (block_no_cross hb D hr hc h h1 h2).elim
  · unfold PRect.Covers at hc h; omega

/-- The sum of the widths of the squares of a row inside a block whose cells all lie in the
region. -/
theorem wsum_block {P : Plan} {L : List PRect} (T : Tiles (region P) L) (D : RowDisj L)
    {t a b : Int} (hb : IsBlock P L t a b) (hab : a + 1 < b) {y : Int} (hy : y = t - 1 ∨ y = t)
    (hfull : ∀ z, a < z → z < b → region P (z, y)) : wsum L y (a + 1) b = b - a - 1 := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, b = a + 1 + n := ⟨(b - a - 1).toNat, by omega⟩
  have hc := block_cut T D hb hab hy
  rw [hn] at hc ⊢
  rw [wsum_eq_cells T D y n (a + 1) hc.1 hc.2,
    cells_full n (a + 1) (fun i hi => hfull (a + 1 + i) (by omega) (by omega))]
  omega

/-- **The balance of an ordinary block**: a block in which the region does not change, no stack
ends, and no stack has its home. -/
theorem ordinary_block {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {home : Stk → Int} {a b : Int}
    (hb : IsBlock P L t a b)
    (hnc : ∀ z, a < z → z < b → region P (z, t - 1) ∧ region P (z, t))
    (hstop : ∀ r ∈ L, r.Covers (t - 1) → r.y + r.h = t → a < r.x → r.x < b →
      last P (labOf P L r) ≠ t)
    (hhome : ∀ S, S.Valid P → first P S = t → ¬ (a ≤ home S ∧ home S < b)) :
    Balanced P L home t a b := by
  have hN : ∀ K, cN P home t K a b = 0 := by
    intro K
    unfold cN
    rw [List.countP_eq_zero]
    intro S hS h
    simp only [decide_eq_true_eq] at h
    exact hhome S (mem_allStk.mp hS).2 h.1 ⟨h.2.1, h.2.2⟩
  have hE : ∀ K, cE P L t K a b = cntBetween L (t - 1) K (a + 1) b := by
    intro K
    rw [← cEnd_block T D hb K]
    unfold cE
    apply List.countP_congr
    intro r hr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2, h3, _, h5, h6⟩; exact ⟨h1, h2, h3, h5, h6⟩
    · rintro ⟨h1, h2, h3, h5, h6⟩
      have : r.x ≠ a := fun hx => block_left T hb (Or.inl rfl) hr h1 hx
        (fun h => by unfold PRect.Covers at h; omega)
      exact ⟨h1, h2, h3, hstop r hr h1 h2 (by omega) h6, h5, h6⟩
  intro K
  rw [hN K, hE K, cB_block T D hb K, Nat.add_zero]
  rcases Int.lt_or_le (a + 1) b with hab | hab
  · -- at most one square of each kind ends in the block
    have hone : ∀ K, cntBetween L (t - 1) K (a + 1) b ≤ 1 := by
      intro K
      unfold cntBetween
      apply countP_le_one D.nodup
      intro r1 h1 r2 h2 p1 p2
      simp only [decide_eq_true_eq] at p1 p2
      apply Classical.byContradiction
      intro hne
      have key : ∀ s1 s2 : PRect, s1 ∈ L → s2 ∈ L → s1.Covers (t - 1) → s2.Covers (t - 1) →
          kindOf s1 = K → kindOf s2 = K → a + 1 ≤ s1.x → s2.x < b → s1.x < s2.x → False := by
        intro s1 s2 g1 g2 d1 d2 k1 k2 x1 x2 hlt
        apply no_two_ending hP T D I g1 g2 d1 d2 (block_ends D hb g1 d1 (by omega) (by omega))
          (by rw [k1, k2]) hlt
        intro z hz1 hz2
        refine ⟨(hnc z (by omega) (by omega)).1, ?_⟩
        intro r hr hc hx1 hx2
        have hcut := (block_cut T D hb hab (Or.inl rfl)).1 r hr hc
        exact block_ends D hb hr hc (by omega) (by omega)
      have := D.disj r1 h1 r2 h2 (t - 1) p1.1 p2.1 hne
      have w1 := D.wpos r1 h1
      have w2 := D.wpos r2 h2
      rcases Int.lt_or_le r1.x r2.x with hl | hl
      · exact key r1 r2 h1 h2 p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 p2.2.2.2 hl
      · exact key r2 r1 h2 h1 p2.1 p1.1 p2.2.1 p1.2.1 p2.2.2.1 p1.2.2.2 (by omega)
    have w1 := wsum_block T D hb hab (Or.inl rfl) (fun z h1 h2 => (hnc z h1 h2).1)
    have w2 := wsum_block T D hb hab (Or.inr rfl) (fun z h1 h2 => (hnc z h1 h2).2)
    unfold wsum at w1 w2
    have hw := widths_one (cntBetween L (t - 1) .a (a + 1) b) (cntBetween L (t - 1) .b (a + 1) b)
      (cntBetween L (t - 1) .c (a + 1) b) (cntBetween L t .a (a + 1) b)
      (cntBetween L t .b (a + 1) b) (cntBetween L t .c (a + 1) b) (by omega)
      (hone .a) (hone .b) (hone .c)
    cases K
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2
  · have : b = a + 1 := by have := hb.2.2.1; omega
    subst this
    rw [cntBetween_empty, cntBetween_empty]

end Tiling.Sq3
