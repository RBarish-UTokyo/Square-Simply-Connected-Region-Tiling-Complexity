module

public import Tiling.Rect.Defs
import Lean.Elab.Tactic.Omega

/-!
# Tilings from stacks of rectangles

A stack is a column of equal rectangles, one directly below the next, from its first line down
to its last line. Its column is a function of the row that changes only on the lines between two
of its rectangles. If the stacks of a family cover a set of cells, row by row and without
overlaps, then their rectangles form a tiling of the set (`tiling_of_stacks`).
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling

/-- The stack `a` covers the cell `c`: the row of `c` lies between the first and the last line
of the stack, and the column of `c` lies in the stack in that row. -/
def StackCov {σ : Type} (first last : σ → Int) (w : σ → Nat) (pos : σ → Int → Int) (a : σ)
    (c : Cell) : Prop :=
  first a ≤ c.2 ∧ c.2 < last a ∧ pos a c.2 ≤ c.1 ∧ c.1 < pos a c.2 + w a

/-- The rectangles of the stack `a`: the rectangle number `k` has its top row on the line
`first a + h a * k`. -/
def stackRects {σ : Type} (first last : σ → Int) (w h : σ → Nat) (pos : σ → Int → Int)
    (a : σ) : List (Nat × Nat × Cell) :=
  (List.range ((last a - first a) / (h a : Int)).toNat).map fun (k : Nat) =>
    (w a, h a, (pos a (first a + (h a : Int) * (k : Int)), first a + (h a : Int) * (k : Int)))

/-- Within one rectangle of a stack the column of the stack does not change. -/
theorem pos_block {σ : Type} {first last : σ → Int} {h : σ → Nat} {pos : σ → Int → Int}
    {a : σ}
    (hstep : ∀ y, first a < y → y < last a → pos a y ≠ pos a (y - 1) →
      (h a : Int) ∣ (y - first a))
    {B : Int} (hB1 : first a ≤ B) (hB : (h a : Int) ∣ (B - first a)) :
    ∀ d : Nat, d < h a → B + d < last a → pos a (B + d) = pos a B := by
  intro d
  induction d with
  | zero => intro _ _; simp
  | succ d ih =>
    intro hd hl
    have e := ih (by omega) (by omega)
    apply Classical.byContradiction
    intro hc
    have hne : pos a (B + ((d + 1 : Nat) : Int)) ≠ pos a (B + ((d + 1 : Nat) : Int) - 1) := by
      rw [show B + ((d + 1 : Nat) : Int) - 1 = B + (d : Int) by push_cast; omega, e]
      exact hc
    have h1 := hstep _ (by push_cast; omega) hl hne
    have h2 := Int.dvd_sub h1 hB
    rw [show B + ((d + 1 : Nat) : Int) - first a - (B - first a) = ((d + 1 : Nat) : Int) by
      omega] at h2
    have := Int.le_of_dvd (by omega) h2
    omega

theorem mem_stackRects {σ : Type} {first last : σ → Int} {w h : σ → Nat} {pos : σ → Int → Int}
    {a : σ} {t : Nat × Nat × Cell} :
    t ∈ stackRects first last w h pos a ↔
      ∃ k : Nat, (k : Int) < (last a - first a) / (h a : Int) ∧
        t = (w a, h a, (pos a (first a + (h a : Int) * k), first a + (h a : Int) * k)) := by
  unfold stackRects
  simp only [List.mem_map, List.mem_range, Int.lt_toNat]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩

/-- A rectangle of a stack covers only cells that the stack covers. -/
theorem stackCov_of_rect {σ : Type} {first last : σ → Int} {w h : σ → Nat}
    {pos : σ → Int → Int} {a : σ} (hh : 0 < h a)
    (hfl : first a ≤ last a ∧ (h a : Int) ∣ (last a - first a))
    (hstep : ∀ y, first a < y → y < last a → pos a y ≠ pos a (y - 1) →
      (h a : Int) ∣ (y - first a))
    {t : Nat × Nat × Cell} (ht : t ∈ stackRects first last w h pos a) {c : Cell}
    (hc : InRect t.1 t.2.1 t.2.2 c) : StackCov first last w pos a c := by
  obtain ⟨k, hk, rfl⟩ := mem_stackRects.mp ht
  obtain ⟨c1, c2⟩ := c
  obtain ⟨x1, x2, y1, y2⟩ := hc
  dsimp only at x1 x2 y1 y2
  have hm := Int.mul_ediv_cancel' hfl.2
  have hk1 : (h a : Int) * ((k : Int) + 1) ≤ (h a : Int) * ((last a - first a) / (h a : Int)) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hk0 : 0 ≤ (h a : Int) * (k : Int) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.mul_add, Int.mul_one] at hk1
  have hd : (h a : Int) ∣ (first a + (h a : Int) * k - first a) := ⟨k, by omega⟩
  have e1 : ((c2 - (first a + (h a : Int) * k)).toNat : Int) = c2 - (first a + (h a : Int) * k) :=
    Int.toNat_of_nonneg (by omega)
  have hpos := pos_block hstep (B := first a + (h a : Int) * k) (by omega) hd
    (c2 - (first a + (h a : Int) * k)).toNat (by omega) (by omega)
  rw [e1, show first a + (h a : Int) * k + (c2 - (first a + (h a : Int) * k)) = c2 by omega]
    at hpos
  show first a ≤ c2 ∧ c2 < last a ∧ pos a c2 ≤ c1 ∧ c1 < pos a c2 + w a
  rw [hpos]
  exact ⟨by omega, by omega, x1, x2⟩

/-- A cell that a stack covers lies in one of the rectangles of the stack. -/
theorem rect_of_stackCov {σ : Type} {first last : σ → Int} {w h : σ → Nat}
    {pos : σ → Int → Int} {a : σ} (hh : 0 < h a)
    (hfl : first a ≤ last a ∧ (h a : Int) ∣ (last a - first a))
    (hstep : ∀ y, first a < y → y < last a → pos a y ≠ pos a (y - 1) →
      (h a : Int) ∣ (y - first a))
    {c : Cell} (hc : StackCov first last w pos a c) :
    ∃ t, t ∈ stackRects first last w h pos a ∧ InRect t.1 t.2.1 t.2.2 c := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨y1, y2, x1, x2⟩ := hc
  dsimp only at y1 y2 x1 x2
  have hdm := Int.mul_ediv_add_emod (c2 - first a) (h a : Int)
  have hr1 := Int.emod_nonneg (c2 - first a) (show (h a : Int) ≠ 0 by omega)
  have hr2 := Int.emod_lt_of_pos (c2 - first a) (show (0 : Int) < h a by omega)
  have hq0 : 0 ≤ (c2 - first a) / (h a : Int) := Int.ediv_nonneg (by omega) (by omega)
  have hm := Int.mul_ediv_cancel' hfl.2
  have hlt : (c2 - first a) / (h a : Int) < (last a - first a) / (h a : Int) := by
    apply Int.ediv_lt_of_lt_mul (by omega)
    rw [Int.mul_comm]
    omega
  have hq1 : 0 ≤ (h a : Int) * ((c2 - first a) / (h a : Int)) := Int.mul_nonneg (by omega) hq0
  obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = (c2 - first a) / (h a : Int) :=
    ⟨_, Int.toNat_of_nonneg hq0⟩
  have hBk : (h a : Int) * k = (h a : Int) * ((c2 - first a) / (h a : Int)) := by rw [hk]
  refine ⟨_, mem_stackRects.mpr ⟨k, by omega, rfl⟩, ?_⟩
  have hd : (h a : Int) ∣ (first a + (h a : Int) * k - first a) := ⟨k, by omega⟩
  have e1 : (((c2 - first a) % (h a : Int)).toNat : Int) = (c2 - first a) % (h a : Int) :=
    Int.toNat_of_nonneg hr1
  have hpos := pos_block hstep (B := first a + (h a : Int) * k) (by omega) hd
    ((c2 - first a) % (h a : Int)).toNat (by omega) (by omega)
  rw [e1, show first a + (h a : Int) * k + (c2 - first a) % (h a : Int) = c2 by omega] at hpos
  show pos a (first a + (h a : Int) * k) ≤ c1 ∧ c1 < pos a (first a + (h a : Int) * k) + w a ∧
    first a + (h a : Int) * k ≤ c2 ∧ c2 < first a + (h a : Int) * k + h a
  rw [← hpos]
  exact ⟨x1, x2, by omega, by omega⟩

/-- **Stacks give a tiling.** If the stacks of a family (without repetitions) have sizes in
`sizes`, consist of whole rectangles, move only on their own lines, cover exactly the cells of a
set and never cover a cell twice, then their rectangles form a tiling of the set. -/
theorem tiling_of_stacks {σ : Type} (sizes : List (Nat × Nat)) (S : Cell → Prop) (L : List σ)
    (hL : L.Nodup) (first last : σ → Int) (w h : σ → Nat) (pos : σ → Int → Int)
    (hsize : ∀ a, a ∈ L → (w a, h a) ∈ sizes) (hh : ∀ a, a ∈ L → 0 < h a)
    (hfl : ∀ a, a ∈ L → first a ≤ last a ∧ (h a : Int) ∣ (last a - first a))
    (hstep : ∀ a, a ∈ L → ∀ y, first a < y → y < last a → pos a y ≠ pos a (y - 1) →
      (h a : Int) ∣ (y - first a))
    (hcov : ∀ c, S c ↔ ∃ a, a ∈ L ∧ StackCov first last w pos a c)
    (hdisj : ∀ a, a ∈ L → ∀ b, b ∈ L → ∀ c, StackCov first last w pos a c →
      StackCov first last w pos b c → a = b) :
    ∃ placed, IsRectTiling sizes S placed := by
  refine ⟨L.flatMap (stackRects first last w h pos), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨k, _, rfl⟩ := mem_stackRects.mp ht
    exact hsize a ha
  · rw [List.pairwise_flatMap]
    constructor
    · intro a ha
      unfold stackRects
      rw [List.pairwise_map]
      apply List.pairwise_lt_range.imp
      intro k k' hkk c hc
      obtain ⟨⟨_, _, y1, y2⟩, ⟨_, _, y1', y2'⟩⟩ := hc
      dsimp only at y1 y2 y1' y2'
      have hk1 : (h a : Int) * ((k : Int) + 1) ≤ (h a : Int) * (k' : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_add, Int.mul_one] at hk1
      omega
    · apply List.Pairwise.imp_of_mem _ hL
      intro a b ha hb hab t ht t' ht' c hc
      exact hab (hdisj a ha b hb c (stackCov_of_rect (hh a ha) (hfl a ha) (hstep a ha) ht hc.1)
        (stackCov_of_rect (hh b hb) (hfl b hb) (hstep b hb) ht' hc.2))
  · intro c
    rw [hcov]
    constructor
    · rintro ⟨a, ha, hc⟩
      obtain ⟨t, ht, hin⟩ := rect_of_stackCov (hh a ha) (hfl a ha) (hstep a ha) hc
      exact ⟨t, List.mem_flatMap.mpr ⟨a, ha, ht⟩, hin⟩
    · rintro ⟨t, ht, hin⟩
      obtain ⟨a, ha, ht⟩ := List.mem_flatMap.mp ht
      exact ⟨a, ha, stackCov_of_rect (hh a ha) (hfl a ha) (hstep a ha) ht hin⟩

end Tiling.Sq3.Complete
