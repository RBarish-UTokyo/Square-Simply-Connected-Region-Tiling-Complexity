module

public import SquareTiling.FollowRun
import Lean.Elab.Tactic.Omega

/-!
# Runs that gain cells

A block of line `t` whose cells lie in the region in row `t`, and in row `t - 1` from some column
on, is a run that gains cells: at most one square of each kind ends in it, and the widths of
the beginning squares are those of the ending ones plus the number of gained cells
(`run_block_in`). For a gain of `27` cells, exactly one more signal begins than ends, and as many
squares of each other kind begin as end (`widths_in`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The widths of the squares of a run that gains `27` cells. -/
theorem widths_in (x y z u v w : Nat)
    (h : 27 * (x + 1) + 2126 * y + 680 * z = 27 * u + 2126 * v + 680 * w)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1) : u = x + 1 ∧ v = y ∧ w = z := by
  -- `680 * (4 * (y - v) + (z - w)) = 27 * (u - (x + 1) + 22 * (y - v))`
  have hk : ∃ k : Int, 4 * ((y : Int) - v) + ((z : Int) - w) = 27 * k ∧
      22 * ((y : Int) - v) - ((x : Int) + 1 - u) = 680 * k :=
    ⟨(4 * ((y : Int) - v) + ((z : Int) - w)) / 27, by omega, by omega⟩
  obtain ⟨k, hk1, hk2⟩ := hk
  have hk0 : k = 0 := by omega
  subst hk0
  omega

/-- **Runs that gain cells.** In a block of line `t` whose cells lie in the region in row `t`,
and in row `t - 1` exactly from the column `p` on, at most one square of each kind ends, and
the widths of the beginning squares are those of the ending ones plus the gained cells. -/
theorem run_block_in {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {a b p : Int} (hb : IsBlock P L t a b)
    (hp : a + 1 ≤ p ∧ p ≤ b)
    (h1 : ∀ z, a < z → z < b → (region P (z, t - 1) ↔ p ≤ z))
    (h2 : ∀ z, a < z → z < b → region P (z, t)) :
    (∀ K, cntBetween L (t - 1) K (a + 1) b ≤ 1) ∧
    wsum L (t - 1) (a + 1) b + (p - a - 1) = wsum L t (a + 1) b := by
  rcases Int.lt_or_le (a + 1) b with hab | hab
  · refine ⟨?_, ?_⟩
    · intro K
      unfold cntBetween
      apply countP_le_one D.nodup
      intro r1 g1 r2 g2 p1 p2
      simp only [decide_eq_true_eq] at p1 p2
      apply Classical.byContradiction
      intro hne
      have key : ∀ s1 s2 : PRect, s1 ∈ L → s2 ∈ L → s1.Covers (t - 1) → s2.Covers (t - 1) →
          kindOf s1 = K → kindOf s2 = K → a + 1 ≤ s1.x → s2.x < b → s1.x < s2.x → False := by
        intro s1 s2 f1 f2 d1 d2 k1 k2 x1 x2 hlt
        have hp1 : p ≤ s1.x := (h1 s1.x (by omega) (by omega)).mp
          (T.cell_mem f1 (Int.le_refl _) (by have := T.width_pos f1; omega) d1)
        apply no_two_ending hP T D I f1 f2 d1 d2 (block_ends D hb f1 d1 (by omega) (by omega))
          (by rw [k1, k2]) hlt
        intro z hz1 hz2
        refine ⟨(h1 z (by omega) (by omega)).mpr (by omega), ?_⟩
        intro r hr hc hx1 hx2
        have hcut := (block_cut T D hb hab (Or.inl rfl)).1 r hr hc
        exact block_ends D hb hr hc (by omega) (by omega)
      have := D.disj r1 g1 r2 g2 (t - 1) p1.1 p2.1 hne
      have w1 := D.wpos r1 g1
      have w2 := D.wpos r2 g2
      rcases Int.lt_or_le r1.x r2.x with hl | hl
      · exact key r1 r2 g1 g2 p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 p2.2.2.2 hl
      · exact key r2 r1 g2 g1 p2.1 p1.1 p2.2.1 p1.2.1 p2.2.2.1 p1.2.2.2 (by omega)
    · have w2 := wsum_block T D hb hab (Or.inr rfl) h2
      have hc := block_cut T D hb hab (Or.inl rfl)
      obtain ⟨n, hn⟩ : ∃ n : Nat, b = a + 1 + n := ⟨(b - a - 1).toNat, by omega⟩
      obtain ⟨m, hm⟩ : ∃ m : Nat, p = a + 1 + m := ⟨(p - a - 1).toNat, by omega⟩
      have p1 := wsum_eq_cells T D (t - 1) n (a + 1) hc.1 (by rw [← hn]; exact hc.2)
      obtain ⟨n', hn'⟩ : ∃ n' : Nat, n = m + n' := ⟨n - m, by omega⟩
      have e1 : cells (region P) (t - 1) (a + 1) m = 0 :=
        cells_empty (S := region P) (y := t - 1) m (a + 1) (fun k hk h => by
          have := (h1 (a + 1 + k) (by omega) (by omega)).mp h; omega)
      have e2 : cells (region P) (t - 1) (a + 1 + m) n' = n' :=
        cells_full (S := region P) (y := t - 1) n' (a + 1 + m) (fun k hk =>
          (h1 _ (by omega) (by omega)).mpr (by omega))
      have e3 := cells_add (region P) (t - 1) m (a + 1) n'
      rw [← hn', e1, e2] at e3
      rw [← hn, e3] at p1
      omega
  · have : b = a + 1 := by have := hb.2.2.1; omega
    subst this
    refine ⟨fun K => by rw [cntBetween_empty]; omega, ?_⟩
    rw [wsum_empty, wsum_empty]
    omega

end Tiling.Sq3
