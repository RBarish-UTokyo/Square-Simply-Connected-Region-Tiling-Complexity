module

public import SquareTiling.FollowEvC2
import Lean.Elab.Tactic.Omega

/-!
# Blocks with columns that leave the region

Consider a block of line `t` all of whose columns lie in the region in row `t - 1`, and whose
columns in row `t` are those outside one interval `[o₁, o₂)`. Its squares of row `t - 1` end
on `t` and form a run, so there is at most one of each kind (`no_two_ending`), and the widths of
the squares that begin on `t` add up to the widths of those that end there, less `o₂ - o₁`
(`run_block`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem wsum_split (L : List PRect) (y : Int) {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) :
    wsum L y a c = wsum L y a b + wsum L y b c := by
  unfold wsum
  rw [cntBetween_split L y .a h1 h2, cntBetween_split L y .b h1 h2,
    cntBetween_split L y .c h1 h2]
  omega

theorem wsum_empty (L : List PRect) (y a : Int) : wsum L y a a = 0 := by
  unfold wsum; simp only [cntBetween_empty]

/-- **Runs.** In a block of line `t` whose cells lie in the region in row `t - 1`, and in row `t`
outside the interval from `o₁` to `o₂ - 1`, there is at most one ending square of each kind,
and the widths of the beginning squares are those of the ending ones less `o₂ - o₁`. -/
theorem run_block {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {a b o1 o2 : Int} (hb : IsBlock P L t a b)
    (ho : a + 1 ≤ o1 ∧ o1 ≤ o2 ∧ o2 ≤ b)
    (h1 : ∀ z, a < z → z < b → region P (z, t - 1))
    (h2 : ∀ z, a < z → z < b → (region P (z, t) ↔ ¬ (o1 ≤ z ∧ z < o2))) :
    (∀ K, cntBetween L (t - 1) K (a + 1) b ≤ 1) ∧
    wsum L (t - 1) (a + 1) b = wsum L t (a + 1) b + (o2 - o1) := by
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
        apply no_two_ending hP T D I f1 f2 d1 d2 (block_ends D hb f1 d1 (by omega) (by omega))
          (by rw [k1, k2]) hlt
        intro z hz1 hz2
        refine ⟨h1 z (by omega) (by omega), ?_⟩
        intro r hr hc hx1 hx2
        have hcut := (block_cut T D hb hab (Or.inl rfl)).1 r hr hc
        exact block_ends D hb hr hc (by omega) (by omega)
      have := D.disj r1 g1 r2 g2 (t - 1) p1.1 p2.1 hne
      have w1 := D.wpos r1 g1
      have w2 := D.wpos r2 g2
      rcases Int.lt_or_le r1.x r2.x with hl | hl
      · exact key r1 r2 g1 g2 p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.1 p2.2.2.2 hl
      · exact key r2 r1 g2 g1 p2.1 p1.1 p2.2.1 p1.2.1 p2.2.2.1 p1.2.2.2 (by omega)
    · have w1 := wsum_block T D hb hab (Or.inl rfl) h1
      by_cases ho12 : o1 < o2
      · -- row `t`: the parts left and right of the interval
        have hc := block_cut T D hb hab (Or.inr rfl)
        have cut1 : IsCut L t o1 := by
          intro r hr hcr
          by_cases hx : r.x < o1 ∧ o1 < r.x + r.w
          · exfalso
            exact ((h2 o1 (by omega) (by omega)).mp (T.cell_mem hr (by omega) hx.2 hcr))
              ⟨Int.le_refl _, ho12⟩
          · rcases Int.lt_or_le r.x o1 with h | h
            · left; omega
            · right; exact h
        have cut2 : IsCut L t o2 := by
          intro r hr hcr
          by_cases hx : r.x < o2 ∧ o2 < r.x + r.w
          · exfalso
            exact ((h2 (o2 - 1) (by omega) (by omega)).mp
              (T.cell_mem hr (by omega) (by omega) hcr)) ⟨by omega, by omega⟩
          · rcases Int.lt_or_le r.x o2 with h | h
            · left; omega
            · right; exact h
        obtain ⟨n1, hn1⟩ : ∃ n : Nat, o1 = a + 1 + n := ⟨(o1 - a - 1).toNat, by omega⟩
        obtain ⟨n2, hn2⟩ : ∃ n : Nat, o2 = o1 + n := ⟨(o2 - o1).toNat, by omega⟩
        obtain ⟨n3, hn3⟩ : ∃ n : Nat, b = o2 + n := ⟨(b - o2).toNat, by omega⟩
        have p1 := wsum_eq_cells T D t n1 (a + 1) hc.1 (by rw [← hn1]; exact cut1)
        have p2 := wsum_eq_cells T D t n2 o1 cut1 (by rw [← hn2]; exact cut2)
        have p3 := wsum_eq_cells T D t n3 o2 cut2 (by rw [← hn3]; exact hc.2)
        rw [← hn1, cells_full n1 (a + 1) (fun k hk => (h2 _ (by omega) (by omega)).mpr
          (by omega))] at p1
        rw [← hn2, cells_empty n2 o1 (fun k hk h => (h2 _ (by omega) (by omega)).mp h
          ⟨by omega, by omega⟩)] at p2
        rw [← hn3, cells_full n3 o2 (fun k hk => (h2 _ (by omega) (by omega)).mpr
          (by omega))] at p3
        rw [wsum_split L t (show a + 1 ≤ o1 by omega) (show o1 ≤ b by omega),
          wsum_split L t (show o1 ≤ o2 by omega) (show o2 ≤ b by omega), w1, p1, p2, p3]
        omega
      · have w2 := wsum_block T D hb hab (Or.inr rfl)
          (fun z hz1 hz2 => (h2 z hz1 hz2).mpr (by omega))
        omega
  · have : b = a + 1 := by have := hb.2.2.1; omega
    subst this
    refine ⟨fun K => by rw [cntBetween_empty]; omega, ?_⟩
    rw [wsum_empty, wsum_empty]
    omega

end Tiling.Sq3
