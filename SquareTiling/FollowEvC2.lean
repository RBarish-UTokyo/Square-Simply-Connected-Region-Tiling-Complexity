module

public import SquareTiling.FollowHome
import Lean.Elab.Tactic.Omega

/-!
# The balance at the bottom of a storage slot

The slot of the storage stack `C^j` is a block of its bottom line, in which the square of
`C^j` ends together with its stack and nothing begins (`ev_cbot`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The homes of the new stacks of a line lie right of the columns of a lower branch. -/
theorem homes_right_of_lower {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {t : Int}
    (h1 : splitLine P i ≤ t - 1) (h2 : t < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54)
    {S : Stk} (hS : S.Valid P) (hf : first P S = t) :
    lbX P i + 15562 * remAt P i - 27 ≤ home P S := by
  have r1 := lower_rows hi (y := t) (by omega) h2
  have r0 := lower_rows hi (y := t - 1) h1 (by omega)
  have hm0 : joinLine P 0 ≤ t - 1 := by
    have := splitLine_le P (Nat.zero_le i)
    have := joinLine_zero_lt P hP
    omega
  rcases new_home_cases hP hS hf with ⟨k, _, _, hh⟩ | ⟨i', e', q', _, _, _, _, hh, hR, _, ht⟩ |
      ⟨i', hi1, hi', _, hj, hh, hR⟩
  · rw [hh]; exact r1.2
  · have := mainL_lt_mainR hP (show joinLine P 0 ≤ t by omega) ht
    omega
  · have ht1 : t - 1 < splitLine P (P.length - 1) := by
      have := joinLine_le P (show i' ≤ P.length - 1 by omega)
      have := joinLine_last_lt P hP
      omega
    have := mainL_lt_mainR hP hm0 ht1
    omega

/-- **The balance at the bottom of a storage slot.** -/
theorem ev_cbot {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i e : Nat} (hs : LSlot P i e 7)
    (ht : lowerBot P i e 7 = t) {a b z : Int} (hb : IsBlock P L t a b) (hz : a < z ∧ z < b)
    (hz1 : xi P (Lb P i + e) (nPlus P i) + 6378 ≤ z)
    (hz2 : z < xi P (Lb P i + e) (nPlus P i) + 7058) : Balanced P L (home P) t a b := by
  obtain ⟨r0, h0, c0, e0, lab0, x0, w0, uniq0⟩ := cbot_rect hP T D I hs ht
  obtain ⟨l1, l2, l3⟩ := cbot_lines hs ht
  obtain ⟨s, hsd⟩ : ∃ s, s = xi P (Lb P i + e) (nPlus P i) + 6378 := ⟨_, rfl⟩
  have o2 : slotOff 2 = 4252 := rfl
  have o3 : slotOff 3 = 7058 := rfl
  have w2 : slotWidth 2 = 2126 := rfl
  have w3 : slotWidth 3 = 2126 := rfl
  -- the neighbors cross the line
  have cross : ∀ q x, (q = 2 ∨ q = 3) → xi P (Lb P i + e) (nPlus P i) + slotOff q ≤ x →
      x < xi P (Lb P i + e) (nPlus P i) + slotOff q + slotWidth q →
      ∃ r ∈ L, r.Covers (t - 1) ∧ r.Covers t ∧ r.x ≤ x ∧ x < r.x + r.w := by
    intro q x hq hx1 hx2
    have hreg := cbot_neighbor hP hs ht hq hx1 hx2
    obtain ⟨r, hr, ⟨rx1, rx2⟩, hc⟩ := T.rect_of_mem hreg.1
    refine ⟨r, hr, hc, ?_, rx1, rx2⟩
    apply Classical.byContradiction
    intro hn
    have he : r.y + r.h = t := by unfold PRect.Covers at hc hn; omega
    have := uniq0 r hr hc he ⟨x, rx1, rx2, ⟨i, e, q, hs.1, hs.2.1, by omega, by omega, hx1, hx2,
      l1, (lower_slot_iff hP ⟨hs.1, hs.2.1, by omega, by omega⟩ hx1 hx2 l1 (by omega)).mp
        hreg.1⟩⟩
    subst this
    rcases hq with rfl | rfl <;> omega
  obtain ⟨rl, hrl, cl1, cl2, xl1, xl2⟩ := cross 2 (s - 1) (Or.inl rfl) (by omega) (by omega)
  obtain ⟨rr, hrr, cr1, cr2, xr1, xr2⟩ := cross 3 (s + 680) (Or.inr rfl) (by omega) (by omega)
  have hcell : ∀ x, s ≤ x → x < s + 680 → region P (x, t - 1) ∧ ¬ region P (x, t) :=
    fun x h1 h2 => cbot_cells hP hs ht (by omega) (by omega)
  have hblk : IsBlock P L t (s - 1) (s + 680) := by
    refine ⟨Or.inl ⟨rl, hrl, cl1, cl2, xl1, xl2⟩, Or.inl ⟨rr, hrr, cr1, cr2, xr1, xr2⟩,
      by omega, ?_⟩
    intro x hx1 hx2 hsep
    rcases hsep with ⟨c, hc, _, c2, c3, c4⟩ | ⟨n1, _⟩
    · exact (hcell x (by omega) (by omega)).2 (T.cell_mem hc c3 c4 c2)
    · exact n1 (hcell x (by omega) (by omega)).1
  obtain ⟨rfl, rfl⟩ := block_unique hb hblk hz ⟨by omega, by omega⟩
  intro K
  have hB : cB L t K (s - 1) (s + 680) = 0 := by
    unfold cB
    rw [List.countP_eq_zero]
    intro r hr h
    simp only [decide_eq_true_eq] at h
    have hh := T.height_pos hr
    have hw := T.width_pos hr
    have hct : r.Covers t := by unfold PRect.Covers; omega
    by_cases hx : r.x = s - 1
    · have := T.eq_of_cover hr hrl ⟨by omega, by omega⟩ hct ⟨xl1, xl2⟩ cl2
      subst this
      unfold PRect.Covers at cl1
      omega
    · exact (hcell r.x (by omega) (by omega)).2 (T.cell_mem hr (Int.le_refl _) (by omega) hct)
  have hE : cE P L t K (s - 1) (s + 680) = 0 := by
    unfold cE
    rw [List.countP_eq_zero]
    intro r hr h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hc, he, _, hl, hx1, hx2⟩ := h
    have hw := T.width_pos hr
    by_cases hx : r.x = s - 1
    · have := T.eq_of_cover hr hrl ⟨by omega, by omega⟩ hc ⟨xl1, xl2⟩ cl1
      subst this
      unfold PRect.Covers at cl2
      omega
    · have := uniq0 r hr hc he ⟨r.x, Int.le_refl _, by omega, ⟨i, e, 7, hs.1, hs.2.1, by omega,
        by omega, by simp only [slotOff]; omega, by simp only [slotOff, slotWidth, ite_true]; omega,
        l1, by rw [ht]; omega⟩⟩
      subst this
      have hll := (last_lslot hP hs).2
      simp only [slotStk, ite_true] at hll
      rw [lab0, hll, ht] at hl
      exact hl rfl
  have hN : cN P (home P) t K (s - 1) (s + 680) = 0 := by
    unfold cN
    rw [List.countP_eq_zero]
    intro S hS h
    simp only [decide_eq_true_eq] at h
    have hh := homes_right_of_lower hP hs.1 l1 l2 (mem_allStk.mp hS).2 h.1
    have hx := xi_add P (Lb P i) e (nPlus P i)
    have he' := hs.2.1
    unfold lbX at hh
    omega
  rw [hB, hE, hN]

end Tiling.Sq3
