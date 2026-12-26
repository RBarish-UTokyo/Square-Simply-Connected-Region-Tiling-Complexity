module

public import SquareTiling.FollowEvU
import Lean.Elab.Tactic.Omega

/-!
# The balance on the top line of a slot of an upper branch

On the top line `t` of the slot of the stack `S` in an upper branch, every column of the upper
branch outside the slot is a separator, unless it lies in the slot of the same marker of a
stored bit before the stored bit of `S`: either its slot has not begun, or the square of row
`t - 1` over it crosses the line, since only such markers, which stand at their homes, have a
line on `t` (`ub_sep`). So the block of the slot is the slot itself, it is tiled by the new
squares, and its new stack is the stack of the slot (`ev_utop`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- Two rows at most one apart in the rows of the upper branches of two steps belong to the same
step. -/
theorem ustep_eq {P : Plan} {c i : Nat} {y t : Int} (hy : y = t - 1 ∨ y = t)
    (h1 : upperTop P c 0 0 ≤ y) (h2 : y < joinLine P c) (h1' : upperTop P i 0 0 ≤ t)
    (h2' : t < joinLine P i) : c = i := by
  rw [upperTop_zero] at h1 h1'
  rcases Nat.lt_trichotomy c i with h | h | h
  · have := base_lt P h
    have := Rb_mono P (Nat.le_of_lt h)
    unfold joinLine at h2
    omega
  · exact h
  · have := base_lt P h
    have := Rb_mono P (Nat.le_of_lt h)
    unfold joinLine at h2'
    omega

/-- In the rows `t - 1` and `t` of the upper branch of step `i`, a cell of the region from the
column left of the branch to the column right of it lies in the upper branch. -/
theorem zone_ub {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {t y x : Int}
    (hy : y = t - 1 ∨ y = t) (h1 : upperTop P i 0 0 ≤ t) (h2 : t < joinLine P i)
    (hx1 : ubX P i - 1 ≤ x) (hx2 : x ≤ ubX P i + 15562 * creAt P i - 2126) (h : region P (x, y)) :
    upperBranch P (x, y) ∧ ubX P i ≤ x ∧ x < ubX P i + 15562 * creAt P i - 2126 := by
  have h1' := h1
  rw [upperTop_zero] at h1'
  have hu := upper_rows' hi (y := y) (by omega) (by omega)
  rcases zone h with ⟨hl, h3⟩ | ⟨_, _, h3⟩ | ⟨hu', _⟩
  · exfalso
    obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hl
    have hy1'' : splitLine P i' ≤ y := hy1'
    have hs0 := splitLine_le P (Nat.zero_le i')
    have hj0 := joinLine_zero_lt P hP
    have hjl := joinLine_le P (show i ≤ P.length - 1 by omega)
    have hjs := joinLine_last_lt P hP
    have := mainL_lt_mainR hP (show joinLine P 0 ≤ y by omega)
      (show y < splitLine P (P.length - 1) by omega)
    omega
  · omega
  · obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hu'
    have hf := upper_facts (x := x) (y := y) hi' he' hq' h6' hx1' hx2' hy1' hy2'
    have hii : i' = i := ustep_eq hy hf.2.2.2.2 hy2' h1 h2
    subst hii
    exact ⟨⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩, hf.1, hf.2.1⟩

/-- **Separators on the top line of a slot of an upper branch.** -/
theorem ub_sep {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    {t : Int} (I : Inv P L (t - 1)) {i e q : Nat} (hs : USlot P i e q)
    (ht : upperTop P i e q = t) {x : Int} (hx1 : ubX P i - 1 ≤ x)
    (hx2 : x ≤ ubX P i + 15562 * creAt P i - 2126)
    (hx : ¬ (xi P (Rb P i + e) (nMinus P i) + slotOff q ≤ x ∧
      x < xi P (Rb P i + e) (nMinus P i) + slotOff q + slotWidth q))
    (hx' : ∀ e', e' < e → ¬ (xi P (Rb P i + e') (nMinus P i) + slotOff q ≤ x ∧
      x < xi P (Rb P i + e') (nMinus P i) + slotOff q + slotWidth q)) :
    Sep P L t x := by
  have hjt := upperTop_lt_join hs
  have hi := hs.1
  have h0 := upperTop_ge P i e q hs.2.2.1
  have hz : ∀ y, (y = t - 1 ∨ y = t) → ∀ x', ubX P i - 1 ≤ x' →
      x' ≤ ubX P i + 15562 * creAt P i - 2126 → region P (x', y) →
      upperBranch P (x', y) ∧ ubX P i ≤ x' ∧ x' < ubX P i + 15562 * creAt P i - 2126 :=
    fun y hy x' h1 h2 h => zone_ub hP hi hy (by omega) (by omega) h1 h2 h
  by_cases hin : ubX P i ≤ x ∧ x < ubX P i + 15562 * creAt P i - 2126
  · obtain ⟨e', q', hs', y1, y2⟩ := ub_slot_of hi hin.1 hin.2
    have hy0 : (base P i + 14) * 2126 + 57402 * Rb P i - 81 ≤ t - 1 := by
      rw [upperTop_zero] at h0; omega
    have i1 := upper_slot_iff' hP hs' (y := t - 1) y1 y2 hy0 (by omega)
    have i2 := upper_slot_iff' hP hs' (y := t) y1 y2 (by omega) (by omega)
    rcases Int.lt_trichotomy (upperTop P i e' q') t with h | h | h
    · -- the slot has begun: the square of row `t - 1` crosses the line
      obtain ⟨r, hr, ⟨rx1, rx2⟩, hc⟩ := T.rect_of_mem (i1.mpr (by omega))
      refine Or.inl ⟨r, hr, hc, ?_, rx1, rx2⟩
      apply Classical.byContradiction
      intro hn
      have he : r.y + r.h = t := by unfold PRect.Covers at hc hn; omega
      have hrx : ubX P i ≤ r.x := by
        apply Classical.byContradiction
        intro hlt
        have := (hz (t - 1) (Or.inl rfl) (ubX P i - 1) (Int.le_refl _) (by omega)
          (T.cell_mem hr (by omega) (by omega) hc)).2.1
        omega
      have hub := (hz (t - 1) (Or.inl rfl) r.x (by omega) (by omega)
        (T.cell_mem hr (Int.le_refl _) (by have := T.width_pos hr; omega) hc)).1
      have hU := lab_upper hP I hr hc hub
      obtain ⟨e'', he'', hq7, hS⟩ := upper_no_line hP hs ht hU (line_end T I hr hc he)
      -- the square is the same marker of a stored bit before, and it stands at its home
      have hc2 := creAt_le P i
      have hq6 : q ≠ 6 := fun h6 => by have := hs.2.2.2 h6; omega
      have hs'' : USlot P i e'' q :=
        ⟨hi, by have := hs.2.1; omega, hs.2.2.1, fun h6 => absurd h6 hq6⟩
      have hcr := (creator_of_uslot hs'').2.1
      have hup : upBit (Stk.b (7 * (Rb P i + e'') + q)) = Rb P i + e'' := by
        simp only [upBit]
        rw [show (7 * (Rb P i + e'') + q) / 7 = Rb P i + e'' by omega,
          show (7 * (Rb P i + e'') + q) % 7 = q by omega, ite_eq_right hq6, Nat.add_zero]
      have hfill : t - 1 < fillEnd P i := by
        have hb := slot_bounds q hs.2.2.1
        have hT := upperTop_eq P i e q
        have := hs.2.1
        unfold fillEnd
        omega
      have hhome := I.exact r hr hc hU (by rw [hS, hup, hcr]; exact hfill)
      have hh := home_uslot hs''
      unfold slotStk at hh
      rw [ite_eq_right (by omega)] at hh
      rw [hS, hh] at hhome
      have hk : kindOf r = .b := by rw [← (I.row.rank r hr hc).kind, hS]; rfl
      have hw := width_of_kind T hr
      rw [hk] at hw
      have hsw : slotWidth q = 2126 := by unfold slotWidth; rw [ite_eq_right (by omega)]
      exact hx' e'' he'' ⟨by omega, by rw [hsw]; omega⟩
    · exfalso
      have hc2 := creAt_le P i
      have := upperTop_inj (P := P) (i := i) hs'.2.2.1 hs.2.2.1
        (by have := hs'.2.1; omega) (by have := hs.2.1; omega) (h.trans ht.symm)
      obtain ⟨rfl, rfl⟩ := this
      exact hx ⟨y1, y2⟩
    · exact Or.inr ⟨fun h' => by have := i1.mp h'; omega, fun h' => by have := i2.mp h'; omega⟩
  · exact Or.inr ⟨fun h => hin (hz _ (Or.inl rfl) x hx1 hx2 h).2,
      fun h => hin (hz _ (Or.inr rfl) x hx1 hx2 h).2⟩

/-- The number of new stacks with home in a column range that contains the home of exactly one
new stack. -/
theorem cN_single {P : Plan} {home : Stk → Int} {t a b : Int} {S0 : Stk} (hv : S0.Valid P)
    (hf : first P S0 = t) (h1 : a ≤ home S0) (h2 : home S0 < b)
    (huniq : ∀ S, S.Valid P → first P S = t → a ≤ home S → home S < b → S = S0) (K : Kd) :
    cN P home t K a b = if S0.kind = K then 1 else 0 := by
  unfold cN
  split
  · rename_i hk
    apply Nat.le_antisymm
    · apply countP_le_one (allStk_nodup P K)
      intro S1 g1 S2 g2 p1 p2
      simp only [decide_eq_true_eq] at p1 p2
      rw [huniq S1 (mem_allStk.mp g1).2 p1.1 p1.2.1 p1.2.2,
        huniq S2 (mem_allStk.mp g2).2 p2.1 p2.2.1 p2.2.2]
    · apply List.countP_pos_iff.mpr
      exact ⟨S0, mem_allStk.mpr ⟨hk, hv⟩, by simp only [decide_eq_true_eq]; exact ⟨hf, h1, h2⟩⟩
  · rename_i hk
    rw [List.countP_eq_zero]
    intro S hS h
    simp only [decide_eq_true_eq] at h
    have := huniq S (mem_allStk.mp hS).2 h.1 h.2.1 h.2.2
    subst this
    exact hk (mem_allStk.mp hS).1

theorem widths_680 (x y z : Nat) (h : 27 * x + 2126 * y + 680 * z = 680) :
    x = 0 ∧ y = 0 ∧ z = 1 := by
  have hz : z = 0 ∨ z = 1 := by omega
  have hy : y = 0 := by omega
  subst hy
  rcases hz with rfl | rfl <;> omega

theorem widths_2126 (x y z : Nat) (h : 27 * x + 2126 * y + 680 * z = 2126) :
    x = 0 ∧ y = 1 ∧ z = 0 := by
  have hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
  have hy : y = 0 ∨ y = 1 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl <;> omega

/-- **The balance on the top line of a slot of an upper branch.** -/
theorem ev_utop {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) {i e q : Nat} (hs : USlot P i e q)
    (ht : upperTop P i e q = t) {a b z : Int} (hb : IsBlock P L t a b) (hz : a < z ∧ z < b)
    (hz1 : xi P (Rb P i + e) (nMinus P i) + slotOff q ≤ z)
    (hz2 : z < xi P (Rb P i + e) (nMinus P i) + slotOff q + slotWidth q) :
    Balanced P L (home P) t a b := by
  obtain ⟨s, hsd⟩ : ∃ s, s = xi P (Rb P i + e) (nMinus P i) + slotOff q := ⟨_, rfl⟩
  obtain ⟨w, hwd⟩ : ∃ w, w = slotWidth q := ⟨_, rfl⟩
  have hjt := upperTop_lt_join hs
  have hv0 := (first_uslot hs).1
  have hf0 := (first_uslot hs).2
  rw [ht] at hf0
  have hh0 := home_uslot hs
  have hi := hs.1
  have he := hs.2.1
  have hq := hs.2.2.1
  have h6 := hs.2.2.2
  have hb8 := slot_bounds q hq
  have hxa := xi_add P (Rb P i) e (nMinus P i)
  have hubx : ubX P i = xi P (Rb P i) (nMinus P i) := rfl
  have hc2 := creAt_le P i
  have h0 := upperTop_ge P i e q hq
  have h0' := h0
  rw [upperTop_zero] at h0'
  have hsr : ubX P i ≤ s ∧ s + w ≤ ubX P i + 15562 * creAt P i - 2126 := by
    by_cases h6' : q = 6
    · have := h6 h6'; omega
    · have := hb8.2.2.1 h6'; omega
  have hslot : ∀ x, s ≤ x → x < s + w → ¬ region P (x, t - 1) ∧ region P (x, t) := by
    intro x h1 h2
    constructor
    · rw [upper_slot_iff' hP hs (x := x) (y := t - 1) (by omega) (by omega) (by omega)
        (by omega)]
      omega
    · rw [upper_slot_iff' hP hs (x := x) (y := t) (by omega) (by omega) (by omega) (by omega)]
      omega
  have hfar : ∀ e', e' < e → ∀ x, s - 1 ≤ x →
      ¬ (xi P (Rb P i + e') (nMinus P i) + slotOff q ≤ x ∧
        x < xi P (Rb P i + e') (nMinus P i) + slotOff q + slotWidth q) := by
    intro e' he' x hx
    have hxa' := xi_add P (Rb P i) e' (nMinus P i)
    omega
  have sepL : Sep P L t (s - 1) := ub_sep hP T I hs ht (by omega) (by omega) (by omega)
    (fun e' he' => hfar e' he' _ (by omega))
  have sepR : Sep P L t (s + w) := ub_sep hP T I hs ht (by omega) (by omega) (by omega)
    (fun e' he' => hfar e' he' _ (by omega))
  have nonsep : ∀ x, s ≤ x → x < s + w → ¬ Sep P L t x := by
    intro x h1 h2 hsep
    rcases hsep with ⟨c, hc, c1, _, c3, c4⟩ | ⟨_, n2⟩
    · exact (hslot x h1 h2).1 (T.cell_mem hc c3 c4 c1)
    · exact n2 (hslot x h1 h2).2
  have ha : a = s - 1 := by
    rcases Int.lt_trichotomy a (s - 1) with h | h | h
    · exact absurd sepL (hb.2.2.2 _ h (by omega))
    · exact h
    · exact absurd hb.1 (nonsep a (by omega) (by omega))
  have hbw : b = s + w := by
    rcases Int.lt_trichotomy b (s + w) with h | h | h
    · exact absurd hb.2.1 (nonsep b (by omega) h)
    · exact h
    · exact absurd sepR (hb.2.2.2 _ (by omega) h)
  subst a
  subst b
  have hfull := wsum_block T D hb (by omega) (Or.inr rfl)
    (fun x h1 h2 => (hslot x (by omega) (by omega)).2)
  unfold wsum at hfull
  have hE : ∀ K, cE P L t K (s - 1) (s + w) = 0 := by
    intro K
    unfold cE
    rw [List.countP_eq_zero]
    intro r hr h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hcr, her, _, _, hx1, hx2⟩ := h
    by_cases hx : r.x = s - 1
    · exact block_left T hb (Or.inl rfl) hr hcr hx (fun h => by unfold PRect.Covers at h; omega)
    · exact (hslot r.x (by omega) hx2).1
        (T.cell_mem hr (Int.le_refl _) (by have := T.width_pos hr; omega) hcr)
  have huniq : ∀ S, S.Valid P → first P S = t → s - 1 ≤ home P S → home P S < s + w →
      S = slotStk (Rb P i + e) q := by
    intro S hv hf h1 h2
    rcases new_home_cases hP hv hf with ⟨k', hS', he', hh⟩ |
        ⟨i', e', q', hs', ht', hS', -, -, -, -, -⟩ | ⟨i', -, hi', -, hj, -, -⟩
    · exfalso
      have hk' : k' < nSigs P := by rw [hS'] at hv; exact hv
      obtain ⟨-, -, -, j0, jl⟩ := entry_rows hP hk' he'
      have hm := mainL_lt_mainR hP (show joinLine P 0 ≤ t by omega) jl
      have hu := upper_rows' hi (y := t) (by omega) (by omega)
      omega
    · have hjt' := upperTop_lt_join hs'
      have h0'' := upperTop_ge P i' e' q' hs'.2.2.1
      have hii : i' = i := upper_step_unique (by omega) hjt' (by omega) (by omega)
      subst hii
      have := upperTop_inj (P := P) (i := i') hs'.2.2.1 hq (by have := hs'.2.1; omega)
        (by omega) (ht'.trans ht.symm)
      obtain ⟨rfl, rfl⟩ := this
      exact hS'
    · exfalso
      rcases Nat.lt_or_ge i' i with h | h
      · have := base_lt P h
        have := Rb_mono P (Nat.le_of_lt h)
        unfold joinLine at hj
        omega
      · have := joinLine_le P h
        omega
  intro K
  rw [cB_block T D hb K, hE K, Nat.zero_add,
    cN_single hv0 hf0 (by rw [hh0]; omega) (by rw [hh0]; omega) huniq K]
  by_cases hq7 : q = 7
  · subst hq7
    have hw : w = 680 := by rw [hwd]; rfl
    have hk0 : (slotStk (Rb P i + e) 7).kind = .c := by simp [slotStk, Stk.kind]
    have hwc := widths_680 (cntBetween L t .a (s - 1 + 1) (s + w))
      (cntBetween L t .b (s - 1 + 1) (s + w)) (cntBetween L t .c (s - 1 + 1) (s + w)) (by omega)
    rw [hk0]
    cases K with
    | a => rw [ite_eq_right (by simp)]; exact hwc.1
    | b => rw [ite_eq_right (by simp)]; exact hwc.2.1
    | c => rw [ite_eq_left rfl]; exact hwc.2.2
  · have hw : w = 2126 := by rw [hwd]; unfold slotWidth; rw [ite_eq_right hq7]
    have hk0 : (slotStk (Rb P i + e) q).kind = .b := by simp [slotStk, hq7, Stk.kind]
    have hwc := widths_2126 (cntBetween L t .a (s - 1 + 1) (s + w))
      (cntBetween L t .b (s - 1 + 1) (s + w)) (cntBetween L t .c (s - 1 + 1) (s + w)) (by omega)
    rw [hk0]
    cases K with
    | a => rw [ite_eq_right (by simp)]; exact hwc.1
    | b => rw [ite_eq_left rfl]; exact hwc.2.1
    | c => rw [ite_eq_right (by simp)]; exact hwc.2.2

end Tiling.Sq3
