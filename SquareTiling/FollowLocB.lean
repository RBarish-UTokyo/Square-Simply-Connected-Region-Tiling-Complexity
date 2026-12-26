module

public import SquareTiling.FollowLocA
import Lean.Elab.Tactic.Omega

/-!
# Zones in the next row: upper branches, and lower branches away from split lines

On a line `t` with the context of the step (`LineCtx`), a square of row `t` lies in an upper
branch exactly when its stack does (`LineCtx.upper_iff`): the column left of the upper branch is
a separator, and by the position lemma a square lies right of it exactly when its stack stood
right of it in row `t - 1` or is a new stack of a slot of the branch.

In the same way, in a row of a lower branch below its split line, a square lies in the lower
branch exactly when its stack does (`LineCtx.lower_iff_inner`); the column right of the lower
branch is the separator. In rows without a lower branch, and in the rows of the lower branch of
the last step, the equivalence holds trivially (`LineCtx.lower_iff_none`,
`LineCtx.lower_iff_last`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- A stack in a lower branch lies in the rows of the lower branch of a step that removes stored
bits. -/
theorem lower_rows_of' {P : Plan} (hP : Valid P) {S : Stk} {y : Int} (h : IsLower P y S) :
    ∃ i, i < P.length ∧ Lb P i < Lb P (i + 1) ∧ splitLine P i ≤ y ∧
      y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54 := by
  obtain ⟨hk, hp, hs⟩ := h
  rcases last_cases hP hp.1 rfl with ⟨k, rfl, _, _⟩ | ⟨r, e, q, hsl, rfl, hb⟩ |
      ⟨r, e, hr, he, rfl, hb⟩
  · exact absurd rfl hk
  · have hrm := (remover_of_lslot hP hsl).2.1
    have hq := hsl.2.2.1
    have hlow : lowBit (slotStk (Lb P r + e) q) = Lb P r + e := by
      unfold slotStk; split <;> simp only [lowBit] <;> omega
    rw [hlow, hrm] at hs
    have := lowerBot_lt hsl
    have := hp.2.2
    have he := hsl.2.1
    have := Lb_succ P r
    exact ⟨r, hsl.1, by omega, hs, by omega⟩
  · exfalso
    have hlow : lowBit (Stk.b (7 * (Lb P r + e) + 6)) = Lb P r + e := by
      simp only [lowBit]; omega
    have hL1 := Lb_succ P r
    have hrm : remover P (Lb P r + e) = r :=
      remover_eq P (j := Lb P r + e) (i := r) (by omega) (by omega) (by omega)
    rw [hlow, hrm] at hs
    have := hp.2.2
    omega

/-- No join line lies in the rows of an upper branch. -/
theorem no_join_in_ub {P : Plan} {i c : Nat} {t : Int} (h1 : upperTop P i 0 0 ≤ t)
    (h2 : t < joinLine P i) : joinLine P c ≠ t := by
  intro hc
  rcases Nat.lt_trichotomy c i with h | h | h
  · have := base_lt P h
    have := Rb_mono P (Nat.le_of_lt h)
    rw [upperTop_zero] at h1
    unfold joinLine at hc
    omega
  · subst h; omega
  · have := joinLine_lt P h; omega

namespace LineCtx

variable {P : Plan} {L : List PRect} {t : Int}

/-- The square of a stack present in row `t - 1`. -/
theorem old_rect (C : LineCtx P L t) {S : Stk} (hp : Present P S (t - 1)) :
    ∃ r' ∈ L, r'.Covers (t - 1) ∧ labOf P L r' = S ∧ posAt P L (t - 1) S = r'.x := by
  obtain ⟨r', hr', hc', -, hl⟩ := C.inv.row.ex C.disj (K := S.kind) (mem_expK.mpr ⟨rfl, hp⟩)
  refine ⟨r', hr', hc', hl, ?_⟩
  rw [← hl]
  exact posAt_eq C.disj C.inv.row hr' hc'

/-- A stack present in row `t` was present in row `t - 1` or begins on `t`. -/
theorem old_or_new (C : LineCtx P L t) {S : Stk} (hp : Present P S t) :
    (Present P S (t - 1) ∧ first P S ≠ t) ∨ first P S = t := by
  rcases (present_step C.valid S t).mp hp with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact Or.inl ⟨h1, by have := h1.2.1; omega⟩
  · exact Or.inr h2

/-- **Upper branches in the next row.** -/
theorem upper_iff (C : LineCtx P L t) {r : PRect} (hr : r ∈ L) (hc : r.Covers t) :
    upperBranch P (r.x, t) ↔ IsUpper P t (labOf P L r) := by
  have hP := C.valid
  have T := C.tiles
  have hpres := (C.rank r hr hc).present
  by_cases hU : ∃ i, i < P.length ∧ upperTop P i 0 0 ≤ t ∧ t < joinLine P i
  · obtain ⟨i, hi, h1, h2⟩ := hU
    have h00 := upperTop_zero P i
    have hZt : ¬ region P (ubX P i - 1, t) := ub_left_hole hP hi (by omega) h2
    have hZt1 : ¬ region P (ubX P i - 1, t - 1) := ub_left_hole hP hi (by omega) (by omega)
    have hsep : Sep P L t (ubX P i - 1) := Or.inr ⟨hZt1, hZt⟩
    have hpos := C.pos hsep hr hc
    have hw := T.width_pos hr
    have hreg : region P (r.x, t) := T.cell_mem hr (Int.le_refl _) (by omega) hc
    have hne : r.x ≠ ubX P i - 1 := fun h => hZt (h ▸ hreg)
    rw [ub_cell_iff hP hi h1 h2 hreg]
    have key : ubX P i ≤ r.x ↔ ¬ PosLeft P L (home P) t (labOf P L r) (ubX P i - 1) := by
      rw [← hpos]; omega
    rw [key]
    unfold PosLeft
    generalize labOf P L r = S at hpres
    rcases C.old_or_new hpres with ⟨hp1, hf⟩ | hf
    · obtain ⟨r', hr', hc', hl', hpa⟩ := C.old_rect hp1
      rw [hpa]
      have hreg' : region P (r'.x, t - 1) := T.cell_mem hr' (Int.le_refl _)
        (by have := T.width_pos hr'; omega) hc'
      have hne' : r'.x ≠ ubX P i - 1 := fun h => hZt1 (h ▸ hreg')
      -- the side of the stack in row `t - 1`
      have hside : r'.x < ubX P i - 1 ↔ ¬ IsUpper P (t - 1) S := by
        rw [← hl', ← Inv.upper_iff hP T C.inv hr' hc']
        by_cases ht1 : upperTop P i 0 0 ≤ t - 1
        · rw [ub_cell_iff hP hi ht1 (by omega) hreg']; omega
        · have hno : ¬ upperBranch P (r'.x, t - 1) := by
            intro hb
            obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := hb
            have hf := upper_facts (x := r'.x) (y := t - 1) hi' he hq h6 hx1 hx2 hy1 hy2
            have := ustep_eq (Or.inl rfl) hf.2.2.2.2 hy2 h1 h2
            subst this
            omega
          simp only [hno, not_false_eq_true, iff_true]
          have hmr := (upper_rows' hi (y := t - 1) (by omega) (by omega)).2
          rcases zone hreg' with ⟨hl, h3⟩ | ⟨_, _, h3⟩ | ⟨hb, _⟩
          · obtain ⟨i', -, -, -, -, -, -, -, -, hy1', -⟩ := hl
            have hm := main_of_lower_upper (y := t - 1) hP hi hy1' (by omega)
            have := mainL_lt_mainR (y := t - 1) hP hm.1 hm.2
            omega
          · omega
          · exact absurd hb hno
      have hup : IsUpper P t S ↔ IsUpper P (t - 1) S := by
        unfold IsUpper
        have hnj := no_join_in_ub (c := creator P (upBit S)) h1 h2
        constructor
        · rintro ⟨a1, _, a3⟩; exact ⟨a1, hp1, by omega⟩
        · rintro ⟨a1, _, a3⟩; exact ⟨a1, hpres, by omega⟩
      rw [hup]
      constructor
      · intro h
        apply Classical.byContradiction
        intro hn
        exact h (Or.inl ⟨hp1, hside.mpr hn⟩)
      · intro h hn
        rcases hn with ⟨_, h'⟩ | ⟨h', _⟩
        · exact (hside.mp h') h
        · exact hf h'
    · have hn1 : ¬ Present P S (t - 1) := fun h => by have := h.2.1; omega
      rcases new_home_cases hP hpres.1 hf with ⟨k, rfl, hk, hh⟩ |
          ⟨i', e, q, hsl, htop, rfl, hh, hub, -, -, -⟩ | ⟨i', -, hi', -, hj, -, -⟩
      · -- a new signal is not in an upper branch
        have hkv : k < nSigs P := hpres.1
        obtain ⟨_, _, _, r1, r2⟩ := entry_rows hP hkv hk
        have hm := mainL_lt_mainR hP (y := t) (by omega) r2
        have hmr := (upper_rows hi h1 h2).2
        have hnu : ¬ IsUpper P t (.a k) := fun h => h.1 rfl
        constructor
        · intro h; exact absurd (Or.inr ⟨hf, by omega⟩) h
        · intro h; exact absurd h hnu
      · -- a new stack of a slot of the upper branch
        obtain ⟨u1, u2, _⟩ := utop_rows hsl
        have hii : i' = i := upper_step_unique (by omega) (by omega) h1 h2
        subst hii
        have hu : IsUpper P t (slotStk (Rb P i' + e) q) := by
          refine ⟨?_, hpres, ?_⟩
          · unfold slotStk; split <;> simp [Stk.kind]
          · rw [creator_up_uslot hsl]; omega
        simp only [hu, iff_true]
        rintro (⟨h', _⟩ | ⟨_, h'⟩)
        · exact hn1 h'
        · omega
      · exact absurd hj (no_join_in_ub h1 h2)
  · have hno : ¬ upperBranch P (r.x, t) := by
      intro hb
      obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := hb
      have hf := upper_facts (x := r.x) (y := t) hi he hq h6 hx1 hx2 hy1 hy2
      exact hU ⟨i, hi, hf.2.2.2.2, hy2⟩
    have hnu : ¬ IsUpper P t (labOf P L r) := by
      intro h
      exact hU (upper_rows_of h)
    simp only [hno, hnu]

/-- **Lower branches in the next row, below the split line.** -/
theorem lower_iff_inner (C : LineCtx P L t) {i : Nat} (hi : i < P.length)
    (h1 : splitLine P i < t) (h2 : t < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers t) :
    lowerBranch P (r.x, t) ↔ IsLower P t (labOf P L r) := by
  have hP := C.valid
  have T := C.tiles
  have hpres := (C.rank r hr hc).present
  have hZt : ¬ region P (lbX P i + 15562 * remAt P i - 2126, t) :=
    lb_right_hole hP hi (by omega) h2
  have hZt1 : ¬ region P (lbX P i + 15562 * remAt P i - 2126, t - 1) :=
    lb_right_hole hP hi (by omega) (by omega)
  have hsep : Sep P L t (lbX P i + 15562 * remAt P i - 2126) := Or.inr ⟨hZt1, hZt⟩
  have hpos := C.pos hsep hr hc
  have hw := T.width_pos hr
  have hreg : region P (r.x, t) := T.cell_mem hr (Int.le_refl _) (by omega) hc
  rw [lb_cell_iff hP hi (by omega) h2 hreg, hpos]
  unfold PosLeft
  have hlr := (lower_rows hi (y := t) (by omega) h2).2
  generalize labOf P L r = S at hpres
  rcases C.old_or_new hpres with ⟨hp1, hf⟩ | hf
  · obtain ⟨r', hr', hc', hl', hpa⟩ := C.old_rect hp1
    rw [hpa]
    have hreg' : region P (r'.x, t - 1) := T.cell_mem hr' (Int.le_refl _)
      (by have := T.width_pos hr'; omega) hc'
    have hside : r'.x < lbX P i + 15562 * remAt P i - 2126 ↔ IsLower P (t - 1) S := by
      rw [← hl', ← Inv.lower_iff hP T C.inv hr' hc', lb_cell_iff hP hi (by omega) (by omega) hreg']
    have hlow : IsLower P t S ↔ IsLower P (t - 1) S := by
      constructor
      · rintro ⟨a1, _, a3⟩
        refine ⟨a1, hp1, ?_⟩
        apply Classical.byContradiction
        intro hlt
        have hst : splitLine P (remover P (lowBit S)) = t := by omega
        have hb2 : t < (base P (remover P (lowBit S)) + 424) * 2126 +
            57402 * Lb P (remover P (lowBit S) + 1) - 54 := by
          unfold splitLine at hst; omega
        have := lower_step_unique (P := P) (y := t) (Int.le_of_eq hst) hb2
          (show splitLine P i ≤ t by omega) h2
        rw [this] at hst
        omega
      · rintro ⟨a1, _, a3⟩; exact ⟨a1, hpres, by omega⟩
    rw [hlow]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hside.mp h
      · exact absurd h hf
    · intro h; exact Or.inl ⟨hp1, hside.mpr h⟩
  · have hnl := new_not_lower hP hpres.1 hf
    simp only [hnl, iff_false]
    have hn1 : ¬ Present P S (t - 1) := fun h => by have := h.2.1; omega
    rintro (⟨h', _⟩ | ⟨_, h'⟩)
    · exact hn1 h'
    · rcases new_home_cases hP hpres.1 hf with ⟨k, rfl, hk, hh⟩ |
          ⟨i', e, q, hsl, htop, rfl, hh, hub, hmr, -, -⟩ | ⟨i', hi1, hi', hR, hj, hh, hmr⟩
      · omega
      · obtain ⟨u1, u2, _⟩ := utop_rows hsl
        have hm := main_of_lower_upper (y := t) hP hsl.1 (show splitLine P i ≤ t by omega)
          (by omega)
        have := mainL_lt_mainR (y := t) hP hm.1 hm.2
        omega
      · have hm := main_of_lower_upper (y := t - 1) hP hi' (show splitLine P i ≤ t - 1 by omega)
          (by omega)
        have := mainL_lt_mainR (y := t - 1) hP hm.1 hm.2
        have hlr' := (lower_rows hi (y := t - 1) (by omega) (by omega)).2
        omega

end LineCtx

end Tiling.Sq3
