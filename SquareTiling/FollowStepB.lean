module

public import SquareTiling.FollowLocC
import Lean.Elab.Tactic.Omega

/-!
# Locations and storage stacks in the next row

The zone equivalence for lower branches holds in every row (`LineCtx.lower_iff`), and with the
one for upper branches it gives the locations of the invariant in row `t` (`LineCtx.loc`).

A storage stack never ends on a common line with the outer markers of its stored bit
(`no_common_outer`). So when it or the marker begins a new square on `t` while the other one
crosses the line, the position lemma keeps the order, and both cannot begin on `t` together; in
an upper branch that is filled, the stacks stand at their homes, and on the top line of the slot
of a storage stack no stack of the branch ends. Hence a storage stack stays between its outer
markers (`LineCtx.betw`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- A storage stack and an outer marker of its stored bit never end on a common line. -/
theorem no_common_outer (P : Plan) (j q : Nat) (hq : q = 0 ∨ q = 5) (t : Int)
    (h1 : (t - phase P (.c j)) % ((Stk.c j).kind.height : Int) = 0)
    (h2 : (t - phase P (.b (7 * j + q))) % ((Stk.b (7 * j + q)).kind.height : Int) = 0) :
    False := by
  have hc := cls_le_one' P j
  have e1 : ((Stk.c j).kind.height : Int) = 680 := rfl
  have e2 : ((Stk.b (7 * j + q)).kind.height : Int) = 2126 := rfl
  rw [e1] at h1
  rw [e2, phase_marker P (show q ≤ 5 by omega)] at h2
  simp only [phase] at h1
  obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero h2
  clear h1 h2
  rcases hq with rfl | rfl
  · have : dq 0 = 0 := rfl
    rw [this] at hk2
    omega
  · have : dq 5 = 55188 := rfl
    rw [this] at hk2
    omega

theorem last_storage_lt_marker {P : Plan} (hP : Valid P) {j q : Nat} (hj : j < nBits P)
    (hq : q ≤ 5) : last P (.c j) < last P (.b (7 * j + q)) := by
  rw [last_marker P hP hj hq, last_storage P hP hj]
  have := dq_bounds q
  omega

theorem first_marker_le_storage {P : Plan} {j q : Nat} (hj : j < nBits P) (hq : q ≤ 5) :
    first P (.b (7 * j + q)) < first P (.c j) := by
  rw [first_marker P hj hq, first_storage P hj]
  have := dq_bounds q
  have : dq q ≤ 55188 := by
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dq]
  omega

namespace LineCtx

variable {P : Plan} {L : List PRect} {t : Int}

/-- In the rows of the lower branch of the last step every stack is in the lower branch. -/
theorem lower_iff_last (C : LineCtx P L t) (ht : splitLine P (P.length - 1) ≤ t)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers t) :
    lowerBranch P (r.x, t) ↔ IsLower P t (labOf P L r) := by
  have hP := C.valid
  have T := C.tiles
  have hw := T.width_pos hr
  have hreg : region P (r.x, t) := T.cell_mem hr (Int.le_refl _) (by omega) hc
  have hpres := (C.rank r hr hc).present
  constructor
  · intro _
    have hk : (labOf P L r).kind ≠ .a := by
      intro hk
      obtain ⟨k, hk'⟩ := Stk.kind_a hk
      rw [hk'] at hpres
      have hkv : k < nSigs P := hpres.1
      have := (present_signal_iff P hkv t).mp hpres
      have := exit_lt_last_split hP (sigAt_mem P hkv)
      omega
    refine ⟨hk, hpres, ?_⟩
    have hrm := (remover_spec P hP (lowBit_lt hpres.1 hk)).1
    have := splitLine_le P (show remover P (lowBit (labOf P L r)) ≤ P.length - 1 by omega)
    omega
  · intro _
    rcases zone hreg with ⟨hl, _⟩ | ⟨hm, _⟩ | ⟨hu, _⟩
    · exact hl
    · exfalso
      have := hm.2.1
      simp only at this
      omega
    · exfalso
      obtain ⟨i, -, -, hi, -, -, -, -, -, -, hy2⟩ := hu
      have := joinLine_le P (show i ≤ P.length - 1 by omega)
      have := joinLine_last_lt P hP
      have hy2' : t < joinLine P i := hy2
      omega

/-- **Lower branches in the next row.** -/
theorem lower_iff (C : LineCtx P L t) (hS : SplitOK P L t) {r : PRect} (hr : r ∈ L)
    (hc : r.Covers t) : lowerBranch P (r.x, t) ↔ IsLower P t (labOf P L r) := by
  have hP := C.valid
  by_cases hB : ∃ i, i < P.length ∧ Lb P i < Lb P (i + 1) ∧ splitLine P i ≤ t ∧
      t < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54
  · obtain ⟨i, hi, hL, h1, h2⟩ := hB
    rcases Int.lt_or_eq_of_le h1 with h | h
    · exact C.lower_iff_inner hi h h2 hr hc
    · by_cases hi1 : i + 1 < P.length
      · exact C.lower_iff_split hS hi1 hL h hr hc
      · have : i = P.length - 1 := by omega
        subst this
        exact C.lower_iff_last (by omega) hr hc
  · have h1 : ¬ lowerBranch P (r.x, t) := by
      intro hb
      obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := hb
      have hf := lower_facts (x := r.x) (y := t) hi he hq h6 hx1 hx2 hy1 hy2
      have := Lb_succ P i
      exact hB ⟨i, hi, by omega, hy1, hf.2.2.2.2⟩
    have h2 : ¬ IsLower P t (labOf P L r) := fun h => hB (lower_rows_of' hP h)
    simp only [h1, h2]

/-- **The locations of the invariant in the next row.** -/
theorem loc (C : LineCtx P L t) (hS : SplitOK P L t) :
    ∀ r ∈ L, r.Covers t → Loc P t (labOf P L r) r :=
  fun _ hr hc => loc_of_iff C.valid C.tiles hr hc (C.lower_iff hS hr hc) (C.upper_iff hr hc)

/-- The square in row `t - 1` of a stack present there, given by a square of row `t` that
crosses the line, is that square. -/
theorem cross_old (C : LineCtx P L t) {r : PRect} (hr : r ∈ L) (_hc : r.Covers t)
    (h1 : r.Covers (t - 1)) : posAt P L (t - 1) (labOf P L r) = r.x :=
  posAt_eq C.disj C.inv.row hr h1

/-- Two different squares of row `t` with different labels begin on different columns. -/
theorem x_ne (C : LineCtx P L t) {r r' : PRect} (hr : r ∈ L) (hr' : r' ∈ L) (hc : r.Covers t)
    (hc' : r'.Covers t) (hne : labOf P L r ≠ labOf P L r') : r.x ≠ r'.x := by
  intro hx
  have hne' : r ≠ r' := fun h => hne (by rw [h])
  have := C.disj.disj r hr r' hr' t hc hc' hne'
  have := C.disj.wpos r hr
  have := C.disj.wpos r' hr'
  omega

/-- A square of row `t` that crosses the line is a separator. -/
theorem sep_of_cross (C : LineCtx P L t) {r : PRect} (hr : r ∈ L) (h1 : r.Covers (t - 1))
    (h2 : r.Covers t) : Sep P L t r.x :=
  Or.inl ⟨r, hr, h1, h2, Int.le_refl _, by have := C.disj.wpos r hr; omega⟩

/-- **A storage stack stays between its outer markers.** -/
theorem betw (C : LineCtx P L t) : ∀ r ∈ L, ∀ r' ∈ L, r.Covers t → r'.Covers t → ∀ j q,
    labOf P L r = .c j → labOf P L r' = .b (7 * j + q) → q ≤ 5 →
    (q = 0 → r'.x < r.x) ∧ (q = 5 → r.x < r'.x) := by
  intro r hr r' hr' hc hc' j q hl hl' hq
  have hP := C.valid
  have I := C.inv
  have hne := C.x_ne hr hr' hc hc' (by rw [hl, hl']; simp)
  have hpc := (C.rank r hr hc).present
  rw [hl] at hpc
  have hjv : j < nBits P := hpc.1
  -- the general argument for an outer marker `q ∈ {0, 5}`
  have key : (q = 0 ∨ q = 5) → ((q = 0 → r'.x < r.x) ∧ (q = 5 → r.x < r'.x)) := by
    intro hq05
    have hfm := first_marker_le_storage hjv hq
    by_cases h1 : r.Covers (t - 1)
    · by_cases h1' : r'.Covers (t - 1)
      · exact I.betw r hr r' hr' h1 h1' j q hl hl' hq
      · -- the marker begins a square on `t`, the storage stack crosses
        have hsep := C.sep_of_cross hr h1 hc
        have hpos := C.pos hsep hr' hc'
        have hpc1 : Present P (.c j) (t - 1) := by rw [← hl]; exact (I.row.rank r hr h1).present
        have hpm1 : Present P (.b (7 * j + q)) (t - 1) :=
          marker_present_of_storage hP hq hpc1
        obtain ⟨s, hs, hcs, hls, hpa⟩ := C.old_rect hpm1
        have hb := I.betw r hr s hs h1 hcs j q hl hls hq
        unfold PosLeft at hpos
        rw [hl', hpa] at hpos
        constructor
        · intro h0
          exact hpos.mpr (Or.inl ⟨hpm1, (hb.1 h0)⟩)
        · intro h5
          have : ¬ r'.x < r.x := by
            rw [hpos]
            rintro (⟨_, h⟩ | ⟨h, _⟩)
            · have := hb.2 h5; omega
            · have := hpm1.2.1; omega
          omega
    · by_cases h1' : r'.Covers (t - 1)
      · -- the storage stack begins a square on `t`, the marker crosses
        have hsep := C.sep_of_cross hr' h1' hc'
        have hpos := C.pos hsep hr hc
        unfold PosLeft at hpos
        rw [hl] at hpos
        have hpm1 : Present P (.b (7 * j + q)) (t - 1) := by
          rw [← hl']; exact (I.row.rank r' hr' h1').present
        -- where the storage stack stood
        have hside : (Present P (.c j) (t - 1) ∧ posAt P L (t - 1) (.c j) < r'.x ∨
            first P (.c j) = t ∧ home P (.c j) < r'.x) ↔ q = 5 := by
          rcases C.old_or_new (show Present P (.c j) t from hpc) with ⟨hp1, hf⟩ | hf
          · obtain ⟨s, hs, hcs, hls, hpa⟩ := C.old_rect hp1
            have hb := I.betw s hs r' hr' hcs h1' j q hls hl' hq
            rw [hpa]
            constructor
            · rintro (⟨_, h⟩ | ⟨h, _⟩)
              · rcases hq05 with h0 | h5
                · have := hb.1 h0; omega
                · exact h5
              · exact absurd h hf
            · intro h5; exact Or.inl ⟨hp1, hb.2 h5⟩
          · -- a new storage stack: the marker stands at its home
            obtain ⟨c, e, q', hsl, hS, htop, hj⟩ := upper_slot_of (S := .c j) (y := t) (by
              refine ⟨by simp [Stk.kind], hpc, ?_⟩
              show t < joinLine P (creator P j)
              have := first_storage_lt P hjv
              omega)
            have hq7 : q' = 7 := by
              unfold slotStk at hS; split at hS
              · assumption
              · simp at hS
            subst hq7
            have hjj : j = Rb P c + e := by unfold slotStk at hS; simp at hS; exact hS
            have hft : first P (.c j) = upperTop P c e 7 := by
              rw [hS]; exact (first_uslot hsl).2
            obtain ⟨u1, u2, u3⟩ := utop_rows hsl
            have hcj : creator P j = c := by rw [hjj]; exact (creator_of_uslot hsl).2.1
            have hmu : IsUpper P (t - 1) (.b (7 * j + q)) := by
              refine ⟨by simp [Stk.kind], hpm1, ?_⟩
              simp only [upBit]
              rw [show (7 * j + q) / 7 = j by omega, ite_eq_right (by omega), Nat.add_zero, hcj]
              omega
            have hex := I.exact r' hr' h1' (by rw [hl']; exact hmu) (by
              rw [hl']
              simp only [upBit]
              rw [show (7 * j + q) / 7 = j by omega, ite_eq_right (by omega), Nat.add_zero, hcj]
              omega)
            rw [hl'] at hex
            have hh1 : home P (.b (7 * j + q)) = xi P j (nMinus P c) + slotOff q := by
              simp only [home, upBit]
              rw [show (7 * j + q) / 7 = j by omega, show (7 * j + q) % 7 = q by omega,
                ite_eq_right (by omega), Nat.add_zero, hcj]
            have hh2 : home P (.c j) = xi P j (nMinus P c) + 6378 := by
              simp only [home, hcj]; rfl
            have hn1 : ¬ Present P (.c j) (t - 1) := fun h => by have := h.2.1; omega
            rw [hh2]
            constructor
            · rintro (⟨h, _⟩ | ⟨_, h⟩)
              · exact absurd h hn1
              · rcases hq05 with rfl | rfl
                · have : slotOff 0 = 0 := rfl
                  rw [hex, hh1, this] at h; omega
                · rfl
            · intro h5
              subst h5
              refine Or.inr ⟨hf, ?_⟩
              have : slotOff 5 = 11310 := rfl
              rw [hex, hh1, this]; omega
        constructor
        · intro h0
          subst h0
          have : ¬ r.x < r'.x := by
            rw [hpos, hside]; omega
          omega
        · intro h5
          exact hpos.mpr (hside.mpr h5)
      · -- both begin on `t`
        exfalso
        rcases C.new_cases hr hc h1 with hf | ⟨s, hs, hcs, hes, hls⟩
        · -- a new storage stack: the marker crosses the line
          rw [hl] at hf
          obtain ⟨c, e, q', hsl, hS, htop, hj⟩ := upper_slot_of (S := .c j) (y := t)
            ⟨by simp [Stk.kind], hpc, by
              show t < joinLine P (creator P j)
              have := first_storage_lt P hjv; omega⟩
          have hq7 : q' = 7 := by
            unfold slotStk at hS; split at hS
            · assumption
            · simp at hS
          subst hq7
          have hjj : j = Rb P c + e := by unfold slotStk at hS; simp at hS; exact hS
          have hft : first P (.c j) = upperTop P c e 7 := by rw [hS]; exact (first_uslot hsl).2
          obtain ⟨u1, u2, u3⟩ := utop_rows hsl
          have hcj : creator P j = c := by rw [hjj]; exact (creator_of_uslot hsl).2.1
          have hlm := last_storage_lt_marker hP hjv hq
          have hpm1 : Present P (.b (7 * j + q)) (t - 1) :=
            ⟨show 7 * j + q + 1 < 7 * nBits P by omega, by omega, by have := hpc.2.2; omega⟩
          obtain ⟨s', hs', hcs', hls', _⟩ := C.old_rect hpm1
          have hup : upBit (.b (7 * j + q)) = j := by
            simp only [upBit]
            rw [show (7 * j + q) / 7 = j by omega, ite_eq_right (by omega), Nat.add_zero]
          have hmu : IsUpper P (t - 1) (.b (7 * j + q)) :=
            ⟨by simp [Stk.kind], hpm1, by rw [hup, hcj]; omega⟩
          -- no marker of the stored bit ends on the top line of the slot of its storage stack
          have hx : s'.Covers t := by
            apply Classical.byContradiction
            intro hn
            have he : s'.y + s'.h = t := by unfold PRect.Covers at hcs' hn; omega
            have hle := line_end C.tiles I hs' hcs' he
            rw [hls'] at hle
            obtain ⟨_, _, h77, _⟩ := upper_no_line hP hsl (hft.symm.trans hf) hmu hle
            omega
          have := RankOK.eq_of_lab C.disj hs' hr' hx hc' (C.rank s' hs' hx) (C.rank r' hr' hc')
            (by rw [hls', hl'])
          subst this
          exact h1' hcs'
        · rcases C.new_cases hr' hc' h1' with hf' | ⟨s', hs', hcs', hes', hls'⟩
          · rw [hl'] at hf'
            have hc1 : first P (.c j) ≤ t - 1 := by
              have := (I.line s hs hcs).2.1
              rw [hls, hl] at this
              have := (C.tiles.height_pos hs)
              unfold PRect.Covers at hcs
              omega
            omega
          · have l1 := line_end C.tiles I hs hcs hes
            have l2 := line_end C.tiles I hs' hcs' hes'
            rw [hls, hl] at l1
            rw [hls', hl'] at l2
            exact no_common_outer P j q hq05 t l1 l2
  by_cases hq05 : q = 0 ∨ q = 5
  · exact key hq05
  · constructor
    · intro h; omega
    · intro h; omega

end LineCtx

end Tiling.Sq3
