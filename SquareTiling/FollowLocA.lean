module

public import SquareTiling.FollowStepA
import Lean.Elab.Tactic.Omega

/-!
# Zones of squares and of stacks

A square of a tiling lies in one zone of its row: a lower branch, the main interval, or an
upper branch (`rect_zone`). A stack lies in at most one zone (`main_not_lower`, `main_not_upper`,
`lower_not_upper`), and a stack in a branch lies in the rows of that branch. The column left of an
upper branch and the column right of a lower branch lie outside the region in the rows of the
branch (`ub_left_hole`, `lb_right_hole`), and in these rows a cell of the region lies in the
branch exactly when it lies on the side of that column (`ub_cell_iff`, `lb_cell_iff`).

The invariant of a row gives that a square lies in a branch exactly when its stack does
(`Inv.lower_iff`, `Inv.upper_iff`), and conversely these two equivalences give the locations of
the invariant (`loc_of_iff`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- **A square lies in one zone of its row.** -/
theorem rect_zone {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    {r : PRect} (hr : r ∈ L) {y : Int} (hc : r.Covers y) :
    (lowerBranch P (r.x, y) ∧ r.x + r.w < mainL P y) ∨
    (mainPart P (r.x, y) ∧ mainL P y ≤ r.x ∧ r.x + r.w ≤ mainR P y) ∨
    (upperBranch P (r.x, y) ∧ mainR P y < r.x) := by
  have hw := T.width_pos hr
  have hcell : ∀ x, r.x ≤ x → x < r.x + r.w → region P (x, y) :=
    fun x h1 h2 => T.cell_mem hr h1 h2 hc
  rcases zone (hcell r.x (Int.le_refl _) (by omega)) with ⟨hl, h1⟩ | ⟨hm, h1, h2⟩ | ⟨hu, h1⟩
  · left
    refine ⟨hl, ?_⟩
    apply Classical.byContradiction
    intro hn
    have hreg := hcell (mainL P y - 1) (by omega) (by omega)
    rcases zone hreg with ⟨_, h3⟩ | ⟨_, h3, _⟩ | ⟨hu, h3⟩
    · omega
    · omega
    · obtain ⟨i, e, q, hi, -, -, -, -, -, -, hy2⟩ := hu
      obtain ⟨i', -, -, -, -, -, -, -, -, hy1', -⟩ := hl
      have hm := main_of_lower_upper (y := y) hP hi hy1' hy2
      have := mainL_lt_mainR (y := y) hP hm.1 hm.2
      omega
  · right; left
    refine ⟨hm, h1, ?_⟩
    apply Classical.byContradiction
    intro hn
    have hreg := hcell (mainR P y) (by omega) (by omega)
    rcases zone hreg with ⟨_, h3⟩ | ⟨_, h3, h4⟩ | ⟨_, h3⟩ <;> omega
  · right; right; exact ⟨hu, by omega⟩

/-- No cell lies in the main interval and in an upper branch. -/
theorem not_main_upper {P : Plan} {x y : Int} (hm : mainPart P (x, y))
    (hu : upperBranch P (x, y)) : False := by
  obtain ⟨_, _, _, h4⟩ := hm
  have h4' : x < mainR P y := h4
  obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := hu
  have hf := upper_facts (x := x) (y := y) hi he hq h6 hx1 hx2 hy1 hy2
  omega

/-- No cell lies in the main interval and in a lower branch. -/
theorem not_main_lower {P : Plan} {x y : Int} (hm : mainPart P (x, y))
    (hl : lowerBranch P (x, y)) : False := by
  obtain ⟨_, _, h3, _⟩ := hm
  have h3' : mainL P y ≤ x := h3
  obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := hl
  have hf := lower_facts (x := x) (y := y) hi he hq h6 hx1 hx2 hy1 hy2
  omega

/-- No cell lies in a lower and in an upper branch. -/
theorem not_lower_upper {P : Plan} (hP : Valid P) {x y : Int} (hl : lowerBranch P (x, y))
    (hu : upperBranch P (x, y)) : False := by
  obtain ⟨i, e, q, hi, he, hq, h6, hx1, hx2, hy1, hy2⟩ := hu
  have hf := upper_facts (x := x) (y := y) hi he hq h6 hx1 hx2 hy1 hy2
  obtain ⟨i', e', q', hi', he', hq', h6', hx1', hx2', hy1', hy2'⟩ := hl
  have hf' := lower_facts (x := x) (y := y) hi' he' hq' h6' hx1' hx2' hy1' hy2'
  have hm := main_of_lower_upper (y := y) hP hi hy1' hy2
  have := mainL_lt_mainR (y := y) hP hm.1 hm.2
  omega

/-! ## Zones of stacks -/

theorem upBit_lt {P : Plan} {S : Stk} (hv : S.Valid P) (hk : S.kind ≠ .a) :
    upBit S < nBits P := by
  cases S with
  | b n => simp only [Stk.Valid] at hv; simp only [upBit]; split <;> omega
  | c j => exact hv
  | a k => exact absurd rfl hk

theorem lowBit_lt {P : Plan} {S : Stk} (hv : S.Valid P) (hk : S.kind ≠ .a) :
    lowBit S < nBits P := by
  cases S with
  | b n => simp only [Stk.Valid] at hv; simp only [lowBit]; omega
  | c j => exact hv
  | a k => exact absurd rfl hk

/-- A stack of the main part is not in a lower branch. -/
theorem main_not_lower {P : Plan} (hP : Valid P) {S : Stk} {y : Int} (hm : IsMain P y S) :
    ¬ IsLower P y S := by
  rintro ⟨hk, hp, hs⟩
  have hl := lowBit_lt hp.1 hk
  have := (Lrow_le_iff P hP hl y).mp
  cases S with
  | b n => simp only [IsMain, lowBit] at hm hs this; have := this hm.1; omega
  | c j => simp only [IsMain, lowBit] at hm hs this; have := this hm.1; omega
  | a k => exact hk rfl

/-- A stack of the main part is not in an upper branch. -/
theorem main_not_upper {P : Plan} {S : Stk} {y : Int} (hm : IsMain P y S) :
    ¬ IsUpper P y S := by
  rintro ⟨hk, hp, hs⟩
  have hu := upBit_lt hp.1 hk
  have := (lt_Rrow_iff P hu y).mp
  cases S with
  | b n => simp only [IsMain, upBit] at hm hs this; have := this hm.2; omega
  | c j => simp only [IsMain, upBit] at hm hs this; have := this hm.2; omega
  | a k => exact hk rfl

/-- A stack is not in a lower and in an upper branch. -/
theorem lower_not_upper {P : Plan} (hP : Valid P) {S : Stk} {y : Int} (hl : IsLower P y S) :
    ¬ IsUpper P y S := by
  rintro ⟨_, hp, hu⟩
  obtain ⟨hk, _, hs⟩ := hl
  cases S with
  | b n =>
    have hv : n + 1 < 7 * nBits P := hp.1
    simp only [upBit, lowBit] at hu hs
    by_cases h6 : n % 7 = 6
    · rw [ite_eq_left h6] at hu
      obtain ⟨j, rfl⟩ : ∃ j, n = 7 * j + 6 := ⟨n / 7, by omega⟩
      have hd := bridge_div j
      rw [hd.1] at hu hs
      have := join_lt_split_bridge hP (j := j) (by omega)
      omega
    · rw [ite_eq_right h6, Nat.add_zero] at hu
      have := join_lt_split_bit hP (j := n / 7) (by omega)
      omega
  | c j =>
    have hv : j < nBits P := hp.1
    simp only [upBit, lowBit] at hu hs
    have := join_lt_split_bit hP hv
    omega
  | a k => exact hk rfl

/-- A stack in a lower branch lies in the rows of the lower branch of its remover. -/
theorem lower_rows_of {P : Plan} (hP : Valid P) {S : Stk} {y : Int} (h : IsLower P y S) :
    ∃ i, i < P.length ∧ splitLine P i ≤ y ∧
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
    exact ⟨r, hsl.1, hs, by omega⟩
  · exfalso
    have hlow : lowBit (Stk.b (7 * (Lb P r + e) + 6)) = Lb P r + e := by
      simp only [lowBit]; omega
    have hL1 := Lb_succ P r
    have hrm : remover P (Lb P r + e) = r :=
      remover_eq P (j := Lb P r + e) (i := r) (by omega) (by omega) (by omega)
    rw [hlow, hrm] at hs
    have := hp.2.2
    omega

/-- A stack in an upper branch lies in the rows of the upper branch of its creator. -/
theorem upper_rows_of {P : Plan} {S : Stk} {y : Int} (h : IsUpper P y S) :
    ∃ i, i < P.length ∧ upperTop P i 0 0 ≤ y ∧ y < joinLine P i := by
  obtain ⟨c, e, q, hs, -, h1, h2⟩ := upper_slot_of h
  exact ⟨c, hs.1, Int.le_trans (upperTop_ge P c e q hs.2.2.1) h1, h2⟩

/-- A stack that begins on a line is not in a lower branch there. -/
theorem new_not_lower {P : Plan} (hP : Valid P) {S : Stk} (hv : S.Valid P) {t : Int}
    (hf : first P S = t) : ¬ IsLower P t S := by
  rintro ⟨hk, _, hs⟩
  cases S with
  | b n =>
    have hn : n + 1 < 7 * nBits P := hv
    simp only [lowBit] at hs
    by_cases h5 : n % 7 ≤ 5
    · obtain ⟨j, q, rfl, hq⟩ : ∃ j q, n = 7 * j + q ∧ q ≤ 5 := ⟨n / 7, n % 7, by omega, h5⟩
      have hd := marker_div j q hq
      rw [hd.1] at hs
      have := first_marker_lt P (show j < nBits P by omega) hq
      have := join_lt_split_bit hP (show j < nBits P by omega)
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, n = 7 * j + 6 := ⟨n / 7, by omega⟩
      have hd := bridge_div j
      rw [hd.1] at hs
      have := firstB_bridge_le (P := P) (j := j) (by omega)
      have := join_lt_split_bridge hP (j := j) (by omega)
      have hf' : first P (.b (7 * j + 6)) = firstB P (7 * j + 6) := rfl
      omega
  | c j =>
    have hj : j < nBits P := hv
    simp only [lowBit] at hs
    have := first_storage_lt P hj
    have := join_lt_split_bit hP hj
    omega
  | a k => exact hk rfl

/-! ## Holes next to the branches -/

/-- Left of an upper branch, in its rows and from the rows of the last guard of its step on,
lies a column outside the region. -/
theorem ub_left_hole {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {y : Int}
    (h1 : (base P i + 14) * 2126 + 57402 * Rb P i - 81 ≤ y) (h2 : y < joinLine P i) :
    ¬ region P (ubX P i - 1, y) := by
  have hu := (upper_rows' hi h1 h2).2
  intro hreg
  rcases zone hreg with ⟨hl, h3⟩ | ⟨_, _, h3⟩ | ⟨hb, _⟩
  · obtain ⟨i', -, -, -, -, -, -, -, -, hy1', -⟩ := hl
    have hm := main_of_lower_upper (y := y) hP hi hy1' h2
    have := mainL_lt_mainR (y := y) hP hm.1 hm.2
    omega
  · omega
  · obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := hb
    have hf := upper_facts (x := ubX P i - 1) (y := y) hi' he hq h6 hx1 hx2 hy1 hy2
    have hy2' : y < joinLine P i' := hy2
    have ht := hf.2.2.2.2
    rcases Nat.lt_trichotomy i' i with h | h | h
    · have := base_lt P h
      have := Rb_mono P (Nat.le_of_lt h)
      unfold joinLine at hy2'
      omega
    · subst h; omega
    · have := base_lt P h
      have := Rb_mono P (Nat.le_of_lt h)
      rw [upperTop_zero] at ht
      unfold joinLine at h2
      omega

/-- Right of a lower branch, in its rows, lies a column outside the region. -/
theorem lb_right_hole {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {y : Int}
    (h1 : splitLine P i ≤ y) (h2 : y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54) :
    ¬ region P (lbX P i + 15562 * remAt P i - 2126, y) := by
  have hl := (lower_rows hi h1 h2).2
  intro hreg
  rcases zone hreg with ⟨hb, _⟩ | ⟨_, h3, _⟩ | ⟨hu, h3⟩
  · obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := hb
    have hf := lower_facts (x := lbX P i + 15562 * remAt P i - 2126) (y := y) hi' he hq h6 hx1 hx2
      hy1 hy2
    have hii : i' = i := lower_step_unique hy1 hf.2.2.2.2 h1 h2
    subst hii
    omega
  · omega
  · obtain ⟨i', -, -, hi', -, -, -, -, -, -, hy2⟩ := hu
    have hm := main_of_lower_upper (y := y) hP hi' h1 hy2
    have := mainL_lt_mainR (y := y) hP hm.1 hm.2
    omega

/-- In the rows of an upper branch, a cell of the region lies in the branch exactly when it lies
at or right of the left end of the branch. -/
theorem ub_cell_iff {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {x y : Int}
    (h1 : upperTop P i 0 0 ≤ y) (h2 : y < joinLine P i) (hx : region P (x, y)) :
    upperBranch P (x, y) ↔ ubX P i ≤ x := by
  have hu := (upper_rows hi h1 h2).2
  constructor
  · intro hb
    obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := hb
    have hf := upper_facts (x := x) (y := y) hi' he hq h6 hx1 hx2 hy1 hy2
    have hii : i' = i := upper_step_unique hf.2.2.2.2 hy2 h1 h2
    subst hii
    exact hf.1
  · intro h
    rcases zone hx with ⟨hl, h3⟩ | ⟨_, _, h3⟩ | ⟨hb, _⟩
    · obtain ⟨i', -, -, -, -, -, -, -, -, hy1', -⟩ := hl
      have hm := main_of_lower_upper (y := y) hP hi hy1' h2
      have := mainL_lt_mainR (y := y) hP hm.1 hm.2
      omega
    · omega
    · exact hb

/-- In the rows of a lower branch, a cell of the region lies in the branch exactly when it lies
left of the column right of the branch. -/
theorem lb_cell_iff {P : Plan} (hP : Valid P) {i : Nat} (hi : i < P.length) {x y : Int}
    (h1 : splitLine P i ≤ y) (h2 : y < (base P i + 424) * 2126 + 57402 * Lb P (i + 1) - 54)
    (hx : region P (x, y)) : lowerBranch P (x, y) ↔ x < lbX P i + 15562 * remAt P i - 2126 := by
  have hl := (lower_rows hi h1 h2).2
  constructor
  · intro hb
    obtain ⟨i', e, q, hi', he, hq, h6, hx1, hx2, hy1, hy2⟩ := hb
    have hf := lower_facts (x := x) (y := y) hi' he hq h6 hx1 hx2 hy1 hy2
    have hii : i' = i := lower_step_unique hy1 hf.2.2.2.2 h1 h2
    subst hii
    exact hf.2.1
  · intro h
    rcases zone hx with ⟨hb, _⟩ | ⟨_, h3, _⟩ | ⟨hu, h3⟩
    · exact hb
    · omega
    · obtain ⟨i', -, -, hi', -, -, -, -, -, -, hy2⟩ := hu
      have hm := main_of_lower_upper (y := y) hP hi' h1 hy2
      have := mainL_lt_mainR (y := y) hP hm.1 hm.2
      omega

/-! ## Locations from the zones -/

/-- In a row with the invariant, a square lies in a lower branch exactly when its stack does,
and in an upper branch exactly when its stack does. -/
theorem Inv.lower_iff {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    {y : Int} (I : Inv P L y) {r : PRect} (hr : r ∈ L) (hc : r.Covers y) :
    lowerBranch P (r.x, y) ↔ IsLower P y (labOf P L r) := by
  constructor
  · exact lab_lower hP I hr hc
  · intro hl
    have h := (I.loc r hr hc).2.2 hl
    rcases rect_zone hP T hr hc with ⟨hb, _⟩ | ⟨_, h1, _⟩ | ⟨hu, _⟩
    · exact hb
    · omega
    · exact absurd (lab_upper hP I hr hc hu) (lower_not_upper hP hl)

theorem Inv.upper_iff {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    {y : Int} (I : Inv P L y) {r : PRect} (hr : r ∈ L) (hc : r.Covers y) :
    upperBranch P (r.x, y) ↔ IsUpper P y (labOf P L r) := by
  constructor
  · exact lab_upper hP I hr hc
  · intro hu
    have h := (I.loc r hr hc).2.1 hu
    rcases rect_zone hP T hr hc with ⟨hb, _⟩ | ⟨_, _, h1⟩ | ⟨hb, _⟩
    · exact absurd hu (lower_not_upper hP (lab_lower hP I hr hc hb))
    · have := T.width_pos hr; omega
    · exact hb

/-- **Locations from the zones.** If a square lies in a lower branch exactly when its stack
does, and in an upper branch exactly when its stack does, it has the location of its stack. -/
theorem loc_of_iff {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    {y : Int} {r : PRect} (hr : r ∈ L) (hc : r.Covers y)
    (hl : lowerBranch P (r.x, y) ↔ IsLower P y (labOf P L r))
    (hu : upperBranch P (r.x, y) ↔ IsUpper P y (labOf P L r)) : Loc P y (labOf P L r) r := by
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    rcases rect_zone hP T hr hc with ⟨hb, _⟩ | ⟨_, h1, h2⟩ | ⟨hb, _⟩
    · exact absurd (hl.mp hb) (main_not_lower hP hm)
    · exact ⟨h1, h2⟩
    · exact absurd (hu.mp hb) (main_not_upper hm)
  · intro hU
    have hb := hu.mpr hU
    rcases rect_zone hP T hr hc with ⟨hb', _⟩ | ⟨hm, _⟩ | ⟨_, h1⟩
    · exact absurd hb (fun h => not_lower_upper hP hb' h)
    · exact (not_main_upper hm hb).elim
    · exact h1
  · intro hL
    have hb := hl.mpr hL
    rcases rect_zone hP T hr hc with ⟨_, h1⟩ | ⟨hm, _⟩ | ⟨hb', _⟩
    · exact h1
    · exact (not_main_lower hm hb).elim
    · exact (not_lower_upper hP hb hb').elim

end Tiling.Sq3
