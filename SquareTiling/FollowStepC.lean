module

public import SquareTiling.FollowStepB
import Lean.Elab.Tactic.Omega

/-!
# The invariant of the next row

While an upper branch is filled, its stacks stand at their homes in row `t` as well
(`LineCtx.exact`). A new stack of a slot fills the slot, which is a block (`ub_sep`). The top
lines of the slots of a branch are spread over many lines of its stacks, so a stack of the
branch can end on a line `t` of the filling, even on the top line of the slot of the same
marker of the next stored bit. It then begins its next square at its home, because
the columns on both sides of its slot are separators (`ub_sep_fill`): a neighboring slot has not
begun, or the square of its stack stands at its home and crosses `t`. Indeed two neighboring
stacks of a branch have no common line while the branch is filled (`nbr_no_line`): two
consecutive stacks of `B`'s never have one, and a storage stack and the markers `2` and `3` of
its stored bit have one only on levels that the filling does not reach (`no_common_fill`).
With the labels, lines, locations and storage stacks of the previous files this gives the
invariant of row `t` (`LineCtx.next`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Neighboring stacks of an upper branch that is filled -/

/-- **A storage stack and the markers `2` and `3` while the branch is filled.** Let `T` be the
base level of the step that creates the stored bit `j` of class `κ`, and let `t` be a line from
the top line of the storage slot to the end of the filling. Then `t` is not a common line of
the storage stack and of the marker `2` or `3`: such a line lies on a level `w` with `w - T`
congruent to `170` or `201` modulo `340`, but here `35 ≤ w - T ≤ 62`. -/
theorem no_common_fill (T κ j R : Int) (q : Nat) (hq : q = 2 ∨ q = 3) (t : Int)
    (hT : (T - 170 * κ) % 340 = 0)
    (h1 : (T + 20) * 2126 + 57402 * j + 57467 ≤ t)
    (h2 : t < (T + 75) * 2126 + 57402 * R) (hR : R ≤ j)
    (hc : (t - (57402 * j + 18387 + 340 * κ)) % 680 = 0)
    (hb : (t - (57402 * j + dq q)) % 2126 = 0) : False := by
  obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hb
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hc
  clear hb hc
  have e : (w * 2126 + dq q - 18387 - 340 * κ) % 680 = 0 :=
    Int.emod_eq_zero_of_dvd ⟨k, by omega⟩
  clear hk
  rcases (storage_marker w κ q (by omega)).mp e with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
  · omega
  · clear e
    rcases hq with rfl | rfl
    · have hd : dq 2 = 27567 := rfl
      rw [hd] at hw
      omega
    · have hd : dq 3 = 27621 := rfl
      rw [hd] at hw
      omega
  · clear e
    rcases hq with rfl | rfl
    · have hd : dq 2 = 27567 := rfl
      rw [hd] at hw
      omega
    · have hd : dq 3 = 27621 := rfl
      rw [hd] at hw
      omega
  · omega

/-- The stack of a slot determines the slot. -/
theorem slotStk_b_inj {j e q e' q' : Nat} (hq : q < 8) (hq' : q' < 7)
    (h : slotStk (j + e) q = .b (7 * (j + e') + q')) : e = e' ∧ q = q' := by
  unfold slotStk at h
  split at h
  · cases h
  · have := Stk.b.inj h
    omega

/-- The slot after a slot of an upper branch: the slot of the next stack of `B`'s, or the
storage slot after the slot of the marker `2`, or the slot of the marker `3` after the storage
slot. -/
theorem slot_nbr {e q e' q' : Nat} (hq : q < 8) (hq' : q' < 8) (_he : e ≤ 1) (_he' : e' ≤ 1)
    (h : 15562 * (e : Int) + slotOff q + slotWidth q = 15562 * e' + slotOff q') :
    (q ≠ 7 ∧ q' ≠ 7 ∧ 7 * e' + q' = 7 * e + q + 1) ∨ (e' = e ∧ q = 2 ∧ q' = 7) ∨
      (e' = e ∧ q = 7 ∧ q' = 3) := by
  have h1 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  have h2 : q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4 ∨ q' = 5 ∨ q' = 6 ∨ q' = 7 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [slotOff, slotWidth, Nat.reduceEqDiff, ite_false, ite_true] at h <;> omega

/-- The slot that contains the column left of a slot ends where that slot begins. -/
theorem slot_adj_left {e q e' q' : Nat} (hq : q < 8) (hq' : q' < 8)
    (a : 15562 * (e' : Int) + slotOff q' ≤ 15562 * e + slotOff q - 1)
    (b : 15562 * (e : Int) + slotOff q - 1 < 15562 * e' + slotOff q' + slotWidth q') :
    15562 * (e' : Int) + slotOff q' + slotWidth q' = 15562 * e + slotOff q := by
  apply Classical.byContradiction
  intro hne
  have hw := (slot_bounds q hq).2.2.2.2.2.2.2
  have := slot_unique (e := e) (e' := e') hq hq' (o := 15562 * e + slotOff q) (Int.le_refl _)
    (by omega) (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := this
  omega

/-- The slot that contains the column right of a slot begins where that slot ends. -/
theorem slot_adj_right {e q e' q' : Nat} (hq : q < 8) (hq' : q' < 8)
    (a : 15562 * (e' : Int) + slotOff q' ≤ 15562 * e + slotOff q + slotWidth q)
    (b : 15562 * (e : Int) + slotOff q + slotWidth q < 15562 * e' + slotOff q' + slotWidth q') :
    15562 * (e : Int) + slotOff q + slotWidth q = 15562 * e' + slotOff q' := by
  apply Classical.byContradiction
  intro hne
  have hw := (slot_bounds q hq).2.2.2.2.2.2.2
  have := slot_unique (e := e) (e' := e') hq hq' (o := 15562 * e + slotOff q + slotWidth q - 1)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ := this
  omega

/-- While an upper branch is filled, the storage stack of a stored bit of the branch and the
marker `2` or `3` of that stored bit have no common line. -/
theorem storage_fill {P : Plan} {c e : Nat} (hs : USlot P c e 7) {q : Nat} (hq : q = 2 ∨ q = 3)
    {t : Int} (hb : upperTop P c e 7 ≤ t) (hf : t < fillEnd P c)
    (hlc : (t - phase P (slotStk (Rb P c + e) 7)) %
      ((slotStk (Rb P c + e) 7).kind.height : Int) = 0)
    (hlb : (t - phase P (slotStk (Rb P c + e) q)) %
      ((slotStk (Rb P c + e) q).kind.height : Int) = 0) : False := by
  obtain ⟨hn, hcr, -⟩ := creator_of_uslot hs
  have hcl : cls P (Rb P c + e) = tagAt P c := by rw [cls_creator hn, hcr]
  have hq7 : q ≠ 7 := by omega
  rw [upperTop_eq] at hb
  have hst : slotTop 7 = 57467 := rfl
  rw [hst] at hb
  unfold fillEnd at hf
  have hT : ((base P c : Int) - 170 * (tagAt P c : Int)) % 340 = 0 :=
    Int.emod_eq_zero_of_dvd ⟨3 * (c : Int), by unfold base; omega⟩
  have h1 : ((base P c : Int) + 20) * 2126 + 57402 * ((Rb P c + e : Nat) : Int) + 57467 ≤
      t := by
    clear hlc hlb hT
    omega
  have hR : (Rb P c : Int) ≤ ((Rb P c + e : Nat) : Int) := by
    clear hlc hlb hT
    omega
  unfold slotStk at hlc hlb
  rw [ite_eq_left rfl] at hlc
  rw [ite_eq_right hq7, phase_b P _ q (by omega)] at hlb
  have e1 : ((Stk.c (Rb P c + e)).kind.height : Int) = 680 := rfl
  have e2 : ((Stk.b (7 * (Rb P c + e) + q)).kind.height : Int) = 2126 := rfl
  rw [e1] at hlc
  rw [e2] at hlb
  simp only [phase] at hlc
  rw [hcl] at hlc
  exact no_common_fill (base P c) (tagAt P c) ((Rb P c + e : Nat) : Int) (Rb P c) q hq t hT h1 hf
    hR hlc hlb

/-- **Neighboring stacks of an upper branch have no common line while the branch is
filled.** -/
theorem nbr_no_line {P : Plan} {c e q e' q' : Nat} (hs : USlot P c e q) (hs' : USlot P c e' q')
    (hadj : 15562 * (e : Int) + slotOff q + slotWidth q = 15562 * e' + slotOff q') {t : Int}
    (hb : upperTop P c e q ≤ t) (hb' : upperTop P c e' q' ≤ t) (hf : t < fillEnd P c)
    (hl : (t - phase P (slotStk (Rb P c + e) q)) %
      ((slotStk (Rb P c + e) q).kind.height : Int) = 0)
    (hl' : (t - phase P (slotStk (Rb P c + e') q')) %
      ((slotStk (Rb P c + e') q').kind.height : Int) = 0) : False := by
  have hc2 := creAt_le P c
  have he := hs.2.1
  have he' := hs'.2.1
  rcases slot_nbr hs.2.2.1 hs'.2.2.1 (by omega) (by omega) hadj with ⟨h7, h7', hn⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · unfold slotStk at hl hl'
    rw [ite_eq_right h7] at hl
    rw [ite_eq_right h7',
      show 7 * (Rb P c + e') + q' = 7 * (Rb P c + e) + q + 1 by omega] at hl'
    exact consec_b P _ t hl hl'
  · exact storage_fill hs' (Or.inl rfl) hb' hf hl' hl
  · exact storage_fill hs (Or.inr rfl) hb hf hl hl'

/-- **Separators while an upper branch is filled.** On a line `t` of the filling of the upper
branch of step `c`, a column of the branch, or next to it, is a separator if no slot with this
column begins on `t` and the stack of a slot with this column that has begun has no line on
`t`: then the slot has not begun, or the square of its stack stands at its home and crosses
`t`. -/
theorem ub_sep_fill {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    {t : Int} (I : Inv P L (t - 1)) {c : Nat} (hc : c < P.length)
    (h1 : upperTop P c 0 0 ≤ t - 1) (h2 : t < fillEnd P c) {x : Int} (hx1 : ubX P c - 1 ≤ x)
    (hx2 : x ≤ ubX P c + 15562 * creAt P c - 2126)
    (hno : ∀ e' q', USlot P c e' q' → xi P (Rb P c + e') (nMinus P c) + slotOff q' ≤ x →
      x < xi P (Rb P c + e') (nMinus P c) + slotOff q' + slotWidth q' →
      (upperTop P c e' q' = t → False) ∧ (upperTop P c e' q' ≤ t - 1 →
        (t - phase P (slotStk (Rb P c + e') q')) %
          ((slotStk (Rb P c + e') q').kind.height : Int) = 0 → False)) :
    Sep P L t x := by
  have hj : t < joinLine P c := by
    unfold fillEnd at h2
    unfold joinLine
    omega
  have h00 := upperTop_zero P c
  have hz : ∀ y, (y = t - 1 ∨ y = t) → ∀ x', ubX P c - 1 ≤ x' →
      x' ≤ ubX P c + 15562 * creAt P c - 2126 → region P (x', y) →
      upperBranch P (x', y) ∧ ubX P c ≤ x' ∧ x' < ubX P c + 15562 * creAt P c - 2126 :=
    fun y hy x' a b h => zone_ub hP hc hy (by omega) hj a b h
  by_cases hin : ubX P c ≤ x ∧ x < ubX P c + 15562 * creAt P c - 2126
  · obtain ⟨e', q', hs', y1, y2⟩ := ub_slot_of hc hin.1 hin.2
    have hy0 : (base P c + 14) * 2126 + 57402 * Rb P c - 81 ≤ t - 1 := by omega
    have i1 := upper_slot_iff' hP hs' (y := t - 1) y1 y2 hy0 (by omega)
    have i2 := upper_slot_iff' hP hs' (y := t) y1 y2 (by omega) hj
    obtain ⟨n1, n2⟩ := hno e' q' hs' y1 y2
    rcases Int.lt_trichotomy (upperTop P c e' q') t with h | h | h
    · -- the slot has begun: the square of row `t - 1` stands at its home and crosses the line
      obtain ⟨r, hr, ⟨rx1, rx2⟩, hcov⟩ := T.rect_of_mem (i1.mpr (by omega))
      refine Or.inl ⟨r, hr, hcov, ?_, rx1, rx2⟩
      apply Classical.byContradiction
      intro hn
      have he : r.y + r.h = t := by unfold PRect.Covers at hcov hn; omega
      have hwr := T.width_pos hr
      have hrx : ubX P c ≤ r.x := by
        apply Classical.byContradiction
        intro hlt
        have := (hz (t - 1) (Or.inl rfl) (ubX P c - 1) (Int.le_refl _) (by omega)
          (T.cell_mem hr (by omega) (by omega) hcov)).2.1
        omega
      have hub := (hz (t - 1) (Or.inl rfl) r.x (by omega) (by omega)
        (T.cell_mem hr (Int.le_refl _) (by omega) hcov)).1
      have hup := lab_upper hP I hr hcov hub
      obtain ⟨c'', e'', q'', hsl'', hS'', htop'', hj''⟩ := upper_slot_of hup
      have hcc : c'' = c := ustep_eq (Or.inl rfl)
        (by have := upperTop_ge P c'' e'' q'' hsl''.2.2.1; omega) hj'' (by omega) hj
      subst hcc
      have hex := I.exact r hr hcov hup (by rw [hS'', creator_up_uslot hsl'']; omega)
      rw [hS'', home_uslot hsl''] at hex
      have hk := (I.row.rank r hr hcov).kind
      have hwid : (r.w : Int) = slotWidth q'' := by
        have hs := (T.size r hr).1
        rw [← hk, hS''] at hs
        rw [hs]
        unfold slotStk slotWidth
        by_cases h7 : q'' = 7
        · rw [ite_eq_left h7, ite_eq_left h7]; rfl
        · rw [ite_eq_right h7, ite_eq_right h7]; rfl
      have hxa := xi_add P (Rb P c'') e' (nMinus P c'')
      have hxa' := xi_add P (Rb P c'') e'' (nMinus P c'')
      have hu := slot_unique (e := e'') (e' := e') hsl''.2.2.1 hs'.2.2.1
        (o := x - xi P (Rb P c'') (nMinus P c'')) (by omega) (by omega) (by omega) (by omega)
      obtain ⟨rfl, rfl⟩ := hu
      have hl := line_end T I hr hcov he
      rw [hS''] at hl
      exact n2 (by omega) hl
    · exact (n1 h).elim
    · exact Or.inr ⟨fun h' => by have := i1.mp h'; omega, fun h' => by have := i2.mp h'; omega⟩
  · exact Or.inr ⟨fun h => hin (hz _ (Or.inl rfl) x hx1 hx2 h).2,
      fun h => hin (hz _ (Or.inr rfl) x hx1 hx2 h).2⟩

namespace LineCtx

variable {P : Plan} {L : List PRect} {t : Int}

/-- A square that begins on `t` covers no separator of `t`. -/
theorem new_not_sep (C : LineCtx P L t) {r : PRect} (hr : r ∈ L) (hc : r.Covers t)
    (hn : ¬ r.Covers (t - 1)) {X : Int} (hX : Sep P L t X) (h1 : r.x ≤ X)
    (h2 : X < r.x + r.w) : False := by
  rcases hX with ⟨c, hcL, c1, c2, c3, c4⟩ | ⟨_, n2⟩
  · have := C.tiles.eq_of_cover hcL hr ⟨c3, c4⟩ c2 ⟨h1, h2⟩ hc
    subst this
    exact hn c1
  · exact n2 (C.tiles.cell_mem hr h1 h2 hc)

/-- A square that begins on `t` between two separators that bound an interval of its width
fills the interval. -/
theorem fill_block (C : LineCtx P L t) {r : PRect} (hr : r ∈ L) (hc : r.Covers t)
    (hn : ¬ r.Covers (t - 1)) {z w : Int} (hs1 : Sep P L t (z - 1)) (hs2 : Sep P L t (z + w))
    (hw : (r.w : Int) = w) (h1 : z - 1 ≤ r.x) (h2 : r.x < z + w) : r.x = z := by
  have hw1 := C.disj.wpos r hr
  have hne : r.x ≠ z - 1 := by
    intro h
    exact C.new_not_sep hr hc hn hs1 (by omega) (by omega)
  apply Classical.byContradiction
  intro hz
  exact C.new_not_sep hr hc hn hs2 (by omega) (by omega)

/-- **The stacks of an upper branch that is filled stand at their homes.** -/
theorem exact (C : LineCtx P L t) : ∀ r ∈ L, r.Covers t → IsUpper P t (labOf P L r) →
    t < fillEnd P (creator P (upBit (labOf P L r))) → r.x = home P (labOf P L r) := by
  intro r hr hc hu hfe
  have hP := C.valid
  have I := C.inv
  by_cases h1 : r.Covers (t - 1)
  · exact I.exact r hr h1 ⟨hu.1, (I.row.rank r hr h1).present, by have := hu.2.2; omega⟩
      (by omega)
  · obtain ⟨c, e, q, hsl, hS, htop, hj⟩ := upper_slot_of hu
    have hcr : creator P (upBit (labOf P L r)) = c := by rw [hS]; exact creator_up_uslot hsl
    rw [hcr] at hfe
    have hhome := home_uslot hsl
    rw [← hS] at hhome
    have hk := (C.rank r hr hc).kind
    have hwid : (r.w : Int) = slotWidth q := by
      have hs := (C.tiles.size r hr).1
      rw [← hk, hS] at hs
      rw [hs]
      unfold slotStk slotWidth
      by_cases h7 : q = 7
      · rw [ite_eq_left h7, ite_eq_left h7]; rfl
      · rw [ite_eq_right h7, ite_eq_right h7]; rfl
    rcases C.new_cases hr hc h1 with hf | ⟨r', hr', hc', he', hl'⟩
    · -- a new stack: its slot is a block
      have ht : upperTop P c e q = t := by rw [← (first_uslot hsl).2, ← hS]; exact hf
      have hb := slot_bounds q hsl.2.2.1
      have hxa := xi_add P (Rb P c) e (nMinus P c)
      obtain ⟨hc0, he, hq, h6⟩ := id hsl
      have hc2 := creAt_le P c
      have hw98 : slotWidth q = 2126 ∨ slotWidth q = 680 := hb.2.2.2.2.2.2.2
      have hbound : xi P (Rb P c + e) (nMinus P c) + slotOff q + slotWidth q ≤
          ubX P c + 15562 * creAt P c - 2126 := by
        unfold ubX
        by_cases h66 : q = 6
        · have := h6 h66; omega
        · have := hb.2.2.1 h66; omega
      have hs1 := ub_sep hP C.tiles I hsl ht
        (x := xi P (Rb P c + e) (nMinus P c) + slotOff q - 1)
        (by unfold ubX; omega) (by omega) (by omega)
        (fun e' he' => by have hxa' := xi_add P (Rb P c) e' (nMinus P c); omega)
      have hs2 := ub_sep hP C.tiles I hsl ht
        (x := xi P (Rb P c + e) (nMinus P c) + slotOff q + slotWidth q)
        (by unfold ubX; omega) (by omega) (by omega)
        (fun e' he' => by have hxa' := xi_add P (Rb P c) e' (nMinus P c); omega)
      have p2 := (C.pos hs2 hr hc).mpr (Or.inr ⟨hf, by rw [hhome]; omega⟩)
      have p1 : ¬ r.x < xi P (Rb P c + e) (nMinus P c) + slotOff q - 1 := by
        rw [C.pos hs1 hr hc]
        rintro (⟨hp, _⟩ | ⟨_, h⟩)
        · have := hp.2.1; omega
        · rw [hhome] at h; omega
      rw [hhome]
      exact C.fill_block hr hc h1 hs1 hs2 hwid (by omega) p2
    · -- a stack whose square ends on `t` begins its next square at its home
      have hp1 : Present P (labOf P L r) (t - 1) := by
        rw [← hl']; exact (I.row.rank r' hr' hc').present
      have hu1 : IsUpper P (t - 1) (labOf P L r) := ⟨hu.1, hp1, by rw [hcr]; omega⟩
      have hex := I.exact r' hr' hc' (by rw [hl']; exact hu1) (by rw [hl', hcr]; omega)
      rw [hl', hhome] at hex
      have hle := line_end C.tiles I hr' hc' he'
      rw [hl', hS] at hle
      obtain ⟨hc0, he, hq, h6⟩ := id hsl
      have hc2 := creAt_le P c
      have hb := slot_bounds q hq
      have hxa := xi_add P (Rb P c) e (nMinus P c)
      have hw98 : slotWidth q = 2126 ∨ slotWidth q = 680 := hb.2.2.2.2.2.2.2
      have hbound : xi P (Rb P c + e) (nMinus P c) + slotOff q + slotWidth q ≤
          ubX P c + 15562 * creAt P c - 2126 := by
        unfold ubX
        by_cases h66 : q = 6
        · have := h6 h66; omega
        · have := hb.2.2.1 h66; omega
      have htop1 : upperTop P c e q ≤ t - 1 := by
        rw [← (first_uslot hsl).2, ← hS]; exact hp1.2.1
      have h00 : upperTop P c 0 0 ≤ t - 1 := Int.le_trans (upperTop_ge P c e q hq) htop1
      have hu1' : IsUpper P (t - 1) (slotStk (Rb P c + e) q) := by rw [← hS]; exact hu1
      -- a slot whose top line is `t` is the slot of the same marker of a later stored bit
      have hnt : ∀ e' q', USlot P c e' q' → upperTop P c e' q' = t → e < e' ∧ q = q' := by
        intro e' q' hs' htp
        obtain ⟨e'', he'', hq7, hSeq⟩ := upper_no_line hP hs' htp hu1' hle
        obtain ⟨rfl, rfl⟩ := slotStk_b_inj hq hq7 hSeq
        exact ⟨he'', rfl⟩
      have hs1 : Sep P L t (xi P (Rb P c + e) (nMinus P c) + slotOff q - 1) :=
        ub_sep_fill hP C.tiles I hc0 h00 hfe (by unfold ubX; omega) (by omega)
          (fun e' q' hs' a b => ⟨fun htp => by
            have hxa' := xi_add P (Rb P c) e' (nMinus P c)
            obtain ⟨hee, rfl⟩ := hnt e' q' hs' htp
            omega, fun hb' hl2 => by
            have hxa' := xi_add P (Rb P c) e' (nMinus P c)
            have hadj := slot_adj_left (e := e) (e' := e') hq hs'.2.2.1 (by omega) (by omega)
            exact nbr_no_line hs' hsl hadj (by omega) (by omega) hfe hl2 hle⟩)
      have hs2 : Sep P L t (xi P (Rb P c + e) (nMinus P c) + slotOff q + slotWidth q) :=
        ub_sep_fill hP C.tiles I hc0 h00 hfe (by unfold ubX; omega) (by omega)
          (fun e' q' hs' a b => ⟨fun htp => by
            have hxa' := xi_add P (Rb P c) e' (nMinus P c)
            obtain ⟨hee, rfl⟩ := hnt e' q' hs' htp
            omega, fun hb' hl2 => by
            have hxa' := xi_add P (Rb P c) e' (nMinus P c)
            have hadj := slot_adj_right (e := e) (e' := e') hq hs'.2.2.1 (by omega) (by omega)
            exact nbr_no_line hsl hs' hadj (by omega) (by omega) hfe hle hl2⟩)
      have hpa : posAt P L (t - 1) (labOf P L r) = r'.x := by
        rw [← hl']; exact posAt_eq C.disj I.row hr' hc'
      have p2 := (C.pos hs2 hr hc).mpr (Or.inl ⟨hp1, by rw [hpa, hex]; omega⟩)
      have p1 : ¬ r.x < xi P (Rb P c + e) (nMinus P c) + slotOff q - 1 := by
        rw [C.pos hs1 hr hc]
        rintro (⟨_, h⟩ | ⟨h, _⟩)
        · rw [hpa, hex] at h; omega
        · have := hp1.2.1; omega
      rw [hhome]
      exact C.fill_block hr hc h1 hs1 hs2 hwid (by omega) p2

/-- **The invariant of the next row.** -/
theorem next (C : LineCtx P L t) (hS : SplitOK P L t) : Inv P L t where
  row := C.rowOK
  line := C.line
  loc := C.loc hS
  betw := C.betw
  exact := C.exact

end LineCtx

end Tiling.Sq3
