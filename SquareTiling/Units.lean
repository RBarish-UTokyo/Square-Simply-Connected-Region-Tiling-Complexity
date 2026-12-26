module

public import SquareTiling.Rows
import Lean.Elab.Tactic.Omega

/-!
# Signals pass the markers

Fix a labeling that follows the stacks, a signal of level `u` and allowance `s`, and a marker
`q` of a stored bit `j` on its route. In the first row in which both stand in the main part
the signal is to the left of the marker, and in the last such row it is to the right. The
signal passes the marker on the first row in which it stands to its right; there the order
changes, so the line is a common line of the two stacks, `(u + 27 e) * 2126 + 57402 j + dq q`
for an integer `e`, the number of extra units. The lemma on extra units says that
`0 ≤ e ≤ s` and that `e` does not decrease along the markers of the route.

The six lines `lam j q v` of one level `v` of a stored bit are spread over about `26` sides of
`B`, but over less than one unit, `27 * 2126` rows, which is the difference of the lines of
consecutive stored bits on one level; and two markers that are neighbors never end on a common
line.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The first row in which the signal `k` and the stacks of stored bit `j` all stand in the
main part. -/
def rowA (P : Plan) (k j : Nat) : Int := max (sigAt P k).entry (joinLine P (creator P j))

/-- The row after the last row in which the signal `k` and the stacks of stored bit `j` all
stand in the main part. -/
def rowZ (P : Plan) (k j : Nat) : Int := min (sigAt P k).exit (splitLine P (remover P j))

/-- The marker `q` of stored bit `j` lies on the route of the signal `k`. -/
def OnRoute (P : Plan) (k j q : Nat) : Prop :=
  k < nSigs P ∧ (sigAt P k).lo ≤ j ∧ j < (sigAt P k).hi ∧ q ≤ 5

/-- The line `λ_q^j(v)` of the marker `q` of stored bit `j` on level `v`. -/
def lam (j q : Nat) (v : Int) : Int := v * 2126 + 57402 * j + dq q

/-- The signal `k` passes the marker `q` of stored bit `j` on line `t`: `t` is the first row in
which both stand in the main part and the signal is to the right of the marker. -/
def Passes (P : Plan) (placed : List PRect) (lab : PRect → Stk) (k j q : Nat) (t : Int) : Prop :=
  rowA P k j < t ∧ t < rowZ P k j ∧ ¬ Left placed lab (.a k) (.b (7 * j + q)) t ∧
    ∀ y, rowA P k j ≤ y → y < t → Left placed lab (.a k) (.b (7 * j + q)) y

/-! ## The route of a signal -/

section

variable {P : Plan}

theorem route_hi_le (P : Plan) {k : Nat} (hk : k < nSigs P) :
    (sigAt P k).hi ≤ nBits P := by
  rcases sig_cases (sigAt_mem P hk) with ⟨k', hk', _, _, _, _, h5⟩ | ⟨i, hi, _, _, _, h5, _⟩
  · rw [h5]; exact Rb_mono P (by omega)
  · rw [h5]; exact Rb_mono P (by omega)

/-- The facts about a stored bit on the route of a signal: the signal enters above the split
line of its remover and leaves below the join line of its creator; the first stored bit of the
route is in the main part when the signal enters, and the last one in the row above its exit
line. -/
theorem route_facts (hP : Valid P) {k j : Nat} (hk : k < nSigs P) (h1 : (sigAt P k).lo ≤ j)
    (h2 : j < (sigAt P k).hi) :
    j < nBits P ∧ (sigAt P k).entry < splitLine P (remover P j) ∧
      joinLine P (creator P j) < (sigAt P k).exit ∧
      (j = (sigAt P k).lo → joinLine P (creator P j) ≤ (sigAt P k).entry) ∧
      (j + 1 = (sigAt P k).hi → (sigAt P k).exit ≤ splitLine P (remover P j)) := by
  have hj : j < nBits P := Nat.lt_of_lt_of_le h2 (route_hi_le P hk)
  have hs := sigAt_mem P hk
  obtain ⟨rc, rc1, rc2⟩ := creator_spec P hj
  obtain ⟨rr, rr1, rr2⟩ := remover_spec P hP hj
  refine ⟨hj, ?_⟩
  unfold Signal.entry Signal.exit splitLine joinLine
  rcases sig_cases hs with ⟨k', hk', a1, a2, a3, a4, a5⟩ | ⟨i, hi, a1, a2, a4, a5, _⟩
  · have hr : k' + 1 ≤ remover P j := by
      apply Nat.le_of_not_gt; intro h
      have := Lb_mono P (show remover P j + 1 ≤ k' + 1 by omega)
      omega
    have hc : creator P j ≤ k' := by
      apply Nat.le_of_not_gt; intro h
      have := Rb_mono P (show k' + 1 ≤ creator P j by omega)
      omega
    have b1 := base_mono P hr
    have b2 := base_mono P hc
    have l1 := Lb_mono P (show k' + 1 ≤ remover P j + 1 by omega)
    have r1 := Rb_mono P (show creator P j + 1 ≤ k' + 1 by omega)
    refine ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩
  · have hr : i ≤ remover P j := by
      apply Nat.le_of_not_gt; intro h
      have := Lb_mono P (show remover P j + 1 ≤ i by omega)
      omega
    have hc : creator P j ≤ i := by
      apply Nat.le_of_not_gt; intro h
      have := Rb_mono P (show i + 1 ≤ creator P j by omega)
      omega
    have b1 := base_mono P hr
    have b2 := base_mono P hc
    have l1 := Lb_mono P (show i ≤ remover P j + 1 by omega)
    have r1 := Rb_mono P (show creator P j + 1 ≤ i + 1 by omega)
    refine ⟨by omega, by omega, fun h => by omega, fun h => by omega⟩

end

/-! ## Common rows -/

section

variable {P : Plan} {placed : List PRect} {lab : PRect → Stk}

/-- A stored bit is created before it is removed. -/
theorem creator_lt_remover (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    creator P j < remover P j ∧ joinLine P (creator P j) < splitLine P (remover P j) := by
  obtain ⟨c1, c2, c3⟩ := creator_spec P hj
  obtain ⟨r1, r2, r3⟩ := remover_spec P hP hj
  have hlt : creator P j < remover P j := by
    apply Nat.lt_of_not_ge; intro h
    have := hP.fits (remover P j) r1
    have := Rb_mono P h
    omega
  refine ⟨hlt, ?_⟩
  have := base_lt P hlt
  have := Rb_mono P (show creator P j ≤ remover P j by omega)
  unfold joinLine splitLine
  omega

theorem rowA_le_iff (P : Plan) (k j : Nat) (y : Int) :
    rowA P k j ≤ y ↔ (sigAt P k).entry ≤ y ∧ joinLine P (creator P j) ≤ y := Int.max_le

theorem lt_rowZ_iff (P : Plan) (k j : Nat) (y : Int) :
    y < rowZ P k j ↔ y < (sigAt P k).exit ∧ y < splitLine P (remover P j) := Int.lt_min

theorem le_rowA (P : Plan) (k j : Nat) :
    (sigAt P k).entry ≤ rowA P k j ∧ joinLine P (creator P j) ≤ rowA P k j :=
  ⟨Int.le_max_left _ _, Int.le_max_right _ _⟩

theorem rowZ_le (P : Plan) (k j : Nat) :
    rowZ P k j ≤ (sigAt P k).exit ∧ rowZ P k j ≤ splitLine P (remover P j) :=
  ⟨Int.min_le_left _ _, Int.min_le_right _ _⟩

/-- The common rows of a signal and a stored bit on its route form a nonempty interval. -/
theorem rowA_lt_rowZ (hP : Valid P) {k j q : Nat} (hr : OnRoute P k j q) :
    rowA P k j < rowZ P k j := by
  obtain ⟨hk, hlo, hhi, _⟩ := hr
  obtain ⟨hj, h1, h2, -, -⟩ := route_facts hP hk hlo hhi
  have h3 := entry_lt_exit hP (sigAt_mem P hk)
  have h4 := (creator_lt_remover hP hj).2
  apply (lt_rowZ_iff P k j _).mpr
  rcases Int.le_total (sigAt P k).entry (joinLine P (creator P j)) with h | h
  · rw [rowA, Int.max_eq_right h]; exact ⟨h2, h4⟩
  · rw [rowA, Int.max_eq_left h]; exact ⟨h3, h1⟩

/-- In a common row the signal and the marker are present and stand in the main part. -/
theorem common_row (hP : Valid P) {k j q : Nat} (hr : OnRoute P k j q) {y : Int}
    (h1 : rowA P k j ≤ y) (h2 : y < rowZ P k j) :
    Present P (.a k) y ∧ IsMain P y (.a k) ∧ Present P (.b (7 * j + q)) y ∧
      IsMain P y (.b (7 * j + q)) := by
  obtain ⟨hk, hlo, hhi, hq⟩ := hr
  obtain ⟨hj, -, -, -, -⟩ := route_facts hP hk hlo hhi
  obtain ⟨a1, a2⟩ := (rowA_le_iff P k j y).mp h1
  obtain ⟨b1, b2⟩ := (lt_rowZ_iff P k j y).mp h2
  have hm : IsMain P y (.b (7 * j + q)) := (isMain_marker_iff P hP hj hq y).mpr ⟨a2, b2⟩
  exact ⟨(present_signal_iff P hk y).mpr ⟨a1, b1⟩, (isMain_signal_iff P hk y).mpr ⟨a1, b1⟩,
    present_marker P hP hj hq hm, hm⟩

theorem rect_present (F : Follows P placed lab) {S : Stk} {y : Int} (h : Present P S y) :
    rectOf placed lab S y ∈ placed ∧ (rectOf placed lab S y).Covers y ∧
      lab (rectOf placed lab S y) = S :=
  rectOf_spec (F.ex S y h)

/-- **In the first common row the signal stands to the left of the marker.** -/
theorem left_at_first (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q : Nat} (hr : OnRoute P k j q) :
    Left placed lab (.a k) (.b (7 * j + q)) (rowA P k j) := by
  have hAZ := rowA_lt_rowZ hP hr
  obtain ⟨pa, ma, pb, mb⟩ := common_row hP hr (Int.le_refl _) hAZ
  have hr' := hr
  obtain ⟨hk, hlo, hhi, hq⟩ := hr
  obtain ⟨hj, hE, hX, -, -⟩ := route_facts hP hk hlo hhi
  have hne : (Stk.a k) ≠ (Stk.b (7 * j + q)) := by intro h; cases h
  rcases Int.lt_or_le (sigAt P k).entry (joinLine P (creator P j)) with hc | hc
  · -- the stored bit joins the main part below the entry line of the signal
    have hA : rowA P k j = joinLine P (creator P j) := by rw [rowA, Int.max_eq_right (Int.le_of_lt hc)]
    rw [hA] at pa ma pb mb ⊢
    have hfB := first_marker_lt P hj hq
    have hlB := split_lt_last_marker P hP hj hq
    have hUV := (creator_lt_remover hP hj).2
    have hEX := entry_lt_exit hP (sigAt_mem P hk)
    generalize hU : joinLine P (creator P j) = U at *
    have pa1 : Present P (.a k) (U - 1) := (present_signal_iff P hk _).mpr ⟨by omega, by omega⟩
    have ma1 : IsMain P (U - 1) (.a k) := (isMain_signal_iff P hk _).mpr ⟨by omega, by omega⟩
    have pb1 : Present P (.b (7 * j + q)) (U - 1) := ⟨pb.1, by omega, by omega⟩
    have ub : IsUpper P (U - 1) (.b (7 * j + q)) := by
      refine ⟨by simp [Stk.kind], pb1, ?_⟩
      have : upBit (.b (7 * j + q)) = j := by
        simp only [upBit]; rw [(marker_div j q hq).1, (marker_div j q hq).2, ite_eq_right (by omega)]
        rfl
      rw [this, hU]; omega
    obtain ⟨a1, a2, a3⟩ := rect_present F pa1
    obtain ⟨b1, b2, b3⟩ := rect_present F pb1
    have h1 := F.upper _ b1 _ b2 (by rw [b3]; exact ub)
    have h2 := (F.main _ a1 _ a2 (by rw [a3]; exact ma1)).2
    have hw := T.width_pos a1
    have hleft : Left placed lab (.a k) (.b (7 * j + q)) (U - 1) := by
      unfold Left pos; omega
    apply Classical.byContradiction
    intro hn
    have hs := swap_ends T F (F.ex _ _ pa1) (F.ex _ _ pa) (F.ex _ _ pb1) (F.ex _ _ pb) hleft hn
    have := line_of_ends T F (F.ex _ _ pb1) hs.2
    have h' := marker_not_join P hj hq
    rw [hU] at h'
    exact h' this
  · -- the signal enters in a row in which the stored bit is in the main part
    have hA : rowA P k j = (sigAt P k).entry := by rw [rowA, Int.max_eq_left hc]
    rw [hA] at pa ma pb mb ⊢
    obtain ⟨a1, a2, a3⟩ := rect_present F pa
    obtain ⟨b1, b2, b3⟩ := rect_present F pb
    have hy : (rectOf placed lab (.a k) (sigAt P k).entry).y = (sigAt P k).entry := by
      have h1 := (F.line _ a1).1.2.1
      rw [a3] at h1
      unfold PRect.Covers at a2
      simp only [first] at h1
      omega
    have hx := F.entryLeft _ a1 k a3 (by rw [hy]; rfl)
    rw [hy] at hx
    have hm := (F.main _ b1 _ b2 (by rw [b3]; exact mb)).1
    have hpne := pos_ne T (F.ex _ _ pa) (F.ex _ _ pb) hne
    unfold Left pos
    unfold pos at hpne
    omega

/-- **In the last common row the signal stands to the right of the marker.** -/
theorem right_at_last (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q : Nat} (hr : OnRoute P k j q) :
    ¬ Left placed lab (.a k) (.b (7 * j + q)) (rowZ P k j - 1) := by
  have hAZ := rowA_lt_rowZ hP hr
  obtain ⟨pa, ma, pb, mb⟩ := common_row hP hr (y := rowZ P k j - 1) (by omega) (by omega)
  obtain ⟨hk, hlo, hhi, hq⟩ := hr
  obtain ⟨hj, hE, hX, -, -⟩ := route_facts hP hk hlo hhi
  have hne : (Stk.a k) ≠ (Stk.b (7 * j + q)) := by intro h; cases h
  rcases Int.lt_or_le (splitLine P (remover P j)) (sigAt P k).exit with hc | hc
  · -- the stored bit leaves the main part above the exit line of the signal
    have hZ : rowZ P k j = splitLine P (remover P j) := by rw [rowZ, Int.min_eq_right (Int.le_of_lt hc)]
    rw [hZ] at pa ma pb mb ⊢
    have hfB := first_marker_lt P hj hq
    have hlB := split_lt_last_marker P hP hj hq
    have hEX := entry_lt_exit hP (sigAt_mem P hk)
    have hUV := (creator_lt_remover hP hj).2
    generalize hV : splitLine P (remover P j) = V at *
    have pa1 : Present P (.a k) V := (present_signal_iff P hk _).mpr ⟨by omega, by omega⟩
    have ma1 : IsMain P V (.a k) := (isMain_signal_iff P hk _).mpr ⟨by omega, by omega⟩
    have pb1 : Present P (.b (7 * j + q)) V := ⟨pb.1, by omega, by omega⟩
    have lb : IsLower P V (.b (7 * j + q)) := by
      refine ⟨by simp [Stk.kind], pb1, ?_⟩
      have : lowBit (.b (7 * j + q)) = j := by
        simp only [lowBit]; rw [(marker_div j q hq).1]
      rw [this, hV]; omega
    obtain ⟨a1, a2, a3⟩ := rect_present F pa1
    obtain ⟨b1, b2, b3⟩ := rect_present F pb1
    have h1 := F.lower _ b1 _ b2 (by rw [b3]; exact lb)
    have h2 := (F.main _ a1 _ a2 (by rw [a3]; exact ma1)).1
    have hnl : ¬ Left placed lab (.a k) (.b (7 * j + q)) V := by
      unfold Left pos; omega
    intro hl
    have hs := swap_ends T F (F.ex _ _ pa) (F.ex _ _ pa1) (F.ex _ _ pb) (F.ex _ _ pb1) hl hnl
    have := line_of_ends T F (F.ex _ _ pb) hs.2
    have h' := marker_not_split P hP hj hq
    rw [hV] at h'
    exact h' this
  · -- the signal leaves in a row in which the stored bit is still in the main part
    have hZ : rowZ P k j = (sigAt P k).exit := by rw [rowZ, Int.min_eq_left hc]
    rw [hZ] at pa ma pb mb ⊢
    obtain ⟨a1, a2, a3⟩ := rect_present F pa
    obtain ⟨b1, b2, b3⟩ := rect_present F pb
    have hy : (rectOf placed lab (.a k) ((sigAt P k).exit - 1)).y +
        (rectOf placed lab (.a k) ((sigAt P k).exit - 1)).h = (sigAt P k).exit := by
      have h1 := (F.line _ a1).2
      rw [a3] at h1
      unfold PRect.Covers at a2
      simp only [last] at h1
      omega
    have hx := F.exitRight _ a1 k a3 (by rw [hy]; rfl)
    rw [hy] at hx
    have hm := (F.main _ b1 _ b2 (by rw [b3]; exact mb)).2
    have hw := T.width_pos b1
    have hw' := (T.size _ a1).1
    rw [F.kind _ a1, a3] at hw'
    simp only [Stk.kind, Kd.width] at hw'
    have hw'' := (T.size _ b1).1
    rw [F.kind _ b1, b3] at hw''
    simp only [Stk.kind, Kd.width] at hw''
    unfold Left pos
    omega

/-- A change of order between the signal and the marker happens on a common line. -/
theorem change_is_common (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q : Nat} (hr : OnRoute P k j q) {y : Int} (h0 : rowA P k j ≤ y - 1)
    (h1 : y < rowZ P k j) (hl : Left placed lab (.a k) (.b (7 * j + q)) (y - 1))
    (hn : ¬ Left placed lab (.a k) (.b (7 * j + q)) y) :
    ∃ e : Int, y = lam j q ((sigAt P k).level + 27 * e) := by
  obtain ⟨pa, _, pb, _⟩ := common_row hP hr (y := y - 1) h0 (by omega)
  obtain ⟨pa', _, pb', _⟩ := common_row hP hr (y := y) (by omega) h1
  have hs := swap_ends T F (F.ex _ _ pa) (F.ex _ _ pa') (F.ex _ _ pb) (F.ex _ _ pb') hl hn
  have ha := line_of_ends T F (F.ex _ _ pa) hs.1
  have hb := line_of_ends T F (F.ex _ _ pb) hs.2
  rw [phase_marker P hr.2.2.2] at hb
  simp only [phase, Stk.kind, Kd.height] at ha hb
  -- `y = 20 level + 27 m = 2126 w + 57402 j + dq q` and `dq q = 27 d`
  obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero ha
  obtain ⟨w, hw⟩ := Int.dvd_of_emod_eq_zero hb
  obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero (dq_mod_a q)
  refine ⟨4 * (78 * w + 2126 * j + d - m) + 3 * w - 3 * ((sigAt P k).level : Int), ?_⟩
  unfold lam
  generalize dq q = D at *
  generalize ((sigAt P k).level : Int) = u at *
  clear hs pa pb pa' pb' hl hn h0 h1
  omega

/-- The signal passes the marker. -/
theorem pass_exists (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q : Nat} (hr : OnRoute P k j q) : ∃ t, Passes P placed lab k j q t := by
  have hAZ := rowA_lt_rowZ hP hr
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_least (fun y => ¬ Left placed lab (.a k) (.b (7 * j + q)) y)
    (rowA P k j) (rowZ P k j - 1 - rowA P k j).toNat (rowZ P k j - 1) (by omega) (by omega)
    (right_at_last hP T F hr)
  have hne : t ≠ rowA P k j := by
    intro h; rw [h] at t3; exact t3 (left_at_first hP T F hr)
  refine ⟨t, by omega, by omega, t3, fun y hy1 hy2 => ?_⟩
  have := t4 y hy1 hy2
  exact Classical.byContradiction this

theorem passes_unique {k j q : Nat} {t t' : Int} (h : Passes P placed lab k j q t)
    (h' : Passes P placed lab k j q t') : t = t' := by
  rcases Int.lt_trichotomy t t' with hl | he | hg
  · exact absurd (h'.2.2.2 t (by have := h.1; omega) hl) h.2.2.1
  · exact he
  · exact absurd (h.2.2.2 t' (by have := h'.1; omega) hg) h'.2.2.1

/-- The line on which a signal passes a marker is a common line of the two stacks. -/
theorem passes_line (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q : Nat} (hr : OnRoute P k j q) {t : Int} (h : Passes P placed lab k j q t) :
    ∃ e : Int, t = lam j q ((sigAt P k).level + 27 * e) :=
  change_is_common hP T F hr (by have := h.1; omega) h.2.1
    (h.2.2.2 (t - 1) (by have := h.1; omega) (by omega)) h.2.2.1

/-! ## Extra units -/

/-- The line on which the signal `k` passes the marker `q` of stored bit `j`. -/
noncomputable def passT (P : Plan) (placed : List PRect) (lab : PRect → Stk) (k j q : Nat) :
    Int :=
  open Classical in
  if h : ∃ t, Passes P placed lab k j q t then Classical.choose h else 0

/-- The number of extra units with which the signal `k` passes the marker `q` of stored bit
`j`: the signal passes it on the line `lam j q (u + 27 e)`, where `u` is its level. -/
noncomputable def units (P : Plan) (placed : List PRect) (lab : PRect → Stk) (k j q : Nat) :
    Int :=
  ((passT P placed lab k j q - 57402 * j - dq q) / 2126 - (sigAt P k).level) / 27

theorem passT_spec (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q : Nat} (hr : OnRoute P k j q) : Passes P placed lab k j q (passT P placed lab k j q) := by
  have h := pass_exists hP T F hr
  unfold passT
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

theorem passT_eq (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q : Nat} (hr : OnRoute P k j q) :
    passT P placed lab k j q = lam j q ((sigAt P k).level + 27 * units P placed lab k j q) := by
  obtain ⟨e, he⟩ := passes_line hP T F hr (passT_spec hP T F hr)
  unfold units
  rw [he]
  unfold lam
  omega

/-- The lines of consecutive markers on one level are at most `18387` rows apart, and their
distance is not a multiple of the side of `B`: consecutive markers never end on a common
line. -/
theorem dq_next {j q j' q' : Nat} (hq : q ≤ 5) (hq' : q' ≤ 5) (hm : 6 * j + q + 1 = 6 * j' + q') :
    0 < 57402 * (j' : Int) + dq q' - (57402 * j + dq q) ∧
      57402 * (j' : Int) + dq q' - (57402 * j + dq q) ≤ 18387 ∧
      ∀ w : Int, 57402 * (j' : Int) + dq q' - (57402 * j + dq q) ≠ 2126 * w := by
  have : (q < 5 ∧ j' = j ∧ q' = q + 1) ∨ (q = 5 ∧ j' = j + 1 ∧ q' = 0) := by omega
  rcases this with ⟨h1, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp only [dq] <;>
      refine ⟨by omega, by omega, fun w => by omega⟩
  · simp only [dq]
    refine ⟨by omega, by omega, fun w => by omega⟩

theorem creator_mono (P : Plan) {j j' : Nat} (hj' : j' < nBits P) (h : j ≤ j') :
    creator P j ≤ creator P j' := by
  have hj : j < nBits P := by omega
  obtain ⟨_, a2, _⟩ := creator_spec P hj
  obtain ⟨_, _, b3⟩ := creator_spec P hj'
  apply Nat.le_of_not_gt
  intro hgt
  have := Rb_mono P (show creator P j' + 1 ≤ creator P j by omega)
  omega

theorem remover_mono (P : Plan) (hP : Valid P) {j j' : Nat} (hj' : j' < nBits P) (h : j ≤ j') :
    remover P j ≤ remover P j' := by
  have hj : j < nBits P := by omega
  obtain ⟨_, a2, _⟩ := remover_spec P hP hj
  obtain ⟨_, _, b3⟩ := remover_spec P hP hj'
  apply Nat.le_of_not_gt
  intro hgt
  have := Lb_mono P (show remover P j' + 1 ≤ remover P j by omega)
  omega

/-- **The signal passes consecutive markers of its route one after the other.** -/
theorem passT_lt_succ (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q j' q' : Nat} (hr : OnRoute P k j q) (hr' : OnRoute P k j' q')
    (hm : 6 * j + q + 1 = 6 * j' + q') :
    passT P placed lab k j q < passT P placed lab k j' q' := by
  have h := passT_spec hP T F hr
  have h' := passT_spec hP T F hr'
  generalize passT P placed lab k j q = t at h
  generalize passT P placed lab k j' q' = t' at h'
  have hq := hr.2.2.2
  have hq' := hr'.2.2.2
  have hj' : j' < nBits P := (route_facts hP hr'.1 hr'.2.1 hr'.2.2.1).1
  have hjj : j ≤ j' := by omega
  have hc := joinLine_le P (creator_mono P hj' hjj)
  rcases Int.lt_or_le t' (splitLine P (remover P j)) with hv | hv
  · -- the row `t'` is a common row of the signal and the stored bit `j`
    have hA' := (rowA_le_iff P k j' t').mp (Int.le_of_lt h'.1)
    have hZ' := (lt_rowZ_iff P k j' t').mp h'.2.1
    have hA : rowA P k j ≤ t' := (rowA_le_iff P k j t').mpr ⟨hA'.1, by omega⟩
    have hZ : t' < rowZ P k j := (lt_rowZ_iff P k j t').mpr ⟨hZ'.1, hv⟩
    obtain ⟨pa, -, pb, -⟩ := common_row hP hr hA hZ
    obtain ⟨-, -, pb', -⟩ := common_row hP hr' (Int.le_of_lt h'.1) h'.2.1
    obtain ⟨b1, b2, b3⟩ := rect_present F pb
    obtain ⟨c1, c2, c3⟩ := rect_present F pb'
    have hord := F.order _ b1 _ c1 t' b2 c2 (by rw [b3, c3]; simp only [StkLt]; omega)
    have hne := pos_ne T (F.ex _ _ pa) (F.ex _ _ pb') (by intro e; cases e)
    have hnl := h'.2.2.1
    have hnot : ¬ Left placed lab (.a k) (.b (7 * j + q)) t' := by
      unfold Left pos at *; omega
    have hle : t ≤ t' := by
      rcases Int.lt_or_le t' t with hlt | hlt
      · exact absurd (h.2.2.2 t' hA hlt) hnot
      · exact hlt
    rcases Int.lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      subst heq
      obtain ⟨pa0, -, pb0, -⟩ := common_row hP hr (y := t - 1) (by have := h.1; omega)
        (by have := h.2.1; omega)
      obtain ⟨pa1, -, pb1, -⟩ := common_row hP hr (y := t) (by have := h.1; omega) h.2.1
      obtain ⟨pa0', -, pb0', -⟩ := common_row hP hr' (y := t - 1) (by have := h'.1; omega)
        (by have := h'.2.1; omega)
      have s1 := swap_ends T F (F.ex _ _ pa0) (F.ex _ _ pa1) (F.ex _ _ pb0) (F.ex _ _ pb1)
        (h.2.2.2 (t - 1) (by have := h.1; omega) (by omega)) h.2.2.1
      have s2 := swap_ends T F (F.ex _ _ pa0') (F.ex _ _ pa1) (F.ex _ _ pb0') (F.ex _ _ pb')
        (h'.2.2.2 (t - 1) (by have := h'.1; omega) (by omega)) h'.2.2.1
      have e1 := line_of_ends T F (F.ex _ _ pb0) s1.2
      have e2 := line_of_ends T F (F.ex _ _ pb0') s2.2
      rw [phase_marker P hq] at e1
      rw [phase_marker P hq'] at e2
      simp only [Stk.kind, Kd.height] at e1 e2
      obtain ⟨w1, hw1⟩ := Int.dvd_of_emod_eq_zero e1
      obtain ⟨w2, hw2⟩ := Int.dvd_of_emod_eq_zero e2
      have := (dq_next hq hq' hm).2.2 (w1 - w2)
      omega
  · -- the stored bit `j` has left the main part
    have := h.2.1
    have := (rowZ_le P k j).2
    omega

theorem units_le_succ (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q j' q' : Nat} (hr : OnRoute P k j q) (hr' : OnRoute P k j' q')
    (hm : 6 * j + q + 1 = 6 * j' + q') :
    units P placed lab k j q ≤ units P placed lab k j' q' := by
  have h := passT_lt_succ hP T F hr hr' hm
  rw [passT_eq hP T F hr, passT_eq hP T F hr'] at h
  have := (dq_next hr.2.2.2 hr'.2.2.2 hm).2.1
  unfold lam at h
  omega

/-- **Extra units do not decrease along the markers of the route**, numbered `6 j + q`. -/
theorem units_mono (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k : Nat} (hk : k < nSigs P) {m : Nat} (hm : 6 * (sigAt P k).lo ≤ m) :
    ∀ m', m ≤ m' → m' < 6 * (sigAt P k).hi →
      units P placed lab k (m / 6) (m % 6) ≤ units P placed lab k (m' / 6) (m' % 6) := by
  intro m' h1 h2
  induction m' with
  | zero =>
    have : m = 0 := by omega
    subst this; exact Int.le_refl _
  | succ m' ih =>
    rcases Nat.eq_or_lt_of_le h1 with e | hlt
    · rw [e]; exact Int.le_refl _
    · have a := ih (by omega) (by omega)
      have b := units_le_succ hP T F (k := k) (j := m' / 6) (q := m' % 6) (j' := (m' + 1) / 6)
        (q' := (m' + 1) % 6) ⟨hk, by omega, by omega, by omega⟩ ⟨hk, by omega, by omega, by omega⟩
        (by omega)
      exact Int.le_trans a b

/-- **The lemma on extra units**: every marker of the route is passed with at least `0` and
at most the allowance of extra units. -/
theorem units_bounds (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)
    {k j q : Nat} (hr : OnRoute P k j q) :
    0 ≤ units P placed lab k j q ∧ units P placed lab k j q ≤ (sigAt P k).allow := by
  obtain ⟨hk, hlo, hhi, hq⟩ := hr
  have hfirst : OnRoute P k (sigAt P k).lo 0 := ⟨hk, Nat.le_refl _, by omega, by omega⟩
  have hlast : OnRoute P k ((sigAt P k).hi - 1) 5 := ⟨hk, by omega, by omega, by omega⟩
  have m1 := units_mono hP T F hk (m := 6 * (sigAt P k).lo) (Nat.le_refl _) (6 * j + q)
    (by omega) (by omega)
  have m2 := units_mono hP T F hk (m := 6 * j + q) (by omega) (6 * ((sigAt P k).hi - 1) + 5)
    (by omega) (by omega)
  have d1 : (6 * (sigAt P k).lo) / 6 = (sigAt P k).lo ∧ (6 * (sigAt P k).lo) % 6 = 0 := by omega
  have d2 : (6 * j + q) / 6 = j ∧ (6 * j + q) % 6 = q := by omega
  have d3 : (6 * ((sigAt P k).hi - 1) + 5) / 6 = (sigAt P k).hi - 1 ∧
      (6 * ((sigAt P k).hi - 1) + 5) % 6 = 5 := by omega
  rw [d1.1, d1.2, d2.1, d2.2] at m1
  rw [d2.1, d2.2, d3.1, d3.2] at m2
  -- the first marker
  have p1 := passT_spec hP T F hfirst
  have e1 := passT_eq hP T F hfirst
  have a1 := (le_rowA P k (sigAt P k).lo).1
  -- the last marker
  have p2 := passT_spec hP T F hlast
  have e2 := passT_eq hP T F hlast
  have a2 := (rowZ_le P k ((sigAt P k).hi - 1)).1
  have hp1 := p1.1
  have hp2 := p2.2.1
  rw [e1] at hp1
  rw [e2] at hp2
  unfold lam at hp1 hp2
  unfold Signal.entry at a1
  unfold Signal.exit at a2
  simp only [dq] at hp1 hp2
  have hh : 1 ≤ (sigAt P k).hi := by omega
  constructor
  · have : 0 ≤ units P placed lab k (sigAt P k).lo 0 := by omega
    omega
  · have hc : (((sigAt P k).hi - 1 : Nat) : Int) = ((sigAt P k).hi : Int) - 1 := by omega
    rw [hc] at hp2
    have : units P placed lab k ((sigAt P k).hi - 1) 5 ≤ (sigAt P k).allow := by omega
    omega

end

end Tiling.Sq3
