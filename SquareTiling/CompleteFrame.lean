module

public import SquareTiling.CompleteRoute
import Lean.Elab.Tactic.Omega

/-!
# The frame of a row of the main part

In a row `y` of the main part, the stored bits `L = Lrow P y, …, R - 1` (with `R = Rrow P y`)
stand side by side. Their places `8 L, …, 8 R - 2` form the frame of the row: place `8 j + r` is
occupied by the stack `stackAt r g`, where `g` is the gap of the storage stack of bit `j` in the
row. The bridge after the last bit is not part of the frame.

A signal that is present in the row (it has entered and not left) has the place
`nx = 8 lo + progress` next on its route. This place lies between `8 L` and `8 R - 1`. It is
`8 R - 1` if the signal has passed its whole route, which then ends with bit `R - 1`; the only
other case is a signal whose route goes on, in a row at most `34` rows above the join line of
bit `R`: such a signal has passed the marker `5` of bit `R - 1` and waits for the bridge after
this bit at the right end of the main interval (`nx_bounds`). In such a row the signals that
count as having passed this bridge are the signals that have left (`Ncnt_end`).

For a place of the frame, the signal has passed the stack of the frame exactly if the place
comes before `nx` (`passed_iff`): where the gap of the storage stack in the row differs from
the gap while the signal passes the bit, the signal has passed all stacks of the bit or none.
Hence the number of signals that have passed the stack of a place is the number of signals that
have left plus the number of present signals whose next place comes later (`Ncnt_eq`).
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-- The signal is present in row `y`: it has entered and not left. -/
def Present (s : Signal) (y : Int) : Prop := s.entry ≤ y ∧ y < s.exit

instance (s : Signal) (y : Int) : Decidable (Present s y) := by
  unfold Present; infer_instance

/-- The stack at place `Φ` of the frame of row `y`. -/
def fs (P : Plan) (val : Nat → Bool) (Φ : Nat) (y : Int) : Nat :=
  stackAt (Φ % 8) (gapAt P val (Φ / 8) y)

/-- The place that a signal passes next in row `y`. -/
def nx (P : Plan) (val : Nat → Bool) (s : Signal) (y : Int) : Nat := 8 * s.lo + progress P val s y

/-- The main part has the row `y`. -/
def MainRow (P : Plan) (y : Int) : Prop := joinLine P 0 ≤ y ∧ y < splitLine P (P.length - 1)

/-! ## Signals and the stored bits of a row -/

theorem Rb_crt_Rb (P : Plan) {c : Nat} (hc : Rb P c < nbits P) : Rb P (crt P (Rb P c)) = Rb P c := by
  obtain ⟨c1, c2, c3⟩ := crt_spec P hc
  have : c ≤ crt P (Rb P c) := by
    apply Nat.le_of_not_gt
    intro hgt
    have := Rb_mono P (show crt P (Rb P c) + 1 ≤ c by omega)
    omega
  have := Rb_mono P this
  omega

/-- A signal leaves more than `34` rows before the first bit after its route joins the main
part. -/
theorem exit_lt_join_hi {P : Plan} {s : Signal} (hs : s ∈ signals P) (hhi : s.hi < nbits P) :
    s.exit + 34 < joinLine P (crt P s.hi) := by
  obtain ⟨c1, c2, c3⟩ := crt_spec P hhi
  rcases sig_cases hs with ⟨k, hk, _, a2, a3, _, a5⟩ | ⟨i, hi, _, a2, _, a5, _⟩
  · have hck : k + 1 ≤ crt P s.hi := by
      apply Nat.le_of_not_gt
      intro hgt
      have := Rb_mono P (show crt P s.hi + 1 ≤ k + 1 by omega)
      omega
    have hb := base_mono P hck
    have hR := Rb_crt_Rb P (show Rb P (k + 1) < nbits P by omega)
    rw [← a5] at hR
    unfold Signal.exit joinLine
    rw [hR, a3]
    omega
  · have hci : i + 1 ≤ crt P s.hi := by
      apply Nat.le_of_not_gt
      intro hgt
      have := Rb_mono P (show crt P s.hi + 1 ≤ i + 1 by omega)
      omega
    have hb := base_lt P (show i < crt P s.hi by omega)
    have hR := Rb_crt_Rb P (show Rb P (i + 1) < nbits P by omega)
    rw [← a5] at hR
    unfold Signal.exit joinLine
    rw [hR]
    omega

theorem joinLine_crt_le {P : Plan} {y : Int} {j : Nat} (hj : j < Rrow P y) (hjn : j < nbits P) :
    joinLine P (crt P j) ≤ y := by
  obtain ⟨c1, c2, c3⟩ := crt_spec P hjn
  rw [Rrow_eq_joinCount] at hj
  have : crt P j < joinCount P y := by
    apply Nat.lt_of_not_ge
    intro hge
    have := Rb_mono P (show joinCount P y ≤ crt P j by omega)
    omega
  exact (lt_joinCount_iff P y c1).mp this

theorem lt_joinLine_crt {P : Plan} {y : Int} {j : Nat} (hj : Rrow P y ≤ j) (hjn : j < nbits P) :
    y < joinLine P (crt P j) := by
  obtain ⟨c1, c2, c3⟩ := crt_spec P hjn
  rw [Rrow_eq_joinCount] at hj
  have : joinCount P y ≤ crt P j := by
    apply Nat.le_of_not_gt
    intro hgt
    have := Rb_mono P (show crt P j + 1 ≤ joinCount P y by omega)
    omega
  apply Int.lt_of_not_ge
  intro hle
  have := (lt_joinCount_iff P y c1).mpr hle
  omega

theorem splitLine_rmv_le {P : Plan} (hP : Valid P) {y : Int} {j : Nat} (hj : j < Lrow P y) :
    splitLine P (rmv P j) ≤ y := by
  have hjn : j < nbits P := by
    have := Lrow_le P hP y
    rw [Lrow_eq_splitCount] at hj
    have h1 := Lb_le_Rb hP (splitCount_le P y)
    have h2 := Rb_mono P (splitCount_le P y)
    unfold nbits; omega
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP hjn
  rw [Lrow_eq_splitCount] at hj
  have : rmv P j < splitCount P y := by
    apply Nat.lt_of_not_ge
    intro hge
    have := Lb_mono P (show splitCount P y ≤ rmv P j by omega)
    omega
  exact (lt_splitCount_iff P y r1).mp this

theorem lt_splitLine_rmv {P : Plan} (hP : Valid P) {y : Int} {j : Nat} (hj : Lrow P y ≤ j)
    (hjn : j < nbits P) : y < splitLine P (rmv P j) := by
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP hjn
  rw [Lrow_eq_splitCount] at hj
  have : splitCount P y ≤ rmv P j := by
    apply Nat.le_of_not_gt
    intro hgt
    have := Lb_mono P (show rmv P j + 1 ≤ splitCount P y by omega)
    omega
  apply Int.lt_of_not_ge
  intro hle
  have := (lt_splitCount_iff P y r1).mpr hle
  omega

theorem Rrow_lt_nbits_or {P : Plan} (y : Int) : Rrow P y ≤ nbits P := by
  rw [Rrow_eq_joinCount]
  exact Rb_mono P (joinCount_le P y)

/-- The route of a present signal contains the stored bits of the row. -/
theorem present_route {P : Plan} (_hP : Valid P) {s : Signal} (hs : s ∈ signals P) {y : Int}
    (hpr : Present s y) : s.lo ≤ Lrow P y ∧ Rrow P y ≤ s.hi := by
  obtain ⟨h1, h2⟩ := hpr
  have a := Lrow_entry hs (show s.entry - 1 ≤ s.entry by omega) (Int.le_refl _)
  have b := Rrow_exit hs (show s.exit - 1 ≤ s.exit by omega) (Int.le_refl _)
  have c := Lrow_mono P h1
  have d := Rrow_mono P (show y ≤ s.exit by omega)
  omega

/-! ## The next place of a present signal -/

theorem nx_bounds {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {y : Int} (hy : MainRow P y) (hpr : Present s y) :
    8 * Lrow P y ≤ nx P val s y ∧ nx P val s y ≤ 8 * Rrow P y - 1 ∧
      (nx P val s y = 8 * Rrow P y - 1 → s.hi = Rrow P y ∨
        (Rrow P y < nbits P ∧ joinLine P (crt P (Rrow P y)) ≤ y + 34)) := by
  obtain ⟨hl, hr⟩ := present_route hP hs hpr
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  have hpl := progress_le P val s y
  have hhin : s.hi ≤ nbits P := by
    rcases sig_cases hs with ⟨k, hk, _, _, _, _, a5⟩ | ⟨i, hi, _, _, _, a5, _⟩
    · rw [a5]; exact Rb_mono P (by omega)
    · rw [a5]; exact Rb_mono P (by omega)
  -- all places of the bits before `L` have been passed
  have hlow : 8 * Lrow P y ≤ nx P val s y := by
    unfold nx
    rcases Nat.eq_or_lt_of_le hl with he | hlt
    · rw [he]; omega
    · have hj : (8 * Lrow P y - 1) / 8 < Lrow P y := by omega
      have hpl1 : PLat P val s (8 * Lrow P y - 1) ≤ y := by
        unfold PLat
        have := PL_lt_split hP hv hs (j := (8 * Lrow P y - 1) / 8) (by omega) (by omega)
          (q := routeStack P val s (8 * Lrow P y - 1)) (stackAt_lt _ _ (by omega))
        have := splitLine_rmv_le hP hj
        omega
      have := (progress_iff hP hv hs y (Φ := 8 * Lrow P y - 1) (by omega) (by omega)).mp hpl1
      omega
  -- if the route goes on after `R - 1`, the bridge after bit `R - 1` is not passed yet, and
  -- the marker `5` of bit `R - 1` is passed at most `34` rows above the join line of bit `R`
  have hup : s.hi ≠ Rrow P y → nx P val s y ≤ 8 * Rrow P y - 1 ∧
      (nx P val s y = 8 * Rrow P y - 1 → joinLine P (crt P (Rrow P y)) ≤ y + 34) := by
    intro hne
    have hRlt : Rrow P y < s.hi := by omega
    have hRn : Rrow P y < nbits P := by omega
    have hlev := (level_ge_bC hP hs (j := Rrow P y) (by omega) hRlt).1
    obtain ⟨c1, c2, c3⟩ := crt_spec P hRn
    have hjl := lt_joinLine_crt (P := P) (y := y) (Nat.le_refl _) hRn
    have hg := gapPass_le P val s (Rrow P y - 1)
    constructor
    · have hbr := join_lt_PL_bridge hP hs (j := Rrow P y - 1) (by omega) (by omega) val
      rw [show Rrow P y - 1 + 1 = Rrow P y by omega] at hbr
      have hpl6 : y < PLat P val s (8 * Rrow P y - 1) := by
        unfold PLat routeStack
        rw [show (8 * Rrow P y - 1) / 8 = Rrow P y - 1 by omega,
          show (8 * Rrow P y - 1) % 8 = 7 by omega, (stackAt_eq 7 _ hg (by omega)).2.2.2 rfl]
        omega
      have hpi := progress_iff hP hv hs y (Φ := 8 * Rrow P y - 1) (by omega) (by omega)
      unfold nx
      rcases Nat.lt_or_ge (8 * Rrow P y - 1) (8 * s.lo + progress P val s y) with h | h
      · have := hpi.mpr h
        omega
      · exact h
    · intro he
      have hpi := progress_iff hP hv hs y (Φ := 8 * Rrow P y - 2) (by omega) (by omega)
      have hp5 : PLat P val s (8 * Rrow P y - 2) ≤ y := hpi.mpr (by unfold nx at he; omega)
      unfold PLat routeStack at hp5
      rw [show (8 * Rrow P y - 2) / 8 = Rrow P y - 1 by omega,
        show (8 * Rrow P y - 2) % 8 = 6 by omega,
        (stackAt_eq 6 _ hg (by omega)).2.2.1 (by omega) (by omega), show 6 - 1 = 5 from rfl,
        PL_marker P val s _ 5 (by omega)] at hp5
      have d5 : dq 5 = 55188 := by decide
      unfold lam at hp5
      unfold joinLine
      unfold bC at hlev
      rw [d5] at hp5
      omega
  refine ⟨hlow, ?_, ?_⟩
  · by_cases he : s.hi = Rrow P y
    · unfold nx; omega
    · exact (hup he).1
  · intro he
    by_cases h : s.hi = Rrow P y
    · exact Or.inl h
    · exact Or.inr ⟨by omega, (hup h).2 he⟩

/-! ## Passing the stacks of the frame -/

/-- On the rows where the gap of the storage stack differs from its gap during the passage of
a signal, the signal has passed all stacks of the bit or none. -/
theorem passed_stack_agree {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {j : Nat} (hlo : s.lo ≤ j) (hhi : j < s.hi) (y : Int)
    {r : Nat} (hr : r ≤ 7) :
    PL P val s j (stackAt r (gapAt P val j y)) ≤ y ↔
      PL P val s j (stackAt r (gapPass P val s j)) ≤ y := by
  by_cases hg : gapAt P val j y = gapPass P val s j
  · rw [hg]
  · have hg1 := gapAt_le P val j y
    have hg2 := gapPass_le P val s j
    rcases Nat.eq_or_lt_of_le hr with h7 | h7
    · rw [h7, (stackAt_eq 7 _ hg1 (by omega)).2.2.2 rfl, (stackAt_eq 7 _ hg2 (by omega)).2.2.2 rfl]
    · have hw : ¬ (PL P val s j 0 ≤ y ∧ y < PL P val s j 5) :=
        fun h => hg (window hP hv hs hlo hhi h.1 h.2)
      have hq1 : stackAt r (gapAt P val j y) ≠ 6 := by
        obtain ⟨a1, a2, a3, a4⟩ := stackAt_eq r _ hg1 hr
        intro h
        rcases Nat.lt_or_ge (gapAt P val j y) r with hh | hh
        · by_cases hr1 : r = gapAt P val j y + 1
          · rw [a2 hr1] at h; omega
          · rw [a3 (by omega) (by omega)] at h; omega
        · rw [a1 hh] at h; omega
      have hq2 : stackAt r (gapPass P val s j) ≠ 6 := by
        obtain ⟨a1, a2, a3, a4⟩ := stackAt_eq r _ hg2 hr
        intro h
        rcases Nat.lt_or_ge (gapPass P val s j) r with hh | hh
        · by_cases hr1 : r = gapPass P val s j + 1
          · rw [a2 hr1] at h; omega
          · rw [a3 (by omega) (by omega)] at h; omega
        · rw [a1 hh] at h; omega
      have w1 := PL_within hP hv hs hlo hhi (stackAt_lt r _ hr) hq1
      have w2 := PL_within hP hv hs hlo hhi (stackAt_lt r _ hr) hq2
      constructor <;> intro h <;> omega

theorem not_endsBefore {s : Signal} {j q : Nat} (h1 : j < s.hi) (h2 : q = 6 → j + 1 < s.hi) :
    ¬ endsBefore s j q := by
  unfold endsBefore
  split
  · rename_i hq; have := h2 hq; omega
  · omega

theorem fs_lt (P : Plan) (val : Nat → Bool) (Φ : Nat) (y : Int) : fs P val Φ y < 8 :=
  stackAt_lt _ _ (by omega)

theorem fs_six (P : Plan) (val : Nat → Bool) (Φ : Nat) (y : Int) :
    fs P val Φ y = 6 ↔ Φ % 8 = 7 := by
  have hg := gapAt_le P val (Φ / 8) y
  obtain ⟨a1, a2, a3, a4⟩ := stackAt_eq (Φ % 8) _ hg (by omega)
  unfold fs
  constructor
  · intro h
    rcases (show Φ % 8 = 7 ∨ Φ % 8 < 7 by omega) with h7 | h7
    · exact h7
    · exfalso
      rcases Nat.lt_or_ge (gapAt P val (Φ / 8) y) (Φ % 8) with hh | hh
      · by_cases hr1 : Φ % 8 = gapAt P val (Φ / 8) y + 1
        · rw [a2 hr1] at h; omega
        · rw [a3 (by omega) (by omega)] at h; omega
      · rw [a1 hh] at h; omega
  · intro h; exact a4 h

/-- **Agreement of the frame and the route.** A present signal has passed the stack of a place
of the frame exactly if the place comes before its next place. -/
theorem passed_iff {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {y : Int} (_hy : MainRow P y) (hpr : Present s y)
    {Φ : Nat} (h1 : 8 * Lrow P y ≤ Φ) (h2 : Φ < 8 * Rrow P y - 1) :
    passed P val s (Φ / 8) (fs P val Φ y) y ↔ Φ < nx P val s y := by
  obtain ⟨hl, hr⟩ := present_route hP hs hpr
  have hne : ¬ endsBefore s (Φ / 8) (fs P val Φ y) :=
    not_endsBefore (by omega) (fun h => by rw [fs_six] at h; omega)
  unfold passed nx
  rw [← progress_iff hP hv hs y (by omega) (by omega)]
  unfold PLat routeStack fs
  rw [← passed_stack_agree hP hv hs (j := Φ / 8) (by omega) (by omega) y (r := Φ % 8) (by omega)]
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact absurd h hne
    · exact h
  · intro h; exact Or.inr ⟨by omega, h⟩

/-- A signal that has left has passed every stack of the frame. -/
theorem passed_of_exit {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {y : Int} (hex : s.exit ≤ y) {Φ : Nat}
    (h1 : 8 * Lrow P y ≤ Φ) : passed P val s (Φ / 8) (fs P val Φ y) y := by
  have hent := entry_lt_exit hP hs
  have hl : s.lo ≤ Lrow P y := by
    have a := Lrow_entry hs (show s.entry - 1 ≤ s.entry by omega) (Int.le_refl _)
    have c := Lrow_mono P (show s.entry ≤ y by omega)
    omega
  by_cases he : endsBefore s (Φ / 8) (fs P val Φ y)
  · exact Or.inl he
  · right
    refine ⟨by omega, ?_⟩
    have hhi : Φ / 8 < s.hi := by
      unfold endsBefore at he
      split at he <;> omega
    have := PL_lt_exit hP hv hs (j := Φ / 8) (by omega) hhi (fs_lt P val Φ y)
      (fun h6 => by unfold endsBefore at he; rw [ite_eq_left h6] at he; omega)
    omega

/-- A signal that has not entered has passed no stack of the frame. -/
theorem not_passed_of_entry {P : Plan} (hP : Valid P) {val : Nat → Bool} {s : Signal}
    (hs : s ∈ signals P) {y : Int} (hen : y < s.entry) {Φ : Nat}
    (h2 : Φ < 8 * Rrow P y - 1) : ¬ passed P val s (Φ / 8) (fs P val Φ y) y := by
  have hent := entry_lt_exit hP hs
  have hRn := Rrow_lt_nbits_or (P := P) y
  rintro (he | ⟨hlo, hpl⟩)
  · -- the route ends before the stack: then the signal has left before the row
    have hj : s.hi < Rrow P y := by
      unfold endsBefore at he
      split at he
      · rename_i h6
        have := (fs_six P val Φ y).mp h6
        omega
      · omega
    have hj1 : s.hi < nbits P := by omega
    have hx := exit_lt_join_hi hs hj1
    have hjl := joinLine_crt_le (P := P) (y := y) (j := s.hi) hj hj1
    omega
  · have := entry_lt_PL (P := P) val (s := s) hlo (fs_lt P val Φ y)
    omega

/-- **The bridge at the right end.** In a row at most `34` rows above the join line of the
first bit `R` after the stored bits of the row, the signals whose route ends with bit `R - 1`
have left, and no signal has passed the bridge after bit `R - 1`: the signals that count as
having passed this bridge are the signals that have left. -/
theorem Ncnt_end {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {y : Int}
    (hy : MainRow P y) (hR : Rrow P y < nbits P)
    (hJ : joinLine P (crt P (Rrow P y)) ≤ y + 34) :
    Ncnt P val (Rrow P y - 1) 6 y = nOut P y := by
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  have hjl := lt_joinLine_crt (P := P) (y := y) (Nat.le_refl _) hR
  unfold Ncnt nOut
  apply countP_decide_congr
  intro s hs
  constructor
  · intro hp
    by_cases hhi : s.hi ≤ Rrow P y
    · have hx := exit_lt_join_hi hs (show s.hi < nbits P by omega)
      rcases Nat.eq_or_lt_of_le hhi with he | hlt
      · rw [he] at hx; omega
      · have := joinLine_crt_le (P := P) (y := y) (j := s.hi) hlt (by omega)
        omega
    · exfalso
      rcases hp with he | ⟨hlo, hpl⟩
      · unfold endsBefore at he
        rw [ite_eq_left rfl] at he
        omega
      · have hbr := join_lt_PL_bridge hP hs (j := Rrow P y - 1) hlo (by omega) val
        rw [show Rrow P y - 1 + 1 = Rrow P y by omega] at hbr
        omega
  · intro hex
    have := passed_of_exit hP hv hs hex (Φ := 8 * Rrow P y - 1) (by omega)
    rw [show (8 * Rrow P y - 1) / 8 = Rrow P y - 1 by omega,
      (fs_six P val (8 * Rrow P y - 1) y).mpr (by omega)] at this
    exact this

/-! ## Counting -/

theorem countP_or_disj {α : Type} (l : List α) (p q : α → Prop) [DecidablePred p]
    [DecidablePred q] (h : ∀ a, a ∈ l → ¬ (p a ∧ q a)) :
    l.countP (fun a => decide (p a ∨ q a)) =
      l.countP (fun a => decide (p a)) + l.countP (fun a => decide (q a)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    have ha := h a (List.mem_cons_self ..)
    by_cases hp : p a <;> by_cases hq : q a <;> simp_all <;> omega

/-- The number of present signals whose next place comes after `Φ`. -/
def cntGt (P : Plan) (val : Nat → Bool) (y : Int) (Φ : Nat) : Nat :=
  (signals P).countP fun s => decide (Present s y ∧ Φ < nx P val s y)

/-- The number of present signals whose next place is `Φ`. -/
def cntEq (P : Plan) (val : Nat → Bool) (y : Int) (Φ : Nat) : Nat :=
  (signals P).countP fun s => decide (Present s y ∧ nx P val s y = Φ)

/-- The number of present signals. -/
def cntPres (P : Plan) (y : Int) : Nat := (signals P).countP fun s => decide (Present s y)

/-- **The number of signals that have passed the stack of a place of the frame**: the signals
that have left and the present signals whose next place comes later. -/
theorem Ncnt_eq {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {y : Int}
    (hy : MainRow P y) {Φ : Nat} (h1 : 8 * Lrow P y ≤ Φ) (h2 : Φ < 8 * Rrow P y - 1) :
    Ncnt P val (Φ / 8) (fs P val Φ y) y = nOut P y + cntGt P val y Φ := by
  unfold Ncnt nOut cntGt
  rw [← countP_or_disj]
  · apply countP_decide_congr
    intro s hs
    constructor
    · intro hp
      by_cases hex : s.exit ≤ y
      · exact Or.inl hex
      · by_cases hen : s.entry ≤ y
        · exact Or.inr ⟨⟨hen, by omega⟩, (passed_iff hP hv hs hy ⟨hen, by omega⟩ h1 h2).mp hp⟩
        · exact absurd hp (not_passed_of_entry hP hs (by omega) h2)
    · rintro (hex | ⟨hpr, hlt⟩)
      · exact passed_of_exit hP hv hs hex h1
      · exact (passed_iff hP hv hs hy hpr h1 h2).mpr hlt
  · intro s _ h
    have := h.2.1.2
    omega

theorem nIn_eq (P : Plan) (hP : Valid P) (y : Int) : nIn P y = nOut P y + cntPres P y := by
  unfold nIn nOut cntPres
  rw [← countP_or_disj]
  · apply countP_decide_congr
    intro s hs
    have := entry_lt_exit hP hs
    unfold Present
    constructor
    · intro h
      by_cases hex : s.exit ≤ y
      · exact Or.inl hex
      · exact Or.inr ⟨h, by omega⟩
    · rintro (h | ⟨h, _⟩) <;> omega
  · intro s _ h
    have := h.2.2
    omega

theorem cntGt_split (P : Plan) (val : Nat → Bool) (y : Int) (Φ : Nat) :
    cntGt P val y Φ = cntGt P val y (Φ + 1) + cntEq P val y (Φ + 1) := by
  unfold cntGt cntEq
  rw [← countP_or_disj]
  · apply countP_decide_congr
    intro s _
    constructor
    · rintro ⟨hp, hlt⟩
      by_cases he : nx P val s y = Φ + 1
      · exact Or.inr ⟨hp, he⟩
      · exact Or.inl ⟨hp, by omega⟩
    · rintro (⟨hp, h⟩ | ⟨hp, h⟩) <;> exact ⟨hp, by omega⟩
  · intro s _ h
    have := h.1.2
    have := h.2.2
    omega

theorem cntGt_low {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {y : Int}
    (hy : MainRow P y) {Φ : Nat} (h : Φ < 8 * Lrow P y) : cntGt P val y Φ = cntPres P y := by
  unfold cntGt cntPres
  apply countP_decide_congr
  intro s hs
  constructor
  · exact fun h => h.1
  · intro hp
    exact ⟨hp, by have := (nx_bounds hP hv hs hy hp).1; omega⟩

theorem cntGt_high {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {y : Int}
    (hy : MainRow P y) : cntGt P val y (8 * Rrow P y - 1) = 0 := by
  unfold cntGt
  rw [List.countP_eq_zero]
  intro s hs h
  simp only [decide_eq_true_eq] at h
  have := (nx_bounds hP hv hs hy h.1).2.1
  omega

end Tiling.Sq3.Complete
