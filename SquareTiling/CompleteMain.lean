module

public import SquareTiling.CompleteFrame
import Lean.Elab.Tactic.Omega

/-!
# The main interval of a row is tiled

In a row of the main part, the stacks of the frame stand in the order of their places, and
every present signal stands directly to the left of the stack of its next place, or at the
right end: there stands a signal that has passed its whole route, or that waits for the bridge
after the last stored bit of the row, which begins on the join line of the next bit. The column
of the stack of place `Φ` is the column of the place in the reference frame, shifted left by
`27` for every signal that has left and every present signal whose next place comes later
(`xP_eq`). No two present signals have the same next place (`nx_ne`): of two signals, the later
one passes a stack only after the earlier one has passed the next one. Hence the stacks of the
frame and the present signals cover the main interval without overlaps (`main_cover`,
`main_disj_pp`, `main_disj_ps`, `main_disj_ss`).
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-! ## No two present signals have the same next place -/

theorem sig_order {P : Plan} {s s' : Signal} (hs : s ∈ signals P) (hs' : s' ∈ signals P)
    (hne : s ≠ s') : SigLt s s' ∨ SigLt s' s := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hs'
  have hpw := List.pairwise_iff_getElem.mp (signals_pairwise P)
  obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨hk1', rfl⟩ := List.getElem?_eq_some_iff.mp hk'
  rcases Nat.lt_trichotomy k k' with h | h | h
  · exact Or.inl (hpw k k' hk1 hk1' h)
  · subst h; exact absurd rfl hne
  · exact Or.inr (hpw k' k hk1' hk1 h)

theorem nx_ne_aux {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s s' : Signal} (hs : s ∈ signals P) (hs' : s' ∈ signals P) (hlt : SigLt s s') {y : Int}
    (hy : MainRow P y) (hp : Present s y) (hp' : Present s' y) :
    nx P val s y ≠ nx P val s' y := by
  intro heq
  obtain ⟨hl, hr⟩ := present_route hP hs hp
  obtain ⟨hl', hr'⟩ := present_route hP hs' hp'
  obtain ⟨b1, b2, _⟩ := nx_bounds hP hv hs hy hp
  obtain ⟨b1', b2', _⟩ := nx_bounds hP hv hs' hy hp'
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  rcases Nat.lt_or_ge (nx P val s y) (8 * s.hi - 1) with hin | hend
  · -- the earlier signal has not passed the common next place
    have hns : y < PLat P val s (nx P val s y) := by
      apply Int.lt_of_not_ge
      intro h
      have := (progress_iff hP hv hs y (Φ := nx P val s y) (by omega) (by omega)).mp h
      unfold nx at this
      omega
    unfold PLat at hns
    rcases Nat.lt_or_ge (8 * s'.lo) (nx P val s' y) with h1 | h1
    · -- the later signal has passed the place before
      have hps : PLat P val s' (nx P val s' y - 1) ≤ y :=
        (progress_iff hP hv hs' y (Φ := nx P val s' y - 1) (by omega) (by omega)).mpr
          (by unfold nx at h1 ⊢; omega)
      unfold PLat at hps
      have h3 : nx P val s y / 8 ≤ (nx P val s' y - 1) / 8 ∨
          (nx P val s y / 8 = (nx P val s' y - 1) / 8 + 1 ∧
            routeStack P val s (nx P val s y) = 0) := by
        rcases Nat.eq_zero_or_pos (nx P val s y % 8) with h0 | h0
        · right
          refine ⟨by omega, ?_⟩
          unfold routeStack
          rw [h0]
          exact (stackAt_eq 0 _ (gapPass_le P val s _) (by omega)).1 (by omega)
        · left; omega
      have := sep_PL hP hv hs hs' hlt (j₁ := nx P val s y / 8) (j₂ := (nx P val s' y - 1) / 8)
        (q₁ := routeStack P val s (nx P val s y))
        (q₂ := routeStack P val s' (nx P val s' y - 1)) (by omega) (by omega) h3
        (stackAt_lt _ _ (by omega)) (stackAt_lt _ _ (by omega))
      omega
    · -- the later signal stands at its first place: it has entered
      have := sep_entry hP hv hs hlt (j := nx P val s y / 8)
        (q := routeStack P val s (nx P val s y)) (by omega) (by omega) (by omega)
        (stackAt_lt _ _ (by omega))
      have := hp'.1
      omega
  · -- the earlier signal has passed its whole route, which ends with bit `R - 1`
    have hhi : s.hi = Rrow P y := by omega
    have hps : PLat P val s' (8 * Rrow P y - 2) ≤ y :=
      (progress_iff hP hv hs' y (Φ := 8 * Rrow P y - 2) (by omega) (by omega)).mpr
        (by unfold nx at heq hend; omega)
    unfold PLat at hps
    have := sep_exit (P := P) (val := val) hlt (j := (8 * Rrow P y - 2) / 8)
      (q := routeStack P val s' (8 * Rrow P y - 2)) (by omega) (stackAt_lt _ _ (by omega))
    have := hp.2
    omega

/-- **No two present signals have the same next place.** -/
theorem nx_ne {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s s' : Signal} (hs : s ∈ signals P) (hs' : s' ∈ signals P) (hne : s ≠ s') {y : Int}
    (hy : MainRow P y) (hp : Present s y) (hp' : Present s' y) :
    nx P val s y ≠ nx P val s' y := by
  rcases sig_order hs hs' hne with h | h
  · exact nx_ne_aux hP hv hs hs' h hy hp hp'
  · exact fun e => nx_ne_aux hP hv hs' hs h hy hp' hp e.symm

theorem cntEq_le_one {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {y : Int}
    (hy : MainRow P y) (Φ : Nat) : cntEq P val y Φ ≤ 1 := by
  unfold cntEq
  rcases Nat.eq_zero_or_pos ((signals P).countP fun s =>
      decide (Present s y ∧ nx P val s y = Φ)) with h0 | h0
  · omega
  · obtain ⟨s, hs, hp⟩ := List.countP_pos_iff.mp h0
    simp only [decide_eq_true_eq] at hp
    apply countP_le_one (signals_nodup P) _ s
    intro s' hs' hp'
    simp only [decide_eq_true_eq] at hp'
    apply Classical.byContradiction
    intro hne
    exact nx_ne hP hv hs' hs hne hy hp'.1 hp.1 (hp'.2.trans hp.2.symm)

theorem exists_of_cntEq {P : Plan} {val : Nat → Bool} {y : Int} {Φ : Nat}
    (h : 0 < cntEq P val y Φ) : ∃ s, s ∈ signals P ∧ Present s y ∧ nx P val s y = Φ := by
  unfold cntEq at h
  obtain ⟨s, hs, hp⟩ := List.countP_pos_iff.mp h
  simp only [decide_eq_true_eq] at hp
  exact ⟨s, hs, hp⟩

theorem cntEq_pos {P : Plan} {val : Nat → Bool} {y : Int} {s : Signal} (hs : s ∈ signals P)
    (hp : Present s y) : 0 < cntEq P val y (nx P val s y) := by
  unfold cntEq
  exact List.countP_pos_iff.mpr ⟨s, hs, by simp [hp]⟩

/-! ## The columns of the places -/

/-- The column of the stack of place `Φ` in row `y`. -/
def xP (P : Plan) (val : Nat → Bool) (Φ : Nat) (y : Int) : Int :=
  posB P val (Φ / 8) (fs P val Φ y) y

/-- The column of place `Φ` in the reference frame of row `y`, relative to the column `0` of
bit `0`. -/
def wP (P : Plan) (val : Nat → Bool) (Φ : Nat) (y : Int) : Int :=
  15562 * (Φ / 8) + 2126 * (Φ % 8) - (if gapAt P val (Φ / 8) y + 2 ≤ Φ % 8 then 1446 else 0)

theorem wid_fs (P : Plan) (val : Nat → Bool) (Φ : Nat) (y : Int) :
    wid (fs P val Φ y) = if Φ % 8 = gapAt P val (Φ / 8) y + 1 then 680 else 2126 :=
  wid_stackAt _ _ (gapAt_le P val _ y) (by omega)

theorem wP_succ (P : Plan) (val : Nat → Bool) (Φ : Nat) (y : Int) :
    wP P val (Φ + 1) y = wP P val Φ y + wid (fs P val Φ y) := by
  have hg := gapAt_le P val (Φ / 8) y
  rw [wid_fs]
  unfold wP
  rcases Nat.lt_or_ge (Φ % 8) 7 with hr | hr
  · rw [show (Φ + 1) / 8 = Φ / 8 by omega, show (Φ + 1) % 8 = Φ % 8 + 1 by omega]
    by_cases h1 : Φ % 8 = gapAt P val (Φ / 8) y + 1
    · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_right (by omega)]
      push_cast
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : gapAt P val (Φ / 8) y + 2 ≤ Φ % 8
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        push_cast
        omega
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
        push_cast
        omega
  · rw [show (Φ + 1) / 8 = Φ / 8 + 1 by omega, show (Φ + 1) % 8 = 0 by omega,
      ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    push_cast
    omega

theorem wP_mono (P : Plan) (val : Nat → Bool) (y : Int) {Φ Φ' : Nat} (h : Φ < Φ') :
    wP P val Φ y + wid (fs P val Φ y) ≤ wP P val Φ' y := by
  induction Φ' with
  | zero => omega
  | succ Φ' ih =>
    rw [wP_succ]
    have hw : 0 ≤ wid (fs P val Φ' y) := by unfold wid; split <;> omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he | hlt
    · rw [he]; omega
    · have := ih hlt
      omega

theorem xP_eq {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {y : Int}
    (hy : MainRow P y) {Φ : Nat} (h1 : 8 * Lrow P y ≤ Φ) (h2 : Φ < 8 * Rrow P y - 1) :
    xP P val Φ y =
      27 * (10 * P.length + 2) + wP P val Φ y - 27 * nOut P y - 27 * cntGt P val y Φ := by
  unfold xP posB wP
  rw [Ncnt_eq hP hv hy h1 h2]
  unfold fs
  rw [off_stackAt _ _ (gapAt_le P val _ y) (by omega)]
  push_cast
  omega

theorem mLeft_eq {P : Plan} (hP : Valid P) (y : Int) :
    mLeft P y = 27 * (10 * P.length + 2) + 15562 * Lrow P y - 27 * nOut P y -
      27 * cntPres P y := by
  unfold mLeft xi
  rw [nIn_eq P hP y]
  push_cast
  omega

theorem mRight_eq (P : Plan) (y : Int) :
    mRight P y = 27 * (10 * P.length + 2) + 15562 * Rrow P y - 2126 - 27 * nOut P y := by
  unfold mRight xi
  omega

theorem wP_first (P : Plan) (val : Nat → Bool) (L : Nat) (y : Int) :
    wP P val (8 * L) y = 15562 * L := by
  unfold wP
  rw [show 8 * L / 8 = L by omega, show 8 * L % 8 = 0 by omega, ite_eq_right (by omega)]
  push_cast
  omega

theorem wP_last (P : Plan) (val : Nat → Bool) {R : Nat} (hR : 1 ≤ R) (y : Int) :
    wP P val (8 * R - 2) y + wid (fs P val (8 * R - 2) y) = 15562 * R - 2126 := by
  have hg := gapAt_le P val ((8 * R - 2) / 8) y
  rw [wid_fs]
  unfold wP
  rw [show (8 * R - 2) / 8 = R - 1 by omega, show (8 * R - 2) % 8 = 6 by omega]
  rw [show (8 * R - 2) / 8 = R - 1 by omega] at hg
  rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  push_cast
  omega

/-- The column of a present signal: directly to the left of the stack of its next place, or at
the right end of the main interval if its next place is the bridge after the last stored bit
of the row. -/
theorem posS_eq {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {y : Int} (hy : MainRow P y) (hp : Present s y) :
    (nx P val s y < 8 * Rrow P y - 1 → posS P val s y = xP P val (nx P val s y) y - 27) ∧
      (nx P val s y = 8 * Rrow P y - 1 → posS P val s y = mRight P y - 27) := by
  obtain ⟨hl, hr⟩ := present_route hP hs hp
  obtain ⟨b1, b2, b3⟩ := nx_bounds hP hv hs hy hp
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  constructor
  · intro hin
    unfold posS
    rw [ite_eq_left (by unfold nx at hin; omega)]
    unfold xP fs routeStack
    rw [show 8 * s.lo + progress P val s y = nx P val s y from rfl]
    congr 2
    obtain ⟨n, hn⟩ : ∃ n, nx P val s y = n := ⟨_, rfl⟩
    rw [hn] at hin b1 ⊢
    have hpi : ∀ Φ, 8 * s.lo ≤ Φ → Φ < 8 * s.hi - 1 → (PLat P val s Φ ≤ y ↔ Φ < n) := by
      intro Φ h1 h2
      rw [progress_iff hP hv hs y h1 h2, ← hn]
      rfl
    rcases Nat.eq_or_lt_of_le (Nat.zero_le (n % 8)) with h0 | h0
    · rw [← h0, (stackAt_eq 0 _ (gapPass_le P val s _) (by omega)).1 (by omega),
        (stackAt_eq 0 _ (gapAt_le P val _ y) (by omega)).1 (by omega)]
    · rcases Nat.eq_or_lt_of_le (show n % 8 ≤ 7 by omega) with h7 | h7
      · rw [h7, (stackAt_eq 7 _ (gapPass_le P val s _) (by omega)).2.2.2 rfl,
          (stackAt_eq 7 _ (gapAt_le P val _ y) (by omega)).2.2.2 rfl]
      · -- the signal is inside the bit: the gap is the gap during its passage
        have hlo' : s.lo ≤ n / 8 := by omega
        have hhi' : n / 8 < s.hi := by omega
        have hp0 : PLat P val s (8 * (n / 8)) ≤ y := (hpi _ (by omega) (by omega)).mpr (by omega)
        have hp5 : y < PLat P val s (8 * (n / 8) + 6) := by
          apply Int.lt_of_not_ge
          intro h
          have := (hpi _ (by omega) (by omega)).mp h
          omega
        have hg := gapPass_le P val s (n / 8)
        unfold PLat routeStack at hp0 hp5
        rw [show 8 * (n / 8) / 8 = n / 8 by omega, show 8 * (n / 8) % 8 = 0 by omega,
          (stackAt_eq 0 _ hg (by omega)).1 (by omega)] at hp0
        rw [show (8 * (n / 8) + 6) / 8 = n / 8 by omega, show (8 * (n / 8) + 6) % 8 = 6 by omega,
          (stackAt_eq 6 _ hg (by omega)).2.2.1 (by omega) (by omega),
          show 6 - 1 = 5 from rfl] at hp5
        rw [window hP hv hs hlo' hhi' hp0 hp5]
  · intro hend
    unfold posS
    rcases b3 hend with hhi | ⟨hRn, hJ⟩
    · rw [ite_eq_right (by unfold nx at hend; omega)]
    · by_cases hlt : 8 * s.lo + progress P val s y < 8 * s.hi - 1
      · -- the signal waits for the bridge after bit `R - 1`, which begins on the join line
        rw [ite_eq_left hlt]
        have hn : 8 * s.lo + progress P val s y = 8 * Rrow P y - 1 := hend
        have hg := gapPass_le P val s ((8 * Rrow P y - 1) / 8)
        have ho : off 6 (gapAt P val (Rrow P y - 1) y) = 13436 := by unfold off; simp
        rw [hn]
        unfold routeStack
        rw [show (8 * Rrow P y - 1) % 8 = 7 by omega, (stackAt_eq 7 _ hg (by omega)).2.2.2 rfl,
          show (8 * Rrow P y - 1) / 8 = Rrow P y - 1 by omega]
        unfold posB
        rw [Ncnt_end hP hv hy hRn hJ, ho]
        unfold mRight xi
        omega
      · rw [ite_eq_right hlt]

/-! ## The partition of the main interval -/

theorem cntGt_ge {P : Plan} {val : Nat → Bool} {y : Int} {s : Signal} (hs : s ∈ signals P)
    (hp : Present s y) {Φ Φ' : Nat} (h1 : Φ < nx P val s y) (h2 : nx P val s y ≤ Φ')
    (_hle : Φ ≤ Φ') : cntGt P val y Φ' + 1 ≤ cntGt P val y Φ := by
  unfold cntGt
  have hsub := countP_le_add (signals P) (fun s => decide (Present s y ∧ Φ < nx P val s y))
    (fun s => decide (Present s y ∧ Φ' < nx P val s y))
  have heq : (signals P).countP (fun s => decide (Present s y ∧ Φ < nx P val s y)) =
      (signals P).countP (fun s => decide (Present s y ∧ Φ' < nx P val s y)) +
      (signals P).countP (fun s => decide ((Present s y ∧ Φ < nx P val s y) ∧
        ¬ (Present s y ∧ Φ' < nx P val s y))) := by
    rw [← countP_or_disj]
    · apply countP_decide_congr
      intro s' _
      constructor
      · intro h
        by_cases h' : Present s' y ∧ Φ' < nx P val s' y
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
      · rintro (h | h)
        · exact ⟨h.1, by omega⟩
        · exact h.1
    · intro s' _ h
      exact h.2.2 h.1
  have hpos : 0 < (signals P).countP (fun s => decide ((Present s y ∧ Φ < nx P val s y) ∧
      ¬ (Present s y ∧ Φ' < nx P val s y))) :=
    List.countP_pos_iff.mpr ⟨s, hs, by simp only [decide_eq_true_eq]; exact ⟨⟨hp, h1⟩,
      fun h => by omega⟩⟩
  omega

theorem wid_pos (q : Nat) : 680 ≤ wid q ∧ wid q ≤ 2126 := by
  unfold wid; split <;> omega

/-- The stacks of the frame lie in the main interval. -/
theorem main_in_place {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {y : Int} (hy : MainRow P y) {Φ : Nat} (h1 : 8 * Lrow P y ≤ Φ) (h2 : Φ < 8 * Rrow P y - 1) :
    mLeft P y ≤ xP P val Φ y ∧ xP P val Φ y + wid (fs P val Φ y) ≤ mRight P y := by
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  rw [xP_eq hP hv hy h1 h2, mLeft_eq hP y, mRight_eq P y]
  have hw1 : wP P val (8 * Lrow P y) y ≤ wP P val Φ y := by
    rcases Nat.eq_or_lt_of_le h1 with he | hlt
    · rw [he]; exact Int.le_refl _
    · have := wP_mono P val y hlt
      have := wid_pos (fs P val (8 * Lrow P y) y)
      omega
  have hw2 : wP P val Φ y + wid (fs P val Φ y) ≤ wP P val (8 * Rrow P y - 2) y +
      wid (fs P val (8 * Rrow P y - 2) y) := by
    rcases Nat.eq_or_lt_of_le (show Φ ≤ 8 * Rrow P y - 2 by omega) with he | hlt
    · rw [he]; exact Int.le_refl _
    · have := wP_mono P val y hlt
      have := wid_pos (fs P val (8 * Rrow P y - 2) y)
      omega
  rw [wP_first] at hw1
  rw [wP_last P val (by omega) y] at hw2
  have hc : cntGt P val y Φ ≤ cntPres P y := by
    unfold cntGt cntPres
    apply countP_decide_mono
    intro s _ h
    exact h.1
  constructor <;> omega

theorem cntGt_lt_pres {P : Plan} {val : Nat → Bool} {y : Int} {s : Signal}
    (hs : s ∈ signals P) (hp : Present s y) {Φ : Nat} (h : nx P val s y ≤ Φ) :
    cntGt P val y Φ + 1 ≤ cntPres P y := by
  unfold cntGt cntPres
  have heq : (signals P).countP (fun s => decide (Present s y)) =
      (signals P).countP (fun s => decide (Present s y ∧ Φ < nx P val s y)) +
      (signals P).countP (fun s => decide (Present s y ∧ ¬ Φ < nx P val s y)) := by
    rw [← countP_or_disj]
    · apply countP_decide_congr
      intro s' _
      constructor
      · intro h
        by_cases h' : Φ < nx P val s' y
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
      · rintro (h | h) <;> exact h.1
    · intro s' _ h
      exact h.2.2 h.1.2
  have hpos : 0 < (signals P).countP (fun s => decide (Present s y ∧ ¬ Φ < nx P val s y)) :=
    List.countP_pos_iff.mpr ⟨s, hs, by simp only [decide_eq_true_eq]; exact ⟨hp, by omega⟩⟩
  omega

theorem wP_le {P : Plan} {val : Nat → Bool} {y : Int} {Φ Φ' : Nat} (h : Φ ≤ Φ') :
    wP P val Φ y ≤ wP P val Φ' y := by
  rcases Nat.eq_or_lt_of_le h with he | hlt
  · rw [he]; exact Int.le_refl _
  · have := wP_mono P val y hlt
    have := wid_pos (fs P val Φ y)
    omega

/-- The present signals lie in the main interval. -/
theorem main_in_sig {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {y : Int} (hy : MainRow P y) (hp : Present s y) :
    mLeft P y ≤ posS P val s y ∧ posS P val s y + 27 ≤ mRight P y := by
  obtain ⟨b1, b2, b3⟩ := nx_bounds hP hv hs hy hp
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  have hmm := mLeft_lt_mRight hP hy.1 hy.2
  obtain ⟨e1, e2⟩ := posS_eq hP hv hs hy hp
  rcases Nat.lt_or_ge (nx P val s y) (8 * Rrow P y - 1) with hin | hend
  · rw [e1 hin]
    have hin2 := main_in_place hP hv hy b1 hin
    have hw := wid_pos (fs P val (nx P val s y) y)
    constructor
    · rw [xP_eq hP hv hy b1 hin, mLeft_eq hP y]
      have hw1 := wP_le (P := P) (val := val) (y := y) b1
      rw [wP_first] at hw1
      have hc := cntGt_lt_pres (val := val) hs hp (Nat.le_refl (nx P val s y))
      omega
    · omega
  · rw [e2 (by omega)]
    constructor <;> omega

/-- The column of the left end of place `Φ + 1` (or the right end of the main interval) is the
column after place `Φ`, shifted by a signal whose next place is `Φ + 1`. -/
theorem next_end {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {y : Int}
    (hy : MainRow P y) {Φ : Nat} (h1 : 8 * Lrow P y ≤ Φ) (h2 : Φ + 1 ≤ 8 * Rrow P y - 1) :
    (if Φ + 1 < 8 * Rrow P y - 1 then xP P val (Φ + 1) y else mRight P y) =
      xP P val Φ y + wid (fs P val Φ y) + 27 * cntEq P val y (Φ + 1) := by
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  have hsp := cntGt_split P val y Φ
  rw [xP_eq hP hv hy h1 (by omega)]
  split
  · rw [xP_eq hP hv hy (by omega) (by omega), wP_succ]
    omega
  · have he : Φ = 8 * Rrow P y - 2 := by omega
    have hw := wP_last P val (R := Rrow P y) (by omega) y
    rw [← he] at hw
    have hh := cntGt_high hP hv hy
    rw [show 8 * Rrow P y - 1 = Φ + 1 by omega] at hh
    rw [mRight_eq]
    omega

theorem first_end {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {y : Int}
    (hy : MainRow P y) :
    xP P val (8 * Lrow P y) y = mLeft P y + 27 * cntEq P val y (8 * Lrow P y) := by
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  rw [xP_eq hP hv hy (Nat.le_refl _) (by omega), mLeft_eq hP y, wP_first]
  rcases Nat.eq_zero_or_pos (Lrow P y) with h0 | h0
  · -- no place before the first: every present signal has a next place of at least `0`
    have hsp := cntGt_split P val y (8 * Lrow P y - 1)
    have hlow : cntGt P val y (8 * Lrow P y - 1) = cntPres P y ∨ Lrow P y = 0 := Or.inr h0
    have hall : cntPres P y = cntGt P val y (8 * Lrow P y) + cntEq P val y (8 * Lrow P y) := by
      unfold cntPres cntGt cntEq
      rw [← countP_or_disj]
      · apply countP_decide_congr
        intro s hs
        constructor
        · intro hp
          have := (nx_bounds hP hv hs hy hp).1
          by_cases he : nx P val s y = 8 * Lrow P y
          · exact Or.inr ⟨hp, he⟩
          · exact Or.inl ⟨hp, by omega⟩
        · rintro (h | h) <;> exact h.1
      · intro s _ h
        have := h.1.2
        have := h.2.2
        omega
    omega
  · have hsp := cntGt_split P val y (8 * Lrow P y - 1)
    rw [show 8 * Lrow P y - 1 + 1 = 8 * Lrow P y by omega] at hsp
    have hlow := cntGt_low hP hv hy (Φ := 8 * Lrow P y - 1) (by omega)
    omega

/-- **The stacks of the frame and the present signals cover the main interval.** -/
theorem main_cover {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) {y : Int}
    (hy : MainRow P y) {x : Int} (h1 : mLeft P y ≤ x) (h2 : x < mRight P y) :
    (∃ Φ, 8 * Lrow P y ≤ Φ ∧ Φ < 8 * Rrow P y - 1 ∧ xP P val Φ y ≤ x ∧
      x < xP P val Φ y + wid (fs P val Φ y)) ∨
    (∃ s, s ∈ signals P ∧ Present s y ∧ posS P val s y ≤ x ∧ x < posS P val s y + 27) := by
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  have key : ∀ k, 8 * Lrow P y + k ≤ 8 * Rrow P y - 1 →
      x < (if 8 * Lrow P y + k < 8 * Rrow P y - 1 then xP P val (8 * Lrow P y + k) y
        else mRight P y) →
      (∃ Φ, 8 * Lrow P y ≤ Φ ∧ Φ < 8 * Rrow P y - 1 ∧ xP P val Φ y ≤ x ∧
        x < xP P val Φ y + wid (fs P val Φ y)) ∨
      (∃ s, s ∈ signals P ∧ Present s y ∧ posS P val s y ≤ x ∧ x < posS P val s y + 27) := by
    intro k
    induction k with
    | zero =>
      intro hk hx
      rw [Nat.add_zero, ite_eq_left (by omega), first_end hP hv hy] at hx
      right
      have hc := cntEq_le_one hP hv hy (8 * Lrow P y)
      have hpos : 0 < cntEq P val y (8 * Lrow P y) := by
        rcases Nat.eq_zero_or_pos (cntEq P val y (8 * Lrow P y)) with h | h
        · rw [h] at hx; omega
        · exact h
      obtain ⟨s, hs, hp, hn⟩ := exists_of_cntEq hpos
      have e := (posS_eq hP hv hs hy hp).1 (by omega)
      rw [hn] at e
      have hf := first_end hP hv hy
      refine ⟨s, hs, hp, ?_, ?_⟩ <;> omega
    | succ k ih =>
      intro hk hx
      have hn := next_end hP hv hy (Φ := 8 * Lrow P y + k) (by omega) (by omega)
      rw [show 8 * Lrow P y + k + 1 = 8 * Lrow P y + (k + 1) by omega] at hn
      rw [hn] at hx
      by_cases hlt : x < xP P val (8 * Lrow P y + k) y
      · apply ih (by omega)
        rw [ite_eq_left (by omega)]
        exact hlt
      · by_cases hlt2 : x < xP P val (8 * Lrow P y + k) y + wid (fs P val (8 * Lrow P y + k) y)
        · left
          exact ⟨8 * Lrow P y + k, by omega, by omega, by omega, hlt2⟩
        · right
          have hc := cntEq_le_one hP hv hy (8 * Lrow P y + (k + 1))
          have hpos : 0 < cntEq P val y (8 * Lrow P y + (k + 1)) := by
            rcases Nat.eq_zero_or_pos (cntEq P val y (8 * Lrow P y + (k + 1))) with h | h
            · rw [h] at hx; omega
            · exact h
          obtain ⟨s, hs, hp, hnx⟩ := exists_of_cntEq hpos
          obtain ⟨e1, e2⟩ := posS_eq hP hv hs hy hp
          have hn' := next_end hP hv hy (Φ := 8 * Lrow P y + k) (by omega) (by omega)
          rw [show 8 * Lrow P y + k + 1 = 8 * Lrow P y + (k + 1) by omega] at hn'
          refine ⟨s, hs, hp, ?_⟩
          by_cases hin : 8 * Lrow P y + (k + 1) < 8 * Rrow P y - 1
          · rw [ite_eq_left hin] at hn'
            rw [e1 (by omega), hnx]
            omega
          · rw [ite_eq_right hin] at hn'
            rw [e2 (by omega)]
            omega
  apply key (8 * Rrow P y - 1 - 8 * Lrow P y) (by omega)
  rw [ite_eq_right (by omega)]
  exact h2

/-- **Two places of the frame do not overlap.** -/
theorem main_disj_pp {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {y : Int} (hy : MainRow P y) {Φ Φ' : Nat} (h1 : 8 * Lrow P y ≤ Φ) (h : Φ < Φ')
    (h2 : Φ' < 8 * Rrow P y - 1) :
    xP P val Φ y + wid (fs P val Φ y) ≤ xP P val Φ' y := by
  rw [xP_eq hP hv hy h1 (by omega), xP_eq hP hv hy (by omega) h2]
  have := wP_mono P val y h
  have hc : cntGt P val y Φ' ≤ cntGt P val y Φ := by
    unfold cntGt
    apply countP_decide_mono
    intro s _ h'
    exact ⟨h'.1, by omega⟩
  omega

/-- **A place of the frame and a present signal do not overlap.** -/
theorem main_disj_ps {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {y : Int} (hy : MainRow P y) {Φ : Nat} (h1 : 8 * Lrow P y ≤ Φ) (h2 : Φ < 8 * Rrow P y - 1)
    {s : Signal} (hs : s ∈ signals P) (hp : Present s y) :
    xP P val Φ y + wid (fs P val Φ y) ≤ posS P val s y ∨ posS P val s y + 27 ≤ xP P val Φ y := by
  obtain ⟨b1, b2, b3⟩ := nx_bounds hP hv hs hy hp
  obtain ⟨e1, e2⟩ := posS_eq hP hv hs hy hp
  have hLR := Lrow_lt_Rrow hP hy.1 hy.2
  rcases Nat.lt_or_ge Φ (nx P val s y) with hlt | hge
  · left
    rcases Nat.lt_or_ge (nx P val s y) (8 * Rrow P y - 1) with hin | hend
    · rw [e1 hin, xP_eq hP hv hy h1 h2, xP_eq hP hv hy b1 hin]
      have := wP_mono P val y hlt
      have := cntGt_ge (val := val) hs hp (Φ := Φ) (Φ' := nx P val s y) hlt (Nat.le_refl _)
        (by omega)
      omega
    · rw [e2 (by omega), xP_eq hP hv hy h1 h2, mRight_eq]
      have hw := wP_mono P val y (show Φ < 8 * Rrow P y - 2 + 1 by omega)
      have hw2 : wP P val Φ y + wid (fs P val Φ y) ≤ wP P val (8 * Rrow P y - 2) y +
          wid (fs P val (8 * Rrow P y - 2) y) := by
        rcases Nat.eq_or_lt_of_le (show Φ ≤ 8 * Rrow P y - 2 by omega) with he | hl
        · rw [he]; exact Int.le_refl _
        · have := wP_mono P val y hl
          have := wid_pos (fs P val (8 * Rrow P y - 2) y)
          omega
      rw [wP_last P val (by omega) y] at hw2
      have := cntGt_ge (val := val) hs hp (Φ := Φ) (Φ' := 8 * Rrow P y - 1) hlt (by omega)
        (by omega)
      have := cntGt_high hP hv hy
      omega
  · right
    have hin : nx P val s y < 8 * Rrow P y - 1 := by omega
    rw [e1 hin]
    rcases Nat.eq_or_lt_of_le hge with he | hl
    · rw [← he]; omega
    · have := main_disj_pp hP hv hy b1 hl h2
      have := wid_pos (fs P val (nx P val s y) y)
      omega

/-- **Two present signals do not overlap.** -/
theorem main_disj_ss {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {y : Int} (hy : MainRow P y) {s s' : Signal} (hs : s ∈ signals P) (hs' : s' ∈ signals P)
    (hne : s ≠ s') (hp : Present s y) (hp' : Present s' y) :
    posS P val s y + 27 ≤ posS P val s' y ∨ posS P val s' y + 27 ≤ posS P val s y := by
  have hn := nx_ne hP hv hs hs' hne hy hp hp'
  have aux : ∀ (a b : Signal), a ∈ signals P → b ∈ signals P → Present a y → Present b y →
      nx P val a y < nx P val b y → posS P val a y + 27 ≤ posS P val b y := by
    intro a b ha hb hpa hpb hlt
    obtain ⟨a1, a2, a3⟩ := nx_bounds hP hv ha hy hpa
    obtain ⟨b1, b2, b3⟩ := nx_bounds hP hv hb hy hpb
    have hin : nx P val a y < 8 * Rrow P y - 1 := by omega
    rw [(posS_eq hP hv ha hy hpa).1 hin]
    have hd := main_disj_ps hP hv hy a1 hin hb hpb
    have hw := wid_pos (fs P val (nx P val a y) y)
    rcases hd with hd | hd
    · omega
    · -- the signal `b` would stand before the next place of `a`
      exfalso
      rcases Nat.lt_or_ge (nx P val b y) (8 * Rrow P y - 1) with hin' | hend
      · rw [(posS_eq hP hv hb hy hpb).1 hin'] at hd
        have := main_disj_pp hP hv hy a1 hlt hin'
        omega
      · rw [(posS_eq hP hv hb hy hpb).2 (by omega)] at hd
        have := main_in_place hP hv hy a1 hin
        omega
  rcases Nat.lt_or_gt_of_ne hn with h | h
  · exact Or.inl (aux s s' hs hs' hp hp' h)
  · exact Or.inr (aux s' s hs' hs hp' hp h)

end Tiling.Sq3.Complete
