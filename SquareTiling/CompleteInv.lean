module

public import SquareTiling.CompletePartition
import Lean.Elab.Tactic.Omega

/-!
# The stacks move only on their own lines

The column of a stack of a bit changes between two rows only if its gap changes or a signal
passes it, and both happen on lines of the stack (`posB_step`).

The column of a signal changes between two rows if it passes a stack, which happens on its own
lines; otherwise it stands to the left of the same stack in both rows, and that stack does not
move: the gap of its bit is constant while the signal passes the bit, and no other signal passes
the stack, since two signals never wait at the same stack (`posS_step`). A signal that has
passed its whole route stands at the right end of the main interval, which does not move while
the signal waits for its exit line: no other signal leaves and no bit joins in between.
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-! ## Stacks of bits -/

theorem Ncnt_change (P : Plan) (val : Nat → Bool) (j q : Nat) (y : Int)
    (h : Ncnt P val j q y ≠ Ncnt P val j q (y - 1)) :
    ∃ s, s ∈ signals P ∧ s.lo ≤ j ∧ ¬ endsBefore s j q ∧ PL P val s j q = y := by
  apply Classical.byContradiction
  intro hn
  apply h
  unfold Ncnt
  apply countP_decide_congr
  intro s hs
  unfold passed
  constructor
  · rintro (hb | ⟨hlo, hpl⟩)
    · exact Or.inl hb
    · by_cases hb : endsBefore s j q
      · exact Or.inl hb
      · right
        refine ⟨hlo, ?_⟩
        have : PL P val s j q ≠ y := fun he => hn ⟨s, hs, hlo, hb, he⟩
        omega
  · rintro (hb | ⟨hlo, hpl⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨hlo, by omega⟩

/-- **A stack of a bit moves only on its own lines.** -/
theorem posB_step {P : Plan} (hP : Valid P) (val : Nat → Bool) {j q : Nat} (hst : isStack P j q)
    {y : Int} (h : posB P val j q y ≠ posB P val j q (y - 1)) :
    (y - firstB P j q) % hgt q = 0 := by
  obtain ⟨hj, hq, h6⟩ := hst
  by_cases ho : off q (gapAt P val j y) = off q (gapAt P val j (y - 1))
  · have hN : Ncnt P val j q y ≠ Ncnt P val j q (y - 1) := by
      intro e
      apply h
      unfold posB
      rw [ho, e]
    obtain ⟨s, _, _, _, hpl⟩ := Ncnt_change P val j q y hN
    have := PL_cong P val s hj h6
    rw [hpl] at this
    exact this
  · exact off_change hP val hj hq ho

/-! ## Signals -/

theorem rankOf_stackAt : ∀ r, r ≤ 7 → ∀ g, g ≤ 4 → rankOf (stackAt r g) g = r := by decide

theorem off_zero (g : Nat) : off 0 g = 0 := by
  unfold off; simp

theorem off_six (g : Nat) : off 6 g = 13436 := by
  unfold off; simp

/-- A signal that waits at a stack of its route waits at the stack of the frame at the same
place. -/
theorem route_frame {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) (y : Int) (hn : nx P val s y < 8 * s.hi - 1) :
    routeStack P val s (nx P val s y) = fs P val (nx P val s y) y := by
  unfold routeStack fs
  obtain ⟨n, hn'⟩ : ∃ n, nx P val s y = n := ⟨_, rfl⟩
  rw [hn'] at hn ⊢
  have b1 : 8 * s.lo ≤ n := by rw [← hn']; unfold nx; omega
  have hpi : ∀ Φ, 8 * s.lo ≤ Φ → Φ < 8 * s.hi - 1 → (PLat P val s Φ ≤ y ↔ Φ < n) := by
    intro Φ h1 h2
    rw [progress_iff hP hv hs y h1 h2, ← hn']
    rfl
  rcases Nat.eq_or_lt_of_le (Nat.zero_le (n % 8)) with h0 | h0
  · rw [← h0, (stackAt_eq 0 _ (gapPass_le P val s _) (by omega)).1 (by omega),
      (stackAt_eq 0 _ (gapAt_le P val _ y) (by omega)).1 (by omega)]
  · rcases Nat.eq_or_lt_of_le (show n % 8 ≤ 7 by omega) with h7 | h7
    · rw [h7, (stackAt_eq 7 _ (gapPass_le P val s _) (by omega)).2.2.2 rfl,
        (stackAt_eq 7 _ (gapAt_le P val _ y) (by omega)).2.2.2 rfl]
    · have hlo' : s.lo ≤ n / 8 := by omega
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

/-- The passing line of the last place of the route of a signal is its line at the marker `5`
of its last bit; the passing line of the first place of a bit is its line at the marker `0`. -/
theorem PLat_marker (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat) :
    PLat P val s (8 * j) = PL P val s j 0 ∧ PLat P val s (8 * j + 6) = PL P val s j 5 := by
  have hg := gapPass_le P val s j
  unfold PLat routeStack
  rw [show 8 * j / 8 = j by omega, show 8 * j % 8 = 0 by omega,
    show (8 * j + 6) / 8 = j by omega, show (8 * j + 6) % 8 = 6 by omega,
    (stackAt_eq 0 _ hg (by omega)).1 (by omega),
    (stackAt_eq 6 _ hg (by omega)).2.2.1 (by omega) (by omega)]
  exact ⟨rfl, rfl⟩

/-- **A signal moves only on its own lines.** -/
theorem posS_step {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {y : Int} (h1 : s.entry ≤ y - 1) (h2 : y < s.exit)
    (h : posS P val s y ≠ posS P val s (y - 1)) : (y - s.entry) % 27 = 0 := by
  apply Classical.byContradiction
  intro h3
  apply h
  have hlh := lo_lt_hi hP hs
  -- no passing line of the signal lies between the two rows
  have hprog : progress P val s y = progress P val s (y - 1) := by
    unfold progress
    apply countP_decide_congr
    intro Φ _
    have := PL_entry_cong P val s (Φ / 8) (routeStack P val s Φ)
    constructor
    · intro hle
      have hne : PL P val s (Φ / 8) (routeStack P val s Φ) ≠ y := by
        intro he; rw [he] at this; omega
      omega
    · intro hle; omega
  have hnx : nx P val s y = nx P val s (y - 1) := by unfold nx; rw [hprog]
  have hpy : Present s y := ⟨by omega, h2⟩
  have hpy' : Present s (y - 1) := ⟨h1, by omega⟩
  have hm' := present_main hP hs hpy'
  obtain ⟨n, hn⟩ : ∃ n, nx P val s (y - 1) = n := ⟨_, rfl⟩
  have hn0 : nx P val s y = n := by rw [hnx, hn]
  have hb1 : 8 * s.lo ≤ n := by rw [← hn]; unfold nx; omega
  have hb2 : n ≤ 8 * s.hi - 1 := by
    rw [← hn]; unfold nx; have := progress_le P val s (y - 1); omega
  unfold posS
  rw [hprog]
  rw [show 8 * s.lo + progress P val s (y - 1) = n from hn]
  by_cases hA : n < 8 * s.hi - 1
  · rw [ite_eq_left hA, ite_eq_left hA]
    congr 1
    -- the stack at which the signal waits
    have hlo : s.lo ≤ n / 8 := by omega
    have hhi : n / 8 < s.hi := by omega
    have hq := stackAt_lt (n % 8) (gapPass P val s (n / 8)) (by omega)
    have hrs : routeStack P val s n = stackAt (n % 8) (gapPass P val s (n / 8)) := rfl
    -- the signal has not passed the place `n` in row `y`
    have hnot : y < PLat P val s n := by
      apply Int.lt_of_not_ge
      intro hle
      have := (progress_iff hP hv hs y hb1 hA).mp hle
      unfold nx at hn0; omega
    unfold posB
    -- the gap
    have hoff : off (routeStack P val s n) (gapAt P val (n / 8) y) =
        off (routeStack P val s n) (gapAt P val (n / 8) (y - 1)) := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le (n % 8)) with h0 | h0
      · rw [hrs, ← h0, (stackAt_eq 0 _ (gapPass_le P val s _) (by omega)).1 (by omega),
          off_zero, off_zero]
      · rcases Nat.eq_or_lt_of_le (show n % 8 ≤ 7 by omega) with h7 | h7
        · rw [hrs, h7, (stackAt_eq 7 _ (gapPass_le P val s _) (by omega)).2.2.2 rfl,
            off_six, off_six]
        · obtain ⟨m0, m5⟩ := PLat_marker P val s (n / 8)
          have hp0 : PLat P val s (8 * (n / 8)) ≤ y - 1 :=
            (progress_iff hP hv hs (y - 1) (by omega) (by omega)).mpr (by unfold nx at hn; omega)
          have hp6 : y < PLat P val s (8 * (n / 8) + 6) := by
            rcases Nat.eq_or_lt_of_le (show n ≤ 8 * (n / 8) + 6 by omega) with he | he
            · rw [← he]; exact hnot
            · have := route_mono hP hv hs hb1 he (by omega)
              omega
          rw [m0] at hp0
          rw [m5] at hp6
          rw [window hP hv hs hlo hhi (by omega) hp6,
            window hP hv hs hlo hhi hp0 (by omega)]
    -- the number of signals that have passed the stack
    have hN : Ncnt P val (n / 8) (routeStack P val s n) y =
        Ncnt P val (n / 8) (routeStack P val s n) (y - 1) := by
      apply Classical.byContradiction
      intro hN
      obtain ⟨s', hs', hlo', heb', hpl'⟩ := Ncnt_change P val _ _ y hN
      have hpl : PLat P val s n = PL P val s (n / 8) (routeStack P val s n) := rfl
      by_cases hss : s' = s
      · subst hss; omega
      · rcases sig_order hs hs' (Ne.symm hss) with hlt | hlt
        · have := sep_PL hP hv hs hs' hlt hlo hhi (Or.inl (Nat.le_refl _)) hq hq
          rw [← hrs] at this
          omega
        · -- the other signal passes the stack in row `y`: both wait at it in row `y - 1`
          have hhi' : n / 8 < s'.hi := by
            unfold endsBefore at heb'; split at heb' <;> omega
          have h6' : routeStack P val s n = 6 → n / 8 + 1 < s'.hi := by
            intro e; unfold endsBefore at heb'; rw [ite_eq_left e] at heb'; omega
          have hg' := gapPass_le P val s' (n / 8)
          have hrq : routeStack P val s n < 8 := by rw [hrs]; exact hq
          obtain ⟨Φ', hΦ'⟩ : ∃ Φ', Φ' = 8 * (n / 8) + rankOf (routeStack P val s n)
              (gapPass P val s' (n / 8)) := ⟨_, rfl⟩
          have hrk := rankOf_lt (routeStack P val s n) _ hg' hrq
          have hdiv : Φ' / 8 = n / 8 := by omega
          have hmod : Φ' % 8 = rankOf (routeStack P val s n) (gapPass P val s' (n / 8)) := by
            omega
          have hrs' : routeStack P val s' Φ' = routeStack P val s n := by
            unfold routeStack
            rw [hdiv, hmod]
            exact stackAt_rankOf _ _ hg' hrq
          have hr1 : 8 * s'.lo ≤ Φ' := by omega
          have hr2 : Φ' < 8 * s'.hi - 1 := by
            by_cases e6 : routeStack P val s n = 6
            · have := h6' e6
              rw [hΦ', e6, show rankOf 6 (gapPass P val s' (n / 8)) = 7 from rfl]; omega
            · have := rankOf_le _ _ hg' hrq e6; omega
          have hPL' : PLat P val s' Φ' = y := by
            unfold PLat; rw [hdiv, hrs']; exact hpl'
          -- the other signal waits at `Φ'` in row `y - 1`
          have hnx' : nx P val s' (y - 1) = Φ' := by
            have hge : Φ' ≤ nx P val s' (y - 1) := by
              rcases Nat.eq_or_lt_of_le hr1 with he | he
              · rw [← he]; unfold nx; omega
              · have hm1 := route_mono hP hv hs' (Φ := Φ' - 1) (by omega) (by omega) hr2
                rw [hPL'] at hm1
                have := (progress_iff hP hv hs' (y - 1) (Φ := Φ' - 1) (by omega)
                  (by omega)).mp (by omega)
                unfold nx; omega
            have hlt' : ¬ Φ' < nx P val s' (y - 1) := by
              intro hc
              have := (progress_iff hP hv hs' (y - 1) hr1 hr2).mpr (by unfold nx at hc; omega)
              omega
            omega
          have hpy2 : Present s' (y - 1) := by
            have e1 := entry_lt_PL (P := P) val hlo' hrq
            have e2 := PL_lt_exit hP hv hs' hlo' hhi' hrq h6'
            exact ⟨by omega, by omega⟩
          -- both wait at the same stack of the frame, hence at the same place
          have f1 := route_frame hP hv hs (y - 1) (by rw [hn]; exact hA)
          have f2 := route_frame hP hv hs' (y - 1) (by rw [hnx']; exact hr2)
          rw [hn] at f1
          rw [hnx', hrs'] at f2
          have hsame : n = Φ' := by
            have k1 : fs P val n (y - 1) = fs P val Φ' (y - 1) := by rw [← f1, ← f2]
            unfold fs at k1
            rw [hdiv] at k1
            have := congrArg (fun r => rankOf r (gapAt P val (n / 8) (y - 1))) k1
            have hga := gapAt_le P val (n / 8) (y - 1)
            rw [rankOf_stackAt (n % 8) (by omega) _ hga,
              rankOf_stackAt (Φ' % 8) (by omega) _ hga] at this
            omega
          exact nx_ne hP hv hs hs' (Ne.symm hss) hm' hpy' hpy2 (by rw [hn, hnx', hsame])
    rw [hoff, hN]
  · rw [ite_eq_right hA, ite_eq_right hA]
    have hend : n = 8 * s.hi - 1 := by omega
    -- no other signal leaves in row `y`
    have hlast : PL P val s (s.hi - 1) 5 ≤ y - 1 := by
      have := (progress_iff hP hv hs (y - 1) (Φ := 8 * (s.hi - 1) + 6) (by omega)
        (by omega)).mpr (by unfold nx at hn; omega)
      rw [(PLat_marker P val s (s.hi - 1)).2] at this
      exact this
    have hout : nOut P y = nOut P (y - 1) := by
      apply nOut_stable
      intro s' hs' he
      by_cases hss : s' = s
      · subst hss; omega
      · rcases sig_order hs hs' (Ne.symm hss) with hlt | hlt
        · have := exit_lt_of_sigLt hlt; omega
        · have := sep_exit (P := P) (val := val) hlt (j := s.hi - 1) (by have := hlt.2.2; omega)
            (q := 5) (by decide)
          omega
    -- no bit joins in row `y`
    have hR : Rrow P y = Rrow P (y - 1) := by
      have hmono := Rrow_mono P (show y - 1 ≤ y by omega)
      have hr := (present_route hP hs hpy).2
      have hle : s.hi ≤ Rrow P (y - 1) := by
        apply Nat.le_of_not_lt
        intro hlt
        have hr' := (present_route hP hs hpy').1
        have hLR := Lrow_lt_Rrow hP hm'.1 hm'.2
        have hjn : Rrow P (y - 1) < nbits P := route_bits hs hlt
        have hp0 : PLat P val s (8 * Rrow P (y - 1)) ≤ y - 1 :=
          (progress_iff hP hv hs (y - 1) (by omega) (by omega)).mpr (by unfold nx at hn; omega)
        rw [(PLat_marker P val s _).1] at hp0
        have := join_lt_PL hP hs (j := Rrow P (y - 1)) (by omega) hlt val (q := 0) (by decide)
        have := lt_joinLine_crt (P := P) (y := y - 1) (Nat.le_refl _) hjn
        omega
      omega
    unfold mRight
    rw [hout, hR]

end Tiling.Sq3.Complete
