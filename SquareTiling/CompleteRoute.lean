module

public import SquareTiling.CompleteTable
import Lean.Elab.Tactic.Omega

/-!
# The route of a signal

The places of a stored bit are numbered `0, …, 7` from left to right: the markers, with the
storage stack in its gap, and the bridge to the next stored bit at place `7`. Over all stored
bits, place `8 j + r` is place `r` of bit `j`. A signal passes the places of its route in
their order, on strictly increasing lines (`route_mono`), so the places that it has passed in a
row form an initial segment of its route (`progress_iff`).

A signal passes a stored bit after the bit has joined the main part and before it is split off
(`join_lt_PL`, `PL_lt_split`); it enters before its first place and leaves after its last
(`entry_lt_PL`, `PL_lt_exit`). Of two signals, the later one passes a stack of a stored bit only
after the earlier one has passed this bit, the bridge after it, and the marker `0` of the next
bit (`sep_PL`).
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-! ## Places -/

theorem stackAt_eq (r g : Nat) (hg : g ≤ 4) (hr : r ≤ 7) :
    (r ≤ g → stackAt r g = r) ∧ (r = g + 1 → stackAt r g = 7) ∧
      (g + 2 ≤ r → r ≤ 6 → stackAt r g = r - 1) ∧ (r = 7 → stackAt r g = 6) := by
  unfold stackAt
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_left h]

theorem stackAt_lt (r g : Nat) (hr : r ≤ 7) : stackAt r g < 8 := by
  unfold stackAt
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- The column of the stack at place `r` relative to the left end of its bit: the storage
stack is `1446` columns narrower than a marker. -/
theorem off_stackAt (r g : Nat) (hg : g ≤ 4) (hr : r ≤ 7) :
    off (stackAt r g) g = 2126 * r - (if g + 2 ≤ r then 1446 else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := stackAt_eq r g hg hr
  unfold off
  rcases Nat.lt_or_ge g r with hlt | hge
  · by_cases hr1 : r = g + 1
    · rw [h2 hr1, ite_eq_left rfl, ite_eq_right (by omega)]
      omega
    · by_cases hr7 : r = 7
      · rw [h4 hr7, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega)]
        omega
      · rw [h3 (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left (by omega), ite_eq_left (by omega)]
        omega
  · rw [h1 hge, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    omega

theorem wid_stackAt (r g : Nat) (hg : g ≤ 4) (hr : r ≤ 7) :
    wid (stackAt r g) = if r = g + 1 then 680 else 2126 := by
  obtain ⟨h1, h2, h3, h4⟩ := stackAt_eq r g hg hr
  unfold wid
  by_cases hr1 : r = g + 1
  · rw [h2 hr1, ite_eq_left rfl, ite_eq_left hr1]
  · rw [ite_eq_right hr1]
    rcases Nat.lt_or_ge g r with hlt | hge
    · by_cases hr7 : r = 7
      · rw [h4 hr7]; rfl
      · rw [h3 (by omega) (by omega), ite_eq_right (by omega)]
    · rw [h1 hge, ite_eq_right (by omega)]

/-- The place of the stack `q` of a stored bit whose storage stack stands in the gap `g`. -/
def rankOf (q g : Nat) : Nat := if q = 7 then g + 1 else if q = 6 then 7 else if q ≤ g then q else q + 1

theorem stackAt_rankOf (q g : Nat) (hg : g ≤ 4) (hq : q < 8) : stackAt (rankOf q g) g = q := by
  unfold rankOf
  by_cases h7 : q = 7
  · rw [ite_eq_left h7]
    exact (stackAt_eq (g + 1) g hg (by omega)).2.1 rfl |>.trans h7.symm
  · rw [ite_eq_right h7]
    by_cases h6 : q = 6
    · rw [ite_eq_left h6, (stackAt_eq 7 g hg (by omega)).2.2.2 rfl, h6]
    · rw [ite_eq_right h6]
      by_cases hle : q ≤ g
      · rw [ite_eq_left hle, (stackAt_eq q g hg (by omega)).1 hle]
      · rw [ite_eq_right hle, (stackAt_eq (q + 1) g hg (by omega)).2.2.1 (by omega) (by omega)]
        omega

theorem rankOf_le (q g : Nat) (hg : g ≤ 4) (hq : q < 8) (hq6 : q ≠ 6) : rankOf q g ≤ 6 := by
  unfold rankOf
  by_cases h7 : q = 7
  · rw [ite_eq_left h7]; omega
  · rw [ite_eq_right h7, ite_eq_right hq6]
    by_cases hle : q ≤ g
    · rw [ite_eq_left hle]; omega
    · rw [ite_eq_right hle]; omega

/-! ## The order of the passing lines along the route -/

/-- The line on which a signal passes the place `Φ` of its route. -/
def PLat (P : Plan) (val : Nat → Bool) (s : Signal) (Φ : Nat) : Int :=
  PL P val s (Φ / 8) (routeStack P val s Φ)

theorem place_step {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {j : Nat} (hlo : s.lo ≤ j) (hhi : j < s.hi) {r : Nat}
    (hr : r < 7) :
    PL P val s j (stackAt r (gapPass P val s j)) <
      PL P val s j (stackAt (r + 1) (gapPass P val s j)) := by
  have hg := gapPass_le P val s j
  obtain ⟨d0, d1, d2, d3, d4, d5, d6⟩ := dq_vals
  obtain ⟨a1, a2, a3, a4⟩ := stackAt_eq r (gapPass P val s j) hg (by omega)
  obtain ⟨b1, b2, b3, b4⟩ := stackAt_eq (r + 1) (gapPass P val s j) hg (by omega)
  rcases Nat.lt_trichotomy r (gapPass P val s j) with hlt | heq | hgt
  · rw [a1 (by omega), b1 (by omega), PL_marker P val s j r (by omega),
      PL_marker P val s j (r + 1) (by omega), units_low P val s j r (by omega) (by omega),
      units_low P val s j (r + 1) (by omega) (by omega)]
    have := dq_step r (by omega)
    unfold lam
    omega
  · rw [a1 (by omega), b2 (by omega), PL_marker P val s j r (by omega),
      units_low P val s j r (by omega) (by omega), PL_storage, ← heq]
    exact (fAfter_bounds _ _).1
  · by_cases hr1 : r = gapPass P val s j + 1
    · rw [a2 hr1, b3 (by omega) (by omega), show r + 1 - 1 = gapPass P val s j + 1 by omega]
      exact storage_before_next hP hv hs hlo hhi
    · by_cases hr6 : r = 6
      · subst hr6
        rw [a3 (by omega) (by omega), b4 rfl, PL_marker P val s j _ (by omega),
          PL_marker P val s j 6 (by omega)]
        have hu := units_mono P val s j (show 6 - 1 ≤ 6 by omega) (Nat.le_refl 6)
        unfold lam
        rw [show 6 - 1 = 5 from rfl] at hu ⊢
        rw [d5, d6]
        omega
      · rw [a3 (by omega) (by omega), b3 (by omega) (by omega), PL_marker P val s j _ (by omega),
          PL_marker P val s j _ (by omega)]
        have := units_mono P val s j (show r - 1 ≤ r + 1 - 1 by omega) (by omega)
        have := dq_step (r - 1) (by omega)
        rw [show r - 1 + 1 = r + 1 - 1 by omega] at this
        unfold lam
        omega

/-- **A signal passes the places of its route on strictly increasing lines.** -/
theorem route_step {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {Φ : Nat} (h1 : 8 * s.lo ≤ Φ) (h2 : Φ + 1 < 8 * s.hi - 1) :
    PLat P val s Φ < PLat P val s (Φ + 1) := by
  unfold PLat routeStack
  rcases Nat.lt_or_ge (Φ % 8) 7 with hr | hr
  · have e1 : (Φ + 1) / 8 = Φ / 8 := by omega
    have e2 : (Φ + 1) % 8 = Φ % 8 + 1 := by omega
    rw [e1, e2]
    exact place_step hP hv hs (by omega) (by omega) hr
  · have e1 : (Φ + 1) / 8 = Φ / 8 + 1 := by omega
    have e2 : (Φ + 1) % 8 = 0 := by omega
    have e3 : Φ % 8 = 7 := by omega
    rw [e1, e2, e3]
    have hg := gapPass_le P val s (Φ / 8)
    have hg' := gapPass_le P val s (Φ / 8 + 1)
    rw [(stackAt_eq 7 _ hg (by omega)).2.2.2 rfl, (stackAt_eq 0 _ hg' (by omega)).1 (by omega),
      PL_marker P val s _ 6 (by omega), PL_marker P val s _ 0 (by omega), units_zero,
      units_bridge hs]
    obtain ⟨d0, _, _, _, _, _, d6⟩ := dq_vals
    unfold lam
    rw [d0, d6]
    omega

theorem route_mono {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {Φ Φ' : Nat} (h1 : 8 * s.lo ≤ Φ) (h : Φ < Φ')
    (h2 : Φ' < 8 * s.hi - 1) : PLat P val s Φ < PLat P val s Φ' := by
  induction Φ' with
  | zero => omega
  | succ Φ' ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he | hlt
    · rw [← he]; exact route_step hP hv hs h1 (by omega)
    · exact Int.lt_trans (ih hlt (by omega)) (route_step hP hv hs (by omega) h2)

/-- **The places that a signal has passed form an initial segment of its route.** -/
theorem progress_iff {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) (y : Int) {Φ : Nat} (h1 : 8 * s.lo ≤ Φ)
    (h2 : Φ < 8 * s.hi - 1) :
    PLat P val s Φ ≤ y ↔ Φ < 8 * s.lo + progress P val s y := by
  have hsort : (List.range' (8 * s.lo) (8 * s.hi - 1 - 8 * s.lo)).Pairwise
      (fun a b => PLat P val s a < PLat P val s b) := by
    apply (List.pairwise_lt_range' (s := 8 * s.lo) (n := 8 * s.hi - 1 - 8 * s.lo)).imp_of_mem
    intro a b ha hb hab
    rw [List.mem_range'_1] at ha hb
    exact route_mono hP hv hs (by omega) hab (by omega)
  have hk := List.getElem?_range' (s := 8 * s.lo) (step := 1)
    (n := 8 * s.hi - 1 - 8 * s.lo) (i := Φ - 8 * s.lo) (by omega)
  rw [show 8 * s.lo + 1 * (Φ - 8 * s.lo) = Φ by omega] at hk
  have := countP_sorted (PLat P val s) y _ hsort (Φ - 8 * s.lo) Φ hk
  unfold progress
  constructor
  · intro h
    have := this.mpr h
    unfold PLat at this
    omega
  · intro h
    apply this.mp
    unfold PLat
    omega

theorem progress_le (P : Plan) (val : Nat → Bool) (s : Signal) (y : Int) :
    progress P val s y ≤ 8 * s.hi - 1 - 8 * s.lo := by
  unfold progress
  have := List.countP_le_length (p := fun Φ => decide (PL P val s (Φ / 8)
    (routeStack P val s Φ) ≤ y)) (l := List.range' (8 * s.lo) (8 * s.hi - 1 - 8 * s.lo))
  rw [List.length_range'] at this
  exact this

/-! ## Bounds of the passing lines in a stored bit -/

theorem PL_lower (P : Plan) (val : Nat → Bool) (s : Signal) (j q : Nat) (hq : q < 8) :
    lam j 0 s.level ≤ PL P val s j q := by
  have d0 : dq 0 = 0 := by decide
  by_cases h7 : q = 7
  · subst h7
    rw [PL_storage]
    have hf := (fAfter_bounds (lam j (gapPass P val s j) (s.level + 27 * units0 P val s j))
      (firstC P j + 680 * ((11 * (20 * s.level - firstC P j)) % 27))).1
    have hd := (dq_bounds (gapPass P val s j)).1
    have hl : lam j 0 s.level ≤ lam j (gapPass P val s j) (s.level + 27 * units0 P val s j) := by
      unfold lam
      rw [d0]
      omega
    omega
  · rw [PL_marker P val s j q h7]
    have := (dq_bounds q).1
    unfold lam
    rw [d0]
    omega

/-- The passing line of the place `r ≤ 6` of bit `j` lies between the passing lines of the
markers `0` and `5`. -/
theorem PL_within {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {j : Nat} (hlo : s.lo ≤ j) (hhi : j < s.hi) {q : Nat}
    (hq : q < 8) (hq6 : q ≠ 6) :
    PL P val s j 0 ≤ PL P val s j q ∧ PL P val s j q ≤ PL P val s j 5 := by
  have hg := gapPass_le P val s j
  have hr := rankOf_le q (gapPass P val s j) hg hq hq6
  have hsq := stackAt_rankOf q (gapPass P val s j) hg hq
  have hj0 : PLat P val s (8 * j) = PL P val s j 0 := by
    unfold PLat routeStack
    rw [show 8 * j / 8 = j by omega, show 8 * j % 8 = 0 by omega,
      (stackAt_eq 0 _ hg (by omega)).1 (by omega)]
  have hj5 : PLat P val s (8 * j + 6) = PL P val s j 5 := by
    unfold PLat routeStack
    rw [show (8 * j + 6) / 8 = j by omega, show (8 * j + 6) % 8 = 6 by omega,
      (stackAt_eq 6 _ hg (by omega)).2.2.1 (by omega) (by omega)]
  have hjq : PLat P val s (8 * j + rankOf q (gapPass P val s j)) = PL P val s j q := by
    unfold PLat routeStack
    rw [show (8 * j + rankOf q (gapPass P val s j)) / 8 = j by omega,
      show (8 * j + rankOf q (gapPass P val s j)) % 8 = rankOf q (gapPass P val s j) by omega,
      hsq]
  constructor
  · rw [← hj0, ← hjq]
    rcases Nat.eq_zero_or_pos (rankOf q (gapPass P val s j)) with h0 | h0
    · rw [h0]; exact Int.le_refl _
    · exact Int.le_of_lt (route_mono hP hv hs (by omega) (by omega) (by omega))
  · rw [← hj5, ← hjq]
    rcases Nat.eq_or_lt_of_le hr with h6 | h6
    · rw [h6]; exact Int.le_refl _
    · exact Int.le_of_lt (route_mono hP hv hs (by omega) (by omega) (by omega))

theorem PL_upper {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {j : Nat} (hlo : s.lo ≤ j) (hhi : j < s.hi) {q : Nat}
    (hq : q < 8) : PL P val s j q ≤ lam j 6 (s.level + 27 * s.allow) := by
  obtain ⟨_, _, _, _, _, d5, d6⟩ := dq_vals
  by_cases h6 : q = 6
  · subst h6
    rw [PL_marker P val s j 6 (by omega)]
    have := units_le_allow hP hv hs j 6
    unfold lam
    omega
  · have h := (PL_within hP hv hs hlo hhi hq h6).2
    rw [PL_marker P val s j 5 (by omega)] at h
    have := units_le_allow hP hv hs j 5
    unfold lam at h ⊢
    rw [d5] at h
    rw [d6]
    omega

theorem PL_le_five {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {j : Nat} (hlo : s.lo ≤ j) (hhi : j < s.hi) {q : Nat}
    (hq : q < 8) (hq6 : q ≠ 6) : PL P val s j q ≤ lam j 5 (s.level + 27 * s.allow) := by
  have h := (PL_within hP hv hs hlo hhi hq hq6).2
  rw [PL_marker P val s j 5 (by omega)] at h
  have := units_le_allow hP hv hs j 5
  unfold lam at h ⊢
  omega

/-! ## A signal passes a stored bit while the bit is in the main part -/

theorem level_ge_bC {P : Plan} (hP : Valid P) {s : Signal} (hs : s ∈ signals P) {j : Nat}
    (hlo : s.lo ≤ j) (hhi : j < s.hi) : bC P j + 220 ≤ s.level ∧
      s.level + 27 * s.allow ≤ bR P j + 321 := by
  rcases route_levels hP hs hlo hhi with ⟨ha, hb, hc, _, _, _⟩ | ⟨i, _, _, hb, hc, he, hf⟩
  · constructor <;> omega
  · constructor <;> omega

/-- **A signal passes a stored bit only after the bit has joined the main part.** -/
theorem join_lt_PL {P : Plan} (hP : Valid P) {s : Signal} (hs : s ∈ signals P) {j : Nat}
    (hlo : s.lo ≤ j) (hhi : j < s.hi) (val : Nat → Bool) {q : Nat} (hq : q < 8) :
    joinLine P (crt P j) < PL P val s j q := by
  have hj := route_bits hs hhi
  obtain ⟨_, c2, _⟩ := crt_spec P hj
  have h1 := (level_ge_bC hP hs hlo hhi).1
  have h2 := PL_lower P val s j q hq
  have d0 : dq 0 = 0 := by decide
  unfold joinLine
  unfold lam at h2
  unfold bC at h1
  rw [d0] at h2
  omega

/-- A signal passes the bridge after bit `j` only after bit `j + 1` has joined the main part. -/
theorem join_lt_PL_bridge {P : Plan} (hP : Valid P) {s : Signal} (hs : s ∈ signals P) {j : Nat}
    (hlo : s.lo ≤ j) (hhi : j + 1 < s.hi) (val : Nat → Bool) :
    joinLine P (crt P (j + 1)) < PL P val s j 6 := by
  have hj := route_bits hs hhi
  obtain ⟨_, c2, _⟩ := crt_spec P hj
  have h1 := (level_ge_bC hP hs (by omega) hhi).1
  rw [PL_marker P val s j 6 (by omega)]
  have d6 : dq 6 = 57348 := by decide
  unfold joinLine
  unfold lam
  unfold bC at h1
  rw [d6]
  omega

/-- **A signal passes a stored bit, and the bridge after it, before the bit is split off.** -/
theorem PL_lt_split {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {j : Nat} (hlo : s.lo ≤ j) (hhi : j < s.hi) {q : Nat}
    (hq : q < 8) : PL P val s j q < splitLine P (rmv P j) := by
  have hj := route_bits hs hhi
  obtain ⟨_, _, r3⟩ := rmv_spec P hP hj
  have h1 := (level_ge_bC hP hs hlo hhi).2
  have h2 := PL_upper hP hv hs hlo hhi hq
  have d6 : dq 6 = 57348 := by decide
  unfold splitLine
  unfold lam at h2
  unfold bR at h1
  rw [d6] at h2
  omega

theorem entry_lt_PL {P : Plan} {s : Signal} (val : Nat → Bool) {j : Nat} (hlo : s.lo ≤ j)
    {q : Nat} (hq : q < 8) : s.entry < PL P val s j q := by
  have h := PL_lower P val s j q hq
  have d0 : dq 0 = 0 := by decide
  unfold lam at h
  unfold Signal.entry
  rw [d0] at h
  omega

theorem PL_lt_exit {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {j : Nat} (hlo : s.lo ≤ j) (hhi : j < s.hi) {q : Nat}
    (hq : q < 8) (hq6 : q = 6 → j + 1 < s.hi) : PL P val s j q < s.exit := by
  by_cases h6 : q = 6
  · have h := PL_upper hP hv hs hlo hhi hq
    have hh := hq6 h6
    have d6 : dq 6 = 57348 := by decide
    unfold lam at h
    unfold Signal.exit
    rw [d6] at h
    omega
  · have h := PL_le_five hP hv hs hlo hhi hq h6
    have d5 : dq 5 = 55188 := by decide
    unfold lam at h
    unfold Signal.exit
    rw [d5] at h
    omega

/-! ## Separation of the signals -/

/-- **The later of two signals passes a stack of a stored bit only after the earlier one has
passed this bit and the bridge after it, and the marker `0` of the next bit.** -/
theorem sep_PL {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s s' : Signal} (hs : s ∈ signals P) (_hs' : s' ∈ signals P) (hlt : SigLt s s')
    {j₁ j₂ q₁ q₂ : Nat} (h1 : s.lo ≤ j₁) (h2 : j₁ < s.hi)
    (h3 : j₁ ≤ j₂ ∨ (j₁ = j₂ + 1 ∧ q₁ = 0)) (hq₁ : q₁ < 8) (hq₂ : q₂ < 8) :
    PL P val s j₁ q₁ < PL P val s' j₂ q₂ := by
  have b := PL_lower P val s' j₂ q₂ hq₂
  have d0 : dq 0 = 0 := by decide
  have d6 : dq 6 = 57348 := by decide
  unfold SigLt at hlt
  rcases h3 with h3 | ⟨h3, rfl⟩
  · have a := PL_upper hP hv hs h1 h2 hq₁
    unfold lam at a b
    rw [d6] at a
    rw [d0] at b
    omega
  · have hu := units_le_allow hP hv hs j₁ 0
    rw [PL_marker P val s j₁ 0 (by omega)]
    unfold lam at b ⊢
    rw [d0] at b ⊢
    omega

theorem sep_entry {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s s' : Signal} (hs : s ∈ signals P) (hlt : SigLt s s') {j : Nat} (h1 : s.lo ≤ j)
    (h2 : j < s.hi) (h3 : j ≤ s'.lo) {q : Nat} (hq : q < 8) : PL P val s j q < s'.entry := by
  have a := PL_upper hP hv hs h1 h2 hq
  have d6 : dq 6 = 57348 := by decide
  unfold SigLt at hlt
  unfold lam at a
  unfold Signal.entry
  rw [d6] at a
  omega

theorem sep_exit {P : Plan} {val : Nat → Bool} {s s' : Signal} (hlt : SigLt s s') {j : Nat}
    (h3 : s.hi ≤ j + 1) {q : Nat} (hq : q < 8) : s.exit < PL P val s' j q := by
  have b := PL_lower P val s' j q hq
  have d0 : dq 0 = 0 := by decide
  unfold SigLt at hlt
  unfold lam at b
  unfold Signal.exit
  rw [d0] at b
  omega

end Tiling.Sq3.Complete
