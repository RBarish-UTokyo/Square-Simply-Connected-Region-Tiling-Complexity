module

public import SquareTiling.CompleteUnits
import Lean.Elab.Tactic.Omega

/-!
# The levels on which the signals pass a stored bit

Let stored bit `j` be created by the step with base level `T` and removed by the step with
base level `T'`. The signals whose route contains the bit are the guards of the steps in
between, on single levels from `T + 356` to `T' + 184` that are congruent to `14` or `16`
modulo `170`, and the signals of the steps from the creating to the removing step, which pass
the bit on levels from `220` to `321` above the base level of their step (`route_levels`).
A signal that passes the marker `0` of the bit on the level `v` passes its marker `5` on a line
that lies above the line of the marker `0` on the level `v + 26`. The storage stack changes its
gap on lines of the markers `1` to `4`, which lie between the lines of the marker `0` on the
levels `W` and `W + 1` for `W = T + 182`, `T + 213`, `T + 348`, `T + 388` and
`W = T' + 178`, `T' + 218`, `T' + 352`, `T' + 383`. A signal that passes the markers `0` and
`5` of the bit on the levels `v` and `v'` has `W < v` or `v' + 26 ≤ W` for each of these
levels. Hence the gap of the storage stack does not change while a signal passes the bit
(`window`).

While a signal passes the bit, the storage stack stands in an outer gap, except for the
signals of the creating and of the removing step, the first guard after the creating step at
a bit on the right, and the last guard of the removing step at a bit on the left. In these
cases the residues of the table of local levels show that the first common line of the
signal and the storage stack after the marker before the stack lies before the next marker,
unless the signal gains an extra unit there (`storage_before_next`).
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

theorem dq_vals : dq 0 = 0 ∧ dq 1 = 18387 ∧ dq 2 = 27567 ∧ dq 3 = 27621 ∧ dq 4 = 36801 ∧
    dq 5 = 55188 ∧ dq 6 = 57348 := by decide

theorem dq_step (q : Nat) (hq : q < 6) : dq q + 54 ≤ dq (q + 1) := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem dq_outer (q : Nat) (hq : q = 0 ∨ q = 4) : dq q + 18387 = dq (q + 1) := by
  rcases hq with rfl | rfl <;> decide

theorem route_bits {P : Plan} {s : Signal} (hs : s ∈ signals P) {j : Nat} (hhi : j < s.hi) :
    j < nbits P := by
  unfold nbits
  rcases sig_cases hs with ⟨k, hk, _, _, _, _, a5⟩ | ⟨i, hi, _, _, _, a5, _⟩
  · have := Rb_mono P (show k + 1 ≤ P.length by omega); omega
  · have := Rb_mono P (show i + 1 ≤ P.length by omega); omega

theorem cls_crt (P : Plan) {j : Nat} (hj : j < nbits P) : cls P j = tagAt P (crt P j) := by
  obtain ⟨h1, h2, h3⟩ := crt_spec P hj
  exact cls_eq_tag P (crt P j) j h1 h2 h3

theorem cls_rmv {P : Plan} (hP : Valid P) {j : Nat} (hj : j < nbits P) :
    cls P j + tagAt P (rmv P j) = 1 := by
  obtain ⟨h1, h2, h3⟩ := rmv_spec P hP hj
  exact hP.classes (rmv P j) j h1 h2 h3

theorem firstC_eq (P : Plan) {j : Nat} (hj : j < nbits P) :
    firstC P j = (bC P j + 20) * 2126 + 57402 * j + 57467 := by
  obtain ⟨_, h2, _⟩ := crt_spec P hj
  unfold firstC upperTop bC slotTop
  simp only [ite_true]
  omega

theorem crt_lt_rmv {P : Plan} (hP : Valid P) {j : Nat} (hj : j < nbits P) : crt P j < rmv P j := by
  obtain ⟨c1, c2, c3⟩ := crt_spec P hj
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP hj
  apply Nat.lt_of_not_ge
  intro hge
  have h1 := Lb_mono P (show rmv P j + 1 ≤ crt P j + 1 by omega)
  have h2 := hP.fits (crt P j) c1
  have h3 := Lb_le_Rb hP (show crt P j ≤ P.length by omega)
  -- the bit is removed before it is created
  have h4 : Lb P (crt P j + 1) ≤ Rb P (crt P j) := h2
  omega

/-! ## The levels of the signals at a stored bit -/

/-- **The levels on which the signals pass a stored bit.** A guard passes the bit on a single
level between `T + 356` and `T' + 184`, congruent to `14` or `16` modulo `170`; it is
`T + 356` or at least `T + 524`, and `T' + 184` or at most `T' + 14`. A signal of a step
passes it on levels from `220` to `321` above the base level of its step, which is `T`, `T'`,
or at least `850` levels away from both. -/
theorem route_levels {P : Plan} (hP : Valid P) {s : Signal} (hs : s ∈ signals P) {j : Nat}
    (hlo : s.lo ≤ j) (hhi : j < s.hi) :
    (s.allow = 0 ∧ bC P j + 356 ≤ s.level ∧ s.level ≤ bR P j + 184 ∧
      (s.level % 170 = 14 ∨ s.level % 170 = 16) ∧
      (s.level = bC P j + 356 ∨ bC P j + 524 ≤ s.level) ∧
      (s.level = bR P j + 184 ∨ s.level ≤ bR P j + 14)) ∨
    (∃ i, crt P j ≤ i ∧ i ≤ rmv P j ∧ base P i + 220 ≤ s.level ∧
      s.level + 27 * s.allow ≤ base P i + 321 ∧
      (i = crt P j ∧ (base P i : Int) = bC P j ∨ bC P j + 850 ≤ base P i) ∧
      (i = rmv P j ∧ (base P i : Int) = bR P j ∨ base P i + 850 ≤ bR P j)) := by
  have hj := route_bits hs hhi
  obtain ⟨c1, c2, c3⟩ := crt_spec P hj
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP hj
  obtain ⟨i, hi, h | h⟩ := mem_signals.mp hs
  · left
    obtain ⟨e, he, rfl⟩ := mem_guards.mp h
    cases i with
    | zero => simp [nGuards] at he
    | succ k =>
      have hb := guard_level_bounds P k e he
      have hlo' : Lb P (k + 1) ≤ j := hlo
      have hhi' : j < Rb P (k + 1) := hhi
      have hck : crt P j ≤ k := by
        apply Nat.le_of_not_gt
        intro hgt
        have := Rb_mono P (show k + 1 ≤ crt P j by omega)
        omega
      have hrk : k + 1 ≤ rmv P j := by
        apply Nat.le_of_not_gt
        intro hgt
        have := Lb_mono P (show rmv P j + 1 ≤ k + 1 by omega)
        omega
      have hbc := base_mono P hck
      have hbr := base_mono P hrk
      have hmod : (guard P (k + 1) e).level % 170 = 14 ∨
          (guard P (k + 1) e).level % 170 = 16 := by
        have hbk : base P k % 170 = 0 := by unfold base; omega
        cases e with
        | zero => rw [guard_level_zero]; omega
        | succ e => rw [guard_level_succ]; omega
      have h79 : (guard P (k + 1) e).level = bC P j + 356 ∨
          bC P j + 524 ≤ (guard P (k + 1) e).level := by
        unfold bC
        rcases Nat.eq_or_lt_of_le hck with heq | hlt
        · rw [heq]
          cases e with
          | zero => left; rw [guard_level_zero]; omega
          | succ e => right; rw [guard_level_succ]; omega
        · right
          have := base_lt P hlt
          omega
      have h39 : (guard P (k + 1) e).level = bR P j + 184 ∨
          (guard P (k + 1) e).level ≤ bR P j + 14 := by
        unfold bR
        rcases Nat.eq_or_lt_of_le hrk with heq | hlt
        · rw [← heq]
          rcases Nat.lt_or_ge (e + 1) (nGuards P (k + 1)) with hl | hl
          · right; have := hb.2.2.2 hl; omega
          · left; have := hb.2.2.1 (by omega); omega
        · right
          have := base_lt P hlt
          omega
      refine ⟨rfl, ?_, ?_, hmod, h79, h39⟩
      · unfold bC; omega
      · unfold bR; omega
  · right
    have hb := stepSigs_bounds h
    have hci : crt P j ≤ i := by
      apply Nat.le_of_not_gt
      intro hgt
      have := Rb_mono P (show i + 1 ≤ crt P j by omega)
      omega
    have hri : i ≤ rmv P j := by
      apply Nat.le_of_not_gt
      intro hgt
      have := Lb_mono P (show rmv P j + 1 ≤ i by omega)
      omega
    refine ⟨i, hci, hri, hb.1, hb.2.1, ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le hci with heq | hlt
      · left; exact ⟨heq.symm, by unfold bC; rw [heq]⟩
      · right; unfold bC; have := base_lt P hlt; omega
    · rcases Nat.eq_or_lt_of_le hri with heq | hlt
      · left; exact ⟨heq, by unfold bR; rw [heq]⟩
      · right; unfold bR; have := base_lt P hlt; omega

/-! ## The gap of the storage stack on a level -/

/-- The line of the marker `0` on the level `v` lies above the line of the marker `d` on the
level `V` exactly if `v ≤ V + c`, where `c` is the integral part of `dq d / 2126`. -/
theorem lam_lt_lam_iff (j : Nat) (v V c : Int) (d : Nat) (hd : c * 2126 < dq d)
    (hd' : dq d < (c + 1) * 2126) : lam j 0 v < lam j d V ↔ v ≤ V + c := by
  have h0 : dq 0 = 0 := by decide
  unfold lam
  rw [h0]
  constructor <;> intro h <;> omega

theorem bC_mod (P : Plan) (j : Nat) : bC P j % 170 = 0 := by
  unfold bC base; omega

theorem bR_mod (P : Plan) (j : Nat) : bR P j % 170 = 0 := by
  unfold bR base; omega

/-- The gap of the storage stack of bit `j` in the row of the line of its marker `0` on the
level `v`. -/
theorem gapAt_lam (P : Plan) (val : Nat → Bool) (j : Nat) (v : Int) :
    gapAt P val j (lam j 0 v) =
      if isRight P val j = true then
        (if v ≤ bC P j + 213 then 2 else if v ≤ bC P j + 388 then 3
         else if v ≤ bR P j + 218 then 4 else if v ≤ bR P j + 383 then 3 else 2)
      else
        (if v ≤ bC P j + 182 then 2 else if v ≤ bC P j + 348 then 1
         else if v ≤ bR P j + 178 then 0 else if v ≤ bR P j + 352 then 1 else 2) := by
  obtain ⟨_, d1, d2, d3, d4, _, _⟩ := dq_vals
  unfold gapAt chg1 chg2 chg3 chg4 gIn gOut
  cases isRight P val j
  · simp only [Bool.false_eq_true, ite_false,
      lam_lt_lam_iff j v (bC P j + 170) 12 2 (by omega) (by omega),
      lam_lt_lam_iff j v (bC P j + 340) 8 1 (by omega) (by omega),
      lam_lt_lam_iff j v (bR P j + 170) 8 1 (by omega) (by omega),
      lam_lt_lam_iff j v (bR P j + 340) 12 2 (by omega) (by omega),
      show bC P j + 170 + 12 = bC P j + 182 by omega,
      show bC P j + 340 + 8 = bC P j + 348 by omega,
      show bR P j + 170 + 8 = bR P j + 178 by omega,
      show bR P j + 340 + 12 = bR P j + 352 by omega]
  · simp only [ite_true,
      lam_lt_lam_iff j v (bC P j + 201) 12 3 (by omega) (by omega),
      lam_lt_lam_iff j v (bC P j + 371) 17 4 (by omega) (by omega),
      lam_lt_lam_iff j v (bR P j + 201) 17 4 (by omega) (by omega),
      lam_lt_lam_iff j v (bR P j + 371) 12 3 (by omega) (by omega),
      show bC P j + 201 + 12 = bC P j + 213 by omega,
      show bC P j + 371 + 17 = bC P j + 388 by omega,
      show bR P j + 201 + 17 = bR P j + 218 by omega,
      show bR P j + 371 + 12 = bR P j + 383 by omega]

theorem gapPass_eq (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat) :
    gapPass P val s j = gapAt P val j (lam j 0 (s.level + 27 * units0 P val s j)) := rfl

/-! ## The gap does not change while a signal passes a bit -/

theorem gapAt_congr (P : Plan) (val : Nat → Bool) (j : Nat) {y y' : Int}
    (h1 : y < chg1 P val j ↔ y' < chg1 P val j) (h2 : y < chg2 P val j ↔ y' < chg2 P val j)
    (h3 : y < chg3 P val j ↔ y' < chg3 P val j) (h4 : y < chg4 P val j ↔ y' < chg4 P val j) :
    gapAt P val j y = gapAt P val j y' := by
  unfold gapAt
  simp only [h1, h2, h3, h4]

/-- **The gap of the storage stack does not change while a signal passes the bit**: in the
rows from the line on which the signal passes the marker `0` to the row above the line on
which it passes the marker `5`. -/
theorem window {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {j : Nat} (hlo : s.lo ≤ j) (hhi : j < s.hi) {y : Int}
    (h1 : PL P val s j 0 ≤ y) (h2 : y < PL P val s j 5) : gapAt P val j y = gapPass P val s j := by
  have hu0 := units_zero P val s j
  have hu5 := units_mono P val s j (show 0 ≤ 5 by omega) (by omega)
  have hua := units_le_allow hP hv hs j 5
  rw [PL_marker P val s j 0 (by omega), hu0] at h1
  rw [PL_marker P val s j 5 (by omega)] at h2
  rw [hu0] at hu5
  have hlev := route_levels hP hs hlo hhi
  have m1 := bC_mod P j
  have m2 := bR_mod P j
  obtain ⟨d0, d1, d2, d3, d4, d5, _⟩ := dq_vals
  rw [gapPass_eq]
  -- every change line lies before the first or after the last passing line of the bit
  have key : ∀ (d : Nat) (c V : Int), c * 2126 < dq d → dq d < (c + 1) * 2126 →
      (V + c = bC P j + 182 ∨ V + c = bC P j + 213 ∨ V + c = bC P j + 348 ∨
        V + c = bC P j + 388 ∨ V + c = bR P j + 178 ∨ V + c = bR P j + 218 ∨
        V + c = bR P j + 352 ∨ V + c = bR P j + 383) →
      (y < lam j d V ↔ lam j 0 (s.level + 27 * units0 P val s j) < lam j d V) := by
    intro d c V hd hd' hV
    have hcase : V + c < s.level + 27 * units0 P val s j ∨
        s.level + 27 * units P val s j 5 + 26 ≤ V + c := by
      rcases hlev with ⟨ha, hb, hc, hm, he, hf⟩ | ⟨i, hi1, hi2, hb, hc, he, hf⟩
      · have : units P val s j 5 = 0 := by omega
        have : units0 P val s j = 0 := by omega
        omega
      · omega
    unfold lam at h1 h2 ⊢
    rw [d0] at h1 ⊢
    rw [d5] at h2
    constructor <;> intro h <;> omega
  apply gapAt_congr
  · unfold chg1; split
    · exact key 3 12 _ (by omega) (by omega) (by omega)
    · exact key 2 12 _ (by omega) (by omega) (by omega)
  · unfold chg2; split
    · exact key 4 17 _ (by omega) (by omega) (by omega)
    · exact key 1 8 _ (by omega) (by omega) (by omega)
  · unfold chg3; split
    · exact key 4 17 _ (by omega) (by omega) (by omega)
    · exact key 1 8 _ (by omega) (by omega) (by omega)
  · unfold chg4; split
    · exact key 3 12 _ (by omega) (by omega) (by omega)
    · exact key 2 12 _ (by omega) (by omega) (by omega)

/-! ## The storage stack is passed before the next marker -/

/-- In an outer gap, or if the signal gains an extra unit inside the bit, the first common
line after the marker before the storage stack comes before the next marker. -/
theorem storage_before_next_easy (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat)
    (h : gapPass P val s j = 0 ∨ gapPass P val s j = 4 ∨ raiseB P val s j = true) :
    PL P val s j 7 < PL P val s j (gapPass P val s j + 1) := by
  have hg4 := gapPass_le P val s j
  rw [PL_storage, PL_marker P val s j _ (by omega),
    units_high P val s j _ (Or.inl (Nat.lt_succ_self _))]
  obtain ⟨hf1, hf2, _⟩ :=
    fAfter_bounds (lam j (gapPass P val s j) (s.level + 27 * units0 P val s j))
      (firstC P j + 680 * ((11 * (20 * s.level - firstC P j)) % 27))
  have hs6 := dq_step (gapPass P val s j) (by omega)
  unfold lam at hf1 hf2 ⊢
  rcases h with h | h | h
  · have := dq_outer (gapPass P val s j) (Or.inl h)
    split <;> omega
  · have := dq_outer (gapPass P val s j) (Or.inr h)
    split <;> omega
  · rw [h]
    simp only [ite_true]
    omega


/-! ## The table of local levels -/

theorem fAfter_eq (a c t k : Int) (h1 : a < t) (h2 : t ≤ a + 18360) (h3 : t = c + 18360 * k) :
    fAfter a c = t := by
  unfold fAfter
  omega

/-- The line `54 ρ` rows below the line of the marker `1` on the level `v`, where `ρ` is the
residue `11 (v - 170 m) mod 340`, is a common line of a signal of level congruent to `v`
modulo `27` and of a storage stack whose top line is
`(170 m + 20) * 2126 + 57402 j + 57467`. -/
theorem common_line (L u m : Int) (j : Nat) :
    ∃ k : Int, (L + 27 * u) * 2126 + 57402 * j + 18387 +
        54 * ((11 * (L + 27 * u - 170 * m)) % 340) =
      (170 * m + 20) * 2126 + 57402 * j + 57467 +
        680 * ((11 * (20 * L - ((170 * m + 20) * 2126 + 57402 * j + 57467))) % 27) +
        18360 * k := by
  obtain ⟨w, hw⟩ : ∃ w, w = L + 27 * u - 170 * m := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (170 * m + 20) * 2126 + 57402 * (j : Int) + 57467 := ⟨_, rfl⟩
  rw [← hw, ← hF]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (11 * w) % 340 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (11 * (20 * L - F)) % 27 := ⟨_, rfl⟩
  rw [← hρ, ← hr]
  obtain ⟨k1, hk1⟩ : ∃ k1, 11 * w = 340 * k1 + ρ := ⟨(11 * w) / 340, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k2, 11 * (20 * L - F) = 27 * k2 + r :=
    ⟨(11 * (20 * L - F)) / 27, by omega⟩
  clear hρ hr
  refine ⟨(4 * w - 27 * k1 - 120 - r) / 27, ?_⟩
  omega

/-- **The check of the table of local levels.** If the residue `11 q mod 340` of the local
level `q` lies between `1` and `169` (gap on the left) or between `172` and `339` (gap on
the right), the first common line of the signal and the storage stack after the marker before
the inner gap lies before the marker after it. -/
theorem inner_check (L u m : Int) (j : Nat) (g : Nat)
    (h : (g = 1 ∧ 1 ≤ (11 * (L + 27 * u - 170 * m)) % 340 ∧
        (11 * (L + 27 * u - 170 * m)) % 340 ≤ 169) ∨
      (g = 3 ∧ 172 ≤ (11 * (L + 27 * u - 170 * m)) % 340)) :
    fAfter (lam j g (L + 27 * u))
      ((170 * m + 20) * 2126 + 57402 * j + 57467 +
        680 * ((11 * (20 * L - ((170 * m + 20) * 2126 + 57402 * j + 57467))) % 27)) <
      lam j (g + 1) (L + 27 * u) := by
  obtain ⟨d0, d1, d2, d3, d4, d5, _⟩ := dq_vals
  obtain ⟨k, hc⟩ := common_line L u m j
  have hr : 0 ≤ (11 * (L + 27 * u - 170 * m)) % 340 ∧
      (11 * (L + 27 * u - 170 * m)) % 340 < 340 := by
    omega
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩
  · rw [fAfter_eq _ _ ((L + 27 * u) * 2126 + 57402 * j + 18387 +
        54 * ((11 * (L + 27 * u - 170 * m)) % 340)) k
      (by unfold lam; rw [d1]; omega) (by unfold lam; rw [d1]; omega) hc]
    unfold lam
    rw [show (1 + 1 : Nat) = 2 from rfl, d2]
    omega
  · rw [fAfter_eq _ _ ((L + 27 * u) * 2126 + 57402 * j + 18387 +
        54 * ((11 * (L + 27 * u - 170 * m)) % 340)) k
      (by unfold lam; rw [d3]; omega) (by unfold lam; rw [d3]; omega) hc]
    unfold lam
    rw [show (3 + 1 : Nat) = 4 from rfl, d4]
    omega

/-- The storage stack is passed before the next marker if the gap is inner, the signal gains
no extra unit inside the bit, and the residue of the local level lies on the side of the gap. -/
theorem storage_inner {P : Plan} {val : Nat → Bool} {s : Signal} {j : Nat} (hj : j < nbits P)
    {m : Int} (hm : bC P j = 170 * m) {g : Nat} (hg : gapPass P val s j = g)
    (hr : raiseB P val s j = false)
    (h : (g = 1 ∧ 1 ≤ (11 * (s.level + 27 * units0 P val s j - 170 * m)) % 340 ∧
        (11 * (s.level + 27 * units0 P val s j - 170 * m)) % 340 ≤ 169) ∨
      (g = 3 ∧ 172 ≤ (11 * (s.level + 27 * units0 P val s j - 170 * m)) % 340)) :
    PL P val s j 7 < PL P val s j (gapPass P val s j + 1) := by
  have hg4 : g ≤ 4 := hg ▸ gapPass_le P val s j
  rw [PL_storage, PL_marker P val s j _ (by omega),
    units_high P val s j _ (Or.inl (Nat.lt_succ_self _)), hr, firstC_eq P hj, hm, hg]
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
  exact inner_check (s.level : Int) (units0 P val s j : Int) m j g h

theorem gap_outer {P : Plan} {val : Nat → Bool} {j : Nat} {v : Int} (_hc : bC P j + 850 ≤ bR P j)
    (h1 : bC P j + 388 < v) (h2 : v ≤ bR P j + 178) :
    gapAt P val j (lam j 0 v) = gOut P val j := by
  rw [gapAt_lam]
  unfold gOut
  cases isRight P val j
  · simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · simp only [ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem gap_innerC {P : Plan} {val : Nat → Bool} {j : Nat} {v : Int}
    (h1 : bC P j + 213 < v) (h2 : v ≤ bC P j + 348) :
    gapAt P val j (lam j 0 v) = gIn P val j := by
  rw [gapAt_lam]
  unfold gIn
  cases isRight P val j
  · simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · simp only [ite_true]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem gap_innerR {P : Plan} {val : Nat → Bool} {j : Nat} {v : Int} (h0 : bC P j + 388 < v)
    (h1 : bR P j + 218 < v) (h2 : v ≤ bR P j + 352) :
    gapAt P val j (lam j 0 v) = gIn P val j := by
  rw [gapAt_lam]
  unfold gIn
  cases isRight P val j
  · simp only [Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · simp only [ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]

theorem bC_rel {P : Plan} {j : Nat} (hj : j < nbits P) :
    bC P j = 170 * ((6 * crt P j + cls P j : Nat) : Int) := by
  rw [cls_crt P hj]
  unfold bC base
  omega

/-- **The storage stack is passed before the next marker.** -/
theorem storage_before_next {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) {j : Nat} (hlo : s.lo ≤ j) (hhi : j < s.hi) :
    PL P val s j 7 < PL P val s j (gapPass P val s j + 1) := by
  have hj := route_bits hs hhi
  have hcr := crt_lt_rmv hP hj
  have hbcr : bC P j + 850 ≤ bR P j := by
    unfold bC bR
    have := base_lt P hcr
    omega
  obtain ⟨c1, c2, c3⟩ := crt_spec P hj
  obtain ⟨r1, r2, r3⟩ := rmv_spec P hP hj
  have hclsC := cls_crt P hj
  have hclsR := cls_rmv hP hj
  have hm := bC_rel hj
  have htc := tagAt_le P (crt P j)
  have htr := tagAt_le P (rmv P j)
  rcases sig_kinds hs with ⟨k, e, hk, he, rfl⟩ | ⟨i, τ, hi, hkind, hs'⟩ |
      ⟨i, long, bit, τ, hi, hkind, hs'⟩
  · -- a guard
    have hb := guard_level_bounds P k e he
    have hlo' : Lb P (k + 1) ≤ j := hlo
    have hhi' : j < Rb P (k + 1) := hhi
    have hck : crt P j ≤ k := by
      apply Nat.le_of_not_gt
      intro hgt
      have := Rb_mono P (show k + 1 ≤ crt P j by omega)
      omega
    have hrk : k + 1 ≤ rmv P j := by
      apply Nat.le_of_not_gt
      intro hgt
      have := Lb_mono P (show rmv P j + 1 ≤ k + 1 by omega)
      omega
    have hu0 := units0_guard P val k e j
    have hr := raiseB_guard P val k e j
    have hgp : gapPass P val (guard P (k + 1) e) j =
        gapAt P val j (lam j 0 ((guard P (k + 1) e).level)) := by
      rw [gapPass_eq, hu0]; simp
    by_cases hin : (isRight P val j = true ∧ (guard P (k + 1) e).level = bC P j + 356) ∨
        (isRight P val j = false ∧ (guard P (k + 1) e).level = bR P j + 184)
    · rcases hin with ⟨hR, hl⟩ | ⟨hR, hl⟩
      · -- the first guard after the creating step, at a bit on the right
        have hg : gapPass P val (guard P (k + 1) e) j = 3 := by
          rw [hgp, gapAt_lam, hR]
          simp only [ite_true]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        apply storage_inner hj hm hg hr
        right
        refine ⟨rfl, ?_⟩
        rw [hu0]
        rcases Nat.lt_or_ge (tagAt P (crt P j)) 1 with ht | ht <;> omega
      · -- the last guard of the removing step, at a bit on the left
        have hg : gapPass P val (guard P (k + 1) e) j = 1 := by
          rw [hgp, gapAt_lam, hR]
          simp only [Bool.false_eq_true, ite_false]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
        apply storage_inner hj hm hg hr
        left
        refine ⟨rfl, ?_⟩
        rw [hu0]
        unfold bR base at hl
        rcases Nat.lt_or_ge (tagAt P (crt P j)) 1 with ht | ht <;> omega
    · apply storage_before_next_easy
      rw [hgp, gapAt_lam]
      have hlev : bC P j + 356 ≤ (guard P (k + 1) e).level ∧
          (guard P (k + 1) e).level ≤ bR P j + 184 ∧
          ((guard P (k + 1) e).level = bC P j + 356 ∨ bC P j + 524 ≤ (guard P (k + 1) e).level) ∧
          ((guard P (k + 1) e).level = bR P j + 184 ∨
            (guard P (k + 1) e).level ≤ bR P j + 14) := by
        have hbc := base_mono P hck
        have hbr := base_mono P hrk
        refine ⟨by unfold bC; omega, by unfold bR; omega, ?_, ?_⟩
        · unfold bC
          rcases Nat.eq_or_lt_of_le hck with heq | hlt
          · rw [heq]
            cases e with
            | zero => left; rw [guard_level_zero]; omega
            | succ e => right; rw [guard_level_succ]; omega
          · right
            have := base_lt P hlt
            omega
        · unfold bR
          rcases Nat.eq_or_lt_of_le hrk with heq | hlt
          · rw [← heq]
            rcases Nat.lt_or_ge (e + 1) (nGuards P (k + 1)) with hl | hl
            · right; have := hb.2.2.2 hl; omega
            · left; have := hb.2.2.1 (by omega); omega
          · right
            have := base_lt P hlt
            omega
      cases hR : isRight P val j
      · left
        simp only [Bool.false_eq_true, ite_false]
        have : ¬ (guard P (k + 1) e).level = bR P j + 184 := fun h => hin (Or.inr ⟨hR, h⟩)
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · right; left
        simp only [ite_true]
        have : ¬ (guard P (k + 1) e).level = bC P j + 356 := fun h => hin (Or.inl ⟨hR, h⟩)
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · -- a signal of a rotation or duplication
    obtain ⟨hst, hu0, _, hrd⟩ := units_rd (val := val) hkind hs' j 0
    have hr : raiseB P val s j = false := by
      unfold raiseB
      rw [hst]
      rcases hkind with h | h <;> rw [kindAt_of_get h] <;> simp
    have hloe : s.lo = Lb P i := by rcases hs' with rfl | rfl <;> rfl
    have hhie : s.hi = Rb P (i + 1) := by rcases hs' with rfl | rfl <;> rfl
    have hlo' : Lb P i ≤ j := hloe ▸ hlo
    have hhi' : j < Rb P (i + 1) := hhie ▸ hhi
    have hbase : (base P i : Int) = 170 * (6 * i + tagAt P i) := by unfold base; omega
    have hlev : (s.level = base P i + 220 ∨ s.level = base P i + 294) := by
      rcases hs' with rfl | rfl <;> simp
    have hrem : remAt P i = 1 := by
      rcases hkind with h | h <;> rw [remAt_of_get h] <;> rfl
    have hL1 : Lb P (i + 1) = Lb P i + 1 := by rw [Lb_succ, hrem]
    have hti : tagAt P i = τ.toNat := by
      rcases hkind with h | h <;> rw [tagAt_of_get h]
    have hτ := tagAt_le P i
    have hgp : gapPass P val s j = gapAt P val j (lam j 0 (s.level + 27 * rdUnits P val s)) := by
      rw [gapPass_eq, hu0]
    have hrdv : rdUnits P val s = if (s.level = base P i + 220) ↔ (isRight P val (Lb P i) = false)
        then 1 else 0 := by
      unfold rdUnits; rw [hst]
    rcases Nat.lt_or_ge j (Rb P i) with hold | hnew
    · have hci : crt P j < i := by
        apply Nat.lt_of_not_ge
        intro hge
        have := Rb_mono P hge
        omega
      have hbc := base_lt P hci
      by_cases hj0 : j = Lb P i
      · -- the removed bit
        have hri : rmv P j = i := rmv_eq P hP hi (by omega) (by omega)
        have hbR : bR P j = base P i := by unfold bR; rw [hri]
        have hg : gapPass P val s j = gIn P val j := by
          rw [hgp]
          apply gap_innerR
          · unfold bC; rcases hlev with h | h <;> omega
          · rcases hlev with h | h <;> omega
          · rcases hlev with h | h <;> omega
        apply storage_inner hj hm (hg.trans rfl) hr
        rw [hri, hti] at hclsR
        rw [hu0, hrdv]
        unfold gIn
        rw [← hj0]
        have hτ' : τ.toNat ≤ 1 := by cases τ <;> decide
        cases hR : isRight P val j
        · left
          simp only [Bool.false_eq_true, ite_false, true_and]
          rcases hlev with h | h
          · rw [ite_eq_left (by simp [h])]
            rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;> omega
          · rw [ite_eq_right (by simp [h])]
            rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;> omega
        · right
          simp only [ite_true, true_and]
          rcases hlev with h | h
          · rw [ite_eq_right (by simp [h])]
            rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;> omega
          · rw [ite_eq_left (by simp; omega)]
            rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;> omega
      · -- a bit of the rest of the string
        have hri : i < rmv P j := by
          apply Nat.lt_of_not_ge
          intro hle
          have := Lb_mono P (show rmv P j + 1 ≤ i + 1 by omega)
          omega
        have hbr := base_lt P hri
        apply storage_before_next_easy
        have hg : gapPass P val s j = gOut P val j := by
          rw [hgp]
          apply gap_outer hbcr
          · unfold bC; rcases hlev with h | h <;> omega
          · unfold bR; rcases hlev with h | h <;> omega
        rw [hg]
        unfold gOut
        cases isRight P val j <;> simp
    · -- a new bit
      have hci : crt P j = i := crt_eq P hi hnew hhi'
      have hbC : bC P j = base P i := by unfold bC; rw [hci]
      have hg : gapPass P val s j = gIn P val j := by
        rw [hgp]
        apply gap_innerC
        · rcases hlev with h | h <;> omega
        · rcases hlev with h | h <;> omega
      apply storage_inner hj hm (hg.trans rfl) hr
      have hval : val j = val (Lb P i) := by
        rcases hkind with h | h
        · exact hv.copy i .rot τ h (Or.inl rfl) j hnew hhi'
        · exact hv.copy i .dup τ h (Or.inr rfl) j hnew hhi'
      have hcl0 : cls P (Lb P i) + tagAt P i = 1 :=
        hP.classes i (Lb P i) hi (Nat.le_refl _) (by omega)
      rw [hci] at hclsC
      have hside : isRight P val j = !isRight P val (Lb P i) := by
        unfold isRight
        rw [hval]
        rcases (show tagAt P i = 0 ∨ tagAt P i = 1 by omega) with ht | ht
        · have h1 : cls P j = 0 := by omega
          have h2 : cls P (Lb P i) = 1 := by omega
          rw [h1, h2]
          cases val (Lb P i) <;> rfl
        · have h1 : cls P j = 1 := by omega
          have h2 : cls P (Lb P i) = 0 := by omega
          rw [h1, h2]
          cases val (Lb P i) <;> rfl
      rw [hu0, hrdv]
      unfold gIn
      rw [hside]
      rw [hci] at hm
      have hτ' : τ.toNat ≤ 1 := by cases τ <;> decide
      cases hR : isRight P val (Lb P i)
      · right
        simp only [Bool.not_false, ite_true, true_and]
        rcases hlev with h | h
        · rw [ite_eq_left (by simp [h])]
          rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;> omega
        · rw [ite_eq_right (by simp; omega)]
          rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;> omega
      · left
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, true_and]
        rcases hlev with h | h
        · rw [ite_eq_right (by simp [h])]
          rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;> omega
        · rw [ite_eq_left (by simp; omega)]
          rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;> omega
  · -- the signal of a match step
    obtain ⟨hst, hu0, hr⟩ := units_mat (val := val) hkind hs' j
    have hlo' : Lb P i ≤ j := by rw [hs'] at hlo; exact hlo
    have hhi' : j < Rb P (i + 1) := by rw [hs'] at hhi; exact hhi
    have hcre : creAt P i = 0 := by rw [creAt_of_get hkind]; rfl
    have hrem : remAt P i = blockLen long := by rw [remAt_of_get hkind]; rfl
    have hR1 : Rb P (i + 1) = Rb P i := by rw [Rb_succ, hcre]; rfl
    have hL1 : Lb P (i + 1) = Lb P i + blockLen long := by rw [Lb_succ, hrem]
    have hbl := blockLen_bounds long
    have hti : tagAt P i = τ.toNat := by rw [tagAt_of_get hkind]
    have hτ := tagAt_le P i
    have hci : crt P j < i := by
      apply Nat.lt_of_not_ge
      intro hge
      have := Rb_mono P hge
      omega
    have hbc := base_lt P hci
    have hlev : s.level = base P i + (if bit = τ then 262 else 247) := by rw [hs']
    have hwb : wrongBefore P val i j bit ≤ 2 := by
      have h1 := wrongBefore_total hv hkind
      have hfit := hP.fits i hi
      rcases Nat.lt_or_ge j (Lb P (i + 1)) with hl | hl
      · have := wrongBefore_mono P val i bit (show j ≤ Lb P (i + 1) by omega)
        omega
      · rw [wrongBefore_sat P val i bit (by omega) hl]
        omega
    have hgp : gapPass P val s j =
        gapAt P val j (lam j 0 (s.level + 27 * wrongBefore P val i j bit)) := by
      rw [gapPass_eq, hu0]
    rcases Nat.lt_or_ge j (Lb P (i + 1)) with hrm | hrest
    · -- a removed bit
      have hri : rmv P j = i := rmv_eq P hP hi hlo' hrm
      have hbR : bR P j = base P i := by unfold bR; rw [hri]
      have hg : gapPass P val s j = gIn P val j := by
        rw [hgp]
        apply gap_innerR
        · unfold bC; rw [hlev]; split <;> omega
        · rw [hlev]; split <;> omega
        · rw [hlev]; split <;> omega
      by_cases hw : val j = bit
      · -- on the wanted side: no extra unit, the table decides
        have hr' : raiseB P val s j = false := by
          rw [hr]; simp [hw]
        apply storage_inner hj hm (hg.trans rfl) hr'
        rw [hri, hti] at hclsR
        have hτ' : τ.toNat ≤ 1 := by cases τ <;> decide
        have hRj : isRight P val j = decide (bit = τ) := by
          unfold isRight
          rw [hw]
          rcases (show τ.toNat = 0 ∨ τ.toNat = 1 by omega) with ht | ht
          · have h1 : cls P j = 1 := by omega
            have h2 : τ = false := by cases τ <;> simp_all
            rw [h1, h2]
            cases bit <;> rfl
          · have h1 : cls P j = 0 := by omega
            have h2 : τ = true := by cases τ <;> simp_all
            rw [h1, h2]
            cases bit <;> rfl
        rw [hu0]
        unfold gIn
        rw [hRj]
        obtain ⟨u, hu⟩ : ∃ u, u = wrongBefore P val i j bit := ⟨_, rfl⟩
        rw [← hu]
        rw [← hu] at hwb
        have hcases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
        have hbase : (base P i : Int) = 170 * (6 * i + τ.toNat) := by
          unfold base; rw [hti]; omega
        by_cases hbt : bit = τ
        · right
          simp only [hbt, decide_true, ite_true, true_and]
          rw [ite_eq_left hbt] at hlev
          rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;>
            rcases hcases with hc | hc | hc <;> subst hc <;> omega
        · left
          simp only [hbt, decide_false, Bool.false_eq_true, ite_false, true_and]
          rw [ite_eq_right hbt] at hlev
          rcases Nat.lt_or_ge τ.toNat 1 with ht | ht <;>
            rcases hcases with hc | hc | hc <;> subst hc <;> omega
      · -- on the wrong side: one extra unit
        apply storage_before_next_easy
        right; right
        rw [hr]
        simp [hlo', hrm, hw]
    · -- a bit of the rest of the string
      have hri : i < rmv P j := by
        apply Nat.lt_of_not_ge
        intro hle
        have := Lb_mono P (show rmv P j + 1 ≤ i + 1 by omega)
        omega
      have hbr := base_lt P hri
      apply storage_before_next_easy
      have hg : gapPass P val s j = gOut P val j := by
        rw [hgp]
        apply gap_outer hbcr
        · unfold bC; rw [hlev]; split <;> omega
        · unfold bR; rw [hlev]; split <;> omega
      rw [hg]
      unfold gOut
      cases isRight P val j <;> simp

end Tiling.Sq3.Complete
