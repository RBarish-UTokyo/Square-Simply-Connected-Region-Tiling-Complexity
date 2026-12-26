module

public import SquareTiling.CompleteDefs
import Lean.Elab.Tactic.Omega

/-!
# The signals of a plan and their extra units

Every signal is a guard, one of the two signals of a rotation or duplication, or the signal of
a match step (`sig_kinds`). Guards have no extra units; a signal of a rotation or duplication
has at most one, the same at every stored bit; the signal of a match step gains one extra unit
inside every removed bit on the wrong side, and since a run removes at least one bit of the
value of the step, it never gains more than its allowance (`units_le_allow`).
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-- **The signals of a plan.** Every signal is a guard of a step after the first, one of the
two signals of a rotation or duplication, or the signal of a match step. -/
theorem sig_kinds {P : Plan} {s : Signal} (hs : s ∈ signals P) :
    (∃ k e, k + 1 < P.length ∧ e < nGuards P (k + 1) ∧ s = guard P (k + 1) e) ∨
    (∃ i τ, i < P.length ∧ (P[i]? = some ⟨.rot, τ⟩ ∨ P[i]? = some ⟨.dup, τ⟩) ∧
      (s = ⟨base P i + 220, 1, Lb P i, Rb P (i + 1)⟩ ∨
        s = ⟨base P i + 294, 1, Lb P i, Rb P (i + 1)⟩)) ∨
    (∃ i long bit τ, i < P.length ∧ P[i]? = some ⟨.mat long bit, τ⟩ ∧
      s = ⟨base P i + (if bit = τ then 262 else 247), blockLen long - 1, Lb P i,
        Rb P (i + 1)⟩) := by
  obtain ⟨i, hi, h | h⟩ := mem_signals.mp hs
  · left
    obtain ⟨e, he, rfl⟩ := mem_guards.mp h
    cases i with
    | zero => simp [nGuards] at he
    | succ k => exact ⟨k, e, hi, he, rfl⟩
  · right
    rcases hk : P[i]? with _ | ⟨k, τ⟩
    · rw [stepSigs_none hk] at h; simp at h
    · cases k with
      | app => rw [stepSigs_app hk] at h; simp at h
      | dis => rw [stepSigs_dis hk] at h; simp at h
      | rot =>
        left
        rw [stepSigs_rot hk] at h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        exact ⟨i, τ, hi, Or.inl hk, h⟩
      | dup =>
        left
        rw [stepSigs_dup hk] at h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        exact ⟨i, τ, hi, Or.inr hk, h⟩
      | mat long bit =>
        right
        rw [stepSigs_mat hk] at h
        simp only [List.mem_singleton] at h
        exact ⟨i, long, bit, τ, hi, hk, h⟩

theorem kindAt_of_get {P : Plan} {i : Nat} {k : Kind} {τ : Bool} (h : P[i]? = some ⟨k, τ⟩) :
    kindAt P i = k := by
  unfold kindAt; rw [h]

theorem stepOf_eq (P : Plan) (i : Nat) {s : Signal} (h1 : base P i + 220 ≤ s.level)
    (h2 : s.level ≤ base P i + 294) : stepOf s = i := by
  have := tagAt_le P i
  unfold stepOf
  unfold base at h1 h2
  omega

theorem blockLen_bounds (long : Bool) : 2 ≤ blockLen long ∧ blockLen long ≤ 3 := by
  cases long <;> simp [blockLen]

/-! ## Units of the kinds of signals -/

theorem units0_guard (P : Plan) (val : Nat → Bool) (k e j : Nat) :
    units0 P val (guard P (k + 1) e) j = 0 := by
  unfold units0
  simp [guard]

theorem raiseB_guard (P : Plan) (val : Nat → Bool) (k e j : Nat) :
    raiseB P val (guard P (k + 1) e) j = false := by
  unfold raiseB
  simp [guard]

theorem units_guard (P : Plan) (val : Nat → Bool) (k e j q : Nat) :
    units P val (guard P (k + 1) e) j q = 0 := by
  unfold units
  rw [units0_guard, raiseB_guard]
  simp

theorem units_rd {P : Plan} {val : Nat → Bool} {i : Nat} {τ : Bool}
    (hk : P[i]? = some ⟨.rot, τ⟩ ∨ P[i]? = some ⟨.dup, τ⟩) {s : Signal}
    (hs : s = ⟨base P i + 220, 1, Lb P i, Rb P (i + 1)⟩ ∨
      s = ⟨base P i + 294, 1, Lb P i, Rb P (i + 1)⟩) (j q : Nat) :
    stepOf s = i ∧ units0 P val s j = rdUnits P val s ∧ units P val s j q = rdUnits P val s ∧
      rdUnits P val s ≤ 1 := by
  have hst : stepOf s = i := by
    apply stepOf_eq P i <;> rcases hs with rfl | rfl <;> simp
  have hkind : kindAt P i = .rot ∨ kindAt P i = .dup := by
    rcases hk with h | h
    · exact Or.inl (kindAt_of_get h)
    · exact Or.inr (kindAt_of_get h)
  have hal : s.allow = 1 := by rcases hs with rfl | rfl <;> rfl
  have h0 : units0 P val s j = rdUnits P val s := by
    unfold units0
    rw [hal, hst]
    rcases hkind with h | h <;> rw [h] <;> simp
  have hr : raiseB P val s j = false := by
    unfold raiseB
    rw [hst]
    rcases hkind with h | h <;> rw [h] <;> simp
  have hle : rdUnits P val s ≤ 1 := by
    unfold rdUnits; split <;> omega
  refine ⟨hst, h0, ?_, hle⟩
  unfold units
  rw [h0, hr]
  simp

theorem units_mat {P : Plan} {val : Nat → Bool} {i : Nat} {long bit τ : Bool}
    (hk : P[i]? = some ⟨.mat long bit, τ⟩) {s : Signal}
    (hs : s = ⟨base P i + (if bit = τ then 262 else 247), blockLen long - 1, Lb P i,
      Rb P (i + 1)⟩) (j : Nat) :
    stepOf s = i ∧ units0 P val s j = wrongBefore P val i j bit ∧
      raiseB P val s j = (decide (Lb P i ≤ j ∧ j < Lb P (i + 1)) && (val j != bit)) := by
  have hst : stepOf s = i := by
    apply stepOf_eq P i <;> rw [hs] <;> dsimp only <;> split <;> omega
  have hkind := kindAt_of_get hk
  have hal : s.allow ≠ 0 := by
    rw [hs]; dsimp only; have := blockLen_bounds long; omega
  refine ⟨hst, ?_, ?_⟩
  · unfold units0
    rw [ite_eq_right hal, hst, hkind]
  · unfold raiseB
    rw [hst, hkind]
    simp [hal]

/-! ## Wrong bits of a match step -/

theorem wrongBefore_succ (P : Plan) (val : Nat → Bool) (i j : Nat) (bit : Bool)
    (hj : Lb P i ≤ j) :
    wrongBefore P val i (j + 1) bit = wrongBefore P val i j bit +
      (if j < Lb P (i + 1) ∧ val j ≠ bit then 1 else 0) := by
  unfold wrongBefore
  rw [show j + 1 - Lb P i = (j - Lb P i) + 1 by omega, List.range'_concat, List.countP_append]
  congr 1
  rw [show Lb P i + 1 * (j - Lb P i) = j by omega]
  by_cases h : j < Lb P (i + 1) ∧ val j ≠ bit
  · rw [ite_eq_left h]
    simp [h.1, h.2]
  · rw [ite_eq_right h]
    simp only [List.countP_cons, List.countP_nil, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq]
    split
    · rename_i hc
      exact absurd ⟨hc.1, hc.2⟩ h
    · rfl

theorem wrongBefore_of_le (P : Plan) (val : Nat → Bool) (i j : Nat) (bit : Bool)
    (hj : j ≤ Lb P i) : wrongBefore P val i j bit = 0 := by
  unfold wrongBefore
  rw [show j - Lb P i = 0 by omega]
  simp

theorem wrongBefore_mono (P : Plan) (val : Nat → Bool) (i : Nat) (bit : Bool) {j j' : Nat}
    (h : j ≤ j') : wrongBefore P val i j bit ≤ wrongBefore P val i j' bit := by
  induction j' with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ j' ih =>
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · rw [he]; exact Nat.le_refl _
    · have := ih (by omega)
      rcases Nat.lt_or_ge j' (Lb P i) with hl | hl
      · rw [wrongBefore_of_le P val i (j' + 1) bit (by omega)]
        rw [wrongBefore_of_le P val i j' bit (by omega)] at this
        exact this
      · rw [wrongBefore_succ P val i j' bit hl]
        omega

theorem wrongBefore_sat (P : Plan) (val : Nat → Bool) (i : Nat) (bit : Bool) {j : Nat}
    (hi : Lb P i ≤ Lb P (i + 1)) (h : Lb P (i + 1) ≤ j) :
    wrongBefore P val i j bit = wrongBefore P val i (Lb P (i + 1)) bit := by
  induction j with
  | zero =>
    have : Lb P (i + 1) = 0 := by omega
    rw [this]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with he | hlt
    · rw [he]
    · rw [wrongBefore_succ P val i j bit (by omega), ih (by omega)]
      have : ¬ (j < Lb P (i + 1) ∧ val j ≠ bit) := by omega
      rw [ite_eq_right this]
      omega

/-- A match step of a run removes at most `k - 1` bits on the wrong side. -/
theorem wrongBefore_total {P : Plan} {val : Nat → Bool} (hv : RunVals P val) {i : Nat}
    {long bit τ : Bool} (hk : P[i]? = some ⟨.mat long bit, τ⟩) :
    wrongBefore P val i (Lb P (i + 1)) bit ≤ blockLen long - 1 := by
  obtain ⟨j0, hj1, hj2, hj3⟩ := hv.hit i long bit τ hk
  have hL := Lb_succ P i
  rw [remAt_of_get hk] at hL
  simp only [Kind.rem] at hL
  unfold wrongBefore
  have hlen := List.length_eq_countP_add_countP
    (fun j' => decide (j' < Lb P (i + 1)) && (val j' != bit))
    (l := List.range' (Lb P i) (Lb P (i + 1) - Lb P i))
  rw [List.length_range'] at hlen
  have hpos : 0 < (List.range' (Lb P i) (Lb P (i + 1) - Lb P i)).countP
      (fun a => decide ¬((decide (a < Lb P (i + 1)) && (val a != bit)) = true)) := by
    rw [List.countP_pos_iff]
    refine ⟨j0, List.mem_range'_1.mpr ⟨hj1, by omega⟩, ?_⟩
    simp [hj3]
  omega

/-! ## Bounds on the units -/

theorem raiseB_mat_le {P : Plan} {val : Nat → Bool} {i : Nat} {long bit τ : Bool}
    (hk : P[i]? = some ⟨.mat long bit, τ⟩) {s : Signal}
    (hs : s = ⟨base P i + (if bit = τ then 262 else 247), blockLen long - 1, Lb P i,
      Rb P (i + 1)⟩) (j : Nat) :
    units0 P val s j + (if raiseB P val s j then 1 else 0) ≤ wrongBefore P val i (j + 1) bit := by
  obtain ⟨_, h0, hr⟩ := units_mat (val := val) hk hs j
  rw [h0, hr]
  rcases Nat.lt_or_ge j (Lb P i) with hl | hl
  · have : ¬ (Lb P i ≤ j ∧ j < Lb P (i + 1)) := by omega
    simp only [this, decide_false, Bool.false_and]
    rw [wrongBefore_of_le P val i j bit (by omega), wrongBefore_of_le P val i (j + 1) bit (by omega)]
    simp
  · rw [wrongBefore_succ P val i j bit hl]
    by_cases hc : j < Lb P (i + 1) ∧ val j ≠ bit
    · rw [ite_eq_left hc]
      simp [hl, hc.1, hc.2]
    · rw [ite_eq_right hc]
      split
      · rename_i hh
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hh
        exact absurd ⟨hh.1.2, hh.2⟩ hc
      · omega

/-- **The extra units of a signal never exceed its allowance.** -/
theorem units_le_allow {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val)
    {s : Signal} (hs : s ∈ signals P) (j q : Nat) : units P val s j q ≤ s.allow := by
  rcases sig_kinds hs with ⟨k, e, _, _, rfl⟩ | ⟨i, τ, _, hk, hs'⟩ | ⟨i, long, bit, τ, hi, hk, hs'⟩
  · rw [units_guard]; exact Nat.zero_le _
  · obtain ⟨_, _, h, hle⟩ := units_rd (val := val) hk hs' j q
    rw [h]
    rcases hs' with rfl | rfl <;> exact hle
  · have h1 := raiseB_mat_le (val := val) hk hs' j
    have hfit := hP.fits i hi
    have hLi := Lb_mono P (Nat.le_add_right i 1)
    have h2 := wrongBefore_total hv hk
    have h3 : wrongBefore P val i (j + 1) bit ≤ wrongBefore P val i (Lb P (i + 1)) bit := by
      rcases Nat.lt_or_ge (j + 1) (Lb P (i + 1)) with hl | hl
      · exact wrongBefore_mono P val i bit (by omega)
      · rw [wrongBefore_sat P val i bit hLi hl]; exact Nat.le_refl _
    have hal : s.allow = blockLen long - 1 := by rw [hs']
    unfold units
    rw [hal]
    split <;> split at h1 <;> simp_all <;> omega

/-! ## Units along the stacks of a bit -/

theorem units_zero (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat) :
    units P val s j 0 = units0 P val s j := by
  unfold units
  simp

theorem units_low (P : Plan) (val : Nat → Bool) (s : Signal) (j q : Nat)
    (hq : q ≤ gapPass P val s j) (hq6 : q ≠ 6) : units P val s j q = units0 P val s j := by
  unfold units
  have : ¬ ((q == 6) || decide (gapPass P val s j < q)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp [this]

theorem units_high (P : Plan) (val : Nat → Bool) (s : Signal) (j q : Nat)
    (hq : gapPass P val s j < q ∨ q = 6) :
    units P val s j q = units0 P val s j + (if raiseB P val s j then 1 else 0) := by
  unfold units
  have : ((q == 6) || decide (gapPass P val s j < q)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  simp [this]

theorem units_mono (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat) {q q' : Nat}
    (h : q ≤ q') (hq' : q' ≤ 6) : units P val s j q ≤ units P val s j q' := by
  unfold units
  have hc : ((q == 6) || decide (gapPass P val s j < q)) = true →
      ((q' == 6) || decide (gapPass P val s j < q')) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  cases hr : raiseB P val s j
  · simp
  · cases h1 : ((q == 6) || decide (gapPass P val s j < q))
    · simp
    · simp [hc h1]

/-- The units at the bridge after bit `j` are the units at the marker `0` of the next bit. -/
theorem units_bridge {P : Plan} {val : Nat → Bool} {s : Signal} (hs : s ∈ signals P) (j : Nat) :
    units P val s j 6 = units0 P val s (j + 1) := by
  rw [units_high P val s j 6 (Or.inr rfl)]
  rcases sig_kinds hs with ⟨k, e, _, _, rfl⟩ | ⟨i, τ, _, hk, hs'⟩ | ⟨i, long, bit, τ, _, hk, hs'⟩
  · rw [units0_guard, units0_guard, raiseB_guard]; rfl
  · obtain ⟨_, h1, _, _⟩ := units_rd (val := val) hk hs' j 0
    obtain ⟨_, h2, _, _⟩ := units_rd (val := val) hk hs' (j + 1) 0
    have hr : raiseB P val s j = false := by
      have hst : stepOf s = i := by
        apply stepOf_eq P i <;> rcases hs' with rfl | rfl <;> simp
      unfold raiseB
      rw [hst]
      rcases hk with h | h <;> rw [kindAt_of_get h] <;> simp
    rw [h1, h2, hr]
    rfl
  · obtain ⟨_, h1, hr⟩ := units_mat (val := val) hk hs' j
    obtain ⟨_, h2, _⟩ := units_mat (val := val) hk hs' (j + 1)
    rw [h1, h2, hr]
    rcases Nat.lt_or_ge j (Lb P i) with hl | hl
    · have : ¬ (Lb P i ≤ j ∧ j < Lb P (i + 1)) := by omega
      simp only [this, decide_false, Bool.false_and]
      rw [wrongBefore_of_le P val i j bit (by omega),
        wrongBefore_of_le P val i (j + 1) bit (by omega)]
      simp
    · rw [wrongBefore_succ P val i j bit hl]
      by_cases hc : j < Lb P (i + 1) ∧ val j ≠ bit
      · rw [ite_eq_left hc]
        simp [hl, hc.1, hc.2]
      · rw [ite_eq_right hc]
        have : ¬ ((decide (Lb P i ≤ j ∧ j < Lb P (i + 1)) && (val j != bit)) = true) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
          intro hh
          exact hc ⟨hh.1.2, hh.2⟩
        simp only [this]
        rfl

/-! ## The gaps of the storage stacks -/

theorem gapAt_le (P : Plan) (val : Nat → Bool) (j : Nat) (y : Int) : gapAt P val j y ≤ 4 := by
  unfold gapAt gIn gOut
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem gapPass_le (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat) :
    gapPass P val s j ≤ 4 :=
  gapAt_le P val j _

/-- The passing line of a marker or a bridge. -/
theorem PL_marker (P : Plan) (val : Nat → Bool) (s : Signal) (j q : Nat) (hq : q ≠ 7) :
    PL P val s j q = lam j q (s.level + 27 * units P val s j q) := by
  unfold PL
  rw [ite_eq_right hq]

/-- The passing line of the storage stack: the first common line of the signal and the
storage stack after the line on which the signal passes the marker before the stack. -/
theorem PL_storage (P : Plan) (val : Nat → Bool) (s : Signal) (j : Nat) :
    PL P val s j 7 = fAfter (lam j (gapPass P val s j) (s.level + 27 * units0 P val s j))
      (firstC P j + 680 * ((11 * (20 * s.level - firstC P j)) % 27)) := by
  unfold PL
  rw [ite_eq_left rfl, units_low P val s j (gapPass P val s j) (Nat.le_refl _)
    (by have := gapPass_le P val s j; omega)]

theorem fAfter_bounds (a c : Int) : a < fAfter a c ∧ fAfter a c ≤ a + 18360 ∧
    (fAfter a c - c) % 18360 = 0 := by
  unfold fAfter
  omega

end Tiling.Sq3.Complete
