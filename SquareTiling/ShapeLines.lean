module

public import SquareTiling.Order
import Lean.Elab.Tactic.Omega

/-!
# The shape of the region of a plan: the ends of the intervals

The region of a plan consists of the main part, which has one interval in every row from the
join line of step `0` to the split line of the last step, of the upper branches, which hang
above the right end of the main part, and of the lower branches, which hang below its left
end. This file collects the facts about the ends of these intervals.

* The numbers of join lines and of split lines that are at most a given line
  (`joinCount`, `splitCount`), which determine the stored bits of the main part.
* The main interval of every row contains a stored bit (`mLeft_lt_mRight`), and the main
  intervals of consecutive rows overlap (`main_overlap`).
* The only signal whose level lies between `base P i + 15` and `base P i + 218` is the last guard
  of step `i`, and the only signal whose level lies between `base P i + 340` and
  `base P i + 423` is the first guard of step `i + 1`. Consequently, between the highest top
  line of the upper branch of step `i` and the join line exactly one signal leaves, and the
  main interval ends at least `2099` columns before the branch (`mRight_upper`); between the
  split line of step `i` and the lowest bottom line of its lower branch exactly one signal
  enters, and the main interval begins at least `2099` columns after the branch
  (`lRight_lt_mLeft`).
-/

@[expose] public section

namespace Tiling.Sq3.Shape

open Tiling

/-! ## Counting -/

theorem countP_le_add {α : Type} (l : List α) (p q : α → Bool) :
    l.countP p ≤ l.countP q + l.countP (fun a => p a && !q a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> omega

/-- A predicate that holds for at most one element of a list without repetitions is counted
at most once. -/
theorem countP_le_one {α : Type} {l : List α} (hl : l.Nodup) (p : α → Bool) (a : α)
    (h : ∀ x, x ∈ l → p x = true → x = a) : l.countP p ≤ 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.nodup_cons] at hl
    have ih' := ih hl.2 (fun x hx hpx => h x (List.mem_cons_of_mem _ hx) hpx)
    by_cases hb : p b = true
    · have hba := h b (List.mem_cons_self ..) hb
      have hz : l.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hpx
        have hxa := h x (List.mem_cons_of_mem _ hx) hpx
        rw [hxa, ← hba] at hx
        exact hl.1 hx
      rw [List.countP_cons_of_pos hb, hz]; omega
    · rw [List.countP_cons_of_neg hb]; exact ih'

/-- The signals of a plan are pairwise different. -/
theorem signals_nodup (P : Plan) : (signals P).Nodup :=
  (signals_pairwise P).imp (fun {a b} h hab => by subst hab; unfold SigLt at h; omega)

/-- The number of signals of a plan is at most nine times the number of its steps. -/
theorem signals_length (P : Plan) : (signals P).length ≤ 9 * P.length := by
  have key : ∀ n, (sigsUpTo P n).length ≤ 9 * n := by
    intro n
    induction n with
    | zero => simp [sigsUpTo]
    | succ n ih =>
      rw [sigsUpTo_succ, List.length_append]
      have hb : (sblock P n).length ≤ 9 := by
        unfold sblock
        rw [List.length_append, guards_length]
        have hg : nGuards P n ≤ 7 := by
          cases n with
          | zero => simp [nGuards]
          | succ k => exact (nGuards_bounds P k).2.1
        have hs : (stepSigs P n).length ≤ 2 := by
          rcases stepSigs_cases P n with h | h | ⟨a, _, h | h⟩ <;> rw [h] <;> simp
        omega
      omega
  exact key P.length

theorem nIn_le_length (P : Plan) (y : Int) : nIn P y ≤ 9 * P.length :=
  Nat.le_trans (List.countP_le_length) (signals_length P)

theorem nOut_le_length (P : Plan) (y : Int) : nOut P y ≤ 9 * P.length :=
  Nat.le_trans (List.countP_le_length) (signals_length P)

theorem nMinus_le_length (P : Plan) (i : Nat) : nMinus P i ≤ 9 * P.length :=
  Nat.le_trans (List.countP_le_length) (signals_length P)

theorem nPlus_le_length (P : Plan) (i : Nat) : nPlus P i ≤ 9 * P.length :=
  Nat.le_trans (List.countP_le_length) (signals_length P)

/-! ## Elementary bounds -/

theorem base_le (P : Plan) (i : Nat) : base P i ≤ 1020 * i + 170 := by
  have := tagAt_le P i
  unfold base
  omega

theorem Rb_le (P : Plan) (i : Nat) : Rb P i ≤ 2 * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Rb_succ]
    have := creAt_le P i
    omega

theorem Lb_le_Rb {P : Plan} (hP : Valid P) {i : Nat} (hi : i ≤ P.length) : Lb P i ≤ Rb P i := by
  cases i with
  | zero => simp
  | succ k =>
    have h1 := hP.fits k (by omega)
    have h2 := Rb_mono P (Nat.le_add_right k 1)
    omega

/-! ## The numbers of join lines and split lines above a line -/

/-- The number of join lines that are at most `y`. -/
def joinCount (P : Plan) (y : Int) : Nat :=
  (List.range P.length).countP fun i => joinLine P i ≤ y

/-- The number of split lines that are at most `y`. -/
def splitCount (P : Plan) (y : Int) : Nat :=
  (List.range P.length).countP fun i => splitLine P i ≤ y

theorem Rrow_eq_joinCount (P : Plan) (y : Int) : Rrow P y = Rb P (joinCount P y) := rfl

theorem Lrow_eq_splitCount (P : Plan) (y : Int) : Lrow P y = Lb P (splitCount P y) := rfl

theorem joinCount_le (P : Plan) (y : Int) : joinCount P y ≤ P.length := by
  have := List.countP_le_length (p := fun i => decide (joinLine P i ≤ y))
    (l := List.range P.length)
  rw [List.length_range] at this
  exact this

theorem splitCount_le (P : Plan) (y : Int) : splitCount P y ≤ P.length := by
  have := List.countP_le_length (p := fun i => decide (splitLine P i ≤ y))
    (l := List.range P.length)
  rw [List.length_range] at this
  exact this

theorem lt_joinCount_iff (P : Plan) (y : Int) {k : Nat} (hk : k < P.length) :
    k < joinCount P y ↔ joinLine P k ≤ y :=
  countP_sorted (joinLine P) y (List.range P.length)
    (List.pairwise_lt_range.imp (fun h => joinLine_lt P h)) k k (List.getElem?_range hk)

theorem lt_splitCount_iff (P : Plan) (y : Int) {k : Nat} (hk : k < P.length) :
    k < splitCount P y ↔ splitLine P k ≤ y :=
  countP_sorted (splitLine P) y (List.range P.length)
    (List.pairwise_lt_range.imp (fun h => splitLine_lt P h)) k k (List.getElem?_range hk)

theorem joinCount_eq (P : Plan) (y : Int) (c : Nat) (hc : c ≤ P.length)
    (h1 : ∀ k, k < c → joinLine P k ≤ y) (h2 : c < P.length → y < joinLine P c) :
    joinCount P y = c :=
  countP_range_eq (joinLine P) y P.length c hc h1
    (fun _ hi hn => Int.lt_of_lt_of_le (h2 (by omega)) (joinLine_le P hi))

theorem splitCount_eq (P : Plan) (y : Int) (c : Nat) (hc : c ≤ P.length)
    (h1 : ∀ k, k < c → splitLine P k ≤ y) (h2 : c < P.length → y < splitLine P c) :
    splitCount P y = c :=
  countP_range_eq (splitLine P) y P.length c hc h1
    (fun _ hi hn => Int.lt_of_lt_of_le (h2 (by omega)) (splitLine_le P hi))

theorem joinCount_mono (P : Plan) {y y' : Int} (h : y ≤ y') : joinCount P y ≤ joinCount P y' := by
  unfold joinCount
  apply countP_decide_mono
  intro i _ hi
  omega

theorem splitCount_mono (P : Plan) {y y' : Int} (h : y ≤ y') :
    splitCount P y ≤ splitCount P y' := by
  unfold splitCount
  apply countP_decide_mono
  intro i _ hi
  omega

theorem Rrow_mono (P : Plan) {y y' : Int} (h : y ≤ y') : Rrow P y ≤ Rrow P y' :=
  Rb_mono P (joinCount_mono P h)

theorem Lrow_mono (P : Plan) {y y' : Int} (h : y ≤ y') : Lrow P y ≤ Lrow P y' :=
  Lb_mono P (splitCount_mono P h)

theorem nIn_mono (P : Plan) {y y' : Int} (h : y ≤ y') : nIn P y ≤ nIn P y' := by
  unfold nIn
  apply countP_decide_mono
  intro s _ hs
  omega

theorem nOut_mono (P : Plan) {y y' : Int} (h : y ≤ y') : nOut P y ≤ nOut P y' := by
  unfold nOut
  apply countP_decide_mono
  intro s _ hs
  omega

/-- At most one signal leaves on a line. -/
theorem nOut_step (P : Plan) (y : Int) : nOut P y ≤ nOut P (y - 1) + 1 := by
  by_cases h : ∃ s, s ∈ signals P ∧ s.exit = y
  · obtain ⟨s, hs, hsy⟩ := h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
    have := nOut_exit P hk
    rw [← hsy]
    omega
  · have := nOut_stable P y (fun s hs h' => h ⟨s, hs, h'⟩)
    omega

/-- At most one signal enters on a line. -/
theorem nIn_step (P : Plan) (y : Int) : nIn P y ≤ nIn P (y - 1) + 1 := by
  by_cases h : ∃ s, s ∈ signals P ∧ s.entry = y
  · obtain ⟨s, hs, hsy⟩ := h
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
    have := nIn_entry P hk
    rw [← hsy]
    omega
  · have := nIn_stable P y (fun s hs h' => h ⟨s, hs, h'⟩)
    omega

/-! ## The highest top line and the lowest bottom line of the branches -/

/-- The highest top line of the upper branch of step `i`: the top line of the slot of the
marker `0` of the first stored bit that the step creates. -/
def topLine (P : Plan) (i : Nat) : Int := (base P i + 20) * 2126 + 57402 * Rb P i

/-- The lowest bottom line of the lower branch of step `i`: the bottom line of the slot of the
marker `5` of the last stored bit that the step removes. It lies `2214` rows above the line of
the marker `0` of the stored bit `Lb P (i + 1)` on the level `base P i + 424`; the value is
written without a subtraction. -/
def botLine (P : Plan) (i : Nat) : Int :=
  (base P i + 422) * 2126 + 57402 * Lb P (i + 1) + 2038

theorem topLine_lt_joinLine (P : Plan) (i : Nat) : topLine P i < joinLine P i := by
  unfold topLine joinLine
  omega

theorem joinLine_lt_topLine (P : Plan) (i : Nat) : joinLine P i < topLine P (i + 1) := by
  have := (base_succ P i).1
  have := Rb_mono P (Nat.le_add_right i 1)
  unfold joinLine topLine
  omega

theorem splitLine_lt_botLine (P : Plan) (i : Nat) : splitLine P i < botLine P i := by
  unfold splitLine botLine
  omega

theorem botLine_lt_splitLine (P : Plan) (i : Nat) : botLine P i < splitLine P (i + 1) := by
  have := (base_succ P i).1
  have := Lb_mono P (Nat.le_add_right (i + 1) 1)
  unfold botLine splitLine
  omega

theorem joinLine_lt_splitLine (P : Plan) (i : Nat) : joinLine P 0 < splitLine P i := by
  have := Lb_mono P (Nat.zero_le (i + 1))
  have := Rb_zero P
  unfold joinLine splitLine
  have := base_mono P (Nat.zero_le i)
  omega

/-- In the rows from the highest top line of the upper branch of step `i` (or from the join
line of the step before) to the row above its join line, exactly the join lines of the steps
before `i` are at most the row. -/
theorem joinCount_of_lt {P : Plan} {i : Nat} (hi : i < P.length) {y : Int}
    (h1 : ∀ k, i = k + 1 → joinLine P k ≤ y) (h2 : y < joinLine P i) : joinCount P y = i := by
  apply joinCount_eq P y i (Nat.le_of_lt hi)
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact Int.le_trans (joinLine_le P (show k ≤ j by omega)) (h1 j rfl)
  · intro _; exact h2

theorem joinCount_of_upper {P : Plan} {i : Nat} (hi : i < P.length) {y : Int}
    (h1 : topLine P i - 1 ≤ y) (h2 : y < joinLine P i) : joinCount P y = i := by
  apply joinCount_of_lt hi _ h2
  intro k hk
  subst hk
  have := joinLine_lt_topLine P k
  omega

/-- In the rows from the split line of step `i` to the lowest bottom line of its lower branch,
exactly the split lines of the steps up to `i` are at most the row. -/
theorem splitCount_of_lower {P : Plan} {i : Nat} (hi : i < P.length) {y : Int}
    (h1 : splitLine P i ≤ y) (h2 : y ≤ botLine P i) : splitCount P y = i + 1 := by
  apply splitCount_eq P y (i + 1) hi
  · intro k hk
    exact Int.le_trans (splitLine_le P (show k ≤ i by omega)) h1
  · intro _
    have := botLine_lt_splitLine P i
    omega

/-! ## Windows of levels -/

theorem stepSigs_bounds {P : Plan} {i : Nat} {s : Signal} (h : s ∈ stepSigs P i) :
    base P i + 220 ≤ s.level ∧ s.level + 27 * s.allow ≤ base P i + 321 ∧ s.lo = Lb P i ∧
      s.hi = Rb P (i + 1) := by
  rcases stepSigs_cases P i with h' | h' | ⟨a, ha, h' | h'⟩ <;> rw [h'] at h
  · simp at h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega, rfl, rfl⟩
  · simp only [List.mem_singleton] at h
    subst h
    exact ⟨by dsimp only; omega, by dsimp only; omega, rfl, rfl⟩
  · simp only [List.mem_singleton] at h
    subst h
    exact ⟨by dsimp only; omega, by dsimp only; omega, rfl, rfl⟩

/-- The only signal whose level lies between `base P i + 15` and `base P i + 218` is the last
guard of step `i`. -/
theorem sig_window_upper {P : Plan} {s : Signal} (hs : s ∈ signals P) {i : Nat}
    (h1 : base P i + 15 ≤ s.level) (h2 : s.level < base P i + 219) :
    s = guard P i (nGuards P i - 1) := by
  obtain ⟨i', _, h | h⟩ := mem_signals.mp hs
  · obtain ⟨e, he, rfl⟩ := mem_guards.mp h
    cases i' with
    | zero => simp [nGuards] at he
    | succ k =>
      have hb := guard_level_bounds P k e he
      have hki : k + 1 = i := by
        rcases Nat.lt_trichotomy (k + 1) i with hlt | heq | hgt
        · have := base_lt P hlt; omega
        · exact heq
        · have := base_mono P (show i ≤ k by omega); omega
      subst hki
      have he' : e + 1 = nGuards P (k + 1) := by
        rcases Nat.lt_or_ge (e + 1) (nGuards P (k + 1)) with hlt | hge
        · have := hb.2.2.2 hlt; omega
        · omega
      have : e = nGuards P (k + 1) - 1 := by omega
      rw [this]
  · exfalso
    have hb := stepSigs_bounds h
    rcases Nat.lt_trichotomy i' i with hlt | heq | hgt
    · have := base_lt P hlt; omega
    · subst heq; omega
    · have := base_lt P hgt; omega

/-- The only signal whose level lies between `base P i + 340` and `base P i + 423` is the first
guard of step `i + 1`. -/
theorem sig_window_lower {P : Plan} {s : Signal} (hs : s ∈ signals P) {i : Nat}
    (h1 : base P i + 340 ≤ s.level) (h2 : s.level < base P i + 424) :
    s = guard P (i + 1) 0 := by
  obtain ⟨i', _, h | h⟩ := mem_signals.mp hs
  · obtain ⟨e, he, rfl⟩ := mem_guards.mp h
    cases i' with
    | zero => simp [nGuards] at he
    | succ k =>
      have hb := guard_level_bounds P k e he
      have hki : k = i := by
        rcases Nat.lt_trichotomy k i with hlt | heq | hgt
        · have := base_mono P (show k + 1 ≤ i by omega); omega
        · exact heq
        · have := base_lt P hgt; omega
      subst hki
      cases e with
      | zero => rfl
      | succ e =>
        have := guard_level_succ P k e
        omega
  · exfalso
    have hb := stepSigs_bounds h
    rcases Nat.lt_trichotomy i' i with hlt | heq | hgt
    · have := base_lt P hlt; omega
    · subst heq; omega
    · have := base_lt P hgt; omega

/-- A signal of level at most `base P i + 14` leaves above the highest top line of the upper
branch of step `i`. -/
theorem exit_lt_topLine {P : Plan} {s : Signal} (hs : s ∈ signals P) (i : Nat)
    (h : s.level ≤ base P i + 14) : s.exit < topLine P i := by
  unfold Signal.exit topLine
  rcases sig_cases hs with ⟨k, _, a1, _, a3, _, a5⟩ | ⟨j, _, a1, a2, _, a5, _⟩
  · have hki : k + 1 ≤ i := by
      apply Nat.le_of_not_gt
      intro hgt
      have := base_mono P (show i ≤ k by omega)
      omega
    have := Rb_mono P hki
    rw [a3, a5]
    omega
  · have hji : j < i := by
      apply Nat.lt_of_not_ge
      intro hge
      have := base_mono P hge
      omega
    have := Rb_mono P (show j + 1 ≤ i by omega)
    have := base_lt P hji
    rw [a5]
    omega

/-- A signal of level at least `base P i + 424` enters below the lowest bottom line of the lower
branch of step `i`. -/
theorem botLine_lt_entry {P : Plan} {s : Signal} (hs : s ∈ signals P) (i : Nat)
    (h : base P i + 424 ≤ s.level) : botLine P i < s.entry := by
  unfold Signal.entry botLine
  rcases sig_cases hs with ⟨k, _, _, a2, _, a4, _⟩ | ⟨j, _, _, a2, a4, _, _⟩
  · have hik : i + 1 ≤ k + 1 := by
      apply Nat.le_of_not_gt
      intro hgt
      have := base_mono P (show k + 1 ≤ i by omega)
      omega
    have := Lb_mono P hik
    rw [a4]
    omega
  · have hij : i + 1 ≤ j := by
      apply Nat.le_of_not_gt
      intro hgt
      have := base_mono P (show j ≤ i by omega)
      omega
    have := Lb_mono P hij
    rw [a4]
    omega

/-! ## The counts of signals near the branches -/

theorem nOut_le_nMinus {P : Plan} {i : Nat} {y : Int} (hy : y < joinLine P i) :
    nOut P y ≤ nMinus P i := by
  unfold nOut nMinus
  apply countP_decide_mono
  intro s hs h
  apply Nat.lt_of_not_ge
  intro hge
  have := join_lt_exit hs i hge
  omega

/-- From the row above the highest top line of the upper branch of step `i` on, all signals up
to the last guard of step `i` except possibly this guard have left. -/
theorem nMinus_le_nOut {P : Plan} {i : Nat} {y : Int} (hy : topLine P i - 1 ≤ y) :
    nMinus P i ≤ nOut P y + 1 := by
  unfold nMinus nOut
  have h1 := countP_le_add (signals P) (fun s => decide (s.level < base P i + 219))
    (fun s => decide (s.exit ≤ y))
  have h2 : (signals P).countP
      (fun s => decide (s.level < base P i + 219) && !decide (s.exit ≤ y)) ≤ 1 := by
    apply countP_le_one (signals_nodup P) _ (guard P i (nGuards P i - 1))
    intro s hs hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Int.not_le] at hp
    apply sig_window_upper hs _ hp.1
    apply Nat.le_of_not_gt
    intro hlt
    have := exit_lt_topLine hs i (by omega)
    omega
  omega

theorem nPlus_le_nIn {P : Plan} {i : Nat} {y : Int} (hy : splitLine P i ≤ y) :
    nPlus P i ≤ nIn P y := by
  unfold nPlus nIn
  apply countP_decide_mono
  intro s hs h
  have := entry_lt_split hs i h
  omega

/-- Up to the lowest bottom line of the lower branch of step `i`, at most one signal after the
signals of step `i` has entered: the first guard of step `i + 1`. -/
theorem nIn_le_nPlus {P : Plan} {i : Nat} {y : Int} (hy : y ≤ botLine P i) :
    nIn P y ≤ nPlus P i + 1 := by
  unfold nIn nPlus
  have h1 := countP_le_add (signals P) (fun s => decide (s.entry ≤ y))
    (fun s => decide (s.level < base P i + 340))
  have h2 : (signals P).countP
      (fun s => decide (s.entry ≤ y) && !decide (s.level < base P i + 340)) ≤ 1 := by
    apply countP_le_one (signals_nodup P) _ (guard P (i + 1) 0)
    intro s hs hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, Nat.not_lt] at hp
    apply sig_window_lower hs hp.2
    apply Nat.lt_of_not_ge
    intro hge
    have := botLine_lt_entry hs i hge
    omega
  omega

/-! ## The ends of the main interval -/

/-- The left end of the main interval of row `y`. -/
def mLeft (P : Plan) (y : Int) : Int := xi P (Lrow P y) (nIn P y)

/-- The column after the right end of the main interval of row `y`. -/
def mRight (P : Plan) (y : Int) : Int := xi P (Rrow P y) (nOut P y) - 2126

/-- The left end of the upper branch of step `i`. -/
def uLeft (P : Plan) (i : Nat) : Int := xi P (Rb P i) (nMinus P i)

/-- The column after the right end of the upper branch of step `i`. -/
def uRight (P : Plan) (i : Nat) : Int := xi P (Rb P (i + 1)) (nMinus P i) - 2126

/-- The left end of the lower branch of step `i`. -/
def lLeft (P : Plan) (i : Nat) : Int := xi P (Lb P i) (nPlus P i)

/-- The column after the right end of the lower branch of step `i`. -/
def lRight (P : Plan) (i : Nat) : Int := xi P (Lb P (i + 1)) (nPlus P i) - 2126

theorem mainPart_iff (P : Plan) (c : Cell) : mainPart P c ↔
    joinLine P 0 ≤ c.2 ∧ c.2 < splitLine P (P.length - 1) ∧ mLeft P c.2 ≤ c.1 ∧
      c.1 < mRight P c.2 :=
  Iff.rfl

/-- In the rows from the row above the highest top line of the upper branch of step `i` to
the row above its join line, the main interval ends at least `2099` columns before the
branch. -/
theorem mRight_upper {P : Plan} {i : Nat} (hi : i < P.length) {y : Int}
    (h1 : topLine P i - 1 ≤ y) (h2 : y < joinLine P i) : mRight P y + 2099 ≤ uLeft P i := by
  have hR : Rrow P y = Rb P i := by
    rw [Rrow_eq_joinCount, joinCount_of_upper hi h1 h2]
  have := nMinus_le_nOut (P := P) h1
  unfold mRight uLeft xi
  rw [hR]
  omega

/-- In the rows from the split line of step `i` to the lowest bottom line of its lower
branch, the main interval begins at least `2099` columns after the branch. -/
theorem lRight_lt_mLeft {P : Plan} {i : Nat} (hi : i + 1 < P.length) {y : Int}
    (h1 : splitLine P i ≤ y) (h2 : y ≤ botLine P i) : lRight P i + 2099 ≤ mLeft P y := by
  have hL : Lrow P y = Lb P (i + 1) := by
    rw [Lrow_eq_splitCount, splitCount_of_lower (by omega) h1 h2]
  have := nIn_le_nPlus (P := P) h2
  unfold mLeft lRight xi
  rw [hL]
  omega

/-- **Every row of the main part contains a stored bit.** The main interval is at least `13436`
columns wide. -/
theorem mLeft_lt_mRight {P : Plan} (hP : Valid P) {y : Int} (h1 : joinLine P 0 ≤ y)
    (h2 : y < splitLine P (P.length - 1)) : mLeft P y + 13436 ≤ mRight P y := by
  have := Lrow_lt_Rrow hP h1 h2
  have := nOut_le_nIn hP y
  unfold mLeft mRight xi
  omega

/-- If the split line of step `k` is at most the join line of step `c ≥ 1`, then the stored bit
`Lb P (k + 1)` exists before step `c`. -/
theorem lb_lt_rb_of_split_le_join {P : Plan} (hP : Valid P) {k c : Nat} (hc : c < P.length)
    (hc1 : 1 ≤ c) (h : splitLine P k ≤ joinLine P c) : Lb P (k + 1) < Rb P c := by
  rcases Nat.lt_or_ge k c with hkc | hkc
  · have := Lb_mono P (show k + 1 ≤ c by omega)
    have := hP.lb_lt_rb hc1 hc
    omega
  · have := base_mono P hkc
    unfold splitLine joinLine at h
    omega

/-- If the split line of step `k` is at most the join line of step `c`, then the stored bits
removed by the steps up to `k` were created before step `c`. -/
theorem lb_le_rb_of_split_le_join {P : Plan} (hP : Valid P) {k c : Nat} (hc : c < P.length)
    (h : splitLine P k ≤ joinLine P c) : Lb P (k + 1) ≤ Rb P c := by
  rcases Nat.lt_or_ge k c with hkc | hkc
  · have := Lb_mono P (show k + 1 ≤ c by omega)
    have := Lb_le_Rb hP (Nat.le_of_lt hc)
    omega
  · have := base_mono P hkc
    unfold splitLine joinLine at h
    omega

/-- If the join line of step `c` is at least the split line of step `i`, then the stored bits
that remain after step `i` begin before the bits created before step `c`. -/
theorem lb_lt_rb_of_split_le_join' {P : Plan} {i c : Nat} (hc : c ≤ i)
    (h : splitLine P i ≤ joinLine P c) : Lb P (i + 1) < Rb P c := by
  have := base_mono P hc
  unfold splitLine joinLine at h
  omega

theorem Lrow_lt_Rrow_prev {P : Plan} (hP : Valid P) {y : Int} (h1 : joinLine P 0 < y)
    (h2 : y < splitLine P (P.length - 1)) : Lrow P y < Rrow P (y - 1) := by
  by_cases hj : ∃ c, c < P.length ∧ joinLine P c = y
  · obtain ⟨c, hc, hcy⟩ := hj
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; omega
      · exact h0
    have hR : Rrow P (y - 1) = Rb P c := by
      rw [Rrow_eq_joinCount]
      apply congrArg
      apply joinCount_of_lt hc _ (by omega)
      intro k hk
      subst hk
      have := joinLine_lt P (show k < k + 1 by omega)
      omega
    rw [hR, Lrow_eq_splitCount]
    rcases Nat.eq_zero_or_pos (splitCount P y) with h0 | h0
    · rw [h0, Lb_zero]
      have := Rb_mono P hc1
      rw [hP.Rb_one] at this
      omega
    · obtain ⟨k, hk⟩ : ∃ k, splitCount P y = k + 1 := ⟨splitCount P y - 1, by omega⟩
      have hkl : k < P.length := by have := splitCount_le P y; omega
      have hs := (lt_splitCount_iff P y hkl).mp (by omega)
      rw [hk]
      exact lb_lt_rb_of_split_le_join hP hc hc1 (by omega)
  · have hR := Rrow_stable P y (fun i hi h => hj ⟨i, hi, h⟩)
    rw [← hR]
    exact Lrow_lt_Rrow hP (by omega) h2

/-- **The main intervals of consecutive rows overlap.** -/
theorem main_overlap {P : Plan} (hP : Valid P) {y : Int} (h1 : joinLine P 0 < y)
    (h2 : y < splitLine P (P.length - 1)) :
    mLeft P (y - 1) + 2126 < mRight P y ∧ mLeft P y + 2126 < mRight P (y - 1) := by
  have hA := Lrow_lt_Rrow_prev hP h1 h2
  have hB := Lrow_lt_Rrow hP (show joinLine P 0 ≤ y - 1 by omega) (by omega)
  have hRm : Rrow P (y - 1) ≤ Rrow P y := Rrow_mono P (by omega)
  have hin : nIn P (y - 1) ≤ nIn P y := nIn_mono P (by omega)
  have hio := nOut_le_nIn hP (y - 1)
  have hout := nOut_step P y
  unfold mLeft mRight xi
  constructor <;> omega

end Tiling.Sq3.Shape
