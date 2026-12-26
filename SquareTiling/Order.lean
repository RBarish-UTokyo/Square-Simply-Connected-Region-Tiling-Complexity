module

public import SquareTiling.Region
import Lean.Elab.Tactic.Omega

/-!
# The order of the lines

The levels of a stored bit are sheared by `57402` rows per stored bit, so a level of a step is
not a set of rows of the region. What matters is the order of the lines at each end of the
main part, and this order is the same as the order of the levels. This file proves:

* entry lines and exit lines increase strictly with the level of the signal, join lines and
  split lines with the number of the step;
* the entry line of a signal lies above the split line of step `i` exactly if its level is
  less than `base P i + 340`, and its exit line lies above the join line of step `i` exactly if
  its level is less than `base P i + 219`;
* consequently, the counts that define the main part take the expected values on the entry
  and exit lines of the signals and on the join and split lines of the steps;
* entry and exit lines are odd, join and split lines are even;
* every signal of a valid plan has its entry line above its exit line, and every row of the
  main part of a valid plan contains a stored bit.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Counting in sorted lists -/

/-- If the elements of a list with index less than `c` satisfy `f a ≤ y` and the others do
not, then `c` elements satisfy `f a ≤ y`. -/
theorem countP_eq_of_split {α : Type} (f : α → Int) (y : Int) :
    ∀ (l : List α) (c : Nat), c ≤ l.length →
      (∀ k a, l[k]? = some a → k < c → f a ≤ y) →
      (∀ k a, l[k]? = some a → c ≤ k → y < f a) →
      l.countP (fun a => decide (f a ≤ y)) = c := by
  intro l
  induction l with
  | nil => intro c hc _ _; simp at hc; simp [hc]
  | cons a l ih =>
    intro c hc h1 h2
    cases c with
    | zero =>
      rw [List.countP_eq_zero]
      intro b hb
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
      have := h2 k b hk (Nat.zero_le _)
      simp only [decide_eq_true_eq]
      omega
    | succ c =>
      have ha := h1 0 a rfl (Nat.succ_pos _)
      rw [List.countP_cons_of_pos (by simpa using ha)]
      rw [ih c (by simpa using hc)
        (fun k b hk hkc => h1 (k + 1) b (by rw [List.getElem?_cons_succ]; exact hk) (by omega))
        (fun k b hk hkc => h2 (k + 1) b (by rw [List.getElem?_cons_succ]; exact hk) (by omega))]

/-- In a list that is sorted strictly by `f`, the element with index `k` satisfies `f a ≤ y`
exactly if `k` is less than the number of elements that satisfy it. -/
theorem countP_sorted {α : Type} (f : α → Int) (y : Int) :
    ∀ (l : List α), l.Pairwise (fun a b => f a < f b) → ∀ (k : Nat) (a : α), l[k]? = some a →
      (k < l.countP (fun a => decide (f a ≤ y)) ↔ f a ≤ y) := by
  intro l
  induction l with
  | nil => intro _ k a hk; simp at hk
  | cons x l ih =>
    intro hs k a hk
    rw [List.pairwise_cons] at hs
    by_cases hx : f x ≤ y
    · rw [List.countP_cons_of_pos (by simpa using hx)]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp [hx]
      | succ k =>
        rw [List.getElem?_cons_succ] at hk
        rw [← ih hs.2 k a hk]
        omega
    · rw [List.countP_cons_of_neg (by simpa using hx)]
      have hz : l.countP (fun a => decide (f a ≤ y)) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb
        have := hs.1 b hb
        simp only [decide_eq_true_eq]
        omega
      rw [hz]
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp [hx]
      | succ k =>
        rw [List.getElem?_cons_succ] at hk
        have := hs.1 a (List.mem_iff_getElem?.mpr ⟨k, hk⟩)
        constructor
        · intro h; omega
        · intro h; omega

theorem countP_decide_congr {α : Type} {l : List α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x ∈ l, p x ↔ q x) :
    l.countP (fun x => decide (p x)) = l.countP (fun x => decide (q x)) :=
  List.countP_congr (fun x hx => by simp [h x hx])

theorem countP_decide_mono {α : Type} {l : List α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x ∈ l, p x → q x) :
    l.countP (fun x => decide (p x)) ≤ l.countP (fun x => decide (q x)) :=
  List.countP_mono_left (fun x hx => by simpa using h x hx)

/-- The number of `i < n` with `f i ≤ y`, for a function that passes `y` at `c`. -/
theorem countP_range_eq (f : Nat → Int) (y : Int) (n c : Nat) (hc : c ≤ n)
    (h1 : ∀ i, i < c → f i ≤ y) (h2 : ∀ i, c ≤ i → i < n → y < f i) :
    (List.range n).countP (fun i => decide (f i ≤ y)) = c := by
  apply countP_eq_of_split f y (List.range n) c (by simpa using hc)
  · intro k a hk hkc
    have hlt : k < n := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simpa using this
    rw [List.getElem?_range hlt] at hk
    cases hk
    exact h1 k hkc
  · intro k a hk hkc
    have hlt : k < n := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      simpa using this
    rw [List.getElem?_range hlt] at hk
    cases hk
    exact h2 k hkc hlt

/-! ## Join lines and split lines -/

theorem joinLine_lt (P : Plan) {i k : Nat} (h : i < k) : joinLine P i < joinLine P k := by
  have h1 := base_lt P h
  have h2 := Rb_mono P (Nat.le_of_lt h)
  unfold joinLine
  omega

theorem splitLine_lt (P : Plan) {i k : Nat} (h : i < k) : splitLine P i < splitLine P k := by
  have h1 := base_lt P h
  have h2 := Lb_mono P (show i + 1 ≤ k + 1 by omega)
  unfold splitLine
  omega

theorem joinLine_le (P : Plan) {i k : Nat} (h : i ≤ k) : joinLine P i ≤ joinLine P k := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Int.le_refl _
  · exact Int.le_of_lt (joinLine_lt P h)

theorem splitLine_le (P : Plan) {i k : Nat} (h : i ≤ k) : splitLine P i ≤ splitLine P k := by
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · exact Int.le_refl _
  · exact Int.le_of_lt (splitLine_lt P h)

/-- If exactly the join lines of the steps before step `c` are at most `y`, then the stored
bits of row `y` end before the stored bit `Rb P c`. -/
theorem Rrow_eq (P : Plan) (y : Int) (c : Nat) (hc : c ≤ P.length)
    (h1 : ∀ k, c = k + 1 → joinLine P k ≤ y) (h2 : c < P.length → y < joinLine P c) :
    Rrow P y = Rb P c := by
  unfold Rrow
  rw [countP_range_eq (joinLine P) y P.length c hc]
  · intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    exact Int.le_trans (joinLine_le P (by omega)) (h1 k rfl)
  · intro i hi hn
    exact Int.lt_of_lt_of_le (h2 (by omega)) (joinLine_le P hi)

/-- If exactly the split lines of the steps before step `c` are at most `y`, then the stored
bits of row `y` begin with the stored bit `Lb P c`. -/
theorem Lrow_eq (P : Plan) (y : Int) (c : Nat) (hc : c ≤ P.length)
    (h1 : ∀ k, c = k + 1 → splitLine P k ≤ y) (h2 : c < P.length → y < splitLine P c) :
    Lrow P y = Lb P c := by
  unfold Lrow
  rw [countP_range_eq (splitLine P) y P.length c hc]
  · intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    exact Int.le_trans (splitLine_le P (by omega)) (h1 k rfl)
  · intro i hi hn
    exact Int.lt_of_lt_of_le (h2 (by omega)) (splitLine_le P hi)

/-- On the join line of step `i` and below it, up to the next join line, the stored bits end
before `Rb P (i + 1)`. -/
theorem Rrow_join (P : Plan) {i : Nat} (hi : i < P.length) {y : Int} (h1 : joinLine P i ≤ y)
    (h2 : i + 1 < P.length → y < joinLine P (i + 1)) : Rrow P y = Rb P (i + 1) :=
  Rrow_eq P y (i + 1) hi (fun k hk => by cases hk; exact h1) h2

/-- Above the join line of step `i`, from the join line before it, the stored bits end before
`Rb P i`. -/
theorem Rrow_before (P : Plan) {i : Nat} (hi : i < P.length) {y : Int}
    (h1 : ∀ k, i = k + 1 → joinLine P k ≤ y) (h2 : y < joinLine P i) : Rrow P y = Rb P i :=
  Rrow_eq P y i (Nat.le_of_lt hi) h1 (fun _ => h2)

theorem Lrow_split (P : Plan) {i : Nat} (hi : i < P.length) {y : Int} (h1 : splitLine P i ≤ y)
    (h2 : i + 1 < P.length → y < splitLine P (i + 1)) : Lrow P y = Lb P (i + 1) :=
  Lrow_eq P y (i + 1) hi (fun k hk => by cases hk; exact h1) h2

theorem Lrow_before (P : Plan) {i : Nat} (hi : i < P.length) {y : Int}
    (h1 : ∀ k, i = k + 1 → splitLine P k ≤ y) (h2 : y < splitLine P i) : Lrow P y = Lb P i :=
  Lrow_eq P y i (Nat.le_of_lt hi) h1 (fun _ => h2)

/-! ## Entry lines and exit lines -/

theorem entry_lt_of_sigLt {s s' : Signal} (h : SigLt s s') : s.entry < s'.entry := by
  unfold SigLt at h
  unfold Signal.entry
  omega

theorem exit_lt_of_sigLt {s s' : Signal} (h : SigLt s s') : s.exit < s'.exit := by
  unfold SigLt at h
  unfold Signal.exit
  omega

theorem level_lt_of_sigLt {s s' : Signal} (h : SigLt s s') : s.level < s'.level := by
  unfold SigLt at h
  omega

/-- The signals are sorted by their entry lines. -/
theorem signals_entry_sorted (P : Plan) :
    (signals P).Pairwise (fun s s' => s.entry < s'.entry) :=
  (signals_pairwise P).imp entry_lt_of_sigLt

/-- The signals are sorted by their exit lines. -/
theorem signals_exit_sorted (P : Plan) :
    (signals P).Pairwise (fun s s' => s.exit < s'.exit) :=
  (signals_pairwise P).imp exit_lt_of_sigLt

/-- Entry lines and exit lines are odd. -/
theorem entry_exit_odd (s : Signal) : s.entry % 2 = 1 ∧ s.exit % 2 = 1 := by
  unfold Signal.entry Signal.exit
  omega

/-- Join lines and split lines are even. -/
theorem join_split_even (P : Plan) (i : Nat) : joinLine P i % 2 = 0 ∧ splitLine P i % 2 = 0 := by
  unfold joinLine splitLine
  omega

/-- A signal of level less than `base P i + 340` enters above the split line of step `i`. -/
theorem entry_lt_split {P : Plan} {s : Signal} (hs : s ∈ signals P) (i : Nat)
    (h : s.level < base P i + 340) : s.entry < splitLine P i := by
  unfold Signal.entry splitLine
  rcases sig_cases hs with ⟨k, _, h1, _, _, h4, _⟩ | ⟨j, _, h1, _, h4, _, _⟩
  · have hki : k < i := by
      apply Nat.lt_of_not_ge
      intro hge
      have := base_mono P hge
      omega
    have := Lb_mono P (show k + 1 ≤ i + 1 by omega)
    omega
  · have hji : j ≤ i := by
      apply Nat.le_of_not_gt
      intro hgt
      have := base_lt P hgt
      omega
    have := Lb_mono P (show j ≤ i + 1 by omega)
    omega

/-- A signal of level at least `base P i + 340` enters below the split line of step `i`. -/
theorem split_lt_entry {P : Plan} {s : Signal} (hs : s ∈ signals P) (i : Nat)
    (h : base P i + 340 ≤ s.level) : splitLine P i < s.entry := by
  unfold Signal.entry splitLine
  rcases sig_cases hs with ⟨k, _, _, h2, _, h4, _⟩ | ⟨j, _, _, h2, h4, _, _⟩
  · have hki : i < k + 1 := by
      apply Nat.lt_of_not_ge
      intro hge
      have := base_mono P hge
      omega
    have := Lb_mono P (show i + 1 ≤ k + 1 by omega)
    omega
  · have hji : i < j := by
      apply Nat.lt_of_not_ge
      intro hge
      have := base_mono P hge
      omega
    have := Lb_mono P (show i + 1 ≤ j by omega)
    omega

/-- A signal of level less than `base P i + 219` leaves above the join line of step `i`. -/
theorem exit_lt_join {P : Plan} {s : Signal} (hs : s ∈ signals P) (i : Nat)
    (h : s.level < base P i + 219) : s.exit < joinLine P i := by
  unfold Signal.exit joinLine
  rcases sig_cases hs with ⟨k, _, h1, _, h3, _, h5⟩ | ⟨j, _, h1, h2, _, h5, _⟩
  · have hki : k < i := by
      apply Nat.lt_of_not_ge
      intro hge
      have := base_mono P hge
      omega
    have := Rb_mono P (show k + 1 ≤ i by omega)
    omega
  · have hji : j < i := by
      apply Nat.lt_of_not_ge
      intro hge
      have := base_mono P hge
      omega
    have := Rb_mono P (show j + 1 ≤ i by omega)
    have := base_lt P hji
    omega

/-- A signal of level at least `base P i + 219` leaves below the join line of step `i`. -/
theorem join_lt_exit {P : Plan} {s : Signal} (hs : s ∈ signals P) (i : Nat)
    (h : base P i + 219 ≤ s.level) : joinLine P i < s.exit := by
  unfold Signal.exit joinLine
  rcases sig_cases hs with ⟨k, _, h1, h2, _, _, h5⟩ | ⟨j, _, h1, h2, _, h5, _⟩
  · have hki : i ≤ k := by
      apply Nat.le_of_not_gt
      intro hgt
      have := base_mono P (show k + 1 ≤ i by omega)
      omega
    have := Rb_mono P (show i ≤ k + 1 by omega)
    have := base_mono P hki
    omega
  · have hji : i ≤ j := by
      apply Nat.le_of_not_gt
      intro hgt
      have := base_lt P hgt
      omega
    have := Rb_mono P (show i ≤ j + 1 by omega)
    have := base_mono P hji
    omega

/-! ## The counts on the lines of the steps -/

/-- On the split line of step `i` and in the row above it, exactly the signals up to the
signals of step `i` have entered. -/
theorem nIn_split (P : Plan) (i : Nat) {y : Int} (h1 : splitLine P i - 1 ≤ y)
    (h2 : y ≤ splitLine P i) : nIn P y = nPlus P i := by
  unfold nIn nPlus
  apply countP_decide_congr
  intro s hs
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro hge
    have := split_lt_entry hs i hge
    omega
  · intro h
    have := entry_lt_split hs i h
    omega

/-- On the join line of step `i` and in the row above it, exactly the signals up to the last
guard of step `i` have left. -/
theorem nOut_join (P : Plan) (i : Nat) {y : Int} (h1 : joinLine P i - 1 ≤ y)
    (h2 : y ≤ joinLine P i) : nOut P y = nMinus P i := by
  unfold nOut nMinus
  apply countP_decide_congr
  intro s hs
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro hge
    have := join_lt_exit hs i hge
    omega
  · intro h
    have := exit_lt_join hs i h
    omega

/-- On the entry line of a signal and in the row above it, the stored bits of the main part
begin with the first stored bit of the route of the signal. -/
theorem Lrow_entry {P : Plan} {s : Signal} (hs : s ∈ signals P) {y : Int}
    (h1 : s.entry - 1 ≤ y) (h2 : y ≤ s.entry) : Lrow P y = s.lo := by
  rcases sig_cases hs with ⟨k, hk, a1, a2, _, a4, _⟩ | ⟨j, hj, a1, a2, a4, _, _⟩
  · rw [a4]
    apply Lrow_split P (by omega)
    · have := split_lt_entry hs k (by omega)
      omega
    · intro _
      have := entry_lt_split hs (k + 1) (by omega)
      omega
  · rw [a4]
    apply Lrow_before P hj
    · intro k hk
      subst hk
      have := (base_succ P k).1
      have := split_lt_entry hs k (by omega)
      omega
    · have := entry_lt_split hs j (by omega)
      omega

/-- On the exit line of a signal and in the row above it, the stored bits of the main part
end with the last stored bit of the route of the signal. -/
theorem Rrow_exit {P : Plan} {s : Signal} (hs : s ∈ signals P) {y : Int}
    (h1 : s.exit - 1 ≤ y) (h2 : y ≤ s.exit) : Rrow P y = s.hi := by
  rcases sig_cases hs with ⟨k, hk, a1, a2, _, _, a5⟩ | ⟨j, hj, a1, a2, _, a5, _⟩
  · rw [a5]
    apply Rrow_join P (by omega)
    · have := join_lt_exit hs k (by omega)
      omega
    · intro _
      have := exit_lt_join hs (k + 1) (by omega)
      omega
  · rw [a5]
    apply Rrow_join P hj
    · have := join_lt_exit hs j (by omega)
      omega
    · intro _
      have := (base_succ P j).1
      have := exit_lt_join hs (j + 1) (by omega)
      omega

/-! ## Signals of valid plans -/

/-- The first step of a valid plan has no signals. -/
theorem stepSigs_zero {P : Plan} (hP : Valid P) : stepSigs P 0 = [] :=
  stepSigs_app hP.head

/-- The route of every signal of a valid plan is not empty. -/
theorem lo_lt_hi {P : Plan} (hP : Valid P) {s : Signal} (hs : s ∈ signals P) : s.lo < s.hi := by
  rcases sig_cases hs with ⟨k, hk, _, _, _, a4, a5⟩ | ⟨j, hj, _, _, a4, a5, hne⟩
  · rw [a4, a5]
    exact hP.pos k hk
  · rw [a4, a5]
    have hj0 : 1 ≤ j := by
      apply Nat.pos_of_ne_zero
      intro h0
      subst h0
      exact hne (stepSigs_zero hP)
    have := hP.lb_lt_rb hj0 hj
    have := Rb_mono P (Nat.le_add_right j 1)
    omega

/-- Every signal of a valid plan has its entry line above its exit line. -/
theorem entry_lt_exit {P : Plan} (hP : Valid P) {s : Signal} (hs : s ∈ signals P) :
    s.entry < s.exit := by
  have := lo_lt_hi hP hs
  unfold Signal.entry Signal.exit
  omega

/-- No signal has left before it has entered. -/
theorem nOut_le_nIn {P : Plan} (hP : Valid P) (y : Int) : nOut P y ≤ nIn P y := by
  unfold nOut nIn
  apply countP_decide_mono
  intro s hs h
  have := entry_lt_exit hP hs
  omega

/-- The signal with index `k` has entered and not left in row `y` exactly if `k` lies between
the numbers of signals that have left and that have entered. -/
theorem present_iff (P : Plan) (y : Int) {k : Nat} {s : Signal} (hk : (signals P)[k]? = some s) :
    (nOut P y ≤ k ∧ k < nIn P y) ↔ (s.entry ≤ y ∧ y < s.exit) := by
  have h1 := countP_sorted Signal.entry y (signals P) (signals_entry_sorted P) k s hk
  have h2 := countP_sorted Signal.exit y (signals P) (signals_exit_sorted P) k s hk
  unfold nOut nIn
  constructor
  · rintro ⟨a, b⟩
    refine ⟨h1.mp b, ?_⟩
    apply Int.lt_of_not_ge
    intro hge
    have := h2.mpr hge
    omega
  · rintro ⟨a, b⟩
    refine ⟨?_, h1.mpr a⟩
    apply Nat.le_of_not_gt
    intro hgt
    have := h2.mp hgt
    omega

/-- The signal with index `k` enters on line `t`: before, `k` signals have entered. -/
theorem nIn_entry (P : Plan) {k : Nat} {s : Signal} (hk : (signals P)[k]? = some s) :
    nIn P (s.entry - 1) = k ∧ nIn P s.entry = k + 1 := by
  have hlt : k < (signals P).length := (List.getElem?_eq_some_iff.mp hk).1
  have hpw := List.pairwise_iff_getElem.mp (signals_entry_sorted P)
  have hget : ∀ k' a, (signals P)[k']? = some a →
      (k' < k → a.entry < s.entry) ∧ (k < k' → s.entry < a.entry) ∧ (k' = k → a = s) := by
    intro k' a ha
    obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    refine ⟨fun h => hpw k' k hlt' hlt h, fun h => hpw k k' hlt hlt' h, fun h => by subst h; rfl⟩
  unfold nIn
  constructor
  · apply countP_eq_of_split Signal.entry _ _ k (Nat.le_of_lt hlt)
    · intro k' a ha hk'
      have := (hget k' a ha).1 hk'
      omega
    · intro k' a ha hk'
      rcases Nat.eq_or_lt_of_le hk' with h | h
      · have := (hget k' a ha).2.2 h.symm
        subst this
        omega
      · have := (hget k' a ha).2.1 h
        omega
  · apply countP_eq_of_split Signal.entry _ _ (k + 1) hlt
    · intro k' a ha hk'
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk') with h | h
      · have := (hget k' a ha).2.2 h
        subst this
        exact Int.le_refl _
      · exact Int.le_of_lt ((hget k' a ha).1 h)
    · intro k' a ha hk'
      exact (hget k' a ha).2.1 (by omega)

/-- The signal with index `k` leaves on line `t`: before, `k` signals have left. -/
theorem nOut_exit (P : Plan) {k : Nat} {s : Signal} (hk : (signals P)[k]? = some s) :
    nOut P (s.exit - 1) = k ∧ nOut P s.exit = k + 1 := by
  have hlt : k < (signals P).length := (List.getElem?_eq_some_iff.mp hk).1
  have hpw := List.pairwise_iff_getElem.mp (signals_exit_sorted P)
  have hget : ∀ k' a, (signals P)[k']? = some a →
      (k' < k → a.exit < s.exit) ∧ (k < k' → s.exit < a.exit) ∧ (k' = k → a = s) := by
    intro k' a ha
    obtain ⟨hlt', rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hk
    refine ⟨fun h => hpw k' k hlt' hlt h, fun h => hpw k k' hlt hlt' h, fun h => by subst h; rfl⟩
  unfold nOut
  constructor
  · apply countP_eq_of_split Signal.exit _ _ k (Nat.le_of_lt hlt)
    · intro k' a ha hk'
      have := (hget k' a ha).1 hk'
      omega
    · intro k' a ha hk'
      rcases Nat.eq_or_lt_of_le hk' with h | h
      · have := (hget k' a ha).2.2 h.symm
        subst this
        omega
      · have := (hget k' a ha).2.1 h
        omega
  · apply countP_eq_of_split Signal.exit _ _ (k + 1) hlt
    · intro k' a ha hk'
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk') with h | h
      · have := (hget k' a ha).2.2 h
        subst this
        exact Int.le_refl _
      · exact Int.le_of_lt ((hget k' a ha).1 h)
    · intro k' a ha hk'
      exact (hget k' a ha).2.1 (by omega)

/-- If no signal enters on line `t`, the number of signals that have entered does not change
on this line. -/
theorem nIn_stable (P : Plan) (t : Int) (h : ∀ s, s ∈ signals P → s.entry ≠ t) :
    nIn P t = nIn P (t - 1) := by
  unfold nIn
  apply countP_decide_congr
  intro s hs
  have := h s hs
  omega

/-- If no signal leaves on line `t`, the number of signals that have left does not change on
this line. -/
theorem nOut_stable (P : Plan) (t : Int) (h : ∀ s, s ∈ signals P → s.exit ≠ t) :
    nOut P t = nOut P (t - 1) := by
  unfold nOut
  apply countP_decide_congr
  intro s hs
  have := h s hs
  omega

/-- If line `t` is not a split line, the first stored bit of the main part does not change on
this line. -/
theorem Lrow_stable (P : Plan) (t : Int) (h : ∀ i, i < P.length → splitLine P i ≠ t) :
    Lrow P t = Lrow P (t - 1) := by
  unfold Lrow
  congr 1
  apply countP_decide_congr
  intro i hi
  have := h i (List.mem_range.mp hi)
  omega

/-- If line `t` is not a join line, the last stored bit of the main part does not change on
this line. -/
theorem Rrow_stable (P : Plan) (t : Int) (h : ∀ i, i < P.length → joinLine P i ≠ t) :
    Rrow P t = Rrow P (t - 1) := by
  unfold Rrow
  congr 1
  apply countP_decide_congr
  intro i hi
  have := h i (List.mem_range.mp hi)
  omega

/-! ## Creators and removers of bits -/

/-- Every bit that exists before step `c` is created by a step before `c`. -/
theorem creator_exists (P : Plan) (j c : Nat) (h : j < Rb P c) :
    ∃ i, i < c ∧ Rb P i ≤ j ∧ j < Rb P (i + 1) := by
  induction c with
  | zero => simp at h
  | succ c ih =>
    rcases Nat.lt_or_ge j (Rb P c) with h' | h'
    · obtain ⟨i, hi, h1, h2⟩ := ih h'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨c, Nat.lt_succ_self c, h', h⟩

/-- Every bit that is removed before step `c` is removed by a step before `c`. -/
theorem remover_exists (P : Plan) (j c : Nat) (h : j < Lb P c) :
    ∃ i, i < c ∧ Lb P i ≤ j ∧ j < Lb P (i + 1) := by
  induction c with
  | zero => simp at h
  | succ c ih =>
    rcases Nat.lt_or_ge j (Lb P c) with h' | h'
    · obtain ⟨i, hi, h1, h2⟩ := ih h'
      exact ⟨i, by omega, h1, h2⟩
    · exact ⟨c, Nat.lt_succ_self c, h', h⟩

/-- **Every row of the main part of a valid plan contains a stored bit.** -/
theorem Lrow_lt_Rrow {P : Plan} (hP : Valid P) {y : Int} (h1 : joinLine P 0 ≤ y)
    (h2 : y < splitLine P (P.length - 1)) : Lrow P y < Rrow P y := by
  have hlen := hP.two
  -- the number of join lines that are at most `y`
  have hR : ∀ i, i < P.length → joinLine P i ≤ y → Rb P (i + 1) ≤ Rrow P y := by
    intro i hi hle
    have hs : (List.range P.length).Pairwise (fun a b => joinLine P a < joinLine P b) :=
      List.pairwise_lt_range.imp (fun h => joinLine_lt P h)
    have := (countP_sorted (joinLine P) y (List.range P.length) hs i i
      (List.getElem?_range hi)).mpr hle
    unfold Rrow
    exact Rb_mono P this
  have hS : (List.range P.length).Pairwise (fun a b => splitLine P a < splitLine P b) :=
    List.pairwise_lt_range.imp (fun h => splitLine_lt P h)
  -- the number of split lines that are at most `y`
  rcases Nat.eq_zero_or_pos ((List.range P.length).countP fun i => decide (splitLine P i ≤ y))
    with hc | hc
  · have h0 := hR 0 (by omega) h1
    rw [hP.Rb_one] at h0
    unfold Lrow
    rw [hc]
    exact h0
  · obtain ⟨c, hceq⟩ : ∃ c, ((List.range P.length).countP
        fun i => decide (splitLine P i ≤ y)) = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
    have hcl : c + 1 ≤ P.length := by
      have := List.countP_le_length (p := fun i => decide (splitLine P i ≤ y))
        (l := List.range P.length)
      rw [List.length_range] at this
      omega
    have hVc : splitLine P c ≤ y :=
      (countP_sorted (splitLine P) y (List.range P.length) hS c c
        (List.getElem?_range (by omega))).mp (by omega)
    have hcm : c + 1 < P.length := by
      apply Nat.lt_of_not_ge
      intro hge
      have : c = P.length - 1 := by omega
      subst this
      omega
    have hpos := hP.pos c hcm
    obtain ⟨i, hi, hi1, hi2⟩ := creator_exists P (Lb P (c + 1)) (c + 1) hpos
    have hfit := hP.fits c (by omega)
    have hjoin : joinLine P i ≤ y := by
      have hb := base_mono P (show i ≤ c by omega)
      have : joinLine P i < splitLine P c := by
        unfold joinLine splitLine
        omega
      omega
    have := hR i (by omega) hjoin
    unfold Lrow
    rw [hceq]
    omega

end Tiling.Sq3
