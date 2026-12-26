module

public import SquareTiling.Plan
import Lean.Elab.Tactic.Omega

/-!
# The signals of a plan

A signal is a stack of squares of side `27` that crosses the stored bits of its route from left
to right. It is described by its level, its allowance, and its route. The plan has the
following signals.

* Guards. Step `i ≥ 1` has one guard for every `k` with `6 (i - 1) + τ' < k ≤ 6 i + τ`, where
  `τ'` and `τ` are the tags of the steps `i - 1` and `i`. Its level is `170 k + 184`, or
  `170 k + 186` for the smallest such `k`, its allowance is `0`, and its route is the string
  before step `i`.
* A rotation or duplication `i` with base level `T` has two signals of levels `T + 220` and
  `T + 294`, each with allowance `1`.
* A match step `i` that deletes `k` bits has one signal with allowance `k - 1`. Its level is
  `T + 262` if the bit of the step equals its tag, and `T + 247` otherwise.

The route of the signals of step `i` is the string before the step together with the new bits.
The signals are listed in the order of their levels.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- A signal of a plan: its level, its allowance, and its route, which consists of the stored
bits `lo, …, hi - 1`. -/
structure Signal where
  level : Nat
  allow : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

namespace Signal

/-- The entry line of a signal: the line on which its first square begins, at the left end
of the main part. -/
def entry (s : Signal) : Int := s.level * 2126 + 57402 * s.lo - 27

/-- The exit line of a signal: the line on which its last square ends, at the right end of
the main part. -/
def exit (s : Signal) : Int := (s.level + 27 * s.allow) * 2126 + 57402 * s.hi - 81

end Signal

/-- The number of guards of step `i`. -/
def nGuards (P : Plan) (i : Nat) : Nat :=
  if i = 0 then 0 else 6 + tagAt P i - tagAt P (i - 1)

/-- The guard number `e` of step `i ≥ 1`, counted from `0`. -/
def guard (P : Plan) (i e : Nat) : Signal :=
  ⟨base P (i - 1) + 170 * (e + 1) + (if e = 0 then 186 else 184), 0, Lb P i, Rb P i⟩

/-- The guards of step `i`, in the order of their levels. -/
def guards (P : Plan) (i : Nat) : List Signal :=
  (List.range (nGuards P i)).map (guard P i)

/-- The signals of step `i` that are not guards, in the order of their levels. -/
def stepSigs (P : Plan) (i : Nat) : List Signal :=
  match P[i]? with
  | some ⟨.rot, _⟩ =>
    [⟨base P i + 220, 1, Lb P i, Rb P (i + 1)⟩, ⟨base P i + 294, 1, Lb P i, Rb P (i + 1)⟩]
  | some ⟨.dup, _⟩ =>
    [⟨base P i + 220, 1, Lb P i, Rb P (i + 1)⟩, ⟨base P i + 294, 1, Lb P i, Rb P (i + 1)⟩]
  | some ⟨.mat long bit, tag⟩ =>
    [⟨base P i + (if bit = tag then 262 else 247), blockLen long - 1, Lb P i, Rb P (i + 1)⟩]
  | _ => []

/-- The signals of a plan, in the order of their levels: for every step its guards and then
its other signals. -/
def signals (P : Plan) : List Signal :=
  (List.range P.length).flatMap fun i => guards P i ++ stepSigs P i

/-! ## Consecutive elements of a list -/

/-- Any two consecutive elements of the list are related by `R`. -/
def Consec {α : Type} (R : α → α → Prop) (l : List α) : Prop :=
  ∀ k a b, l[k]? = some a → l[k + 1]? = some b → R a b

theorem consec_nil {α : Type} (R : α → α → Prop) : Consec R ([] : List α) := by
  intro k a b h; simp at h

theorem consec_singleton {α : Type} (R : α → α → Prop) (a : α) : Consec R [a] := by
  intro k x y _ h2; simp at h2

theorem consec_pair {α : Type} (R : α → α → Prop) (a b : α) (h : R a b) : Consec R [a, b] := by
  intro k x y h1 h2
  cases k with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    simp only [Nat.zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h2
    subst h1 h2; exact h
  | succ k => simp at h2

theorem consec_append {α : Type} {R : α → α → Prop} {l₁ l₂ : List α} (h1 : Consec R l₁)
    (h2 : Consec R l₂) (h : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) :
    Consec R (l₁ ++ l₂) := by
  intro k a b ha hb
  rcases Nat.lt_or_ge (k + 1) l₁.length with hk | hk
  · rw [List.getElem?_append_left (by omega)] at ha
    rw [List.getElem?_append_left hk] at hb
    exact h1 k a b ha hb
  · rcases Nat.lt_or_ge k l₁.length with hk' | hk'
    · rw [List.getElem?_append_left hk'] at ha
      rw [List.getElem?_append_right hk, show k + 1 - l₁.length = 0 by omega] at hb
      apply h a b
      · rw [List.getLast?_eq_getElem?, show l₁.length - 1 = k by omega]; exact ha
      · rw [List.head?_eq_getElem?]; exact hb
    · rw [List.getElem?_append_right hk'] at ha
      rw [List.getElem?_append_right hk,
        show k + 1 - l₁.length = (k - l₁.length) + 1 by omega] at hb
      exact h2 _ a b ha hb

theorem Consec.tail {α : Type} {R : α → α → Prop} {a : α} {l : List α}
    (h : Consec R (a :: l)) : Consec R l := by
  intro k x y hx hy
  exact h (k + 1) x y (by rw [List.getElem?_cons_succ]; exact hx)
    (by rw [List.getElem?_cons_succ]; exact hy)

/-- A list whose consecutive elements are related by a transitive relation is pairwise
related. -/
theorem Consec.pairwise {α : Type} {R : α → α → Prop} (htrans : ∀ a b c, R a b → R b c → R a c)
    {l : List α} (h : Consec R l) : l.Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [List.pairwise_cons]
    refine ⟨?_, ih h.tail⟩
    intro b hb
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb
    induction k generalizing b with
    | zero => exact h 0 a b rfl (by rw [List.getElem?_cons_succ]; exact hk)
    | succ k ihk =>
      have hlt : k < l.length := by
        have := (List.getElem?_eq_some_iff.mp hk).1
        omega
      have hc : l[k]? = some l[k] := List.getElem?_eq_getElem hlt
      exact htrans _ _ _ (ihk l[k] (List.mem_iff_getElem?.mpr ⟨k, hc⟩) hc)
        (h (k + 1) l[k] b (by rw [List.getElem?_cons_succ]; exact hc)
          (by rw [List.getElem?_cons_succ]; exact hk))

/-! ## The order of the signals -/

/-- The signal `s'` comes after the signal `s`: its level is greater by at least `28` more
than `27` times the allowance of `s`, and its route does not begin or end before the route
of `s`. -/
def SigLt (s s' : Signal) : Prop :=
  s.level + 27 * s.allow + 28 ≤ s'.level ∧ s.lo ≤ s'.lo ∧ s.hi ≤ s'.hi

/-- The relation between two consecutive signals: the second comes after the first, and their
levels are not congruent modulo `27`. -/
def SigNext (s s' : Signal) : Prop :=
  SigLt s s' ∧ s'.level % 27 ≠ s.level % 27

theorem SigLt.trans {a b c : Signal} (h1 : SigLt a b) (h2 : SigLt b c) : SigLt a c := by
  unfold SigLt at *
  omega

/-! ## Guards -/

theorem nGuards_zero (P : Plan) : nGuards P 0 = 0 := rfl

theorem nGuards_succ (P : Plan) (k : Nat) :
    nGuards P (k + 1) = 6 + tagAt P (k + 1) - tagAt P k := by
  simp [nGuards]

/-- A step after the first has five, six or seven guards, and consecutive base levels differ
by `170` times the number of guards. -/
theorem nGuards_bounds (P : Plan) (k : Nat) :
    5 ≤ nGuards P (k + 1) ∧ nGuards P (k + 1) ≤ 7 ∧
      base P (k + 1) = base P k + 170 * nGuards P (k + 1) := by
  have h1 := tagAt_le P k
  have h2 := tagAt_le P (k + 1)
  rw [nGuards_succ]
  unfold base
  omega

theorem guards_length (P : Plan) (i : Nat) : (guards P i).length = nGuards P i := by
  simp [guards]

theorem guards_get (P : Plan) (i e : Nat) (h : e < nGuards P i) :
    (guards P i)[e]? = some (guard P i e) := by
  simp [guards, List.getElem?_map, List.getElem?_range h]

theorem mem_guards {P : Plan} {i : Nat} {s : Signal} :
    s ∈ guards P i ↔ ∃ e, e < nGuards P i ∧ s = guard P i e := by
  simp only [guards, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩
  · rintro ⟨e, he, rfl⟩; exact ⟨e, he, rfl⟩

theorem guard_level_zero (P : Plan) (k : Nat) : (guard P (k + 1) 0).level = base P k + 356 := by
  simp [guard]

theorem guard_level_succ (P : Plan) (k e : Nat) :
    (guard P (k + 1) (e + 1)).level = base P k + 170 * (e + 2) + 184 := by
  simp [guard]

/-- The levels of the guards of a step lie between `356` levels below the previous base level
and `184` levels below the base level of the step, which is the level of the last guard; all
other guards lie at most `14` levels below the base level of the step. -/
theorem guard_level_bounds (P : Plan) (k e : Nat) (he : e < nGuards P (k + 1)) :
    base P k + 356 ≤ (guard P (k + 1) e).level ∧
      (guard P (k + 1) e).level ≤ base P (k + 1) + 184 ∧
      (e + 1 = nGuards P (k + 1) → (guard P (k + 1) e).level = base P (k + 1) + 184) ∧
      (e + 1 < nGuards P (k + 1) → (guard P (k + 1) e).level ≤ base P (k + 1) + 14) := by
  obtain ⟨h1, h2, h3⟩ := nGuards_bounds P k
  cases e with
  | zero => rw [guard_level_zero]; omega
  | succ e => rw [guard_level_succ]; omega

theorem guards_consec (P : Plan) (i : Nat) : Consec SigNext (guards P i) := by
  intro k a b ha hb
  have hk : k + 1 < nGuards P i := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [guards_length] at this
    exact this
  rw [guards_get P i k (by omega)] at ha
  rw [guards_get P i (k + 1) hk] at hb
  cases ha
  cases hb
  cases i with
  | zero => simp [nGuards] at hk
  | succ i =>
    have ha : (guard P (i + 1) k).allow = 0 := rfl
    refine ⟨⟨?_, Nat.le_refl _, Nat.le_refl _⟩, ?_⟩
    · rw [guard_level_succ, ha]
      cases k with
      | zero => rw [guard_level_zero]; omega
      | succ k => rw [guard_level_succ]; omega
    · rw [guard_level_succ]
      cases k with
      | zero => rw [guard_level_zero]; omega
      | succ k => rw [guard_level_succ]; omega

/-! ## The signals of the steps -/

theorem stepSigs_rot {P : Plan} {i : Nat} {τ : Bool} (h : P[i]? = some ⟨.rot, τ⟩) :
    stepSigs P i = [⟨base P i + 220, 1, Lb P i, Rb P (i + 1)⟩,
      ⟨base P i + 294, 1, Lb P i, Rb P (i + 1)⟩] := by
  unfold stepSigs; rw [h]

theorem stepSigs_dup {P : Plan} {i : Nat} {τ : Bool} (h : P[i]? = some ⟨.dup, τ⟩) :
    stepSigs P i = [⟨base P i + 220, 1, Lb P i, Rb P (i + 1)⟩,
      ⟨base P i + 294, 1, Lb P i, Rb P (i + 1)⟩] := by
  unfold stepSigs; rw [h]

theorem stepSigs_mat {P : Plan} {i : Nat} {long bit τ : Bool}
    (h : P[i]? = some ⟨.mat long bit, τ⟩) :
    stepSigs P i = [⟨base P i + (if bit = τ then 262 else 247), blockLen long - 1, Lb P i,
      Rb P (i + 1)⟩] := by
  unfold stepSigs; rw [h]

theorem stepSigs_app {P : Plan} {i : Nat} {τ : Bool} (h : P[i]? = some ⟨.app, τ⟩) :
    stepSigs P i = [] := by
  unfold stepSigs; rw [h]

theorem stepSigs_dis {P : Plan} {i : Nat} {τ : Bool} (h : P[i]? = some ⟨.dis, τ⟩) :
    stepSigs P i = [] := by
  unfold stepSigs; rw [h]

theorem stepSigs_none {P : Plan} {i : Nat} (h : P[i]? = none) : stepSigs P i = [] := by
  unfold stepSigs; rw [h]

/-- The possible lists of signals of a step. -/
theorem stepSigs_cases (P : Plan) (i : Nat) :
    stepSigs P i = [] ∨
    stepSigs P i = [⟨base P i + 220, 1, Lb P i, Rb P (i + 1)⟩,
      ⟨base P i + 294, 1, Lb P i, Rb P (i + 1)⟩] ∨
    ∃ a, a ≤ 2 ∧ (stepSigs P i = [⟨base P i + 262, a, Lb P i, Rb P (i + 1)⟩] ∨
      stepSigs P i = [⟨base P i + 247, a, Lb P i, Rb P (i + 1)⟩]) := by
  rcases h : P[i]? with _ | ⟨k, τ⟩
  · exact Or.inl (stepSigs_none h)
  · cases k with
    | app => exact Or.inl (stepSigs_app h)
    | rot => exact Or.inr (Or.inl (stepSigs_rot h))
    | dup => exact Or.inr (Or.inl (stepSigs_dup h))
    | dis => exact Or.inl (stepSigs_dis h)
    | mat long bit =>
      refine Or.inr (Or.inr ⟨blockLen long - 1, ?_, ?_⟩)
      · cases long <;> simp [blockLen]
      · rw [stepSigs_mat h]
        by_cases hb : bit = τ
        · left; simp [hb]
        · right; simp [hb]

theorem stepSigs_consec (P : Plan) (i : Nat) : Consec SigNext (stepSigs P i) := by
  rcases stepSigs_cases P i with h | h | ⟨a, _, h | h⟩ <;> rw [h]
  · exact consec_nil _
  · apply consec_pair
    refine ⟨⟨?_, Nat.le_refl _, Nat.le_refl _⟩, ?_⟩
    · simp
    · simp only; omega
  · exact consec_singleton _ _
  · exact consec_singleton _ _

/-! ## The signals of one step -/

/-- The signals of step `i`: its guards and then its other signals. -/
def sblock (P : Plan) (i : Nat) : List Signal := guards P i ++ stepSigs P i

theorem signals_eq (P : Plan) : signals P = (List.range P.length).flatMap (sblock P) := rfl

theorem guards_head (P : Plan) (k : Nat) : (guards P (k + 1)).head? = some (guard P (k + 1) 0) := by
  rw [List.head?_eq_getElem?]
  exact guards_get P (k + 1) 0 (by have := (nGuards_bounds P k).1; omega)

theorem guards_last (P : Plan) (k : Nat) :
    (guards P (k + 1)).getLast? = some (guard P (k + 1) (nGuards P (k + 1) - 1)) := by
  rw [List.getLast?_eq_getElem?, guards_length]
  exact guards_get P (k + 1) _ (by have := (nGuards_bounds P k).1; omega)

theorem sblock_head (P : Plan) (k : Nat) : (sblock P (k + 1)).head? = some (guard P (k + 1) 0) := by
  unfold sblock
  rw [List.head?_append, guards_head]
  rfl

theorem sblock_consec (P : Plan) (i : Nat) : Consec SigNext (sblock P i) := by
  unfold sblock
  apply consec_append (guards_consec P i) (stepSigs_consec P i)
  intro a b ha hb
  cases i with
  | zero => simp [guards, nGuards] at ha
  | succ k =>
    rw [guards_last] at ha
    cases ha
    obtain ⟨g1, g2, g3⟩ := nGuards_bounds P k
    have hlev := (guard_level_bounds P k (nGuards P (k + 1) - 1) (by omega)).2.2.1 (by omega)
    have hR := Rb_mono P (Nat.le_add_right (k + 1) 1)
    have hg : (guard P (k + 1) (nGuards P (k + 1) - 1)).allow = 0 ∧
        (guard P (k + 1) (nGuards P (k + 1) - 1)).lo = Lb P (k + 1) ∧
        (guard P (k + 1) (nGuards P (k + 1) - 1)).hi = Rb P (k + 1) := ⟨rfl, rfl, rfl⟩
    rcases stepSigs_cases P (k + 1) with h | h | ⟨a, _, h | h⟩ <;> rw [h] at hb <;>
      simp only [List.head?_nil, List.head?_cons, Option.some.injEq, reduceCtorEq] at hb
    all_goals
      subst hb
      unfold SigNext SigLt
      simp only
      omega

/-- The last signal of a step comes before the first guard of the next step. -/
theorem sblock_last (P : Plan) (i : Nat) (s : Signal) (hs : (sblock P i).getLast? = some s) :
    SigNext s (guard P (i + 1) 0) := by
  have hL := Lb_mono P (Nat.le_add_right i 1)
  have hR := Rb_mono P (Nat.le_add_right i 1)
  have hg : (guard P (i + 1) 0).level = base P i + 356 ∧ (guard P (i + 1) 0).lo = Lb P (i + 1) ∧
      (guard P (i + 1) 0).hi = Rb P (i + 1) := ⟨guard_level_zero P i, rfl, rfl⟩
  unfold sblock at hs
  rw [List.getLast?_append] at hs
  rcases stepSigs_cases P i with h | h | ⟨a, ha, h | h⟩ <;> rw [h] at hs
  · simp only [List.getLast?_nil, Option.none_or] at hs
    cases i with
    | zero => simp [guards, nGuards] at hs
    | succ k =>
      rw [guards_last] at hs
      cases hs
      obtain ⟨g1, g2, g3⟩ := nGuards_bounds P k
      have hlev := (guard_level_bounds P k (nGuards P (k + 1) - 1) (by omega)).2.2.1 (by omega)
      have hg' : (guard P (k + 1) (nGuards P (k + 1) - 1)).allow = 0 ∧
          (guard P (k + 1) (nGuards P (k + 1) - 1)).lo = Lb P (k + 1) ∧
          (guard P (k + 1) (nGuards P (k + 1) - 1)).hi = Rb P (k + 1) := ⟨rfl, rfl, rfl⟩
      unfold SigNext SigLt
      omega
  all_goals
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hs
    subst hs
    unfold SigNext SigLt
    simp only
    omega

/-! ## All signals -/

/-- The signals of the steps before step `n`. -/
def sigsUpTo (P : Plan) (n : Nat) : List Signal := (List.range n).flatMap (sblock P)

theorem sigsUpTo_succ (P : Plan) (n : Nat) : sigsUpTo P (n + 1) = sigsUpTo P n ++ sblock P n := by
  unfold sigsUpTo
  rw [List.range_succ, List.flatMap_append]
  simp

theorem sigsUpTo_consec (P : Plan) (n : Nat) :
    Consec SigNext (sigsUpTo P n) ∧
      ∀ s, (sigsUpTo P n).getLast? = some s → 1 ≤ n ∧ SigNext s (guard P n 0) := by
  induction n with
  | zero => exact ⟨consec_nil _, fun s hs => by simp [sigsUpTo] at hs⟩
  | succ n ih =>
    rw [sigsUpTo_succ]
    refine ⟨consec_append ih.1 (sblock_consec P n) ?_, ?_⟩
    · intro a b ha hb
      obtain ⟨hn, hnext⟩ := ih.2 a ha
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [sblock_head] at hb
      cases hb
      exact hnext
    · intro s hs
      refine ⟨by omega, ?_⟩
      rw [List.getLast?_append] at hs
      rcases hl : (sblock P n).getLast? with _ | s'
      · rw [hl] at hs
        simp only [Option.none_or] at hs
        obtain ⟨hn, _⟩ := ih.2 s hs
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hh := sblock_head P k
        rw [List.getLast?_eq_none_iff] at hl
        rw [hl] at hh
        simp at hh
      · rw [hl] at hs
        simp only [Option.some_or, Option.some.injEq] at hs
        subst hs
        exact sblock_last P n s' hl

/-- **Consecutive signals.** If `s'` follows `s` in the order of the levels, then its level is
greater by at least `28` more than `27` times the allowance of `s`, and the two levels are not
congruent modulo `27`. -/
theorem signals_consec (P : Plan) : Consec SigNext (signals P) :=
  (sigsUpTo_consec P P.length).1

/-- The signals are in the order of their levels and of their routes. -/
theorem signals_pairwise (P : Plan) : (signals P).Pairwise SigLt :=
  Consec.pairwise (fun _ _ _ h1 h2 => h1.trans h2)
    (fun k a b ha hb => (signals_consec P k a b ha hb).1)

theorem mem_signals {P : Plan} {s : Signal} :
    s ∈ signals P ↔ ∃ i, i < P.length ∧ (s ∈ guards P i ∨ s ∈ stepSigs P i) := by
  simp only [signals, List.mem_flatMap, List.mem_range, List.mem_append]

/-- Every signal is a guard of a step after the first or a signal of a step; its level,
allowance and route satisfy the corresponding bounds. -/
theorem sig_cases {P : Plan} {s : Signal} (hs : s ∈ signals P) :
    (∃ k, k + 1 < P.length ∧ base P k + 356 ≤ s.level ∧ s.level ≤ base P (k + 1) + 184 ∧
        s.allow = 0 ∧ s.lo = Lb P (k + 1) ∧ s.hi = Rb P (k + 1)) ∨
    (∃ i, i < P.length ∧ base P i + 220 ≤ s.level ∧ s.level + 27 * s.allow ≤ base P i + 321 ∧
        s.lo = Lb P i ∧ s.hi = Rb P (i + 1) ∧ stepSigs P i ≠ []) := by
  obtain ⟨i, hi, h | h⟩ := mem_signals.mp hs
  · left
    obtain ⟨e, he, rfl⟩ := mem_guards.mp h
    cases i with
    | zero => simp [nGuards] at he
    | succ k =>
      have hb := guard_level_bounds P k e he
      exact ⟨k, hi, hb.1, hb.2.1, rfl, rfl, rfl⟩
  · right
    refine ⟨i, hi, ?_⟩
    rcases stepSigs_cases P i with h' | h' | ⟨a, ha, h' | h'⟩ <;> rw [h'] at h
    · simp at h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl <;> simp [h']
    · simp only [List.mem_singleton] at h
      subst h
      simp only [h', ne_eq, List.cons_ne_self, not_false_eq_true, and_true]
      omega
    · simp only [List.mem_singleton] at h
      subst h
      simp only [h', ne_eq, List.cons_ne_self, not_false_eq_true, and_true]
      omega

/-- The guards of the steps after the first are signals. -/
theorem guard_mem (P : Plan) (k e : Nat) (hk : k + 1 < P.length) (he : e < nGuards P (k + 1)) :
    guard P (k + 1) e ∈ signals P :=
  mem_signals.mpr ⟨k + 1, hk, Or.inl (mem_guards.mpr ⟨e, he, rfl⟩)⟩

theorem stepSig_mem (P : Plan) (i : Nat) (hi : i < P.length) (s : Signal)
    (hs : s ∈ stepSigs P i) : s ∈ signals P :=
  mem_signals.mpr ⟨i, hi, Or.inr hs⟩

end Tiling.Sq3
