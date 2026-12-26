module

public import SquareTiling.Region
import Lean.Elab.Tactic.Omega

/-!
# The records of the steps of a plan

The emitter of the word of the region goes through the steps of a plan and runs, for every
step, a program that receives a record of numbers: the number of the step, its tag and the tag
of the step before, the numbers of bits removed and created before it, the numbers of bits that
it removes and creates, the number of signals of the steps before it, and the data of its
signals that are not guards.

The records are computed step by step from a state (`St`): the number of the next step, the
tag of the last step, the numbers of bits removed and created by the earlier steps, and the
number of signals of the earlier steps (`recs`). For a whole plan they are the records that are
defined from the plan directly (`recs_plan`). The signals of a step are determined by its record
(`recAt_sigs`), and the numbers of signals below the join line and the split line of a step are
given by the record as well (`nMinus_eq`, `nPlus_eq`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## The data of a kind of step -/

namespace Kind

/-- The number of signals of a step that are not guards. -/
def emNss : Kind → Nat
  | rot => 2
  | dup => 2
  | mat _ _ => 1
  | app => 0
  | dis => 0

/-- The allowance of the first signal of a step that is not a guard. -/
def emAl : Kind → Nat
  | rot => 1
  | dup => 1
  | mat long _ => blockLen long - 1
  | app => 0
  | dis => 0

theorem emNss_le (k : Kind) : k.emNss ≤ 2 := by
  cases k <;> simp [emNss]

end Kind

/-- The level of the first signal of a step that is not a guard, above the base level of the
step. -/
def PStep.emOff : PStep → Nat
  | ⟨.rot, _⟩ => 220
  | ⟨.dup, _⟩ => 220
  | ⟨.mat _ bit, tag⟩ => if bit = tag then 262 else 247
  | ⟨.app, _⟩ => 0
  | ⟨.dis, _⟩ => 0

end Tiling.Sq3

namespace Tiling.Sq3.Emit

open Tiling

/-! ## Records and states -/

/-- The record of a step: its number `i`, its tag, the tag `ptag` of the step before, the numbers
`lb` and `rb` of bits removed and created before it, the numbers `rem` and `cre` of bits that it
removes and creates, the number `ns` of signals of the steps before it, the number `nss` of its
signals that are not guards, and the level above the base level `off` and the allowance `al` of
the first of them. -/
structure SR where
  i : Nat
  tag : Nat
  ptag : Nat
  lb : Nat
  rb : Nat
  rem : Nat
  cre : Nat
  ns : Nat
  nss : Nat
  off : Nat
  al : Nat

/-- The state before a step: the number `i` of the step, the tag `ptag` of the step before, the
numbers `lb` and `rb` of bits removed and created before it, and the number `ns` of signals of
the steps before it. -/
@[ext] structure St where
  i : Nat
  ptag : Nat
  lb : Nat
  rb : Nat
  ns : Nat

namespace St

/-- The number of guards of a step with the tag `t` after the state `a`. -/
def ng (a : St) (t : Nat) : Nat := if a.i = 0 then 0 else 6 + t - a.ptag

/-- The record of the step `s` after the state `a`. -/
def record (a : St) (s : PStep) : SR :=
  ⟨a.i, s.tag.toNat, a.ptag, a.lb, a.rb, s.kind.rem, s.kind.cre, a.ns, s.kind.emNss, s.emOff,
    s.kind.emAl⟩

/-- The state after the step `s`, which comes after the state `a`. -/
def next (a : St) (s : PStep) : St :=
  ⟨a.i + 1, s.tag.toNat, a.lb + s.kind.rem, a.rb + s.kind.cre,
    a.ns + a.ng s.tag.toNat + s.kind.emNss⟩

end St

/-- The records of the steps of a list of steps that starts after the state `a`. -/
def recs : Plan → St → List SR
  | [], _ => []
  | s :: G, a => a.record s :: recs G (a.next s)

/-- The state after a list of steps that starts after the state `a`. -/
def stAfter : Plan → St → St
  | [], a => a
  | s :: G, a => stAfter G (a.next s)

theorem recs_append (G G' : Plan) (a : St) :
    recs (G ++ G') a = recs G a ++ recs G' (stAfter G a) := by
  induction G generalizing a with
  | nil => rfl
  | cons s G ih => simp only [List.cons_append, recs, stAfter, ih]

theorem stAfter_append (G G' : Plan) (a : St) :
    stAfter (G ++ G') a = stAfter G' (stAfter G a) := by
  induction G generalizing a with
  | nil => rfl
  | cons s G ih => simp only [List.cons_append, stAfter, ih]

/-! ## The records of a plan -/

/-- The number of signals of the steps before step `i`. -/
def nsig (P : Plan) (i : Nat) : Nat := (sigsUpTo P i).length

theorem nsig_zero (P : Plan) : nsig P 0 = 0 := rfl

theorem stepSigs_length {P : Plan} {i : Nat} {s : PStep} (h : P[i]? = some s) :
    (stepSigs P i).length = s.kind.emNss := by
  obtain ⟨k, τ⟩ := s
  cases k with
  | app => rw [stepSigs_app h]; rfl
  | rot => rw [stepSigs_rot h]; rfl
  | dup => rw [stepSigs_dup h]; rfl
  | mat long bit => rw [stepSigs_mat h]; rfl
  | dis => rw [stepSigs_dis h]; rfl

theorem nsig_succ (P : Plan) (i : Nat) :
    nsig P (i + 1) = nsig P i + nGuards P i + (stepSigs P i).length := by
  unfold nsig
  rw [sigsUpTo_succ, List.length_append]
  unfold sblock
  rw [List.length_append, guards_length]
  omega

/-- The state of a plan before step `i`. -/
def stAt (P : Plan) (i : Nat) : St :=
  ⟨i, if i = 0 then 0 else tagAt P (i - 1), Lb P i, Rb P i, nsig P i⟩

/-- The record of step `i` of a plan. -/
def recAt (P : Plan) (i : Nat) : SR := (stAt P i).record (P[i]?.getD ⟨.app, false⟩)

theorem recAt_of_get {P : Plan} {i : Nat} {s : PStep} (h : P[i]? = some s) :
    recAt P i = (stAt P i).record s := by
  unfold recAt; rw [h]; rfl

theorem stAt_next {P : Plan} {i : Nat} {s : PStep} (h : P[i]? = some s) :
    (stAt P i).next s = stAt P (i + 1) := by
  have h1 := tagAt_of_get h
  have h2 := remAt_of_get h
  have h3 := creAt_of_get h
  have h4 := nsig_succ P i
  rw [stepSigs_length h] at h4
  unfold stAt St.next St.ng
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, St.mk.injEq]
  refine ⟨trivial, h1.symm, by rw [Lb_succ, h2], by rw [Rb_succ, h3], ?_⟩
  rw [h4]
  unfold nGuards
  rw [h1]
  by_cases hi : i = 0 <;> simp [hi]

theorem recs_drop (P : Plan) : ∀ d i, i + d = P.length →
    recs (P.drop i) (stAt P i) = (List.range' i d).map (recAt P) ∧
      stAfter (P.drop i) (stAt P i) = stAt P P.length := by
  intro d
  induction d with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    subst hi
    rw [List.drop_length]
    exact ⟨rfl, rfl⟩
  | succ d ih =>
    intro i hi
    have hlt : i < P.length := by omega
    have hget : P[i]? = some P[i] := List.getElem?_eq_getElem hlt
    rw [List.drop_eq_getElem_cons hlt, recs, stAfter, List.range'_succ, List.map_cons,
      stAt_next hget]
    obtain ⟨h1, h2⟩ := ih (i + 1) (by omega)
    refine ⟨?_, h2⟩
    rw [h1, recAt_of_get hget]

/-- The initial state. -/
def st0 : St := ⟨0, 0, 0, 0, 0⟩

/-- **The records of a plan**, computed step by step, are the records of its steps. -/
theorem recs_plan (P : Plan) :
    recs P st0 = (List.range P.length).map (recAt P) ∧ stAfter P st0 = stAt P P.length := by
  have := recs_drop P P.length 0 (by omega)
  rw [List.drop_zero, ← List.range_eq_range'] at this
  exact this

/-! ## The signals of a record -/

namespace SR

/-- The base level of the step of a record. -/
def base (r : SR) : Nat := 170 * (6 * r.i + r.tag)

/-- The number of guards of the step of a record. -/
def ng (r : SR) : Nat := if r.i = 0 then 0 else 6 + r.tag - r.ptag

/-- The guard number `e` of the step of a record. -/
def guard (r : SR) (e : Nat) : Signal :=
  ⟨170 * (6 * (r.i - 1) + r.ptag) + 170 * (e + 1) + (if e = 0 then 186 else 184), 0, r.lb,
    r.rb⟩

/-- The signals of the step of a record that are not guards. -/
def own (r : SR) : List Signal :=
  (if 1 ≤ r.nss then [⟨r.base + r.off, r.al, r.lb, r.rb + r.cre⟩] else []) ++
    (if 2 ≤ r.nss then [⟨r.base + 294, 1, r.lb, r.rb + r.cre⟩] else [])

/-- The signals of the step of a record, in the order of their levels. -/
def sigs (r : SR) : List Signal := (List.range r.ng).map r.guard ++ r.own

end SR

theorem recAt_i (P : Plan) (i : Nat) : (recAt P i).i = i := rfl
theorem recAt_lb (P : Plan) (i : Nat) : (recAt P i).lb = Lb P i := rfl
theorem recAt_rb (P : Plan) (i : Nat) : (recAt P i).rb = Rb P i := rfl
theorem recAt_ns (P : Plan) (i : Nat) : (recAt P i).ns = nsig P i := rfl

theorem recAt_tag {P : Plan} {i : Nat} (hi : i < P.length) : (recAt P i).tag = tagAt P i := by
  rw [recAt_of_get (List.getElem?_eq_getElem hi), tagAt_of_get (List.getElem?_eq_getElem hi)]
  rfl

theorem recAt_ptag (P : Plan) (i : Nat) :
    (recAt P i).ptag = if i = 0 then 0 else tagAt P (i - 1) := rfl

theorem recAt_rem {P : Plan} {i : Nat} (hi : i < P.length) : (recAt P i).rem = remAt P i := by
  rw [recAt_of_get (List.getElem?_eq_getElem hi), remAt_of_get (List.getElem?_eq_getElem hi)]
  rfl

theorem recAt_cre {P : Plan} {i : Nat} (hi : i < P.length) : (recAt P i).cre = creAt P i := by
  rw [recAt_of_get (List.getElem?_eq_getElem hi), creAt_of_get (List.getElem?_eq_getElem hi)]
  rfl

theorem recAt_base {P : Plan} {i : Nat} (hi : i < P.length) : (recAt P i).base = base P i := by
  unfold SR.base base
  rw [recAt_tag hi, recAt_i]

theorem recAt_ng {P : Plan} {i : Nat} (hi : i < P.length) : (recAt P i).ng = nGuards P i := by
  unfold SR.ng nGuards
  rw [recAt_tag hi, recAt_ptag, recAt_i]
  split <;> rfl

theorem recAt_nss {P : Plan} {i : Nat} (hi : i < P.length) :
    (recAt P i).nss = (stepSigs P i).length := by
  rw [recAt_of_get (List.getElem?_eq_getElem hi), stepSigs_length (List.getElem?_eq_getElem hi)]
  rfl

theorem recAt_own {P : Plan} {i : Nat} (hi : i < P.length) : (recAt P i).own = stepSigs P i := by
  have hget : P[i]? = some P[i] := List.getElem?_eq_getElem hi
  rw [recAt_of_get hget]
  generalize P[i] = s at hget
  obtain ⟨k, τ⟩ := s
  have hb : 170 * (6 * i + τ.toNat) = base P i := by
    unfold base; rw [tagAt_of_get hget]
  have hR : Rb P i + k.cre = Rb P (i + 1) := by rw [Rb_succ, creAt_of_get hget]
  cases k with
  | app => rw [stepSigs_app hget]; rfl
  | dis => rw [stepSigs_dis hget]; rfl
  | rot =>
    rw [stepSigs_rot hget]
    simp only [SR.own, St.record, SR.base, Kind.emNss, Kind.emAl, PStep.emOff, stAt, Kind.cre]
    simp only [show 1 ≤ 2 from by decide, show 2 ≤ 2 from by decide, ↓reduceIte,
      List.singleton_append]
    rw [hb, show Rb P i + 1 = Rb P (i + 1) from hR]
  | dup =>
    rw [stepSigs_dup hget]
    simp only [SR.own, St.record, SR.base, Kind.emNss, Kind.emAl, PStep.emOff, stAt, Kind.cre]
    simp only [show 1 ≤ 2 from by decide, show 2 ≤ 2 from by decide, ↓reduceIte,
      List.singleton_append]
    rw [hb, show Rb P i + 2 = Rb P (i + 1) from hR]
  | mat long bit =>
    rw [stepSigs_mat hget]
    simp only [SR.own, St.record, SR.base, Kind.emNss, Kind.emAl, PStep.emOff, stAt, Kind.cre]
    simp only [Nat.le_refl, ↓reduceIte, show ¬ (2 ≤ 1) from by decide, List.append_nil]
    rw [hb, show Rb P i + 0 = Rb P (i + 1) from hR]

theorem recAt_guard {P : Plan} {i : Nat} (hi : 1 ≤ i) (e : Nat) :
    (recAt P i).guard e = guard P i e := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  unfold SR.guard guard
  rw [recAt_ptag, recAt_i, recAt_lb, recAt_rb]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rfl

/-- The signals of a record are the signals of the step. -/
theorem recAt_sigs {P : Plan} {i : Nat} (hi : i < P.length) : (recAt P i).sigs = sblock P i := by
  unfold SR.sigs sblock guards
  rw [recAt_own hi, recAt_ng hi]
  refine congrArg (fun l => l ++ stepSigs P i) ?_
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    rw [nGuards_zero, List.range_zero, List.map_nil, List.map_nil]
  · apply List.map_congr_left
    intro e _
    exact recAt_guard h e

/-! ## Sums over signals -/

/-- The sum of `G j s` over the signals `s` of a list, numbered from `b` on. -/
def sigSum (G : Nat → Signal → Nat) : Nat → List Signal → Nat
  | _, [] => 0
  | b, s :: l => G b s + sigSum G (b + 1) l

theorem sigSum_append (G : Nat → Signal → Nat) (l l' : List Signal) : ∀ b,
    sigSum G b (l ++ l') = sigSum G b l + sigSum G (b + l.length) l' := by
  induction l with
  | nil => intro b; simp [sigSum]
  | cons s l ih =>
    intro b
    simp only [List.cons_append, sigSum, ih, List.length_cons]
    rw [show b + 1 + l.length = b + (l.length + 1) by omega]
    omega

/-- The sums over the signals of the steps add up to the sum over all signals. -/
theorem sigSum_signals (P : Plan) (G : Nat → Signal → Nat) :
    ((List.range P.length).map (fun i => sigSum G (recAt P i).ns (recAt P i).sigs)).sum =
      sigSum G 0 (signals P) := by
  have key : ∀ n, n ≤ P.length →
      ((List.range n).map (fun i => sigSum G (recAt P i).ns (recAt P i).sigs)).sum =
        sigSum G 0 (sigsUpTo P n) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), sigsUpTo_succ,
        sigSum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        Nat.zero_add]
      rw [recAt_sigs (by omega), recAt_ns]
      rfl
  exact key P.length (Nat.le_refl _)

theorem sigSum_pos (G : Nat → Signal → Nat) (l : List Signal) : ∀ b,
    0 < sigSum G b l ↔ ∃ j, ∃ h : j < l.length, 0 < G (b + j) l[j] := by
  induction l with
  | nil => intro b; simp [sigSum]
  | cons s l ih =>
    intro b
    simp only [sigSum]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos (G b s) with h0 | h0
      · rw [h0, Nat.zero_add] at h
        obtain ⟨j, hj, hg⟩ := (ih (b + 1)).mp h
        refine ⟨j + 1, by simp; omega, ?_⟩
        rw [show b + (j + 1) = b + 1 + j by omega]
        simpa using hg
      · exact ⟨0, by simp, by simpa using h0⟩
    · rintro ⟨j, hj, hg⟩
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero] at hg
        omega
      | succ j =>
        have : 0 < sigSum G (b + 1) l :=
          (ih (b + 1)).mpr ⟨j, by simp at hj; omega, by
            rw [show b + 1 + j = b + (j + 1) by omega]; simpa using hg⟩
        omega

/-! ## Levels of the signals of one step -/

theorem guards_level {P : Plan} {i : Nat} {s : Signal} (hs : s ∈ guards P i) :
    1 ≤ i ∧ base P (i - 1) + 356 ≤ s.level ∧ s.level ≤ base P i + 184 := by
  obtain ⟨e, he, rfl⟩ := mem_guards.mp hs
  cases i with
  | zero => simp [nGuards] at he
  | succ k =>
    have hb := guard_level_bounds P k e he
    exact ⟨by omega, hb.1, hb.2.1⟩

theorem stepSigs_level {P : Plan} {i : Nat} {s : Signal} (hs : s ∈ stepSigs P i) :
    base P i + 220 ≤ s.level ∧ s.level ≤ base P i + 294 := by
  rcases stepSigs_cases P i with h' | h' | ⟨a, ha, h' | h'⟩ <;> rw [h'] at hs
  · simp at hs
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl <;> simp
  · simp only [List.mem_singleton] at hs
    subst hs
    simp
  · simp only [List.mem_singleton] at hs
    subst hs
    simp

theorem sblock_level {P : Plan} {i : Nat} {s : Signal} (hs : s ∈ sblock P i) :
    (1 ≤ i ∧ base P (i - 1) + 356 ≤ s.level ∧ s.level ≤ base P i + 184) ∨
    (base P i + 220 ≤ s.level ∧ s.level ≤ base P i + 294) := by
  unfold sblock at hs
  rcases List.mem_append.mp hs with h | h
  · exact Or.inl (guards_level h)
  · exact Or.inr (stepSigs_level h)

theorem mem_sigsUpTo {P : Plan} {n : Nat} {s : Signal} :
    s ∈ sigsUpTo P n ↔ ∃ i, i < n ∧ s ∈ sblock P i := by
  unfold sigsUpTo
  simp only [List.mem_flatMap, List.mem_range]

theorem sigsUpTo_level {P : Plan} {n : Nat} {s : Signal} (hs : s ∈ sigsUpTo P n) :
    s.level + 556 ≤ base P n := by
  obtain ⟨i', hi', hs'⟩ := mem_sigsUpTo.mp hs
  have hb := base_lt P hi'
  rcases sblock_level hs' with ⟨_, _, h4⟩ | ⟨_, h4⟩ <;> omega

theorem sblock_after_level {P : Plan} {i n : Nat} (h : i < n) {s : Signal}
    (hs : s ∈ sblock P n) : base P i + 356 ≤ s.level := by
  have hb := base_lt P h
  rcases sblock_level hs with ⟨h3, h4, _⟩ | ⟨h4, _⟩
  · have := base_mono P (show i ≤ n - 1 by omega)
    omega
  · omega

/-- The number of the signals of the steps before `n` whose level is below `T`, if `T` lies
between the levels of the guards and of the other signals of step `i`. -/
theorem countP_minus (P : Plan) (i T : Nat) (h1 : base P i + 185 ≤ T)
    (h2 : T ≤ base P i + 220) :
    ∀ n, i < n → (sigsUpTo P n).countP (fun s => decide (s.level < T)) =
      nsig P i + nGuards P i := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sigsUpTo_succ, List.countP_append]
    rcases Nat.lt_or_ge i n with h | h
    · have h0 : (sblock P n).countP (fun s => decide (s.level < T)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro s hs
        have := sblock_after_level h hs
        simp only [decide_eq_true_eq]
        omega
      rw [ih h, h0, Nat.add_zero]
    · obtain rfl : n = i := by omega
      have hA : (sigsUpTo P n).countP (fun s => decide (s.level < T)) = nsig P n := by
        show _ = (sigsUpTo P n).length
        apply List.countP_eq_length.mpr
        intro s hs
        have := sigsUpTo_level hs
        simp only [decide_eq_true_eq]
        omega
      have hB : (guards P n).countP (fun s => decide (s.level < T)) = nGuards P n := by
        rw [← guards_length]
        apply List.countP_eq_length.mpr
        intro s hs
        have := guards_level hs
        simp only [decide_eq_true_eq]
        omega
      have hC : (stepSigs P n).countP (fun s => decide (s.level < T)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro s hs
        have := stepSigs_level hs
        simp only [decide_eq_true_eq]
        omega
      unfold sblock
      rw [List.countP_append, hA, hB, hC, Nat.add_zero]

/-- The number of the signals of the steps before `n` whose level is below `T`, if `T` lies
between the levels of the signals of step `i` and of the guards of step `i + 1`. -/
theorem countP_plus (P : Plan) (i T : Nat) (h1 : base P i + 295 ≤ T)
    (h2 : T ≤ base P i + 356) :
    ∀ n, i < n → (sigsUpTo P n).countP (fun s => decide (s.level < T)) = nsig P (i + 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sigsUpTo_succ, List.countP_append]
    rcases Nat.lt_or_ge i n with h | h
    · have h0 : (sblock P n).countP (fun s => decide (s.level < T)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro s hs
        have := sblock_after_level h hs
        simp only [decide_eq_true_eq]
        omega
      rw [ih h, h0, Nat.add_zero]
    · obtain rfl : n = i := by omega
      have hA : (sigsUpTo P n).countP (fun s => decide (s.level < T)) =
          (sigsUpTo P n).length := by
        apply List.countP_eq_length.mpr
        intro s hs
        have := sigsUpTo_level hs
        simp only [decide_eq_true_eq]
        omega
      have hB : (sblock P n).countP (fun s => decide (s.level < T)) = (sblock P n).length := by
        apply List.countP_eq_length.mpr
        intro s hs
        simp only [decide_eq_true_eq]
        rcases sblock_level hs with ⟨_, _, h4⟩ | ⟨_, h4⟩ <;> omega
      rw [hA, hB]
      unfold nsig
      rw [sigsUpTo_succ, List.length_append]

/-- The signals of level less than `base P i + 219` are those of the steps before `i` and the
guards of step `i`. -/
theorem nMinus_eq (P : Plan) (i : Nat) (hi : i < P.length) :
    nMinus P i = nsig P i + nGuards P i :=
  countP_minus P i (base P i + 219) (by omega) (by omega) P.length hi

/-- The signals of level less than `base P i + 340` are those of the steps up to step `i`. -/
theorem nPlus_eq (P : Plan) (i : Nat) (hi : i < P.length) : nPlus P i = nsig P (i + 1) :=
  countP_plus P i (base P i + 340) (by omega) (by omega) P.length hi

theorem sblock_length_le (P : Plan) (i : Nat) : (sblock P i).length ≤ 9 := by
  unfold sblock
  rw [List.length_append, guards_length]
  have h1 : nGuards P i ≤ 7 := by
    cases i with
    | zero => simp [nGuards]
    | succ k => exact (nGuards_bounds P k).2.1
  have h2 : (stepSigs P i).length ≤ 2 := by
    rcases stepSigs_cases P i with h | h | ⟨a, _, h | h⟩ <;> rw [h] <;> simp
  omega

/-- A step has at most nine signals. -/
theorem nsig_le (P : Plan) (n : Nat) : nsig P n ≤ 9 * n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold nsig at ih ⊢
    rw [sigsUpTo_succ, List.length_append]
    have := sblock_length_le P n
    omega

theorem nsig_mono (P : Plan) {i k : Nat} (h : i ≤ k) : nsig P i ≤ nsig P k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h' | h'
    · rw [nsig_succ]; have := ih (by omega); omega
    · rw [Nat.le_antisymm h h']; exact Nat.le_refl _

theorem signals_length (P : Plan) : (signals P).length = nsig P P.length := rfl

end Tiling.Sq3.Emit
