module

public import Tiling.Rewriting.Sweep
public import SquareTiling.Arith
import Lean.Elab.Tactic.Omega

/-!
# The plan of a swept program

The reduction to the three squares starts from the swept program of an addressed program.
Its steps are numbered `0, 1, …, m - 1`, and one more step `m`, the discard, removes the one
bit that a run leaves. A plan is the list of these steps, each with a tag: the tag is `1` for
the rotations of the full revolution at the beginning of every sweep and for the discard, and
`0` for all other steps.

The bits that occur in a run are numbered in the order in which they are created; the
numbering does not depend on the run. For every step `i` the file defines the numbers `Lb P i`
and `Rb P i` of bits removed and created by the steps before it, so that the string before
step `i` consists of the bits `Lb P i, …, Rb P i - 1`, the base level `base P i`, and the class
of every bit, which is the tag of the step that creates it. A plan is valid (`Valid`) if it has
the properties of the plan of a swept program that the construction uses.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The kind of a step of a plan: the four kinds of steps of a rewriting program, and the
discard, which removes the one bit that a run leaves. -/
inductive Kind where
  | app
  | rot
  | dup
  | mat (long : Bool) (bit : Bool)
  | dis
  deriving DecidableEq, Repr

namespace Kind

/-- The number of bits that a step removes at the left end of the string. -/
def rem : Kind → Nat
  | app => 0
  | rot => 1
  | dup => 1
  | mat long _ => blockLen long
  | dis => 1

/-- The number of bits that a step creates at the right end of the string. -/
def cre : Kind → Nat
  | app => 1
  | rot => 1
  | dup => 2
  | mat _ _ => 0
  | dis => 0

/-- The kind of a step of a rewriting program. -/
def ofStep : Step → Kind
  | .append => app
  | .rotate => rot
  | .duplicate => dup
  | .matchDelete long bit => mat long bit

/-- The step of a rewriting program of a given kind; the discard has none. -/
def toStep : Kind → Option Step
  | app => some .append
  | rot => some .rotate
  | dup => some .duplicate
  | mat long bit => some (.matchDelete long bit)
  | dis => none

theorem rem_le (k : Kind) : k.rem ≤ 3 := by
  cases k with
  | mat long bit => cases long <;> simp [rem, blockLen]
  | _ => simp [rem]

theorem cre_le (k : Kind) : k.cre ≤ 2 := by
  cases k <;> simp [cre]

@[simp] theorem toStep_ofStep (σ : Step) : (ofStep σ).toStep = some σ := by
  cases σ <;> rfl

end Kind

/-- A step of a plan: its kind and its tag. -/
structure PStep where
  kind : Kind
  tag : Bool
  deriving DecidableEq, Repr

/-- A plan: the list of its steps `0, 1, …, m`. In a valid plan the last step is the
discard. -/
abbrev Plan := List PStep

/-- The number of bits that step `i` removes (`0` if there is no step `i`). -/
def remAt (P : Plan) (i : Nat) : Nat :=
  match P[i]? with
  | some s => s.kind.rem
  | none => 0

/-- The number of bits that step `i` creates (`0` if there is no step `i`). -/
def creAt (P : Plan) (i : Nat) : Nat :=
  match P[i]? with
  | some s => s.kind.cre
  | none => 0

/-- The tag of step `i`, as a number (`0` if there is no step `i`). -/
def tagAt (P : Plan) (i : Nat) : Nat :=
  match P[i]? with
  | some s => s.tag.toNat
  | none => 0

/-- The number of bits removed by the steps before step `i`: the string before step `i`
begins with the bit of this number. -/
def Lb (P : Plan) : Nat → Nat
  | 0 => 0
  | i + 1 => Lb P i + remAt P i

/-- The number of bits created by the steps before step `i`: the string before step `i`
ends with the bit before this number. -/
def Rb (P : Plan) : Nat → Nat
  | 0 => 0
  | i + 1 => Rb P i + creAt P i

/-- The base level `170 (6 i + τ)` of step `i` with tag `τ`. -/
def base (P : Plan) (i : Nat) : Nat := 170 * (6 * i + tagAt P i)

/-- The classes of the bits, in the order of their numbers: a bit has the tag of the step
that creates it. -/
def classes (P : Plan) : List Nat :=
  P.flatMap fun s => List.replicate s.kind.cre s.tag.toNat

/-- The class of bit `j`. -/
def cls (P : Plan) (j : Nat) : Nat := (classes P)[j]?.getD 0

/-- The rewriting program of a plan: its steps without the discard. -/
def prog (P : Plan) : List Step := P.filterMap fun s => s.kind.toStep

/-! ## The plan of an addressed program -/

/-- The steps of the sweep of an addressed step on strings of length `n` (not counting the
spare bit), with their tags: the `n + 1` rotations of the full revolution at the beginning
have the tag `1`, all other steps the tag `0`. -/
def psweep (n : Nat) (σ : AStep) : Plan :=
  List.replicate (n + 1) ⟨.rot, true⟩ ++ (List.replicate σ.addr ⟨.rot, false⟩ ++
    (⟨Kind.ofStep σ.front, false⟩ :: List.replicate (n + 1 - σ.addr - σ.need) ⟨.rot, false⟩))

/-- The steps of the sweeps of an addressed program, starting with strings of length `n`. -/
def psweeps : Nat → List AStep → Plan
  | _, [] => []
  | n, σ :: Q => psweep n σ ++ psweeps (σ.next n) Q

/-- The plan of the swept program of an addressed program: the step that appends the spare
bit, the sweeps, and the discard. -/
def plan (Q : List AStep) : Plan := ⟨.app, false⟩ :: (psweeps 0 Q ++ [⟨.dis, true⟩])

/-! ## Valid plans -/

/-- A plan is valid if it has the properties of the plan of the swept program of a fitting
addressed program: it begins with an append step of tag `0` and ends with the discard, which
has the tag `1` and is the only discard; every step removes bits that exist, the string is
never empty between two steps, and the discard removes the last bit; every bit that a step
removes has the class opposite to the tag of the step. -/
structure Valid (P : Plan) : Prop where
  head : P[0]? = some ⟨.app, false⟩
  last : P[P.length - 1]? = some ⟨.dis, true⟩
  two : 2 ≤ P.length
  inner : ∀ i s, i + 1 < P.length → P[i]? = some s → s.kind ≠ .dis
  fits : ∀ i, i < P.length → Lb P (i + 1) ≤ Rb P i
  pos : ∀ i, i + 1 < P.length → Lb P (i + 1) < Rb P (i + 1)
  fin : Lb P P.length = Rb P P.length
  classes : ∀ i j, i < P.length → Lb P i ≤ j → j < Lb P (i + 1) → cls P j + tagAt P i = 1

/-! ## Elementary facts -/

theorem remAt_le (P : Plan) (i : Nat) : remAt P i ≤ 3 := by
  unfold remAt
  split
  · exact Kind.rem_le _
  · exact Nat.zero_le _

theorem creAt_le (P : Plan) (i : Nat) : creAt P i ≤ 2 := by
  unfold creAt
  split
  · exact Kind.cre_le _
  · exact Nat.zero_le _

theorem tagAt_le (P : Plan) (i : Nat) : tagAt P i ≤ 1 := by
  unfold tagAt
  split
  · exact Bool.toNat_le _
  · exact Nat.zero_le _

theorem remAt_of_get {P : Plan} {i : Nat} {s : PStep} (h : P[i]? = some s) :
    remAt P i = s.kind.rem := by
  unfold remAt; rw [h]

theorem creAt_of_get {P : Plan} {i : Nat} {s : PStep} (h : P[i]? = some s) :
    creAt P i = s.kind.cre := by
  unfold creAt; rw [h]

theorem tagAt_of_get {P : Plan} {i : Nat} {s : PStep} (h : P[i]? = some s) :
    tagAt P i = s.tag.toNat := by
  unfold tagAt; rw [h]

theorem remAt_of_le {P : Plan} {i : Nat} (h : P.length ≤ i) : remAt P i = 0 := by
  unfold remAt; rw [List.getElem?_eq_none h]

theorem creAt_of_le {P : Plan} {i : Nat} (h : P.length ≤ i) : creAt P i = 0 := by
  unfold creAt; rw [List.getElem?_eq_none h]

@[simp] theorem Lb_zero (P : Plan) : Lb P 0 = 0 := rfl

@[simp] theorem Rb_zero (P : Plan) : Rb P 0 = 0 := rfl

theorem Lb_succ (P : Plan) (i : Nat) : Lb P (i + 1) = Lb P i + remAt P i := rfl

theorem Rb_succ (P : Plan) (i : Nat) : Rb P (i + 1) = Rb P i + creAt P i := rfl

theorem Lb_mono (P : Plan) {i k : Nat} (h : i ≤ k) : Lb P i ≤ Lb P k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h' | h'
    · rw [Lb_succ]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [Nat.le_antisymm h h']; exact Nat.le_refl _

theorem Rb_mono (P : Plan) {i k : Nat} (h : i ≤ k) : Rb P i ≤ Rb P k := by
  induction k with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h' | h'
    · rw [Rb_succ]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [Nat.le_antisymm h h']; exact Nat.le_refl _

/-- Consecutive base levels differ by `850`, `1020` or `1190`. -/
theorem base_succ (P : Plan) (i : Nat) :
    base P i + 850 ≤ base P (i + 1) ∧ base P (i + 1) ≤ base P i + 1190 := by
  have h1 := tagAt_le P i
  have h2 := tagAt_le P (i + 1)
  unfold base
  omega

theorem base_mono (P : Plan) {i k : Nat} (h : i ≤ k) : base P i + 850 * (k - i) ≤ base P k := by
  induction k with
  | zero =>
    rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_ge i (k + 1) with h' | h'
    · have h1 := ih (by omega)
      have h2 := (base_succ P k).1
      omega
    · rw [Nat.le_antisymm h h']; omega

theorem base_lt (P : Plan) {i k : Nat} (h : i < k) : base P i + 850 ≤ base P k := by
  have := base_mono P (Nat.le_of_lt h)
  omega

/-! ## Shifting a plan by one step -/

theorem remAt_cons_succ (s : PStep) (P : Plan) (i : Nat) : remAt (s :: P) (i + 1) = remAt P i := by
  unfold remAt; rw [List.getElem?_cons_succ]

theorem creAt_cons_succ (s : PStep) (P : Plan) (i : Nat) : creAt (s :: P) (i + 1) = creAt P i := by
  unfold creAt; rw [List.getElem?_cons_succ]

theorem tagAt_cons_succ (s : PStep) (P : Plan) (i : Nat) : tagAt (s :: P) (i + 1) = tagAt P i := by
  unfold tagAt; rw [List.getElem?_cons_succ]

theorem Lb_cons (s : PStep) (P : Plan) (i : Nat) :
    Lb (s :: P) (i + 1) = s.kind.rem + Lb P i := by
  induction i with
  | zero => simp [Lb, remAt]
  | succ i ih => rw [Lb_succ, ih, remAt_cons_succ, Lb_succ]; omega

theorem Rb_cons (s : PStep) (P : Plan) (i : Nat) :
    Rb (s :: P) (i + 1) = s.kind.cre + Rb P i := by
  induction i with
  | zero => simp [Rb, creAt]
  | succ i ih => rw [Rb_succ, ih, creAt_cons_succ, Rb_succ]; omega

theorem classes_cons (s : PStep) (P : Plan) :
    classes (s :: P) = List.replicate s.kind.cre s.tag.toNat ++ classes P := by
  simp [classes]

/-- A bit has the tag of the step that creates it. -/
theorem cls_eq_tag (P : Plan) (i j : Nat) (hi : i < P.length) (h1 : Rb P i ≤ j)
    (h2 : j < Rb P (i + 1)) : cls P j = tagAt P i := by
  induction P generalizing i j with
  | nil => simp at hi
  | cons s P ih =>
    unfold cls
    rw [classes_cons]
    cases i with
    | zero =>
      have h3 : j < s.kind.cre := by
        rw [Rb_cons] at h2; simpa using h2
      rw [List.getElem?_append_left (by simpa using h3), List.getElem?_replicate_of_lt h3]
      simp [tagAt]
    | succ i =>
      rw [Rb_cons] at h1
      rw [Rb_cons] at h2
      rw [List.getElem?_append_right (by simp; omega), List.length_replicate, tagAt_cons_succ]
      exact ih i (j - s.kind.cre) (by simpa using hi) (by omega) (by omega)

/-- All bits that are created by steps with the same tag have this tag as their class. -/
theorem cls_of_range (P : Plan) (τ a c j : Nat) (hc : c ≤ P.length)
    (htag : ∀ i, a ≤ i → i < c → tagAt P i = τ) (h1 : Rb P a ≤ j) (h2 : j < Rb P c) :
    cls P j = τ := by
  induction c with
  | zero =>
    have := Rb_mono P (Nat.zero_le a)
    simp at h2
  | succ c ih =>
    rcases Nat.lt_or_ge j (Rb P c) with h3 | h3
    · exact ih (by omega) (fun i hi hic => htag i hi (by omega)) h3
    · have hac : a ≤ c := by
        apply Nat.le_of_not_lt
        intro hlt
        have := Rb_mono P (show c + 1 ≤ a by omega)
        omega
      rw [cls_eq_tag P c j (by omega) h3 h2]
      exact htag c hac (by omega)

/-! ## Consequences of validity -/

namespace Valid

variable {P : Plan}

theorem length_pos (hP : Valid P) : 0 < P.length := by
  have := hP.two; omega

/-- The string before every step after the first is not empty. -/
theorem lb_lt_rb (hP : Valid P) {i : Nat} (h1 : 1 ≤ i) (h2 : i < P.length) :
    Lb P i < Rb P i := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  exact hP.pos k h2

theorem remAt_zero (hP : Valid P) : remAt P 0 = 0 := by
  rw [remAt_of_get hP.head]; rfl

theorem creAt_zero (hP : Valid P) : creAt P 0 = 1 := by
  rw [creAt_of_get hP.head]; rfl

theorem tagAt_zero (hP : Valid P) : tagAt P 0 = 0 := by
  rw [tagAt_of_get hP.head]; rfl

theorem base_zero (hP : Valid P) : base P 0 = 0 := by
  unfold base; rw [hP.tagAt_zero]

theorem Lb_one (hP : Valid P) : Lb P 1 = 0 := by
  rw [Lb_succ, hP.remAt_zero]; rfl

theorem Rb_one (hP : Valid P) : Rb P 1 = 1 := by
  rw [Rb_succ, hP.creAt_zero]; rfl

theorem remAt_last (hP : Valid P) : remAt P (P.length - 1) = 1 := by
  rw [remAt_of_get hP.last]; rfl

theorem creAt_last (hP : Valid P) : creAt P (P.length - 1) = 0 := by
  rw [creAt_of_get hP.last]; rfl

theorem tagAt_last (hP : Valid P) : tagAt P (P.length - 1) = 1 := by
  rw [tagAt_of_get hP.last]; rfl

/-- The discard removes the last bit of the string. -/
theorem Lb_last (hP : Valid P) : Lb P (P.length - 1) + 1 = Rb P (P.length - 1) := by
  have h := hP.fin
  have h2 := hP.two
  obtain ⟨m, hm⟩ : ∃ m, P.length = m + 1 := ⟨P.length - 1, by omega⟩
  rw [hm] at h
  rw [Lb_succ, Rb_succ] at h
  have h3 := hP.remAt_last
  have h4 := hP.creAt_last
  rw [hm] at h3 h4
  rw [hm]
  simp only [Nat.add_sub_cancel] at h3 h4 ⊢
  omega

/-- The class of a bit that step `i` creates and the class of a bit that it removes differ. -/
theorem cls_removed (hP : Valid P) {i j : Nat} (hi : i < P.length) (h1 : Lb P i ≤ j)
    (h2 : j < Lb P (i + 1)) : cls P j + tagAt P i = 1 :=
  hP.classes i j hi h1 h2

end Valid

end Tiling.Sq3
