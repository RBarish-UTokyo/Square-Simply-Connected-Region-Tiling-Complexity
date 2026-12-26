module

public import SquareTiling.Steps
public import SquareTiling.Classes
import Lean.Elab.Tactic.Omega

/-!
# Soundness

Let a labeling of a tiling of the region of a valid plan follow the stacks. A stored bit of
class `κ` stores the value `κ xor s`, where `s` says whether its storage stack is on the right
in its reference row (`val`). The string before step `i` is read off the stored bits
`Lb P i, …, Rb P i - 1`. By the lemma on classes and the lemmas on rotation, duplication and
match, consecutive strings are related by the rules of the steps, so the strings form a run of
the rewriting program of the plan; the last string has length one. Hence the program is
feasible (`sound_of_follows`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Segments of values -/

/-- The values `f a, f (a + 1), …, f (b - 1)`. -/
def seg (f : Nat → Bool) (a b : Nat) : List Bool := (List.range (b - a)).map fun e => f (a + e)

theorem seg_length (f : Nat → Bool) (a b : Nat) : (seg f a b).length = b - a := by
  simp [seg]

theorem seg_self (f : Nat → Bool) (a : Nat) : seg f a a = [] := by
  simp [seg]

theorem seg_succ_right (f : Nat → Bool) {a b : Nat} (h : a ≤ b) :
    seg f a (b + 1) = seg f a b ++ [f b] := by
  unfold seg
  rw [show b + 1 - a = (b - a) + 1 by omega, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil]
  rw [show a + (b - a) = b by omega]

theorem seg_cons (f : Nat → Bool) {a b : Nat} (h : a < b) :
    seg f a b = f a :: seg f (a + 1) b := by
  unfold seg
  rw [show b - a = (b - (a + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp only [Function.comp, Nat.succ_eq_add_one]
  congr 1
  omega

theorem seg_append (f : Nat → Bool) {a b : Nat} (h1 : a ≤ b) :
    ∀ d, seg f a (b + d) = seg f a b ++ seg f b (b + d) := by
  intro d
  induction d with
  | zero => rw [Nat.add_zero, seg_self, List.append_nil]
  | succ d ih =>
    rw [show b + (d + 1) = b + d + 1 by omega, seg_succ_right f (by omega), ih,
      seg_succ_right f (by omega), List.append_assoc]

/-! ## Values of stored bits -/

section

variable {P : Plan} {placed : List PRect} {lab : PRect → Stk}

/-- The side of a stored bit: `true` if its storage stack is on the right in its reference
row. -/
noncomputable def sideOf (P : Plan) (placed : List PRect) (lab : PRect → Stk) (j : Nat) : Bool :=
  open Classical in decide (OnRight placed lab j (refRow P j))

/-- The value of a stored bit: its class `xor` its side. -/
noncomputable def val (P : Plan) (placed : List PRect) (lab : PRect → Stk) (j : Nat) : Bool :=
  decide (cls P j = 1) ^^ sideOf P placed lab j

theorem sideOf_iff (j : Nat) : sideOf P placed lab j = true ↔ OnRight placed lab j (refRow P j) := by
  unfold sideOf; simp

variable (hP : Valid P) (T : Tiles (region P) placed) (F : Follows P placed lab)

include hP T F in
/-- A rotation or a duplication moves the value of the removed stored bit into every new
stored bit. -/
theorem val_rot {i : Nat} (hi : i < P.length) {κd : Kind} {τ : Bool}
    (hk : P[i]? = some ⟨κd, τ⟩) (hκ : κd = .rot ∨ κd = .dup) {j1 : Nat}
    (h1 : Rb P i ≤ j1) (h2 : j1 < Rb P (i + 1)) :
    val P placed lab j1 = val P placed lab (Lb P i) := by
  obtain ⟨_, _, _, hj0, hj1, hr0, hc1, htag⟩ := rot_facts hP hi hk hκ h1 h2
  obtain ⟨-, k0, -, -⟩ := bit_tags hP hj0
  obtain ⟨c1, -, -, -⟩ := bit_tags hP hj1
  rw [hr0] at k0
  rw [hc1] at c1
  have hs := rot_sides hP T F hi hk hκ h1 h2
  have ht := tagAt_le P i
  unfold val
  have e1 : sideOf P placed lab j1 = !sideOf P placed lab (Lb P i) := by
    cases h : sideOf P placed lab (Lb P i)
    · have : ¬ OnRight placed lab (Lb P i) (refRow P (Lb P i)) := by
        intro h'; rw [← sideOf_iff] at h'; rw [h] at h'; cases h'
      exact (sideOf_iff j1).mpr (hs.mpr this)
    · have : OnRight placed lab (Lb P i) (refRow P (Lb P i)) := (sideOf_iff _).mp h
      cases h' : sideOf P placed lab j1
      · rfl
      · exact absurd this (hs.mp ((sideOf_iff j1).mp h'))
  rw [e1]
  have hc : cls P j1 = 1 ↔ ¬ (cls P (Lb P i) = 1) := by omega
  cases hx : decide (cls P j1 = 1) <;> cases hy : decide (cls P (Lb P i) = 1) <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hx hy <;>
    cases sideOf P placed lab (Lb P i) <;> simp_all

include hP T F in
/-- A match step finds a stored bit of the value of the step among the stored bits that it
removes. -/
theorem val_match {i : Nat} (hi : i < P.length) {long β τ : Bool}
    (hk : P[i]? = some ⟨.mat long β, τ⟩) :
    ∃ m, m < blockLen long ∧ val P placed lab (Lb P i + m) = β := by
  obtain ⟨m, hm, hside⟩ := match_side hP T F hi hk
  refine ⟨m, hm, ?_⟩
  have hrem : remAt P i = blockLen long := by rw [remAt_of_get hk]; rfl
  have hfit := hP.fits i hi
  have hj : Lb P i + m < nBits P := by
    have := Rb_mono P (show i ≤ P.length by omega)
    rw [Lb_succ, hrem] at hfit
    unfold nBits; omega
  have hr : remover P (Lb P i + m) = i := remover_eq P hi (by omega)
    (by rw [Lb_succ, hrem]; omega)
  obtain ⟨-, k0, -, -⟩ := bit_tags hP hj
  rw [hr, tagAt_of_get hk] at k0
  unfold val
  have hsd : sideOf P placed lab (Lb P i + m) = decide (β = τ) := by
    cases h : decide (β = τ)
    · cases h' : sideOf P placed lab (Lb P i + m)
      · rfl
      · have := hside.mp ((sideOf_iff _).mp h')
        simp [this] at h
    · have hb : β = τ := of_decide_eq_true h
      exact (sideOf_iff _).mpr (hside.mpr hb)
  rw [hsd]
  cases β <;> cases τ <;> simp_all <;> omega

theorem Lb_le_Rb (hP : Valid P) {n : Nat} (hn : n < P.length) : Lb P n ≤ Rb P n := by
  have h1 := hP.fits n hn
  have h2 := Lb_mono P (show n ≤ n + 1 by omega)
  omega

include hP T F in
/-- **Every step except the discard turns the string before it into the string after it.** -/
theorem step_rule {n : Nat} (hn : n + 1 < P.length) {s : PStep} (hs : P[n]? = some s) :
    ∃ σ, s.kind.toStep = some σ ∧
      Rule σ (seg (val P placed lab) (Lb P n) (Rb P n))
        (seg (val P placed lab) (Lb P (n + 1)) (Rb P (n + 1))) := by
  have hinner := hP.inner n s hn hs
  have hle := Lb_le_Rb hP (n := n) (by omega)
  have hfit := hP.fits n (by omega)
  obtain ⟨κd, τ⟩ := s
  rw [Lb_succ, Rb_succ, remAt_of_get hs, creAt_of_get hs]
  cases κd with
  | app =>
    refine ⟨.append, rfl, ?_⟩
    simp only [Kind.rem, Kind.cre, Nat.add_zero]
    rw [seg_succ_right _ hle]
    exact .append _ _
  | rot =>
    refine ⟨.rotate, rfl, ?_⟩
    simp only [Kind.rem, Kind.cre]
    simp only [Lb_succ, remAt_of_get hs, Kind.rem] at hfit
    rw [seg_cons _ (by omega), seg_succ_right _ (by omega)]
    rw [val_rot hP T F (by omega) hs (Or.inl rfl) (Nat.le_refl _)
      (by rw [Rb_succ, creAt_of_get hs]; simp [Kind.cre])]
    exact .rotate _ _
  | dup =>
    refine ⟨.duplicate, rfl, ?_⟩
    simp only [Kind.rem, Kind.cre]
    simp only [Lb_succ, remAt_of_get hs, Kind.rem] at hfit
    rw [seg_cons _ (by omega), show Rb P n + 2 = Rb P n + 1 + 1 by omega,
      seg_succ_right _ (by omega), seg_succ_right _ (by omega)]
    have e1 := val_rot hP T F (by omega) hs (Or.inr rfl) (j1 := Rb P n) (Nat.le_refl _)
      (by rw [Rb_succ, creAt_of_get hs]; simp [Kind.cre])
    have e2 := val_rot hP T F (by omega) hs (Or.inr rfl) (j1 := Rb P n + 1) (by omega)
      (by rw [Rb_succ, creAt_of_get hs]; simp [Kind.cre])
    rw [e1, e2, List.append_assoc]
    exact .duplicate _ _
  | mat long β =>
    refine ⟨.matchDelete long β, rfl, ?_⟩
    simp only [Kind.rem, Kind.cre, Nat.add_zero]
    simp only [Lb_succ, remAt_of_get hs, Kind.rem] at hfit
    obtain ⟨m, hm, hv⟩ := val_match hP T F (by omega) hs
    have hsplit := seg_append (val P placed lab) (a := Lb P n) (b := Lb P n + blockLen long)
      (by omega) (Rb P n - (Lb P n + blockLen long))
    rw [show Lb P n + blockLen long + (Rb P n - (Lb P n + blockLen long)) = Rb P n by omega]
      at hsplit
    rw [hsplit]
    cases long with
    | false =>
      simp only [blockLen, Bool.false_eq_true, ite_false] at hm ⊢
      rw [seg_cons _ (by omega), seg_cons _ (by omega), show Lb P n + 1 + 1 = Lb P n + 2 by omega,
        seg_self]
      apply Rule.matchTwo
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl
      · left; simpa using hv
      · right; exact hv
    | true =>
      simp only [blockLen, ite_true] at hm ⊢
      rw [seg_cons _ (by omega), seg_cons _ (by omega), seg_cons _ (by omega),
        show Lb P n + 1 + 1 + 1 = Lb P n + 3 by omega, seg_self]
      apply Rule.matchThree
      have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      rcases this with rfl | rfl | rfl
      · left; simpa using hv
      · right; left; exact hv
      · right; right; rw [show Lb P n + 1 + 1 = Lb P n + 2 by omega]; exact hv
  | dis => exact absurd rfl hinner

include hP T F in
/-- The strings before the steps form a run of the steps before the discard. -/
theorem runs_prefix : ∀ n, n < P.length →
    Runs (prog (P.take n)) [] (seg (val P placed lab) (Lb P n) (Rb P n)) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [List.take_zero, Lb_zero, Rb_zero, seg_self]
    exact .nil []
  | succ n ih =>
    intro hn
    have hget : P[n]? = some P[n] := List.getElem?_eq_getElem (by omega)
    obtain ⟨σ, hσ, hrule⟩ := step_rule hP T F hn hget
    rw [List.take_add_one, hget, Option.toList_some, prog_append]
    have hp : prog [P[n]] = [σ] := by
      unfold prog; rw [List.filterMap_cons, hσ]; rfl
    rw [hp, runs_append_iff]
    exact ⟨_, ih (by omega), (runs_singleton_iff _ _ _).mpr hrule⟩

include hP T F in
/-- **Soundness, second half**: if a labeling of a tiling of the region of a valid plan follows
the stacks, the rewriting program of the plan is feasible. -/
theorem sound_of_follows : Feasible (prog P) := by
  have hlen := hP.two
  have hr := runs_prefix hP T F (P.length - 1) (by omega)
  have hprog : prog (P.take (P.length - 1)) = prog P := by
    conv => rhs; rw [← List.take_length (l := P), show P.length = P.length - 1 + 1 by omega]
    rw [List.take_add_one, hP.last, Option.toList_some, prog_append]
    simp [prog, Kind.toStep]
  rw [hprog] at hr
  have hl : (seg (val P placed lab) (Lb P (P.length - 1)) (Rb P (P.length - 1))).length = 1 := by
    rw [seg_length]; have := hP.Lb_last; omega
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
  rw [hx] at hr
  exact ⟨x, hr⟩

end

/-- **Soundness**, given that every tiling of the region of a valid plan has a labeling that
follows the stacks. -/
theorem sound_of_valid_of
    (hfollows : ∀ (P : Plan) (placed : List PRect), Valid P → Tiles (region P) placed →
      ∃ lab, Follows P placed lab)
    (P : Plan) (hP : Valid P) (placed : List PRect)
    (h : IsRectTiling threeSquares (region P) placed) : Feasible (prog P) := by
  have T := Tiles.of_isRectTiling h
  obtain ⟨lab, F⟩ := hfollows P placed hP T
  exact sound_of_follows hP T F

/-- **Soundness for swept programs**, given that every tiling of the region of a valid plan
has a labeling that follows the stacks: if the region of the plan of the swept program of a
fitting addressed program has a tiling by the three squares, the swept program is
feasible. -/
theorem soundness_of
    (hfollows : ∀ (P : Plan) (placed : List PRect), Valid P → Tiles (region P) placed →
      ∃ lab, Follows P placed lab)
    (Q : List AStep) (hQ : AFitting Q) (placed : List PRect)
    (h : IsRectTiling threeSquares (region (plan Q)) placed) : Feasible (swept Q) := by
  rw [← prog_plan Q]
  exact sound_of_valid_of hfollows (plan Q) (valid_plan Q hQ) placed h

end Tiling.Sq3
