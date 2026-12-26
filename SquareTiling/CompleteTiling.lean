module

public import SquareTiling.CompleteInv
public import SquareTiling.CompleteAssembly
public import SquareTiling.Defs
import Lean.Elab.Tactic.Omega

/-!
# Completeness: a feasible plan gives a tiling of its region

The values of the bits in a run of the program of a valid plan determine a family of stacks:
for every bit its six markers, its storage stack and the bridge to the next bit, and one stack
for every signal. These stacks cover the region row by row without overlaps, consist of whole
squares, and move only on their own lines; hence their squares tile the region.
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling Tiling.Sq3.Shape

/-- A stack of the tiling: the stack `q` of bit `j` (a marker, the storage stack or the bridge
to the next bit), or a signal. -/
inductive Stk where
  | bit (j q : Nat)
  | sig (s : Signal)

/-- The first line of a stack. -/
def Stk.first (P : Plan) : Stk → Int
  | .bit j q => firstB P j q
  | .sig s => s.entry

/-- The last line of a stack. -/
def Stk.last (P : Plan) : Stk → Int
  | .bit j q => lastB P j q
  | .sig s => s.exit

/-- The width of the squares of a stack. -/
def Stk.w : Stk → Nat
  | .bit _ q => if q = 7 then 680 else 2126
  | .sig _ => 27

/-- The height of the squares of a stack. -/
def Stk.h : Stk → Nat
  | .bit _ q => if q = 7 then 680 else 2126
  | .sig _ => 27

/-- The column of a stack in a row. -/
def Stk.pos (P : Plan) (val : Nat → Bool) : Stk → Int → Int
  | .bit j q, y => posB P val j q y
  | .sig s, y => posS P val s y

/-- The stacks of the tiling of the region of a plan. -/
def stacks (P : Plan) : List Stk :=
  ((List.range (nbits P)).flatMap fun j =>
    ((List.range 8).filter fun q => decide (q = 6 → j + 1 < nbits P)).map (Stk.bit j)) ++
  (signals P).map Stk.sig

theorem mem_stacks {P : Plan} {a : Stk} :
    a ∈ stacks P ↔ (∃ j q, a = .bit j q ∧ isStack P j q) ∨ (∃ s, a = .sig s ∧ s ∈ signals P) := by
  unfold stacks isStack
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro (⟨j, hj, q, ⟨hq, h6⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact Or.inl ⟨j, q, rfl, hj, hq, h6⟩
    · exact Or.inr ⟨s, rfl, hs⟩
  · rintro (⟨j, q, rfl, hj, hq, h6⟩ | ⟨s, rfl, hs⟩)
    · exact Or.inl ⟨j, hj, q, ⟨hq, h6⟩, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩

theorem stacks_nodup (P : Plan) : (stacks P).Nodup := by
  unfold stacks
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · show List.Pairwise _ _
    rw [List.pairwise_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · rw [List.pairwise_map, List.pairwise_filter]
      apply List.pairwise_lt_range.imp
      intro q q' hqq _ _ he
      cases he
      omega
    · apply List.pairwise_lt_range.imp
      intro j j' hjj x hx x' hx' he
      simp only [List.mem_map] at hx hx'
      obtain ⟨q, _, rfl⟩ := hx
      obtain ⟨q', _, rfl⟩ := hx'
      cases he
      omega
  · show List.Pairwise _ _
    rw [List.pairwise_map]
    apply (signals_nodup P).imp
    intro s s' hne he
    cases he
    exact hne rfl
  · intro a ha b hb he
    simp only [List.mem_flatMap, List.mem_map] at ha hb
    obtain ⟨_, _, _, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    cases he

theorem w_bit (j q : Nat) : ((Stk.w (.bit j q) : Nat) : Int) = wid q := by
  unfold Stk.w wid
  by_cases hq : q = 7 <;> simp [hq]

theorem h_bit (j q : Nat) : ((Stk.h (.bit j q) : Nat) : Int) = hgt q := by
  unfold Stk.h hgt
  by_cases hq : q = 7 <;> simp [hq]

/-- **The tiling.** The stacks of a valid plan with values of its bits that obey the rules of
its steps tile the region of the plan. -/
theorem complete_of_runVals {P : Plan} (hP : Valid P) {val : Nat → Bool} (hv : RunVals P val) :
    ∃ placed, IsRectTiling threeSquares (region P) placed := by
  apply tiling_of_stacks threeSquares (region P) (stacks P) (stacks_nodup P) (Stk.first P)
    (Stk.last P) Stk.w Stk.h (Stk.pos P val)
  · intro a ha
    rcases mem_stacks.mp ha with ⟨j, q, rfl, hst⟩ | ⟨s, rfl, hs⟩
    · unfold Stk.w Stk.h threeSquares
      by_cases hq : q = 7 <;> simp [hq]
    · simp [Stk.w, Stk.h, threeSquares]
  · intro a ha
    rcases mem_stacks.mp ha with ⟨j, q, rfl, hst⟩ | ⟨s, rfl, hs⟩
    · show 0 < (if q = 7 then 680 else 2126)
      split <;> omega
    · show 0 < 27
      omega
  · intro a ha
    rcases mem_stacks.mp ha with ⟨j, q, rfl, hst⟩ | ⟨s, rfl, hs⟩
    · obtain ⟨h1, h2⟩ := firstB_lt_lastB hP hst
      refine ⟨Int.le_of_lt h1, ?_⟩
      rw [h_bit]
      exact Int.dvd_of_emod_eq_zero h2
    · refine ⟨Int.le_of_lt (entry_lt_exit hP hs), ?_⟩
      exact Int.dvd_of_emod_eq_zero (exit_entry_cong s)
  · intro a ha y h1 h2 hne
    rcases mem_stacks.mp ha with ⟨j, q, rfl, hst⟩ | ⟨s, rfl, hs⟩
    · rw [h_bit]
      exact Int.dvd_of_emod_eq_zero (posB_step hP val hst hne)
    · have h1' : s.entry < y := h1
      exact Int.dvd_of_emod_eq_zero (posS_step hP hv hs (by omega) h2 hne)
  · intro c
    constructor
    · intro hc
      rcases row_cover hP hv hc with ⟨j, q, hst, h1, h2, h3, h4⟩ | ⟨s, hs, h1, h2, h3, h4⟩
      · refine ⟨.bit j q, mem_stacks.mpr (Or.inl ⟨j, q, rfl, hst⟩), h1, h2, h3, ?_⟩
        show c.1 < posB P val j q c.2 + ((Stk.w (.bit j q) : Nat) : Int)
        rw [w_bit]; exact h4
      · exact ⟨.sig s, mem_stacks.mpr (Or.inr ⟨s, rfl, hs⟩), h1, h2, h3, h4⟩
    · rintro ⟨a, ha, h1, h2, h3, h4⟩
      rcases mem_stacks.mp ha with ⟨j, q, rfl, hst⟩ | ⟨s, rfl, hs⟩
      · have h4' : c.1 < posB P val j q c.2 + wid q := by rw [← w_bit j q]; exact h4
        exact row_in_B hP hv ⟨hst, h1, h2, h3, h4'⟩
      · exact row_in_S hP hv ⟨hs, h1, h2, h3, h4⟩
  · intro a ha b hb c ha' hb'
    obtain ⟨a1, a2, a3, a4⟩ := ha'
    obtain ⟨b1, b2, b3, b4⟩ := hb'
    rcases mem_stacks.mp ha with ⟨j, q, rfl, hst⟩ | ⟨s, rfl, hs⟩ <;>
      rcases mem_stacks.mp hb with ⟨j', q', rfl, hst'⟩ | ⟨s', rfl, hs'⟩
    · have a4' : c.1 < posB P val j q c.2 + wid q := by rw [← w_bit j q]; exact a4
      have b4' : c.1 < posB P val j' q' c.2 + wid q' := by rw [← w_bit j' q']; exact b4
      obtain ⟨e1, e2⟩ := row_disj_BB hP hv ⟨hst, a1, a2, a3, a4'⟩ ⟨hst', b1, b2, b3, b4'⟩
      rw [e1, e2]
    · have a4' : c.1 < posB P val j q c.2 + wid q := by rw [← w_bit j q]; exact a4
      exact (row_disj_BS hP hv ⟨hst, a1, a2, a3, a4'⟩ ⟨hs', b1, b2, b3, b4⟩).elim
    · have b4' : c.1 < posB P val j' q' c.2 + wid q' := by rw [← w_bit j' q']; exact b4
      exact (row_disj_BS hP hv ⟨hst', b1, b2, b3, b4'⟩ ⟨hs, a1, a2, a3, a4⟩).elim
    · rw [row_disj_SS hP hv ⟨hs, a1, a2, a3, a4⟩ ⟨hs', b1, b2, b3, b4⟩]

end Tiling.Sq3.Complete

namespace Tiling.Sq3

open Tiling Tiling.Sq3.Complete

/-- **Completeness for valid plans.** If the program of a valid plan is feasible, the region of
the plan has a tiling by the squares of sides `27`, `2126` and `680`. -/
theorem complete_of_valid (P : Plan) (hP : Valid P) (h : Feasible (prog P)) :
    ∃ placed, IsRectTiling threeSquares (region P) placed := by
  obtain ⟨val, hv⟩ := runVals_of_feasible P hP h
  exact complete_of_runVals hP hv

/-- **Completeness.** If the swept program of a fitting addressed program is feasible, the
region of its plan has a tiling by the squares of sides `27`, `2126` and `680`. -/
theorem completeness (Q : List AStep) (hQ : AFitting Q) (h : Feasible (swept Q)) :
    ∃ placed, IsRectTiling threeSquares (region (plan Q)) placed := by
  apply complete_of_valid (plan Q) (valid_plan Q hQ)
  rw [prog_plan]
  exact h

end Tiling.Sq3
