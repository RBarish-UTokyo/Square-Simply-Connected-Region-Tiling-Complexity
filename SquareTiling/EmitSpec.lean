module

public import SquareTiling.EmitRec
import Lean.Elab.Tactic.Omega

/-!
# The cells of the region as sums of witnesses

A formula emitter can only count: it writes one clause for every way through its loops in
which all comparisons hold. This file describes the region of a plan in this form. For a cell
`(x, y)` with natural coordinates it defines a number `regCnt P x y`, a sum over steps and
signals of products of indicators, and shows that it is positive exactly if the cell belongs
to the region (`regCnt_pos`, in `SquareTiling.EmitBranch`, where the branches are treated).

The main part needs two counts in a row: the number of split lines above the row and the
number of signals that have entered, at the left end, and the number of join lines above the
row and of signals that have left, at the right end. Since the split lines, the join lines, the
entry lines and the exit lines each increase along the steps and the signals, each count is
determined by one comparison per witness: the left end of row `y` lies at most at `x` exactly
if some step `i` with `y` above its split line and some number `k`, at most the number of
signals that have entered, satisfy `ξ(Lᵢ, k) ≤ x` (`left_iff`), and similarly at the right end
(`right_iff`).
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling

/-! ## Indicators and sums -/

/-- `1` if the proposition holds and `0` otherwise. -/
def ind (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem ind_pos {p : Prop} [Decidable p] : 0 < ind p ↔ p := by
  unfold ind; split <;> simp_all

theorem mul_pos_iff' {a b : Nat} : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.pos_of_ne_zero ?_⟩ <;> intro h0 <;> simp [h0] at h
  · rintro ⟨h1, h2⟩; exact Nat.mul_pos h1 h2

theorem sum_range_pos (f : Nat → Nat) (n : Nat) :
    0 < ((List.range n).map f).sum ↔ ∃ i, i < n ∧ 0 < f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    constructor
    · intro h
      rcases Nat.eq_zero_or_pos ((List.map f (List.range n)).sum) with h0 | h0
      · exact ⟨n, by omega, by omega⟩
      · obtain ⟨i, hi, hf⟩ := ih.mp h0
        exact ⟨i, by omega, hf⟩
    · rintro ⟨i, hi, hf⟩
      rcases Nat.lt_or_ge i n with h | h
      · have := ih.mpr ⟨i, h, hf⟩; omega
      · obtain rfl : i = n := by omega
        omega

/-- All pairs of a list are in increasing order. -/
def AllLe (l : List (Nat × Nat)) : Prop := l.all (fun p => decide (p.1 ≤ p.2)) = true

/-- Whether all pairs of a list are in increasing order is decidable. -/
instance (l : List (Nat × Nat)) : Decidable (AllLe l) := by unfold AllLe; infer_instance

theorem allLe_iff (l : List (Nat × Nat)) : AllLe l ↔ ∀ p, p ∈ l → p.1 ≤ p.2 := by
  unfold AllLe
  simp

/-! ## Lines as natural numbers -/

namespace SR

/-- The split line of the step of a record. -/
def vN (r : SR) : Nat := (r.base + 339) * 2126 + 57402 * (r.lb + r.rem) + 2072

/-- The join line of the step of a record. -/
def uN (r : SR) : Nat := (r.base + 218) * 2126 + 57402 * r.rb + 2072

end SR

end Tiling.Sq3.Emit

namespace Tiling.Sq3

namespace Signal

/-- The entry line of a signal, as a natural number. -/
def emEntry (s : Signal) : Nat := s.level * 2126 + 57402 * s.lo - 27

/-- The exit line of a signal, as a natural number. -/
def emExit (s : Signal) : Nat := (s.level + 27 * s.allow) * 2126 + 57402 * s.hi - 81

end Signal

end Tiling.Sq3

namespace Tiling.Sq3.Emit

open Tiling

theorem vN_eq {P : Plan} {i : Nat} (hi : i < P.length) :
    ((recAt P i).vN : Int) = splitLine P i := by
  unfold SR.vN splitLine
  rw [recAt_base hi, recAt_lb, recAt_rem hi, ← Lb_succ]
  omega

theorem uN_eq {P : Plan} {i : Nat} (hi : i < P.length) : ((recAt P i).uN : Int) = joinLine P i := by
  unfold SR.uN joinLine
  rw [recAt_base hi, recAt_rb]
  omega

theorem signal_level_pos {P : Plan} {s : Signal} (hs : s ∈ signals P) : 1 ≤ s.level := by
  rcases sig_cases hs with ⟨k, _, h1, _⟩ | ⟨i, _, h1, _⟩ <;> omega

theorem entryN_eq {P : Plan} {s : Signal} (hs : s ∈ signals P) : (s.emEntry : Int) = s.entry := by
  have := signal_level_pos hs
  unfold Signal.emEntry Signal.entry
  omega

theorem exitN_eq {P : Plan} {s : Signal} (hs : s ∈ signals P) : (s.emExit : Int) = s.exit := by
  have := signal_level_pos hs
  unfold Signal.emExit Signal.exit
  omega

/-! ## Sorted lines -/

/-- In a list that is sorted by `g`, the elements with `g ≤ y` form a beginning of the list. -/
theorem sorted_prefix {α : Type} (g : α → Int) (y : Int) : ∀ (l : List α),
    l.Pairwise (fun a b => g a < g b) →
    ∀ j (hj : j < l.length), (g l[j] ≤ y ↔ j < l.countP (fun a => decide (g a ≤ y))) := by
  intro l
  induction l with
  | nil => intro _ j hj; simp at hj
  | cons a l ih =>
    intro hl j hj
    rw [List.pairwise_cons] at hl
    have hcnt : y < g a → l.countP (fun a => decide (g a ≤ y)) = 0 := by
      intro ha
      apply List.countP_eq_zero.mpr
      intro b hb
      have := hl.1 b hb
      simp only [decide_eq_true_eq]
      omega
    rw [List.countP_cons]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, decide_eq_true_eq]
      by_cases ha : g a ≤ y
      · simp only [ha, ↓reduceIte, true_iff]; omega
      · simp only [ha, ↓reduceIte, false_iff]
        rw [hcnt (by omega)]; omega
    | succ j =>
      simp only [List.getElem_cons_succ, decide_eq_true_eq]
      have hj' : j < l.length := by simp at hj; omega
      rw [ih hl.2 j hj']
      by_cases ha : g a ≤ y
      · simp only [ha, ↓reduceIte]; omega
      · simp only [ha, ↓reduceIte]
        rw [hcnt (by omega)]; omega

theorem splitLine_lt (P : Plan) {a b : Nat} (h : a < b) : splitLine P a < splitLine P b := by
  unfold splitLine
  have h1 := base_lt P h
  have h2 := Lb_mono P (show a + 1 ≤ b + 1 by omega)
  omega

theorem joinLine_lt (P : Plan) {a b : Nat} (h : a < b) : joinLine P a < joinLine P b := by
  unfold joinLine
  have h1 := base_lt P h
  have h2 := Rb_mono P (Nat.le_of_lt h)
  omega

theorem split_prefix (P : Plan) (y : Int) : ∀ j, j < P.length →
    (splitLine P j ≤ y ↔
      j < (List.range P.length).countP (fun i => decide (splitLine P i ≤ y))) := by
  intro j hj
  have := sorted_prefix (fun i => splitLine P i) y (List.range P.length)
    (List.pairwise_lt_range.imp (fun h => splitLine_lt P h)) j (by simpa using hj)
  simpa using this

theorem join_prefix (P : Plan) (y : Int) : ∀ j, j < P.length →
    (joinLine P j ≤ y ↔
      j < (List.range P.length).countP (fun i => decide (joinLine P i ≤ y))) := by
  intro j hj
  have := sorted_prefix (fun i => joinLine P i) y (List.range P.length)
    (List.pairwise_lt_range.imp (fun h => joinLine_lt P h)) j (by simpa using hj)
  simpa using this

theorem entry_prefix (P : Plan) (y : Int) : ∀ j (hj : j < (signals P).length),
    ((signals P)[j].entry ≤ y ↔ j < nIn P y) :=
  sorted_prefix (fun s => s.entry) y (signals P)
    ((signals_pairwise P).imp (fun {a b} h => by unfold SigLt at h; unfold Signal.entry; omega))

theorem exit_prefix (P : Plan) (y : Int) : ∀ j (hj : j < (signals P).length),
    ((signals P)[j].exit ≤ y ↔ j < nOut P y) :=
  sorted_prefix (fun s => s.exit) y (signals P)
    ((signals_pairwise P).imp (fun {a b} h => by unfold SigLt at h; unfold Signal.exit; omega))

/-! ## The two ends of the main part -/

/-- **The left end of the main part.** In row `y`, the left end of the main part lies at most
at the column `x` exactly if some step `i` whose split line lies below row `y` and some number
`k` of signals, at most the number of signals that have entered by row `y`, give a column
`ξ(Lᵢ, k)` at most at `x`. -/
theorem left_iff (P : Plan) (x y : Int) (hy : y < splitLine P (P.length - 1))
    (hlen : 1 ≤ P.length) :
    xi P (Lrow P y) (nIn P y) ≤ x ↔
      ∃ i, i < P.length ∧ y < splitLine P i ∧ ∃ k : Nat,
        (k = 0 ∨ ∃ j, ∃ hj : j < (signals P).length, k = j + 1 ∧ (signals P)[j].entry ≤ y) ∧
        27 * (10 * (P.length : Int) + 2) + 15562 * (Lb P i : Int) ≤ x + 27 * (k : Int) := by
  have hS := split_prefix P y
  have hE := entry_prefix P y
  have hnI : nIn P y ≤ (signals P).length := List.countP_le_length
  unfold Lrow xi
  constructor
  · intro h
    refine ⟨(List.range P.length).countP (fun i => decide (splitLine P i ≤ y)), ?_, ?_,
      nIn P y, ?_, ?_⟩
    · have := hS (P.length - 1) (by omega)
      have h1 : ¬ (splitLine P (P.length - 1) ≤ y) := by omega
      rw [this] at h1
      omega
    · have := List.countP_le_length (p := fun i => decide (splitLine P i ≤ y))
        (l := List.range P.length)
      rw [List.length_range] at this
      rcases Nat.lt_or_ge ((List.range P.length).countP (fun i => decide (splitLine P i ≤ y)))
        P.length with h2 | h2
      · have h3 := hS _ h2
        have h4 : ¬ (splitLine P ((List.range P.length).countP
          (fun i => decide (splitLine P i ≤ y))) ≤ y) := by rw [h3]; omega
        omega
      · exfalso
        have := hS (P.length - 1) (by omega)
        have h1 : ¬ (splitLine P (P.length - 1) ≤ y) := by omega
        rw [this] at h1
        omega
    · rcases Nat.eq_zero_or_pos (nIn P y) with h0 | h0
      · exact Or.inl h0
      · right
        refine ⟨nIn P y - 1, by omega, by omega, ?_⟩
        exact (hE (nIn P y - 1) (by omega)).mpr (by omega)
    · omega
  · rintro ⟨i, hi, hyi, k, hk, hx⟩
    have hc : (List.range P.length).countP (fun i => decide (splitLine P i ≤ y)) ≤ i := by
      apply Nat.le_of_not_lt
      intro hlt
      have := (hS i hi).mpr hlt
      omega
    have hL := Lb_mono P hc
    have hkn : k ≤ nIn P y := by
      rcases hk with rfl | ⟨j, hj, rfl, he⟩
      · exact Nat.zero_le _
      · exact (hE j hj).mp he
    omega

/-- **The right end of the main part.** In row `y`, the right end of the main part lies beyond
the column `x` exactly if some step `i` whose join line lies at or above row `y` and some number
`k` of signals, at least the number of signals that have left by row `y`, give a column
`ξ(Rᵢ₊₁, k) - 2126` beyond `x`. -/
theorem right_iff (P : Plan) (x y : Int) (hy : joinLine P 0 ≤ y) (hlen : 1 ≤ P.length) :
    x < xi P (Rrow P y) (nOut P y) - 2126 ↔
      ∃ i, i < P.length ∧ joinLine P i ≤ y ∧ ∃ k : Nat,
        (k = (signals P).length ∨
          ∃ j, ∃ hj : j < (signals P).length, k = j ∧ y < (signals P)[j].exit) ∧
        x + 27 * (k : Int) + 2126 <
          27 * (10 * (P.length : Int) + 2) + 15562 * (Rb P (i + 1) : Int) := by
  have hS := join_prefix P y
  have hE := exit_prefix P y
  have hnO : nOut P y ≤ (signals P).length := List.countP_le_length
  have hcl : (List.range P.length).countP (fun i => decide (joinLine P i ≤ y)) ≤ P.length := by
    have := List.countP_le_length (p := fun i => decide (joinLine P i ≤ y))
      (l := List.range P.length)
    rwa [List.length_range] at this
  have hc1 : 1 ≤ (List.range P.length).countP (fun i => decide (joinLine P i ≤ y)) :=
    (hS 0 hlen).mp hy
  unfold Rrow xi
  constructor
  · intro h
    refine ⟨(List.range P.length).countP (fun i => decide (joinLine P i ≤ y)) - 1, by omega,
      (hS _ (by omega)).mpr (by omega), nOut P y, ?_, ?_⟩
    · rcases Nat.lt_or_ge (nOut P y) (signals P).length with h0 | h0
      · right
        refine ⟨nOut P y, h0, rfl, ?_⟩
        have := hE (nOut P y) h0
        have h1 : ¬ ((signals P)[nOut P y].exit ≤ y) := by rw [this]; omega
        omega
      · left; omega
    · rw [Nat.sub_add_cancel hc1]
      omega
  · rintro ⟨i, hi, hyi, k, hk, hx⟩
    have hc : i + 1 ≤ (List.range P.length).countP (fun i => decide (joinLine P i ≤ y)) :=
      (hS i hi).mp hyi
    have hR := Rb_mono P hc
    have hkn : nOut P y ≤ k := by
      rcases hk with hk | ⟨j, hj, hkj, he⟩
      · omega
      · apply Nat.le_of_not_lt
        intro hlt
        have := (hE j hj).mpr (by omega)
        omega
    omega

/-! ## The slots of a stored bit -/

/-- The first column of a slot, as a natural number. -/
def slotOffN : Nat → Nat
  | 0 => 0
  | 1 => 2126
  | 2 => 4252
  | 3 => 7058
  | 4 => 9184
  | 5 => 11310
  | 6 => 13436
  | _ => 6378

/-- The width of a slot, as a natural number. -/
def slotWidthN (q : Nat) : Nat := if q = 7 then 680 else 2126

/-- The top line of a slot in an upper branch, as a natural number. -/
def slotTopN : Nat → Nat
  | 0 => 0
  | 1 => 18387
  | 2 => 27567
  | 3 => 27621
  | 4 => 36801
  | 5 => 55188
  | 6 => 57348
  | _ => 57467

/-- The bottom line of a slot in a lower branch, as a natural number. A lower branch has no
slot `6`; the value for `6` is used by no cell. -/
def slotBotN : Nat → Nat
  | 0 => 2126
  | 1 => 20513
  | 2 => 29693
  | 3 => 29747
  | 4 => 38927
  | 5 => 57314
  | 6 => 59474
  | _ => 29

theorem slot_data : ∀ q, q < 8 →
    (slotOffN q : Int) = slotOff q ∧ (slotWidthN q : Int) = slotWidth q ∧
      (slotTopN q : Int) = slotTop q ∧ (slotBotN q : Int) = slotBot q ∧
      slotTopN q ≤ 57467 ∧ slotBotN q ≤ 59474 := by
  decide

/-! ## The counts -/

/-- The column `27 (10 m + 12)` of the left end of stored bit `0` before any signal, where `m`
is the number of the discard. -/
def X0 (P : Plan) : Nat := 27 * (10 * P.length + 2)

/-- The number of signals of a plan. -/
def NS (P : Plan) : Nat := nsig P P.length

/-- The first row of the main part of a valid plan. -/
def topN : Nat := 218 * 2126 + 2072

/-- The row below the last row of the main part of a valid plan. -/
def botN (P : Plan) : Nat :=
  (170 * (6 * (P.length - 1) + 1) + 339) * 2126 + 57402 * Lb P P.length + 2072

section counts

variable (P : Plan) (x y : Nat)

/-- The right end of the main part lies beyond `x`, for the step of the record `r` and `k`
signals that have left. -/
def hitR (r : SR) (k : Nat) : Nat := ind (x + 27 * k + 2127 ≤ X0 P + 15562 * (r.rb + r.cre))

/-- The witnesses for the number of signals that have left, at the right end. -/
def cntR (r : SR) : Nat :=
  hitR P x r (NS P) + sigSum (fun j s => ind (y + 1 ≤ s.emExit) * hitR P x r j) 0 (signals P)

/-- The witnesses at the right end for the step of the record `r`. -/
def stepR (r : SR) : Nat := ind (r.uN ≤ y) * cntR P x y r

/-- The witnesses at the right end. -/
def sumR : Nat := ((List.range P.length).map (fun i => stepR P x y (recAt P i))).sum

/-- The left end of the main part lies at most at `x`, for the step of the record `r` and `k`
signals that have entered, times the witnesses at the right end. -/
def hitL (r : SR) (k : Nat) : Nat := ind (X0 P + 15562 * r.lb ≤ x + 27 * k) * sumR P x y

/-- The witnesses for the number of signals that have entered, at the left end. -/
def cntL (r : SR) : Nat :=
  hitL P x y r 0 + sigSum (fun j s => ind (s.emEntry ≤ y) * hitL P x y r (j + 1)) 0 (signals P)

/-- The witnesses at the left end for the step of the record `r`. -/
def stepL (r : SR) : Nat := ind (y + 1 ≤ r.vN) * cntL P x y r

/-- The witnesses of the main part. -/
def mainCnt : Nat :=
  ind (topN ≤ y) * (ind (y + 1 ≤ botN P) *
    ((List.range P.length).map (fun i => stepL P x y (recAt P i))).sum)

/-- The conditions for the cell in the slot `q` of the new stored bit `e` of an upper branch. -/
def condsU (r : SR) (e q : Nat) : List (Nat × Nat) :=
  (if q = 6 then [(e + 2, r.cre)] else []) ++
    [(X0 P + 15562 * (r.rb + e) + slotOffN q, x + 27 * (r.ns + r.ng)),
     (x + 27 * (r.ns + r.ng) + 1, X0 P + 15562 * (r.rb + e) + slotOffN q + slotWidthN q),
     ((r.base + 20) * 2126 + 57402 * (r.rb + e) + slotTopN q, y),
     (y + 1, r.uN)]

/-- The conditions for the cell in the slot `q` of the removed stored bit `e` of a lower
branch. A lower branch has no slot `6`: for `q = 6` the list begins with a comparison that
fails. -/
def condsD (r : SR) (e q : Nat) : List (Nat × Nat) :=
  (if q = 6 then [(1, 0)] else []) ++
    [(X0 P + 15562 * (r.lb + e) + slotOffN q, x + 27 * (r.ns + r.ng + r.nss)),
     (x + 27 * (r.ns + r.ng + r.nss) + 1,
       X0 P + 15562 * (r.lb + e) + slotOffN q + slotWidthN q),
     (r.vN, y),
     (y + 1, (r.base + 423) * 2126 + 57402 * (r.lb + e) + slotBotN q)]

/-- The witnesses of the upper branch of the step of a record. -/
def upStep (r : SR) : Nat :=
  ((List.range r.cre).map (fun e =>
    ((List.range 8).map (fun q => ind (AllLe (condsU P x y r e q)))).sum)).sum

/-- The witnesses of the lower branch of the step of a record. -/
def lowStep (r : SR) : Nat :=
  ((List.range r.rem).map (fun e =>
    ((List.range 8).map (fun q => ind (AllLe (condsD P x y r e q)))).sum)).sum

/-- The witnesses of the upper branches. -/
def upCnt : Nat := ((List.range P.length).map (fun i => upStep P x y (recAt P i))).sum

/-- The witnesses of the lower branches. -/
def lowCnt : Nat := ((List.range P.length).map (fun i => lowStep P x y (recAt P i))).sum

/-- The witnesses of the region. -/
def regCnt : Nat := mainCnt P x y + (upCnt P x y + lowCnt P x y)

end counts

/-! ## The counts describe the region -/

theorem sumR_pos (P : Plan) (x y : Nat) :
    0 < sumR P x y ↔ ∃ i, i < P.length ∧ joinLine P i ≤ (y : Int) ∧ ∃ k : Nat,
        (k = (signals P).length ∨
          ∃ j, ∃ hj : j < (signals P).length, k = j ∧ (y : Int) < (signals P)[j].exit) ∧
        (x : Int) + 27 * (k : Int) + 2126 <
          27 * (10 * (P.length : Int) + 2) + 15562 * (Rb P (i + 1) : Int) := by
  unfold sumR
  rw [sum_range_pos]
  apply exists_congr
  intro i
  constructor
  · rintro ⟨hi, h⟩
    unfold stepR at h
    rw [mul_pos_iff', ind_pos] at h
    obtain ⟨hu, h⟩ := h
    have hu' := uN_eq hi
    have hRb : Rb P (i + 1) = (recAt P i).rb + (recAt P i).cre := by
      rw [recAt_rb, recAt_cre hi, Rb_succ]
    refine ⟨hi, by omega, ?_⟩
    unfold cntR at h
    rcases Nat.eq_zero_or_pos (hitR P x (recAt P i) (NS P)) with h0 | h0 <;>
      try change 0 < _ at h0
    · rw [h0, Nat.zero_add, sigSum_pos] at h
      obtain ⟨j, hj, hg⟩ := h
      rw [Nat.zero_add, mul_pos_iff', ind_pos] at hg
      unfold hitR at hg
      rw [ind_pos] at hg
      have he := exitN_eq (List.getElem_mem hj)
      refine ⟨j, Or.inr ⟨j, hj, rfl, by omega⟩, ?_⟩
      unfold X0 at hg
      omega
    · unfold hitR at h0
      rw [ind_pos] at h0
      refine ⟨NS P, Or.inl rfl, ?_⟩
      unfold X0 at h0
      omega
  · rintro ⟨hi, hj, k, hk, hx⟩
    have hu' := uN_eq hi
    have hRb : Rb P (i + 1) = (recAt P i).rb + (recAt P i).cre := by
      rw [recAt_rb, recAt_cre hi, Rb_succ]
    refine ⟨hi, ?_⟩
    unfold stepR cntR
    rw [mul_pos_iff', ind_pos]
    refine ⟨by omega, ?_⟩
    rcases hk with rfl | ⟨j, hjl, rfl, he⟩
    · have : 0 < hitR P x (recAt P i) (NS P) := by
        unfold hitR X0
        rw [ind_pos]
        unfold NS
        rw [← signals_length]
        omega
      omega
    · have : 0 < sigSum (fun j s => ind (y + 1 ≤ s.emExit) * hitR P x (recAt P i) j) 0
          (signals P) := by
        rw [sigSum_pos]
        have he' := exitN_eq (List.getElem_mem hjl)
        refine ⟨k, hjl, ?_⟩
        rw [Nat.zero_add, mul_pos_iff', ind_pos]
        unfold hitR X0
        rw [ind_pos]
        omega
      omega

theorem mainCnt_pos (P : Plan) (hP : Valid P) (x y : Nat) :
    0 < mainCnt P x y ↔ mainPart P ((x : Int), (y : Int)) := by
  have hlen := hP.two
  have hj0 : joinLine P 0 = (topN : Int) := by
    unfold joinLine topN
    rw [hP.base_zero]
    simp
  have hsm : splitLine P (P.length - 1) = (botN P : Int) := by
    unfold splitLine botN base
    rw [hP.tagAt_last, Nat.sub_add_cancel (by omega)]
    omega
  unfold mainCnt mainPart
  simp only
  rw [mul_pos_iff', mul_pos_iff', ind_pos, ind_pos, sum_range_pos]
  constructor
  · rintro ⟨h1, h2, i, hi, h3⟩
    unfold stepL at h3
    rw [mul_pos_iff', ind_pos] at h3
    obtain ⟨h3, h4⟩ := h3
    have hv := vN_eq hi
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [left_iff P x y (by omega) (by omega)]
      refine ⟨i, hi, by omega, ?_⟩
      unfold cntL at h4
      rcases Nat.eq_zero_or_pos (hitL P x y (recAt P i) 0) with h0 | h0 <;>
        try change 0 < _ at h0
      · rw [h0, Nat.zero_add, sigSum_pos] at h4
        obtain ⟨j, hj, hg⟩ := h4
        rw [Nat.zero_add, mul_pos_iff', ind_pos] at hg
        unfold hitL at hg
        rw [mul_pos_iff', ind_pos] at hg
        have he := entryN_eq (List.getElem_mem hj)
        refine ⟨j + 1, Or.inr ⟨j, hj, rfl, by omega⟩, ?_⟩
        unfold X0 at hg
        rw [recAt_lb] at hg
        omega
      · unfold hitL at h0
        rw [mul_pos_iff', ind_pos] at h0
        refine ⟨0, Or.inl rfl, ?_⟩
        unfold X0 at h0
        rw [recAt_lb] at h0
        omega
    · have hR : 0 < sumR P x y := by
        unfold cntL at h4
        rcases Nat.eq_zero_or_pos (hitL P x y (recAt P i) 0) with h0 | h0 <;>
          try change 0 < _ at h0 <;>
        try change 0 < _ at h0
        · rw [h0, Nat.zero_add, sigSum_pos] at h4
          obtain ⟨j, hj, hg⟩ := h4
          rw [Nat.zero_add, mul_pos_iff'] at hg
          unfold hitL at hg
          rw [mul_pos_iff'] at hg
          exact hg.2.2
        · unfold hitL at h0
          rw [mul_pos_iff'] at h0
          exact h0.2
      rw [sumR_pos] at hR
      rw [right_iff P x y (by omega) (by omega)]
      exact hR
  · rintro ⟨h1, h2, h3, h4⟩
    rw [left_iff P x y h2 (by omega)] at h3
    rw [right_iff P x y h1 (by omega)] at h4
    obtain ⟨i, hi, hyi, k, hk, hx⟩ := h3
    have hR : 0 < sumR P x y := (sumR_pos P x y).mpr h4
    have hv := vN_eq hi
    refine ⟨by omega, by omega, i, hi, ?_⟩
    unfold stepL
    rw [mul_pos_iff', ind_pos]
    refine ⟨by omega, ?_⟩
    unfold cntL
    rcases hk with rfl | ⟨j, hj, rfl, he⟩
    · have : 0 < hitL P x y (recAt P i) 0 := by
        unfold hitL X0
        rw [mul_pos_iff', ind_pos, recAt_lb]
        exact ⟨by omega, hR⟩
      omega
    · have : 0 < sigSum (fun j s => ind (s.emEntry ≤ y) * hitL P x y (recAt P i) (j + 1)) 0
          (signals P) := by
        rw [sigSum_pos]
        have he' := entryN_eq (List.getElem_mem hj)
        refine ⟨j, hj, ?_⟩
        rw [Nat.zero_add, mul_pos_iff', ind_pos]
        unfold hitL X0
        rw [mul_pos_iff', ind_pos, recAt_lb]
        exact ⟨by omega, by omega, hR⟩
      omega

end Tiling.Sq3.Emit
