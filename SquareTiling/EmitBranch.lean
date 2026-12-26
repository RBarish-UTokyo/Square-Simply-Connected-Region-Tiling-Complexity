module

public import SquareTiling.EmitSpec
import Lean.Elab.Tactic.Omega

/-!
# The branches of the region as sums of witnesses, and bounds for the region

The witnesses of the upper and the lower branches are the steps, the stored bits that a step
creates or removes, and the slots of a stored bit (`upCnt_pos`, `lowCnt_pos`); a lower branch
has no slot `6`. Together with the main part this describes the whole region (`regCnt_pos`).

Every cell of the region has positive coordinates, its column is less than `XB P` and its row
is less than `YB P` (`region_bounds`).
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling

/-! ## Lists of comparisons -/

theorem allLe_nil : AllLe [] := by unfold AllLe; rfl

theorem allLe_cons (p : Nat × Nat) (l : List (Nat × Nat)) :
    AllLe (p :: l) ↔ p.1 ≤ p.2 ∧ AllLe l := by
  unfold AllLe
  simp [List.all_cons]

theorem allLe_append (l l' : List (Nat × Nat)) : AllLe (l ++ l') ↔ AllLe l ∧ AllLe l' := by
  unfold AllLe
  simp [List.all_append]

theorem allLe_six (l : List (Nat × Nat)) (q a b : Nat) :
    AllLe ((if q = 6 then [(a, b)] else []) ++ l) ↔ (q = 6 → a ≤ b) ∧ AllLe l := by
  rw [allLe_append]
  by_cases hq : q = 6
  · simp only [hq, ↓reduceIte, allLe_cons, allLe_nil, and_true, forall_const]
  · simp only [hq, ↓reduceIte, allLe_nil, false_implies, true_and]

theorem allLe_four (a b c d : Nat × Nat) :
    AllLe [a, b, c, d] ↔ a.1 ≤ a.2 ∧ b.1 ≤ b.2 ∧ c.1 ≤ c.2 ∧ d.1 ≤ d.2 := by
  simp only [allLe_cons, allLe_nil, and_true]

/-! ## The branches -/

theorem slot_sum : ∀ q, q < 8 → slotOffN q + slotWidthN q ≤ 15562 := by decide

theorem upCnt_pos (P : Plan) (x y : Nat) :
    0 < upCnt P x y ↔ upperBranch P ((x : Int), (y : Int)) := by
  unfold upCnt upperBranch
  rw [sum_range_pos]
  constructor
  · rintro ⟨i, hi, h⟩
    unfold upStep at h
    rw [sum_range_pos] at h
    obtain ⟨e, he, h⟩ := h
    rw [sum_range_pos] at h
    obtain ⟨q, hq, h⟩ := h
    unfold condsU at h
    rw [ind_pos, allLe_six, allLe_four] at h
    obtain ⟨h6, h1, h2, h3, h4⟩ := h
    simp only at h1 h2 h3 h4
    obtain ⟨d1, d2, d3, _, _, _⟩ := slot_data q hq
    have hm := nMinus_eq P i hi
    have hu := uN_eq hi
    rw [recAt_cre hi] at he h6
    rw [recAt_rb, recAt_ns, recAt_ng hi] at h1 h2
    rw [recAt_base hi, recAt_rb] at h3
    unfold X0 at h1 h2
    refine ⟨i, e, q, hi, he, hq, fun h => by have := h6 h; omega, ?_, ?_, ?_, ?_⟩
    · unfold xi; simp only; omega
    · unfold xi; simp only; omega
    · unfold upperTop; simp only; omega
    · simp only; omega
  · rintro ⟨i, e, q, hi, he, hq, h6, h1, h2, h3, h4⟩
    refine ⟨i, hi, ?_⟩
    unfold upStep
    rw [sum_range_pos]
    refine ⟨e, by rw [recAt_cre hi]; exact he, ?_⟩
    rw [sum_range_pos]
    refine ⟨q, hq, ?_⟩
    unfold condsU
    rw [ind_pos, allLe_six, allLe_four]
    obtain ⟨d1, d2, d3, _, _, _⟩ := slot_data q hq
    have hm := nMinus_eq P i hi
    have hu := uN_eq hi
    simp only at h1 h2 h3 h4
    unfold xi at h1 h2
    unfold upperTop at h3
    rw [recAt_cre hi, recAt_rb, recAt_ns, recAt_ng hi, recAt_base hi]
    unfold X0
    refine ⟨fun h => by have := h6 h; omega, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega

theorem lowCnt_pos (P : Plan) (x y : Nat) :
    0 < lowCnt P x y ↔ lowerBranch P ((x : Int), (y : Int)) := by
  unfold lowCnt lowerBranch
  rw [sum_range_pos]
  constructor
  · rintro ⟨i, hi, h⟩
    unfold lowStep at h
    rw [sum_range_pos] at h
    obtain ⟨e, he, h⟩ := h
    rw [sum_range_pos] at h
    obtain ⟨q, hq, h⟩ := h
    unfold condsD at h
    rw [ind_pos, allLe_six, allLe_four] at h
    obtain ⟨h6, h1, h2, h3, h4⟩ := h
    simp only at h1 h2 h3 h4
    obtain ⟨d1, d2, _, d4, _, _⟩ := slot_data q hq
    have hp := nPlus_eq P i hi
    have hs := nsig_succ P i
    have hv := vN_eq hi
    rw [recAt_rem hi] at he
    rw [recAt_lb, recAt_ns, recAt_ng hi, recAt_nss hi] at h1 h2
    rw [recAt_base hi, recAt_lb] at h4
    unfold X0 at h1 h2
    refine ⟨i, e, q, hi, he, hq, fun h => by have := h6 h; omega, ?_, ?_, ?_, ?_⟩
    · unfold xi; simp only; omega
    · unfold xi; simp only; omega
    · simp only; omega
    · unfold lowerBot; simp only; omega
  · rintro ⟨i, e, q, hi, he, hq, h6, h1, h2, h3, h4⟩
    refine ⟨i, hi, ?_⟩
    unfold lowStep
    rw [sum_range_pos]
    refine ⟨e, by rw [recAt_rem hi]; exact he, ?_⟩
    rw [sum_range_pos]
    refine ⟨q, hq, ?_⟩
    unfold condsD
    rw [ind_pos, allLe_six, allLe_four]
    obtain ⟨d1, d2, _, d4, _, _⟩ := slot_data q hq
    have hp := nPlus_eq P i hi
    have hs := nsig_succ P i
    have hv := vN_eq hi
    simp only at h1 h2 h3 h4
    unfold xi at h1 h2
    unfold lowerBot at h4
    rw [recAt_lb, recAt_ns, recAt_ng hi, recAt_nss hi, recAt_base hi]
    unfold X0
    refine ⟨fun h => absurd h h6, ?_, ?_, ?_, ?_⟩ <;> simp only <;> omega

/-- **The witnesses describe the region.** A cell with natural coordinates belongs to the
region of a valid plan exactly if it has a witness. -/
theorem regCnt_pos (P : Plan) (hP : Valid P) (x y : Nat) :
    0 < regCnt P x y ↔ region P ((x : Int), (y : Int)) := by
  unfold regCnt region
  rw [← mainCnt_pos P hP, ← upCnt_pos, ← lowCnt_pos]
  omega

/-! ## Bounds -/

/-- A bound for the columns of the cells of the region. -/
def XB (P : Plan) : Nat := X0 P + 15562 * (Lb P P.length + Rb P P.length) + 15562

/-- A bound for the rows of the cells of the region. -/
def YB (P : Plan) : Nat :=
  (170 * (6 * P.length + 1) + 425) * 2126 + 57402 * (Lb P P.length + Rb P P.length)

theorem base_le (P : Plan) (i : Nat) : base P i ≤ 170 * (6 * i + 1) := by
  have := tagAt_le P i
  unfold base
  omega

theorem nMinus_le (P : Plan) (i : Nat) (hi : i < P.length) : nMinus P i ≤ 9 * P.length := by
  rw [nMinus_eq P i hi]
  have h1 := nsig_succ P i
  have h2 := nsig_mono P (show i + 1 ≤ P.length by omega)
  have h3 := nsig_le P P.length
  omega

theorem nPlus_le (P : Plan) (i : Nat) (hi : i < P.length) : nPlus P i ≤ 9 * P.length := by
  rw [nPlus_eq P i hi]
  have h2 := nsig_mono P (show i + 1 ≤ P.length by omega)
  have h3 := nsig_le P P.length
  omega

/-- **The cells of the region** have positive coordinates, columns less than `XB P` and rows
less than `YB P`. -/
theorem region_bounds (P : Plan) (hlen : 1 ≤ P.length) (c : Cell) (h : region P c) :
    1 ≤ c.1 ∧ 1 ≤ c.2 ∧ c.1 < XB P ∧ c.2 < YB P := by
  have hNS : (signals P).length ≤ 9 * P.length := by
    rw [signals_length]; exact nsig_le P P.length
  have hLR : Lb P P.length + Rb P P.length = Lb P P.length + Rb P P.length := rfl
  unfold XB YB X0
  rcases h with h | h | h
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hnI : nIn P c.2 ≤ (signals P).length := List.countP_le_length
    have hnO : nOut P c.2 ≤ (signals P).length := List.countP_le_length
    have hR : Rrow P c.2 ≤ Rb P P.length := by
      unfold Rrow
      apply Rb_mono
      have := List.countP_le_length (p := fun i => decide (joinLine P i ≤ c.2))
        (l := List.range P.length)
      rwa [List.length_range] at this
    have hb := base_le P (P.length - 1)
    have hL := Lb_mono P (show P.length - 1 + 1 ≤ P.length by omega)
    unfold joinLine at h1
    unfold splitLine at h2
    unfold xi at h3 h4
    refine ⟨by omega, by omega, by omega, ?_⟩
    have : (base P (P.length - 1) : Int) ≤ 170 * (6 * P.length + 1) := by omega
    omega
  · obtain ⟨i, e, q, hi, he, hq, _, h1, h2, h3, h4⟩ := h
    have hm := nMinus_le P i hi
    have hs := slot_sum q hq
    obtain ⟨d1, d2, d3, _, d5, _⟩ := slot_data q hq
    have hR1 : Rb P i + e + 1 ≤ Rb P P.length := by
      have := Rb_mono P (show i + 1 ≤ P.length by omega)
      rw [Rb_succ] at this
      omega
    have hR2 := Rb_mono P (show i ≤ P.length by omega)
    have hb := base_le P i
    unfold xi at h1 h2
    unfold upperTop at h3
    unfold joinLine at h4
    refine ⟨by omega, by omega, by omega, ?_⟩
    have : (base P i : Int) ≤ 170 * (6 * P.length + 1) := by omega
    omega
  · obtain ⟨i, e, q, hi, he, hq, _, h1, h2, h3, h4⟩ := h
    have hm := nPlus_le P i hi
    have hs := slot_sum q hq
    obtain ⟨d1, d2, _, d4, _, d6⟩ := slot_data q hq
    have hL1 : Lb P i + e + 1 ≤ Lb P P.length := by
      have := Lb_mono P (show i + 1 ≤ P.length by omega)
      rw [Lb_succ] at this
      omega
    have hb := base_le P i
    unfold xi at h1 h2
    unfold splitLine at h3
    unfold lowerBot at h4
    refine ⟨by omega, by omega, by omega, ?_⟩
    have : (base P i : Int) ≤ 170 * (6 * P.length + 1) := by omega
    omega

end Tiling.Sq3.Emit
