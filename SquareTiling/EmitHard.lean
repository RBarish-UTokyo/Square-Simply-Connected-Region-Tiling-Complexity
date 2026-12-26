module

public import SquareTiling.EmitWord
public import SquareTiling.InNP
import Lean.Elab.Tactic.Omega

/-!
# The reduction to the three squares

For a language in NP, the Cook–Levin theorem provides a formula emitter. Its occurrence table
is written by one machine, the groups of witnesses of the cells of the region of the swept
program of the table by a second one, and the transducer `orT` turns the groups into the word
of the region (`threeSquares_reduction`): the word describes the region of the plan of the
swept program of an occurrence table, and the input belongs to the language exactly if this
swept program is feasible.

The tiling problem for the three squares is then NP-hard and NP-complete provided that the
region of the plan of every fitting addressed program is a region, has a tiling by the three
squares if the swept program is feasible, and makes the swept program feasible if it has a
tiling (`threeSquares_np_hard_of`, `threeSquares_np_complete_of`). These three facts are the
hypotheses of the last section.
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-- The word of the region of the swept program of the occurrence table of the formula that
the emitter `P` writes for the input `x`. -/
def regionWord (P : ClauseProgram 1) (x : Complexity.Word) : Complexity.Word :=
  orT.run (encode ((stage2 P (regionG P)).emit (word1 P x) (fun _ => (word1 P x).length)))

/-- The word of the region is computed in polynomial time. -/
theorem regionWord_polyTime (P : ClauseProgram 1) : PolyTime (regionWord P) :=
  polyTime_comp
    (f := fun x => encode ((stage2 P (regionG P)).emit
      (encode ((stage1 P).emit x (fun _ => x.length)))
      (fun _ => (encode ((stage1 P).emit x (fun _ => x.length))).length)))
    (g := orT.run) orT.polyTime (polyTime_two_stages (stage1 P) (regionG P |> stage2 P))

end Tiling.Sq3.Emit

namespace Tiling.Sq3

open Tiling Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit
open Tiling.Sq3.Emit

/-- **The reduction to the three squares.** Every language in NP has a polynomial-time
function to words such that the image of every input describes the region of the plan of the
swept program of an occurrence table, and the input belongs to the language exactly if this
swept program is feasible. -/
theorem threeSquares_reduction (L : Language) (hL : InNP L) :
    ∃ f : Complexity.Word → Complexity.Word, PolyTime f ∧ ∀ x, ∃ (M W : Nat)
      (bits : Nat → Nat → Bool × Bool),
      (∀ c, wordCells (f x) c ↔ region (plan (tableQ M W bits)) c) ∧
      (L x ↔ Feasible (swept (tableQ M W bits))) := by
  obtain ⟨P, hP⟩ := CookLevinEmitter.inNP_emitter hL
  refine ⟨regionWord P, regionWord_polyTime P, fun x => ⟨(P.emit x (fun _ => x.length)).length,
    vW P x.length, bitsW (word1 P x) (vA P x.length) (P.emit x (fun _ => x.length)).length
      (vR P x.length) (vW P x.length), ?_, ?_⟩⟩
  · intro c
    unfold regionWord
    rw [stage2_emit P (regionG P) (word1 P x) (emit_length_le P x) (word1_length P x)]
    have hW : 1 ≤ (tp3 P).W.eval (extend (P.emit x (fun _ => x.length)).length
        (extend x.length (fun _ => (word1 P x).length))) := by
      show 1 ≤ (weE P).eval _
      rw [weE_eval]
      exact vW_pos P x.length
    rw [regionWord_cells P (word1 P x) _ hW c]
    unfold TP.plan tp3
    simp only [at1_eval, weE_eval]
    rfl
  · rw [feasible_swept_tableQ_iff, hP x, SAT_encode_iff]
    exact (sat_iff_bits _ _ (emit_var_lt P x) _ (bits_word1 P x)).symm

/-! ## Hardness from soundness, completeness and the region lemma -/

section hypotheses

variable
  (sound : ∀ (Q : List AStep), AFitting Q → ∀ placed,
    IsRectTiling threeSquares (region (plan Q)) placed → Feasible (swept Q))
  (complete : ∀ (Q : List AStep), AFitting Q → Feasible (swept Q) →
    ∃ placed, IsRectTiling threeSquares (region (plan Q)) placed)
  (isRegion : ∀ (Q : List AStep), AFitting Q → IsRegion (region (plan Q)))

include sound complete isRegion

/-- **The tiling problem for the three squares is NP-hard**, if the regions of the plans of
fitting addressed programs are regions that have a tiling exactly if the swept program is
feasible. -/
theorem threeSquares_np_hard_of : NPHard (RectTiling threeSquares) := by
  intro L hL
  obtain ⟨f, hf, h⟩ := threeSquares_reduction L hL
  refine ⟨f, hf, fun x => ?_⟩
  obtain ⟨M, W, bits, hc, hx⟩ := h x
  have hS : wordCells (f x) = region (plan (tableQ M W bits)) :=
    funext (fun c => propext (hc c))
  have hfit := afitting_tableQ M W bits
  unfold RectTiling
  rw [hS, hx]
  constructor
  · intro hF
    exact ⟨isRegion _ hfit, complete _ hfit hF⟩
  · rintro ⟨_, placed, ht⟩
    exact sound _ hfit placed ht

/-- **The tiling problem for the three squares is NP-complete**, under the same
hypotheses. -/
theorem threeSquares_np_complete_of : NPComplete (RectTiling threeSquares) :=
  ⟨threeSquares_inNP, threeSquares_np_hard_of sound complete isRegion⟩

end hypotheses

end Tiling.Sq3
