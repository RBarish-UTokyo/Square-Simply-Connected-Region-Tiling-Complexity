module

public import SquareTiling.EmitRegion
public import SquareTiling.Classes
public import Tiling.Wang.BoardEmit
import Lean.Elab.Tactic.Omega

/-!
# Emitting the word of the region of an occurrence table

The emitter `regionG P` reads the occurrence table that the first stage writes for the formula
emitter `P` and goes through all codes below a bound. For the code `q` it writes a group of
clauses with one hit clause for every witness that the cell with the code `q` belongs to the
region of the plan of the table, and a clause that ends the group, and then an empty group for
the odd position of the word. The transducer `orT` turns every group into one bit. The result
is the word of the region (`regionWord_cells`): the bound exceeds the codes of all cells of the
region, and a cell of the region has positive coordinates.
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-! ## Bounds as expressions -/

section bounds

variable {k : Nat}

/-- A bound for both coordinates of the cells of the region, as an expression. -/
def BX (p : TP k) : NumExpr k :=
  .add (.add (.add (X0X p) (.mul (.const 15562) (.add p.lbX p.rbX))) (.const 15562))
    (.add (.mul (.add (.mul (.const 170) (.add (.mul (.const 6) p.lenX) (.const 1)))
      (.const 425)) (.const 2126)) (.mul (.const 57402) (.add p.lbX p.rbX)))

/-- A bound for the codes of the cells of the region, as an expression. -/
def boundX (p : TP k) : NumExpr k := .add (pairX (BX p) (BX p)) (.const 1)

theorem BX_eval (p : TP k) (w : List Bool) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    (BX p).eval env = XB (p.plan w env) + YB (p.plan w env) := by
  obtain ⟨h1, h2, h3, _⟩ := p.totals w env hW
  unfold BX XB YB
  simp only [NumExpr.eval, X0X_eval p w env hW, h1, h2, h3]

end bounds

/-! ## The cells with a code -/

section cells

variable {k : Nat}

/-- The carrying map into two loops. -/
def lift2 : NumExpr k → NumExpr (k + 2) := fun e => e.lift.lift

/-- Write the witnesses of the cell with the code `q`, going through all cells with coordinates
below `B`. -/
def cellE (p : TP k) (q B : NumExpr k) : ClauseProgram k :=
  .forDown B (.forDown B.lift
    (.ifLe (pairX (.var 1) (.var 0)) (lift2 q)
      (.ifLe (lift2 q) (pairX (.var 1) (.var 0)) (regE (p.map lift2) (.var 1) (.var 0)) .skip)
      .skip))

/-- The number of witnesses of the cell with the code `q` among the cells with coordinates
below `B`. -/
def codeCnt (P : Plan) (B q : Nat) : Nat :=
  ((List.range B).map (fun x => ((List.range B).map (fun y =>
    ind (pair x y ≤ q) * (ind (q ≤ pair x y) * regCnt P x y))).sum)).sum

theorem cellE_emit (p : TP k) (q B : NumExpr k) (w : List Bool) (env : Env k)
    (hW : 1 ≤ p.W.eval env) :
    (cellE p q B).emit w env =
      List.replicate (codeCnt (p.plan w env) (B.eval env) (q.eval env)) hitC := by
  unfold cellE codeCnt
  apply emit_forDown_rep
  intro x _
  have hB : B.lift.eval (extend x env) = B.eval env := NumExpr.eval_lift _ _ _
  rw [← hB]
  apply emit_forDown_rep
  intro y _
  have hl : Faithful (lift2 : NumExpr k → NumExpr (k + 2)) env (extend y (extend x env)) :=
    ((faithful_id env).lift x).lift y
  rw [emit_ifLe_rep _ _ _ w _ _ (emit_ifLe_rep _ _ _ w _ _
    (regE_emit (p.map lift2) (.var 1) (.var 0) _ (by rw [p.W_faithful hl]; exact hW)))]
  rw [p.plan_faithful hl]
  simp only [pairX_eval, hl q]
  rfl

end cells

/-! ## The emitter of the word -/

/-- The parameters of the occurrence table that the first stage writes for the formula emitter
`P`, at depth three. -/
def tp3 (P : ClauseProgram 1) : TP 3 := ⟨.var 0, weE P, at1 (Ax P), at1 (Rx P)⟩

/-- **The emitter of the word of the region**, at depth three, where the variable `0` is the
number of clauses and the variable `1` the length of the original input. -/
def regionG (P : ClauseProgram 1) : ClauseProgram 3 :=
  .forDown (boundX (tp3 P))
    (.seq (.seq (cellE ((tp3 P).map NumExpr.lift) (revE (boundX (tp3 P)).lift (.var 0))
        (BX (tp3 P)).lift) endP) endP)

theorem groups_flatMap (gs : Nat → Nat) (n : Nat) :
    (List.range n).flatMap (fun q => (List.replicate (gs q) hitC ++ [endC]) ++ [endC]) =
      groupsCNF ((List.range n).flatMap (fun q => [gs q, 0])) := by
  unfold groupsCNF
  rw [List.flatMap_assoc]
  congr 1

theorem length_pairs (a b : Nat → Nat) (n : Nat) :
    ((List.range n).flatMap (fun i => [a i, b i])).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil]
    omega

theorem getElem_pairs (a b : Nat → Nat) : ∀ (n q : Nat),
    ((List.range n).flatMap (fun i => [a i, b i]))[2 * q]? =
      if q < n then some (a q) else none := by
  intro n
  induction n with
  | zero => intro q; simp
  | succ n ih =>
    intro q
    rw [List.range_succ, List.flatMap_append]
    have hlen := length_pairs a b n
    rcases Nat.lt_or_ge q n with h | h
    · rw [List.getElem?_append_left (by omega), ih, ite_eq_left h, ite_eq_left (by omega)]
    · rw [List.getElem?_append_right (by omega), hlen]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'
        simp
      · rw [ite_eq_right (by omega)]
        rw [List.getElem?_eq_none]
        simp only [List.length_cons, List.length_nil]
        omega

/-- The bits of the word of the region, before the transducer. -/
def regionGroups (P : Plan) (B bound : Nat) : List Nat :=
  (List.range bound).flatMap (fun q => [codeCnt P B q, 0])

theorem regionG_emit (P0 : ClauseProgram 1) (w : List Bool) (env : Env 3)
    (hW : 1 ≤ (tp3 P0).W.eval env) :
    (regionG P0).emit w env = groupsCNF (regionGroups ((tp3 P0).plan w env)
      ((BX (tp3 P0)).eval env) ((boundX (tp3 P0)).eval env)) := by
  unfold regionG regionGroups
  rw [ClauseProgram.emit_forDown, ← groups_flatMap, ← flatMap_range_reverse]
  apply flatMap_congr_mem
  intro i hi
  simp only [List.mem_reverse, List.mem_range] at hi
  have hl := (faithful_id env).lift i
  rw [ClauseProgram.emit_seq, ClauseProgram.emit_seq, cellE_emit _ _ _ w _
    (by rw [(tp3 P0).W_faithful hl]; exact hW), endP_emit, (tp3 P0).plan_faithful hl,
    revE_eval, NumExpr.eval_lift, NumExpr.eval_lift]
  rfl

/-- **The emitted word describes the region.** -/
theorem regionWord_cells (P0 : ClauseProgram 1) (w : List Bool) (env : Env 3)
    (hW : 1 ≤ (tp3 P0).W.eval env) (c : Cell) :
    wordCells (orT.run (encode ((regionG P0).emit w env))) c ↔ region ((tp3 P0).plan w env) c := by
  have hV : Valid ((tp3 P0).plan w env) := valid_plan _ (afitting_tableQ _ _ _)
  have hlen : 1 ≤ ((tp3 P0).plan w env).length := by have := hV.two; omega
  rw [regionG_emit P0 w env hW, orT_run, BX_eval _ w env hW]
  generalize hP : (tp3 P0).plan w env = P at hV hlen ⊢
  have hbound : (boundX (tp3 P0)).eval env = pair (XB P + YB P) (XB P + YB P) + 1 := by
    unfold boundX
    simp only [NumExpr.eval, pairX_eval, BX_eval _ w env hW, hP]
  rw [hbound]
  generalize hB : XB P + YB P = B
  unfold wordCells regionGroups
  rw [List.getElem?_map, getElem_pairs]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hq : pair c.1.toNat c.2.toNat < pair B B + 1
    · rw [ite_eq_left hq] at h3
      simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h3
      unfold codeCnt at h3
      rw [sum_range_pos] at h3
      obtain ⟨x, hx, h3⟩ := h3
      rw [sum_range_pos] at h3
      obtain ⟨y, hy, h3⟩ := h3
      rw [mul_pos_iff', mul_pos_iff', ind_pos, ind_pos] at h3
      obtain ⟨h4, h5, h6⟩ := h3
      obtain ⟨rfl, rfl⟩ := pair_inj (Nat.le_antisymm h4 h5)
      rw [regCnt_pos P hV] at h6
      have e1 : ((c.1.toNat : Nat) : Int) = c.1 := Int.toNat_of_nonneg (by omega)
      have e2 : ((c.2.toNat : Nat) : Int) = c.2 := Int.toNat_of_nonneg (by omega)
      rw [e1, e2] at h6
      exact h6
    · rw [ite_eq_right hq] at h3
      simp at h3
  · intro h
    obtain ⟨b1, b2, b3, b4⟩ := region_bounds P hlen c h
    refine ⟨b1, b2, ?_⟩
    have hx : c.1.toNat < B := by omega
    have hy : c.2.toNat < B := by omega
    have hq : pair c.1.toNat c.2.toNat < pair B B + 1 := by
      have := pair_mono (Nat.le_of_lt hx) (Nat.le_of_lt hy)
      omega
    rw [ite_eq_left hq]
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq]
    unfold codeCnt
    rw [sum_range_pos]
    refine ⟨c.1.toNat, hx, ?_⟩
    rw [sum_range_pos]
    refine ⟨c.2.toNat, hy, ?_⟩
    rw [mul_pos_iff', mul_pos_iff', ind_pos, regCnt_pos P hV]
    have e1 : ((c.1.toNat : Nat) : Int) = c.1 := Int.toNat_of_nonneg (by omega)
    have e2 : ((c.2.toNat : Nat) : Int) = c.2 := Int.toNat_of_nonneg (by omega)
    rw [e1, e2]
    exact ⟨Nat.le_refl _, Nat.le_refl _, h⟩

end Tiling.Sq3.Emit
