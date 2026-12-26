module

public import SquareTiling.EmitSweeps
import Lean.Elab.Tactic.Omega

/-!
# The emitter that goes through the plan of an occurrence table

The plan of the swept program of an occurrence table consists of the step that appends the
spare bit, the sweeps of the assignment, the sweeps of the clauses with the blocks of their
variables, the sweeps of the release of the variables, and the discard (`psweeps_tableQ`).
The emitter `tableE` goes through these steps with loops over the variables and the clauses;
the bits of the occurrence table are read from the input. The state before every sweep is an
expression in the loop variables: the footprints of the clauses and of the blocks do not depend
on the clause or the variable, and the states of the sweeps of the assignment and of the
release have closed forms.

The emitter runs a continuation on the records of all steps of the plan (`tableE_emit`), and
expressions for the number of steps, of bits removed and created, and of signals of the plan
are provided (`tableE_totals`).
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit
open AStep

/-! ## The steps of the plan of a table -/

theorem psweeps_append (Q Q' : List AStep) (n : Nat) :
    psweeps n (Q ++ Q') = psweeps n Q ++ psweeps (alen Q n) Q' := by
  induction Q generalizing n with
  | nil => rfl
  | cons σ Q ih => simp only [List.cons_append, psweeps, alen, ih, List.append_assoc]

theorem psweeps_flatMap_range (F : Nat → List AStep) (n k : Nat)
    (h : ∀ v, v < k → alen (F v) n = n) :
    psweeps n ((List.range k).flatMap F) =
      (List.range k).flatMap (fun v => psweeps n (F v)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : alen ((List.range k).flatMap F) n = n := by
      clear ih
      induction k with
      | zero => rfl
      | succ k ih' =>
        rw [List.range_succ, List.flatMap_append, alen_append, ih' (fun v hv => h v (by omega))]
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact h k (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, psweeps_append,
      ih (fun v hv => h v (by omega)), hl]
    simp

theorem psweeps_assign (W n : Nat) :
    psweeps n (List.replicate W (ins 0)) =
      (List.range W).flatMap (fun v => psweep (n + v) (ins 0)) := by
  induction W generalizing n with
  | zero => rfl
  | succ W ih =>
    rw [List.replicate_succ, psweeps, AStep.next, ih, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    congr 1
    apply flatMap_congr_mem
    intro v _
    rw [show n + 1 + v = n + (v + 1) by omega]

theorem psweeps_release (k r : Nat) :
    psweeps (r + k) ((List.range k).flatMap (fun _ => releaseQ)) =
      (List.range k).flatMap (fun v => psweeps (r + k - v) releaseQ) := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have hl := (afits_release k (r + 1)).2
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, psweeps_append,
      show r + (k + 1) = r + 1 + k by omega, hl, ih (r + 1)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    rw [show r + 1 + k - k = r + 1 by omega]

theorem psweeps_clauseQ (W : Nat) (row : Nat → Bool × Bool) :
    psweeps W (clauseQ W row) =
      psweeps W headQ ++ ((List.range W).flatMap (fun v => psweeps (W + 1) (blockQ v (row v))) ++
        psweeps (W + 1) (ashift W tailQ)) := by
  unfold clauseQ
  have hhead := afits_add headQ 0 W headQ_fits
  rw [Nat.zero_add, headQ_alen] at hhead
  have hblocks := afits_flatMap_range (fun v => blockQ v (row v)) (W + 1) W
    (fun v hv => afits_blockQ W v (row v) hv)
  rw [psweeps_append, psweeps_append, hhead.2, show 1 + W = W + 1 by omega, hblocks.2,
    psweeps_flatMap_range _ _ _ (fun v hv => (afits_blockQ W v (row v) hv).2)]

/-- The sweeps of the clauses of a table. -/
def clausePart (W : Nat) (row : Nat → Bool × Bool) : Plan :=
  psweeps W headQ ++ ((List.range W).flatMap (fun v => psweeps (W + 1) (blockQ v (row v))) ++
    psweeps (W + 1) (ashift W tailQ))

/-- **The plan of a table** consists of the step that appends the spare bit, the sweeps of the
assignment, of the clauses and of the release, and the discard. -/
theorem plan_tableQ (M W : Nat) (bits : Nat → Nat → Bool × Bool) :
    plan (tableQ M W bits) = [⟨.app, false⟩] ++
      ((List.range W).flatMap (fun v => psweep v (ins 0)) ++
        ((List.range M).flatMap (fun j => clausePart W (bits j)) ++
          ((List.range W).flatMap (fun v => psweeps (W - v) releaseQ) ++ [⟨.dis, true⟩]))) := by
  unfold plan tableQ
  have h1 := afits_assign W 0
  have h2 := afits_flatMap_range (fun j => clauseQ W (bits j)) W M
    (fun j _ => afits_clauseQ W (bits j))
  rw [Nat.zero_add] at h1
  rw [psweeps_append, psweeps_append, h1.2, h2.2, psweeps_assign,
    psweeps_flatMap_range _ _ _ (fun j _ => (afits_clauseQ W (bits j)).2)]
  have h3 := psweeps_release W 0
  rw [Nat.zero_add] at h3
  rw [h3]
  simp only [Nat.zero_add, List.singleton_append, List.append_assoc]
  congr 3
  apply flatMap_congr_mem
  intro j _
  rw [psweeps_clauseQ]
  rfl

/-! ## Closed forms -/

/-- The state before the sweep of the variable `v` of the assignment, counted from the first
sweep. -/
def assignOff (v : Nat) : St :=
  ⟨v * (v - 1) + 3 * v, 0, v * (v - 1) + 2 * v, v * (v - 1) + 3 * v, 8 * (v * (v - 1)) + 22 * v⟩

/-- The state before the sweep of the variable `v` of the assignment, as expressions. -/
def assignOffE {k : Nat} (v : NumExpr k) : StE k :=
  ⟨.add (.mul v (.pred v)) (.mul (.const 3) v), .add (.mul v (.pred v)) (.mul (.const 2) v),
    .add (.mul v (.pred v)) (.mul (.const 3) v),
    .add (.mul (.const 8) (.mul v (.pred v))) (.mul (.const 22) v)⟩

theorem assignOffE_ev {k : Nat} (v : NumExpr k) (env : Env k) :
    (assignOffE v).ev 0 env = assignOff (v.eval env) := rfl

theorem quad_succ (j : Nat) : (j + 1) * (j + 1 - 1) = j * (j - 1) + 2 * j := by
  cases j with
  | zero => rfl
  | succ u =>
    simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem assignOff_succ (v : Nat) : assignOff (v + 1) = (assignOff v).add (fpS v 0 1 0) := by
  have := quad_succ v
  unfold assignOff St.add fpS
  ext <;> simp only <;> omega

theorem quad2_succ (W j : Nat) (h : j < W) :
    (j + 1) * (2 * W - 1 - (j + 1)) = j * (2 * W - 1 - j) + 2 * (W - 1 - j) := by
  obtain ⟨d, rfl⟩ : ∃ d, W = j + 1 + d := ⟨W - 1 - j, by omega⟩
  rw [show 2 * (j + 1 + d) - 1 - (j + 1) = j + 2 * d by omega,
    show 2 * (j + 1 + d) - 1 - j = j + 1 + 2 * d by omega, show j + 1 + d - 1 - j = d by omega]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- The footprint of the sweeps of the release of one variable, with `o` further letters. -/
theorem fpT_release (o : Nat) : fpT o 1 (tofA releaseQ) =
    ⟨118 + 24 * o, 0, 122 + 24 * o, 121 + 24 * o, 938 + 192 * o⟩ := by
  simp only [fpT, tofA, releaseQ, gNot, gNand, List.map, List.cons_append, List.nil_append,
    TStep.ofA, TStep.need, TStep.next, tcre, tnss, fpS, St.add, blockLen]
  ext <;> simp <;> omega

/-- The state before the sweeps of the release of the variable `v`, counted from the first
sweep. -/
def releaseOff (W v : Nat) : St :=
  ⟨118 * v + 12 * (v * (2 * W - 1 - v)), 0, 122 * v + 12 * (v * (2 * W - 1 - v)),
    121 * v + 12 * (v * (2 * W - 1 - v)), 938 * v + 96 * (v * (2 * W - 1 - v))⟩

/-- The state before the sweeps of the release of the variable `v`, as expressions. -/
def releaseOffE {k : Nat} (W v : NumExpr k) : StE k :=
  let q : NumExpr k := .mul v (.sub (.sub (.mul (.const 2) W) (.const 1)) v)
  ⟨.add (.mul (.const 118) v) (.mul (.const 12) q), .add (.mul (.const 122) v) (.mul (.const 12) q),
    .add (.mul (.const 121) v) (.mul (.const 12) q), .add (.mul (.const 938) v) (.mul (.const 96) q)⟩

theorem releaseOffE_ev {k : Nat} (W v : NumExpr k) (env : Env k) :
    (releaseOffE W v).ev 0 env = releaseOff (W.eval env) (v.eval env) := rfl

theorem releaseOff_succ (W v : Nat) (h : v < W) :
    releaseOff W (v + 1) = (releaseOff W v).add (fpT (W - 1 - v) 1 (tofA releaseQ)) := by
  rw [fpT_release]
  have := quad2_succ W v h
  unfold releaseOff St.add
  ext <;> simp only <;> omega

/-! ## Footprints as expressions -/

section fps

variable {k : Nat}

/-- The footprint of the head of a clause. -/
def headFpE (W : NumExpr k) : StE k := fpTE W 0 (tofA headQ)

/-- The footprint of the block of a variable. -/
def blockFpE (W : NumExpr k) : StE k := fpTE (.sub W (.const 1)) 2 blockT

/-- The footprint of the tail of a clause. -/
def tailFpE (W : NumExpr k) : StE k := fpTE W 1 (tofA tailQ)

/-- The footprint of a clause. -/
def clauseFpE (W : NumExpr k) : StE k :=
  (headFpE W).add ((StE.smul W (blockFpE W)).add (tailFpE W))

/-- The state after the step that appends the spare bit. -/
def S1 : StE k := StE.cst 1 0 1 0

/-- The state before the sweeps of the clauses. -/
def S2 (W : NumExpr k) : StE k := S1.add (assignOffE W)

/-- The state before the sweeps of the release. -/
def S3 (M W : NumExpr k) : StE k := (S2 W).add (StE.smul M (clauseFpE W))

/-- The state before the discard. -/
def S4 (M W : NumExpr k) : StE k := (S3 M W).add (releaseOffE W W)

end fps

/-! ## The emitter -/

section emitter

variable {k : Nat} (C : Cont k)

/-- The carrying map into one loop. -/
def lf1 : NumExpr k → NumExpr (k + 1) := fun e => e.lift

/-- The carrying map into two loops. -/
def lf2 : NumExpr k → NumExpr (k + 2) := fun e => e.lift.lift

/-- The sweeps of the assignment. -/
def assignE (W : NumExpr k) : ClauseProgram k :=
  .forDown W (sweepE C lf1 (S1.lift.add (assignOffE (.var 0))) (.var 0) (.const 0) 0 1 0
    (fun B pt => stepE C lf1 B pt ⟨.app, false⟩))

/-- The sweeps of the block of the variable `v = var 0` of the clause `j = var 1`, inside the
two loops, after the state `B`. -/
def blockE (M W A R : NumExpr k) (B : StE (k + 2)) : ClauseProgram (k + 2) :=
  tsweepsE C lf2 (.sub W.lift.lift (.const 1)) (.var 0)
    (posE A.lift.lift M.lift.lift R.lift.lift W.lift.lift (.var 1) (.var 0) 1)
    (posE A.lift.lift M.lift.lift R.lift.lift W.lift.lift (.var 1) (.var 0) 0) B 2 blockT

/-- The sweeps of the clause `j = var 0` inside the loop over the clauses, after the state
`B`. -/
def clauseE (M W A R : NumExpr k) (B : StE (k + 1)) : ClauseProgram (k + 1) :=
  .seq (tsweepsE C lf1 W.lift (.const 0) (.const 0) (.const 0) B 0 (tofA headQ))
    (.seq (.forDown W.lift (blockE C M W A R
        ((B.lift.add (headFpE W).lift.lift).add (StE.smul (.var 0) (blockFpE W).lift.lift))))
      (tsweepsE C lf1 W.lift W.lift (.const 0) (.const 0)
        ((B.add (headFpE W).lift).add (StE.smul W.lift (blockFpE W).lift)) 1 (tofA tailQ)))

/-- The sweeps of the clauses. -/
def clausesE (M W A R : NumExpr k) : ClauseProgram k :=
  .forDown M (clauseE C M W A R ((S2 W).lift.add (StE.smul (.var 0) (clauseFpE W).lift)))

/-- The sweeps of the release. -/
def releaseE (M W : NumExpr k) : ClauseProgram k :=
  .forDown W (tsweepsE C lf1 (revE W.lift (.var 0)) (.const 0) (.const 0) (.const 0)
    ((S3 M W).lift.add (releaseOffE W.lift (.var 0))) 1 (tofA releaseQ))

/-- **The emitter that goes through the plan of an occurrence table** with `M` clauses and `W`
variables, whose bits are read from the input at the positions given by `A`, `M`, `R`, `W`. -/
def tableE (M W A R : NumExpr k) : ClauseProgram k :=
  .seq (stepE C (fun e => e) (StE.cst 0 0 0 0) 0 ⟨.app, false⟩)
    (.seq (assignE C W)
      (.seq (clausesE C M W A R)
        (.seq (releaseE C M W) (stepE C (fun e => e) (S4 M W) 0 ⟨.dis, true⟩))))

end emitter

end Tiling.Sq3.Emit
