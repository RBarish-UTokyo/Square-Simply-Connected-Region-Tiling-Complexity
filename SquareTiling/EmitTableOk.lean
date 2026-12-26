module

public import SquareTiling.EmitTable
import Lean.Elab.Tactic.Omega

/-!
# The emitter of the plan of an occurrence table is correct

The emitter `tableE` runs a continuation on the records of all steps of the plan of the swept
program of the occurrence table that it reads from its input (`tableE_emit`), and the
expressions `lenE`, `lbE`, `rbE` and `nsE` give the number of steps of the plan, the numbers
of bits removed and created by all steps, and the number of signals (`tableE_totals`).
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit
open AStep

/-- A multiple of a state; the tag is kept. -/
def St.smul (n : Nat) (a : St) : St := ⟨n * a.i, a.ptag, n * a.lb, n * a.rb, n * a.ns⟩

theorem StE.ev_smul {k : Nat} (n : NumExpr k) (A : StE k) (pt : Nat) (env : Env k) :
    (StE.smul n A).ev pt env = St.smul (n.eval env) (A.ev pt env) := rfl

theorem StE.ev_cst {k : Nat} (a b c d pt : Nat) (env : Env k) :
    (StE.cst a b c d : StE k).ev pt env = ⟨a, pt, b, c, d⟩ := rfl

theorem faithful_lf1 {k : Nat} (env : Env k) (d : Nat) :
    Faithful (lf1 : NumExpr k → NumExpr (k + 1)) env (extend d env) :=
  (faithful_id env).lift d

theorem faithful_lf2 {k : Nat} (env : Env k) (d d' : Nat) :
    Faithful (lf2 : NumExpr k → NumExpr (k + 2)) env (extend d' (extend d env)) :=
  ((faithful_id env).lift d).lift d'

/-! ## The parts of the plan -/

section parts

variable {k : Nat} {C : Cont k} {w : List Bool} {env : Env k} {F : SR → Nat}
  (hC : ContOk C w env F)

include hC

theorem assignE_emits (W : NumExpr k) :
    Emits (assignE C W) w env F ((List.range (W.eval env)).flatMap (fun v => psweep v (ins 0)))
        (S1.ev 0 env) ∧
      stAfter ((List.range (W.eval env)).flatMap (fun v => psweep v (ins 0))) (S1.ev 0 env) =
        (S1.ev 0 env).add (assignOff (W.eval env)) := by
  have h := loop_emits W _ w env F (fun v => psweep v (ins 0))
    (fun v => (S1.ev 0 env).add (assignOff v)) (fun d hd => by
      have hs := sweepE_emits hC (faithful_lf1 env d) (S1.lift.add (assignOffE (.var 0))) (.var 0)
        (.const 0) (ins 0) (fun B pt => stepE C lf1 B pt ⟨.app, false⟩)
        (fun B pt => stepE_emit hC (faithful_lf1 env d) B pt _) rfl
        (by show 0 + 0 ≤ d; omega)
        (by simp only [S1, StE.lift, StE.add, StE.cst, assignOffE, NumExpr.eval, NumExpr.eval_lift,
              extend_zero]; omega)
      have hv : (NumExpr.var 0 : NumExpr (k + 1)).eval (extend d env) = d := rfl
      rw [hv] at hs
      have hA : (S1.lift.add (assignOffE (.var 0))).ev 0 (extend d env) =
          (S1.ev 0 env).add (assignOff d) := by
        rw [StE.ev_add, StE.ev_lift, assignOffE_ev]
        rfl
      rw [hA] at hs
      refine ⟨hs.1, ?_⟩
      rw [hs.2, assignOff_succ, St.add_assoc]
      rfl)
  have h0 : (S1.ev 0 env).add (assignOff 0) = S1.ev 0 env := by
    unfold assignOff St.add; ext <;> simp
  rw [h0] at h
  exact h

theorem clauseE_emits (M W A R : NumExpr k) (hW : 1 ≤ W.eval env) (j : Nat) (B : StE (k + 1))
    (hB : 1 ≤ B.i.eval (extend j env)) :
    Emits (clauseE C M W A R B) w (extend j env) F
        (clausePart (W.eval env) (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env) j))
        (B.ev 0 (extend j env)) ∧
      stAfter (clausePart (W.eval env)
          (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env) j))
          (B.ev 0 (extend j env)) =
        (B.ev 0 (extend j env)).add ((clauseFpE W).ev 0 env) := by
  have hl1 := faithful_lf1 env j
  have eW : W.lift.eval (extend j env) = W.eval env := NumExpr.eval_lift _ _ _
  -- the head
  obtain ⟨eh, nh⟩ := tsweepsE_emits hC hl1 W.lift (.const 0) (.const 0) (.const 0)
    (by show 0 ≤ W.lift.eval (extend j env); omega) _ rfl (tofA headQ) 0 B
    (by rw [tinst_tofA]; exact headQ_fits) hB
  have e0 : W.eval env + 0 = W.eval env := rfl
  have c0 : (NumExpr.const 0 : NumExpr (k + 1)).eval (extend j env) = 0 := rfl
  rw [tinst_tofA, eW, e0, c0, ashift_zero] at eh nh
  -- the blocks
  have hb := loop_emits W.lift (blockE C M W A R
      ((B.lift.add (headFpE W).lift.lift).add (StE.smul (.var 0) (blockFpE W).lift.lift)))
    w (extend j env) F
    (fun v => psweeps (W.eval env + 1)
      (blockQ v (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env) j v)))
    (fun v => ((B.ev 0 (extend j env)).add ((headFpE W).ev 0 env)).add
      (St.smul v ((blockFpE W).ev 0 env)))
    (fun d hd => by
      rw [eW] at hd
      have hl2 := faithful_lf2 env j d
      obtain ⟨e, n⟩ := tsweepsE_emits hC hl2 (.sub W.lift.lift (.const 1)) (.var 0)
        (posE A.lift.lift M.lift.lift R.lift.lift W.lift.lift (.var 1) (.var 0) 1)
        (posE A.lift.lift M.lift.lift R.lift.lift W.lift.lift (.var 1) (.var 0) 0)
        (by simp only [NumExpr.eval, NumExpr.eval_lift]; show d ≤ W.eval env - 1; omega)
        (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env) j d)
        (by simp only [posE_eval, NumExpr.eval_lift]; rfl) blockT 2
        ((B.lift.add (headFpE W).lift.lift).add (StE.smul (.var 0) (blockFpE W).lift.lift))
        (blockT_fits _)
        (by simp only [StE.add, StE.lift, StE.smul, NumExpr.eval, NumExpr.eval_lift]; omega)
      have ho : (NumExpr.sub W.lift.lift (.const 1) : NumExpr (k + 2)).eval
          (extend d (extend j env)) + 2 = W.eval env + 1 := by
        simp only [NumExpr.eval, NumExpr.eval_lift]; omega
      have hv : (NumExpr.var 0 : NumExpr (k + 2)).eval (extend d (extend j env)) = d := rfl
      have hfo : fpT ((NumExpr.sub W.lift.lift (.const 1) : NumExpr (k + 2)).eval
          (extend d (extend j env))) 2 blockT = (blockFpE W).ev 0 env := by
        unfold blockFpE
        rw [fpTE_ev]
        simp only [NumExpr.eval, NumExpr.eval_lift]
      have hst : ((B.lift.add (headFpE W).lift.lift).add
          (StE.smul (.var 0) (blockFpE W).lift.lift)).ev 0 (extend d (extend j env)) =
          ((B.ev 0 (extend j env)).add ((headFpE W).ev 0 env)).add
            (St.smul d ((blockFpE W).ev 0 env)) := by
        simp only [StE.ev_add, StE.ev_lift, StE.ev_smul]
        rfl
      rw [ho, hv, hst] at e n
      have hbq : blockQ d (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env) j d) =
          ashift d (tinst (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env) j d)
            blockT) := rfl
      rw [hbq]
      refine ⟨e, ?_⟩
      rw [n, hfo]
      unfold St.add St.smul
      ext <;> simp [Nat.add_mul] <;> omega)
  rw [eW] at hb
  -- the tail
  obtain ⟨et, nt⟩ := tsweepsE_emits hC hl1 W.lift W.lift (.const 0) (.const 0) (Nat.le_refl _)
    _ rfl (tofA tailQ) 1
    ((B.add (headFpE W).lift).add (StE.smul W.lift (blockFpE W).lift))
    (by rw [tinst_tofA]; exact tailQ_fits)
    (by simp only [StE.add, StE.lift, StE.smul, NumExpr.eval, NumExpr.eval_lift]; omega)
  rw [tinst_tofA, eW] at et nt
  have hst : ((B.add (headFpE W).lift).add (StE.smul W.lift (blockFpE W).lift)).ev 0
      (extend j env) = ((B.ev 0 (extend j env)).add ((headFpE W).ev 0 env)).add
        (St.smul (W.eval env) ((blockFpE W).ev 0 env)) := by
    simp only [StE.ev_add, StE.ev_lift, StE.ev_smul, eW]
  rw [hst] at et nt
  have hh : (headFpE W).ev 0 env = fpT (W.eval env) 0 (tofA headQ) := by
    unfold headFpE; rw [fpTE_ev]
  have htl : (tailFpE W).ev 0 env = fpT (W.eval env) 1 (tofA tailQ) := by
    unfold tailFpE; rw [fpTE_ev]
  -- the head is followed by the blocks
  have hb0 : ((B.ev 0 (extend j env)).add ((headFpE W).ev 0 env)).add
      (St.smul 0 ((blockFpE W).ev 0 env)) = stAfter (psweeps (W.eval env) headQ)
        (B.ev 0 (extend j env)) := by
    rw [nh, hh]
    unfold St.add St.smul
    ext <;> simp
  have e1 := hb.1.st hb0
  have n1 := hb.2
  rw [hb0] at n1
  have e2 := et.st n1.symm
  refine ⟨eh.seq (e1.seq e2), ?_⟩
  unfold clausePart
  rw [stAfter_append, stAfter_append, n1, nt]
  unfold clauseFpE
  rw [StE.ev_add, StE.ev_add, StE.ev_smul, htl]
  unfold St.add St.smul
  ext <;> simp <;> omega

theorem clausesE_emits (M W A R : NumExpr k) (hW : 1 ≤ W.eval env) :
    Emits (clausesE C M W A R) w env F ((List.range (M.eval env)).flatMap (fun j =>
        clausePart (W.eval env) (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env) j)))
        ((S2 W).ev 0 env) ∧
      stAfter ((List.range (M.eval env)).flatMap (fun j =>
          clausePart (W.eval env) (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env) j)))
          ((S2 W).ev 0 env) = (S3 M W).ev 0 env := by
  have h := loop_emits M _ w env F (fun j =>
      clausePart (W.eval env) (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env) j))
    (fun j => ((S2 W).ev 0 env).add (St.smul j ((clauseFpE W).ev 0 env))) (fun d _ => by
      have hB : ((S2 W).lift.add (StE.smul (.var 0) (clauseFpE W).lift)).ev 0 (extend d env) =
          ((S2 W).ev 0 env).add (St.smul d ((clauseFpE W).ev 0 env)) := by
        simp only [StE.ev_add, StE.ev_lift, StE.ev_smul]
        rfl
      obtain ⟨e, n⟩ := clauseE_emits hC M W A R hW d
        ((S2 W).lift.add (StE.smul (.var 0) (clauseFpE W).lift))
        (by simp only [S2, S1, StE.add, StE.lift, StE.smul, StE.cst, NumExpr.eval,
              NumExpr.eval_lift]; omega)
      rw [hB] at e n
      refine ⟨e, ?_⟩
      rw [n]
      unfold St.add St.smul
      ext <;> simp [Nat.add_mul] <;> omega)
  have h0 : ((S2 W).ev 0 env).add (St.smul 0 ((clauseFpE W).ev 0 env)) = (S2 W).ev 0 env := by
    unfold St.add St.smul; ext <;> simp
  rw [h0] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  unfold S3
  simp only [StE.ev_add, StE.ev_smul]

theorem releaseE_emits (M W : NumExpr k) :
    Emits (releaseE C M W) w env F ((List.range (W.eval env)).flatMap (fun v =>
        psweeps (W.eval env - v) releaseQ)) ((S3 M W).ev 0 env) ∧
      stAfter ((List.range (W.eval env)).flatMap (fun v => psweeps (W.eval env - v) releaseQ))
        ((S3 M W).ev 0 env) = (S4 M W).ev 0 env := by
  have h := loop_emits W _ w env F (fun v => psweeps (W.eval env - v) releaseQ)
    (fun v => ((S3 M W).ev 0 env).add (releaseOff (W.eval env) v)) (fun d hd => by
      have hl1 := faithful_lf1 env d
      obtain ⟨e, n⟩ := tsweepsE_emits hC hl1 (revE W.lift (.var 0)) (.const 0) (.const 0)
        (.const 0) (Nat.zero_le _) _ rfl (tofA releaseQ) 1
        ((S3 M W).lift.add (releaseOffE W.lift (.var 0)))
        (by rw [tinst_tofA]; exact releaseQ_fits)
        (by simp only [S3, S2, S1, StE.add, StE.lift, StE.smul, StE.cst, releaseOffE,
              NumExpr.eval, NumExpr.eval_lift]; omega)
      have ho : (revE W.lift (.var 0) : NumExpr (k + 1)).eval (extend d env) = W.eval env - 1 - d := by
        rw [revE_eval, NumExpr.eval_lift]; rfl
      have hB : ((S3 M W).lift.add (releaseOffE W.lift (.var 0))).ev 0 (extend d env) =
          ((S3 M W).ev 0 env).add (releaseOff (W.eval env) d) := by
        simp only [StE.ev_add, StE.ev_lift, releaseOffE_ev, NumExpr.eval_lift]
        rfl
      have c0 : (NumExpr.const 0 : NumExpr (k + 1)).eval (extend d env) = 0 := rfl
      rw [ho, hB, c0, tinst_tofA, ashift_zero, show W.eval env - 1 - d + 1 = W.eval env - d by
        omega] at e n
      refine ⟨e, ?_⟩
      rw [n, releaseOff_succ _ _ hd, St.add_assoc])
  have h0 : ((S3 M W).ev 0 env).add (releaseOff (W.eval env) 0) = (S3 M W).ev 0 env := by
    unfold St.add releaseOff; ext <;> simp
  rw [h0] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  unfold S4
  simp only [StE.ev_add, releaseOffE_ev]

/-- **The emitter of the plan of a table** runs the continuation on the records of the steps of
the plan. -/
theorem tableE_emits (M W A R : NumExpr k) (hW : 1 ≤ W.eval env) :
    Emits (tableE C M W A R) w env F (plan (tableQ (M.eval env) (W.eval env)
        (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env)))) st0 ∧
      stAfter (plan (tableQ (M.eval env) (W.eval env)
        (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env)))) st0 =
        ((S4 M W).ev 0 env).next ⟨.dis, true⟩ := by
  rw [plan_tableQ]
  have e0 := stepE_emits hC (faithful_id env) (StE.cst 0 0 0 0) 0 ⟨.app, false⟩
  have h0 : (StE.cst 0 0 0 0 : StE k).ev 0 env = st0 := rfl
  rw [h0] at e0
  have n0 : stAfter [⟨.app, false⟩] st0 = S1.ev 0 env := rfl
  obtain ⟨ea, na⟩ := assignE_emits hC W
  obtain ⟨ec, nc⟩ := clausesE_emits hC M W A R hW
  obtain ⟨er, nr⟩ := releaseE_emits hC M W
  have ed := stepE_emits hC (faithful_id env) (S4 M W) 0 ⟨.dis, true⟩
  have na' : stAfter ((List.range (W.eval env)).flatMap (fun v => psweep v (ins 0)))
      (stAfter [⟨.app, false⟩] st0) = (S2 W).ev 0 env := by
    rw [n0, na]
    unfold S2
    rw [StE.ev_add, assignOffE_ev]
  refine ⟨e0.seq ((ea.st n0.symm).seq ((ec.st na'.symm).seq
    ((er.st (by rw [na', nc])).seq (ed.st (by rw [na', nc, nr]))))), ?_⟩
  rw [stAfter_append, stAfter_append, stAfter_append, stAfter_append, na', nc, nr]
  rfl

end parts

/-! ## Totals -/

section totals

variable {k : Nat}

/-- The number of steps of the plan of a table, as an expression. -/
def lenE (M W : NumExpr k) : NumExpr k := .add (S4 M W).i (.const 1)

/-- The number of bits removed by all steps of the plan of a table, as an expression. -/
def lbE (M W : NumExpr k) : NumExpr k := .add (S4 M W).lb (.const 1)

/-- The number of bits created by all steps of the plan of a table, as an expression. -/
def rbE (M W : NumExpr k) : NumExpr k := (S4 M W).rb

/-- The number of signals of the plan of a table, as an expression. -/
def nsE (M W : NumExpr k) : NumExpr k := .add (S4 M W).ns (.const 7)

/-- The continuation that writes nothing. -/
def nullC : Cont k := fun _ _ _ => .skip

theorem nullC_ok (w : List Bool) (env : Env k) : ContOk (nullC : Cont k) w env (fun _ => 0) := by
  intro k' lf r env' _
  rfl

/-- **The totals of the plan of a table.** -/
theorem tableE_totals (M W A R : NumExpr k) (w : List Bool) (env : Env k) (hW : 1 ≤ W.eval env) :
    (lenE M W).eval env = (plan (tableQ (M.eval env) (W.eval env)
        (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env)))).length ∧
      (lbE M W).eval env = Lb (plan (tableQ (M.eval env) (W.eval env)
        (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env))))
          (plan (tableQ (M.eval env) (W.eval env)
            (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env)))).length ∧
      (rbE M W).eval env = Rb (plan (tableQ (M.eval env) (W.eval env)
        (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env))))
          (plan (tableQ (M.eval env) (W.eval env)
            (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env)))).length ∧
      (nsE M W).eval env = nsig (plan (tableQ (M.eval env) (W.eval env)
        (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env))))
          (plan (tableQ (M.eval env) (W.eval env)
            (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env)))).length := by
  have h := (tableE_emits (nullC_ok w env) M W A R hW).2
  rw [(recs_plan _).2] at h
  have hi : 1 ≤ ((S4 M W).ev 0 env).i := by
    simp only [StE.ev, S4, S3, S2, S1, StE.add, StE.smul, StE.cst, releaseOffE, NumExpr.eval]
    omega
  unfold St.next St.ng at h
  simp only [show ((S4 M W).ev 0 env).i ≠ 0 by omega, ↓reduceIte] at h
  unfold stAt at h
  simp only [St.mk.injEq] at h
  obtain ⟨h1, _, h3, h4, h5⟩ := h
  unfold lenE lbE rbE nsE
  simp only [NumExpr.eval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; rfl
  · rw [h3]; rfl
  · rw [h4]; simp [Kind.cre]; rfl
  · rw [h5]; simp [Kind.emNss]; rfl

/-- **The emitter of the plan of a table** writes `F r` hit clauses for the record `r` of every
step of the plan. -/
theorem tableE_emit {C : Cont k} {w : List Bool} {env : Env k} {F : SR → Nat}
    (hC : ContOk C w env F) (M W A R : NumExpr k) (hW : 1 ≤ W.eval env) :
    (tableE C M W A R).emit w env = List.replicate (((List.range (plan (tableQ (M.eval env)
        (W.eval env) (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env)))).length).map
      (fun i => F (recAt (plan (tableQ (M.eval env) (W.eval env)
        (bitsW w (A.eval env) (M.eval env) (R.eval env) (W.eval env)))) i))).sum) hitC := by
  have h := (tableE_emits hC M W A R hW).1
  unfold Emits at h
  rw [h, (recs_plan _).1, List.map_map]
  rfl

end totals

end Tiling.Sq3.Emit
