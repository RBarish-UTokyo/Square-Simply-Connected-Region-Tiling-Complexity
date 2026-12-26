module

public import SquareTiling.EmitTableOk
import Lean.Elab.Tactic.Omega

/-!
# Emitters that go through the signals of the plan of a table

The signals of a step are determined by its record. The emitter `sigsE` runs a continuation
for signals on every signal of a step, with its number among all signals, and `walkSigs` does
so for all signals of the plan of an occurrence table: it writes `sigSum G 0 (signals P)` hit
clauses if the continuation writes `G j s` hit clauses for the signal `s` with the number `j`
(`walkSigs_emit`).
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-! ## Parameters of a table -/

/-- The parameters of an occurrence table read from the input: the number of clauses `M`, the
number of variables `W`, and the numbers `A`, `R` that give the positions of the bits. -/
structure TP (k : Nat) where
  M : NumExpr k
  W : NumExpr k
  A : NumExpr k
  R : NumExpr k

namespace TP

variable {k k' : Nat}

/-- The parameters carried to another depth. -/
def map (f : NumExpr k → NumExpr k') (p : TP k) : TP k' := ⟨f p.M, f p.W, f p.A, f p.R⟩

/-- The plan of the swept program of the occurrence table in the input `w`. -/
def plan (p : TP k) (w : List Bool) (env : Env k) : Plan :=
  Tiling.Sq3.plan (tableQ (p.M.eval env) (p.W.eval env)
    (bitsW w (p.A.eval env) (p.M.eval env) (p.R.eval env) (p.W.eval env)))

theorem plan_map (f : NumExpr k → NumExpr k') (p : TP k) (w : List Bool) (env : Env k)
    (env' : Env k') (hf : ∀ e, (f e).eval env' = e.eval env) :
    (p.map f).plan w env' = p.plan w env := by
  simp only [plan, map, hf]

/-- Run a continuation on the records of the steps of the plan. -/
def walk (p : TP k) (C : Cont k) : ClauseProgram k := tableE C p.M p.W p.A p.R

/-- The number of steps of the plan, as an expression. -/
def lenX (p : TP k) : NumExpr k := lenE p.M p.W

/-- The number of bits removed by all steps of the plan, as an expression. -/
def lbX (p : TP k) : NumExpr k := lbE p.M p.W

/-- The number of bits created by all steps of the plan, as an expression. -/
def rbX (p : TP k) : NumExpr k := rbE p.M p.W

/-- The number of signals of the plan, as an expression. -/
def nsX (p : TP k) : NumExpr k := nsE p.M p.W

theorem totals (p : TP k) (w : List Bool) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    p.lenX.eval env = (p.plan w env).length ∧
      p.lbX.eval env = Lb (p.plan w env) (p.plan w env).length ∧
      p.rbX.eval env = Rb (p.plan w env) (p.plan w env).length ∧
      p.nsX.eval env = nsig (p.plan w env) (p.plan w env).length :=
  tableE_totals p.M p.W p.A p.R w env hW

theorem walk_emit (p : TP k) {C : Cont k} {w : List Bool} {env : Env k} {F : SR → Nat}
    (hC : ContOk C w env F) (hW : 1 ≤ p.W.eval env) :
    (p.walk C).emit w env = List.replicate (((List.range (p.plan w env).length).map
      (fun i => F (recAt (p.plan w env) i))).sum) hitC :=
  tableE_emit hC p.M p.W p.A p.R hW

end TP

/-! ## Signals as expressions -/

/-- A signal with its number, as expressions. -/
structure SigE (k : Nat) where
  idx : NumExpr k
  level : NumExpr k
  allow : NumExpr k
  lo : NumExpr k
  hi : NumExpr k

/-- The signal of a signal of expressions. -/
def SigE.sig {k : Nat} (s : SigE k) (env : Env k) : Signal :=
  ⟨s.level.eval env, s.allow.eval env, s.lo.eval env, s.hi.eval env⟩

/-- A continuation for signals, created at the depth `k0`. -/
abbrev SCont (k0 : Nat) := (k : Nat) → (NumExpr k0 → NumExpr k) → SigE k → ClauseProgram k

/-- The continuation for signals writes `G j s` hit clauses for the signal `s` with the number
`j`, at every depth to which the expressions are carried faithfully. -/
def SContOk {k0 : Nat} (SC : SCont k0) (w : List Bool) (env0 : Env k0)
    (G : Nat → Signal → Nat) : Prop :=
  ∀ k (lf : NumExpr k0 → NumExpr k) (s : SigE k) (env : Env k), Faithful lf env0 env →
    (SC k lf s).emit w env = List.replicate (G (s.idx.eval env) (s.sig env)) hitC

/-! ## The signals of a record -/

section rec

variable {k : Nat}

/-- The number of guards of the step of a record, as an expression. -/
def ngE (r : RecE k) : NumExpr k :=
  .mul (.sub r.i (.pred r.i)) (.sub (.add (.const 6) r.tag) r.ptag)

/-- The base level of the step of a record, as an expression. -/
def baseE (r : RecE k) : NumExpr k := .mul (.const 170) (.add (.mul (.const 6) r.i) r.tag)

/-- The base level of the step before the step of a record, as an expression. -/
def pbaseE (r : RecE k) : NumExpr k :=
  .mul (.const 170) (.add (.mul (.const 6) (.pred r.i)) r.ptag)

theorem ngE_eval (r : RecE k) (env : Env k) : (ngE r).eval env = (r.ev env).ng := by
  show (r.i.eval env - (r.i.eval env - 1)) * (6 + r.tag.eval env - r.ptag.eval env) =
    (if r.i.eval env = 0 then 0 else 6 + r.tag.eval env - r.ptag.eval env)
  by_cases h : r.i.eval env = 0
  · simp [h]
  · rw [ite_eq_right h, show r.i.eval env - (r.i.eval env - 1) = 1 by omega, Nat.one_mul]

theorem baseE_eval (r : RecE k) (env : Env k) : (baseE r).eval env = (r.ev env).base := rfl

end rec

section sigs

variable {k0 k : Nat} (SC : SCont k0) (lf : NumExpr k0 → NumExpr k)

/-- Run the continuation for signals on the guards of the step of a record. -/
def guardsE (r : RecE k) : ClauseProgram k :=
  .ifLe (.const 1) (ngE r)
    (.seq (SC k lf ⟨r.ns, .add (pbaseE r) (.const 356), .const 0, r.lb, r.rb⟩)
      (.forDown (.pred (ngE r)) (SC (k + 1) (fun e => (lf e).lift)
        ⟨.add r.ns.lift (.add (.var 0) (.const 1)),
          .add (pbaseE r).lift
            (.add (.mul (.const 170) (.add (.var 0) (.const 2))) (.const 184)),
          .const 0, r.lb.lift, r.rb.lift⟩)))
    .skip

/-- Run the continuation for signals on the signals of the step of a record that are not
guards. -/
def ownE (r : RecE k) : ClauseProgram k :=
  .seq (.ifLe (.const 1) r.nss
      (SC k lf ⟨.add r.ns (ngE r), .add (baseE r) r.off, r.al, r.lb, .add r.rb r.cre⟩) .skip)
    (.ifLe (.const 2) r.nss
      (SC k lf ⟨.add (.add r.ns (ngE r)) (.const 1), .add (baseE r) (.const 294), .const 1, r.lb,
        .add r.rb r.cre⟩) .skip)

/-- Run the continuation for signals on the signals of the step of a record. -/
def sigsE (r : RecE k) : ClauseProgram k := .seq (guardsE SC lf r) (ownE SC lf r)

end sigs

theorem sigSum_map_range (G : Nat → Signal → Nat) (f : Nat → Signal) :
    ∀ (n b : Nat), sigSum G b ((List.range n).map f) =
      ((List.range n).map (fun e => G (b + e) (f e))).sum := by
  intro n
  induction n with
  | zero => intro b; rfl
  | succ n ih =>
    intro b
    rw [List.range_succ, List.map_append, sigSum_append, ih, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.length_map, List.length_range, sigSum,
      List.sum_cons, List.sum_nil, Nat.add_zero]

theorem sum_range_succ' (f : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map f).sum = f 0 + ((List.range n).map (fun e => f (e + 1))).sum := by
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
  rfl

theorem SR.guard_zero (r : SR) :
    r.guard 0 = ⟨170 * (6 * (r.i - 1) + r.ptag) + 356, 0, r.lb, r.rb⟩ := by
  simp only [SR.guard, ↓reduceIte]

theorem SR.guard_succ (r : SR) (e : Nat) :
    r.guard (e + 1) =
      ⟨170 * (6 * (r.i - 1) + r.ptag) + 170 * (e + 2) + 184, 0, r.lb, r.rb⟩ := by
  simp only [SR.guard, Nat.add_one_ne_zero, ↓reduceIte]
  try omega

section sigsCorrect

variable {k0 k : Nat} {SC : SCont k0} {w : List Bool} {env0 : Env k0} {G : Nat → Signal → Nat}
  (hSC : SContOk SC w env0 G) {lf : NumExpr k0 → NumExpr k} {env : Env k}
  (hlf : Faithful lf env0 env)

include hSC hlf

theorem guardsE_emit (r : RecE k) :
    (guardsE SC lf r).emit w env = List.replicate
      (sigSum G (r.ev env).ns ((List.range (r.ev env).ng).map (r.ev env).guard)) hitC := by
  rw [sigSum_map_range]
  unfold guardsE
  rw [emit_ifLe_rep _ _ _ w env (G (r.ev env).ns ((r.ev env).guard 0) +
      ((List.range ((ngE r).eval env - 1)).map (fun e =>
        G ((r.ev env).ns + (e + 1)) ((r.ev env).guard (e + 1)))).sum)]
  · rw [ngE_eval]
    by_cases h : 1 ≤ (r.ev env).ng
    · obtain ⟨m, hm⟩ : ∃ m, (r.ev env).ng = m + 1 := ⟨(r.ev env).ng - 1, by omega⟩
      rw [show (NumExpr.const 1 : NumExpr k).eval env = 1 from rfl, hm, sum_range_succ']
      simp only [Nat.le_add_left, ind, ↓reduceIte, Nat.one_mul, Nat.add_zero, Nat.add_sub_cancel]
    · have h0 : (r.ev env).ng = 0 := by omega
      rw [show (NumExpr.const 1 : NumExpr k).eval env = 1 from rfl, h0]
      simp only [ind, show ¬ (1 ≤ 0) by omega, ↓reduceIte, Nat.zero_mul]
      rfl
  · apply emit_seq_rep
    · rw [hSC k lf _ env hlf, SR.guard_zero]
      rfl
    · apply emit_forDown_rep
      intro d _
      rw [hSC (k + 1) _ _ _ (hlf.lift d), SR.guard_succ]
      simp only [SigE.sig, NumExpr.eval, NumExpr.eval_lift, extend_zero, pbaseE, RecE.ev,
        Nat.add_assoc]

theorem ownE_emit (r : RecE k) :
    (ownE SC lf r).emit w env = List.replicate
      (sigSum G ((r.ev env).ns + (r.ev env).ng) (r.ev env).own) hitC := by
  unfold ownE SR.own
  rw [emit_seq_rep _ _ w env _ _ (emit_ifLe_rep _ _ _ w env _ (hSC k lf _ env hlf))
    (emit_ifLe_rep _ _ _ w env _ (hSC k lf _ env hlf))]
  congr 1
  simp only [SigE.sig, NumExpr.eval, ngE_eval, baseE_eval]
  by_cases h1 : 1 ≤ r.nss.eval env
  · by_cases h2 : 2 ≤ r.nss.eval env
    · simp only [RecE.ev, ind, h1, h2, ↓reduceIte, Nat.one_mul, List.singleton_append, sigSum,
        Nat.add_zero]
    · simp only [RecE.ev, ind, h1, h2, ↓reduceIte, Nat.one_mul, Nat.zero_mul, List.append_nil,
        sigSum, Nat.add_zero]
  · have h2 : ¬ 2 ≤ r.nss.eval env := by omega
    simp only [RecE.ev, ind, h1, h2, ↓reduceIte, Nat.zero_mul, List.append_nil, sigSum,
      Nat.add_zero]

theorem sigsE_emit (r : RecE k) :
    (sigsE SC lf r).emit w env =
      List.replicate (sigSum G (r.ev env).ns (r.ev env).sigs) hitC := by
  unfold sigsE SR.sigs
  rw [emit_seq_rep _ _ w env _ _ (guardsE_emit hSC hlf r) (ownE_emit hSC hlf r), sigSum_append,
    List.length_map, List.length_range]

end sigsCorrect

/-! ## All signals of the plan -/

/-- Run a continuation for signals on all signals of the plan of a table. -/
def walkSigs {k : Nat} (p : TP k) (SC : SCont k) : ClauseProgram k :=
  p.walk (fun _ lf r => sigsE SC lf r)

/-- **The emitter of the signals of the plan of a table** writes `sigSum G 0 (signals P)` hit
clauses. -/
theorem walkSigs_emit {k : Nat} (p : TP k) {SC : SCont k} {w : List Bool} {env : Env k}
    {G : Nat → Signal → Nat} (hSC : SContOk SC w env G) (hW : 1 ≤ p.W.eval env) :
    (walkSigs p SC).emit w env = List.replicate (sigSum G 0 (signals (p.plan w env))) hitC := by
  unfold walkSigs
  rw [p.walk_emit (F := fun r => sigSum G r.ns r.sigs)
      (fun k' lf r env' hlf => sigsE_emit hSC hlf r) hW, sigSum_signals]

end Tiling.Sq3.Emit
