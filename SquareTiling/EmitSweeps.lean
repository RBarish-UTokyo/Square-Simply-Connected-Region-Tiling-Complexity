module

public import SquareTiling.EmitWalk
import Lean.Elab.Tactic.Omega

/-!
# Emitters for the sweeps of templates, and loops

The swept program of an occurrence table consists of the sweeps of templates of addressed
steps: a list of template steps whose addresses are moved by some letters, and whose deleting
steps may take their bit from the occurrence table, which the emitter reads from its input.
This file defines the emitter of the sweeps of a template (`tsweepsE`) and shows that it runs
a continuation on the records of exactly these sweeps, starting from a state given by
expressions; the state after them is the state before them plus the footprint of the template
(`fpT`), which does not depend on the addresses or on the bits of the table.

A loop whose iterations run the steps of consecutive pieces of a plan runs the steps of the
whole concatenation (`loop_emits`).
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-! ## Template steps -/

/-- The number of bits that the step at the left end of the sweep of a template step creates. -/
def tcre : TStep → Nat
  | .ins _ => 1
  | .dup _ => 2
  | .del _ _ _ => 0

/-- The number of signals that are not guards of the step at the left end of the sweep of a
template step. -/
def tnss : TStep → Nat
  | .ins _ => 0
  | .dup _ => 2
  | .del _ _ _ => 1

theorem shift_front (j : Nat) (σ : AStep) : (σ.shift j).front = σ.front := by
  cases σ <;> rfl

theorem tcre_eq (bits : Bool × Bool) (j : Nat) (τ : TStep) :
    (Kind.ofStep ((τ.inst bits).shift j).front).cre = tcre τ := by
  rw [shift_front]; cases τ <;> rfl

theorem tnss_eq (bits : Bool × Bool) (j : Nat) (τ : TStep) :
    (Kind.ofStep ((τ.inst bits).shift j).front).emNss = tnss τ := by
  rw [shift_front]; cases τ <;> rfl

section front

variable {k0 k : Nat} (C : Cont k0) (lf : NumExpr k0 → NumExpr k)

/-- Run the continuation for the step at the left end of the sweep of a template step; a bit of
the occurrence table is read from the input at the position `pb` (positive occurrence) or `nb`
(negative occurrence). -/
def tfrontE (pb nb : NumExpr k) : TStep → StE k → Nat → ClauseProgram k
  | .ins _, A, pt => stepE C lf A pt ⟨.app, false⟩
  | .dup _, A, pt => stepE C lf A pt ⟨.dup, false⟩
  | .del _ long (.lit b), A, pt => stepE C lf A pt ⟨.mat long b, false⟩
  | .del _ long .pos, A, pt =>
    .ifInput pb (stepE C lf A pt ⟨.mat long false, false⟩) (stepE C lf A pt ⟨.mat long false, false⟩)
      (stepE C lf A pt ⟨.mat long true, false⟩)
  | .del _ long .neg, A, pt =>
    .ifInput nb (stepE C lf A pt ⟨.mat long false, false⟩) (stepE C lf A pt ⟨.mat long false, false⟩)
      (stepE C lf A pt ⟨.mat long true, false⟩)

end front

theorem tfrontE_emit {k0 k : Nat} {C : Cont k0} {w : List Bool} {env0 : Env k0} {F : SR → Nat}
    (hC : ContOk C w env0 F) {lf : NumExpr k0 → NumExpr k} {env : Env k}
    (hlf : Faithful lf env0 env) (pb nb : NumExpr k) (bits : Bool × Bool)
    (hbits : bits = ((w[pb.eval env]?).getD false, (w[nb.eval env]?).getD false))
    (τ : TStep) (j : Nat) (A : StE k) (pt : Nat) :
    (tfrontE C lf pb nb τ A pt).emit w env =
      List.replicate (F ((A.ev pt env).record ⟨Kind.ofStep ((τ.inst bits).shift j).front, false⟩))
        hitC := by
  rw [shift_front]
  cases τ with
  | ins i => exact stepE_emit hC hlf A pt _
  | dup i => exact stepE_emit hC hlf A pt _
  | del i long p =>
    cases p with
    | lit b => exact stepE_emit hC hlf A pt _
    | pos =>
      have := ifInput_bool pb (fun b => stepE C lf A pt ⟨.mat long b, false⟩) w env
      simp only [tfrontE]
      rw [this, stepE_emit hC hlf, hbits]
      rfl
    | neg =>
      have := ifInput_bool nb (fun b => stepE C lf A pt ⟨.mat long b, false⟩) w env
      simp only [tfrontE]
      rw [this, stepE_emit hC hlf, hbits]
      rfl

/-! ## The sweeps of a template -/

/-- The footprint of the sweeps of a template whose window starts with `ℓ` letters, with `o`
further letters. -/
def fpT (o : Nat) : Nat → List TStep → St
  | _, [] => ⟨0, 0, 0, 0, 0⟩
  | ℓ, τ :: T => (fpS (o + ℓ) τ.need (tcre τ) (tnss τ)).add (fpT o (τ.next ℓ) T)

/-- The footprint of the sweeps of a template, as expressions. -/
def fpTE {k : Nat} (o : NumExpr k) : Nat → List TStep → StE k
  | _, [] => StE.cst 0 0 0 0
  | ℓ, τ :: T => (fpSE (.add o (.const ℓ)) τ.need (tcre τ) (tnss τ)).add (fpTE o (τ.next ℓ) T)

theorem fpTE_ev {k : Nat} (o : NumExpr k) (env : Env k) :
    ∀ (T : List TStep) (ℓ : Nat), (fpTE o ℓ T).ev 0 env = fpT (o.eval env) ℓ T := by
  intro T
  induction T with
  | nil => intro ℓ; rfl
  | cons τ T ih =>
    intro ℓ
    simp only [fpTE, fpT]
    rw [StE.ev_add, ih, fpSE_ev]
    rfl

theorem St.add_assoc (a b c : St) : (a.add b).add c = a.add (b.add c) := by
  unfold St.add; ext <;> simp <;> omega

theorem St.add_zero (a : St) : a.add ⟨0, 0, 0, 0, 0⟩ = a := by
  unfold St.add; ext <;> simp

section tsweeps

variable {k0 k : Nat} (C : Cont k0) (lf : NumExpr k0 → NumExpr k)

/-- Run the continuation for the sweeps of a template whose window starts with `ℓ` letters and
lies behind `b` letters, with `o` letters besides the window, after the state `A`. -/
def tsweepsE (o b pb nb : NumExpr k) : StE k → Nat → List TStep → ClauseProgram k
  | _, _, [] => .skip
  | A, ℓ, τ :: T =>
    .seq (sweepE C lf A (.add o (.const ℓ)) (.add b (.const τ.addr)) τ.need (tcre τ) (tnss τ)
        (tfrontE C lf pb nb τ))
      (tsweepsE o b pb nb (A.add (fpSE (.add o (.const ℓ)) τ.need (tcre τ) (tnss τ)))
        (τ.next ℓ) T)

end tsweeps

/-- **The emitter of the sweeps of a template** runs the continuation on the records of these
sweeps, and the sweeps move the state by the footprint of the template. -/
theorem tsweepsE_emits {k0 k : Nat} {C : Cont k0} {w : List Bool} {env0 : Env k0} {F : SR → Nat}
    (hC : ContOk C w env0 F) {lf : NumExpr k0 → NumExpr k} {env : Env k}
    (hlf : Faithful lf env0 env) (o b pb nb : NumExpr k) (hbo : b.eval env ≤ o.eval env)
    (bits : Bool × Bool)
    (hbits : bits = ((w[pb.eval env]?).getD false, (w[nb.eval env]?).getD false)) :
    ∀ (T : List TStep) (ℓ : Nat) (A : StE k), afits (tinst bits T) ℓ = true →
      1 ≤ A.i.eval env →
      Emits (tsweepsE C lf o b pb nb A ℓ T) w env F
          (psweeps (o.eval env + ℓ) (ashift (b.eval env) (tinst bits T))) (A.ev 0 env) ∧
        stAfter (psweeps (o.eval env + ℓ) (ashift (b.eval env) (tinst bits T))) (A.ev 0 env) =
          (A.ev 0 env).add (fpT (o.eval env) ℓ T) := by
  intro T
  induction T with
  | nil =>
    intro ℓ A _ _
    exact ⟨Emits.skip w env F _, (St.add_zero _).symm⟩
  | cons τ T ih =>
    intro ℓ A hfit h1
    simp only [tinst, List.map_cons, afits, Bool.and_eq_true] at hfit
    have hf := (AStep.fits_iff _ _).mp hfit.1
    rw [TStep.inst_addr', TStep.inst_need'] at hf
    have hσ : ashift (b.eval env) (tinst bits (τ :: T)) =
        (τ.inst bits).shift (b.eval env) :: ashift (b.eval env) (tinst bits T) := rfl
    have hnext : ((τ.inst bits).shift (b.eval env)).next (o.eval env + ℓ) =
        o.eval env + τ.next ℓ := by
      cases τ <;>
        simp only [TStep.inst, AStep.shift, AStep.next, TStep.next, TStep.addr, TStep.need]
          at hf ⊢ <;> omega
    have haddr : (NumExpr.add b (.const τ.addr)).eval env =
        ((τ.inst bits).shift (b.eval env)).addr := by
      rw [AStep.shift_addr, TStep.inst_addr']
      rfl
    have hneed : ((τ.inst bits).shift (b.eval env)).need = τ.need := by
      rw [AStep.shift_need, TStep.inst_need']
    obtain ⟨e1, n1⟩ := sweepE_emits hC hlf A (.add o (.const ℓ)) (.add b (.const τ.addr))
      ((τ.inst bits).shift (b.eval env)) (tfrontE C lf pb nb τ)
      (fun B pt => tfrontE_emit hC hlf pb nb bits hbits τ (b.eval env) B pt) haddr
      (by rw [AStep.shift_addr, TStep.inst_addr', AStep.shift_need, TStep.inst_need']
          show b.eval env + τ.addr + τ.need ≤ o.eval env + ℓ
          omega) h1
    rw [hneed, tcre_eq, tnss_eq] at e1 n1
    have hn : (NumExpr.add o (.const ℓ)).eval env = o.eval env + ℓ := rfl
    rw [hn] at e1 n1
    have hA' : (A.add (fpSE (.add o (.const ℓ)) τ.need (tcre τ) (tnss τ))).ev 0 env =
        stAfter (psweep (o.eval env + ℓ) ((τ.inst bits).shift (b.eval env))) (A.ev 0 env) := by
      rw [n1, StE.ev_add, fpSE_ev]
      rfl
    have hT := hfit.2
    rw [TStep.inst_next'] at hT
    obtain ⟨e2, n2⟩ := ih (τ.next ℓ) (A.add (fpSE (.add o (.const ℓ)) τ.need (tcre τ) (tnss τ)))
      hT (by simp only [StE.add, fpSE, NumExpr.eval]; omega)
    rw [hA'] at e2 n2
    rw [hσ]
    refine ⟨?_, ?_⟩
    · show Emits (.seq _ _) w env F (psweep (o.eval env + ℓ) ((τ.inst bits).shift (b.eval env)) ++
        psweeps (((τ.inst bits).shift (b.eval env)).next (o.eval env + ℓ))
          (ashift (b.eval env) (tinst bits T))) (A.ev 0 env)
      rw [hnext]
      exact e1.seq e2
    · show stAfter (psweep (o.eval env + ℓ) ((τ.inst bits).shift (b.eval env)) ++
        psweeps (((τ.inst bits).shift (b.eval env)).next (o.eval env + ℓ))
          (ashift (b.eval env) (tinst bits T))) (A.ev 0 env) = _
      rw [hnext, stAfter_append, n2, n1, St.add_assoc]
      rfl

/-! ## Loops -/

/-- **A loop** whose iteration `d` runs the steps `G d` from the state `off d`, where `off (d + 1)`
is the state after them, runs the steps of the whole concatenation. -/
theorem loop_emits {k : Nat} (m : NumExpr k) (body : ClauseProgram (k + 1)) (w : List Bool)
    (env : Env k) (F : SR → Nat) (G : Nat → Plan) (off : Nat → St)
    (hbody : ∀ d, d < m.eval env →
      Emits body w (extend d env) F (G d) (off d) ∧ stAfter (G d) (off d) = off (d + 1)) :
    Emits (.forDown m body) w env F ((List.range (m.eval env)).flatMap G) (off 0) ∧
      stAfter ((List.range (m.eval env)).flatMap G) (off 0) = off (m.eval env) := by
  have key : ∀ c, c ≤ m.eval env →
      ((recs ((List.range c).flatMap G) (off 0)).map F).sum =
        ((List.range c).map (fun d => ((recs (G d) (off d)).map F).sum)).sum ∧
      stAfter ((List.range c).flatMap G) (off 0) = off c := by
    intro c
    induction c with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ c ih =>
      intro hc
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hb := hbody c (by omega)
      rw [List.range_succ, List.flatMap_append, recs_append, stAfter_append, h2, List.map_append,
        List.map_append, List.sum_append, List.sum_append, h1]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      exact ⟨by first | trivial | rfl, hb.2⟩
  obtain ⟨k1, k2⟩ := key (m.eval env) (Nat.le_refl _)
  refine ⟨?_, k2⟩
  unfold Emits
  rw [k1]
  apply emit_forDown_rep
  intro d hd
  exact (hbody d hd).1

end Tiling.Sq3.Emit
