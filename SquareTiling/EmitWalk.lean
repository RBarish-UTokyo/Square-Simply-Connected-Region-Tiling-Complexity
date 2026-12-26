module

public import SquareTiling.EmitBranch
public import Tiling.Wang.Scan
public import Tiling.Rewriting.Emit
import Lean.Elab.Tactic.Omega

/-!
# Emitters that go through the steps of a plan

A formula emitter goes through the steps of a plan and runs, for every step, a program that
receives the record of the step as expressions: a continuation (`Cont`). A continuation is
created at some depth of loops and may be run at a greater depth; it receives a map that carries
the expressions of its own depth to the depth at which it runs. It is correct (`ContOk`) if,
whenever this map preserves the values, it writes `F r` hit clauses for the record `r`.

This file defines the emitters of one step, of a block of rotations, of a sweep and of the
sweeps of a template of addressed steps, and shows that they run the continuation on the
records of exactly these steps (`Emits`), starting from a state given by expressions, and
that the state after them is the state before them plus a footprint that depends only on the
length of the string and on the kinds of the steps.
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-! ## Sums of hits -/

theorem flatMap_rep {α : Type} (l : List α) (f : α → Nat) (c : Clause) :
    l.flatMap (fun a => List.replicate (f a) c) = List.replicate (l.map f).sum c := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons, rep_add]

theorem emit_forDown_rep {k : Nat} (m : NumExpr k) (body : ClauseProgram (k + 1))
    (w : List Bool) (env : Env k) (f : Nat → Nat)
    (h : ∀ d, d < m.eval env → body.emit w (extend d env) = List.replicate (f d) hitC) :
    (ClauseProgram.forDown m body).emit w env =
      List.replicate ((List.range (m.eval env)).map f).sum hitC := by
  rw [ClauseProgram.emit_forDown,
    flatMap_congr_mem (g := fun d => List.replicate (f d) hitC)
      (fun d hd => h d (by simpa using hd)),
    flatMap_rep, List.map_reverse, List.sum_reverse]

theorem emit_ifLe_rep {k : Nat} (a b : NumExpr k) (yes : ClauseProgram k) (w : List Bool)
    (env : Env k) (n : Nat) (h : yes.emit w env = List.replicate n hitC) :
    (ClauseProgram.ifLe a b yes .skip).emit w env =
      List.replicate (ind (a.eval env ≤ b.eval env) * n) hitC := by
  show (if a.eval env ≤ b.eval env then yes.emit w env
    else (ClauseProgram.skip : ClauseProgram k).emit w env) = _
  unfold ind
  by_cases hab : a.eval env ≤ b.eval env
  · rw [ite_eq_left hab, ite_eq_left hab, Nat.one_mul, h]
  · rw [ite_eq_right hab, ite_eq_right hab, Nat.zero_mul]
    rfl

theorem emit_seq_rep {k : Nat} (p q : ClauseProgram k) (w : List Bool) (env : Env k)
    (m n : Nat) (hp : p.emit w env = List.replicate m hitC)
    (hq : q.emit w env = List.replicate n hitC) :
    (ClauseProgram.seq p q).emit w env = List.replicate (m + n) hitC := by
  rw [ClauseProgram.emit_seq, hp, hq, rep_add]

/-! ## Records and continuations -/

/-- The record of a step, as expressions. -/
structure RecE (k : Nat) where
  i : NumExpr k
  tag : NumExpr k
  ptag : NumExpr k
  lb : NumExpr k
  rb : NumExpr k
  rem : NumExpr k
  cre : NumExpr k
  ns : NumExpr k
  nss : NumExpr k
  off : NumExpr k
  al : NumExpr k

namespace RecE

variable {k k' : Nat}

/-- The value of a record of expressions. -/
def ev (r : RecE k) (env : Env k) : SR :=
  ⟨r.i.eval env, r.tag.eval env, r.ptag.eval env, r.lb.eval env, r.rb.eval env, r.rem.eval env,
    r.cre.eval env, r.ns.eval env, r.nss.eval env, r.off.eval env, r.al.eval env⟩

/-- A record of expressions carried to another depth. -/
def map (f : NumExpr k → NumExpr k') (r : RecE k) : RecE k' :=
  ⟨f r.i, f r.tag, f r.ptag, f r.lb, f r.rb, f r.rem, f r.cre, f r.ns, f r.nss, f r.off, f r.al⟩

theorem ev_map (f : NumExpr k → NumExpr k') (r : RecE k) (env : Env k) (env' : Env k')
    (hf : ∀ e, (f e).eval env' = e.eval env) : (r.map f).ev env' = r.ev env := by
  simp only [ev, map, hf]

end RecE

/-- A continuation created at the depth `k0`: for every depth `k`, a map that carries the
expressions of the depth `k0` to the depth `k`, and a record of expressions of the depth `k`,
a program. -/
abbrev Cont (k0 : Nat) := (k : Nat) → (NumExpr k0 → NumExpr k) → RecE k → ClauseProgram k

/-- A map between depths preserves the values of the expressions. -/
def Faithful {k0 k : Nat} (lf : NumExpr k0 → NumExpr k) (env0 : Env k0) (env : Env k) : Prop :=
  ∀ e, (lf e).eval env = e.eval env0

theorem Faithful.lift {k0 k : Nat} {lf : NumExpr k0 → NumExpr k} {env0 : Env k0} {env : Env k}
    (h : Faithful lf env0 env) (d : Nat) :
    Faithful (fun e => (lf e).lift) env0 (extend d env) := by
  intro e
  rw [NumExpr.eval_lift]
  exact h e

theorem faithful_id {k : Nat} (env : Env k) : Faithful (fun e => e) env env := fun _ => rfl

/-- The continuation writes `F r` hit clauses for the record `r`, at every depth to which the
expressions are carried faithfully. -/
def ContOk {k0 : Nat} (C : Cont k0) (w : List Bool) (env0 : Env k0) (F : SR → Nat) : Prop :=
  ∀ k (lf : NumExpr k0 → NumExpr k) (r : RecE k) (env : Env k), Faithful lf env0 env →
    (C k lf r).emit w env = List.replicate (F (r.ev env)) hitC

/-- The program writes one hit clause for every unit of `F` over the records of the steps `G`
that start after the state `a`. -/
def Emits {k : Nat} (p : ClauseProgram k) (w : List Bool) (env : Env k) (F : SR → Nat) (G : Plan)
    (a : St) : Prop :=
  p.emit w env = List.replicate ((recs G a).map F).sum hitC

theorem Emits.seq {k : Nat} {p q : ClauseProgram k} {w : List Bool} {env : Env k} {F : SR → Nat}
    {G G' : Plan} {a : St} (hp : Emits p w env F G a) (hq : Emits q w env F G' (stAfter G a)) :
    Emits (.seq p q) w env F (G ++ G') a := by
  unfold Emits at *
  rw [ClauseProgram.emit_seq, hp, hq, rep_add, recs_append, List.map_append, List.sum_append]

theorem Emits.skip {k : Nat} (w : List Bool) (env : Env k) (F : SR → Nat) (a : St) :
    Emits (.skip : ClauseProgram k) w env F [] a := rfl

theorem Emits.congr {k : Nat} {p : ClauseProgram k} {w : List Bool} {env : Env k} {F : SR → Nat}
    {G G' : Plan} {a : St} (h : Emits p w env F G a) (hG : G = G') : Emits p w env F G' a :=
  hG ▸ h

/-! ## States as expressions -/

/-- The state before a step without the tag of the step before, as expressions; also used for
the differences of two states. -/
structure StE (k : Nat) where
  i : NumExpr k
  lb : NumExpr k
  rb : NumExpr k
  ns : NumExpr k

/-- The sum of two states, the first of which keeps its tag. -/
def St.add (a d : St) : St := ⟨a.i + d.i, a.ptag, a.lb + d.lb, a.rb + d.rb, a.ns + d.ns⟩

namespace StE

variable {k : Nat}

/-- The value of a state of expressions, with the tag `pt` of the step before. -/
def ev (A : StE k) (pt : Nat) (env : Env k) : St :=
  ⟨A.i.eval env, pt, A.lb.eval env, A.rb.eval env, A.ns.eval env⟩

/-- The state inside one more loop. -/
def lift (A : StE k) : StE (k + 1) := ⟨A.i.lift, A.lb.lift, A.rb.lift, A.ns.lift⟩

/-- The sum of two states of expressions. -/
def add (A D : StE k) : StE k := ⟨.add A.i D.i, .add A.lb D.lb, .add A.rb D.rb, .add A.ns D.ns⟩

/-- A state of constants. -/
def cst (a b c d : Nat) : StE k := ⟨.const a, .const b, .const c, .const d⟩

/-- A multiple of a state of expressions. -/
def smul (n : NumExpr k) (A : StE k) : StE k := ⟨.mul n A.i, .mul n A.lb, .mul n A.rb, .mul n A.ns⟩

theorem ev_add (A D : StE k) (pt : Nat) (env : Env k) :
    (A.add D).ev pt env = (A.ev pt env).add (D.ev 0 env) := rfl

theorem ev_lift (A : StE k) (pt d : Nat) (env : Env k) :
    A.lift.ev pt (extend d env) = A.ev pt env := by
  simp [ev, lift]

end StE

/-! ## One step and a block of rotations -/

section steps

variable {k0 k : Nat} (C : Cont k0) (lf : NumExpr k0 → NumExpr k)

/-- Run the continuation for the step `s` after the state `A` and a step with the tag `pt`. -/
def stepE (A : StE k) (pt : Nat) (s : PStep) : ClauseProgram k :=
  C k lf ⟨A.i, .const s.tag.toNat, .const pt, A.lb, A.rb, .const s.kind.rem, .const s.kind.cre,
    A.ns, .const s.kind.emNss, .const s.emOff, .const s.kind.emAl⟩

/-- Run the continuation for `m` rotations with the tag `t`, after the state `A` and a step with
the same tag. -/
def rotsE (A : StE k) (m : NumExpr k) (t : Bool) : ClauseProgram k :=
  .forDown m (stepE C (fun e => (lf e).lift)
    ⟨.add A.i.lift (.var 0), .add A.lb.lift (.var 0), .add A.rb.lift (.var 0),
      .add A.ns.lift (.mul (.const 8) (.var 0))⟩ t.toNat ⟨.rot, t⟩)

end steps

/-- The state `d` steps into a block of rotations whose tag is the tag of the step before. -/
def St.rots (a : St) (d : Nat) : St := ⟨a.i + d, a.ptag, a.lb + d, a.rb + d, a.ns + 8 * d⟩

theorem rots_zero (a : St) : a.rots 0 = a := by
  ext <;> simp [St.rots]

theorem recs_rots (t : Bool) : ∀ (m : Nat) (a : St), a.ptag = t.toNat → 1 ≤ a.i →
    recs (List.replicate m ⟨.rot, t⟩) a =
        (List.range m).map (fun d => (a.rots d).record ⟨.rot, t⟩) ∧
      stAfter (List.replicate m ⟨.rot, t⟩) a = a.rots m := by
  intro m
  induction m with
  | zero => intro a _ _; exact ⟨rfl, (rots_zero a).symm⟩
  | succ m ih =>
    intro a h0 h1
    have hn : a.next ⟨.rot, t⟩ = a.rots 1 := by
      unfold St.next St.ng St.rots
      simp only [Kind.rem, Kind.cre, Kind.emNss, h0]
      ext <;> simp <;> omega
    obtain ⟨ih1, ih2⟩ := ih (a.rots 1) (by simp only [St.rots, h0]) (by simp only [St.rots]; omega)
    have hr : ∀ d, (a.rots 1).rots d = a.rots (d + 1) := by
      intro d; unfold St.rots; ext <;> simp <;> omega
    rw [List.replicate_succ, recs, stAfter, hn, ih1, ih2, hr, List.range_succ_eq_map,
      List.map_cons, List.map_map, rots_zero]
    refine ⟨?_, rfl⟩
    congr 1
    apply List.map_congr_left
    intro d _
    show ((a.rots 1).rots d).record _ = (a.rots (d + 1)).record _
    rw [hr]

section correct

variable {k0 k : Nat} {C : Cont k0} {w : List Bool} {env0 : Env k0} {F : SR → Nat}
  (hC : ContOk C w env0 F) {lf : NumExpr k0 → NumExpr k} {env : Env k}
  (hlf : Faithful lf env0 env)

include hC hlf

theorem stepE_emit (A : StE k) (pt : Nat) (s : PStep) :
    (stepE C lf A pt s).emit w env = List.replicate (F ((A.ev pt env).record s)) hitC :=
  hC k lf _ env hlf

theorem stepE_emits (A : StE k) (pt : Nat) (s : PStep) :
    Emits (stepE C lf A pt s) w env F [s] (A.ev pt env) := by
  unfold Emits
  rw [stepE_emit hC hlf]
  simp [recs]

theorem rotsE_emits (A : StE k) (m : NumExpr k) (t : Bool) (h1 : 1 ≤ A.i.eval env) :
    Emits (rotsE C lf A m t) w env F (List.replicate (m.eval env) ⟨.rot, t⟩) (A.ev t.toNat env) ∧
      stAfter (List.replicate (m.eval env) ⟨.rot, t⟩) (A.ev t.toNat env) =
        (A.ev t.toNat env).rots (m.eval env) := by
  obtain ⟨r1, r2⟩ := recs_rots t (m.eval env) (A.ev t.toNat env) rfl h1
  refine ⟨?_, r2⟩
  unfold Emits rotsE
  rw [r1, List.map_map]
  apply emit_forDown_rep
  intro d _
  rw [stepE_emit hC (hlf.lift d)]
  congr 2
  simp only [StE.ev, St.rots, NumExpr.eval, NumExpr.eval_lift, extend_zero]

end correct

/-! ## A sweep -/

/-- The footprint of a sweep on strings of length `n` whose step at the left end needs `need`
letters, creates `cre` bits and has `nss` signals that are not guards: the differences of the
numbers of steps, of bits removed and created, and of signals. -/
def fpS (n need cre nss : Nat) : St :=
  ⟨2 * n + 3 - need, 0, 2 * n + 2, 2 * n + 2 - need + cre, 16 * n + 22 - 8 * need + nss⟩

/-- The footprint of a sweep, as expressions. -/
def fpSE {k : Nat} (n : NumExpr k) (need cre nss : Nat) : StE k :=
  ⟨.sub (.add (.mul (.const 2) n) (.const 3)) (.const need),
    .add (.mul (.const 2) n) (.const 2),
    .add (.sub (.add (.mul (.const 2) n) (.const 2)) (.const need)) (.const cre),
    .add (.sub (.add (.mul (.const 16) n) (.const 22)) (.const (8 * need))) (.const nss)⟩

theorem fpSE_ev {k : Nat} (n : NumExpr k) (need cre nss : Nat) (env : Env k) :
    (fpSE n need cre nss).ev 0 env = fpS (n.eval env) need cre nss := rfl

/-- The state after the revolution of a sweep on strings of length `n`. -/
def sweepA1 {k : Nat} (A : StE k) (n : NumExpr k) : StE k :=
  A.add ⟨.add n (.const 1), .add n (.const 1), .add n (.const 1),
    .add (.mul (.const 8) (.add n (.const 1))) (.const 1)⟩

/-- The state after the step at the left end of a sweep. -/
def sweepA3 {k : Nat} (A : StE k) (n addr : NumExpr k) (need cre nss : Nat) : StE k :=
  (sweepA1 A n).add ⟨.add addr (.const 1), .add addr (.const need), .add addr (.const cre),
    .add (.mul (.const 8) addr) (.const (5 + nss))⟩

section sweep

variable {k0 k : Nat} (C : Cont k0) (lf : NumExpr k0 → NumExpr k)

/-- The part of a sweep from the end of the revolution to the step at the left end. -/
def midE (A : StE k) (n addr : NumExpr k) (front : StE k → Nat → ClauseProgram k) :
    ClauseProgram k :=
  .ifLe (.const 1) addr
    (.seq (stepE C lf (sweepA1 A n) 1 ⟨.rot, false⟩)
      (.seq (rotsE C lf ((sweepA1 A n).add (StE.cst 1 1 1 7)) (.pred addr) false)
        (front ((sweepA1 A n).add ⟨addr, addr, addr, .pred (.mul (.const 8) addr)⟩) 0)))
    (front (sweepA1 A n) 1)

/-- Run the continuation for the steps of a sweep on strings of length `n`, whose step at the
left end is at the address `addr`, needs `need` letters, creates `cre` bits, has `nss` signals
that are not guards, and is run by `front` after a state and the tag of the step before. -/
def sweepE (A : StE k) (n addr : NumExpr k) (need cre nss : Nat)
    (front : StE k → Nat → ClauseProgram k) : ClauseProgram k :=
  .seq (stepE C lf A 0 ⟨.rot, true⟩)
    (.seq (rotsE C lf (A.add (StE.cst 1 1 1 9)) n true)
      (.seq (midE C lf A n addr front)
        (rotsE C lf (sweepA3 A n addr need cre nss)
          (.sub (.sub (.add n (.const 1)) addr) (.const need)) false)))

end sweep

theorem psweep_eq (n : Nat) (σ : AStep) :
    psweep n σ = [⟨.rot, true⟩] ++ (List.replicate n ⟨.rot, true⟩ ++
      ((List.replicate σ.addr ⟨.rot, false⟩ ++ [⟨Kind.ofStep σ.front, false⟩]) ++
        List.replicate (n + 1 - σ.addr - σ.need) ⟨.rot, false⟩)) := by
  unfold psweep
  simp only [List.append_assoc, List.replicate_succ, List.cons_append,
    List.nil_append]

theorem ofStep_front_rem (σ : AStep) : (Kind.ofStep σ.front).rem = σ.need := by
  cases σ <;> rfl

theorem Emits.st {k : Nat} {p : ClauseProgram k} {w : List Bool} {env : Env k} {F : SR → Nat}
    {G : Plan} {a b : St} (h : Emits p w env F G a) (hab : a = b) : Emits p w env F G b :=
  hab ▸ h

section sweepCorrect

variable {k0 k : Nat} {C : Cont k0} {w : List Bool} {env0 : Env k0} {F : SR → Nat}
  (hC : ContOk C w env0 F) {lf : NumExpr k0 → NumExpr k} {env : Env k}
  (hlf : Faithful lf env0 env)

include hC hlf

theorem midE_emits (A : StE k) (n addr : NumExpr k) (σ : AStep)
    (front : StE k → Nat → ClauseProgram k)
    (hfront : ∀ (B : StE k) (pt : Nat), (front B pt).emit w env =
      List.replicate (F ((B.ev pt env).record ⟨Kind.ofStep σ.front, false⟩)) hitC)
    (haddr : addr.eval env = σ.addr) (h1 : 1 ≤ A.i.eval env) :
    Emits (midE C lf A n addr front) w env F
        (List.replicate σ.addr ⟨.rot, false⟩ ++ [⟨Kind.ofStep σ.front, false⟩])
        ((sweepA1 A n).ev 1 env) ∧
      stAfter (List.replicate σ.addr ⟨.rot, false⟩ ++ [⟨Kind.ofStep σ.front, false⟩])
          ((sweepA1 A n).ev 1 env) =
        (sweepA3 A n addr σ.need (Kind.ofStep σ.front).cre
          (Kind.ofStep σ.front).emNss).ev 0 env := by
  have hrem := ofStep_front_rem σ
  have hfr : ∀ (B : StE k) (pt : Nat), Emits (front B pt) w env F [⟨Kind.ofStep σ.front, false⟩]
      (B.ev pt env) := by
    intro B pt
    unfold Emits
    rw [hfront]
    simp [recs]
  rcases Nat.eq_zero_or_pos σ.addr with h0 | h0
  · rw [h0, List.replicate_zero, List.nil_append]
    refine ⟨?_, ?_⟩
    · have := hfr (sweepA1 A n) 1
      unfold Emits at this ⊢
      rw [← this]
      show (if (NumExpr.const 1 : NumExpr k).eval env ≤ addr.eval env then _ else _) = _
      rw [ite_eq_right (by simp only [NumExpr.eval]; omega)]
    · have hne : (sweepA1 A n).i.eval env ≠ 0 := by
        simp only [sweepA1, StE.add, NumExpr.eval]; omega
      simp only [stAfter, St.next, St.ng]
      simp only [StE.ev, sweepA3, sweepA1, StE.add, NumExpr.eval, haddr, h0, hrem]
      ext <;> simp <;> omega
  · obtain ⟨d, hd⟩ : ∃ d, σ.addr = d + 1 := ⟨σ.addr - 1, by omega⟩
    have hA1i : 1 ≤ (sweepA1 A n).i.eval env := by
      simp only [sweepA1, StE.add, NumExpr.eval]; omega
    have ea := stepE_emits hC hlf (sweepA1 A n) 1 ⟨.rot, false⟩
    have hne : (sweepA1 A n).i.eval env ≠ 0 := by omega
    have na : stAfter [⟨.rot, false⟩] ((sweepA1 A n).ev 1 env) =
        ((sweepA1 A n).add (StE.cst 1 1 1 7)).ev 0 env := by
      simp only [stAfter, St.next, St.ng, StE.ev, hne, ↓reduceIte]
      simp only [StE.add, StE.cst, NumExpr.eval, Kind.rem, Kind.cre, Kind.emNss]
      ext <;> simp <;> omega
    obtain ⟨eb, nb⟩ := rotsE_emits hC hlf ((sweepA1 A n).add (StE.cst 1 1 1 7)) (.pred addr) false
      (by simp only [StE.add, StE.cst, NumExpr.eval]; omega)
    have hpred : (NumExpr.pred addr).eval env = d := by
      simp only [NumExpr.eval, haddr, hd]; omega
    rw [hpred] at eb nb
    have nab : stAfter (List.replicate d ⟨.rot, false⟩)
        (stAfter [⟨.rot, false⟩] ((sweepA1 A n).ev 1 env)) =
        ((sweepA1 A n).add ⟨addr, addr, addr, .pred (.mul (.const 8) addr)⟩).ev 0 env := by
      rw [na]
      rw [show (false.toNat) = 0 from rfl] at nb
      rw [nb]
      simp only [St.rots, StE.ev, StE.add, StE.cst, NumExpr.eval, haddr, hd]
      ext <;> simp <;> omega
    have ec := (hfr ((sweepA1 A n).add ⟨addr, addr, addr, .pred (.mul (.const 8) addr)⟩) 0).st
      nab.symm
    have eabc := ea.seq ((eb.st na.symm).seq ec)
    refine ⟨?_, ?_⟩
    · unfold Emits at eabc ⊢
      show (if (NumExpr.const 1 : NumExpr k).eval env ≤ addr.eval env then _ else _) = _
      rw [ite_eq_left (by simp only [NumExpr.eval]; omega)]
      rw [eabc, hd, List.replicate_succ]
      simp only [List.cons_append, List.nil_append]
    · rw [hd, List.replicate_succ,
        show (⟨.rot, false⟩ :: List.replicate d ⟨.rot, false⟩ ++ [⟨Kind.ofStep σ.front, false⟩] :
          Plan) = [⟨.rot, false⟩] ++ (List.replicate d ⟨.rot, false⟩ ++
            [⟨Kind.ofStep σ.front, false⟩]) by simp,
        stAfter_append, stAfter_append, nab]
      have hne2 : ((sweepA1 A n).add ⟨addr, addr, addr, .pred (.mul (.const 8) addr)⟩).i.eval env
          ≠ 0 := by
        simp only [sweepA1, StE.add, NumExpr.eval]; omega
      simp only [stAfter, St.next, St.ng, StE.ev, hne2, ↓reduceIte]
      simp only [sweepA3, sweepA1, StE.add, NumExpr.eval, haddr, hd, hrem]
      ext <;> simp <;> omega

/-- **The emitter of a sweep** runs the continuation on the records of the steps of the sweep,
and the sweep moves the state by its footprint. -/
theorem sweepE_emits (A : StE k) (n addr : NumExpr k) (σ : AStep)
    (front : StE k → Nat → ClauseProgram k)
    (hfront : ∀ (B : StE k) (pt : Nat), (front B pt).emit w env =
      List.replicate (F ((B.ev pt env).record ⟨Kind.ofStep σ.front, false⟩)) hitC)
    (haddr : addr.eval env = σ.addr) (hfit : σ.addr + σ.need ≤ n.eval env)
    (h1 : 1 ≤ A.i.eval env) :
    Emits (sweepE C lf A n addr σ.need (Kind.ofStep σ.front).cre (Kind.ofStep σ.front).emNss
        front) w env F (psweep (n.eval env) σ) (A.ev 0 env) ∧
      stAfter (psweep (n.eval env) σ) (A.ev 0 env) = (A.ev 0 env).add
        (fpS (n.eval env) σ.need (Kind.ofStep σ.front).cre (Kind.ofStep σ.front).emNss) := by
  have e1 := stepE_emits hC hlf A 0 ⟨.rot, true⟩
  have hne : A.i.eval env ≠ 0 := by omega
  have n1 : stAfter [⟨.rot, true⟩] (A.ev 0 env) = (A.add (StE.cst 1 1 1 9)).ev 1 env := by
    simp only [stAfter, St.next, St.ng, StE.ev, hne, ↓reduceIte]
    simp only [StE.add, StE.cst, NumExpr.eval, Kind.rem, Kind.cre, Kind.emNss]
    ext <;> simp <;> omega
  obtain ⟨e2, n2⟩ := rotsE_emits hC hlf (A.add (StE.cst 1 1 1 9)) n true
    (by simp only [StE.add, StE.cst, NumExpr.eval]; omega)
  have n12 : stAfter (List.replicate (n.eval env) ⟨.rot, true⟩)
      (stAfter [⟨.rot, true⟩] (A.ev 0 env)) = (sweepA1 A n).ev 1 env := by
    rw [n1]
    rw [show (true.toNat) = 1 from rfl] at n2
    rw [n2]
    simp only [St.rots, StE.ev, sweepA1, StE.add, StE.cst, NumExpr.eval]
    ext <;> simp <;> omega
  obtain ⟨e3, n3⟩ := midE_emits hC hlf A n addr σ front hfront haddr h1
  obtain ⟨e4, n4⟩ := rotsE_emits hC hlf (sweepA3 A n addr σ.need (Kind.ofStep σ.front).cre
      (Kind.ofStep σ.front).emNss) (.sub (.sub (.add n (.const 1)) addr) (.const σ.need)) false
    (by simp only [sweepA3, sweepA1, StE.add, NumExpr.eval]; omega)
  have hrest :
      (NumExpr.sub (.sub (.add n (.const 1)) addr) (.const σ.need) : NumExpr k).eval env =
        n.eval env + 1 - σ.addr - σ.need := by
    simp only [NumExpr.eval, haddr]
  rw [hrest] at e4 n4
  have eall := e1.seq ((e2.st n1.symm).seq ((e3.st n12.symm).seq
    (e4.st (by rw [n12, n3]; rfl))))
  rw [← psweep_eq] at eall
  refine ⟨eall, ?_⟩
  rw [psweep_eq, stAfter_append, stAfter_append, stAfter_append, n12, n3]
  rw [show (false.toNat) = 0 from rfl] at n4
  rw [n4]
  simp only [St.rots, StE.ev, sweepA3, sweepA1, StE.add, NumExpr.eval, haddr, St.add, fpS]
  ext <;> simp <;> omega

end sweepCorrect

end Tiling.Sq3.Emit
