module

public import SquareTiling.EmitSig
import Lean.Elab.Tactic.Omega

/-!
# The emitter that tests whether a cell belongs to the region

For a cell `(x, y)` and the occurrence table in its input, the emitter `regE` writes exactly
`regCnt P x y` hit clauses, where `P` is the plan of the swept program of the table
(`regE_emit`); this number is positive exactly if the cell belongs to the region of `P`. The
emitter is put together from loops over the steps and the signals of the plan, nested as in the
definition of `regCnt`: four loops for the main part, two for the branches.
-/

@[expose] public section

namespace Tiling.Sq3.Emit

open Tiling Complexity Complexity.SAT Complexity.StackTableauEmitter Complexity.Planar.Emit

/-! ## Lines and bounds as expressions -/

section exprs

variable {k : Nat}

/-- The split line of the step of a record, as an expression. -/
def vNE (r : RecE k) : NumExpr k :=
  .add (.add (.mul (.add (baseE r) (.const 339)) (.const 2126))
    (.mul (.const 57402) (.add r.lb r.rem))) (.const 2072)

/-- The join line of the step of a record, as an expression. -/
def uNE (r : RecE k) : NumExpr k :=
  .add (.add (.mul (.add (baseE r) (.const 218)) (.const 2126)) (.mul (.const 57402) r.rb))
    (.const 2072)

/-- The entry line of a signal, as an expression. -/
def entryNE (s : SigE k) : NumExpr k :=
  .sub (.add (.mul s.level (.const 2126)) (.mul (.const 57402) s.lo)) (.const 27)

/-- The exit line of a signal, as an expression. -/
def exitNE (s : SigE k) : NumExpr k :=
  .sub (.add (.mul (.add s.level (.mul (.const 27) s.allow)) (.const 2126))
    (.mul (.const 57402) s.hi)) (.const 81)

/-- The column `X0` of the plan of a table, as an expression. -/
def X0X (p : TP k) : NumExpr k := .mul (.const 27) (.add (.mul (.const 10) p.lenX) (.const 2))

/-- The row below the main part of the plan of a table, as an expression. -/
def botX (p : TP k) : NumExpr k :=
  .add (.add (.mul (.add (.mul (.const 170) (.add (.mul (.const 6) (.pred p.lenX)) (.const 1)))
    (.const 339)) (.const 2126)) (.mul (.const 57402) p.lbX)) (.const 2072)

theorem vNE_eval (r : RecE k) (env : Env k) : (vNE r).eval env = (r.ev env).vN := rfl
theorem uNE_eval (r : RecE k) (env : Env k) : (uNE r).eval env = (r.ev env).uN := rfl
theorem entryNE_eval (s : SigE k) (env : Env k) : (entryNE s).eval env = (s.sig env).emEntry := rfl
theorem exitNE_eval (s : SigE k) (env : Env k) : (exitNE s).eval env = (s.sig env).emExit := rfl

theorem X0X_eval (p : TP k) (w : List Bool) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    (X0X p).eval env = X0 (p.plan w env) := by
  unfold X0X X0
  simp only [NumExpr.eval]
  rw [(p.totals w env hW).1]

theorem botX_eval (p : TP k) (w : List Bool) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    (botX p).eval env = botN (p.plan w env) := by
  unfold botX botN
  simp only [NumExpr.eval]
  rw [(p.totals w env hW).1, (p.totals w env hW).2.1]

end exprs

/-- A faithful map keeps the parameters of a table. -/
theorem TP.plan_faithful {k0 k : Nat} (p : TP k0) {lf : NumExpr k0 → NumExpr k} {env0 : Env k0}
    {env : Env k} (hlf : Faithful lf env0 env) (w : List Bool) :
    (p.map lf).plan w env = p.plan w env0 :=
  TP.plan_map lf p w env0 env hlf

theorem TP.W_faithful {k0 k : Nat} (p : TP k0) {lf : NumExpr k0 → NumExpr k} {env0 : Env k0}
    {env : Env k} (hlf : Faithful lf env0 env) : (p.map lf).W.eval env = p.W.eval env0 :=
  hlf p.W

/-! ## The right end of the main part -/

section main

variable {k : Nat}

/-- Write a hit if the right end of the main part lies beyond `x` for the step of the record `r`
and `kk` signals that have left. -/
def hitRE (p : TP k) (x : NumExpr k) (r : RecE k) (kk : NumExpr k) : ClauseProgram k :=
  .ifLe (.add (.add x (.mul (.const 27) kk)) (.const 2127))
    (.add (X0X p) (.mul (.const 15562) (.add r.rb r.cre))) hitP .skip

/-- The continuation for the signals that may have left, at the right end. -/
def SC4 (p : TP k) (x y : NumExpr k) (r : RecE k) : SCont k := fun _ lf s =>
  .ifLe (.add (lf y) (.const 1)) (exitNE s) (hitRE (p.map lf) (lf x) (r.map lf) s.idx) .skip

/-- The witnesses at the right end for the step of the record `r`. -/
def cntRE (p : TP k) (x y : NumExpr k) (r : RecE k) : ClauseProgram k :=
  .seq (hitRE p x r p.nsX) (walkSigs p (SC4 p x y r))

/-- The continuation for the steps at the right end. -/
def C3 (p : TP k) (x y : NumExpr k) : Cont k := fun _ lf r =>
  .ifLe (uNE r) (lf y) (cntRE (p.map lf) (lf x) (lf y) r) .skip

/-- The witnesses at the right end. -/
def sumRE (p : TP k) (x y : NumExpr k) : ClauseProgram k := p.walk (C3 p x y)

/-- The witnesses at the left end for the step of the record `r` and `kk` signals that have
entered, times the witnesses at the right end. -/
def hitLE (p : TP k) (x y : NumExpr k) (r : RecE k) (kk : NumExpr k) : ClauseProgram k :=
  .ifLe (.add (X0X p) (.mul (.const 15562) r.lb)) (.add x (.mul (.const 27) kk)) (sumRE p x y)
    .skip

/-- The continuation for the signals that may have entered, at the left end. -/
def SC2 (p : TP k) (x y : NumExpr k) (r : RecE k) : SCont k := fun _ lf s =>
  .ifLe (entryNE s) (lf y) (hitLE (p.map lf) (lf x) (lf y) (r.map lf) (.add s.idx (.const 1)))
    .skip

/-- The witnesses at the left end for the step of the record `r`. -/
def cntLE (p : TP k) (x y : NumExpr k) (r : RecE k) : ClauseProgram k :=
  .seq (hitLE p x y r (.const 0)) (walkSigs p (SC2 p x y r))

/-- The continuation for the steps at the left end. -/
def C1 (p : TP k) (x y : NumExpr k) : Cont k := fun _ lf r =>
  .ifLe (.add (lf y) (.const 1)) (vNE r) (cntLE (p.map lf) (lf x) (lf y) r) .skip

/-- The witnesses of the main part. -/
def mainE (p : TP k) (x y : NumExpr k) : ClauseProgram k :=
  .ifLe (.const topN) y (.ifLe (.add y (.const 1)) (botX p) (p.walk (C1 p x y)) .skip) .skip

end main

section mainCorrect

variable {w : List Bool}

theorem hitRE_emit {k : Nat} (p : TP k) (x : NumExpr k) (r : RecE k) (kk : NumExpr k)
    (env : Env k) (hW : 1 ≤ p.W.eval env) :
    (hitRE p x r kk).emit w env =
      List.replicate (hitR (p.plan w env) (x.eval env) (r.ev env) (kk.eval env)) hitC := by
  unfold hitRE
  rw [emit_ifLe_rep _ _ _ w env 1 (hitP_emit w env), Nat.mul_one]
  unfold hitR
  simp only [NumExpr.eval, X0X_eval p w env hW]
  rfl

theorem SC4_ok {k : Nat} (p : TP k) (x y : NumExpr k) (r : RecE k) (env : Env k)
    (hW : 1 ≤ p.W.eval env) :
    SContOk (SC4 p x y r) w env (fun j s =>
      ind (y.eval env + 1 ≤ s.emExit) * hitR (p.plan w env) (x.eval env) (r.ev env) j) := by
  intro k' lf s env' hlf
  unfold SC4
  rw [emit_ifLe_rep _ _ _ w env' _
    (hitRE_emit (p.map lf) (lf x) (r.map lf) s.idx env' (by rw [p.W_faithful hlf]; exact hW)),
    p.plan_faithful hlf, RecE.ev_map lf r env env' hlf, hlf x, exitNE_eval]
  simp only [NumExpr.eval, hlf y]

theorem cntRE_emit {k : Nat} (p : TP k) (x y : NumExpr k) (r : RecE k) (env : Env k)
    (hW : 1 ≤ p.W.eval env) :
    (cntRE p x y r).emit w env =
      List.replicate (cntR (p.plan w env) (x.eval env) (y.eval env) (r.ev env)) hitC := by
  unfold cntRE
  rw [emit_seq_rep _ _ w env _ _ (hitRE_emit p x r p.nsX env hW)
    (walkSigs_emit p (SC4_ok p x y r env hW) hW), (p.totals w env hW).2.2.2]
  rfl

theorem C3_ok {k : Nat} (p : TP k) (x y : NumExpr k) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    ContOk (C3 p x y) w env (stepR (p.plan w env) (x.eval env) (y.eval env)) := by
  intro k' lf r env' hlf
  unfold C3
  rw [emit_ifLe_rep _ _ _ w env' _
    (cntRE_emit (p.map lf) (lf x) (lf y) r env' (by rw [p.W_faithful hlf]; exact hW)),
    p.plan_faithful hlf, hlf x, hlf y, uNE_eval]
  rfl

theorem sumRE_emit {k : Nat} (p : TP k) (x y : NumExpr k) (env : Env k)
    (hW : 1 ≤ p.W.eval env) :
    (sumRE p x y).emit w env =
      List.replicate (sumR (p.plan w env) (x.eval env) (y.eval env)) hitC := by
  unfold sumRE
  rw [p.walk_emit (C3_ok p x y env hW) hW]
  rfl

theorem hitLE_emit {k : Nat} (p : TP k) (x y : NumExpr k) (r : RecE k) (kk : NumExpr k)
    (env : Env k) (hW : 1 ≤ p.W.eval env) :
    (hitLE p x y r kk).emit w env = List.replicate
      (hitL (p.plan w env) (x.eval env) (y.eval env) (r.ev env) (kk.eval env)) hitC := by
  unfold hitLE
  rw [emit_ifLe_rep _ _ _ w env _ (sumRE_emit p x y env hW)]
  unfold hitL
  simp only [NumExpr.eval, X0X_eval p w env hW]
  rfl

theorem SC2_ok {k : Nat} (p : TP k) (x y : NumExpr k) (r : RecE k) (env : Env k)
    (hW : 1 ≤ p.W.eval env) :
    SContOk (SC2 p x y r) w env (fun j s =>
      ind (s.emEntry ≤ y.eval env) * hitL (p.plan w env) (x.eval env) (y.eval env) (r.ev env)
        (j + 1)) := by
  intro k' lf s env' hlf
  unfold SC2
  rw [emit_ifLe_rep _ _ _ w env' _
    (hitLE_emit (p.map lf) (lf x) (lf y) (r.map lf) (.add s.idx (.const 1)) env'
      (by rw [p.W_faithful hlf]; exact hW)),
    p.plan_faithful hlf, RecE.ev_map lf r env env' hlf, hlf x, hlf y, entryNE_eval]
  rfl

theorem cntLE_emit {k : Nat} (p : TP k) (x y : NumExpr k) (r : RecE k) (env : Env k)
    (hW : 1 ≤ p.W.eval env) :
    (cntLE p x y r).emit w env =
      List.replicate (cntL (p.plan w env) (x.eval env) (y.eval env) (r.ev env)) hitC := by
  unfold cntLE
  rw [emit_seq_rep _ _ w env _ _ (hitLE_emit p x y r (.const 0) env hW)
    (walkSigs_emit p (SC2_ok p x y r env hW) hW)]
  rfl

theorem C1_ok {k : Nat} (p : TP k) (x y : NumExpr k) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    ContOk (C1 p x y) w env (stepL (p.plan w env) (x.eval env) (y.eval env)) := by
  intro k' lf r env' hlf
  unfold C1
  rw [emit_ifLe_rep _ _ _ w env' _
    (cntLE_emit (p.map lf) (lf x) (lf y) r env' (by rw [p.W_faithful hlf]; exact hW)),
    p.plan_faithful hlf, hlf x, vNE_eval]
  simp only [NumExpr.eval, hlf y]
  rfl

theorem mainE_emit {k : Nat} (p : TP k) (x y : NumExpr k) (env : Env k)
    (hW : 1 ≤ p.W.eval env) :
    (mainE p x y).emit w env =
      List.replicate (mainCnt (p.plan w env) (x.eval env) (y.eval env)) hitC := by
  unfold mainE
  rw [emit_ifLe_rep _ _ _ w env _
      (emit_ifLe_rep _ _ _ w env _ (p.walk_emit (C1_ok p x y env hW) hW)), botX_eval p w env hW]
  rfl

end mainCorrect

/-! ## The branches -/

section branches

variable {k : Nat}

/-- Run a program if all comparisons of a list hold. -/
def testsE : List (NumExpr k × NumExpr k) → ClauseProgram k → ClauseProgram k
  | [], b => b
  | (a, c) :: l, b => .ifLe a c (testsE l b) .skip

theorem testsE_emit (w : List Bool) (env : Env k) (b : ClauseProgram k) (n : Nat)
    (hb : b.emit w env = List.replicate n hitC) : ∀ (l : List (NumExpr k × NumExpr k)),
    (testsE l b).emit w env =
      List.replicate (ind (AllLe (l.map (fun pr => (pr.1.eval env, pr.2.eval env)))) * n) hitC := by
  intro l
  induction l with
  | nil =>
    rw [testsE, hb]
    simp [ind, AllLe]
  | cons pr l ih =>
    obtain ⟨a, c⟩ := pr
    rw [testsE, emit_ifLe_rep _ _ _ w env _ ih]
    congr 1
    simp only [List.map_cons, ind]
    by_cases h1 : a.eval env ≤ c.eval env
    · by_cases h2 : AllLe (l.map (fun pr => (pr.1.eval env, pr.2.eval env)))
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ((allLe_cons _ _).mpr ⟨h1, h2⟩)]
        simp
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 ((allLe_cons _ _).mp h).2)]
        simp
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((allLe_cons _ _).mp h).1)]
      simp

/-- The comparisons for the cell in the slot `q` of the new stored bit `e` of an upper
branch, as expressions. -/
def condsUE (p : TP k) (x y : NumExpr k) (r : RecE k) (e : NumExpr k) (q : Nat) :
    List (NumExpr k × NumExpr k) :=
  (if q = 6 then [(.add e (.const 2), r.cre)] else []) ++
    [(.add (.add (X0X p) (.mul (.const 15562) (.add r.rb e))) (.const (slotOffN q)),
        .add x (.mul (.const 27) (.add r.ns (ngE r)))),
     (.add (.add x (.mul (.const 27) (.add r.ns (ngE r)))) (.const 1),
        .add (.add (.add (X0X p) (.mul (.const 15562) (.add r.rb e))) (.const (slotOffN q)))
          (.const (slotWidthN q))),
     (.add (.add (.mul (.add (baseE r) (.const 20)) (.const 2126))
        (.mul (.const 57402) (.add r.rb e))) (.const (slotTopN q)), y),
     (.add y (.const 1), uNE r)]

/-- The comparisons for the cell in the slot `q` of the removed stored bit `e` of a lower
branch, as expressions. For `q = 6` the list begins with a comparison that fails. -/
def condsDE (p : TP k) (x y : NumExpr k) (r : RecE k) (e : NumExpr k) (q : Nat) :
    List (NumExpr k × NumExpr k) :=
  (if q = 6 then [(.const 1, .const 0)] else []) ++
    [(.add (.add (X0X p) (.mul (.const 15562) (.add r.lb e))) (.const (slotOffN q)),
        .add x (.mul (.const 27) (.add (.add r.ns (ngE r)) r.nss))),
     (.add (.add x (.mul (.const 27) (.add (.add r.ns (ngE r)) r.nss))) (.const 1),
        .add (.add (.add (X0X p) (.mul (.const 15562) (.add r.lb e))) (.const (slotOffN q)))
          (.const (slotWidthN q))),
     (vNE r, y),
     (.add y (.const 1),
        .add (.add (.mul (.add (baseE r) (.const 423)) (.const 2126))
          (.mul (.const 57402) (.add r.lb e))) (.const (slotBotN q)))]

/-- The tests of the slots of a stored bit. -/
def slotsE (conds : Nat → List (NumExpr k × NumExpr k)) : List Nat → ClauseProgram k
  | [] => .skip
  | q :: qs => .seq (testsE (conds q) hitP) (slotsE conds qs)

theorem slotsE_emit (w : List Bool) (env : Env k) (conds : Nat → List (NumExpr k × NumExpr k))
    (cn : Nat → List (Nat × Nat))
    (hc : ∀ q, (conds q).map (fun pr => (pr.1.eval env, pr.2.eval env)) = cn q) :
    ∀ qs : List Nat, (slotsE conds qs).emit w env =
      List.replicate ((qs.map (fun q => ind (AllLe (cn q)))).sum) hitC := by
  intro qs
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [slotsE, emit_seq_rep _ _ w env _ _ (testsE_emit w env hitP 1 (hitP_emit w env) _) ih,
      hc, Nat.mul_one, List.map_cons, List.sum_cons]

/-- The continuation for the upper branch of a step. -/
def CU (p : TP k) (x y : NumExpr k) : Cont k := fun _ lf r =>
  .forDown r.cre (slotsE (condsUE (p.map (fun e => (lf e).lift)) (lf x).lift (lf y).lift
    (r.map NumExpr.lift) (.var 0)) (List.range 8))

/-- The continuation for the lower branch of a step. -/
def CD (p : TP k) (x y : NumExpr k) : Cont k := fun _ lf r =>
  .forDown r.rem (slotsE (condsDE (p.map (fun e => (lf e).lift)) (lf x).lift (lf y).lift
    (r.map NumExpr.lift) (.var 0)) (List.range 8))

/-- The witnesses of the upper branches. -/
def upE (p : TP k) (x y : NumExpr k) : ClauseProgram k := p.walk (CU p x y)

/-- The witnesses of the lower branches. -/
def lowE (p : TP k) (x y : NumExpr k) : ClauseProgram k := p.walk (CD p x y)

/-- **The emitter that tests a cell.** -/
def regE (p : TP k) (x y : NumExpr k) : ClauseProgram k :=
  .seq (mainE p x y) (.seq (upE p x y) (lowE p x y))

end branches

section branchesCorrect

variable {w : List Bool}

theorem condsUE_eval {k : Nat} (p : TP k) (x y : NumExpr k) (r : RecE k) (e : NumExpr k)
    (q : Nat) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    (condsUE p x y r e q).map (fun pr => (pr.1.eval env, pr.2.eval env)) =
      condsU (p.plan w env) (x.eval env) (y.eval env) (r.ev env) (e.eval env) q := by
  unfold condsUE condsU
  rw [List.map_append]
  congr 1
  · by_cases h : q = 6
    · simp only [h, ↓reduceIte, List.map_cons, List.map_nil, NumExpr.eval]; rfl
    · simp only [h, ↓reduceIte, List.map_nil]
  · simp only [List.map_cons, List.map_nil, NumExpr.eval, X0X_eval p w env hW, ngE_eval,
      baseE_eval, uNE_eval]
    rfl

theorem condsDE_eval {k : Nat} (p : TP k) (x y : NumExpr k) (r : RecE k) (e : NumExpr k)
    (q : Nat) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    (condsDE p x y r e q).map (fun pr => (pr.1.eval env, pr.2.eval env)) =
      condsD (p.plan w env) (x.eval env) (y.eval env) (r.ev env) (e.eval env) q := by
  unfold condsDE condsD
  rw [List.map_append]
  congr 1
  · by_cases h : q = 6
    · simp only [h, ↓reduceIte, List.map_cons, List.map_nil, NumExpr.eval]
    · simp only [h, ↓reduceIte, List.map_nil]
  · simp only [List.map_cons, List.map_nil, NumExpr.eval, X0X_eval p w env hW, ngE_eval,
      baseE_eval, vNE_eval]
    rfl

theorem CU_ok {k : Nat} (p : TP k) (x y : NumExpr k) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    ContOk (CU p x y) w env (upStep (p.plan w env) (x.eval env) (y.eval env)) := by
  intro k' lf r env' hlf
  unfold CU upStep
  apply emit_forDown_rep
  intro d _
  have hlf' := hlf.lift d
  rw [slotsE_emit w (extend d env') _ _ (fun q => condsUE_eval (w := w) _ _ _ _ _ q _
    (by rw [p.W_faithful hlf']; exact hW))]
  rw [p.plan_faithful hlf', hlf' x, hlf' y, RecE.ev_map NumExpr.lift r env' (extend d env')
    (fun e => NumExpr.eval_lift e d env')]
  rfl

theorem CD_ok {k : Nat} (p : TP k) (x y : NumExpr k) (env : Env k) (hW : 1 ≤ p.W.eval env) :
    ContOk (CD p x y) w env (lowStep (p.plan w env) (x.eval env) (y.eval env)) := by
  intro k' lf r env' hlf
  unfold CD lowStep
  apply emit_forDown_rep
  intro d _
  have hlf' := hlf.lift d
  rw [slotsE_emit w (extend d env') _ _ (fun q => condsDE_eval (w := w) _ _ _ _ _ q _
    (by rw [p.W_faithful hlf']; exact hW))]
  rw [p.plan_faithful hlf', hlf' x, hlf' y, RecE.ev_map NumExpr.lift r env' (extend d env')
    (fun e => NumExpr.eval_lift e d env')]
  rfl

/-- **The emitter that tests a cell** writes `regCnt P x y` hit clauses. -/
theorem regE_emit {k : Nat} (p : TP k) (x y : NumExpr k) (env : Env k)
    (hW : 1 ≤ p.W.eval env) :
    (regE p x y).emit w env =
      List.replicate (regCnt (p.plan w env) (x.eval env) (y.eval env)) hitC := by
  unfold regE upE lowE
  rw [emit_seq_rep _ _ w env _ _ (mainE_emit p x y env hW)
    (emit_seq_rep _ _ w env _ _ (p.walk_emit (CU_ok p x y env hW) hW)
      (p.walk_emit (CD_ok p x y env hW) hW))]
  rfl

end branchesCorrect

end Tiling.Sq3.Emit
