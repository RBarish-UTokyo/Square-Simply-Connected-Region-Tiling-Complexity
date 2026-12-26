module

public import SquareTiling.FollowRank
import Lean.Elab.Tactic.Omega

/-!
# Where the squares of the next row stand

On a line `t` whose balance holds up to every separator, a square of row `t` begins left of a
separator `Z` exactly if its stack either goes on from row `t - 1` with its square there left
of `Z`, or begins on `t` with its home column left of `Z` (`position`). In particular a stack
that goes on keeps its side of every square that crosses `t`, and a stack that begins on `t`
stands between the separators around its home.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-- The first column of the square of the stack `S` in row `y` (`0` if there is none). -/
noncomputable def posAt (P : Plan) (L : List PRect) (y : Int) (S : Stk) : Int :=
  open Classical in
  if h : ∃ r ∈ L, r.Covers y ∧ labOf P L r = S then (Classical.choose h).x else 0

theorem posAt_eq {P : Plan} {L : List PRect} {y : Int} (D : RowDisj L) (R : RowOK P L y)
    {r : PRect} (hr : r ∈ L) (hc : r.Covers y) : posAt P L y (labOf P L r) = r.x := by
  have h : ∃ r' ∈ L, r'.Covers y ∧ labOf P L r' = labOf P L r := ⟨r, hr, hc, rfl⟩
  unfold posAt
  rw [dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  rw [RankOK.eq_of_lab D h1 hr h2 hc (R.rank _ h1 h2) (R.rank r hr hc) h3]

/-- The stack `S` stands left of the column `Z` on line `t`: it goes on from row `t - 1` with its
square there left of `Z`, or it begins on `t` with its home left of `Z`. -/
def PosLeft (P : Plan) (L : List PRect) (home : Stk → Int) (t : Int) (S : Stk) (Z : Int) :
    Prop :=
  (Present P S (t - 1) ∧ posAt P L (t - 1) S < Z) ∨ (first P S = t ∧ home S < Z)

noncomputable instance (P : Plan) (L : List PRect) (home : Stk → Int) (t : Int) (S : Stk)
    (Z : Int) : Decidable (PosLeft P L home t S Z) := by
  unfold PosLeft; infer_instance

/-- In a list in which a predicate is closed downward, an index is below the number of elements
that satisfy the predicate exactly if its element satisfies it. -/
theorem count_prefix {l : List Stk} (g : Stk → Bool)
    (hdc : ∀ (i j : Nat) (a b : Stk), l[i]? = some a → l[j]? = some b → i < j → g b = true →
      g a = true)
    {i : Nat} {S : Stk} (hi : l[i]? = some S) : i < l.countP g ↔ g S = true := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have hdc' : ∀ (i j : Nat) (a b : Stk), l[i]? = some a → l[j]? = some b → i < j →
        g b = true → g a = true := fun i j a' b ha hb hij hg =>
      hdc (i + 1) (j + 1) a' b (by rw [List.getElem?_cons_succ]; exact ha)
        (by rw [List.getElem?_cons_succ]; exact hb) (by omega) hg
    by_cases ha : g a = true
    · rw [List.countP_cons_of_pos ha]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp [ha]
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        rw [← ih hdc' hi]
        omega
    · rw [List.countP_cons_of_neg ha]
      have h0 : l.countP g = 0 := by
        rw [List.countP_eq_zero]
        intro b hb hgb
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
        exact ha (hdc 0 (j + 1) a b rfl (by rw [List.getElem?_cons_succ]; exact hj) (by omega) hgb)
      rw [h0]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp [ha]
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        have hS : S ∈ l := List.mem_iff_getElem?.mpr ⟨i, hi⟩
        constructor
        · intro h; omega
        · intro h
          have := List.countP_pos_iff.mpr ⟨S, hS, h⟩
          omega

/-- **The rank identity of one row.** If the squares of row `y` have correct labels and `g`
selects exactly the labels of the squares left of `Z`, then the number of these squares is
the number of selected present stacks. -/
theorem cntLeft_eq_count {P : Plan} {L : List PRect} {y : Int} (D : RowDisj L)
    (R : RowOK P L y) (K : Kd) (Z : Int) (g : Stk → Bool)
    (hg : ∀ r ∈ L, r.Covers y → kindOf r = K → (r.x < Z ↔ g (labOf P L r) = true)) :
    cntLeft L y K Z = (expK P y K).countP g := by
  unfold expK
  rw [List.countP_filter]
  unfold cntLeft
  apply countP_bij L (allStk P K) D.nodup (allStk_nodup P K) _ _ (labOf P L)
  · intro r hr h
    simp only [decide_eq_true_eq] at h
    have hk := R.rank r hr h.1
    have hm := mem_expK.mp hk.mem
    rw [h.2.1] at hm
    refine ⟨mem_allStk.mpr ⟨hm.1, hm.2.1⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(hg r hr h.1 h.2.1).mp h.2.2, hm.2.2.1, hm.2.2.2⟩
  · intro r hr r' hr' h h' he
    simp only [decide_eq_true_eq] at h h'
    exact RankOK.eq_of_lab D hr hr' h.1 h'.1 (R.rank r hr h.1) (R.rank r' hr' h'.1) he
  · intro S hS h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hmem : S ∈ expK P y K :=
      mem_expK.mpr ⟨(mem_allStk.mp hS).1, (mem_allStk.mp hS).2, h.2.1, h.2.2⟩
    obtain ⟨r, hr, hc, hk, rfl⟩ := R.ex D hmem
    refine ⟨r, hr, ?_, rfl⟩
    simp only [decide_eq_true_eq]
    exact ⟨hc, hk, (hg r hr hc hk).mpr h.1⟩

/-- The hypotheses on the homes of the stacks that begin on line `t`: they lie in the region,
on the correct side of the squares of their kind in row `t - 1`, and at most one stack of
each kind begins on `t`. -/
structure HomeOK (P : Plan) (L : List PRect) (home : Stk → Int) (t : Int) : Prop where
  reg : ∀ S, S.Valid P → first P S = t → region P (home S, t)
  ord : ∀ S, S.Valid P → first P S = t → ∀ r ∈ L, r.Covers (t - 1) → kindOf r = S.kind →
    (home S < r.x ↔ StkLt S (labOf P L r))
  one : ∀ S S', S.Valid P → S'.Valid P → first P S = t → first P S' = t → S.kind = S'.kind →
    S = S'

/-- The stacks that stand left of a column on line `t` form an initial part of the present
stacks of each kind. -/
theorem posLeft_prefix {P : Plan} (hP : Valid P) {L : List PRect} (D : RowDisj L) {t : Int}
    (R1 : RowOK P L (t - 1)) {home : Stk → Int} (H : HomeOK P L home t) (K : Kd) (Z : Int)
    (i j : Nat) (a b : Stk) (ha : (expK P t K)[i]? = some a) (hb : (expK P t K)[j]? = some b)
    (hij : i < j) (hgb : PosLeft P L home t b Z) : PosLeft P L home t a Z := by
  have hlt := (idx_lt_iff (expK_sorted P t K) ha hb).mp hij
  have ma := mem_expK.mp (List.mem_iff_getElem?.mpr ⟨i, ha⟩)
  have mb := mem_expK.mp (List.mem_iff_getElem?.mpr ⟨j, hb⟩)
  unfold PosLeft at hgb ⊢
  rcases (present_step hP a t).mp ma.2 with ⟨pa, _⟩ | ⟨va, fa⟩
  · obtain ⟨ra, hra, hca, -, hla⟩ := R1.ex D (mem_expK.mpr ⟨ma.1, pa⟩)
    have hka : (labOf P L ra).kind = kindOf ra := (R1.rank ra hra hca).kind
    rw [← hla, posAt_eq D R1 hra hca]
    rcases hgb with ⟨pb, hb'⟩ | ⟨fb, hb'⟩
    · obtain ⟨rb, hrb, hcb, -, hlb⟩ := R1.ex D (mem_expK.mpr ⟨mb.1, pb⟩)
      have hkb : (labOf P L rb).kind = kindOf rb := (R1.rank rb hrb hcb).kind
      rw [← hlb, posAt_eq D R1 hrb hcb] at hb'
      rw [← hla, ← hlb] at hlt
      have hk : kindOf ra = kindOf rb := by rw [← hka, ← hkb, hla, hlb, ma.1, mb.1]
      have := (RankOK.lt_iff D hra hrb hca hcb hk (R1.rank ra hra hca)
        (R1.rank rb hrb hcb)).mpr hlt
      exact Or.inl ⟨by rw [hla]; exact pa, by omega⟩
    · have hk : kindOf ra = b.kind := by rw [← hka, hla, ma.1, mb.1]
      have hno := H.ord b mb.2.1 fb ra hra hca hk
      rw [hla] at hno
      have : ¬ (home b < ra.x) := fun h => StkLt.asymm hlt (hno.mp h)
      exact Or.inl ⟨by rw [hla]; exact pa, by omega⟩
  · rcases hgb with ⟨pb, hb'⟩ | ⟨fb, hb'⟩
    · obtain ⟨rb, hrb, hcb, -, hlb⟩ := R1.ex D (mem_expK.mpr ⟨mb.1, pb⟩)
      have hkb : (labOf P L rb).kind = kindOf rb := (R1.rank rb hrb hcb).kind
      rw [← hlb, posAt_eq D R1 hrb hcb] at hb'
      have hk : kindOf rb = a.kind := by rw [← hkb, hlb, mb.1, ma.1]
      have := (H.ord a va fa rb hrb hcb hk).mpr (by rw [hlb]; exact hlt)
      exact Or.inr ⟨fa, by omega⟩
    · have := H.one a b va mb.2.1 fa fb (by rw [ma.1, mb.1])
      subst this
      exact absurd hlt (StkLt.irrefl _)

/-- **The position lemma.** On a line whose balance holds up to every separator, a square of
row `t` begins left of a separator `Z` exactly if its stack stands left of `Z` on `t`. -/
theorem position {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (R1 : RowOK P L (t - 1)) (R : RowOK P L t) {home : Stk → Int}
    {X0 : Int} (hX0 : ∀ r ∈ L, X0 < r.x)
    (hbal : ∀ X, Sep P L t X → X0 ≤ X → Balanced P L home t X0 X) (H : HomeOK P L home t)
    {Z : Int} (hZ : Sep P L t Z) (hZ0 : X0 ≤ Z) {r : PRect} (hr : r ∈ L) (hc : r.Covers t) :
    r.x < Z ↔ PosLeft P L home t (labOf P L r) Z := by
  have hg : ∀ r' ∈ L, r'.Covers (t - 1) → kindOf r' = kindOf r →
      (r'.x < Z ↔ decide (PosLeft P L home t (labOf P L r') Z) = true) := by
    intro r' hr' hc' _
    have hp := (R1.rank r' hr' hc').present
    rw [decide_eq_true_eq]
    unfold PosLeft
    rw [posAt_eq D R1 hr' hc']
    constructor
    · intro h; exact Or.inl ⟨hp, h⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · have := hp.2.1; omega
  have hgN : ∀ S, S.Valid P → first P S = t → S.kind = kindOf r →
      (home S < Z ↔ decide (PosLeft P L home t S Z) = true) := by
    intro S _ hf _
    rw [decide_eq_true_eq]
    unfold PosLeft
    constructor
    · intro h; exact Or.inr ⟨hf, h⟩
    · rintro (⟨hp, _⟩ | ⟨_, h⟩)
      · have := hp.2.1; omega
      · exact h
  have hcore := rank_core hP T D R1 hX0 (kindOf r) (hbal Z hZ hZ0) H.reg
    (fun S => decide (PosLeft P L home t S Z)) hg hgN
  have hstep := expK_step hP t (kindOf r) (fun S => decide (PosLeft P L home t S Z))
  have h1 := cntLeft_eq_count D R1 (kindOf r) Z (fun S => decide (PosLeft P L home t S Z)) hg
  have hcount : cntLeft L t (kindOf r) Z =
      (expK P t (kindOf r)).countP (fun S => decide (PosLeft P L home t S Z)) := by omega
  have hrk := R.rank r hr hc
  unfold RankOK at hrk
  have hcp := count_prefix (fun S => decide (PosLeft P L home t S Z))
    (fun i j a b ha hb hij hgb => by
      rw [decide_eq_true_eq] at hgb ⊢
      exact posLeft_prefix hP D R1 H (kindOf r) Z i j a b ha hb hij hgb) hrk
  rw [← hcount, decide_eq_true_eq] at hcp
  rw [← hcp]
  constructor
  · intro h; exact cntLeft_lt hr hc rfl h
  · intro h
    apply Classical.byContradiction
    intro hge
    have := cntLeft_mono L t (kindOf r) (show Z ≤ r.x by omega)
    omega

end Tiling.Sq3
