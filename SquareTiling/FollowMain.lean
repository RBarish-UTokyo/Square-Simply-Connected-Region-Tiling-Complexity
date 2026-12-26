module

public import SquareTiling.FollowBot
public import SquareTiling.FollowSplit
import Lean.Elab.Tactic.Omega

/-!
# Every tiling follows the stacks

Going down the lines, the invariant holds in every row (`inv_all`): above all squares and
stacks it holds trivially, and the step from row `t - 1` to row `t` is `LineCtx.next`, given the
conditions on joins and splits. Labeling every square by the stack of its rank in its first
row then follows the stacks (`follows_of_inv`): the fields come from the invariant of the rows,
from the position lemma of the lines, and from the lemmas on the first and last rows of storage
stacks and signals. A tiling may list a square twice; the labels of a list without repetitions
with the same members serve (`dedupL`).

The main theorem is `follows_of_tiling` (with `JoinOK` and `SplitOK` from `joinOK_holds` and
`splitOK_holds`), in the form `follows_of_tiling_of` for given conditions on joins and splits.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## Lists without repetitions -/

/-- The list without repetitions with the same members. -/
def dedupL : List PRect → List PRect
  | [] => []
  | a :: l => if a ∈ l then dedupL l else a :: dedupL l

theorem mem_dedupL : ∀ (l : List PRect) (a : PRect), a ∈ dedupL l ↔ a ∈ l := by
  intro l
  induction l with
  | nil => intro a; simp [dedupL]
  | cons b l ih =>
    intro a
    unfold dedupL
    by_cases hb : b ∈ l
    · rw [ite_eq_left hb, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact hb
        · exact h
    · rw [ite_eq_right hb, List.mem_cons, List.mem_cons, ih]

theorem nodup_dedupL : ∀ (l : List PRect), (dedupL l).Nodup := by
  intro l
  induction l with
  | nil => simp [dedupL]
  | cons b l ih =>
    unfold dedupL
    by_cases hb : b ∈ l
    · rw [ite_eq_left hb]; exact ih
    · rw [ite_eq_right hb, List.nodup_cons, mem_dedupL]
      exact ⟨hb, ih⟩

/-- A tiling gives a tiling by the list without repetitions. -/
theorem Tiles.dedup {S : Cell → Prop} {l : List PRect} (T : Tiles S l) : Tiles S (dedupL l) where
  size := fun r hr => T.size r ((mem_dedupL l r).mp hr)
  inside := fun r hr => T.inside r ((mem_dedupL l r).mp hr)
  cover := fun c hc => by
    obtain ⟨r, hr, hm⟩ := T.cover c hc
    exact ⟨r, (mem_dedupL l r).mpr hr, hm⟩
  uniq := fun r hr r' hr' => T.uniq r ((mem_dedupL l r).mp hr) r' ((mem_dedupL l r').mp hr')

/-- A labeling that follows the stacks for a list follows them for every list with the same
members. -/
theorem Follows.of_mem {P : Plan} {L L' : List PRect} {lab : PRect → Stk}
    (hm : ∀ r, r ∈ L' ↔ r ∈ L) (F : Follows P L lab) : Follows P L' lab where
  kind := fun r hr => F.kind r ((hm r).mp hr)
  valid := fun r hr => F.valid r ((hm r).mp hr)
  line := fun r hr => F.line r ((hm r).mp hr)
  ex := fun S y h => by
    obtain ⟨r, hr, h1, h2⟩ := F.ex S y h
    exact ⟨r, (hm r).mpr hr, h1, h2⟩
  uniq := fun r hr r' hr' => F.uniq r ((hm r).mp hr) r' ((hm r').mp hr')
  order := fun r hr r' hr' => F.order r ((hm r).mp hr) r' ((hm r').mp hr')
  main := fun r hr => F.main r ((hm r).mp hr)
  upper := fun r hr => F.upper r ((hm r).mp hr)
  lower := fun r hr => F.lower r ((hm r).mp hr)
  block := fun r hr r' hr' c hc => F.block r ((hm r).mp hr) r' ((hm r').mp hr') c ((hm c).mp hc)
  between := fun r hr r' hr' => F.between r ((hm r).mp hr) r' ((hm r').mp hr')
  topF := fun r hr r' hr' => F.topF r ((hm r).mp hr) r' ((hm r').mp hr')
  botF := fun r hr r' hr' => F.botF r ((hm r).mp hr) r' ((hm r').mp hr')
  entryLeft := fun r hr => F.entryLeft r ((hm r).mp hr)
  exitRight := fun r hr => F.exitRight r ((hm r).mp hr)

/-! ## The invariant in every row -/

/-- The first line of every stack lies at or below line `0`. -/
theorem first_nonneg {P : Plan} {S : Stk} (hv : S.Valid P) : 0 ≤ first P S := by
  cases S with
  | a k =>
    have hk : k < nSigs P := hv
    have := sig_level_ge (sigAt_mem P hk)
    show 0 ≤ (sigAt P k).entry
    unfold Signal.entry
    omega
  | c j =>
    have hj : j < nBits P := hv
    rw [first_storage P hj]
    omega
  | b n =>
    have hn : n + 1 < 7 * nBits P := hv
    show 0 ≤ firstB P n
    unfold firstB
    split
    · unfold joinLine
      omega
    · rw [upperTop_eq]
      have := slot_bounds (n % 7) (by omega)
      omega

/-- Above all squares and above line `0`, the invariant holds trivially. -/
theorem inv_low {P : Plan} {L : List PRect} {y : Int} (hy : ∀ r ∈ L, y < r.y) (hy0 : y < 0) :
    Inv P L y := by
  have hnc : ∀ r ∈ L, ¬ r.Covers y := fun r hr hc => by
    have := hy r hr; unfold PRect.Covers at hc; omega
  refine ⟨⟨?_, fun r hr hc => (hnc r hr hc).elim, fun r hr hc => (hnc r hr hc).elim⟩,
    fun r hr hc => (hnc r hr hc).elim, fun r hr hc => (hnc r hr hc).elim,
    fun r hr _ _ hc _ => (hnc r hr hc).elim, fun r hr hc => (hnc r hr hc).elim⟩
  intro K
  have h1 : cntRow L y K = 0 := by
    unfold cntRow
    rw [List.countP_eq_zero]
    intro r hr h
    simp only [decide_eq_true_eq] at h
    exact hnc r hr h.1
  have h2 : expK P y K = [] := by
    unfold expK
    rw [List.filter_eq_nil_iff]
    intro S hS h
    simp only [decide_eq_true_eq] at h
    have := first_nonneg (mem_allStk.mp hS).2
    omega
  rw [h1, h2]
  rfl

theorem exists_top_bound (L : List PRect) : ∃ y : Int, (∀ r ∈ L, y < r.y) ∧ y < 0 := by
  induction L with
  | nil => exact ⟨-1, by simp, by omega⟩
  | cons a L ih =>
    obtain ⟨y, h1, h2⟩ := ih
    refine ⟨if y < a.y then y else a.y - 1, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · split <;> omega
      · have := h1 r hr; split <;> omega
    · split <;> omega

/-- **The invariant holds in every row.** -/
theorem inv_all {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) (hJ : ∀ t, JoinOK P L t) (hS : ∀ t, SplitOK P L t) : ∀ y, Inv P L y := by
  obtain ⟨y0, h1, h2⟩ := exists_top_bound L
  have hstep : ∀ n : Nat, Inv P L (y0 + n) := by
    intro n
    induction n with
    | zero => rw [Int.ofNat_zero, Int.add_zero]; exact inv_low h1 h2
    | succ n ih =>
      have e : y0 + ((n + 1 : Nat) : Int) - 1 = y0 + n := by omega
      have I : Inv P L (y0 + ((n + 1 : Nat) : Int) - 1) := by rw [e]; exact ih
      exact (lineCtx hP T D I (hJ _) (hS _)).next (hS _)
  intro y
  by_cases hy : y ≤ y0
  · exact inv_low (fun r hr => by have := h1 r hr; omega) (by omega)
  · have e : y = y0 + ((y - y0).toNat : Int) := by omega
    rw [e]
    exact hstep _

/-! ## Following the stacks -/

/-- **The labels by rank follow the stacks.** -/
theorem follows_of_inv {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) (Iall : ∀ y, Inv P L y) (Cl : ∀ t, LineCtx P L t) :
    Follows P L (labOf P L) where
  kind := fun r hr => by
    have hc : r.Covers r.y := by unfold PRect.Covers; have := T.height_pos hr; omega
    exact ((Iall r.y).row.rank r hr hc).kind.symm
  valid := fun r hr => by
    have hc : r.Covers r.y := by unfold PRect.Covers; have := T.height_pos hr; omega
    exact ((Iall r.y).row.rank r hr hc).present.1
  line := fun r hr => by
    have hc : r.Covers r.y := by unfold PRect.Covers; have := T.height_pos hr; omega
    exact ⟨(Iall r.y).line r hr hc, (Iall r.y).row.last r hr hc⟩
  ex := fun S y h => by
    obtain ⟨r, hr, hc, -, hl⟩ := (Iall y).row.ex D (K := S.kind) (mem_expK.mpr ⟨rfl, h⟩)
    exact ⟨r, hr, hc, hl⟩
  uniq := fun r hr r' hr' y h1 h2 he =>
    RankOK.eq_of_lab D hr hr' h1 h2 ((Iall y).row.rank r hr h1) ((Iall y).row.rank r' hr' h2) he
  order := fun r hr r' hr' y h1 h2 hlt => by
    have hk : kindOf r = kindOf r' := by
      rw [← ((Iall y).row.rank r hr h1).kind, ← ((Iall y).row.rank r' hr' h2).kind]
      exact StkLt.kind hlt
    exact (RankOK.lt_iff D hr hr' h1 h2 hk ((Iall y).row.rank r hr h1)
      ((Iall y).row.rank r' hr' h2)).mpr hlt
  main := fun r hr y hc => ((Iall y).loc r hr hc).1
  upper := fun r hr y hc => ((Iall y).loc r hr hc).2.1
  lower := fun r hr y hc => ((Iall y).loc r hr hc).2.2
  block := by
    intro r hr r' hr' c hc he hl hc1 hc2
    generalize ht : r'.y = t at hc1 hc2 he
    have C := Cl t
    have hr'c : r'.Covers t := by
      unfold PRect.Covers; have := T.height_pos hr'; omega
    have hrc : r.Covers (t - 1) := by
      unfold PRect.Covers; have := T.height_pos hr; omega
    have hrn : ¬ r.Covers t := by unfold PRect.Covers; omega
    have hr'n : ¬ r'.Covers (t - 1) := by unfold PRect.Covers; omega
    have hsep := C.sep_of_cross hc hc1 hc2
    have hpos := C.pos hsep hr' hr'c
    have hpa : posAt P L (t - 1) (labOf P L r) = r.x := posAt_eq D C.inv.row hr hrc
    have hp1 : Present P (labOf P L r) (t - 1) := (C.inv.row.rank r hr hrc).present
    have hfl : first P (labOf P L r) ≤ t - 1 := hp1.2.1
    rw [← hl] at hpos
    unfold PosLeft at hpos
    rw [hpa] at hpos
    have key : r'.x < c.x ↔ r.x < c.x := by
      rw [hpos]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · omega
      · intro h; exact Or.inl ⟨hp1, h⟩
    have hne1 : c ≠ r := fun h => hrn (h ▸ hc2)
    have hne2 : c ≠ r' := fun h => hr'n (h ▸ hc1)
    have d1 := D.disj c hc r hr (t - 1) hc1 hrc hne1
    have d2 := D.disj c hc r' hr' t hc2 hr'c hne2
    have w1 := D.wpos c hc
    have w2 := D.wpos r hr
    have w3 := D.wpos r' hr'
    constructor
    · intro h
      by_cases h' : c.x < r'.x
      · exact h'
      · exfalso
        have : r'.x < c.x := by omega
        have := key.mp this
        omega
    · intro h
      by_cases h' : c.x < r.x
      · exact h'
      · exfalso
        have : r.x < c.x := by omega
        have := key.mpr this
        omega
  between := fun r hr r' hr' y j q h1 h2 hl hl' hq => (Iall y).betw r hr r' hr' h1 h2 j q hl hl' hq
  topF := fun r hr r' hr' j q h1 h2 hl hl' hq => top_mid hP (Iall _) hr hr' rfl h1 h2 hl hl' hq
  botF := fun r hr r' hr' j q h1 h2 hl hl' hq => bot_mid hP T D (Iall _) hr hr' rfl h1 h2 hl hl' hq
  entryLeft := fun r hr k hl hy => entry_left hP T D Iall hr hl hy
  exitRight := fun r hr k hl hy => exit_right hP T D Iall hr hl hy

/-- **Every tiling follows the stacks**, given the conditions on joins and splits. -/
theorem follows_of_tiling_of
    (hjoin : ∀ (P : Plan) (L : List PRect) (t : Int), Valid P → Tiles (region P) L →
      JoinOK P L t)
    (hsplit : ∀ (P : Plan) (L : List PRect) (t : Int), Valid P → Tiles (region P) L →
      SplitOK P L t)
    {P : Plan} (hP : Valid P) {placed : List PRect} (T : Tiles (region P) placed) :
    ∃ lab, Follows P placed lab := by
  have T' := T.dedup
  have D := RowDisj.of_tiles T' (nodup_dedupL placed)
  have hJ : ∀ t, JoinOK P (dedupL placed) t := fun t => hjoin P _ t hP T'
  have hS : ∀ t, SplitOK P (dedupL placed) t := fun t => hsplit P _ t hP T'
  have Iall := inv_all hP T' D hJ hS
  have Cl : ∀ t, LineCtx P (dedupL placed) t := fun t => lineCtx hP T' D (Iall (t - 1)) (hJ t) (hS t)
  exact ⟨_, (follows_of_inv hP T' D Iall Cl).of_mem (fun r => (mem_dedupL placed r).symm)⟩

/-- **Every tiling of the region of a valid plan follows the stacks.** -/
theorem follows_of_tiling {P : Plan} (hP : Valid P) {placed : List PRect}
    (T : Tiles (region P) placed) : ∃ lab, Follows P placed lab :=
  follows_of_tiling_of (fun P L t hP T => joinOK_holds P L t hP T)
    (fun P L t hP T => splitOK_holds P L t hP T) hP T

/-- Every tiling of the region of a valid plan by the three squares follows the stacks. -/
theorem follows_of_rect_tiling {P : Plan} (hP : Valid P) {placed : List PRect}
    (h : IsRectTiling threeSquares (region P) placed) : ∃ lab, Follows P placed lab :=
  follows_of_tiling hP (Tiles.of_isRectTiling h)

end Tiling.Sq3
