module

public import SquareTiling.FollowStk
import Lean.Elab.Tactic.Omega

/-!
# From the balance on a line to the labels of the next row

If the labels of the squares of row `t - 1` are correct (`RowOK`), the balance of line `t`
holds up to every separator, and every stack that begins on `t` has a home column in the region
that lies on the correct side of the squares of its kind in row `t - 1`, then every square
that crosses `t` keeps a correct label in row `t`, and row `t` has as many squares of each kind
as there are stacks of that kind present (`rowOK_step`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

instance (P : Plan) (S : Stk) : Decidable (S.Valid P) := by
  cases S <;> unfold Stk.Valid <;> infer_instance

instance (P : Plan) (S : Stk) (y : Int) : Decidable (Present P S y) := by
  unfold Present; infer_instance

/-- The labels of the squares of row `y` are correct. -/
structure RowOK (P : Plan) (L : List PRect) (y : Int) : Prop where
  cnt : ∀ K, cntRow L y K = (expK P y K).length
  rank : ∀ r ∈ L, r.Covers y → RankOK P L y r
  last : ∀ r ∈ L, r.Covers y → r.y + r.h ≤ last P (labOf P L r)

/-! ## Counting by a bijection -/

theorem nodup_map_of_inj {α β : Type} (f : α → β) :
    ∀ (l : List α), l.Nodup → (∀ a ∈ l, ∀ a' ∈ l, f a = f a' → a = a') → (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a l ih =>
    intro hl hinj
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem _ hx) y
      (List.mem_cons_of_mem _ hy) h)⟩
    intro hm
    obtain ⟨a', ha', he⟩ := List.mem_map.mp hm
    have := hinj a' (List.mem_cons_of_mem _ ha') a List.mem_cons_self he
    subst this
    exact hl.1 ha'

/-- Two predicates on lists without repetitions hold equally often if a map is a bijection
between the elements that satisfy them. -/
theorem countP_bij {α β : Type} (l1 : List α) (l2 : List β) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (p : α → Bool) (q : β → Bool) (f : α → β)
    (hf : ∀ a ∈ l1, p a = true → f a ∈ l2 ∧ q (f a) = true)
    (hinj : ∀ a ∈ l1, ∀ a' ∈ l1, p a = true → p a' = true → f a = f a' → a = a')
    (hsurj : ∀ b ∈ l2, q b = true → ∃ a ∈ l1, p a = true ∧ f a = b) :
    l1.countP p = l2.countP q := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter,
    ← List.length_map (f := f)]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup _ (h2.filter _)).mpr
  · intro b
    simp only [List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
      exact hf a ha hp
    · rintro ⟨hb, hq⟩
      obtain ⟨a, ha, hp, rfl⟩ := hsurj b hb hq
      exact ⟨a, ⟨ha, hp⟩, rfl⟩
  · apply nodup_map_of_inj f _ (h1.filter _)
    intro a ha a' ha' he
    rw [List.mem_filter] at ha ha'
    exact hinj a ha.1 a' ha'.1 ha.2 ha'.2 he

theorem countP_or_mem {α : Type} (L : List α) (p q s : α → Bool)
    (h : ∀ a ∈ L, p a = true ↔ q a = true ∨ s a = true)
    (hx : ∀ a ∈ L, ¬ (q a = true ∧ s a = true)) :
    L.countP p = L.countP q + L.countP s := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.countP_cons]
    rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      (fun b hb => hx b (List.mem_cons_of_mem _ hb))]
    have h1 := h a List.mem_cons_self
    have h2 := hx a List.mem_cons_self
    cases hp : p a <;> cases hq : q a <;> cases hs : s a <;> simp_all <;> omega

theorem allStk_nodup (P : Plan) (K : Kd) : (allStk P K).Nodup :=
  (allStk_sorted P K).imp (fun h e => by subst e; exact StkLt.irrefl _ h)

/-! ## Rows with correct labels -/

/-- Every stack present in a row with correct labels has a square in that row. -/
theorem RowOK.ex {P : Plan} {L : List PRect} {y : Int} (R : RowOK P L y) (D : RowDisj L)
    {K : Kd} {S : Stk} (hS : S ∈ expK P y K) :
    ∃ r ∈ L, r.Covers y ∧ kindOf r = K ∧ labOf P L r = S := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hS
  have hlt : i < cntRow L y K := by
    rw [R.cnt K]; exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨r, hr, hc, hk, hx⟩ := exists_rank D y K hlt
  have h := R.rank r hr hc
  unfold RankOK at h
  rw [hk, hx, hi] at h
  exact ⟨r, hr, hc, hk, (Option.some.inj h).symm⟩

/-- The stacks present in row `t`, counted with a predicate, against those of row `t - 1`. -/
theorem expK_step {P : Plan} (hP : Valid P) (t : Int) (K : Kd) (g : Stk → Bool) :
    (expK P t K).countP g + (allStk P K).countP (fun S => decide (Present P S (t - 1) ∧
        last P S = t) && g S) =
      (expK P (t - 1) K).countP g +
        (allStk P K).countP (fun S => decide (first P S = t) && g S) := by
  unfold expK
  rw [List.countP_filter, List.countP_filter]
  have key : ∀ S ∈ allStk P K,
      ((g S && decide (first P S ≤ t ∧ t < last P S)) = true ↔
        (decide (Present P S (t - 1) ∧ last P S ≠ t) && g S) = true ∨
          (decide (first P S = t) && g S) = true) ∧
      ((g S && decide (first P S ≤ t - 1 ∧ t - 1 < last P S)) = true ↔
        (decide (Present P S (t - 1) ∧ last P S ≠ t) && g S) = true ∨
          (decide (Present P S (t - 1) ∧ last P S = t) && g S) = true) := by
    intro S hS
    have hv := (mem_allStk.mp hS).2
    have hp := present_step hP S t
    unfold Present at hp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · constructor
      · rintro ⟨hg, h1, h2⟩
        rcases hp.mp ⟨hv, h1, h2⟩ with h | h
        · exact Or.inl ⟨h, hg⟩
        · exact Or.inr ⟨h.2, hg⟩
      · rintro (⟨h, hg⟩ | ⟨h, hg⟩)
        · have := hp.mpr (Or.inl h); exact ⟨hg, this.2.1, this.2.2⟩
        · have := hp.mpr (Or.inr ⟨hv, h⟩); exact ⟨hg, this.2.1, this.2.2⟩
    · constructor
      · rintro ⟨hg, h1, h2⟩
        by_cases hl : last P S = t
        · exact Or.inr ⟨⟨⟨hv, h1, h2⟩, hl⟩, hg⟩
        · exact Or.inl ⟨⟨⟨hv, h1, h2⟩, hl⟩, hg⟩
      · rintro (⟨⟨⟨_, h1, h2⟩, _⟩, hg⟩ | ⟨⟨⟨_, h1, h2⟩, _⟩, hg⟩)
        · exact ⟨hg, h1, h2⟩
        · exact ⟨hg, h1, h2⟩
  have e1 : (allStk P K).countP (fun S => g S && decide (first P S ≤ t ∧ t < last P S)) =
      (allStk P K).countP (fun S => decide (Present P S (t - 1) ∧ last P S ≠ t) && g S) +
      (allStk P K).countP (fun S => decide (first P S = t) && g S) := by
    apply countP_or_mem
    · intro S hS; exact (key S hS).1
    · intro S _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨_, h1, _⟩, _⟩, _⟩, h2, _⟩ := h
      omega
  have e2 : (allStk P K).countP (fun S => g S && decide (first P S ≤ t - 1 ∧ t - 1 < last P S)) =
      (allStk P K).countP (fun S => decide (Present P S (t - 1) ∧ last P S ≠ t) && g S) +
      (allStk P K).countP (fun S => decide (Present P S (t - 1) ∧ last P S = t) && g S) := by
    apply countP_or_mem
    · intro S hS; exact (key S hS).2
    · intro S _ h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨_, h1⟩, _⟩, ⟨_, h2⟩, _⟩ := h
      exact h1 h2
  omega

/-! ## The step from row `t - 1` to row `t` -/

theorem exists_right_bound (L : List PRect) : ∃ X, ∀ r ∈ L, r.x + r.w ≤ X := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨X, hX⟩ := ih
    refine ⟨if a.x + a.w ≤ X then X else a.x + a.w, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · split <;> omega
    · have := hX r hr
      split <;> omega

theorem aux_i1 {y t x X X0 : Int} {h : Nat} {k : Prop} (hh : 1 ≤ h) (hx : X0 < x) :
    ((y ≤ t ∧ t < y + h) ∧ k ∧ x < X) ↔
      (((y ≤ t - 1 ∧ t - 1 < y + h) ∧ (y ≤ t ∧ t < y + h) ∧ k ∧ x < X) ∨
        (y = t ∧ k ∧ X0 ≤ x ∧ x < X)) := by
  by_cases hk : k <;> simp only [hk, true_and, false_and, and_false, or_false] <;> omega

theorem aux_e1 {y t x X : Int} {h : Nat} {k : Prop} :
    ((y ≤ t - 1 ∧ t - 1 < y + h) ∧ k ∧ x < X) ↔
      (((y ≤ t - 1 ∧ t - 1 < y + h) ∧ (y ≤ t ∧ t < y + h) ∧ k ∧ x < X) ∨
        ((y ≤ t - 1 ∧ t - 1 < y + h) ∧ y + h = t ∧ k ∧ x < X)) := by
  by_cases hk : k <;> simp only [hk, true_and, false_and, and_false, or_false] <;> omega

/-- The counting identity behind the step: squares left of a separator `X`, against stacks
selected by `g`, where `g` selects exactly the stacks whose squares in row `t - 1` or whose
homes lie left of `X`. -/
theorem rank_core {P : Plan} (_hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (R : RowOK P L (t - 1)) {home : Stk → Int} {X0 : Int}
    (hX0 : ∀ r ∈ L, X0 < r.x) (K : Kd) {X : Int} (hbal : Balanced P L home t X0 X)
    (hreg : ∀ S, S.Valid P → first P S = t → region P (home S, t)) (g : Stk → Bool)
    (hg : ∀ r ∈ L, r.Covers (t - 1) → kindOf r = K → (r.x < X ↔ g (labOf P L r) = true))
    (hgN : ∀ S, S.Valid P → first P S = t → S.kind = K → (home S < X ↔ g S = true)) :
    cntLeft L t K X + (allStk P K).countP (fun S => decide (Present P S (t - 1) ∧
        last P S = t) && g S) =
      cntLeft L (t - 1) K X + (allStk P K).countP (fun S => decide (first P S = t) && g S) := by
  have hh : ∀ r ∈ L, 1 ≤ r.h := fun r hr => by have := T.height_pos hr; omega
  -- rows `t` and `t - 1`
  have i1 : cntLeft L t K X = L.countP (fun r => decide (r.Covers (t - 1) ∧ r.Covers t ∧
      kindOf r = K ∧ r.x < X)) + cB L t K X0 X := by
    unfold cntLeft cB
    apply countP_or_mem
    · intro r hr
      unfold PRect.Covers
      simp only [decide_eq_true_eq]
      exact aux_i1 (hh r hr) (hX0 r hr)
    · intro r _ h
      simp only [decide_eq_true_eq] at h
      unfold PRect.Covers at h
      omega
  have i2 : cntLeft L (t - 1) K X = L.countP (fun r => decide (r.Covers (t - 1) ∧ r.Covers t ∧
      kindOf r = K ∧ r.x < X)) + cE P L t K X0 X + L.countP (fun r => decide (r.Covers (t - 1) ∧
      kindOf r = K ∧ last P (labOf P L r) = t ∧ r.x < X)) := by
    have e1 : cntLeft L (t - 1) K X = L.countP (fun r => decide (r.Covers (t - 1) ∧ r.Covers t ∧
        kindOf r = K ∧ r.x < X)) + L.countP (fun r => decide (r.Covers (t - 1) ∧
        r.y + r.h = t ∧ kindOf r = K ∧ r.x < X)) := by
      unfold cntLeft
      apply countP_or_mem
      · intro r _
        unfold PRect.Covers
        simp only [decide_eq_true_eq]
        exact aux_e1
      · intro r _ h
        simp only [decide_eq_true_eq] at h
        unfold PRect.Covers at h
        omega
    have e2 : L.countP (fun r => decide (r.Covers (t - 1) ∧ r.y + r.h = t ∧ kindOf r = K ∧
        r.x < X)) = cE P L t K X0 X + L.countP (fun r => decide (r.Covers (t - 1) ∧
        kindOf r = K ∧ last P (labOf P L r) = t ∧ r.x < X)) := by
      unfold cE
      apply countP_or_mem
      · intro r hr
        have hl := R.last r hr
        have := hX0 r hr
        unfold PRect.Covers at hl ⊢
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          by_cases hs : last P (labOf P L r) = t
          · exact Or.inr ⟨h1, h3, hs, h4⟩
          · exact Or.inl ⟨h1, h2, h3, hs, by omega, h4⟩
        · rintro (⟨h1, h2, h3, _, _, h6⟩ | ⟨h1, h3, h5, h6⟩)
          · exact ⟨h1, h2, h3, h6⟩
          · have := hl ⟨h1.1, h1.2⟩
            exact ⟨h1, by omega, h3, h6⟩
      · intro r _ h
        simp only [decide_eq_true_eq] at h
        exact h.1.2.2.2.1 h.2.2.2.1
    omega
  -- the stacks that end on `t`, by their squares in row `t - 1`
  have i3 : L.countP (fun r => decide (r.Covers (t - 1) ∧ kindOf r = K ∧
      last P (labOf P L r) = t ∧ r.x < X)) = (allStk P K).countP (fun S =>
        decide (Present P S (t - 1) ∧ last P S = t) && g S) := by
    apply countP_bij L (allStk P K) D.nodup (allStk_nodup P K) _ _ (labOf P L)
    · intro r hr h
      simp only [decide_eq_true_eq] at h
      have hk := R.rank r hr h.1
      have hm := mem_expK.mp hk.mem
      rw [h.2.1] at hm
      refine ⟨mem_allStk.mpr ⟨hm.1, hm.2.1⟩, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hm.2, h.2.2.1⟩, (hg r hr h.1 h.2.1).mp h.2.2.2⟩
    · intro r hr r' hr' h h' he
      simp only [decide_eq_true_eq] at h h'
      exact RankOK.eq_of_lab D hr hr' h.1 h'.1 (R.rank r hr h.1) (R.rank r' hr' h'.1) he
    · intro S hS h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hmem : S ∈ expK P (t - 1) K := mem_expK.mpr ⟨(mem_allStk.mp hS).1, h.1.1⟩
      obtain ⟨r, hr, hc, hk, rfl⟩ := R.ex D hmem
      refine ⟨r, hr, ?_, rfl⟩
      simp only [decide_eq_true_eq]
      exact ⟨hc, hk, h.1.2, (hg r hr hc hk).mpr h.2⟩
  -- the stacks that begin on `t`, by their homes
  have i4 : cN P home t K X0 X = (allStk P K).countP (fun S => decide (first P S = t) && g S) := by
    unfold cN
    apply List.countP_congr
    intro S hS
    have hv := mem_allStk.mp hS
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, (hgN S hv.2 h1 hv.1).mp h3⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨r, hr, ⟨hx1, _⟩, _⟩ := T.rect_of_mem (hreg S hv.2 h1)
      have := hX0 r hr
      exact ⟨h1, by omega, (hgN S hv.2 h1 hv.1).mpr h2⟩
  have i5 := hbal K
  omega

/-- **The step of the labels.** From correct labels in row `t - 1`, the balance of line `t` up
to every separator, and homes of the new stacks in the region on the correct sides, every
square that crosses `t` has a correct label in row `t`, and row `t` has as many squares of
each kind as there are present stacks of that kind. -/
theorem rowOK_step {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (R : RowOK P L (t - 1)) {home : Stk → Int} {X0 : Int}
    (hX0 : ∀ r ∈ L, X0 < r.x)
    (hbal : ∀ X, Sep P L t X → X0 ≤ X → Balanced P L home t X0 X)
    (hreg : ∀ S, S.Valid P → first P S = t → region P (home S, t))
    (hord : ∀ S, S.Valid P → first P S = t → ∀ r ∈ L, r.Covers (t - 1) → kindOf r = S.kind →
      (home S < r.x ↔ StkLt S (labOf P L r))) :
    (∀ K, cntRow L t K = (expK P t K).length) ∧
      (∀ c ∈ L, c.Covers (t - 1) → c.Covers t → RankOK P L t c) := by
  constructor
  · intro K
    obtain ⟨X1, hX1⟩ := exists_right_bound L
    obtain ⟨X2, hX2, hle⟩ : ∃ X2, (∀ r ∈ L, r.x + r.w ≤ X2) ∧ X0 ≤ X2 := by
      refine ⟨if X0 ≤ X1 then X1 else X0, ?_, ?_⟩
      · intro r hr
        have := hX1 r hr
        split <;> omega
      · split <;> omega
    have hsep : Sep P L t X2 := by
      right
      constructor <;> intro h <;> obtain ⟨r, hr, ⟨_, h2⟩, _⟩ := T.rect_of_mem h <;>
        have := hX2 r hr <;> omega
    have hc := rank_core hP T D R hX0 K (hbal X2 hsep hle) hreg (fun _ => true)
      (fun r hr _ _ => by have := hX2 r hr; have := D.wpos r hr; simp; omega)
      (fun S hv hf _ => by
        obtain ⟨r, hr, ⟨_, h2⟩, _⟩ := T.rect_of_mem (hreg S hv hf)
        have := hX2 r hr
        simp
        omega)
    have he := expK_step hP t K (fun _ => true)
    rw [cntLeft_full (fun r hr => by have := hX2 r hr; have := D.wpos r hr; omega),
      cntLeft_full (fun r hr => by have := hX2 r hr; have := D.wpos r hr; omega), R.cnt K] at hc
    simp only [List.countP_true] at he
    omega
  · intro c hc h1 h2
    have hk := R.rank c hc h1
    have hpres : Present P (labOf P L c) t := by
      have hl := R.last c hc h1
      unfold PRect.Covers at h2
      exact (present_step hP _ t).mpr (Or.inl ⟨hk.present, by omega⟩)
    have hmem : labOf P L c ∈ expK P t (kindOf c) := mem_expK.mpr ⟨hk.kind, hpres⟩
    have hcore := rank_core hP T D R hX0 (kindOf c)
      (hbal c.x (Or.inl ⟨c, hc, h1, h2, Int.le_refl _, by have := D.wpos c hc; omega⟩)
        (Int.le_of_lt (hX0 c hc))) hreg (fun S => decide (StkLt S (labOf P L c)))
      (fun r hr hr1 hrk => by
        simp only [decide_eq_true_eq]
        exact RankOK.lt_iff D hr hc hr1 h1 hrk (R.rank r hr hr1) hk)
      (fun S hv hf hSk => by
        simp only [decide_eq_true_eq]
        exact hord S hv hf c hc h1 (by rw [hSk]))
    have he := expK_step hP t (kindOf c) (fun S => decide (StkLt S (labOf P L c)))
    have hi := idx_count (expK_sorted P (t - 1) (kindOf c)) hk
    have hg := get_count (expK_sorted P t (kindOf c)) hmem
    unfold RankOK
    have : (expK P t (kindOf c)).countP (fun S => decide (StkLt S (labOf P L c))) =
        cntLeft L t (kindOf c) c.x := by omega
    rw [this] at hg
    exact hg

end Tiling.Sq3
