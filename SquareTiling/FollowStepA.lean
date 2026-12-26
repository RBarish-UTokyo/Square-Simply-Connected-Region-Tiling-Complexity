module

public import SquareTiling.FollowHomeOK
import Lean.Elab.Tactic.Omega

/-!
# The labels of the next row

The first and the last line of every prescribed stack are lines of the stack (`first_phase`,
`last_phase`). On a line `t` whose balance holds up to every separator and whose new stacks have
correct homes (`LineCtx`), the squares of row `t` have correct labels (`LineCtx.rowOK`), every
square that begins on `t` begins on a line of its stack (`LineCtx.line`), and the position
lemma holds for every separator (`LineCtx.pos`).
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## First and last lines are lines -/

theorem cls_creator {P : Plan} {j : Nat} (hj : j < nBits P) :
    cls P j = tagAt P (creator P j) := by
  obtain ⟨c1, c2, c3⟩ := creator_spec P hj
  exact cls_eq_tag P _ j c1 c2 c3

theorem cls_remover {P : Plan} (hP : Valid P) {j : Nat} (hj : j < nBits P) :
    cls P j + tagAt P (remover P j) = 1 := by
  obtain ⟨r1, r2, r3⟩ := remover_spec P hP hj
  exact hP.classes _ j r1 r2 r3

theorem storage_first_aux (c τ j : Nat) (_hτ : τ ≤ 1) :
    (((170 * (6 * c + τ) : Nat) + 20 : Int) * 2126 + 57402 * j + 57467 -
      (57402 * j + 18387 + 340 * τ)) % 680 = 0 := by
  refine Int.emod_eq_zero_of_dvd ⟨3189 * (c : Int) + 531 * (τ : Int) + 120, ?_⟩
  omega

theorem storage_last_aux (r τ κ j : Nat) (_hτ : τ ≤ 1) (h : κ + τ = 1) :
    (((170 * (6 * r + τ) : Nat) + 423 : Int) * 2126 + 57402 * j + 29 -
      (57402 * j + 18387 + 340 * κ)) % 680 = 0 := by
  refine Int.emod_eq_zero_of_dvd
    ⟨531 * (6 * (r : Int) + (τ : Int)) + 3 * (r : Int) + (τ : Int) + 1295, ?_⟩
  omega

/-- The first line of a stack is a line of it. -/
theorem first_phase {P : Plan} {S : Stk} (hS : S.Valid P) :
    (first P S - phase P S) % (S.kind.height : Int) = 0 := by
  cases S with
  | a k =>
    simp only [first, phase, Stk.kind, Kd.height, Signal.entry]
    refine Int.emod_eq_zero_of_dvd
      ⟨78 * ((sigAt P k).level : Int) + 2126 * ((sigAt P k).lo : Int) - 1, ?_⟩
    omega
  | c j =>
    have hj : j < nBits P := hS
    rw [first_storage P hj]
    simp only [phase, Stk.kind, Kd.height]
    rw [cls_creator hj]
    unfold base
    exact storage_first_aux _ _ j (tagAt_le P _)
  | b n =>
    have hn : n + 1 < 7 * nBits P := hS
    obtain ⟨j, q, rfl, hq⟩ : ∃ j q, n = 7 * j + q ∧ q < 7 := ⟨n / 7, n % 7, by omega, by omega⟩
    have hj : j < nBits P := by omega
    have hh : ((Stk.b (7 * j + q)).kind.height : Int) = 2126 := rfl
    rw [hh]
    by_cases h5 : q ≤ 5
    · rw [first_marker P hj h5, phase_marker P h5]
      omega
    · have h6 : q = 6 := by omega
      subst h6
      obtain ⟨d1, d2⟩ := bridge_div j
      have hph : phase P (.b (7 * j + 6)) = 57402 * (j : Int) + 57348 := by
        show 57402 * (((7 * j + 6) / 7 : Nat) : Int) + dq ((7 * j + 6) % 7) = _
        rw [d1, d2]; rfl
      have hf : first P (.b (7 * j + 6)) = firstB P (7 * j + 6) := rfl
      rw [hph, hf]
      unfold firstB
      rw [d1, d2]
      by_cases hb : creator P (j + 1) ≠ creator P j
      · rw [ite_eq_left ⟨rfl, hb⟩]
        have hj1 : j + 1 < nBits P := by omega
        obtain ⟨e1, e2, e3⟩ := creator_spec P hj1
        obtain ⟨f1, f2, f3⟩ := creator_spec P hj
        have hR : Rb P (creator P (j + 1)) = j + 1 := by
          apply Nat.le_antisymm e2
          apply Nat.le_of_not_lt
          intro hlt
          exact hb (creator_eq P e1 (by omega) (by omega)).symm
        unfold joinLine
        rw [hR]
        refine Int.emod_eq_zero_of_dvd ⟨(base P (creator P (j + 1)) : Int) + 219, ?_⟩
        omega
      · rw [ite_eq_right (fun h => hb h.2)]
        have := ce_add P hj
        rw [upperTop_eq]
        have hs : slotTop 6 = 57348 := rfl
        rw [hs]
        refine Int.emod_eq_zero_of_dvd ⟨(base P (creator P j) : Int) + 20, ?_⟩
        omega

/-- The last line of a stack is a line of it. -/
theorem last_phase {P : Plan} (hP : Valid P) {S : Stk} (hS : S.Valid P) :
    (last P S - phase P S) % (S.kind.height : Int) = 0 := by
  cases S with
  | a k =>
    simp only [last, phase, Stk.kind, Kd.height, Signal.exit]
    refine Int.emod_eq_zero_of_dvd
      ⟨78 * ((sigAt P k).level : Int) + 2126 * ((sigAt P k).allow : Int) +
        2126 * ((sigAt P k).hi : Int) - 3, ?_⟩
    omega
  | c j =>
    have hj : j < nBits P := hS
    rw [last_storage P hP hj]
    simp only [phase, Stk.kind, Kd.height]
    unfold base
    exact storage_last_aux _ _ _ j (tagAt_le P _) (cls_remover hP hj)
  | b n =>
    have hn : n + 1 < 7 * nBits P := hS
    obtain ⟨j, q, rfl, hq⟩ : ∃ j q, n = 7 * j + q ∧ q < 7 := ⟨n / 7, n % 7, by omega, by omega⟩
    have hj : j < nBits P := by omega
    have hh : ((Stk.b (7 * j + q)).kind.height : Int) = 2126 := rfl
    rw [hh]
    by_cases h5 : q ≤ 5
    · rw [last_marker P hP hj h5, phase_marker P h5]
      omega
    · have h6 : q = 6 := by omega
      subst h6
      obtain ⟨d1, d2⟩ := bridge_div j
      have hph : phase P (.b (7 * j + 6)) = 57402 * (j : Int) + 57348 := by
        show 57402 * (((7 * j + 6) / 7 : Nat) : Int) + dq ((7 * j + 6) % 7) = _
        rw [d1, d2]; rfl
      have hf : last P (.b (7 * j + 6)) = lastB P (7 * j + 6) := rfl
      rw [hph, hf, lastB_bridge]
      unfold splitLine
      refine Int.emod_eq_zero_of_dvd
        ⟨(base P (remover P j) : Int) + 313 + 27 * ((Lb P (remover P j + 1) : Int) - j), ?_⟩
      omega

/-- A line of a stack below another one lies at least one height below it. -/
theorem line_gap {t l p : Int} {K : Kd} (h1 : (t - p) % (K.height : Int) = 0)
    (h2 : (l - p) % (K.height : Int) = 0) (hlt : t < l) : t + K.height ≤ l := by
  cases K <;> simp only [Kd.height] at h1 h2 ⊢ <;> omega

/-! ## The context of a line -/

/-- The facts available on line `t` for the step from row `t - 1` to row `t`: the invariant of
row `t - 1`, correct homes of the new stacks, and the balance from every column left of all
squares up to every separator. -/
structure LineCtx (P : Plan) (L : List PRect) (t : Int) : Prop where
  valid : Valid P
  tiles : Tiles (region P) L
  disj : RowDisj L
  inv : Inv P L (t - 1)
  homeOK : HomeOK P L (home P) t
  bal : ∀ X0 : Int, (∀ r ∈ L, X0 < r.x) → ∀ X, Sep P L t X → X0 ≤ X →
    Balanced P L (home P) t X0 X

/-- The context of a line, from the conditions on joins and splits. -/
theorem lineCtx {P : Plan} (hP : Valid P) {L : List PRect} (T : Tiles (region P) L)
    (D : RowDisj L) {t : Int} (I : Inv P L (t - 1)) (hJ : JoinOK P L t) (hS : SplitOK P L t) :
    LineCtx P L t :=
  ⟨hP, T, D, I, homeOK hP D I,
    fun _ hX0 => balance_all hP T D I (homeOK hP D I) hJ hS hX0⟩

namespace LineCtx

variable {P : Plan} {L : List PRect} {t : Int}

theorem lower_bound (L : List PRect) (Z : Int) : ∃ X0 : Int, (∀ r ∈ L, X0 < r.x) ∧ X0 ≤ Z := by
  obtain ⟨X, hX⟩ := exists_lower_bound L
  refine ⟨if X ≤ Z then X - 1 else Z - 1, ?_, ?_⟩
  · intro r hr; have := hX r hr; split <;> omega
  · split <;> omega

/-- The counts of row `t` and the labels of the squares that cross `t`. -/
theorem step (C : LineCtx P L t) :
    (∀ K, cntRow L t K = (expK P t K).length) ∧
      (∀ c ∈ L, c.Covers (t - 1) → c.Covers t → RankOK P L t c) := by
  obtain ⟨X0, hX0, -⟩ := lower_bound L 0
  exact rowOK_step C.valid C.tiles C.disj C.inv.row hX0 (C.bal X0 hX0) C.homeOK.reg
    C.homeOK.ord

/-- The labels of all squares of row `t` are correct. -/
theorem rank (C : LineCtx P L t) : ∀ r ∈ L, r.Covers t → RankOK P L t r := by
  intro r hr hc
  by_cases h1 : r.Covers (t - 1)
  · exact C.step.2 r hr h1 hc
  · have hy : r.y = t := by unfold PRect.Covers at h1 hc; omega
    rw [← hy]
    apply rankOK_top
    rw [hy, ← C.step.1 (kindOf r)]
    obtain ⟨X, hX⟩ := exists_right_bound L
    have := cntLeft_lt hr hc rfl (show r.x < r.x + 1 by omega)
    have := cntLeft_le_row L t (kindOf r) (r.x + 1)
    omega

/-- A square that begins on `t` belongs to a stack that begins on `t`, or to a stack whose
square in row `t - 1` ends on `t`. -/
theorem new_cases (C : LineCtx P L t) {r : PRect} (hr : r ∈ L) (hc : r.Covers t)
    (hn : ¬ r.Covers (t - 1)) :
    first P (labOf P L r) = t ∨
      ∃ r' ∈ L, r'.Covers (t - 1) ∧ r'.y + r'.h = t ∧ labOf P L r' = labOf P L r := by
  have hp := (C.rank r hr hc).present
  by_cases hf : first P (labOf P L r) = t
  · exact Or.inl hf
  · right
    have hp1 : Present P (labOf P L r) (t - 1) := ⟨hp.1, by have := hp.2.1; omega, by
      have := hp.2.2; omega⟩
    have hk := (C.rank r hr hc).kind
    obtain ⟨r', hr', hc', -, hl⟩ := C.inv.row.ex C.disj (mem_expK.mpr ⟨hk, hp1⟩)
    refine ⟨r', hr', hc', ?_, hl⟩
    by_cases h2 : r'.Covers t
    · exfalso
      have := RankOK.eq_of_lab C.disj hr' hr h2 hc (C.rank r' hr' h2) (C.rank r hr hc) hl
      subst this
      exact hn hc'
    · unfold PRect.Covers at hc' h2; omega

/-- Every square of row `t` begins on a line of its stack. -/
theorem line (C : LineCtx P L t) : ∀ r ∈ L, r.Covers t → IsLine P (labOf P L r) r.y := by
  intro r hr hc
  by_cases h1 : r.Covers (t - 1)
  · exact C.inv.line r hr h1
  · have hy : r.y = t := by unfold PRect.Covers at h1 hc; omega
    have hp := (C.rank r hr hc).present
    refine ⟨?_, by rw [hy]; exact hp.2.1, by rw [hy]; exact Int.le_of_lt hp.2.2⟩
    rw [hy]
    rcases C.new_cases hr hc h1 with hf | ⟨r', hr', hc', he, hl⟩
    · rw [← hf]; exact first_phase hp.1
    · rw [← hl]; exact line_end C.tiles C.inv hr' hc' he

/-- The labels of row `t` are correct. -/
theorem rowOK (C : LineCtx P L t) : RowOK P L t where
  cnt := C.step.1
  rank := C.rank
  last := by
    intro r hr hc
    by_cases h1 : r.Covers (t - 1)
    · exact C.inv.row.last r hr h1
    · have hy : r.y = t := by unfold PRect.Covers at h1 hc; omega
      have hp := (C.rank r hr hc).present
      have hk := (C.rank r hr hc).kind
      have hl := (C.line r hr hc).1
      have hs := (C.tiles.size r hr).2
      rw [← hk] at hs
      rw [hs]
      exact line_gap hl (last_phase C.valid hp.1) (by rw [hy]; exact hp.2.2)

/-- **The position lemma** on line `t`, for every separator. -/
theorem pos (C : LineCtx P L t) {Z : Int} (hZ : Sep P L t Z) {r : PRect} (hr : r ∈ L)
    (hc : r.Covers t) : r.x < Z ↔ PosLeft P L (home P) t (labOf P L r) Z := by
  obtain ⟨X0, hX0, hZ0⟩ := lower_bound L Z
  exact position C.valid C.tiles C.disj C.inv.row C.rowOK hX0 (C.bal X0 hX0) C.homeOK hZ hZ0 hr hc

end LineCtx

end Tiling.Sq3
