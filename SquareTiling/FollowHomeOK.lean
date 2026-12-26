module

public import SquareTiling.FollowBal
import Lean.Elab.Tactic.Omega

/-!
# The homes of the new stacks are correct

If the invariant holds in row `t - 1`, the homes of the stacks that begin on line `t` satisfy
`HomeOK`: they lie in the region, at most one stack of each kind begins on `t`, and every home
lies on the correct side of the squares of its kind in row `t - 1` (`homeOK`).

The new signal enters left of all present signals, which stand in the main interval. A new
stack of a slot of an upper branch has its home in its slot; the stacks of the same upper branch
stand at their homes while the branch is filled, in the order of their slots, and all other
stacks of its kind stand left of the main interval's right end. The bridge that is joined has its
home at the right end of the main interval of the row above.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem Stk.kind_a {S : Stk} (h : S.kind = .a) : ∃ k, S = .a k := by
  cases S <;> simp_all [Stk.kind]

theorem Stk.kind_b {S : Stk} (h : S.kind = .b) : ∃ n, S = .b n := by
  cases S <;> simp_all [Stk.kind]

theorem Stk.kind_c {S : Stk} (h : S.kind = .c) : ∃ j, S = .c j := by
  cases S <;> simp_all [Stk.kind]

/-- The step that creates the stored bit of the upper branch of the stack of a slot. -/
theorem creator_up_uslot {P : Plan} {c e q : Nat} (hs : USlot P c e q) :
    creator P (upBit (slotStk (Rb P c + e) q)) = c := by
  obtain ⟨_, hcr, _⟩ := creator_of_uslot hs
  unfold slotStk
  by_cases h7 : q = 7
  · rw [ite_eq_left h7]; simp only [upBit]; exact hcr
  · rw [ite_eq_right h7]
    simp only [upBit]
    have hq : q < 8 := hs.2.2.1
    rw [show (7 * (Rb P c + e) + q) / 7 = Rb P c + e by omega]
    by_cases h6 : q = 6
    · rw [ite_eq_left (by omega)]
      have he := hs.2.2.2 h6
      have := Rb_succ P c
      exact creator_eq P hs.1 (by omega) (by omega)
    · rw [ite_eq_right (by omega), Nat.add_zero]; exact hcr

/-- A stack in an upper branch is the stack of a slot of that branch whose top line has been
passed. -/
theorem upper_slot_of {P : Plan} {S : Stk} {y : Int} (h : IsUpper P y S) :
    ∃ c e q, USlot P c e q ∧ S = slotStk (Rb P c + e) q ∧ upperTop P c e q ≤ y ∧
      y < joinLine P c := by
  obtain ⟨hk, hp, hy⟩ := h
  rcases first_cases hp.1 rfl with ⟨k, rfl, _, _⟩ | ⟨c, e, q, hs, rfl, htop⟩ |
      ⟨c, hc, h1, h2, rfl, hj⟩
  · exact absurd rfl hk
  · refine ⟨c, e, q, hs, rfl, by rw [htop]; exact hp.2.1, ?_⟩
    rw [creator_up_uslot hs] at hy
    exact hy
  · exfalso
    have hcr : creator P (Rb P c) = c := creator_eq P hc (Nat.le_refl _) h2
    have hup : upBit (Stk.b (7 * (Rb P c - 1) + 6)) = Rb P c := by
      simp only [upBit]
      rw [show (7 * (Rb P c - 1) + 6) / 7 = Rb P c - 1 by omega,
        ite_eq_left (show (7 * (Rb P c - 1) + 6) % 7 = 6 by omega)]
      omega
    rw [hup, hcr] at hy
    have := hp.2.1
    omega

/-- A present stack outside the upper branches belongs to a stored bit that was joined to the
main part. -/
theorem join_le_of_not_upper {P : Plan} {S : Stk} {y : Int} (hp : Present P S y)
    (hk : S.kind ≠ .a) (hn : ¬ IsUpper P y S) : joinLine P (creator P (upBit S)) ≤ y := by
  apply Classical.byContradiction
  intro h
  exact hn ⟨hk, hp, by omega⟩

/-- A stored bit whose creator joins before the join line of step `i` is older than the bits of
step `i`. -/
theorem bit_lt_of_join {P : Plan} {j i : Nat} (hj : j < nBits P)
    (h : joinLine P (creator P j) < joinLine P i) : j < Rb P i := by
  obtain ⟨c1, c2, c3⟩ := creator_spec P hj
  have hci : creator P j < i := by
    apply Classical.byContradiction
    intro hge
    have := joinLine_le P (show i ≤ creator P j by omega)
    omega
  have := Rb_mono P (show creator P j + 1 ≤ i by omega)
  omega

/-- The offsets of the slots of `B`'s increase with the slot. -/
theorem slotOff_vals (q : Nat) (hq : q < 7) :
    (q = 0 ∧ slotOff q = 0) ∨ (q = 1 ∧ slotOff q = 2126) ∨ (q = 2 ∧ slotOff q = 4252) ∨
    (q = 3 ∧ slotOff q = 7058) ∨ (q = 4 ∧ slotOff q = 9184) ∨ (q = 5 ∧ slotOff q = 11310) ∨
    (q = 6 ∧ slotOff q = 13436) := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slotOff]

theorem slotOff_lt_iff {q q' : Nat} (hq : q < 7) (hq' : q' < 7) :
    slotOff q < slotOff q' ↔ q < q' := by
  rcases slotOff_vals q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases slotOff_vals q' hq' with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ |
      ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h2, h4] <;> omega

theorem lex_aux {e e' q q' : Nat} {o o' : Int} (h1 : 0 ≤ o) (h2 : o ≤ 13436) (h3 : 0 ≤ o')
    (h4 : o' ≤ 13436) (hq : q < 7) (hq' : q' < 7) (ho : o < o' ↔ q < q') :
    15562 * (e : Int) + o < 15562 * (e' : Int) + o' ↔ 7 * e + q < 7 * e' + q' := by
  by_cases h : q < q'
  · have := ho.mpr h; omega
  · have : ¬ o < o' := fun h' => h (ho.mp h'); omega

/-- The homes of two stacks of slots of one upper branch stand in the order of the stacks. -/
theorem home_uslot_lt {P : Plan} {i e q e' q' : Nat} (hs : USlot P i e q) (hs' : USlot P i e' q')
    (hk : (slotStk (Rb P i + e) q).kind = (slotStk (Rb P i + e') q').kind) :
    home P (slotStk (Rb P i + e) q) < home P (slotStk (Rb P i + e') q') ↔
      StkLt (slotStk (Rb P i + e) q) (slotStk (Rb P i + e') q') := by
  rw [home_uslot hs, home_uslot hs', xi_add, xi_add]
  have hq := hs.2.2.1
  have hq' := hs'.2.2.1
  unfold slotStk at hk ⊢
  by_cases h7 : q = 7 <;> by_cases h7' : q' = 7
  · subst h7; subst h7'
    simp only [ite_true, StkLt]
    have : slotOff 7 = 6378 := rfl
    rw [this]
    omega
  · rw [ite_eq_left h7, ite_eq_right h7'] at hk; simp [Stk.kind] at hk
  · rw [ite_eq_right h7, ite_eq_left h7'] at hk; simp [Stk.kind] at hk
  · rw [ite_eq_right h7, ite_eq_right h7']
    simp only [StkLt]
    have b1 := slot_bounds q hq
    have b2 := slot_bounds q' hq'
    have hl := lex_aux (e := e) (e' := e') (h1 := b1.1) (h2 := by have := b1.2.1; unfold slotWidth at this; rw [ite_eq_right h7] at this; omega)
      (h3 := b2.1) (h4 := by have := b2.2.1; unfold slotWidth at this; rw [ite_eq_right h7'] at this; omega)
      (show q < 7 by omega) (show q' < 7 by omega) (slotOff_lt_iff (by omega) (by omega))
    constructor
    · intro h; have := hl.mp (by omega); omega
    · intro h; have := hl.mpr (by omega); omega

/-- The rows of the upper branch of a step that holds one of its slot tops. -/
theorem utop_rows {P : Plan} {i e q : Nat} (hs : USlot P i e q) :
    upperTop P i 0 0 ≤ upperTop P i e q ∧ upperTop P i e q < joinLine P i ∧
      upperTop P i e q < fillEnd P i := by
  have hge := upperTop_ge P i e q hs.2.2.1
  have hlt := upperTop_lt_join hs
  refine ⟨hge, hlt, ?_⟩
  obtain ⟨_, he, hq, _⟩ := hs
  have hc := creAt_le P i
  have hb := slot_bounds q hq
  rw [upperTop_eq]
  unfold fillEnd
  push_cast
  omega

/-- The stack that begins on the join line of a step is the bridge before the first stored bit
of the step. -/
theorem join_new_stk {P : Plan} {S : Stk} (hS : S.Valid P) {t : Int} (h : first P S = t)
    {i : Nat} (hi : i < P.length) (hj : joinLine P i = t) : S = .b (7 * (Rb P i - 1) + 6) := by
  rcases first_cases hS h with ⟨k, rfl, _, he⟩ | ⟨i', e, q, hs, rfl, ht⟩ |
      ⟨i', hi', _, _, rfl, hj'⟩
  · exfalso
    have := (entry_exit_odd (sigAt P k)).1
    have := (join_split_even P i).1
    omega
  · exfalso
    obtain ⟨a1, a2, _⟩ := utop_rows hs
    rcases Nat.lt_trichotomy i i' with h' | h' | h'
    · have := base_lt P h'
      have := Rb_mono P (Nat.le_of_lt h')
      rw [upperTop_zero] at a1
      unfold joinLine at hj
      omega
    · subst h'; omega
    · have := joinLine_lt P h'; omega
  · have : i' = i := by
      rcases Nat.lt_trichotomy i' i with h' | h' | h'
      · have := joinLine_lt P h'; omega
      · exact h'
      · have := joinLine_lt P h'; omega
    subst this
    rfl

/-- **The homes of the stacks that begin on a line are correct.** -/
theorem homeOK {P : Plan} (hP : Valid P) {L : List PRect} (D : RowDisj L) {t : Int}
    (I : Inv P L (t - 1)) : HomeOK P L (home P) t where
  reg := by
    intro S hv hf
    rcases new_home_cases hP hv hf with ⟨k, rfl, hk, hh⟩ | ⟨i, e, q, hsl, htop, rfl, hh, -⟩ |
        ⟨i, hi1, hi, hR, hj, hh, -⟩
    · rw [hh]; exact (entry_col hP hv hk).2
    · rw [hh]; exact (uslot_col hP hsl htop).2
    · rw [hh]; exact (join_cols hP hi1 hi hR hj (Int.le_refl _) (by omega)).2
  ord := by
    intro S hv hf r hr hc hk
    have hR := I.row.rank r hr hc
    have hp := hR.present
    have hkd : (labOf P L r).kind = S.kind := by rw [hR.kind, hk]
    have hloc := I.loc r hr hc
    have hw := D.wpos r hr
    rcases new_home_cases hP hv hf with ⟨k, rfl, hk', hh⟩ | ⟨i, e, q, hsl, htop, rfl, hh, hub,
        hmr, hmr', -⟩ | ⟨i, hi1, hi, hRi, hj, hh, hmr⟩
    · -- a signal enters
      have hkv : k < nSigs P := hv
      obtain ⟨hn, hL, _, r1, r2⟩ := entry_rows hP hkv hk'
      generalize labOf P L r = S' at hkd hp hloc
      obtain ⟨k', rfl⟩ := Stk.kind_a hkd
      have hk'v : k' < nSigs P := hp.1
      have hpr := (present_signal_iff P hk'v (t - 1)).mp hp
      have hm := (present_iff P (t - 1) (sigAt_get P hk'v)).mpr hpr
      have hmain : IsMain P (t - 1) (.a k') := hm
      have := (hloc.1 hmain).1
      rw [hn] at hm
      rw [hh]
      simp only [StkLt]
      constructor
      · intro _; omega
      · intro _; omega
    · -- the stack of a slot of an upper branch
      obtain ⟨u1, u2, u3⟩ := utop_rows hsl
      have hv' := hp.1
      generalize hS' : labOf P L r = S' at hkd hp hloc hv'
      have hSk : S'.kind ≠ .a := by
        rw [hkd]; unfold slotStk; split <;> simp [Stk.kind]
      by_cases hu : IsUpper P (t - 1) S'
      · obtain ⟨c, e', q', hsl', rfl, htop', hj'⟩ := upper_slot_of hu
        have hci : c = i := ustep_eq (Or.inl rfl) (by have := upperTop_ge P c e' q' hsl'.2.2.1; omega)
          hj' (by omega) (by omega)
        subst hci
        have hfe : t - 1 < fillEnd P c := by omega
        have hex := I.exact r hr hc (by rw [hS']; exact hu)
          (by rw [hS', creator_up_uslot hsl']; exact hfe)
        rw [hS'] at hex
        rw [hex]
        exact home_uslot_lt hsl hsl' hkd.symm
      · have hjl := join_le_of_not_upper hp hSk hu
        have hlt : joinLine P (creator P (upBit S')) < joinLine P i := by omega
        have hub' : upBit S' < nBits P := by
          cases S' with
          | b n => simp only [Stk.Valid] at hv'; simp only [upBit]; split <;> omega
          | c j => exact hv'
          | a k => exact absurd rfl hSk
        have hbit := bit_lt_of_join hub' hlt
        have hi1 : 1 ≤ i := by
          apply Nat.pos_of_ne_zero
          intro h0
          subst h0
          have : Rb P 0 = 0 := rfl
          omega
        have hrow1 : joinLine P 0 ≤ t - 1 := by
          have h0 := base_lt P (show 0 < i by omega)
          have h00 : upperTop P i 0 0 = (base P i + 20) * 2126 + 57402 * Rb P i := upperTop_zero P i
          have hR0 : Rb P 0 = 0 := rfl
          unfold joinLine
          rw [hR0]
          omega
        have hrow2 : t - 1 < splitLine P (P.length - 1) := by
          have := joinLine_le P (show i ≤ P.length - 1 by have := hsl.1; omega)
          have := joinLine_last_lt P hP
          omega
        have hmm := mainL_lt_mainR hP hrow1 hrow2
        have hxl : r.x < mainR P (t - 1) := by
          rcases zone_stack hP hp with h | h | h
          · have := hloc.2.2 h; omega
          · have := (hloc.1 h).2; omega
          · exact absurd h hu
        constructor
        · intro h; omega
        · intro h
          exfalso
          unfold slotStk at h hkd
          by_cases h7 : q = 7
          · rw [ite_eq_left h7] at h hkd
            cases S' with
            | c j => simp only [StkLt] at h; simp only [upBit] at hbit; omega
            | b n => simp [Stk.kind] at hkd
            | a k => simp [Stk.kind] at hkd
          · rw [ite_eq_right h7] at h hkd
            cases S' with
            | b n =>
              simp only [StkLt] at h
              simp only [upBit] at hbit
              split at hbit <;> omega
            | c j => simp [Stk.kind] at hkd
            | a k => simp [Stk.kind] at hkd
    · -- the bridge that is joined
      have hSb := join_new_stk hv hf hi hj
      subst hSb
      have hR1 : 1 ≤ Rb P i := by
        have := hP.Rb_one
        have := Rb_mono P (show 1 ≤ i by omega)
        omega
      obtain ⟨m1, _, r1, r2⟩ := rows_at_join hP hi1 hi hj
      have hmm := mainL_lt_mainR hP r1 (by omega)
      have hv' := hp.1
      generalize hS' : labOf P L r = S' at hkd hp hloc hv'
      have hSk : S'.kind ≠ .a := by rw [hkd]; simp [Stk.kind]
      rw [hh]
      by_cases hu : IsUpper P (t - 1) S'
      · have hx := hloc.2.1 hu
        obtain ⟨c, e', q', hsl', rfl, htop', hj'⟩ := upper_slot_of hu
        have hci : c = i := by
          apply upper_step_unique (y := t - 1)
            (by have := upperTop_ge P c e' q' hsl'.2.2.1; omega) hj'
          · have := upperTop_lt_join (P := P) (i := i) (e := 0) (q := 0)
              ⟨hi, by have := Rb_succ P i; omega, by omega, by omega⟩
            omega
          · omega
        subst hci
        unfold slotStk at hkd ⊢
        by_cases h7 : q' = 7
        · rw [ite_eq_left h7] at hkd; simp [Stk.kind] at hkd
        · rw [ite_eq_right h7]
          simp only [StkLt]
          constructor
          · intro _; omega
          · intro _; omega
      · have hjl := join_le_of_not_upper hp hSk hu
        have hlt : joinLine P (creator P (upBit S')) < joinLine P i := by omega
        have hub' : upBit S' < nBits P := by
          cases S' with
          | b n => simp only [Stk.Valid] at hv'; simp only [upBit]; split <;> omega
          | c j => exact hv'
          | a k => exact absurd rfl hSk
        have hbit := bit_lt_of_join hub' hlt
        have hxl : r.x + r.w ≤ mainR P (t - 1) := by
          rcases zone_stack hP hp with h | h | h
          · have := hloc.2.2 h; omega
          · exact (hloc.1 h).2
          · exact absurd h hu
        cases S' with
        | b n =>
          simp only [StkLt]
          simp only [upBit] at hbit
          constructor
          · intro _; omega
          · intro h; split at hbit <;> omega
        | c j => simp [Stk.kind] at hkd
        | a k => simp [Stk.kind] at hkd
  one := by
    intro S S' hv hv' hf hf' hk
    rcases first_cases hv hf with ⟨k, rfl, hk1, he⟩ | ⟨i, e, q, hs, rfl, ht⟩ |
        ⟨i, hi, h1, h2, rfl, hj⟩ <;>
      rcases first_cases hv' hf' with ⟨k', rfl, hk1', he'⟩ | ⟨i', e', q', hs', rfl, ht'⟩ |
        ⟨i', hi', h1', h2', rfl, hj'⟩
    · -- two signals
      have := nIn_entry P (sigAt_get P hk1)
      have := nIn_entry P (sigAt_get P hk1')
      rw [he] at *
      rw [he'] at *
      have : k = k' := by omega
      rw [this]
    · unfold slotStk at hk; split at hk <;> simp [Stk.kind] at hk
    · simp [Stk.kind] at hk
    · unfold slotStk at hk; split at hk <;> simp [Stk.kind] at hk
    · -- two slots of upper branches
      obtain ⟨a1, a2, a3⟩ := utop_rows hs
      obtain ⟨b1, b2, b3⟩ := utop_rows hs'
      have hii : i = i' := upper_step_unique (P := P) (i := i) (i' := i') (y := t)
        (by omega) (by omega) (by omega) (by omega)
      subst hii
      have hc := creAt_le P i
      have hh : upperTop P i e q = upperTop P i e' q' := by omega
      have he1 : e ≤ 1 := by have := hs.2.1; omega
      have he2 : e' ≤ 1 := by have := hs'.2.1; omega
      obtain ⟨rfl, rfl⟩ := upperTop_inj hs.2.2.1 hs'.2.2.1 he1 he2 hh
      rfl
    · -- a slot and a joined bridge
      exfalso
      obtain ⟨a1, a2, a3⟩ := utop_rows hs
      rcases Nat.lt_trichotomy i i' with h | h | h
      · have := joinLine_lt P h; omega
      · subst h; omega
      · have := base_lt P h
        have := Rb_mono P (Nat.le_of_lt h)
        rw [upperTop_zero] at a1
        unfold joinLine at hj'
        omega
    · simp [Stk.kind] at hk
    · -- a joined bridge and a slot
      exfalso
      obtain ⟨a1, a2, a3⟩ := utop_rows hs'
      rcases Nat.lt_trichotomy i' i with h | h | h
      · have := joinLine_lt P h; omega
      · subst h; omega
      · have := base_lt P h
        have := Rb_mono P (Nat.le_of_lt h)
        rw [upperTop_zero] at a1
        unfold joinLine at hj
        omega
    · -- two joined bridges
      have hii : i = i' := by
        rcases Nat.lt_trichotomy i i' with h | h | h
        · have := joinLine_lt P h; omega
        · exact h
        · have := joinLine_lt P h; omega
      subst hii
      rfl

end Tiling.Sq3
