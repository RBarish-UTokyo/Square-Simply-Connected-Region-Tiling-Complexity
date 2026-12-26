module

public import SquareTiling.Classes
import Lean.Elab.Tactic.Omega

/-!
# The values of the bits along a run

The bits that occur in a run of the rewriting program of a plan are numbered in the order in
which they are created, and the string before step `i` consists of the bits
`Lb P i, …, Rb P i - 1`. A run therefore assigns a value to every bit. The only properties of
these values that the tiling of the region needs are the rules of the steps: a rotation or a
duplication gives its new bits the value of the bit that it removes, and a match step removes
at least one bit whose value is the bit of the step (`RunVals`). Every feasible plan has such
values (`runVals_of_feasible`).
-/

@[expose] public section

namespace Tiling.Sq3.Complete

open Tiling

/-- Values of the bits that obey the rules of the steps of a plan: rotations and duplications
copy the removed bit to the new bits, and every match step removes a bit of its value. -/
structure RunVals (P : Plan) (val : Nat → Bool) : Prop where
  copy : ∀ i k tag, P[i]? = some ⟨k, tag⟩ → (k = .rot ∨ k = .dup) →
    ∀ j, Rb P i ≤ j → j < Rb P (i + 1) → val j = val (Lb P i)
  hit : ∀ i long bit tag, P[i]? = some ⟨.mat long bit, tag⟩ →
    ∃ j, Lb P i ≤ j ∧ j < Lb P (i + 1) ∧ val j = bit

theorem map_range'_congr (f g : Nat → Bool) (a n : Nat) (h : ∀ j, a ≤ j → j < a + n → f j = g j) :
    (List.range' a n).map f = (List.range' a n).map g := by
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range'_1] at hj
  exact h j hj.1 hj.2

theorem map_range'_snoc (f : Nat → Bool) (a n : Nat) :
    (List.range' a (n + 1)).map f = (List.range' a n).map f ++ [f (a + n)] := by
  rw [List.range'_concat, List.map_append]
  simp

theorem runs_nil_eq {s t : List Bool} (h : Runs [] s t) : s = t := by
  cases h
  rfl

/-- The induction along the run: the string before step `i` determines values for which the
rules of all steps from `i` on hold. -/
theorem runVals_aux (P : Plan) (hP : Valid P) (x : Bool) :
    ∀ d i, i + d = P.length - 1 → ∀ (val : Nat → Bool),
      Runs (prog ((P.drop i).take d)) ((List.range' (Lb P i) (Rb P i - Lb P i)).map val) [x] →
      ∃ val' : Nat → Bool, (∀ j, j < Rb P i → val' j = val j) ∧
        (∀ i' k tag, i ≤ i' → P[i']? = some ⟨k, tag⟩ → (k = .rot ∨ k = .dup) →
          ∀ j, Rb P i' ≤ j → j < Rb P (i' + 1) → val' j = val' (Lb P i')) ∧
        (∀ i' long bit tag, i ≤ i' → P[i']? = some ⟨.mat long bit, tag⟩ →
          ∃ j, Lb P i' ≤ j ∧ j < Lb P (i' + 1) ∧ val' j = bit) := by
  intro d
  induction d with
  | zero =>
    intro i hi val _
    refine ⟨val, fun _ _ => rfl, ?_, ?_⟩
    · intro i' k tag hii hk hkind
      have hlt : i' < P.length := (List.getElem?_eq_some_iff.mp hk).1
      have hl : i' = P.length - 1 := by omega
      subst hl
      rw [hP.last] at hk
      cases hk
      rcases hkind with h | h <;> cases h
    · intro i' long bit tag hii hk
      have hlt : i' < P.length := (List.getElem?_eq_some_iff.mp hk).1
      have hl : i' = P.length - 1 := by omega
      subst hl
      rw [hP.last] at hk
      cases hk
  | succ d ih =>
    intro i hi val hrun
    have hilt : i < P.length := by omega
    obtain ⟨s, hs⟩ : ∃ s, P[i]? = some s := ⟨P[i], List.getElem?_eq_getElem hilt⟩
    have hsP : P[i] = s := by
      have := List.getElem?_eq_getElem hilt
      rw [hs] at this
      exact (Option.some.inj this).symm
    have hdrop : (P.drop i).take (d + 1) = s :: (P.drop (i + 1)).take d := by
      rw [List.drop_eq_getElem_cons hilt, List.take_succ_cons, hsP]
    have hnd : s.kind ≠ .dis := hP.inner i s (by omega) hs
    have hfit := hP.fits i hilt
    have hR := Rb_succ P i
    have hL := Lb_succ P i
    rw [creAt_of_get hs] at hR
    rw [remAt_of_get hs] at hL
    rw [hdrop] at hrun
    obtain ⟨kind, tag⟩ := s
    cases kind with
    | dis => exact absurd rfl hnd
    | app =>
      rw [prog_cons_some _ _ .append rfl] at hrun
      generalize hs0 : (List.range' (Lb P i) (Rb P i - Lb P i)).map val = s0 at hrun
      cases hrun with
      | cons hrule hrest =>
        cases hrule with
        | append _ b =>
          rw [← hs0] at hrest
          let val1 : Nat → Bool := fun j => if j = Rb P i then b else val j
          have hu : (List.range' (Lb P i) (Rb P i - Lb P i)).map val ++ [b] =
              (List.range' (Lb P (i + 1)) (Rb P (i + 1) - Lb P (i + 1))).map val1 := by
            simp only [Kind.rem, Kind.cre] at hR hL
            have e1 : Lb P (i + 1) = Lb P i := by omega
            have e2 : Rb P (i + 1) - Lb P (i + 1) = (Rb P i - Lb P i) + 1 := by omega
            rw [e2, e1, map_range'_snoc]
            congr 1
            · apply map_range'_congr
              intro j _ hj
              have : j ≠ Rb P i := by omega
              simp [val1, this]
            · have : Lb P i + (Rb P i - Lb P i) = Rb P i := by omega
              rw [this]
              simp [val1]
          rw [hu] at hrest
          obtain ⟨val', h1, h2, h3⟩ := ih (i + 1) (by omega) val1 hrest
          refine ⟨val', ?_, ?_, ?_⟩
          · intro j hj
            rw [h1 j (by simp only [Kind.cre] at hR; omega)]
            have : j ≠ Rb P i := by omega
            simp [val1, this]
          · intro i' k tag' hii hk hkind
            rcases Nat.eq_or_lt_of_le hii with he | hlt
            · subst he
              rw [hs] at hk
              cases hk
              rcases hkind with h | h <;> cases h
            · exact h2 i' k tag' (by omega) hk hkind
          · intro i' long bit tag' hii hk
            rcases Nat.eq_or_lt_of_le hii with he | hlt
            · subst he
              rw [hs] at hk
              cases hk
            · exact h3 i' long bit tag' (by omega) hk
    | rot =>
      rw [prog_cons_some _ _ .rotate rfl] at hrun
      generalize hsplit : (List.range' (Lb P i) (Rb P i - Lb P i)).map val = s0 at hrun
      cases hrun with
      | cons hrule hrest =>
        cases hrule with
        | rotate a rest =>
          simp only [Kind.rem, Kind.cre] at hR hL
          obtain ⟨n, hn⟩ : ∃ n, Rb P i - Lb P i = n + 1 := by
            rcases Nat.eq_zero_or_pos (Rb P i - Lb P i) with h0 | h0
            · rw [h0] at hsplit
              simp at hsplit
            · exact ⟨Rb P i - Lb P i - 1, by omega⟩
          rw [hn, List.range'_succ, List.map_cons] at hsplit
          obtain ⟨ha, hrestv⟩ := List.cons.inj hsplit
          let val1 : Nat → Bool := fun j => if j = Rb P i then val (Lb P i) else val j
          have hu : rest ++ [a] =
              (List.range' (Lb P (i + 1)) (Rb P (i + 1) - Lb P (i + 1))).map val1 := by
            have e1 : Lb P (i + 1) = Lb P i + 1 := by omega
            have e2 : Rb P (i + 1) - Lb P (i + 1) = n + 1 := by omega
            rw [e2, e1, map_range'_snoc, ← hrestv, ← ha]
            congr 1
            · apply map_range'_congr
              intro j _ hj
              have : j ≠ Rb P i := by omega
              simp [val1, this]
            · have : Lb P i + 1 + n = Rb P i := by omega
              rw [this]
              simp [val1]
          rw [hu] at hrest
          obtain ⟨val', h1, h2, h3⟩ := ih (i + 1) (by omega) val1 hrest
          have e1 : val' (Rb P i) = val (Lb P i) := by
            rw [h1 _ (by omega)]
            simp [val1]
          have e2 : val' (Lb P i) = val (Lb P i) := by
            rw [h1 _ (by omega)]
            have : Lb P i ≠ Rb P i := by omega
            simp [val1]
          refine ⟨val', ?_, ?_, ?_⟩
          · intro j hj
            rw [h1 j (by omega)]
            have : j ≠ Rb P i := by omega
            simp [val1, this]
          · intro i' k tag' hii hk hkind
            rcases Nat.eq_or_lt_of_le hii with he | hlt
            · subst he
              intro j hj1 hj2
              have : j = Rb P i := by omega
              rw [this, e1, e2]
            · exact h2 i' k tag' (by omega) hk hkind
          · intro i' long bit tag' hii hk
            rcases Nat.eq_or_lt_of_le hii with he | hlt
            · subst he
              rw [hs] at hk
              cases hk
            · exact h3 i' long bit tag' (by omega) hk
    | dup =>
      rw [prog_cons_some _ _ .duplicate rfl] at hrun
      generalize hsplit : (List.range' (Lb P i) (Rb P i - Lb P i)).map val = s0 at hrun
      cases hrun with
      | cons hrule hrest =>
        cases hrule with
        | duplicate a rest =>
          simp only [Kind.rem, Kind.cre] at hR hL
          obtain ⟨n, hn⟩ : ∃ n, Rb P i - Lb P i = n + 1 := by
            rcases Nat.eq_zero_or_pos (Rb P i - Lb P i) with h0 | h0
            · rw [h0] at hsplit
              simp at hsplit
            · exact ⟨Rb P i - Lb P i - 1, by omega⟩
          rw [hn, List.range'_succ, List.map_cons] at hsplit
          obtain ⟨ha, hrestv⟩ := List.cons.inj hsplit
          let val1 : Nat → Bool := fun j =>
            if j = Rb P i ∨ j = Rb P i + 1 then val (Lb P i) else val j
          have hu : rest ++ [a, a] =
              (List.range' (Lb P (i + 1)) (Rb P (i + 1) - Lb P (i + 1))).map val1 := by
            have e1 : Lb P (i + 1) = Lb P i + 1 := by omega
            have e2 : Rb P (i + 1) - Lb P (i + 1) = (n + 1) + 1 := by omega
            rw [e2, e1, map_range'_snoc, map_range'_snoc, ← hrestv, ← ha, List.append_assoc]
            congr 1
            · apply map_range'_congr
              intro j _ hj
              have : ¬ (j = Rb P i ∨ j = Rb P i + 1) := by omega
              simp [val1, this]
            · have h1 : Lb P i + 1 + n = Rb P i := by omega
              have h2 : Lb P i + 1 + (n + 1) = Rb P i + 1 := by omega
              rw [h1, h2]
              simp [val1]
          rw [hu] at hrest
          obtain ⟨val', h1, h2, h3⟩ := ih (i + 1) (by omega) val1 hrest
          have e1 : ∀ j, Rb P i ≤ j → j < Rb P i + 2 → val' j = val (Lb P i) := by
            intro j hj1 hj2
            rw [h1 _ (by omega)]
            have : j = Rb P i ∨ j = Rb P i + 1 := by omega
            simp [val1, this]
          have e2 : val' (Lb P i) = val (Lb P i) := by
            rw [h1 _ (by omega)]
            have : ¬ (Lb P i = Rb P i ∨ Lb P i = Rb P i + 1) := by omega
            simp [val1]
          refine ⟨val', ?_, ?_, ?_⟩
          · intro j hj
            rw [h1 j (by omega)]
            have : ¬ (j = Rb P i ∨ j = Rb P i + 1) := by omega
            simp [val1, this]
          · intro i' k tag' hii hk hkind
            rcases Nat.eq_or_lt_of_le hii with he | hlt
            · subst he
              intro j hj1 hj2
              rw [e1 j hj1 (by omega), e2]
            · exact h2 i' k tag' (by omega) hk hkind
          · intro i' long bit tag' hii hk
            rcases Nat.eq_or_lt_of_le hii with he | hlt
            · subst he
              rw [hs] at hk
              cases hk
            · exact h3 i' long bit tag' (by omega) hk
    | mat long bit =>
      rw [prog_cons_some _ _ (.matchDelete long bit) rfl] at hrun
      generalize hsplit : (List.range' (Lb P i) (Rb P i - Lb P i)).map val = s0 at hrun
      simp only [Kind.rem, Kind.cre] at hR hL
      have finish : ∀ (m : Nat) (rest : List Bool), blockLen long = m →
          Runs (prog ((P.drop (i + 1)).take d)) rest [x] →
          (List.range' (Lb P i + m) (Rb P i - Lb P i - m)).map val = rest →
          (∃ j, Lb P i ≤ j ∧ j < Lb P i + m ∧ val j = bit) →
          ∃ val' : Nat → Bool, (∀ j, j < Rb P i → val' j = val j) ∧
            (∀ i' k tag, i ≤ i' → P[i']? = some ⟨k, tag⟩ → (k = .rot ∨ k = .dup) →
              ∀ j, Rb P i' ≤ j → j < Rb P (i' + 1) → val' j = val' (Lb P i')) ∧
            (∀ i' long bit tag, i ≤ i' → P[i']? = some ⟨.mat long bit, tag⟩ →
              ∃ j, Lb P i' ≤ j ∧ j < Lb P (i' + 1) ∧ val' j = bit) := by
        intro m rest hm hrest hrestv hkey
        have e1 : Lb P (i + 1) = Lb P i + m := by omega
        have e2 : Rb P (i + 1) - Lb P (i + 1) = Rb P i - Lb P i - m := by omega
        rw [← hrestv, ← e2, ← e1] at hrest
        obtain ⟨val', h1, h2, h3⟩ := ih (i + 1) (by omega) val hrest
        obtain ⟨j0, hj1, hj2, hj3⟩ := hkey
        refine ⟨val', ?_, ?_, ?_⟩
        · intro j hj
          exact h1 j (by omega)
        · intro i' k tag' hii hk hkind
          rcases Nat.eq_or_lt_of_le hii with he | hlt
          · subst he
            rw [hs] at hk
            cases hk
            rcases hkind with h | h <;> cases h
          · exact h2 i' k tag' (by omega) hk hkind
        · intro i' long' bit' tag' hii hk
          rcases Nat.eq_or_lt_of_le hii with he | hlt
          · subst he
            rw [hs] at hk
            cases hk
            refine ⟨j0, hj1, by omega, ?_⟩
            rw [h1 j0 (by omega)]
            exact hj3
          · exact h3 i' long' bit' tag' (by omega) hk
      cases hrun with
      | cons hrule hrest =>
        cases hrule with
        | matchTwo b g₁ g₂ rest hg =>
          obtain ⟨n, hn⟩ : ∃ n, Rb P i - Lb P i = n + 2 := by
            rcases Nat.lt_or_ge (Rb P i - Lb P i) 2 with h0 | h0
            · have : Rb P i - Lb P i = 0 ∨ Rb P i - Lb P i = 1 := by omega
              rcases this with h0 | h0 <;> rw [h0] at hsplit <;> simp [List.range'_succ] at hsplit
            · exact ⟨Rb P i - Lb P i - 2, by omega⟩
          rw [hn, List.range'_succ, List.range'_succ, List.map_cons, List.map_cons] at hsplit
          obtain ⟨h1, hsplit'⟩ := List.cons.inj hsplit
          obtain ⟨h2, hrestv⟩ := List.cons.inj hsplit'
          apply finish 2 _ rfl hrest
          · rw [← hrestv, show Lb P i + 2 = Lb P i + 1 + 1 by omega,
              show Rb P i - Lb P i - 2 = n by omega]
          · rcases hg with hg | hg
            · exact ⟨Lb P i, by omega, by omega, by rw [h1, hg]⟩
            · exact ⟨Lb P i + 1, by omega, by omega, by rw [h2, hg]⟩
        | matchThree b g₁ g₂ g₃ rest hg =>
          obtain ⟨n, hn⟩ : ∃ n, Rb P i - Lb P i = n + 3 := by
            rcases Nat.lt_or_ge (Rb P i - Lb P i) 3 with h0 | h0
            · have : Rb P i - Lb P i = 0 ∨ Rb P i - Lb P i = 1 ∨ Rb P i - Lb P i = 2 := by
                omega
              rcases this with h0 | h0 | h0 <;> rw [h0] at hsplit <;>
                simp [List.range'_succ] at hsplit
            · exact ⟨Rb P i - Lb P i - 3, by omega⟩
          rw [hn, List.range'_succ, List.range'_succ, List.range'_succ, List.map_cons,
            List.map_cons, List.map_cons] at hsplit
          obtain ⟨h1, hsplit'⟩ := List.cons.inj hsplit
          obtain ⟨h2, hsplit''⟩ := List.cons.inj hsplit'
          obtain ⟨h3, hrestv⟩ := List.cons.inj hsplit''
          apply finish 3 _ rfl hrest
          · rw [← hrestv, show Lb P i + 3 = Lb P i + 1 + 1 + 1 by omega,
              show Rb P i - Lb P i - 3 = n by omega]
          · rcases hg with hg | hg | hg
            · exact ⟨Lb P i, by omega, by omega, by rw [h1, hg]⟩
            · exact ⟨Lb P i + 1, by omega, by omega, by rw [h2, hg]⟩
            · exact ⟨Lb P i + 2, by omega, by omega, by rw [h3, hg]⟩

/-- **A feasible plan has values of its bits that obey the rules of its steps.** -/
theorem runVals_of_feasible (P : Plan) (hP : Valid P) (h : Feasible (prog P)) :
    ∃ val, RunVals P val := by
  obtain ⟨x, hx⟩ := h
  have hlen := hP.two
  have hprog : prog P = prog ((P.drop 0).take (P.length - 1)) := by
    rw [List.drop_zero]
    conv => lhs; rw [← List.take_append_drop (P.length - 1) P]
    rw [prog_append, List.drop_eq_getElem_cons (show P.length - 1 < P.length by omega)]
    have hl : P[P.length - 1] = ⟨.dis, true⟩ := by
      have := hP.last
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this
    rw [hl, List.drop_eq_nil_of_le (by omega)]
    simp [prog, Kind.toStep]
  rw [hprog] at hx
  have h0 : ([] : List Bool) = (List.range' (Lb P 0) (Rb P 0 - Lb P 0)).map (fun _ => false) := by
    simp
  rw [h0] at hx
  obtain ⟨val, _, h2, h3⟩ := runVals_aux P hP x (P.length - 1) 0 (by omega) _ hx
  exact ⟨val, ⟨fun i k tag hk hkind => h2 i k tag (Nat.zero_le _) hk hkind,
    fun i long bit tag hk => h3 i long bit tag (Nat.zero_le _) hk⟩⟩

end Tiling.Sq3.Complete
