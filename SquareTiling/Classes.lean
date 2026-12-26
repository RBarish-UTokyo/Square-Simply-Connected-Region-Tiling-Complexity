module

public import SquareTiling.Plan
import Lean.Elab.Tactic.Omega

/-!
# The plan of a swept program is valid

The rewriting program of the plan of an addressed program is its swept program
(`prog_plan`), and the plan of a fitting addressed program is valid (`valid_plan`). The main
point is the lemma on classes: before and after every sweep all bits of the string have the
class `0`. The rotations of the full revolution at the beginning of a sweep have the tag `1`;
they remove the bits of class `0` and create as many bits of class `1`. All further steps of
the sweep have the tag `0`, and together they remove exactly the bits of class `1`. Hence every
bit that a step removes has the class opposite to the tag of the step.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

/-! ## The program of the plan -/

theorem prog_append (P P' : Plan) : prog (P ++ P') = prog P ++ prog P' := by
  unfold prog; rw [List.filterMap_append]

theorem prog_cons_some (s : PStep) (P : Plan) (σ : Step) (h : s.kind.toStep = some σ) :
    prog (s :: P) = σ :: prog P := by
  unfold prog; rw [List.filterMap_cons, h]

theorem prog_replicate_rot (k : Nat) (τ : Bool) :
    prog (List.replicate k ⟨.rot, τ⟩) = List.replicate k .rotate := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, prog_cons_some _ _ .rotate rfl, ih, List.replicate_succ]

theorem prog_psweep (n : Nat) (σ : AStep) : prog (psweep n σ) = sweep n σ := by
  unfold psweep sweep
  rw [prog_append, prog_append, prog_replicate_rot, prog_replicate_rot,
    prog_cons_some _ _ σ.front (Kind.toStep_ofStep _), prog_replicate_rot]

theorem prog_psweeps (n : Nat) (Q : List AStep) : prog (psweeps n Q) = sweeps n Q := by
  induction Q generalizing n with
  | nil => rfl
  | cons σ Q ih => simp only [psweeps, sweeps, prog_append, prog_psweep, ih]

/-- The rewriting program of the plan of an addressed program is its swept program. -/
theorem prog_plan (Q : List AStep) : prog (plan Q) = swept Q := by
  unfold plan swept
  rw [prog_cons_some _ _ .append rfl, prog_append, prog_psweeps]
  simp [prog, Kind.toStep]

/-! ## The steps of a sweep -/

theorem psweep_length (n : Nat) (σ : AStep) :
    (psweep n σ).length = n + 1 + σ.addr + 1 + (n + 1 - σ.addr - σ.need) := by
  simp only [psweep, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem psweep_get1 (n : Nat) (σ : AStep) (e : Nat) (he : e < n + 1) :
    (psweep n σ)[e]? = some ⟨.rot, true⟩ := by
  unfold psweep
  rw [List.getElem?_append_left (by rw [List.length_replicate]; exact he),
    List.getElem?_replicate_of_lt he]

theorem psweep_get2 (n : Nat) (σ : AStep) (e : Nat) (he : e < σ.addr) :
    (psweep n σ)[n + 1 + e]? = some ⟨.rot, false⟩ := by
  unfold psweep
  rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
    Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [List.length_replicate]; exact he),
    List.getElem?_replicate_of_lt he]

theorem psweep_get3 (n : Nat) (σ : AStep) :
    (psweep n σ)[n + 1 + σ.addr]? = some ⟨Kind.ofStep σ.front, false⟩ := by
  unfold psweep
  rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
    Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
    Nat.sub_self]
  rfl

theorem psweep_get4 (n : Nat) (σ : AStep) (e : Nat) (he : e < n + 1 - σ.addr - σ.need) :
    (psweep n σ)[n + 1 + σ.addr + 1 + e]? = some ⟨.rot, false⟩ := by
  unfold psweep
  rw [List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
    List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate,
    show n + 1 + σ.addr + 1 + e - (n + 1) - σ.addr = e + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_replicate_of_lt he]

/-- The numbers of bits that the step at the left end removes and creates. -/
theorem front_counts (σ : AStep) (n : Nat) (hfit : σ.addr + σ.need ≤ n) :
    (Kind.ofStep σ.front).rem = σ.need ∧
      (Kind.ofStep σ.front).cre + (n + 1) = σ.next n + 1 + σ.need := by
  cases σ with
  | ins i =>
    refine ⟨rfl, ?_⟩
    simp only [AStep.front, Kind.ofStep, Kind.cre, AStep.next, AStep.need]
    omega
  | dup i =>
    refine ⟨rfl, ?_⟩
    simp only [AStep.front, Kind.ofStep, Kind.cre, AStep.next, AStep.need]
    omega
  | del i long b =>
    refine ⟨rfl, ?_⟩
    simp only [AStep.front, Kind.ofStep, Kind.cre, AStep.next, AStep.need, AStep.addr] at hfit ⊢
    omega

theorem ofStep_ne_dis (σ : Step) : Kind.ofStep σ ≠ .dis := by
  cases σ <;> simp [Kind.ofStep]

/-! ## Blocks of rotations -/

/-- Along a block of rotations, every step removes one bit and creates one bit. -/
theorem rot_block (P : Plan) (s k : Nat) (τ : Bool)
    (h : ∀ e, e < k → P[s + e]? = some ⟨.rot, τ⟩) :
    ∀ e, e ≤ k → Lb P (s + e) = Lb P s + e ∧ Rb P (s + e) = Rb P s + e := by
  intro e
  induction e with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ e ih =>
    intro he
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hg := h e (by omega)
    rw [← Nat.add_assoc, Lb_succ, Rb_succ, remAt_of_get hg, creAt_of_get hg, h1, h2]
    exact ⟨rfl, rfl⟩

/-- The conditions of validity at step `i`. -/
def StepOK (P : Plan) (i : Nat) : Prop :=
  (∀ s, P[i]? = some s → s.kind ≠ .dis) ∧ Lb P (i + 1) ≤ Rb P i ∧ Lb P (i + 1) < Rb P (i + 1) ∧
    ∀ j, Lb P i ≤ j → j < Lb P (i + 1) → cls P j + tagAt P i = 1

/-- A block of rotations with the same tag is valid if the string is not empty and the bits
that the block removes have the opposite class. -/
theorem rot_block_ok (P : Plan) (s k : Nat) (τ : Bool)
    (h : ∀ e, e < k → P[s + e]? = some ⟨.rot, τ⟩) (hne : Lb P s < Rb P s)
    (hcls : ∀ j, Lb P s ≤ j → j < Lb P s + k → cls P j + τ.toNat = 1) :
    ∀ e, e < k → StepOK P (s + e) := by
  intro e he
  have hb := rot_block P s k τ h
  obtain ⟨h1, h2⟩ := hb e (by omega)
  obtain ⟨h3, h4⟩ := hb (e + 1) (by omega)
  have hg := h e he
  rw [← Nat.add_assoc] at h3 h4
  refine ⟨?_, by omega, by omega, ?_⟩
  · intro st hst
    rw [hg] at hst
    cases hst
    simp
  · intro j hj1 hj2
    rw [tagAt_of_get hg]
    exact hcls j (by omega) (by omega)

/-! ## A sweep -/

/-- **The lemma on classes for one sweep.** If the string before a sweep has `n + 1` bits, all
of class `0`, then every step of the sweep is valid, and after the sweep the string consists
of bits of class `0` again. -/
theorem sweep_ok (P : Plan) (s n : Nat) (σ : AStep) (hfit : σ.addr + σ.need ≤ n)
    (hP : ∀ e, e < (psweep n σ).length → P[s + e]? = (psweep n σ)[e]?)
    (hs : s + (psweep n σ).length ≤ P.length)
    (hlen : Rb P s = Lb P s + n + 1) (hcls : ∀ j, Lb P s ≤ j → j < Rb P s → cls P j = 0) :
    (∀ i, s ≤ i → i < s + (psweep n σ).length → StepOK P i) ∧
    Rb P (s + (psweep n σ).length) = Lb P (s + (psweep n σ).length) + σ.next n + 1 ∧
    ∀ j, Lb P (s + (psweep n σ).length) ≤ j → j < Rb P (s + (psweep n σ).length) →
      cls P j = 0 := by
  have hl := psweep_length n σ
  have g1 : ∀ e, e < n + 1 → P[s + e]? = some ⟨.rot, true⟩ := fun e he => by
    rw [hP e (by omega), psweep_get1 n σ e he]
  have g2 : ∀ e, e < σ.addr → P[s + (n + 1) + e]? = some ⟨.rot, false⟩ := fun e he => by
    rw [Nat.add_assoc, hP (n + 1 + e) (by omega), psweep_get2 n σ e he]
  have g3 : P[s + (n + 1) + σ.addr]? = some ⟨Kind.ofStep σ.front, false⟩ := by
    rw [Nat.add_assoc, hP (n + 1 + σ.addr) (by omega), psweep_get3]
  have g4 : ∀ e, e < n + 1 - σ.addr - σ.need →
      P[s + (n + 1) + σ.addr + 1 + e]? = some ⟨.rot, false⟩ := fun e he => by
    rw [show s + (n + 1) + σ.addr + 1 + e = s + (n + 1 + σ.addr + 1 + e) by omega,
      hP _ (by omega), psweep_get4 n σ e he]
  obtain ⟨hrem, hcre⟩ := front_counts σ n hfit
  -- the numbers of bits after each part of the sweep
  obtain ⟨L1, R1⟩ := rot_block P s (n + 1) true g1 (n + 1) (Nat.le_refl _)
  obtain ⟨L2, R2⟩ := rot_block P (s + (n + 1)) σ.addr false g2 σ.addr (Nat.le_refl _)
  have L3 : Lb P (s + (n + 1) + σ.addr + 1) = Lb P (s + (n + 1) + σ.addr) + σ.need := by
    rw [Lb_succ, remAt_of_get g3, hrem]
  have R3 : Rb P (s + (n + 1) + σ.addr + 1) =
      Rb P (s + (n + 1) + σ.addr) + (Kind.ofStep σ.front).cre := by
    rw [Rb_succ, creAt_of_get g3]
  obtain ⟨L4, R4⟩ := rot_block P (s + (n + 1) + σ.addr + 1) (n + 1 - σ.addr - σ.need) false g4
    (n + 1 - σ.addr - σ.need) (Nat.le_refl _)
  have hend : s + (psweep n σ).length =
      s + (n + 1) + σ.addr + 1 + (n + 1 - σ.addr - σ.need) := by omega
  -- the classes of the new bits
  have c1 : ∀ j, Rb P s ≤ j → j < Rb P (s + (n + 1)) → cls P j = 1 := fun j hj1 hj2 =>
    cls_of_range P 1 s (s + (n + 1)) j (by omega)
      (fun i hi1 hi2 => by
        obtain ⟨e, rfl⟩ : ∃ e, i = s + e := ⟨i - s, by omega⟩
        rw [tagAt_of_get (g1 e (by omega))]; rfl) hj1 hj2
  have t0 : ∀ i, s + (n + 1) ≤ i → i < s + (psweep n σ).length → tagAt P i = 0 := by
    intro i hi1 hi2
    rcases Nat.lt_or_ge i (s + (n + 1) + σ.addr) with h | h
    · obtain ⟨e, rfl⟩ : ∃ e, i = s + (n + 1) + e := ⟨i - (s + (n + 1)), by omega⟩
      rw [tagAt_of_get (g2 e (by omega))]; rfl
    · rcases Nat.eq_or_lt_of_le h with h | h
      · rw [← h, tagAt_of_get g3]; rfl
      · obtain ⟨e, rfl⟩ : ∃ e, i = s + (n + 1) + σ.addr + 1 + e :=
          ⟨i - (s + (n + 1) + σ.addr + 1), by omega⟩
        rw [tagAt_of_get (g4 e (by omega))]; rfl
  have c0 : ∀ j, Rb P (s + (n + 1)) ≤ j → j < Rb P (s + (psweep n σ).length) → cls P j = 0 :=
    fun j hj1 hj2 => cls_of_range P 0 (s + (n + 1)) (s + (psweep n σ).length) j hs t0 hj1 hj2
  refine ⟨?_, ?_, ?_⟩
  · intro i hi1 hi2
    rcases Nat.lt_or_ge i (s + (n + 1)) with h | h
    · obtain ⟨e, rfl⟩ : ∃ e, i = s + e := ⟨i - s, by omega⟩
      exact rot_block_ok P s (n + 1) true g1 (by omega)
        (fun j hj1 hj2 => by rw [hcls j hj1 (by omega)]; rfl) e (by omega)
    · rcases Nat.lt_or_ge i (s + (n + 1) + σ.addr) with h' | h'
      · obtain ⟨e, rfl⟩ : ∃ e, i = s + (n + 1) + e := ⟨i - (s + (n + 1)), by omega⟩
        exact rot_block_ok P (s + (n + 1)) σ.addr false g2 (by omega)
          (fun j hj1 hj2 => by rw [c1 j (by omega) (by omega)]; rfl) e (by omega)
      · rcases Nat.eq_or_lt_of_le h' with h'' | h''
        · rw [← h'']
          refine ⟨?_, by omega, by omega, ?_⟩
          · intro st hst
            rw [g3] at hst
            cases hst
            exact ofStep_ne_dis _
          · intro j hj1 hj2
            rw [tagAt_of_get g3, c1 j (by omega) (by omega)]
            rfl
        · obtain ⟨e, rfl⟩ : ∃ e, i = s + (n + 1) + σ.addr + 1 + e :=
            ⟨i - (s + (n + 1) + σ.addr + 1), by omega⟩
          exact rot_block_ok P (s + (n + 1) + σ.addr + 1) (n + 1 - σ.addr - σ.need) false g4
            (by omega) (fun j hj1 hj2 => by rw [c1 j (by omega) (by omega)]; rfl) e (by omega)
  · rw [hend]; omega
  · intro j hj1 hj2
    exact c0 j (by rw [hend] at hj1; omega) hj2

/-! ## The sweeps of a program -/

/-- **The lemma on classes for the sweeps of a fitting program.** -/
theorem sweeps_ok (Q : List AStep) : ∀ (P : Plan) (s n : Nat), afits Q n = true →
    (∀ e, e < (psweeps n Q).length → P[s + e]? = (psweeps n Q)[e]?) →
    s + (psweeps n Q).length ≤ P.length →
    Rb P s = Lb P s + n + 1 → (∀ j, Lb P s ≤ j → j < Rb P s → cls P j = 0) →
    (∀ i, s ≤ i → i < s + (psweeps n Q).length → StepOK P i) ∧
    Rb P (s + (psweeps n Q).length) = Lb P (s + (psweeps n Q).length) + alen Q n + 1 ∧
    ∀ j, Lb P (s + (psweeps n Q).length) ≤ j → j < Rb P (s + (psweeps n Q).length) →
      cls P j = 0 := by
  induction Q with
  | nil =>
    intro P s n _ _ _ hlen hcls
    refine ⟨fun i hi1 hi2 => ?_, hlen, hcls⟩
    simp only [psweeps, List.length_nil, Nat.add_zero] at hi2
    omega
  | cons σ Q ih =>
    intro P s n hfit hP hs hlen hcls
    simp only [afits, Bool.and_eq_true] at hfit
    have hfit1 := (AStep.fits_iff σ n).mp hfit.1
    have hlenapp : (psweeps n (σ :: Q)).length =
        (psweep n σ).length + (psweeps (σ.next n) Q).length := by
      simp only [psweeps, List.length_append]
    rw [hlenapp] at hP hs
    have hP1 : ∀ e, e < (psweep n σ).length → P[s + e]? = (psweep n σ)[e]? := fun e he => by
      rw [hP e (by omega)]
      simp only [psweeps]
      rw [List.getElem?_append_left he]
    have hP2 : ∀ e, e < (psweeps (σ.next n) Q).length →
        P[s + (psweep n σ).length + e]? = (psweeps (σ.next n) Q)[e]? := fun e he => by
      rw [Nat.add_assoc, hP _ (by omega)]
      simp only [psweeps]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    obtain ⟨a1, a2, a3⟩ := sweep_ok P s n σ hfit1 hP1 (by omega) hlen hcls
    obtain ⟨b1, b2, b3⟩ := ih P (s + (psweep n σ).length) (σ.next n) hfit.2 hP2 (by omega) a2 a3
    rw [hlenapp, ← Nat.add_assoc]
    refine ⟨fun i hi1 hi2 => ?_, b2, b3⟩
    rcases Nat.lt_or_ge i (s + (psweep n σ).length) with h | h
    · exact a1 i hi1 h
    · exact b1 i h hi2

/-! ## The plan is valid -/

/-- **The plan of the swept program of a fitting addressed program is valid.** -/
theorem valid_plan (Q : List AStep) (hQ : AFitting Q) : Valid (plan Q) := by
  have hlen : (plan Q).length = (psweeps 0 Q).length + 2 := by
    simp [plan]
  have hget : ∀ e, e < (psweeps 0 Q).length → (plan Q)[1 + e]? = (psweeps 0 Q)[e]? := by
    intro e he
    unfold plan
    rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left he]
  have hhead : (plan Q)[0]? = some ⟨.app, false⟩ := rfl
  have hlast : (plan Q)[(psweeps 0 Q).length + 1]? = some ⟨.dis, true⟩ := by
    unfold plan
    rw [List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have hL1 : Lb (plan Q) 1 = 0 := by rw [Lb_succ, remAt_of_get hhead]; rfl
  have hR1 : Rb (plan Q) 1 = 1 := by rw [Rb_succ, creAt_of_get hhead]; rfl
  have hc0 : ∀ j, Lb (plan Q) 1 ≤ j → j < Rb (plan Q) 1 → cls (plan Q) j = 0 := by
    intro j _ hj2
    rw [cls_eq_tag (plan Q) 0 j (by omega) (Nat.zero_le _) hj2, tagAt_of_get hhead]
    rfl
  obtain ⟨a1, a2, a3⟩ := sweeps_ok Q (plan Q) 1 0 hQ.1 hget (by omega)
    (by rw [hL1, hR1]) hc0
  rw [hQ.2] at a2
  have hm : 1 + (psweeps 0 Q).length = (psweeps 0 Q).length + 1 := Nat.add_comm _ _
  rw [hm] at a1 a2 a3
  have hLm : Lb (plan Q) ((psweeps 0 Q).length + 2) = Lb (plan Q) ((psweeps 0 Q).length + 1) + 1 := by
    rw [Lb_succ, remAt_of_get hlast]; rfl
  have hRm : Rb (plan Q) ((psweeps 0 Q).length + 2) = Rb (plan Q) ((psweeps 0 Q).length + 1) := by
    rw [Rb_succ, creAt_of_get hlast]; rfl
  refine ⟨hhead, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlen]; exact hlast
  · intro i s hi hs
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [hhead] at hs
      cases hs
      simp
    · exact (a1 i (by omega) (by omega)).1 s hs
  · intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [hL1]; exact Nat.zero_le _
    · rcases Nat.lt_or_ge i ((psweeps 0 Q).length + 1) with h' | h'
      · exact (a1 i (by omega) h').2.1
      · have : i = (psweeps 0 Q).length + 1 := by omega
        subst this
        rw [hLm]; omega
  · intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [hL1, hR1]; exact Nat.zero_lt_one
    · exact (a1 i (by omega) (by omega)).2.2.1
  · rw [hlen, hLm, hRm]; omega
  · intro i j hi hj1 hj2
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h
      rw [hL1] at hj2
      simp at hj2
    · rcases Nat.lt_or_ge i ((psweeps 0 Q).length + 1) with h' | h'
      · exact (a1 i (by omega) h').2.2.2 j hj1 hj2
      · have : i = (psweeps 0 Q).length + 1 := by omega
        subst this
        have hj2' : j < Lb (plan Q) ((psweeps 0 Q).length + 2) := hj2
        rw [tagAt_of_get hlast, a3 j hj1 (by omega)]
        rfl

end Tiling.Sq3
