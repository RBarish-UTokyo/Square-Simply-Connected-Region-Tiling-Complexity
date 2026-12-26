module

public import SquareTiling.FollowInv
import Lean.Elab.Tactic.Omega

/-!
# Consecutive stacks never end on a common line

The lines of two stacks of `B`'s that are consecutive in their order differ by `18387`, `9180`,
`54` or `2160` modulo `2126`, and none of these numbers is a multiple of `2126`; those of two
consecutive storage stacks differ by `282` or `622` modulo `680`; and consecutive signals have
levels that differ modulo `27`. So two consecutive stacks of one kind never have a common line
(`consec_b`, `consec_c`, `consec_a`). The same holds for the last marker of a stored bit and the
first marker of the next one, whose lines differ by `2214` modulo `2126` (`consec_b5`); these
are consecutive in a lower branch, where the bridge between them has ended.
-/

@[expose] public section

namespace Tiling.Sq3

open Tiling

theorem cls_le_one' (P : Plan) (j : Nat) : cls P j ≤ 1 := by
  unfold cls
  have h : ∀ x ∈ classes P, x ≤ 1 := by
    intro x hx
    unfold classes at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨s, _, hs⟩ := hx
    rw [List.eq_of_mem_replicate hs]
    exact Bool.toNat_le _
  cases hc : (classes P)[j]? with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    exact h v (List.mem_of_getElem? hc)

theorem phase_b (P : Plan) (j q : Nat) (hq : q < 7) :
    phase P (.b (7 * j + q)) = 57402 * j + dq q := by
  simp only [phase]
  rw [show (7 * j + q) / 7 = j by omega, show (7 * j + q) % 7 = q by omega]

/-- Two consecutive stacks of `B`'s have no common line. -/
theorem consec_b (P : Plan) (n : Nat) (t : Int) (h1 : (t - phase P (.b n)) % 2126 = 0)
    (h2 : (t - phase P (.b (n + 1))) % 2126 = 0) : False := by
  obtain ⟨j, q, rfl, hq⟩ : ∃ j q, n = 7 * j + q ∧ q < 7 := ⟨n / 7, n % 7, by omega, by omega⟩
  rw [phase_b P j q hq] at h1
  obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero h1
  clear h1
  by_cases h6 : q = 6
  · subst h6
    rw [show 7 * j + 6 + 1 = 7 * (j + 1) + 0 by omega, phase_b P (j + 1) 0 (by omega)] at h2
    obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero h2
    clear h2
    simp only [dq] at hk1 hk2
    push_cast at hk2
    omega
  · rw [show 7 * j + q + 1 = 7 * j + (q + 1) by omega, phase_b P j (q + 1) (by omega)] at h2
    obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero h2
    clear h2
    have hq' : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dq] at hk1 hk2 <;> omega

/-- The marker `5` of a stored bit and the marker `0` of the next stored bit have no common
line. -/
theorem consec_b5 (P : Plan) (n : Nat) (hn : n % 7 = 5) (t : Int)
    (h1 : (t - phase P (.b n)) % 2126 = 0) (h2 : (t - phase P (.b (n + 2))) % 2126 = 0) :
    False := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 7 * j + 5 := ⟨n / 7, by omega⟩
  rw [phase_b P j 5 (by omega)] at h1
  rw [show 7 * j + 5 + 2 = 7 * (j + 1) + 0 by omega, phase_b P (j + 1) 0 (by omega)] at h2
  obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero h2
  clear h1 h2
  simp only [dq] at hk1 hk2
  push_cast at hk2
  omega

/-- Two consecutive storage stacks have no common line. -/
theorem consec_c (P : Plan) (j : Nat) (t : Int) (h1 : (t - phase P (.c j)) % 680 = 0)
    (h2 : (t - phase P (.c (j + 1))) % 680 = 0) : False := by
  have a1 := cls_le_one' P j
  have a2 := cls_le_one' P (j + 1)
  simp only [phase] at h1 h2
  obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero h2
  clear h1 h2
  push_cast at hk1 hk2
  omega

/-- Two consecutive signals have no common line. -/
theorem consec_a (P : Plan) {k : Nat} (hk : k + 1 < nSigs P) (t : Int)
    (h1 : (t - phase P (.a k)) % 27 = 0) (h2 : (t - phase P (.a (k + 1))) % 27 = 0) : False := by
  have hc := signals_consec P k (sigAt P k) (sigAt P (k + 1)) (sigAt_get P (by omega))
    (sigAt_get P hk)
  have := hc.2
  simp only [phase] at h1 h2
  omega

end Tiling.Sq3
