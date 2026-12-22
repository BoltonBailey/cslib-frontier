/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.Generation
public import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Monotone.GenerationSpan
import CslibFrontier.Computability.Pebbling.ReversiblePTC

/-!
# A linear monotone circuit and an exponential monotone formula lower bound

Instantiate the generation construction on the Paul–Tarjan–Celoni graphs with sixteen
copies of each vertex. A reversible pebbling also gives a black pebbling, so the rank argument
applies at the black pebbling lower bound. The graph construction uses probabilistic
concentrators. The resulting family here is existential.

## Main results

* `Cslib.Circuits.Monotone.exists_linear_circuit_hard_formula` gives an original separation
  on a sequence of lengths between `2^k` and `2^21 k 2^k`. Its circuit has at most four gates
  per input while every monotone formula has more than `2^(2^(k-11))` input leaves.
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib.Pebbling

/-- Three copies of a letter are enough to specify a rule. The constant absorbs the
upper bound on the number of vertices and all exit bits. -/
theorem generationInputSize_ptcSinkDAG_le {k a : ℕ} (hk : 8 ≤ k)
    (A : Type) [Fintype A] (ha : Fintype.card A ^ 3 * 488 ≤ 2 ^ a) :
    generationInputSize (ptcSinkDAG k) A ≤ 2 ^ a * k * 2 ^ k := by
  have h := generationInputSize_le (ptcSinkDAG k) A (ncard_pred_ptcSinkDAG_le_two k)
  rw [Fintype.card_fin] at h
  have hA : Fintype.card A ≤ Fintype.card A ^ 3 := by
    by_cases h₀ : Fintype.card A = 0
    · simp [h₀]
    simpa only [pow_one] using Nat.pow_le_pow_right (n := Fintype.card A)
      (Nat.pos_of_ne_zero h₀) (by decide : 1 ≤ 3)
  calc
    _ ≤ (ptcSize k + 1) * Fintype.card A ^ 3 := by
      rw [Nat.succ_mul]
      exact h.trans (Nat.add_le_add_left hA _)
    _ ≤ 488 * k * 2 ^ k * Fintype.card A ^ 3 :=
      Nat.mul_le_mul_right _ (ptcSize_lt hk)
    _ ≤ 2 ^ a * k * 2 ^ k := by
      rw [Nat.mul_comm _ (Fintype.card A ^ 3), ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)

/-- Each `k ≥ 16` yields a length with a linear-size AND/OR circuit and a formula leaf lower
bound doubly exponential in `k`, with all circuit gates and only formula input leaves counted. -/
theorem exists_linear_circuit_hard_formula (k : ℕ) (hk : 16 ≤ k) :
    ∃ (n : ℕ) (f : BooleanFunction n), 2 ^ k ≤ n ∧ n ≤ 2 ^ 21 * k * 2 ^ k ∧
      (∃ C : Circuit signature n 1, C.Computes interpretation (single f) ∧ C.size ≤ 4 * n) ∧
      ∀ F : Formula signature n, F.Computes interpretation f →
        2 ^ (2 ^ (k - 11)) < F.leafSize := by
  have hk₈ : 8 ≤ k := by omega
  have wf := wellFounded_ptcSinkDAG k
  have hd := ncard_pred_ptcSinkDAG_le_two k
  refine ⟨_, generationFn (ptcSinkDAG k) (ptcSink k) (Fin 16), ?_, ?_,
    exists_monotoneCircuit_generationFn _ _ _ wf hd, ?_⟩
  · have h := card_le_generationInputSize (ptcSinkDAG k) (Fin 16)
    rw [Fintype.card_fin] at h
    exact (Nat.pow_le_pow_right (by decide) (Nat.le_add_right k 8)).trans
      ((two_pow_add_eight_le_ptcSize hk₈).trans h)
  · exact generationInputSize_ptcSinkDAG_le hk₈ _ (by rw [Fintype.card_fin]; decide)
  · intro F hF
    have hle := two_pow_le_six_mul_leafSize_generationFn (d := 2 ^ (k - 8)) wf
      (not_reversiblePebblable_ptcSink hk₈) F hF
    have hexp : 2 ^ (k - 11) + 3 ≤ 2 ^ (k - 8) / 4 := by
      rw [show k - 8 = k - 11 + 3 by omega, Nat.pow_add]
      have hmin : 2 ^ 2 ≤ 2 ^ (k - 11) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) hexp).trans hle
    rw [Nat.pow_add] at ht
    have := Nat.two_pow_pos (2 ^ (k - 11))
    omega

end Cslib.Circuits.Monotone
