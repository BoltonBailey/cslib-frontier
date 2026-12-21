/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Foundations.Logic.Function.FoldlUpdate

/-!
# Literal initialization of the coefficient program on the butterfly

The diagram writes only its endpoint tape, wiring bits and monomial query. The
number of initial writes is bounded by the actual larger coefficient clock.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM NativeVerifier

/-- The address of the first leaf counter is the number of input words. This prefix fits
the allocated address range and takes at most one initialization row per verifier tick. -/
theorem adviceLength_bounds (w s n k p links : ℕ) :
    (packedLayout s n k p).leaves ≤ space s n k p ∧
      (packedLayout s n k p).leaves ≤ pathTicks w s n k p links := by
  rw [space_eq, pathTicks, NativeVerifier.pathTicks, ticks_eq]
  dsimp only [packedLayout]
  constructor <;> grind -ring

/-- Load the first m words by ascending literal addresses, starting with blank memory. -/
def literalAdvice {w : ℕ} (m : ℕ) (hm : m ≤ 2 ^ w) (v : ℕ → ℕ)
    (hb : ∀ a < m, Fits w (v a)) :
    List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)) :=
  List.ofFn fun i : Fin m =>
    (⟨i.val, i.isLt.trans_le (hm.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))⟩,
      ⟨v i.val, hb i.val i.isLt⟩)

/-- Literal addresses are consecutive, bounded, and reconstruct any memory zero past `m`. -/
theorem literalAdvice_spec {w m : ℕ} (hm : m ≤ 2 ^ w) {mem : ℕ → ℕ}
    (hb : ∀ a < m, Fits w (mem a)) (zero : ∀ a, m ≤ a → mem a = 0) :
    let advice := literalAdvice m hm mem hb
    (∀ e ∈ advice, e.1.val < 2 ^ w) ∧
      Probe.adviceMemory advice = mem ∧ ∀ i : Fin advice.length, advice[i.val].1.val = i.val := by
  intro advice
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact i.isLt.trans_le hm
  · have writes : Probe.adviceMemory advice =
        Function.extend (Fin.val : Fin m → ℕ) (mem ∘ Fin.val) (fun _ => 0) := by
      dsimp only [advice, literalAdvice, Probe.adviceMemory]
      apply Cslib.ForMathlib.Function.foldl_ofFn_update_eq_extend _
        (fun e : Fin (2 ^ (w + 1)) × Fin (2 ^ w) => e.1.val) (fun e => e.2.val)
      exact Fin.val_injective
    rw [writes]
    funext a
    by_cases ha : a < m
    · exact Fin.val_injective.extend_apply (mem ∘ Fin.val) (fun _ => 0) (⟨a, ha⟩ : Fin m)
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨i, rfl⟩; exact ha i.isLt)]
      exact (zero a (Nat.le_of_not_gt ha)).symm
  · intro i
    simp only [advice, literalAdvice, List.getElem_ofFn]

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
