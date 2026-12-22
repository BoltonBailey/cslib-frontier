/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
import CslibFrontier.Foundations.Logic.Function.FoldlUpdate

/-!
# Contiguous advice writes

When the addresses enumerate the initial interval in order, replaying the advice
writes gives the value list with zero outside it. The full address interval is
usable, including its last cell. The version for a public trace with one extra
address bit keeps all writes in the lower half.

## Main results

* `adviceMemory_of_range` reads back consecutive advice writes.
* `exists_range_advice_iff` characterizes inputs admitting a lower-half encoding.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.Probe

/-- Advice at addresses zero through length minus one installs its values in order. -/
theorem adviceMemory_of_range {a w : ℕ} (advice : List (Fin (2 ^ a) × Fin (2 ^ w)))
    (haddr : advice.map (·.1.val) = List.range advice.length) :
    adviceMemory advice = fun i => (advice.map (·.2.val))[i]?.getD 0 := by
  let addr (e : Fin (2 ^ a) × Fin (2 ^ w)) := e.1.val
  let value (e : Fin (2 ^ a) × Fin (2 ^ w)) := e.2.val
  have ha : addr ∘ advice.get = Fin.val := by
    funext j
    have h := congrArg (fun xs => xs[j.val]?) haddr
    simpa [addr, List.get_eq_getElem, j.isLt] using h
  have h := Cslib.ForMathlib.Function.foldl_ofFn_update_eq_extend advice.get addr value
    (ha.symm ▸ Fin.val_injective) (fun _ => 0)
  rw [List.ofFn_get, ha] at h
  unfold adviceMemory
  rw [show _ = _ from h]
  funext i
  by_cases hi : i < advice.length
  · rw [Fin.val_injective.extend_apply (value ∘ advice.get) _ (⟨i, hi⟩ : Fin advice.length)]
    simp [value, hi]
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨j, rfl⟩; exact hi j.isLt)]
    simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)]

/-- A public input admits an ordered advice image in the lower half of the address
space exactly when it fits there and each of its words fits the data width. -/
theorem exists_range_advice_iff (v : ℕ) (input : List ℕ) :
    (∃ advice : List (Fin (2 ^ (v + 1)) × Fin (2 ^ v)),
      advice.length = input.length ∧ (∀ e ∈ advice, Fits v e.1.val) ∧
      advice.map (·.1.val) = List.range advice.length ∧ advice.map (·.2.val) = input ∧
      adviceMemory advice = fun i => input[i]?.getD 0) ↔
    input.length ≤ 2 ^ v ∧ ∀ x ∈ input, Fits v x := by
  constructor
  · rintro ⟨advice, _, ha, haddr, rfl, _⟩
    constructor
    · rw [List.length_map]
      by_contra! h
      have hit := List.mem_range.mpr h
      rw [← haddr] at hit
      obtain ⟨e, he, hval⟩ := List.mem_map.mp hit
      exact (ha e he).ne hval
    · intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact e.2.isLt
  · rintro ⟨hlen, hfit⟩
    let row (i : Fin input.length) : Fin (2 ^ (v + 1)) × Fin (2 ^ v) :=
      (⟨i.val, (i.isLt.trans_le hlen).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ v))⟩,
        ⟨input[i.val], hfit _ (List.getElem_mem i.isLt)⟩)
    have ha : (List.ofFn row).map (·.1.val) = List.range (List.ofFn row).length := by
      apply List.ext_getElem <;> simp [row]
    have hv : (List.ofFn row).map (·.2.val) = input := by
      apply List.ext_getElem <;> simp [row]
    refine ⟨List.ofFn row, List.length_ofFn, ?_, ha, hv, ?_⟩
    · intro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact i.isLt.trans_le hlen
    · rw [adviceMemory_of_range _ ha, hv]

end Cslib.WordRAM.Probe
