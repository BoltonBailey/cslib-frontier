/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: the Coppersmith–Winograd tensors)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
import Mathlib.Tactic.FinCases

/-!
# The big Coppersmith–Winograd tensor `CW_q`

The *big Coppersmith–Winograd tensor* of [Coppersmith and Winograd][CoppersmithWinograd1990],
§7, eq. (10), p. 262 (the right-hand side of that equation without its `O(λ)` term, and with the
superscripts that record the blocks dropped), on `Fin (q + 2) × Fin (q + 2) × Fin (q + 2)` is
`CW_q = ∑_{i=1}^q (e₀ ⊗ eᵢ ⊗ eᵢ + eᵢ ⊗ e₀ ⊗ eᵢ + eᵢ ⊗ eᵢ ⊗ e₀)`
`  + e₀ ⊗ e₀ ⊗ e_{q+1} + e₀ ⊗ e_{q+1} ⊗ e₀ + e_{q+1} ⊗ e₀ ⊗ e₀`.
It is stated here by its structure constants (`Cslib.Tensor.cwTensor`, read through
`Cslib.Tensor.cwTensor_apply`): the `3q + 3` listed basis triples are pairwise distinct, so every
coefficient is `0` or `1`.

Grouping each party's basis as `{e₀}`, `{e₁, …, e_q}`, `{e_{q+1}}` (levels `0`, `1`, `2`,
`Cslib.Tensor.cwLevel`) gives the block decomposition used by the laser method: every nonzero
coefficient has level triple summing to `2` (`Cslib.Tensor.cwLevel_add_of_cwTensor_ne_zero`), as
in [Coppersmith and Winograd][CoppersmithWinograd1990], §7, p. 262.

## Main definitions

* `Cslib.Tensor.cwTensor`: the big Coppersmith–Winograd tensor `CW_q`.
* `Cslib.Tensor.cwLevel`: the level `0`, `1` or `2` of a basis index of `CW_q`.

## Main results

* `Cslib.Tensor.cwLevel_add_of_cwTensor_ne_zero`: the block decomposition of `CW_q` is tight,
  with level triples summing to `2`.

## References

* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990], §7, eq. (10), p. 262
-/

public section

namespace Cslib.Tensor

/-- The big Coppersmith–Winograd tensor `CW_q` on `Fin (q + 2)` in each party:
`∑_{i=1}^q (e₀ ⊗ eᵢ ⊗ eᵢ + eᵢ ⊗ e₀ ⊗ eᵢ + eᵢ ⊗ eᵢ ⊗ e₀) + e₀ ⊗ e₀ ⊗ e_{q+1} +
e₀ ⊗ e_{q+1} ⊗ e₀ + e_{q+1} ⊗ e₀ ⊗ e₀`. The coefficient at `(i, j, k)` is `1` when `(i, j, k)` is
one of these `3q + 3` distinct triples and `0` otherwise (`cwTensor_apply`). -/
def cwTensor (R : Type*) [Zero R] [One R] (q : ℕ) :
    Tensor R (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)) :=
  fun i j k =>
    if (i.val = 0 ∧ j = k ∧ 0 < j.val ∧ j.val ≤ q) ∨
        (j.val = 0 ∧ i = k ∧ 0 < i.val ∧ i.val ≤ q) ∨
        (k.val = 0 ∧ i = j ∧ 0 < i.val ∧ i.val ≤ q) ∨
        (i.val = 0 ∧ j.val = 0 ∧ k.val = q + 1) ∨
        (i.val = 0 ∧ j.val = q + 1 ∧ k.val = 0) ∨
        (i.val = q + 1 ∧ j.val = 0 ∧ k.val = 0)
    then 1 else 0

/-- The structure constants of `CW_q`: the coefficient at `(i, j, k)` is `1` exactly at the
`3q + 3` triples `(0, j, j)`, `(j, 0, j)`, `(j, j, 0)` for `1 ≤ j ≤ q` and `(0, 0, q + 1)`,
`(0, q + 1, 0)`, `(q + 1, 0, 0)`. -/
theorem cwTensor_apply (R : Type*) [Zero R] [One R] (q : ℕ) (i j k : Fin (q + 2)) :
    cwTensor R q i j k =
      if (i.val = 0 ∧ j = k ∧ 0 < j.val ∧ j.val ≤ q) ∨
          (j.val = 0 ∧ i = k ∧ 0 < i.val ∧ i.val ≤ q) ∨
          (k.val = 0 ∧ i = j ∧ 0 < i.val ∧ i.val ≤ q) ∨
          (i.val = 0 ∧ j.val = 0 ∧ k.val = q + 1) ∨
          (i.val = 0 ∧ j.val = q + 1 ∧ k.val = 0) ∨
          (i.val = q + 1 ∧ j.val = 0 ∧ k.val = 0)
      then 1 else 0 := by
  unfold cwTensor
  rfl

/-- The level of a basis index of `CW_q`: `e₀` has level `0`, `e₁, …, e_q` have level `1`, and
`e_{q+1}` has level `2`. -/
@[expose] def cwLevel {q : ℕ} (i : Fin (q + 2)) : ℕ :=
  if i.val = 0 then 0 else if i.val = q + 1 then 2 else 1

/-- The level decomposition of `CW_q` is tight: every nonzero coefficient sits at a level triple
summing to `2`. -/
theorem cwLevel_add_of_cwTensor_ne_zero {R : Type*} [Zero R] [One R] {q : ℕ}
    {i j k : Fin (q + 2)} (h : cwTensor R q i j k ≠ 0) :
    cwLevel i + cwLevel j + cwLevel k = 2 := by
  simp only [cwTensor_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  rcases h.1 with ⟨h1, rfl, h2, h3⟩ | ⟨h1, rfl, h2, h3⟩ | ⟨h1, rfl, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp only [cwLevel] <;> split_ifs <;> omega

/-! ### Boundary witnesses -/

-- `CW_0` is the three single terms `e₀ ⊗ e₀ ⊗ e₁` and its permutations, i.e. the `W` state.
private example (i j k : Fin 2) :
    cwTensor ℕ 0 i j k = if i.val + j.val + k.val = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

-- `CW_1` has `3 · 1 + 3 = 6` nonzero coefficients.
private example :
    (Finset.univ.filter fun t : Fin 3 × Fin 3 × Fin 3 => cwTensor ℕ 1 t.1 t.2.1 t.2.2 ≠ 0).card =
      6 := by
  decide

end Cslib.Tensor
