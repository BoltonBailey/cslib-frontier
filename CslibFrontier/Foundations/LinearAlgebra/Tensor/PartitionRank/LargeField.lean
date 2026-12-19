/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.Basic
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
import CslibFrontier.Foundations.LinearAlgebra.Tensor.PartitionRank.LargeField.Internal.BackwardDual
import Mathlib.FieldTheory.Finiteness

/-!
# Large-field linear partition-rank vs. analytic-rank bound

This module proves the integer-`A` specialization of the large-field linear partition-rank upper
bound for arbitrary-order multilinear forms `T : (∀ k : Fin d, V k) →ₘₗ[F] F` (`d ≥ 2`) over
finite fields `F` of arbitrary characteristic ([MoshkovitzZhu2022], arXiv:2211.05780v2,
Theorem 1.6). In [MoshkovitzZhu2022] Theorem 1.6, the bound is stated for real analytic rank
`AR(T)` and `ε ∈ (0, 1]` as `PR(T) ≤ (2 ^ (d - 1) - 1 + ε) · AR(T)` over fields of size
`|F| ≥ C_d · (AR(T) + 1) ^ (d - 2) / ε`. Specializing to a division-free integer upper bound
`A : ℕ` on analytic rank (`Fintype.card F ^ A * (sliceZeroFinset j T).card ≥
∏ k ≠ j, Fintype.card (V k.val)`, i.e. `AR(T) ≤ A`), whenever
`prkFieldThreshold d A ≤ Fintype.card F` (a polynomial threshold in `A` of degree `d - 2`,
without a `1 / ε` factor at integer bounds), we obtain
`HasPartitionRank ((2 ^ (d - 1) - 1) * A) T` (corresponding to `(2 ^ (d - 1) - 1) · ⌈AR(T)⌉`
for general real `AR(T)`). The linear factor `2 ^ (d - 1) - 1` also matches the doubly-exponential
large-field bound of [CohenMoshkovitz2023] (Theorem 1).

The proof reduces arbitrary finite-dimensional vector spaces `V : Fin d → Type*` to a uniform
coordinate space `Fin N → F` via `Cslib.Tensor.exists_fin_surjective_section`, then delegates the
uniform-coordinate `d ≥ 3` argument to the internal submodules under
`CslibFrontier/Foundations/LinearAlgebra/Tensor/PartitionRank/LargeField/Internal/` (determinantal
rank and adjugate projections, iterated `DualNumber` rings, the polynomial adjugate-projection
tower, Gibbs-walk anchor selection with Schwartz–Zippel, and backward dual-number induction), using
purely algebraic and rational-counting arguments (no `Real`, `Complex`, `MeasureTheory`, algebraic
closure, or localization).

## Main definitions

* `Cslib.Tensor.prkFieldThreshold`: explicit polynomial field-size threshold `Q_d(A)` (`Q_2(A) = 2`
  for `d ≤ 2`, degree `d - 2` in `A` for `d ≥ 3`).

## Main results

* `Cslib.Tensor.hasPartitionRank_of_large_field`: integer-`A` specialization of
  [MoshkovitzZhu2022] Theorem 1.6 — over any finite field `F` with
  `prkFieldThreshold d A ≤ Fintype.card F` (`d ≥ 2`, arbitrary characteristic), an integer
  analytic-rank bound `A` implies `HasPartitionRank ((2 ^ (d - 1) - 1) * A) T`.

## References

* [MoshkovitzZhu2022], arXiv:2211.05780v2, Theorem 1.6 (polynomial-threshold large-field bound
  via local-rank Gibbs walk and differential Schur-complement factorization, here formalized for
  integer analytic-rank bounds `A`; see #15021 for the remaining all-finite-fields Theorem 2
  objective).
* [CohenMoshkovitz2023], Theorem 1 (doubly-exponential large-field bound with constant
  `2 ^ (d - 1) - 1`).
-/

public section

namespace Cslib.Tensor

open scoped BigOperators

/-- Explicit polynomial field-size threshold `Q_d(A)` for `hasPartitionRank_of_large_field`:
`Q_2(A) = 2`, and for `d ≥ 3`,
`Q_d(A) = max (2 * d - 2) (2 * ((A + 2) * ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j - (d - 2)))`. -/
@[expose] def prkFieldThreshold (d A : ℕ) : ℕ :=
  if d ≤ 2 then 2
  else
    let μ := ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j
    max (2 * d - 2) (2 * ((A + 2) * μ - (d - 2)))

/-- Over any finite field `F` of cardinality at least `prkFieldThreshold d A` (`d ≥ 2`, arbitrary
characteristic), any `d`-linear form `T : (∀ k : Fin d, V k) →ₘₗ[F] F` whose mode-`j` slice-zero
density satisfies
`Fintype.card F ^ A * (sliceZeroFinset j T).card ≥ ∏ k ≠ j, Fintype.card (V k.val)`
has partition rank at most `(2 ^ (d - 1) - 1) * A` ([MoshkovitzZhu2022], arXiv:2211.05780v2,
Theorem 1.6, specialized to an integer analytic-rank bound `A`; the `(2 ^ (d - 1) - 1)` linear
constant also appears in [CohenMoshkovitz2023], Theorem 1, over doubly-exponentially large
fields). -/
theorem hasPartitionRank_of_large_field {F : Type*} [Field F] [Fintype F]
    {d : ℕ} (hd : 2 ≤ d) {V : Fin d → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] [∀ k, Fintype (V k)]
    {A : ℕ} (hq : prkFieldThreshold d A ≤ Fintype.card F)
    (T : (∀ k : Fin d, V k) →ₘₗ[F] F) (j : Fin d)
    (hark : Fintype.card F ^ A * (sliceZeroFinset j T).card ≥
      ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val)) :
    HasPartitionRank ((2 ^ (d - 1) - 1) * A) T := by
  by_cases hd2 : d = 2
  · subst hd2
    simpa only [show (2 ^ (2 - 1) - 1) * A = A by omega] using
      hasPartitionRank_two_of_sliceZero T j hark
  · have hd3 : 3 ≤ d := by omega
    have hq_unfold :
        max (2 * d - 2) (2 * ((A + 2) * ∑ j ∈ Finset.range (d - 2), (A + 1) ^ j - (d - 2))) ≤
          Fintype.card F := by
      simpa only [prkFieldThreshold, show ¬ (d ≤ 2) by omega, ↓reduceIte] using hq
    let j0 : Fin d := ⟨0, by omega⟩
    have hark0 : Fintype.card F ^ A * (sliceZeroFinset j0 T).card ≥
        ∏ k : {k : Fin d // k ≠ j0}, Fintype.card (V k.val) := by
      refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := V j0))
      calc Fintype.card (V j0) * ∏ k : {k : Fin d // k ≠ j0}, Fintype.card (V k.val)
          = Fintype.card (V j) * ∏ k : {k : Fin d // k ≠ j}, Fintype.card (V k.val) := by
            rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun k => Fintype.card (V k)) j0,
              Fintype.prod_eq_mul_prod_subtype_ne (fun k => Fintype.card (V k)) j]
        _ ≤ Fintype.card (V j) * (Fintype.card F ^ A * (sliceZeroFinset j T).card) :=
            Nat.mul_le_mul_left _ hark
        _ = Fintype.card (V j0) * (Fintype.card F ^ A * (sliceZeroFinset j0 T).card) := by
            rw [mul_left_comm, card_sliceZeroFinset_mode_symm T j j0, mul_left_comm]
    obtain ⟨N, proj, incl, hri⟩ := exists_fin_surjective_section (F := F) (V := V)
    let T' : (Fin d → Fin N → F) →ₘₗ[F] F := T.compLinearMap proj
    have hark' : Fintype.card F ^ A * (sliceZeroFinset j0 T').card ≥
        ∏ _k : {k : Fin d // k ≠ j0}, Fintype.card F ^ N := by
      simpa only [Fintype.card_fun, Fintype.card_fin] using
        prod_card_le_mul_card_sliceZeroFinset_compLinearMap j0 T
          proj (fun k _ => (hri k).surjective) hark0
    have hprk' := LargeField.Internal.hasPartitionRank_uniform_of_large_field hd3
      ((le_max_left _ _).trans hq_unfold) ((le_max_right _ _).trans hq_unfold) T' hark'
    have hcomp : T'.compLinearMap incl = T := by
      ext x
      simp only [T', MultilinearMap.compLinearMap_apply]
      exact congrArg T (funext fun k => hri k (x k))
    simpa only [hcomp] using hprk'.compLinearMap incl

end Cslib.Tensor

end
