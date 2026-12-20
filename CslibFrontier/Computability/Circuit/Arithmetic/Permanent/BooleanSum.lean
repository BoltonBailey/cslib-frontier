/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Matrix.Permanent.TwoEntrySelector

/-!
# Eliminate a selector occurring in one or two permanent entries

If `K` has a scalar `half` with `2 * half = 1`, a Boolean selector placed in one entry of the
`d × d` generic permanent can be summed out as a projection of the `(d + 1) × (d + 1)` generic
permanent. All other entries remain independent variables, in the existing row-major layout.
The selector is the final variable, following the `d * d` ordinary inputs, so the summation
uses the existing `booleanSum`.

[Orzel et al., Claim 13, p. 47:10][OrzelSrinivasanTavenasYehudayoff2025] allows a nonzero scalar
multiplier in projections and therefore states zero extra dimension. The library's
`IsProjection` permits only substitutions: the factor `2` is represented by a separate scalar
block, costing one extra matrix dimension. The explicit half hypothesis is essential to this
construction; it holds over fields of characteristic other than two. Membership in VNP and
formula simulation have their separately proved, more general ring/semiring scopes.

Over a commutative ring with a half, two distinct entries may carry the same selector.
The three-vertex gadget of [Orzel et al., §3.2][OrzelSrinivasanTavenasYehudayoff2025] sums
over their simultaneous substitutions in dimension `d + 3`. The argument covers entries
sharing a row or a column. Elimination of arbitrary repeated selectors and the conversion of
VP-based witnesses to formulas remain open in #321.

## Main results

* `Cslib.Circuits.Arithmetic.isProjection_booleanSum_entry_permanent`: one extra dimension
  eliminates a selector in one entry, when `2` has a half.
* `Cslib.Circuits.Arithmetic.isProjection_booleanSum_twoEntries_permanent`: three extra
  dimensions eliminate a selector occupying two distinct entries.

## References

* [I. Orzel et al.][OrzelSrinivasanTavenasYehudayoff2025], *The Algebraic Cost of a Boolean Sum*,
  §3.2, proof of Claim 8, and §3.3, Claim 13
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial
open Cslib.ForMathlib.Matrix (twoEntrySelector twoEntrySelector.links twoEntrySelector.block
  permanent_twoEntrySelector)

universe u

variable {K : Type u} [CommSemiring K] {d : ℕ}

private def entryAssignment {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (b : K) :
    Fin n → Fin n ⊕ K :=
  fun k => if p k then .inr b else .inl k

private def selectorAssignment {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    Fin n → Fin (n + 1) ⊕ K :=
  fun k => .inl (if p k then Fin.natAdd n 0 else Fin.castAdd 1 k)

private theorem projection_permanent_entry (i j : Fin d) (b : K) :
    projection (entryAssignment (· = finProdFinEquiv (i, j)) b) (genericMatrix K d).permanent =
      ((genericMatrix K d).updateRow i
        (Function.update (genericMatrix K d i) j (C b))).permanent := by
  rw [AlgHom.map_permanent]
  exact congrArg Matrix.permanent <| Matrix.ext fun r c => by
    by_cases hr : r = i <;> by_cases hc : c = j <;>
      simp [genericMatrix, entryAssignment, Matrix.updateRow_apply, hr, hc]

private theorem booleanSum_selector (p : Fin (d * d) → Prop) [DecidablePred p] :
    booleanSum 1 (projection (selectorAssignment (K := K) p) (genericMatrix K d).permanent) =
      projection (entryAssignment p 0) (genericMatrix K d).permanent +
        projection (entryAssignment p 1) (genericMatrix K d).permanent := by
  rw [booleanSum, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  simp_rw [projection_projection]
  congr 1 <;> congr 2 <;> funext k <;> by_cases hk : p k <;>
    simp [selectorAssignment, entryAssignment, booleanAssignment, hk]

/-- A selector occurring in one matrix entry can be summed out using a permanent with one
extra dimension, under the explicit half-of-two hypothesis. The selector is the last variable;
the ordinary inputs retain the existing row-major order. -/
theorem isProjection_booleanSum_entry_permanent (i j : Fin d) (half : K)
    (hhalf : 2 * half = 1) :
    IsProjection
      (booleanSum 1 (projection
        (fun k : Fin (d * d) => Sum.inl
          (if k = finProdFinEquiv (i, j) then Fin.natAdd (d * d) 0 else Fin.castAdd 1 k))
        (genericMatrix K d).permanent))
      (genericMatrix K (d + 1)).permanent := by
  change IsProjection
    (booleanSum 1 (projection (selectorAssignment (K := K) (· = finProdFinEquiv (i, j)))
      (genericMatrix K d).permanent)) _
  rw [booleanSum_selector, projection_permanent_entry, projection_permanent_entry]
  simp only [map_zero, map_one]
  rw [Matrix.permanent_updateRow_update_zero_add_one _ i j (C half)
    (by rw [← map_ofNat C 2, ← map_mul, hhalf, map_one])]
  simpa only [mul_comm (2 : MvPolynomial (Fin (d * d)) K)] using
    IsProjection.permanent_mul
      ⟨entryAssignment (· = finProdFinEquiv (i, j)) half, projection_permanent_entry i j half⟩
      ⟨fun _ => .inr 2, by
        rw [Matrix.permanent_unique]
        simpa only [genericMatrix, Matrix.of_apply, projection_X, Sum.elim_inr] using
          map_ofNat C 2⟩

section TwoEntries

variable {S : Type u} [CommRing S]

/-- The simultaneous Boolean sum in two distinct entries projects to the permanent in three
extra dimensions over any commutative ring with a half. The final variable is their common
selector. All other entries keep their row-major indices. -/
theorem isProjection_booleanSum_twoEntries_permanent (e f : Fin d × Fin d) (hef : e ≠ f)
    (half : S) (hhalf : 2 * half = 1) :
    IsProjection
      (booleanSum 1 (projection
        (fun k : Fin (d * d) => Sum.inl
          (if k = finProdFinEquiv e ∨ k = finProdFinEquiv f then Fin.natAdd (d * d) 0
           else Fin.castAdd 1 k))
        (genericMatrix S d).permanent))
      (genericMatrix S (d + 3)).permanent := by
  let p (k : Fin (d * d)) := k = finProdFinEquiv e ∨ k = finProdFinEquiv f
  let A (b : S) : Matrix (Fin d) (Fin d) (MvPolynomial (Fin (d * d)) S) :=
    Matrix.of fun i j => if (i, j) = e ∨ (i, j) = f then C b else X (finProdFinEquiv (i, j))
  have specialize (b : S) :
      projection (entryAssignment p b) (genericMatrix S d).permanent = (A b).permanent := by
    rw [AlgHom.map_permanent]
    refine congrArg Matrix.permanent (Matrix.ext fun i j => ?_)
    by_cases h : (i, j) = e ∨ (i, j) = f <;> simp [p, A, genericMatrix, entryAssignment, h]
  have units : A 0 + Matrix.single f.1 f.2 1 + Matrix.single e.1 e.2 1 = A 1 := by
    apply Matrix.ext
    intro i j
    have weight (g : Fin d × Fin d) :
        Matrix.single g.1 g.2 (1 : MvPolynomial (Fin (d * d)) S) i j =
          if (i, j) = g then 1 else 0 := by
      simp only [Matrix.single_apply, Prod.ext_iff]
      simp only [eq_comm (a := i), eq_comm (a := j)]
    by_cases he : (i, j) = e <;> by_cases hf : (i, j) = f
    · exact (hef (he.symm.trans hf)).elim
    all_goals simp [A, Matrix.add_apply, weight, he, hf, hef, Ne.symm hef]
  have ports (u v : Fin d) :
      IsSubstMatrix (twoEntrySelector.links u v :
        Matrix (Fin d) (Fin 3) (MvPolynomial (Fin (d * d)) S)) := by
    intro i k
    fin_cases k <;> simp [twoEntrySelector.links] <;> split <;> simp
  have entries : IsSubstMatrix (twoEntrySelector (A 0) e f (C half)) := by
    refine IsSubstMatrix.fromBlocks ?_ (ports _ _) (fun i j => ports _ _ j i) ?_
    · intro i j
      dsimp [A]
      split <;> simp
    · intro i j
      refine ⟨.inr (twoEntrySelector.block half i j), ?_⟩
      fin_cases i <;> fin_cases j <;> simp [twoEntrySelector.block]
  change IsProjection
    (booleanSum 1 (projection (selectorAssignment (K := S) p) (genericMatrix S d).permanent)) _
  rw [booleanSum_selector, specialize, specialize]
  have h := entries.isProjection_permanent
  rw [permanent_twoEntrySelector, units, ← map_ofNat C 2, ← map_mul, hhalf, map_one,
    one_mul, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm (A 1).permanent] at h
  exact h

end TwoEntries

end Cslib.Circuits.Arithmetic
