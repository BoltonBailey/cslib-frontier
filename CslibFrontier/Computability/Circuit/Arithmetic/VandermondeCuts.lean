/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.CeilDiv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Logic.Function.DependsOn

/-!
# Vandermonde minor tables across balanced cuts

The minor table of a `k × n` matrix `C` is the function on `{0,1}^n` whose value at the indicator of
a set `I` of `k` columns is the minor `det C_I`, and `0` off the middle layer. The manuscript of
#8623 [Anonymous, Section 3.2][Anonymous2026MonotoneCNF] realizes every Vandermonde minor table, at
distinct parameters, as a scalar specialization of its hard function, and its characteristic-two
lower bound shows that few balanced cuts cannot write all of these tables as sums of products
across them [Anonymous, Proposition 13][Anonymous2026MonotoneCNF].

## Main definitions

* `Matrix.minorTable`: the minor table of a matrix.
* `Cslib.Circuits.VandermondeCutRepresentable`: one list of cuts writing every Vandermonde minor
  table as a sum of products across them.
* `Cslib.Circuits.NoPortsCutBound`: the bound of Proposition 13 on the length of such a list, as a
  proposition about a field.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 3.2 and Proposition 13][Anonymous2026MonotoneCNF]
-/

public section

namespace Matrix

variable {K : Type*} [CommRing K] {k n : ℕ}

/-- The *minor table* of a `k × n` matrix `C`: at `x`, the minor of `C` on the columns where `x` is
`true`, listed in increasing order, or `0` unless there are `k` of them. -/
noncomputable def minorTable (C : Matrix (Fin k) (Fin n) K) (x : Fin n → Bool) : K :=
  if h : (Finset.univ.filter fun i => x i = true).card = k then
    (C.submatrix id ((Finset.univ.filter fun i => x i = true).orderEmbOfFin h)).det
  else 0

/-- The minor table is zero off the middle layer. -/
@[simp] theorem minorTable_of_card_ne (C : Matrix (Fin k) (Fin n) K) {x : Fin n → Bool}
    (h : (Finset.univ.filter fun i => x i = true).card ≠ k) : C.minorTable x = 0 := by
  simp [minorTable, h]

/-- The minor table through any increasing enumeration `f` of the `k` columns where `x` is
`true`. -/
theorem minorTable_eq_det (C : Matrix (Fin k) (Fin n) K) {x : Fin n → Bool} (f : Fin k ↪o Fin n)
    (hf : ∀ c, x (f c) = true) (h : (Finset.univ.filter fun i => x i = true).card = k) :
    C.minorTable x = (C.submatrix id f).det := by
  simp only [minorTable, h, ↓reduceDIte]
  rw [← Finset.orderEmbOfFin_unique' h fun c => by simpa using hf c]

end Matrix

namespace Cslib.Circuits

open Real Filter

/-- One list of `L` sets of between `a` and `b` of the `d` coordinates writes every Vandermonde
minor table as a sum of `L` products of a table of the coordinates in a set and a table of the
others. A Vandermonde minor table is the minor table of `(rectVandermonde v 1 (d / 2))ᵀ`, whose
column `j` is `1, v j, …, v j ^ (d / 2 - 1)`, at distinct parameters `v`. -/
@[expose]
def VandermondeCutRepresentable (K : Type*) [Field K] (d a b L : ℕ) : Prop :=
  ∃ cut : Fin L → Finset (Fin d), (∀ j, a ≤ (cut j).card ∧ (cut j).card ≤ b) ∧
    ∀ v : Fin d → K, Function.Injective v → ∃ A B : Fin L → (Fin d → Bool) → K,
      (∀ j, DependsOn (A j) (cut j)) ∧ (∀ j, DependsOn (B j) (↑(cut j))ᶜ) ∧
      ∀ x, (Matrix.rectVandermonde v 1 (d / 2)).transpose.minorTable x = ∑ j, A j x * B j x

/-- **The cut bound**, adapted from [Anonymous, Proposition 13][Anonymous2026MonotoneCNF], which
proves it over an uncountable algebraically closed field of characteristic two when that
characteristic does not admit ports: for some `c > 0`, every list of `L` cuts with both sides of at
least `d / 3` coordinates writing every Vandermonde minor table over `K` as a sum of products has
`c √d ≤ log (2 d) ^ (5 / 4) log (2 L)`, for every large even `d`. The proposition asks only that
the Zariski closure of the sums contain every Vandermonde minor table; here the sums are exact. The
proposition includes that the field is infinite, as in the manuscript, so that it has distinct
parameters for every `d`: over a finite field the list of no cuts writes every Vandermonde minor
table vacuously once `d` exceeds the number of elements. -/
@[expose] def NoPortsCutBound (K : Type*) [Field K] : Prop :=
  Infinite K ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, Even d → ∀ L : ℕ,
    VandermondeCutRepresentable K d (d ⌈/⌉ 3) (d - d ⌈/⌉ 3) L →
      c * √(d : ℝ) ≤ log (2 * d) ^ (5 / 4 : ℝ) * log (2 * L)

end Cslib.Circuits
