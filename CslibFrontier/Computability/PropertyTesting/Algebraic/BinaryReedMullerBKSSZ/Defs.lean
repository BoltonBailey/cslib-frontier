/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest.Repetition
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Foundations.Data.Hamming.PropertyDistance
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.InformationTheory.Hamming

/-!
# Core Definitions for Binary Reed–Muller Distance, AKKLR, and BKSSZ Testing

Public data types and predicates shared across the binary Reed–Muller distance, AKKLR flat
characterization, hyperplane sewing, and BKSSZ soundness development, re-exported by
`CslibFrontier.Computability.PropertyTesting.Algebraic.BinaryReedMullerBKSSZ`.

## Main definitions

* `Cslib.PropertyTesting.ReedMuller.ofBoolTable`: Boolean-to-`ZMod 2` oracle table conversion.
* `Cslib.PropertyTesting.ReedMuller.IsFlatFrame`,
  `Cslib.PropertyTesting.ReedMuller.FlatFrame`: `𝔽₂`-linearly independent frames.
* `Cslib.PropertyTesting.ReedMuller.flatSum`: parity sum over an affine flat `x₀ + span v`.
* `Cslib.PropertyTesting.ReedMuller.relDistRM`: relative Hamming distance to `RM(n, d)`.
* `Cslib.PropertyTesting.ReedMuller.rmFlatTest`: `2 ^ (d + 1)`-query AKKLR–BKSSZ `PCP.LocalTest`.

## References

* [N. Alon, T. Kaufman, M. Krivelevich, S. Litsyn, D. Ron, *Testing Reed–Muller
  Codes*][AlonKaufmanKrivelevichLitsynRon2005]
* [A. Bhattacharyya, S. Kopparty, G. Schoenebeck, M. Sudan, D. Zuckerman, *Optimal Testing of
  Reed–Muller Codes*][BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]
-/

public section

namespace Cslib.PropertyTesting.ReedMuller

open Finset Function
open scoped BigOperators

/-- Boolean-to-`ZMod 2` oracle table conversion matching `Code.reedMuller (ZMod 2) n d`. -/
@[expose] def ofBoolTable {n : ℕ} (g : (Fin n → Bool) → Bool) (x : Fin n → ZMod 2) : ZMod 2 :=
  if g (fun i => decide (x i = 1)) then 1 else 0

/-- Computable `𝔽₂`-linear-independence predicate for `k`-frames in `Fin n → ZMod 2`. -/
@[expose] def IsFlatFrame {n k : ℕ} (v : Fin k → Fin n → ZMod 2) : Prop :=
  ∀ c : Fin k → ZMod 2, (∑ j : Fin k, c j • v j) = 0 → c = 0

/-- Computable `Decidable` instance on `IsFlatFrame v` for `Fintype (FlatFrame n k)`. -/
instance instDecidableIsFlatFrame {n k : ℕ} (v : Fin k → Fin n → ZMod 2) :
    Decidable (IsFlatFrame v) :=
  inferInstanceAs (Decidable (∀ c : Fin k → ZMod 2, (∑ j : Fin k, c j • v j) = 0 → c = 0))

/-- Subtype alias of `k`-dimensional `𝔽₂`-linearly independent frames in `Fin n → ZMod 2`. -/
abbrev FlatFrame (n k : ℕ) : Type :=
  {v : Fin k → Fin n → ZMod 2 // IsFlatFrame v}

/-- Parity sum of `f : (Fin n → ZMod 2) → ZMod 2` over the `2 ^ k`-point flat `x₀ + span v`. -/
@[expose] def flatSum {n k : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) (x₀ : Fin n → ZMod 2)
    (v : Fin k → Fin n → ZMod 2) : ZMod 2 :=
  ∑ c : Fin k → ZMod 2, f (x₀ + ∑ j : Fin k, c j • v j)

/-- Relative Hamming distance from `f` to `Code.reedMuller (ZMod 2) n d`. -/
@[expose] noncomputable def relDistRM (n d : ℕ)
    (f : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  Hamming.relDistToProperty f (Code.reedMuller (ZMod 2) n d : Set _) ⟨0, Submodule.zero_mem _⟩

/-- The **AKKLR–BKSSZ `(d + 1)`-flat `PCP.LocalTest`** (`2 ^ (d + 1)` queries per trial)
[AlonKaufmanKrivelevichLitsynRon2005] [BhattacharyyaKoppartySchoenebeckSudanZuckerman2010]. -/
@[expose] def rmFlatTest (n d : ℕ) :
    PCP.LocalTest (Fin n → Bool) ((Fin n → ZMod 2) × FlatFrame n (d + 1))
      (Fin (d + 1) → ZMod 2) Bool where
  query := fun (x₀, v) c i => decide (x₀ i + ∑ j : Fin (d + 1), c j * v.val j i = 1)
  Accepts _ ans := (∑ c : Fin (d + 1) → ZMod 2, if ans c then (1 : ZMod 2) else 0) = 0

/-- Computable `Decidable` instance on the acceptance predicate of `rmFlatTest n d`. -/
instance instDecidableAcceptsRmFlatTest (n d : ℕ)
    (seed : (Fin n → ZMod 2) × FlatFrame n (d + 1))
    (ans : (Fin (d + 1) → ZMod 2) → Bool) :
    Decidable ((rmFlatTest n d).Accepts seed ans) :=
  inferInstanceAs
    (Decidable ((∑ c : Fin (d + 1) → ZMod 2, if ans c then (1 : ZMod 2) else 0) = 0))

end Cslib.PropertyTesting.ReedMuller
