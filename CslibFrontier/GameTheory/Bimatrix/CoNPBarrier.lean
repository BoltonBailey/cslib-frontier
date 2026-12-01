/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.CoNP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.GameTheory.Bimatrix.PPAD
import CslibFrontier.Computability.Complexity.CookLevin.Completeness

/-!
# `NP = coNP` barrier for reducing `SAT` to two-player Nash equilibrium

Specializes the general `TFNP` / `FNP` barriers of
`CslibFrontier.Computability.Complexity.Classes.TFNP.CoNP` to two-player rational bimatrix Nash
equilibrium (`BimatrixCode.BimatrixNash`, [Papadimitriou2007], Section 2.2, p. 32):

* `NP_eq_coNP_of_SAT_forall_bimatrixNash`: if polynomial-time `f` and `P` satisfy
  `φ ∈ SAT ↔ ∀ w, BimatrixNash (f φ) w → P (φ, w) = true`, then `NP = coNP` for every encoding.
  This uses only `BimatrixNash_mem_FNP` (from `Bimatrix.FNP`), since the biconditional itself
  supplies an existential counterexample witness `w` whenever `φ ∉ SAT`.
* `NP_eq_coNP_of_SAT_adaptiveSearchReduction_bimatrixNash`: if `SAT` has a polynomial-time
  adaptive multi-query Turing reduction (`AdaptiveSearchReduction`) to `BimatrixNash`, then
  `NP = coNP` for every encoding. This uses totality via `BimatrixNash_mem_TFNP` (from
  `Bimatrix.PPAD`).

## Main results

* `Cslib.GameTheory.BimatrixCode.NP_eq_coNP_of_SAT_forall_bimatrixNash`
* `Cslib.GameTheory.BimatrixCode.NP_eq_coNP_of_SAT_adaptiveSearchReduction_bimatrixNash`

## References

* [N. Megiddo and C. H. Papadimitriou, *On Total Functions, Existence Theorems and Computational
  Complexity*][MegiddoPapadimitriou1991]
* [C. H. Papadimitriou, *The Complexity of Finding Nash Equilibria*][Papadimitriou2007],
  Section 2.2, p. 32
-/

public section

namespace Cslib.GameTheory.BimatrixCode

open Cslib.Complexity Turing.MultiTapeTM

/-- **Two-player Nash equilibrium barrier (universal-property form)** ([Papadimitriou2007],
Section 2.2, p. 32): if `SAT` reduces via polynomial-time `f` and `P` to `BimatrixNash` in the
sense that `φ ∈ SAT` iff every Nash equilibrium witness of `f φ` satisfies `P`, then `NP = coNP`.
This corollary relies only on `BimatrixNash_mem_FNP` (not `BimatrixNash_mem_TFNP`), because the
universal biconditional already ensures an existential counterexample `w` when `φ ∉ SAT`. -/
theorem NP_eq_coNP_of_SAT_forall_bimatrixNash
    {f : Cslib.Logic.PL.CNF ℕ → BimatrixCode}
    (hf : ComputableInPolyTime f encCNF encBimatrix)
    {P : Cslib.Logic.PL.CNF ℕ × List Bool → Bool}
    (hP : ComputableInPolyTime P (encPair encCNF encBits) encBool)
    (hiff : ∀ φ, φ ∈ SAT ↔ ∀ w, BimatrixNash (f φ) w → P (φ, w) = true) :
    ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC :=
  NP_eq_coNP_of_NPHard_forall_rel_iff CookLevin.SAT_npHard BimatrixNash_mem_FNP hf hP hiff

/-- **Two-player Nash equilibrium barrier (adaptive Turing reduction form)**
([MegiddoPapadimitriou1991]; [Papadimitriou2007], Section 2.2, p. 32): if `SAT` has a
polynomial-time adaptive multi-query Turing reduction to `BimatrixNash`, then `NP = coNP`.
This corollary uses totality via `BimatrixNash_mem_TFNP`. -/
theorem NP_eq_coNP_of_SAT_adaptiveSearchReduction_bimatrixNash
    (red : AdaptiveSearchReduction encCNF encBimatrix SAT BimatrixNash) :
    ∀ {γ : Type} (encC : γ ↪ List Bool), NP encC = coNP encC :=
  NP_eq_coNP_of_NPHard_adaptiveSearchReduction CookLevin.SAT_npHard BimatrixNash_mem_TFNP red

end Cslib.GameTheory.BimatrixCode
