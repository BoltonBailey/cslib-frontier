/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Resolution
public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.DynamicPsatz
public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.HalfCube
public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Pigeonhole

/-!
# Lovász–Schrijver (`LS`, `LS_+`) and Dynamic Positivstellensatz Proof Systems

Barrel re-exporting the five public submodules under `LovaszSchrijver/` (backed by the privately
imported degree-`2` evaluation and lift-and-project invariant substrate `LovaszSchrijver.Internal`):

* `LovaszSchrijver.Basic`: `LS.Variant` (`boxLift ≤ ls ≤ lsPlus`), `LS.Rule`, `LS.rules`,
  `LS.IsProof`, `LS.DerivableInSize`, `LS.RefutableInSize`, `LS.InRound`, Boolean and fractional
  box soundness, and exact `InRound` / `IsProof` equivalence [LovaszSchrijver1991].
* `LovaszSchrijver.Resolution`: polynomial simulation `Resolution ≤_p LS` (`CNF.IsProof.ls`,
  `CNF.RefutableInSize.ls`) and CNF completeness (`LS.exists_refutableInSize_iff_not_satisfiable`).
* `LovaszSchrijver.DynamicPsatz`: degree-bounded dynamic Positivstellensatz (`DynamicPsatz`),
  `LS ≤_p DynamicPsatz (deg 2)`, formal-degree static equivalence (`formalRefutable_iff_static`),
  fixed-degree separation `StaticPsatz (deg 2) ⊊ DynamicPsatz (deg 2)`, and the `Ω(n)` expander
  Tseitin formal-degree lower bound [GrigorievHirschPasechnik2002].
* `LovaszSchrijver.HalfCube`: exact `LS` and `LS_+` rank `n` on `halfCubeCornerSysPolys n`
  [ChvatalCookHartmann1989] and total separation `boxLift ⊊ LS`.
* `LovaszSchrijver.Pigeonhole`: round-`1`, polynomial-size `LS_+` refutation of `PHP^m_n`, linear
  `LS` rank lower bound `≥ n - 1` on `PHP^{n+1}_n` (`LS ⊊ LS_+`) [GrigorievHirschPasechnik2002],
  and `Resolution ⊊ LS_+` via [Haken1985].

## Scope

* **Distinction between `LS.Variant.boxLift` and `LS_0` (`N_0`):**
  In [LovaszSchrijver1991], the operator `N_0` retains the diagonal Boolean equations `xᵥ² = xᵥ`
  (omitting only symmetry `Y = Yᵀ` of the lifted matrix), whereas `LS.Variant.boxLift` omits
  `±(xᵥ² - xᵥ)` altogether and is sound over `[0, 1]^n`. Accordingly, `boxLift` is strictly
  weaker than `LS_0` (`N_0`), and `halfCubeCornerSysPolys_not_refutable_boxLift` separates
  `boxLift` (not `LS_0`) from `LS`.
* **Distinction between `DynamicPsatz.FormalRefutable` and `DynamicPsatz.RefutableInDegree`:**
  `DynamicPsatz.FormalRefutable` tracks formal degree `k₁ + k₂ ≤ d` across multiplications,
  preventing degree-cancellation shortcuts and matching static `SOS.Psatz.RefutableInDegree` at
  every degree (`formalRefutable_iff_static`). The `Ω(n)` expander Tseitin lower bound
  (`exists_forall_dynamicPsatz_formalRefutable_le`) applies to `FormalRefutable`; total-degree
  dynamic Positivstellensatz (`RefutableInDegree`) is strictly stronger at fixed degree
  (`exists_dynamicPsatz_two_and_not_static_two`) and degree-`2` complete for Boolean CNFs
  (`refutableInDegree_two_iff_not_satisfiable`).

## References

* [L. Lovász, A. Schrijver, *Cones of matrices and set-functions and 0-1 optimization*]
  [LovaszSchrijver1991]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
* [B. Barak, D. Steurer, *Proofs, beliefs, and algorithms through the lens of sum-of-squares*,
  lecture notes][BarakSteurer2016]
* [V. Chvátal, W. Cook, M. Hartmann, *On cutting-plane proofs in combinatorial
  optimization*][ChvatalCookHartmann1989]
* [A. Haken, *The intractability of resolution*][Haken1985]
-/
