/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence.Defs
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.RP
public import Mathlib.Data.List.TFAE

import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Williams
import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.WilliamsLowDepth
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.CAPPEquivalence
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP

/-!
# Conditional-Reduction and Circuit-Barrier Atlas for `NEXP` Lower Bounds

This module synthesizes formalized results across nondeterministic `CAPP` characterizations
(`CAPPEquivalence`), Razborov–Rudich [RazborovRudich1997] / Williams constructive useful-property
characterizations (`NaturalProof.Williams`, `NaturalProof.WilliamsLowDepth`), easy-witness
collapses (`EasyWitness.NEXPEqEXP`), and unrestricted-constant division-free Kabanets–Impagliazzo
derandomization steps (`Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted`) into multi-way
`List.TFAE` equivalences and cross-area conditional-reduction chains.

## Proved boundary vs. open regimes

* **Unconditionally proved (`ACC⁰`):** Williams's separation `NEXP ⊄ ACC⁰`
  (`SymAnd.not_forall_NEXP_mem_ACC0`, [Williams2014]) yields an unconditional infinitely-often
  nonempty, `P/O(log N)`-constructive property useful against `ACC⁰`
  (`exists_useful_ACC0_PWithAdvice_log_unconditional` in `NaturalProof.WilliamsLowDepth`),
  witnessing that the constructive useful-property interface is unconditionally inhabited at
  `ACC⁰`.
* **Open regimes (`TC⁰`, `NCᵏ` for `k ≥ 1`, `⋃ k, NC k`, `P/poly`):** For each of these classes,
  Section 1 establishes exact multi-way `List.TFAE` equivalences between `NEXP` lower bounds,
  infinitely-often subexponential nondeterministic `±1/12`-`CAPP` with sublinear advice, and
  i.o.-nonempty `P/O(log N)`-constructive useful properties. Callers with fast deterministic SAT
  algorithms (e.g., `WilliamsNCAndPPoly`, and at `k = 1` `WilliamsFormulaPoly` via
  `hasSuperpolySavingsNCSAT_one_of_fast_FormulaSAT` and `FormulaPoly_eq_NC_one`) compose directly
  with these `List.TFAE` equivalences, while Section 2 records cross-area chains from class-level
  derandomization (`coRP ⊆ NP`, `coRP ⊆ NSUBEXP`, the strongest class-level premises in
  `KabanetsImpagliazzo.Unrestricted`, alongside its weaker problem-specific `ModPIT` premises) and
  `NEXP ≠ MA` (already implied by `NEXP ≠ EXP` via `MA_subset_SigmaP_two`, `SigmaP_subset_EXP`,
  and `EXP_subset_NEXP`).

## Model and scope notes

* **Usefulness convention (`a.e.` vs. `i.o.`):** As in `NaturalProof.Williams` and
  `NaturalProof.WilliamsLowDepth`, usefulness is `NaturalProof.IsUseful Λ C` (`a.e.`-exclusion,
  matching [Williams2016, Footnote 10]) paired with `∃ᶠ n in Filter.atTop, (C n).Nonempty`; inside
  the existential equivalences this coincides with the `i.o.`-usefulness form of
  [Williams2016, Theorem 1.1].
* **Parity-thinning fourth equivalence at `TC⁰`:** The fourth proposition in
  `tfae_not_NEXP_subset_TC0` adds `¬ IsLarge C ∧ ¬ IsNatural PPoly C` unconditionally (via parity
  thinning of input lengths, exploiting the `∃ᶠ n` vs. `∀ᶠ n` quantifier asymmetry in `IsLarge`)
  with no cryptographic assumption.
* **Arithmetic-circuit Kabanets–Impagliazzo scope (#16470, #891):** The algebraic permanent
  lower-bound disjuncts in
  `ioSubexpNondetCAPP_and_useful_or_perm_not_subexpCircuits_of_coRP_subset_NP` and
  `ioSubexpNondetCAPP_and_useful_or_perm_notMem_VP_of_coRP_subset_NSUBEXP` are proved via
  `Circuit.Arithmetic.KabanetsImpagliazzo.Unrestricted` (using large-prime `ModPIT`), yielding
  unrestricted-constant division-free `ℤ`-circuit lower bounds—
  `¬ (permFamily ℤ).HasSubexpSizeCircuits` and `permFamily ℤ ∉ VP ℤ`—without charging binary
  constant bit lengths. Sibling modules already formalize encoded-bit-size rational circuits with
  division (`KabanetsImpagliazzo.Division`) and word-returning `PWithFunctionOracle` bridges for
  `intPermanentOracle` (`KabanetsImpagliazzo.FunctionOracle`: encoded-bit-size `ℤ` and
  encoded-bit-size `ℚ`-division under `IntPIT ∈ NP`, plus unrestricted-constant `VP ℤ` under
  `ModPIT ∈ NP`). Only unrestricted-constant division-capable `AlgP/poly` / `VPDiv ℚ` and
  unrestricted `IntPIT`/`PIT`-only `VP ℤ` bridges remain open under #16470 and #891.

## Main results (in `Cslib.Complexity.AlgorithmsToLowerBounds`)

* `tfae_not_NEXP_subset_PPoly`:
  3-way `List.TFAE` bridging `NEXP ⊄ P/poly`, `HasIOSubexpNondetCAPPForPPoly`, and
  i.o.-nonempty `P/O(log N)`-constructive properties useful against `P/poly`.
* `tfae_not_NEXP_subset_TC0`:
  4-way `List.TFAE` bridging `NEXP ⊄ TC⁰`, `HasIOSubexpNondetCAPPForTC0`, i.o.-nonempty
  `P/O(log N)`-constructive properties useful against `TC⁰`, and non-large / non-natural ones.
* `tfae_not_NEXP_subset_NC`:
  3-way `List.TFAE` for `NCᵏ` (`k ≥ 1`).
* `tfae_not_NEXP_subset_iUnion_NC`:
  3-way `List.TFAE` for `NC/poly = ⋃ k, NC k`.
* `ioSubexpNondetCAPP_and_useful_or_perm_not_subexpCircuits_of_coRP_subset_NP`,
  `ioSubexpNondetCAPP_and_useful_or_perm_notMem_VP_of_coRP_subset_NSUBEXP`:
  restricted-model intermediate steps (unrestricted-constant division-free Kabanets–Impagliazzo ×
  Williams synthesis from `coRP ⊆ NP` and `coRP ⊆ NSUBEXP`; only unrestricted-constant
  division-capable `AlgP/poly` / `VPDiv ℚ` and unrestricted `IntPIT`/`PIT`-only `VP ℤ` bridges
  remain open under #16470 and #891).
* `ioSubexpNondetCAPP_and_useful_PPoly_of_NEXP_ne_MA`:
  easy-witness contrapositive synthesis from `NEXP ≠ MA`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, 2007 web draft][AroraBarak07]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
* [R. R. Williams, *Nonuniform ACC circuit lower bounds*][Williams2014]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

namespace Cslib.Complexity.AlgorithmsToLowerBounds

open Filter Turing.MultiTapeTM
open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.NaturalProof
open Cslib.Circuits.Arithmetic Cslib.Complexity

/-! ### 1. Multi-way `List.TFAE` equivalences across the circuit spine -/

private theorem tfae_three {P₁ P₂ P₃ : Prop} (h₁₂ : P₁ ↔ P₂) (h₁₃ : P₁ ↔ P₃) :
    List.TFAE [P₁, P₂, P₃] :=
  List.tfae_of_forall (b := P₁) fun _ hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Iff.rfl
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h₁₂.symm
      · rcases List.mem_singleton.mp hp with rfl
        exact h₁₃.symm

/-- **Three-way `NEXP ⊄ P/poly` equivalence** unifying `CAPPEquivalence`
([ImpagliazzoKabanetsWigderson2002]; [Williams2016]) and `NaturalProof.Williams`
([Williams2016, Theorem 1.1 & Footnote 10]): `NEXP ⊄ P/poly`, infinitely-often subexponential
nondeterministic `±1/12`-`CAPP` for `P/poly` with sublinear advice, and the existence of an
i.o.-nonempty `P/O(log N)`-constructive property useful against `P/poly` are all equivalent. -/
theorem tfae_not_NEXP_subset_PPoly :
    List.TFAE
      [ ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly
      , HasIOSubexpNondetCAPPForPPoly
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful PPoly C ∧
          ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1)) ] :=
  tfae_three not_NEXP_subset_PPoly_iff_ioSubexpNondetCAPP
    (((exists_congr fun _ => and_congr_right fun _ => mem_PPolyOn_encBits_iff.not.symm).trans
      Set.not_subset.symm).trans not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log)

/-- **Four-way `NEXP ⊄ TC⁰` equivalence** unifying `CAPPEquivalence` and
`NaturalProof.WilliamsLowDepth` ([Williams2016, Theorem 1.1 & Footnote 10]): `NEXP ⊄ TC⁰`,
infinitely-often subexponential nondeterministic `CAPP` for polynomial-fan-in `TC⁰`, an
i.o.-nonempty `P/O(log N)`-constructive property useful against `TC⁰`, and an i.o.-nonempty
`P/O(log N)`-constructive property useful against `TC⁰` that additionally fails `IsLarge` and
`IsNatural PPoly` (via unconditional parity thinning) are all equivalent. -/
theorem tfae_not_NEXP_subset_TC0 :
    List.TFAE
      [ ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0
      , HasIOSubexpNondetCAPPForTC0
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful TC0 C ∧
          ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1))
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful TC0 C ∧
          (∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∧
          ¬ IsLarge C ∧
          ¬ IsNatural PPoly C ] :=
  List.tfae_of_forall
    (b := ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ TC0) fun _ hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Iff.rfl
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact not_NEXP_subset_TC0_iff_ioSubexpNondetCAPP.symm
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact not_NEXP_subset_TC0_iff_exists_useful_PWithAdvice_log.symm
          · rcases List.mem_singleton.mp hp with rfl
            exact not_NEXP_subset_TC0_iff_exists_useful_nonLarge.symm

/-- **Three-way `NEXP ⊄ NCᵏ` equivalence** (`k ≥ 1`) unifying `CAPPEquivalence` and
`NaturalProof.WilliamsLowDepth` ([Williams2016, Theorem 1.1 & Footnote 10]): `NEXP ⊄ NCᵏ`,
infinitely-often subexponential nondeterministic `CAPP` for `NCᵏ`, and an i.o.-nonempty
`P/O(log N)`-constructive property useful against `NCᵏ` are all equivalent. -/
theorem tfae_not_NEXP_subset_NC {k : ℕ} (hk : 1 ≤ k) :
    List.TFAE
      [ ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ NC k
      , HasIOSubexpNondetCAPPForNC k
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful (NC k) C ∧
          ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1)) ] :=
  tfae_three (not_NEXP_subset_NC_iff_ioSubexpNondetCAPP hk)
    (not_NEXP_subset_NC_iff_exists_useful_PWithAdvice_log k)

/-- **Three-way `NEXP ⊄ ⋃ k, NC k` (`NC/poly`) equivalence** unifying `CAPPEquivalence` and
`NaturalProof.WilliamsLowDepth` ([Williams2016, Theorem 1.1 & Footnote 10]): `NEXP ⊄ ⋃ k, NC k`,
infinitely-often subexponential nondeterministic `CAPP` for every level `NCᵏ` (`k ≥ 1`), and a
single i.o.-nonempty `P/O(log N)`-constructive property useful against `⋃ k, NC k` are all
equivalent. -/
theorem tfae_not_NEXP_subset_iUnion_NC :
    List.TFAE
      [ ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ ⋃ k, NC k
      , ∀ k : ℕ, 1 ≤ k → HasIOSubexpNondetCAPPForNC k
      , ∃ C : ∀ n, Set (BooleanFunction n),
          (∃ᶠ n in atTop, (C n).Nonempty) ∧
          IsUseful (⋃ k, NC k) C ∧
          ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
            PWithAdvice (fun N => c * (Nat.log 2 N + 1)) ] :=
  tfae_three not_NEXP_subset_iUnion_NC_iff_forall_ioSubexpNondetCAPP
    not_NEXP_subset_iUnion_NC_iff_exists_useful_PWithAdvice_log

/-! ### 2. Cross-area conditional-reduction chains -/

private theorem ioSubexpNondetCAPP_and_useful_PPoly_of_sep
    (h : ∃ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits ∧ L ∉ PPoly) :
    HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  ⟨(tfae_not_NEXP_subset_PPoly.out 1 2).mp h, (tfae_not_NEXP_subset_PPoly.out 1 3).mp h⟩

/-- Restricted-model intermediate step (after [KabanetsImpagliazzo2004], [AroraBarak07]):
division-free `ℤ`-circuits with unrestricted integer constants via large-prime `ModPIT`, not the
full cited theorem (#16470 and #891 remain open). If `coRP encBits ⊆ NP encBits`, then either
`P/poly` admits both infinitely-often subexponential nondeterministic `CAPP` and an i.o.-nonempty
`P/O(log N)`-constructive useful property, or `permFamily ℤ` has no division-free integer
arithmetic circuits of subexponential gate count (`PolynomialFamily.HasSubexpSizeCircuits`).
Combines `kabanets_impagliazzo_subexp_of_coRP_subset_NP` in `KabanetsImpagliazzo.Unrestricted`
with `tfae_not_NEXP_subset_PPoly` ([ImpagliazzoKabanetsWigderson2002], [Williams2016]);
encoded-bit-size rational-division circuits (`KabanetsImpagliazzo.Division`) and word-returning
`PWithFunctionOracle intPermanentOracle` bridges (`KabanetsImpagliazzo.FunctionOracle`, covering
encoded-bit-size `ℤ` and `ℚ`-division under `IntPIT ∈ NP`, plus unrestricted-constant `VP ℤ`
under `ModPIT ∈ NP`) are already formalized, so only unrestricted-constant division-capable
`AlgP/poly` / `VPDiv ℚ` and unrestricted `IntPIT`/`PIT`-only `VP ℤ` bridges remain open under
#16470 and #891. -/
theorem ioSubexpNondetCAPP_and_useful_or_perm_not_subexpCircuits_of_coRP_subset_NP
    (h : coRP encBits ⊆ NP encBits) :
    (HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∨
      ¬ (permFamily ℤ).HasSubexpSizeCircuits :=
  (kabanets_impagliazzo_subexp_of_coRP_subset_NP h).imp_left
    ioSubexpNondetCAPP_and_useful_PPoly_of_sep

/-- Restricted-model intermediate step (after [KabanetsImpagliazzo2004], [AroraBarak07]):
division-free `ℤ`-circuits with unrestricted integer constants via large-prime `ModPIT`, not the
full cited theorem (#16470 and #891 remain open). If `coRP encBits ⊆ NSUBEXP encBits`, then either
`P/poly` admits both infinitely-often subexponential nondeterministic `CAPP` and an i.o.-nonempty
`P/O(log N)`-constructive useful property, or `permFamily ℤ ∉ VP ℤ`. Combines
`kabanets_impagliazzo_VP_of_coRP_subset_NSUBEXP` in `KabanetsImpagliazzo.Unrestricted` with
`tfae_not_NEXP_subset_PPoly` ([ImpagliazzoKabanetsWigderson2002], [Williams2016]);
encoded-bit-size rational-division circuits (`KabanetsImpagliazzo.Division`) and word-returning
`PWithFunctionOracle intPermanentOracle` bridges (`KabanetsImpagliazzo.FunctionOracle`, covering
encoded-bit-size `ℤ` and `ℚ`-division under `IntPIT ∈ NP`, plus unrestricted-constant `VP ℤ`
under `ModPIT ∈ NP`) are already formalized, so only unrestricted-constant division-capable
`AlgP/poly` / `VPDiv ℚ` and unrestricted `IntPIT`/`PIT`-only `VP ℤ` bridges remain open under
#16470 and #891. -/
theorem ioSubexpNondetCAPP_and_useful_or_perm_notMem_VP_of_coRP_subset_NSUBEXP
    (h : coRP encBits ⊆ NSUBEXP encBits) :
    (HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∨
      permFamily ℤ ∉ VP ℤ :=
  (kabanets_impagliazzo_VP_of_coRP_subset_NSUBEXP h).imp_left
    ioSubexpNondetCAPP_and_useful_PPoly_of_sep

/-- **Easy-witness contrapositive (`NEXP ≠ MA`)**: if `NEXP enc ≠ MA enc` for any instance encoding
`enc : α ↪ List Bool`, then `P/poly` admits infinitely-often subexponential nondeterministic `CAPP`
and an i.o.-nonempty `P/O(log N)`-constructive useful property (combining `EasyWitness.NEXPEqEXP`,
`CAPPEquivalence`, and `NaturalProof.Williams`; [ImpagliazzoKabanetsWigderson2002],
[Williams2016]). -/
theorem ioSubexpNondetCAPP_and_useful_PPoly_of_NEXP_ne_MA
    {α : Type} {enc : α ↪ List Bool} (h : NEXP enc ≠ MA enc) :
    HasIOSubexpNondetCAPPForPPoly ∧
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          PWithAdvice (fun N => c * (Nat.log 2 N + 1)) := by
  refine ioSubexpNondetCAPP_and_useful_PPoly_of_sep ?_
  by_contra hAll
  push Not at hAll
  exact h (NEXP_eq_MA_of_NEXP_subset_PPoly hAll enc)

end Cslib.Complexity.AlgorithmsToLowerBounds
