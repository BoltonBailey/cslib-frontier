/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.NthRoot.Defs

/-!
# Definitions for Subexponential `TC⁰`-GapCAPP and Sparse `TC⁰`-CAPP

Public definitions of the constant-depth and all-depth subexponential-time unweighted-majority
`TC⁰` circuit acceptance probability approximation (CAPP) hypotheses used by the Williams–IKW
closure ([Williams2014], Section 5; [ImpagliazzoKabanetsWigderson2002], Theorem 1.1;
[ChenTell2019], Section 1):

* `Cslib.Circuits.Boolean.Threshold.HasForallSubexpDepthGapCAPP`: fixed-depth `(2 / 3, 1 / 3)`
  subexponential gap CAPP for polynomial-encoding-length `TC⁰` circuits.
* `Cslib.Circuits.Boolean.Threshold.HasForallSubexpTC0GapCAPP`: all-depth subexponential gap CAPP.
* `Cslib.Circuits.Boolean.Threshold.HasSubexpErrorSparseDepthCAPP`: fixed-depth
  subexponential-error-rate sparse `TC⁰` CAPP.
* `Cslib.Circuits.Boolean.Threshold.HasSubexpErrorSparseTC0CAPP`: all-depth
  subexponential-error-rate sparse `TC⁰` CAPP.

## Main definitions

* `Cslib.Circuits.Boolean.Threshold.HasForallSubexpDepthGapCAPP`
* `Cslib.Circuits.Boolean.Threshold.HasForallSubexpTC0GapCAPP`
* `Cslib.Circuits.Boolean.Threshold.HasSubexpErrorSparseDepthCAPP`
* `Cslib.Circuits.Boolean.Threshold.HasSubexpErrorSparseTC0CAPP`

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, JACM 2014, Section 5][Williams2014]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness*, JCSS 2002,
  Theorem 1.1][ImpagliazzoKabanetsWigderson2002]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*, STOC 2019 / ECCC TR18-199, Sections 1 and 5][ChenTell2019]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Turing.MultiTapeTM Cslib.Circuits.Boolean

/-- **Fixed-depth subexponential `TC⁰` gap CAPP** ([Williams2014], Section 5; [ChenTell2019],
Section 1): for fixed depth `d`, every encoding-length exponent `k`, and every root exponent
`r ≥ 1`, there is a deterministic `O(2 ^ Nat.nthRoot r n)`-time algorithm on
`Unbounded.encExtCircuit 1` distinguishing depth-`≤ d`,
`(Unbounded.encExtCircuit 1 c).length ≤ (c.1 + 1) ^ k` unweighted majority `TC⁰` circuits with
acceptance probability `≥ 2 / 3` from those with acceptance probability `≤ 1 / 3`. -/
@[expose] def HasForallSubexpDepthGapCAPP (d : ℕ) : Prop :=
  ∀ (k r : ℕ), 1 ≤ r →
    ∃ (dec : (Σ n, Circuit Unbounded.extSignature n 1) → Bool)
      (T S : (Σ n, Circuit Unbounded.extSignature n 1) → ℕ) (C₀ : ℕ),
      ComputableInOWithOutput dec (Unbounded.encExtCircuit 1) encBool T S ∧
      ∀ c, c.2.depth ≤ d → (Unbounded.encExtCircuit 1 c).length ≤ (c.1 + 1) ^ k →
        (2 * 2 ^ c.1 ≤ 3 * c.2.satCount (Unbounded.extInterpretation majority) → dec c = true) ∧
        (3 * c.2.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ c.1 → dec c = false) ∧
        T c ≤ C₀ * 2 ^ Nat.nthRoot r c.1 + C₀

/-- **All-depth subexponential `TC⁰` gap CAPP** ([Williams2014], Section 5; [ChenTell2019],
Section 1): `HasForallSubexpDepthGapCAPP d` for every constant depth `d`. -/
@[expose] def HasForallSubexpTC0GapCAPP : Prop :=
  ∀ d : ℕ, HasForallSubexpDepthGapCAPP d

/-- **Fixed-depth subexponential-error-rate sparse `TC⁰`-CAPP** (elementary majority-repetition
regime; strictly stronger as a hypothesis than [ChenTell2019] Theorem 4 / Corollary 5, Sections 1
and 5): for fixed depth `d`, there exist size/wire excess `α > 0` and error-exponent parameter
`δ ∈ (0, 1)` such that for every `r ≥ 1`, there is a deterministic `O(2 ^ Nat.nthRoot r m)`-time
algorithm on `Unbounded.encExtCircuit 1` distinguishing depth-`≤ d` sparse unweighted majority
circuits (`size ≤ m ^ (1 + α)` gates and `totalFanIn ≤ m ^ (1 + α)` wires) with error rate at most
`2 ^ (-⌊m ^ (1 - δ)⌋₊)` — i.e., at most `2 ^ (m - ⌊m ^ (1 - δ)⌋₊)` rejecting inputs vs. at most
`2 ^ (m - ⌊m ^ (1 - δ)⌋₊)` accepting inputs (for all `m ≥ M₀`).

Contrast with [ChenTell2019] Theorem 4 / Corollary 5 (Sections 1 and 5), which assumes only
`B(m) = 2 ^ (m ^ (1 - c ^ (-d)))` exceptional inputs (`m ^ (1 + c ^ (-d))` wires) via a `TC⁰`
averaging sampler; the `2 ^ (m - ⌊m ^ (1 - δ)⌋₊)` threshold here is exponentially larger, allowing
bootstrapping via elementary independent majority repetition and padding. Bounding both `size` and
`totalFanIn` ensures polynomial encoding length `O(m ^ (1 + α) log m)` and prevents vacuous dummy
`0`-arity gates. -/
@[expose] def HasSubexpErrorSparseDepthCAPP (d : ℕ) : Prop :=
  ∃ (α δ : ℝ) (M₀ : ℕ), 0 < α ∧ 0 < δ ∧ δ < 1 ∧
    ∀ r : ℕ, 1 ≤ r →
      ∃ (dec : (Σ m, Circuit Unbounded.extSignature m 1) → Bool)
        (T S : (Σ m, Circuit Unbounded.extSignature m 1) → ℕ) (C₀ : ℕ),
        ComputableInOWithOutput dec (Unbounded.encExtCircuit 1) encBool T S ∧
        ∀ c, M₀ ≤ c.1 → c.2.depth ≤ d →
          (c.2.size : ℝ) ≤ (c.1 : ℝ) ^ (1 + α) →
          (c.2.totalFanIn : ℝ) ≤ (c.1 : ℝ) ^ (1 + α) →
          (2 ^ ⌊(c.1 : ℝ) ^ (1 - δ)⌋₊ *
              (2 ^ c.1 - c.2.satCount (Unbounded.extInterpretation majority)) ≤ 2 ^ c.1 →
            dec c = true) ∧
          (2 ^ ⌊(c.1 : ℝ) ^ (1 - δ)⌋₊ *
              c.2.satCount (Unbounded.extInterpretation majority) ≤ 2 ^ c.1 →
            dec c = false) ∧
          T c ≤ C₀ * 2 ^ Nat.nthRoot r c.1 + C₀

/-- **All-depth subexponential-error-rate sparse `TC⁰`-CAPP**:
`HasSubexpErrorSparseDepthCAPP d` for every constant depth `d`. -/
@[expose] def HasSubexpErrorSparseTC0CAPP : Prop :=
  ∀ d : ℕ, HasSubexpErrorSparseDepthCAPP d

end Cslib.Circuits.Boolean.Threshold
