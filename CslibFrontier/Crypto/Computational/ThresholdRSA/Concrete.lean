/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Concrete
public import CslibFrontier.Crypto.Computational.ThresholdRSA.Security
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible

/-!
# Concrete error bounds and refutations for static-corruption threshold RSA

This module provides the concrete error surface (`threshQueryMax`, `threshConcreteError`) and `< 1`
regime criterion (`threshConcreteError_lt_one`) for the explicit pointwise query-indexed reduction
bound `succProbability_staticUnverifiedThreshRSAEufCmaGame_le`
(`CslibFrontier/Crypto/Computational/ThresholdRSA/Security/Reduction.lean`), an existential
asymptotic-style `WithinRSAInversionControl` intermediate step (not a concrete `(q, t, ε)`
transfer; `#5285`), asymptotic recovery of `StaticUnverifiedThreshRSAEUFCMA`, and query-bounded /
`Game.SuccWithin` refutations built on the `1`-query trapdoor forgery witness for Shoup's
`2Δ`-scaled unverified-share threshold RSA core EUF-CMA step
(`CslibFrontier/Crypto/Computational/ThresholdRSA/Security.lean`).

Finite-control `WithinRSAInversionControl` predicates and the trivial-one guessing break for the
underlying RSA unit-preimage inversion game are provided by
`CslibFrontier/Crypto/Computational/RSAUnitInversion/Concrete.lean`.

## Scope and limitations (matching `ThresholdRSA.Security`, `#5293`, `#5285`)

* Covers the **static-corruption, unverified-share, per-message-freshness ROM core step**
  (`staticUnverifiedThreshRSAEufCmaGame`, `StaticUnverifiedThreshRSAEUFCMA`) for fixed `(parties,
  threshold)` and stateless `corrupt → forge`; robustness/verification keys `VK_i`, Chaum-Pedersen
  NIZK proofs, and threshold-quota freshness remain out of scope under `#5293`.
* **Existential `ControlProfile` step vs. explicit query-indexed bound (`#5285`):**
  `exists_withinRSAInversionControl_staticUnverifiedThreshRSA_le` is an existential
  asymptotic-style intermediate step toward `staticUnverifiedThreshRSA_eufCma_of_rsaControlWithin`
  and NOT a concrete `(q, t, ε)` EUF-CMA transfer: for caller-supplied query-polynomial constants
  `(qC, qD)` and `A.IsPPT`, it extracts an adversary-dependent `WithinRSAInversionControl` profile
  `B` via `exists_withinControlProfile_of_isPPTOn` rather than lifting explicit finite-control
  oracle-machine resources of `A` to `B` (tracked under `#5285`). For the explicit pointwise
  query-indexed reduction bound without an existential `ControlProfile`, see
  `succProbability_staticUnverifiedThreshRSAEufCmaGame_le` in
  `CslibFrontier/Crypto/Computational/ThresholdRSA/Security/Reduction.lean`.

## Main definitions

* `Cslib.Crypto.ThresholdRSA.threshQueryMax`,
  `Cslib.Crypto.ThresholdRSA.threshConcreteError`: query-budget envelope `qMax` and concrete
  threshold EUF-CMA error surface built on `threshForgeInputBound`.

## Main results

* `Cslib.Crypto.ThresholdRSA.threshConcreteError_lt_one`: sufficient `< 1` regime criterion on
  `εRSA` and `2 ^ n`.
* `Cslib.Crypto.ThresholdRSA.exists_withinRSAInversionControl_staticUnverifiedThreshRSA_le`:
  existential asymptotic-style intermediate step (not a concrete `(q, t, ε)` transfer; `#5285`)
  extracting a `WithinRSAInversionControl` profile `B` for `staticUnverifiedThreshRSAToUnitRSA`
  at caller-supplied `(qC, qD)` ahead of `gen` and `εRSA`, and bounding per-`n` EUF-CMA success
  probability via `succProbability_staticUnverifiedThreshRSAEufCmaGame_le`.
* `Cslib.Crypto.ThresholdRSA.staticUnverifiedThreshRSA_eufCma_of_rsaControlWithin`: asymptotic
  recovery of `StaticUnverifiedThreshRSAEUFCMA` from negligible finite-control
  `WithinRSAInversionControl` bounds on `rsaUnitInversionGame`.
* `Cslib.Crypto.ThresholdRSA.isQueryBounded_rsaTrapdoorForger`,
  `Cslib.Crypto.ThresholdRSA.succProbability_rsaTrapdoorForger_pure_eq_one`,
  `Cslib.Crypto.ThresholdRSA.not_threshRSASuccWithin_of_key_mass`: `1`-query trapdoor bound,
  exact `= 1` fixed-key break, and `Game.SuccWithin` refutation against any admitting `Within`.

## References

* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold] (static-corruption core setting
  matching `CslibFrontier/Crypto/Computational/ThresholdRSA/Security.lean`).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  §10.6.2, p. 416 (`rsaUnitInversionGame`).
-/

public section

namespace Cslib.Crypto.ThresholdRSA

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Error surface, `< 1` regime, existential control step, and asymptotic recovery -/

/-- Explicit query-budget envelope `qMax` entering
`succProbability_staticUnverifiedThreshRSAEufCmaGame_le`. -/
@[expose] def threshQueryMax (parties threshold keyBound qC qD n : ℕ) : ℕ :=
  qC * (n + threshForgeInputBound parties threshold keyBound + 2) ^ qD + 1

/-- Explicit concrete EUF-CMA error surface `(2 * (qMax + 1)) * εRSA + ((2 * (qMax + 1) * qMax * 5 +
(threshold - 1) * 3) / 2 ^ n)` for `staticUnverifiedThreshRSAEufCmaGame`. -/
@[expose] noncomputable def threshConcreteError (parties threshold keyBound qC qD n : ℕ)
    (εRSA : ℝ≥0) : ℝ≥0 :=
  let qMax := threshQueryMax parties threshold keyBound qC qD n
  (2 * (qMax + 1) : ℝ≥0) * εRSA +
    ((2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3 : ℕ) : ℝ≥0) / (2 ^ n : ℝ≥0)

/-- Non-tautological `< 1` regime criterion for `threshConcreteError`: whenever the RSA-inversion
contribution is at most `1 / 2` and `2 ^ n` exceeds twice the statistical-loss numerator,
`threshConcreteError < 1`. -/
theorem threshConcreteError_lt_one (parties threshold keyBound qC qD n : ℕ) (εRSA : ℝ≥0)
    (hε : (2 * (threshQueryMax parties threshold keyBound qC qD n + 1) : ℝ≥0) * εRSA ≤ 1 / 2)
    (hpow : 2 * (2 * (threshQueryMax parties threshold keyBound qC qD n + 1) *
      threshQueryMax parties threshold keyBound qC qD n * 5 + (threshold - 1) * 3) < 2 ^ n) :
    threshConcreteError parties threshold keyBound qC qD n εRSA < 1 := by
  unfold threshConcreteError
  dsimp only
  set qMax := threshQueryMax parties threshold keyBound qC qD n
  set num := 2 * (qMax + 1) * qMax * 5 + (threshold - 1) * 3
  have hdiv : ((num : ℝ≥0) / (2 ^ n : ℝ≥0)) < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_div_iff₀ h2pos (by positivity)]
    cast_linarith [hpow]
  have hsum : (2 * (qMax + 1) : ℝ≥0) * εRSA + (num : ℝ≥0) / (2 ^ n : ℝ≥0) < 1 / 2 + 1 / 2 :=
    add_lt_add_of_le_of_lt hε hdiv
  simpa only [add_halves] using hsum

/-- Intermediate existential asymptotic-style `ControlProfile` step toward
`staticUnverifiedThreshRSA_eufCma_of_rsaControlWithin` (not a concrete `(q, t, ε)` EUF-CMA
transfer; explicit finite-control lifting of adaptive oracle forgers remains open under `#5285`,
and full `[Shoup2000Threshold]` Theorem 1 remains open under `#5293`): for caller-supplied
query-polynomial constants `(qC, qD)` and uniform strict-PPT `A`, there exists a polynomially
bounded `ControlProfile` `B` certifying `WithinRSAInversionControl` for
`staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A` (fixed ahead of `gen` and `εRSA`)
such that at every `(n, keyBound)` where `gen n` is supported on safe-prime keys with primes
`≥ 2 ^ n`, encoded public-key lengths `≤ keyBound`, and `(qC, qD)`-bounded `A.forge n` queries,
`Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n)` is at most
`threshConcreteError parties threshold keyBound qC qD n (εRSA n B)`. For the explicit pointwise
query-indexed reduction bound without an existential `ControlProfile`, see
`succProbability_staticUnverifiedThreshRSAEufCmaGame_le` in
`CslibFrontier/Crypto/Computational/ThresholdRSA/Security/Reduction.lean`. -/
theorem exists_withinRSAInversionControl_staticUnverifiedThreshRSA_le
    (parties threshold qC qD : ℕ) {A : ThresholdForger} (hA : A.IsPPT) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ n, WithinRSAInversionControl n B
        (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A)) ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAInversionControl εRSA →
        ∀ (n keyBound : ℕ),
          (∀ desc ∈ (gen n).support,
            ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q') →
          (∀ desc ∈ (gen n).support,
            (encRSAPublicKey desc.publicKey).length ≤ keyBound) →
          (∀ input,
            (A.forge n input).IsQueryBounded (qC * (n + input.length + 2) ^ qD)) →
          Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n) ≤
            threshConcreteError parties threshold keyBound qC qD n (εRSA n B) := by
  obtain ⟨B, hB, hwB⟩ := exists_withinControlProfile_of_isPPTOn
    (isPPT_staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD hA)
  refine ⟨B, hB, hwB, fun gen εRSA hRSA n keyBound hw hkey hq => ?_⟩
  have hred := succProbability_staticUnverifiedThreshRSAEufCmaGame_le gen parties threshold
    qC qD A n keyBound hw hkey hq
  have hinv := hRSA n B (staticUnverifiedThreshRSAToUnitRSA parties threshold qC qD A) (hwB n)
  exact hred.trans (add_le_add (mul_le_mul_of_nonneg_left hinv zero_le) le_rfl)

/-- Recover asymptotic `StaticUnverifiedThreshRSAEUFCMA` directly from concrete finite-control
`WithinRSAInversionControl` bounds on `rsaUnitInversionGame` when `εRSA` is negligible on every
polynomially bounded step profile. -/
theorem staticUnverifiedThreshRSA_eufCma_of_rsaControlWithin {gen : RSAGen}
    {parties threshold : ℕ} {εRSA : ℕ → ControlProfile → ℝ≥0}
    (hRSA : Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAInversionControl εRSA)
    (hneg : ∀ B : ControlProfile,
      PolynomiallyBounded B.profile → Negligible fun n => εRSA n B)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      ∃ w : SafePrimeRSAWitness parties threshold desc, 2 ^ n ≤ w.p' ∧ 2 ^ n ≤ w.q')
    (hkey : ∃ c d, ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ c * (n + 1) ^ d) :
    StaticUnverifiedThreshRSAEUFCMA gen parties threshold := by
  intro A hA
  rcases hkey with ⟨cK, dK, hk⟩
  rcases IsOraclePPT.query_bounds hA.2 with ⟨qC, qD, hq⟩
  obtain ⟨B, hB, _, hle⟩ :=
    exists_withinRSAInversionControl_staticUnverifiedThreshRSA_le parties threshold qC qD hA
  have _ : Negligible fun n => εRSA n B := hneg B hB
  have hbound : ∀ᶠ n in Filter.atTop,
      Game.succProbability (staticUnverifiedThreshRSAEufCmaGame gen parties threshold A n) ≤
        threshConcreteError parties threshold (cK * (n + 1) ^ dK) qC qD n (εRSA n B) := by
    filter_upwards [hw, hk] with n hwn hkn
    exact hle gen hRSA n (cK * (n + 1) ^ dK) hwn hkn fun input => (hq n input).1
  dsimp only [threshConcreteError, threshQueryMax, threshForgeInputBound] at hbound
  negligible eventually hbound

/-! ### Query-bounded trapdoor break and concrete `Game.SuccWithin` refutation -/

/-- `rsaTrapdoorForger N dPriv digestBits` always issues at most `1` oracle query. -/
theorem isQueryBounded_rsaTrapdoorForger (N dPriv digestBits n : ℕ) (input : List Bool) :
    ((rsaTrapdoorForger N dPriv digestBits).forge n input).IsQueryBounded 1 := by
  have hq :
      (List.take digestBits <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
          (true, ([] : List Bool))).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  exact (hq.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero 1).le

/-- For any fixed safe-prime key `desc`, `rsaTrapdoorForger` breaks
`staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc)` with exact probability `1`. -/
theorem succProbability_rsaTrapdoorForger_pure_eq_one
    (parties threshold digestBits n : ℕ) (desc : RSADesc)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0) (hbits : desc.modulus < 2 ^ digestBits) :
    Game.succProbability (staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure desc)
      parties threshold (rsaTrapdoorForger desc.modulus desc.d digestBits) n) = 1 :=
  le_antisymm (Game.succProbability_le_one _) <| by
    simpa using succProbability_rsaTrapdoorForger_ge (fun _ => PMF.pure desc)
      parties threshold digestBits n desc hth hm0 hbits

/-- **Concrete `Game.SuccWithin` refutation:** for any concrete admissibility predicate `Within`
admitting the `1`-query trapdoor witness `rsaTrapdoorForger desc.modulus desc.d desc.modulus.size`
at `(n, r)`, if `0 < threshold` and `safePrimeM desc ≠ 0`, any `Game.SuccWithin` bound strictly
below `(gen n desc).toNNReal` at `(n, r)` is refuted. -/
theorem not_threshRSASuccWithin_of_key_mass {Resource : Type*} (gen : RSAGen)
    (parties threshold : ℕ) (desc : RSADesc)
    {Within : ℕ → Resource → ThresholdForger → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource)
    (hth : 0 < threshold) (hm0 : safePrimeM desc ≠ 0)
    (hadmit : Within n r (rsaTrapdoorForger desc.modulus desc.d desc.modulus.size))
    (hε : ε n r < (gen n desc).toNNReal) :
    ¬ Game.SuccWithin (staticUnverifiedThreshRSAEufCmaGame gen parties threshold) Within ε :=
  Game.SuccWithin.not_of_lt n r (rsaTrapdoorForger desc.modulus desc.d desc.modulus.size) hadmit
    (lt_of_lt_of_le hε (succProbability_rsaTrapdoorForger_ge gen parties threshold
      desc.modulus.size n desc hth hm0 (Nat.lt_size_self _)))

end Cslib.Crypto.ThresholdRSA
