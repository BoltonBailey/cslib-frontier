/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.RSAUnitInversion.Concrete
public import CslibFrontier.Crypto.Computational.ShamirIBS.Security
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Concrete Security Bounds, Finite-Control Transfers, and Separations for RSA Shamir IBS

Packages the adaptive EUF-ID-CMA forking reduction of
`CslibFrontier/Crypto/Computational/ShamirIBS/Security.lean` together with explicit concrete
error bounds, `< 1` parameter regimes, intermediate existential finite-control `ControlProfile`
unpackings, asymptotic recovery, and concrete attack separations for word-level RSA Shamir
identity-based signatures:

* **Concrete error bound & `< 1` regime (`shamirConcreteError`, `shamirConcreteError_lt_one`):**
  Packages the exact `ℝ≥0` overhead of `succProbability_shamirIBSEufIdCma_le` for saved-coin budget
  `B`, challenge width `w`, security parameter `n`, and RSA inversion bound `εRSA`, and proves an
  explicit parameter regime keeping `shamirConcreteError B w n εRSA < 1`.
* **Unit-RSA & standard-RSA concrete bounds (`succProbability_shamirIBSEufIdCma_le_concrete`,
  `succProbability_shamirIBSEufIdCma_le_rsaInversion`):** Bounds `shamirIBSEufIdCmaGame` against
  both `shamirToRSAInverter` in `rsaUnitInversionGame` and `unitRSAToRSA (shamirToRSAInverter ...)`
  in standard `rsaInversionGame` (via `succProbability_rsaUnitInversionGame_le`).
* **Intermediate existential finite-control unpackings & asymptotic recovery (`#4088`, `#5285`):**
  Using `Cslib.Crypto.WithinRSAInversionControl`, `exists_withinRSAInversionControl_unitRSAToRSA`,
  `rsaUnitOneWay_of_controlWithin`, and `rsaOneWay_of_controlWithin` from
  `CslibFrontier/Crypto/Computational/RSAUnitInversion/Concrete.lean`, unpacks `IsPPT` into
  `(gen, εRSA, program)`-independent existential per-forger `ControlProfile` realizations for both
  reductions and recovers asymptotic `RSAUnitOneWay`, `RSAOneWay`, and `ShamirIBS.EUFIDCMA`. The
  per-forger `ControlProfile` unpackings (`exists_withinRSAInversionControl_shamirToRSAInverter`,
  `exists_withinRSAInversionControl_unitRSAShamirInverter`,
  `exists_withinRSAInversionControl_shamirIBSEufIdCma_le`, and
  `exists_withinRSAInversionControl_shamirIBSEufIdCma_le_rsaInversion`) are intermediate
  `IsPPTOn`-level steps rather than concrete finite-`n` `Game.SuccWithin` transfers: they establish
  no explicit overhead map from `(k, Nat.card Control, c, d, keyC, keyD)` to `b` (finite-control
  oracle-machine overhead lifting remains open under `#4088` and `#5285`) and therefore do not by
  themselves yield a concrete `< 1` bound at a fixed `n` against an arbitrary profile-dependent
  surface `εRSA`.
* **Sharpness & refutation witnesses (`zeroQueryOneForger`, `signReplayForger`, `eOneForger`):**
  - `zeroQueryOneForger`: `0`-query uniform strict-PPT forger outputting `(1, 1)`, succeeding with
    exact totient-inverse average `(∑' desc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹)` and
    refuting `EUFIDCMA` on any totient-bounded generator.
  - `signReplayForger`: `1`-`sign`-query uniform strict-PPT forger replaying `(t, s)` on a fresh
    message `[true]`, succeeding with probability at least `(2 ^ challengeWidth n)⁻¹` for every
    `RSAGen` and `challengeWidth` and refuting `EUFIDCMA` whenever `1 / 2 ^ challengeWidth n` is
    non-negligible.
  - `eOneForger`: `1`-`hashId`-query uniform strict-PPT forger succeeding with probability `1`
    whenever `desc.e = 1`, witnessing the necessity of exponent lower bounds.

## Main definitions

* `Cslib.Crypto.ShamirIBS.shamirConcreteError`: concrete `ℝ≥0` EUF-ID-CMA forking error bound.
* `Cslib.Crypto.ShamirIBS.zeroQueryOneForger`, `Cslib.Crypto.ShamirIBS.signReplayForger`,
  `Cslib.Crypto.ShamirIBS.eOneForger`: `0`-query and `1`-query uniform strict-PPT Shamir forgers.

## Main results

* `Cslib.Crypto.ShamirIBS.shamirConcreteError_mono`,
  `Cslib.Crypto.ShamirIBS.shamirConcreteError_lt_one`: monotonicity and non-vacuous `< 1` regime.
* `Cslib.Crypto.ShamirIBS.isPPT_unitRSAToRSA_shamirToRSAInverter`,
  `Cslib.Crypto.ShamirIBS.succProbability_shamirIBSEufIdCma_le_concrete`,
  `Cslib.Crypto.ShamirIBS.succProbability_shamirIBSEufIdCma_le_rsaInversion`: concrete unit-RSA and
  full-RSA EUF-ID-CMA bounds.
* `Cslib.Crypto.exists_withinRSAInversionControl_shamirToRSAInverter`,
  `Cslib.Crypto.exists_withinRSAInversionControl_unitRSAShamirInverter`,
  `Cslib.Crypto.exists_withinRSAInversionControl_shamirIBSEufIdCma_le`,
  `Cslib.Crypto.exists_withinRSAInversionControl_shamirIBSEufIdCma_le_rsaInversion`,
  `Cslib.Crypto.shamirIBSEufIdCma_of_rsaUnitControlWithin`,
  `Cslib.Crypto.shamirIBSEufIdCma_of_rsaControlWithin`: intermediate existential per-forger
  `IsPPTOn`-level `ControlProfile` unpackings (hoisted ahead of `gen`, `εRSA`, and `program`, with
  no explicit overhead map from forger resources to `b`; `#4088`, `#5285`) and asymptotic recovery.
* `Cslib.Crypto.ShamirIBS.isOraclePPT_zeroQueryOneForger`,
  `Cslib.Crypto.ShamirIBS.inv_totient_le_succProbability_zeroQueryOneForger`,
  `Cslib.Crypto.ShamirIBS.not_eufIdCma_of_bounded_totient`: `0`-query totient lower bound and
  refutation.
* `Cslib.Crypto.ShamirIBS.isOraclePPT_signReplayForger`,
  `Cslib.Crypto.ShamirIBS.inv_two_pow_le_succProbability_signReplayForger`,
  `Cslib.Crypto.ShamirIBS.not_eufIdCma_of_not_negligible_challenge`: unconditional `2 ^ (-w)`
  replay lower bound and challenge-width necessity.
* `Cslib.Crypto.ShamirIBS.isOraclePPT_eOneForger`,
  `Cslib.Crypto.ShamirIBS.shamirIBSEufIdCmaGame_eOneForger_eq_pure_true`,
  `Cslib.Crypto.ShamirIBS.not_eufIdCma_of_e_eq_one`: exact `e = 1` break.

## References

* Adi Shamir, *Identity-Based Cryptosystems and Signature Schemes*, CRYPTO 1984.
* [D. Pointcheval, J. Stern,
  *Security Arguments for Digital Signatures and Blind Signatures*][PointchevalStern2000].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.6.2 (Theorem 10.5, p. 416).
-/

public section

namespace Cslib.Crypto.ShamirIBS

open Probability OracleComp Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Concrete EUF-ID-CMA error bound and `< 1` regime -/

/-- Concrete `ℝ≥0` EUF-ID-CMA forking error bound for saved-coin budget `B`, challenge bit-width
`w`, nonce sampling parameter `n`, and RSA inversion bound `εRSA`. -/
@[expose] noncomputable def shamirConcreteError (B w n : ℕ) (εRSA : ℝ≥0) : ℝ≥0 :=
  (B : ℝ≥0) * (5 / 2 ^ n) +
    (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ≥0) * (4 / 2 ^ n) +
    (Probability.dyadicSize (B + 1) : ℝ≥0) *
      (((B + 1 : ℕ) : ℝ≥0) / (2 ^ w : ℝ≥0) +
        NNReal.sqrt (((B + 1 : ℕ) : ℝ≥0) *
          (εRSA + 2 * ((B + 1 : ℕ) : ℝ≥0) * (5 / 2 ^ n))))

private theorem coe_shamirConcreteError (B w n : ℕ) (εRSA : ℝ≥0) :
    (shamirConcreteError B w n εRSA : ℝ) =
      (B : ℝ) * ((5 : ℝ) / 2 ^ n) +
        (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ) * ((4 : ℝ) / 2 ^ n) +
        (Probability.dyadicSize (B + 1) : ℝ) *
          (((B + 1 : ℕ) : ℝ) / (2 ^ w : ℝ) +
            √(((B + 1 : ℕ) : ℝ) *
              ((εRSA : ℝ) + 2 * ((B + 1 : ℕ) : ℝ) * ((5 : ℝ) / 2 ^ n : ℝ)))) := by
  simp only [shamirConcreteError, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat, Real.coe_sqrt]

/-- `shamirConcreteError B w n` is monotone in the underlying RSA inversion bound `εRSA`. -/
theorem shamirConcreteError_mono {B w n : ℕ} {ε₁ ε₂ : ℝ≥0} (h : ε₁ ≤ ε₂) :
    shamirConcreteError B w n ε₁ ≤ shamirConcreteError B w n ε₂ := by
  unfold shamirConcreteError
  gcongr

/-- **Non-vacuous `< 1` concrete regime for `shamirConcreteError`:** whenever `2 ^ n`, `2 ^ w`, and
`εRSA` satisfy explicit polynomial conditions in the saved-coin budget `B`, `shamirConcreteError` is
strictly less than `1`. -/
theorem shamirConcreteError_lt_one {B w n : ℕ} {εRSA : ℝ≥0}
    (hn : 640 * (B + 2) ^ 2 * (B + 1) ^ 2 ≤ 2 ^ n)
    (hw : 8 * (B + 2) * (B + 1) ≤ 2 ^ w)
    (hε : 64 * ((B + 2 : ℕ) : ℝ≥0) ^ 2 * ((B + 1 : ℕ) : ℝ≥0) * εRSA < 1) :
    shamirConcreteError B w n εRSA < 1 := by
  rw [← NNReal.coe_lt_coe, coe_shamirConcreteError, NNReal.coe_one]
  have hpowN : (0 : ℝ) < 2 ^ n := by positivity
  have hpowW : (0 : ℝ) < 2 ^ w := by positivity
  have hch : (2 * B).choose 2 ≤ 2 * (B * B) := by
    rw [Nat.choose_two_right]
    exact Nat.div_le_of_le_mul ((Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans_eq
      (by rw [Nat.mul_left_comm, Nat.mul_assoc]))
  have hnat : B * 5 + ((2 * B) * B + (2 * B).choose 2) * 4 ≤ 16 * (B + 1) ^ 2 := by
    simp only [sq, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
    rw [Nat.mul_assoc 2 B B]
    omega
  have hdyN : Probability.dyadicSize (B + 1) ≤ 2 * (B + 2) :=
    (Probability.dyadicSize_le (B + 1)).trans_eq (by omega)
  have hterm12 : (B : ℝ) * ((5 : ℝ) / 2 ^ n) +
      (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ) * ((4 : ℝ) / 2 ^ n) ≤ 1 / 4 := by
    have hnumR : (4 : ℝ) * ((B * 5 + ((2 * B) * B + (2 * B).choose 2) * 4 : ℕ) : ℝ) ≤ 2 ^ n := by
      exact_mod_cast ((Nat.mul_le_mul_left 4 hnat).trans_eq (Nat.mul_assoc 4 16 _).symm).trans <|
        (Nat.mul_le_mul_right _ (by decide : 64 ≤ 640 * 4)).trans <|
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 640
            (Nat.pow_le_pow_left (Nat.le_add_left 2 B) 2))).trans hn
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ hpowN]
    push_cast at hnumR ⊢
    linarith
  have htermW : (Probability.dyadicSize (B + 1) : ℝ) * (((B + 1 : ℕ) : ℝ) / (2 ^ w : ℝ)) ≤
      1 / 4 := by
    have hnumWR : (4 : ℝ) * ((Probability.dyadicSize (B + 1) : ℝ) * ((B + 1 : ℕ) : ℝ)) ≤
        2 ^ w := by
      exact_mod_cast (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right (B + 1) hdyN)).trans (by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
        exact hw)
    rw [← mul_div_assoc, div_le_iff₀ hpowW]
    linarith
  have hsqrt : (Probability.dyadicSize (B + 1) : ℝ) *
      √(((B + 1 : ℕ) : ℝ) * ((εRSA : ℝ) + 2 * ((B + 1 : ℕ) : ℝ) * ((5 : ℝ) / 2 ^ n))) <
      1 / 2 := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
    refine (Real.sqrt_lt_sqrt (by positivity) ?_).trans_eq (Real.sqrt_sq (by norm_num))
    have hεR : (64 : ℝ) * ((B + 2 : ℕ) : ℝ) ^ 2 * ((B + 1 : ℕ) : ℝ) * εRSA < 1 := by
      exact_mod_cast hε
    have hrad_n : 4 * ((B + 2 : ℕ) : ℝ) ^ 2 *
        (((B + 1 : ℕ) : ℝ) * (2 * ((B + 1 : ℕ) : ℝ) * ((5 : ℝ) / 2 ^ n))) ≤ 1 / 16 := by
      have h640 : (16 : ℝ) * (4 * ((B + 2 : ℕ) : ℝ) ^ 2 *
          (((B + 1 : ℕ) : ℝ) * (2 * ((B + 1 : ℕ) : ℝ) * (5 : ℝ)))) ≤ 2 ^ n := by
        exact_mod_cast (show 16 * (4 * (B + 2) ^ 2 * ((B + 1) * (2 * (B + 1) * 5))) ≤ 2 ^ n by
          convert hn using 1
          ring)
      simp only [← mul_div_assoc, div_le_iff₀ hpowN]
      linarith
    have hdyR : (Probability.dyadicSize (B + 1) : ℝ) ≤ 2 * ((B + 2 : ℕ) : ℝ) := by
      exact_mod_cast hdyN
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hdyR 2)
      (by positivity)).trans_lt ?_
    rw [mul_pow, mul_add, mul_add]
    norm_num
    simp only [mul_assoc, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hεR hrad_n ⊢
    linarith
  linarith

/-! ### Concrete unit-RSA and standard-RSA EUF-ID-CMA bounds -/

/-- Strict-PPT certificate for `unitRSAToRSA (shamirToRSAInverter ...)`. -/
theorem isPPT_unitRSAToRSA_shamirToRSAInverter {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    (unitRSAToRSA (shamirToRSAInverter machine c d keyC keyD challengeWidth)).IsPPT :=
  isPPT_unitRSAToRSA (isPPT_shamirToRSAInverter machine c d keyC keyD hwidth)

/-- Concrete `ℝ≥0` EUF-ID-CMA bound against `shamirToRSAInverter` in `rsaUnitInversionGame`,
packaging `succProbability_shamirIBSEufIdCma_le` with `shamirConcreteError`. -/
theorem succProbability_shamirIBSEufIdCma_le_concrete {k : ℕ} {Control : Type}
    (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ)
    (hkey : ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ keyC * (n + 1) ^ keyD)
    (hcoins : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
        (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
              (encProd encUnary encBits (n, pk))) s)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) :
    Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n) ≤
      shamirConcreteError (savedCoinBudget c d keyC keyD n) (challengeWidth n) n
        (Game.succProbability
          (rsaUnitInversionGame gen
            (shamirToRSAInverter machine c d keyC keyD challengeWidth) n)) := by
  rw [← NNReal.coe_le_coe, coe_shamirConcreteError]
  exact succProbability_shamirIBSEufIdCma_le gen challengeWidth program machine c d keyC keyD n
    hkey hcoins hsize hw

/-- Concrete `ℝ≥0` EUF-ID-CMA bound against `unitRSAToRSA (shamirToRSAInverter ...)` in standard
`rsaInversionGame`, via `succProbability_rsaUnitInversionGame_le`. -/
theorem succProbability_shamirIBSEufIdCma_le_rsaInversion {k : ℕ} {Control : Type}
    (gen : RSAGen) (challengeWidth : ℕ → ℕ)
    (program : ℕ → List Bool →
      FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ)
    (hkey : ∀ desc ∈ (gen n).support,
      (encRSAPublicKey desc.publicKey).length ≤ keyC * (n + 1) ^ keyD)
    (hcoins : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type) (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
        (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
          ProbOracleComp.runWith oracle
            (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
              (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
              (encProd encUnary encBits (n, pk))) s)
    (hsize : ∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) :
    Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n) ≤
      shamirConcreteError (savedCoinBudget c d keyC keyD n) (challengeWidth n) n
        (Game.succProbability
          (rsaInversionGame gen
            (unitRSAToRSA (shamirToRSAInverter machine c d keyC keyD challengeWidth)) n)) :=
  (succProbability_shamirIBSEufIdCma_le_concrete gen challengeWidth program machine c d keyC keyD n
    hkey hcoins hsize hw).trans
    (shamirConcreteError_mono (succProbability_rsaUnitInversionGame_le gen _ n))

end Cslib.Crypto.ShamirIBS

namespace Cslib.Crypto

open Probability Probability.ControlTime ShamirIBS Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM
open scoped NNReal

/-! ### Intermediate existential `ControlProfile` unpackings and asymptotic recovery -/

/-- **Intermediate existential `IsPPTOn`-level `ControlProfile` unpacking for
`shamirToRSAInverter`** (a step only, falling short of an adversary-independent finite-control
oracle overhead map; explicit `(tapes, states, profile)` bounds in `(k, Nat.card Control, c, d,
keyC, keyD)` remain open under `#4088` and `#5285`): unpacks `isPPT_shamirToRSAInverter` via
`exists_withinControlProfile_of_isPPTOn`. -/
theorem exists_withinRSAInversionControl_shamirToRSAInverter {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinRSAInversionControl n B
        (shamirToRSAInverter machine c d keyC keyD challengeWidth) :=
  exists_withinControlProfile_of_isPPTOn
    (isPPT_shamirToRSAInverter machine c d keyC keyD hwidth)

/-- **Intermediate existential `IsPPTOn`-level `ControlProfile` unpacking for
`unitRSAToRSA (shamirToRSAInverter ...)`** (a step only, falling short of an adversary-independent
finite-control oracle overhead map; explicit `(tapes, states, profile)` bounds in
`(k, Nat.card Control, c, d, keyC, keyD)` remain open under `#4088` and `#5285`): composes
`exists_withinRSAInversionControl_shamirToRSAInverter` with the adversary-independent
`exists_withinRSAInversionControl_unitRSAToRSA` lift. -/
theorem exists_withinRSAInversionControl_unitRSAShamirInverter {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n : ℕ, WithinRSAInversionControl n B
        (unitRSAToRSA (shamirToRSAInverter machine c d keyC keyD challengeWidth)) := by
  obtain ⟨kGlue, sGlue, cGlue, dGlue, -, -, hlift⟩ := exists_withinRSAInversionControl_unitRSAToRSA
  obtain ⟨B, hB, hw⟩ :=
    exists_withinRSAInversionControl_shamirToRSAInverter machine c d keyC keyD hwidth
  exact ⟨keepPrepPostControlProfile kGlue sGlue cGlue dGlue B,
    polynomiallyBounded_keepPrepPostSteps hB, fun n => hlift n B _ (hw n)⟩

/-- **Intermediate existential per-forger `IsPPTOn`-level `ControlProfile` unpacking for
`rsaUnitInversionGame`** (a step only, falling short of a concrete finite-`n` `Game.SuccWithin`
transfer; an explicit oracle-machine overhead map from `(k, Nat.card Control, c, d, keyC, keyD)` to
`b` remains open under `#4088` and `#5285`). Unpacks
`exists_withinRSAInversionControl_shamirToRSAInverter` into one `(gen, εRSA, program)`-independent
polynomially bounded `ControlProfile` `b` certifying `WithinRSAInversionControl n b` for
`shamirToRSAInverter` across all `n`, and transfers every finite-control `Game.SuccWithin` bound
`εRSA` on `rsaUnitInversionGame gen` to `shamirIBSEufIdCmaGame` with `shamirConcreteError`.
Because `b` is chosen existentially after `(machine, c, d, keyC, keyD, challengeWidth)` with no
explicit upper bound on `(b.tapes, b.states, b.profile)`, this step does not by itself yield a
concrete `< 1` bound at a fixed `n` against an arbitrary profile-dependent surface `εRSA`. -/
theorem exists_withinRSAInversionControl_shamirIBSEufIdCma_le {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ n : ℕ, WithinRSAInversionControl n b
        (shamirToRSAInverter machine c d keyC keyD challengeWidth)) ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAInversionControl εRSA →
        ∀ (program : ℕ → List Bool →
            FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
          (n : ℕ),
          (∀ desc ∈ (gen n).support,
            (encRSAPublicKey desc.publicKey).length ≤ keyC * (n + 1) ^ keyD) →
          (∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
            ∀ (Store : Type) (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) s,
            ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
              (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
                ProbOracleComp.runWith oracle
                  (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                    (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
                    (encProd encUnary encBits (n, pk))) s) →
          (∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) →
          (∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) →
          Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n) ≤
            shamirConcreteError (savedCoinBudget c d keyC keyD n) (challengeWidth n) n
              (εRSA n b) := by
  obtain ⟨b, hb, hwB⟩ :=
    exists_withinRSAInversionControl_shamirToRSAInverter machine c d keyC keyD hwidth
  refine ⟨b, hb, hwB, fun gen εRSA hrsa program n hkey hcoins hsize hw => ?_⟩
  exact (succProbability_shamirIBSEufIdCma_le_concrete gen challengeWidth program machine
    c d keyC keyD n hkey hcoins hsize hw).trans
    (shamirConcreteError_mono (hrsa n b _ (hwB n)))

/-- **Intermediate existential per-forger `IsPPTOn`-level `ControlProfile` unpacking for standard
`rsaInversionGame`** (a step only, falling short of a concrete finite-`n` `Game.SuccWithin`
transfer; an explicit oracle-machine overhead map from `(k, Nat.card Control, c, d, keyC, keyD)` to
`b` remains open under `#4088` and `#5285`). Unpacks
`exists_withinRSAInversionControl_unitRSAShamirInverter` into one `(gen, εRSA, program)`-independent
polynomially bounded `ControlProfile` `b` certifying `WithinRSAInversionControl n b` for
`unitRSAToRSA (shamirToRSAInverter ...)` across all `n`, and transfers every finite-control
`Game.SuccWithin` bound `εRSA` on `rsaInversionGame gen` to `shamirIBSEufIdCmaGame` with
`shamirConcreteError`. Because `b` is chosen existentially after
`(machine, c, d, keyC, keyD, challengeWidth)` with no explicit upper bound on
`(b.tapes, b.states, b.profile)`, this step does not by itself yield a concrete `< 1` bound at a
fixed `n` against an arbitrary profile-dependent surface `εRSA`. -/
theorem exists_withinRSAInversionControl_shamirIBSEufIdCma_le_rsaInversion {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary) :
    ∃ b : ControlProfile, PolynomiallyBounded b.profile ∧
      (∀ n : ℕ, WithinRSAInversionControl n b
        (unitRSAToRSA (shamirToRSAInverter machine c d keyC keyD challengeWidth))) ∧
      ∀ (gen : RSAGen) {εRSA : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl εRSA →
        ∀ (program : ℕ → List Bool →
            FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool))
          (n : ℕ),
          (∀ desc ∈ (gen n).support,
            (encRSAPublicKey desc.publicKey).length ≤ keyC * (n + 1) ^ keyD) →
          (∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
            ∀ (Store : Type) (oracle : ShamirOracleOp × List Bool → StateT Store PMF (List Bool)) s,
            ProbOracleComp.runWith oracle (⇑encShamirForgery <$> program n pk) s =
              (BitString.uniformList (savedCoinBudget c d keyC keyD n)).bind fun coins =>
                ProbOracleComp.runWith oracle
                  (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                    (List.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d) coins)
                    (encProd encUnary encBits (n, pk))) s) →
          (∀ desc ∈ (gen n).support, n ≤ desc.p.size ∧ n ≤ desc.q.size) →
          (∀ desc ∈ (gen n).support, 2 ^ challengeWidth n < desc.e.minFac) →
          Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth program n) ≤
            shamirConcreteError (savedCoinBudget c d keyC keyD n) (challengeWidth n) n
              (εRSA n b) := by
  obtain ⟨b, hb, hwB⟩ :=
    exists_withinRSAInversionControl_unitRSAShamirInverter machine c d keyC keyD hwidth
  refine ⟨b, hb, hwB, fun gen εRSA hrsa program n hkey hcoins hsize hw => ?_⟩
  exact (succProbability_shamirIBSEufIdCma_le_rsaInversion gen challengeWidth program machine
    c d keyC keyD n hkey hcoins hsize hw).trans
    (shamirConcreteError_mono (hrsa n b _ (hwB n)))

/-- Recover asymptotic `ShamirIBS.EUFIDCMA gen challengeWidth` from finite-control `RSAUnitOneWay`
bounds. -/
theorem shamirIBSEufIdCma_of_rsaUnitControlWithin {gen : RSAGen}
    {εRSA : ℕ → ControlProfile → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaUnitInversionGame gen) WithinRSAInversionControl εRSA)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εRSA n b)
    {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary)
    (hchallenge : Negligible fun n => (1 / 2 ^ challengeWidth n : ℝ≥0))
    (hkey : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in Filter.atTop,
      ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ p n)
    (hsize : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      2 ^ challengeWidth n < desc.e.minFac) :
    EUFIDCMA gen challengeWidth :=
  (rsaUnitOneWay_of_controlWithin hrsa hneg).shamirIBSEufIdCma
    hwidth hchallenge hkey hsize hw

/-- Recover asymptotic `ShamirIBS.EUFIDCMA gen challengeWidth` from finite-control standard
`RSAOneWay` bounds. -/
theorem shamirIBSEufIdCma_of_rsaControlWithin {gen : RSAGen}
    {εRSA : ℕ → ControlProfile → ℝ≥0}
    (hrsa : Game.SuccWithin (rsaInversionGame gen) WithinRSAInversionControl εRSA)
    (hneg : ∀ b : ControlProfile, PolynomiallyBounded b.profile → Negligible fun n => εRSA n b)
    {challengeWidth : ℕ → ℕ}
    (hwidth : ComputableInPolyTime challengeWidth encUnary encUnary)
    (hchallenge : Negligible fun n => (1 / 2 ^ challengeWidth n : ℝ≥0))
    (hkey : ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ᶠ n in Filter.atTop,
      ∀ desc ∈ (gen n).support, (encRSAPublicKey desc.publicKey).length ≤ p n)
    (hsize : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      n ≤ desc.p.size ∧ n ≤ desc.q.size)
    (hw : ∀ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support,
      2 ^ challengeWidth n < desc.e.minFac) :
    EUFIDCMA gen challengeWidth :=
  (rsaOneWay_of_controlWithin hrsa hneg).shamirIBSEufIdCma
    hwidth hchallenge hkey hsize hw

-- Boundary witness for why the existential `ControlProfile` unpackings above are intermediate
-- `IsPPTOn`-level steps rather than fixed-`n` concrete transfers (`#5285`): inflating any valid
-- profile `b₁` by a constant `+ 2 ^ n` preserves `PolynomiallyBounded` and
-- `WithinRSAInversionControl`, yet drives a profile-dependent surface
-- `εRSA m b := min 1 (b.profile m / 2 ^ (m / 4))` to `1` and forces `1 < shamirConcreteError` at
-- `n`.
private example (B w n : ℕ) (inv : RSAInverter) (b₁ : ControlProfile)
    (hb₁ : PolynomiallyBounded b₁.profile)
    (hw₁ : ∀ m, WithinRSAInversionControl m b₁ inv) :
    let εRSA : ℕ → ControlProfile → ℝ≥0 := fun m b => min 1 ((b.profile m : ℝ≥0) / 2 ^ (m / 4))
    let b₀ : ControlProfile := ⟨b₁.tapes, b₁.states, fun m => b₁.profile m + 2 ^ n⟩
    PolynomiallyBounded b₀.profile ∧
      (∀ m, WithinRSAInversionControl m b₀ inv) ∧
      εRSA n b₀ = 1 ∧
      1 < shamirConcreteError B w n (εRSA n b₀) := by
  intro εRSA b₀
  have hε : εRSA n b₀ = 1 := by
    refine min_eq_left ?_
    rw [one_le_div (by positivity)]
    exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.div_le_self n 4)).trans
      (Nat.le_add_left _ _)
  have hgt : 1 < shamirConcreteError B w n 1 := by
    have hdy : (2 : ℝ≥0) ≤ (Probability.dyadicSize (B + 1) : ℝ≥0) := by
      exact_mod_cast Probability.two_le_dyadicSize (B + 1)
    have hrad : (1 : ℝ≥0) ≤ ((B + 1 : ℕ) : ℝ≥0) * (1 + 2 * ((B + 1 : ℕ) : ℝ≥0) * (5 / 2 ^ n)) :=
      le_mul_of_one_le_of_le (by exact_mod_cast Nat.succ_pos B) le_self_add
    have hsq : (1 : ℝ≥0) ≤ NNReal.sqrt (((B + 1 : ℕ) : ℝ≥0) *
        (1 + 2 * ((B + 1 : ℕ) : ℝ≥0) * (5 / 2 ^ n))) :=
      NNReal.sqrt_one.symm.trans_le (NNReal.sqrt_le_sqrt.mpr hrad)
    have hprod : (2 : ℝ≥0) ≤ (Probability.dyadicSize (B + 1) : ℝ≥0) *
        (((B + 1 : ℕ) : ℝ≥0) / (2 ^ w : ℝ≥0) +
          NNReal.sqrt (((B + 1 : ℕ) : ℝ≥0) * (1 + 2 * ((B + 1 : ℕ) : ℝ≥0) * (5 / 2 ^ n)))) := by
      simpa using mul_le_mul' hdy (hsq.trans (le_add_of_nonneg_left zero_le))
    have htwo : (1 : ℝ≥0) < 2 := by norm_num
    exact htwo.trans_le (hprod.trans (le_add_of_nonneg_left zero_le))
  exact ⟨hb₁.add (.const (2 ^ n)),
    fun m => (hw₁ m).mono le_rfl le_rfl fun _ => Nat.le_add_right _ _, hε, hε ▸ hgt⟩

end Cslib.Crypto

namespace Cslib.Crypto.ShamirIBS

open Probability OracleComp Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Zero-query, sign-replay, and `e = 1` sharpness witnesses -/

/-- `0`-query Shamir IBS forger returning `([], [], encodeSig (1, 1))`, winning whenever
`H₁([]) = 1` modulo `N`. -/
def zeroQueryOneForger :
    ℕ → List Bool → FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool) :=
  fun _ _ => pure ([], [], encodeSig (1, 1))

/-- `zeroQueryOneForger` is uniform strict oracle PPT. -/
theorem isOraclePPT_zeroQueryOneForger : IsOraclePPT encShamirForgery zeroQueryOneForger :=
  (ComputableInPolyTime.const (([] : List Bool), ([] : List Bool), encodeSig (1, 1))).isOraclePPTOn

private theorem verifyWord_encodeSig_one_one (desc : RSADesc) (u : (ZMod desc.modulus)ˣ)
    (c : ℕ) :
    verifyWord desc.publicKey (zmodUnitToNat u) c (encodeSig (1, 1)) = decide (u = 1) := by
  have h1 : 1 < desc.modulus := desc.modulus_gt_one
  have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  have : Fact (1 < desc.modulus) := ⟨h1⟩
  simp only [verifyWord, decodeSig_encodeSig, h1, decide_true, beq_self_eq_true,
    zmodUnitToNat_lt u, Bool.true_and, powMod_of_ne_zero desc.modulus_pos.ne', one_pow,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (zmodUnitToNat_lt u), mul_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨fun h => Units.ext (ZMod.val_injective _ ?_),
    fun h => h ▸ by simp [zmodUnitToNat, ZMod.val_one]⟩
  rw [Units.val_one, ZMod.val_one]
  exact h.2.symm

private theorem shamirIBSEufIdCmaGame_zeroQueryOneForger_apply_true
    (gen : RSAGen) (challengeWidth : ℕ → ℕ) (n : ℕ) :
    shamirIBSEufIdCmaGame gen challengeWidth zeroQueryOneForger n true =
      ∑' desc : RSADesc, gen n desc * (desc.modulus.totient : ℝ≥0∞)⁻¹ := by
  unfold shamirIBSEufIdCmaGame
  simp only [zeroQueryOneForger, ProbOracleComp.runWith_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.pure_bind, shamirFinishCheck, decodeSig_encodeSig,
    realH1Query, realH2Query, memoize, List.lookup_nil, List.contains_nil, Bool.not_false,
    Bool.and_true, PMF.bind_bind]
  simp only [verifyWord_encodeSig_one_one, PMF.bind_const, PMF.bind_apply, PMF.pure_apply,
    eq_comm (a := true)]
  refine tsum_congr fun desc => ?_
  have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  congr 1
  rw [tsum_fintype, Finset.sum_eq_single (1 : (ZMod desc.modulus)ˣ)
    (fun u _ hu => by simp [hu]) (fun h1 => absurd (Finset.mem_univ _) h1)]
  simp [PMF.uniformOfFintype_apply, ZMod.card_units_eq_totient]

/-- Whenever every key in `(gen n).support` has `desc.modulus.totient ≤ M`, `zeroQueryOneForger`
breaks `shamirIBSEufIdCmaGame gen challengeWidth` with probability at least `(M : ℝ≥0)⁻¹`. -/
theorem inv_totient_le_succProbability_zeroQueryOneForger
    (gen : RSAGen) (challengeWidth : ℕ → ℕ) {n M : ℕ}
    (hle : ∀ desc ∈ (gen n).support, desc.modulus.totient ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth zeroQueryOneForger n) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [shamirIBSEufIdCmaGame_zeroQueryOneForger_apply_true,
    ENNReal.coe_inv (Nat.cast_ne_zero.mpr hM), ENNReal.coe_natCast]
  exact Probability.PMF.le_tsum_mul_of_support (gen n) fun desc hdesc =>
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hle desc hdesc))

/-- Any RSA generator whose supported totients are frequently bounded by a constant `M` violates
`EUFIDCMA gen challengeWidth` (for any `challengeWidth`), witnessed by `0`-query
`zeroQueryOneForger`. -/
theorem not_eufIdCma_of_bounded_totient {gen : RSAGen} (challengeWidth : ℕ → ℕ)
    (M : ℕ) (hM : ∃ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.modulus.totient ≤ M) :
    ¬ EUFIDCMA gen challengeWidth := by
  intro heuf
  have hneg := heuf zeroQueryOneForger isOraclePPT_zeroQueryOneForger
  rcases eq_or_ne M 0 with rfl | hMpos
  · obtain ⟨n, hn⟩ := hM.exists
    obtain ⟨desc, hdesc⟩ := (gen n).support_nonempty
    have h0 := hn desc hdesc
    have hpos := Nat.totient_pos.mpr desc.modulus_pos
    omega
  exact not_negligible_of_frequently_ge (inv_ne_zero (Nat.cast_ne_zero.mpr hMpos))
    (hM.mono fun _ h => inv_totient_le_succProbability_zeroQueryOneForger gen challengeWidth h) hneg

/-- `1`-`sign`-query Shamir IBS forger: queries `sign ([], [])` and replays the returned signature
on the fresh message `[true]`, succeeding whenever the two independent `H₂` draws collide. -/
def signReplayForger :
    ℕ → List Bool → FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool) :=
  fun _ pk => do
    let sig ← List.take (2 * pk.length + 4) <$>
      ProbOracleComp.query (ShamirOracleOp.sign, encProd encBits encBits ([], []))
    pure ([], [true], sig)

/-- `signReplayForger` is uniform strict oracle PPT. -/
theorem isOraclePPT_signReplayForger : IsOraclePPT encShamirForgery signReplayForger := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take (2 * p.2.length + 4) <$>
        ProbOracleComp.query (ShamirOracleOp.sign, encProd encBits encBits ([], []))) :=
    IsOraclePPTOn.query_take_with (opEncoding := encShamirOracleOp)
      (ComputableInPolyTime.const ShamirOracleOp.sign)
      (ComputableInPolyTime.const (encProd encBits encBits ([], [])))
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.length_bits_comp ComputableInPolyTime.id'.snd'))
        (ComputableInPolyTime.const 4))
  simpa only [IsOraclePPT, signReplayForger, bind_pure_comp] using
    hq.map_with ((ComputableInPolyTime.const ([] : List Bool)).prod
      ((ComputableInPolyTime.const ([true] : List Bool)).prod ComputableInPolyTime.id'.snd'))

private theorem length_encodeSig_lt_of_lt {N e t s : ℕ} (ht : t < N) (hs : s < N) :
    (encodeSig (t, s)).length ≤ 2 * (encRSAPublicKey ⟨N, e⟩).length + 4 := by
  have htsize : t.size ≤ N.size := Nat.size_le_size ht.le
  have hssize : s.size ≤ N.size := Nat.size_le_size hs.le
  rw [encodeSig, encRSAPublicKey_apply, length_encProd, length_encProd,
    Encoding.encNat_apply, Encoding.encNat_apply, Encoding.encNat_apply, Encoding.encNat_apply]
  simp only [Nat.size_eq_bits_len] at htsize hssize ⊢
  omega

private theorem shamirIBSEufIdCmaGame_signReplayForger_desc_ge (n : ℕ) (w : ℕ) (desc : RSADesc) :
    (2 ^ w : ℝ≥0∞)⁻¹ ≤
      ((ProbOracleComp.runWith (realShamirOracle n w desc)
        (signReplayForger n (encRSAPublicKey desc.publicKey)) ⟨[], [], [], []⟩).bind
        fun p => shamirFinishCheck w desc p.1 p.2) true := by
  have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  dsimp only [signReplayForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map]
  simp only [ProbOracleComp.runWith_pure, realShamirOracle,
    (Decoder.bits.pair Decoder.bits).decode_enc ([], []), realH1Query, realH2Query, memoize,
    List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, shamirFinishCheck, Function.comp_def, Prod.map, id_eq]
  refine Probability.PMF.le_bind_apply_on_support _ fun u _ =>
    Probability.PMF.le_bind_apply_on_support _ fun r hr =>
      Probability.PMF.le_bind_apply_on_support _ fun ch0 hch0 => ?_
  rw [List.take_of_length_le (show (signCoreWord desc.modulus desc.e
    (extractKeyWord desc (zmodUnitToNat u)) r (challengeVal ch0)).length ≤ _ from
    length_encodeSig_lt_of_lt (commitWord_lt desc.modulus_pos desc.e r)
      (respondWord_lt desc.modulus_pos _ r _))]
  have hpt_ne : hashPoint [] (commitWord desc.modulus desc.e r) [true] ≠
      hashPoint [] (commitWord desc.modulus desc.e r) [] := fun heq => by
    have hinj := hashPoint_injective (a₁ := ([], commitWord desc.modulus desc.e r, [true]))
      (a₂ := ([], commitWord desc.modulus desc.e r, [])) heq
    simp at hinj
  have hr_cop : Nat.Coprime r desc.modulus := by
    simp only [sampleNonceWord, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    rcases hr with ⟨m, _, rfl⟩
    exact coprime_unitOrOne desc.modulus m
  have hver := verifyWord_signCoreWord_extractKey desc (zmodUnitToNat_lt u)
    (coprime_zmodUnitToNat u) hr_cop (challengeVal ch0)
  simp only [signCoreWord] at hver
  simp only [signCoreWord, decodeSig_encodeSig, List.lookup_cons, beq_self_eq_true,
    beq_false_of_ne hpt_ne, List.lookup_nil, List.contains_nil, List.contains_cons,
    Bool.not_false, Bool.and_true, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply]
  have hneq : (([], [true]) == (([] : List Bool), ([] : List Bool))) = false := by decide
  refine le_trans ?_ (le_tsum _ ch0)
  simp [hver, hneq, BitString.uniformList_apply, BitString.length_of_mem_support_uniformList hch0]

/-- Unconditional `1`-`sign`-query lower bound: for every `RSAGen`, `challengeWidth`, and `n`,
`signReplayForger` succeeds in `shamirIBSEufIdCmaGame` with probability at least
`(2 ^ challengeWidth n : ℝ≥0)⁻¹`. -/
theorem inv_two_pow_le_succProbability_signReplayForger
    (gen : RSAGen) (challengeWidth : ℕ → ℕ) (n : ℕ) :
    (2 ^ challengeWidth n : ℝ≥0)⁻¹ ≤
      Game.succProbability (shamirIBSEufIdCmaGame gen challengeWidth signReplayForger n) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [ENNReal.coe_inv (pow_ne_zero _ two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat]
  unfold shamirIBSEufIdCmaGame
  exact Probability.PMF.le_bind_apply_on_support _ fun desc _ =>
    shamirIBSEufIdCmaGame_signReplayForger_desc_ge n (challengeWidth n) desc

/-- Whenever `fun n => (1 / 2 ^ challengeWidth n : ℝ≥0)` is not negligible, **every** RSA
generator fails `EUFIDCMA gen challengeWidth`, witnessed by `1`-`sign`-query
`signReplayForger`. -/
theorem not_eufIdCma_of_not_negligible_challenge {gen : RSAGen}
    (challengeWidth : ℕ → ℕ)
    (hnot : ¬ Negligible fun n => (1 / 2 ^ challengeWidth n : ℝ≥0)) :
    ¬ EUFIDCMA gen challengeWidth := by
  intro heuf
  apply hnot
  refine negligible_of_le (heuf signReplayForger isOraclePPT_signReplayForger) fun n => ?_
  simpa [one_div] using inv_two_pow_le_succProbability_signReplayForger gen challengeWidth n

/-- `1`-`hashId`-query Shamir IBS forger for RSA exponent `e = 1`: queries `hashId []` to recover
`u = H₁([])` and outputs `([], [], encodeSig (1, u))`, forging unconditionally when `e = 1`. -/
def eOneForger :
    ℕ → List Bool → FunctionOracleComp ShamirOracleOp (List Bool × List Bool × List Bool) :=
  fun _ pk => do
    let uBits ← List.take pk.length <$>
      ProbOracleComp.query (ShamirOracleOp.hashId, ([] : List Bool))
    pure ([], [], encodeSig (1, Decoder.nat.decode uBits))

/-- `eOneForger` is uniform strict oracle PPT. -/
theorem isOraclePPT_eOneForger : IsOraclePPT encShamirForgery eOneForger := by
  have hq : IsOraclePPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool => List.take p.2.length <$>
        ProbOracleComp.query (ShamirOracleOp.hashId, ([] : List Bool))) :=
    IsOraclePPTOn.query_take_with (opEncoding := encShamirOracleOp)
      (ComputableInPolyTime.const ShamirOracleOp.hashId)
      (ComputableInPolyTime.const ([] : List Bool))
      (ComputableInPolyTime.length_bits_comp ComputableInPolyTime.id'.snd')
  simpa only [IsOraclePPT, eOneForger, bind_pure_comp] using
    hq.map_with ((ComputableInPolyTime.const ([] : List Bool)).prod
      ((ComputableInPolyTime.const ([] : List Bool)).prod
        (computableInPolyTime_encodeSig.comp ((ComputableInPolyTime.const 1).prod
          (Decoder.nat.computableInPolyTime.comp ComputableInPolyTime.id'.snd')))))

private theorem length_encNat_lt_encRSAPublicKey {N e u : ℕ} (hu : u < N) :
    (encNat u).length ≤ (encRSAPublicKey ⟨N, e⟩).length := by
  have husize : u.size ≤ N.size := Nat.size_le_size hu.le
  rw [encRSAPublicKey_apply, length_encProd, Encoding.encNat_apply, Encoding.encNat_apply]
  simp only [Nat.size_eq_bits_len] at husize ⊢
  omega

/-- Whenever every key in `(gen n).support` has `desc.e = 1`, `eOneForger` wins
`shamirIBSEufIdCmaGame` with probability `1` (exact `PMF.pure true`). -/
theorem shamirIBSEufIdCmaGame_eOneForger_eq_pure_true
    (gen : RSAGen) (challengeWidth : ℕ → ℕ) {n : ℕ}
    (he1 : ∀ desc ∈ (gen n).support, desc.e = 1) :
    shamirIBSEufIdCmaGame gen challengeWidth eOneForger n = PMF.pure true := by
  unfold shamirIBSEufIdCmaGame
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun desc hdesc => ?_).trans
    (PMF.bind_const _ (PMF.pure true))
  have : NeZero desc.modulus := ⟨desc.modulus_pos.ne'⟩
  dsimp only [eOneForger]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    PMF.bind_map]
  simp only [ProbOracleComp.runWith_pure, realShamirOracle, realH1Query, realH2Query, memoize,
    List.lookup_nil, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
    PMF.pure_bind, shamirFinishCheck, Function.comp_def, Prod.map, id_eq]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun u _ => ?_).trans
    (PMF.bind_const _ (PMF.pure true))
  rw [List.take_of_length_le (length_encNat_lt_encRSAPublicKey (zmodUnitToNat_lt u)),
    Decoder.nat.decode_enc]
  simp only [List.lookup_cons, beq_self_eq_true, List.contains_nil,
    Bool.not_false, Bool.and_true, PMF.pure_bind]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ch _ => ?_).trans
    (PMF.bind_const _ (PMF.pure true))
  simp only [verifyWord, decodeSig_encodeSig, desc.modulus_gt_one, zmodUnitToNat_lt u,
    powMod_of_ne_zero desc.modulus_pos.ne', he1 desc hdesc, pow_one, one_pow,
    Nat.mod_eq_of_lt desc.modulus_gt_one, Nat.mod_eq_of_lt (zmodUnitToNat_lt u), mul_one,
    beq_self_eq_true, decide_true, Bool.and_true,
    decide_eq_true (Nat.coprime_one_left _), decide_eq_true (coprime_zmodUnitToNat u)]

/-- Any RSA generator whose supported exponents frequently equal `1` violates
`EUFIDCMA gen challengeWidth`, witnessed by `1`-`hashId`-query `eOneForger`. -/
theorem not_eufIdCma_of_e_eq_one {gen : RSAGen} (challengeWidth : ℕ → ℕ)
    (he1 : ∃ᶠ n in Filter.atTop, ∀ desc ∈ (gen n).support, desc.e = 1) :
    ¬ EUFIDCMA gen challengeWidth := by
  intro heuf
  have hneg := heuf eOneForger isOraclePPT_eOneForger
  refine not_negligible_of_frequently_ge one_ne_zero (he1.mono fun n hn => ?_) hneg
  rw [shamirIBSEufIdCmaGame_eOneForger_eq_pure_true gen challengeWidth hn]
  simp [Game.succProbability]

end Cslib.Crypto.ShamirIBS
