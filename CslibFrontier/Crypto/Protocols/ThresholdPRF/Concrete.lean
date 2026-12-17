/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Protocols.ThresholdPRF.Security
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Negligible.DyadicAbsorption
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete bounds and attack witnesses for word-level threshold DDH-PRF

This module supplies concrete `WithinDDHControl` reduction bounds, a nontrivial `< 1`
parameter regime, and explicit over-threshold / fixed-group attack witnesses on top of
`CslibFrontier.Crypto.Protocols.ThresholdPRF.Security` (original formalization in the ROM with
static corruptions, trusted dealing, no DKG, and no Chaum–Pedersen DLEQ proofs; `#5684` and `#5770`
track DKG and DLEQ extensions):

* **Concrete error surface (`thresholdPRFWordError`, `thresholdPRFWordError_mono`,
  `thresholdPRFWordError_lt_one`)**: accumulates the DDH error `εDDH`, expected inverse group
  order `invOrder` (bounded by `2 * εDDH n B₀` under finite-control DDH), exponent-sampling
  slack `2 / 2 ^ n`, and ROM query-rerandomization slack `4 * q / 2 ^ (n + mLen)`, together with
  monotonicity and an explicit `< 1` regime.
* **Existential finite-control `WithinDDHControl` transfers
  (`advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin`,
  `advantage_thresholdPRFWord_le_of_ddhControlWithin`)**: track finite-control DDH distinguishers
  via `WithinDDHControl` while PRF adversaries remain in `IsOraclePPT` (`#4088` and `#5285` track
  oracle-machine finite-control bounds separately, so neither theorem supplies an explicit
  `t`-budget overhead map or `Game.IndistinguishableWithin` conclusion). Both hoist `B₀` outside
  `parties`, `corrupt`, `A`, `setup`, `εDDH`, and `threshold` (eliminating expected inverse group
  order via `expected_inv_order_le_two_mul_epsilon_of_ddhControlWithin`), and hoist existential
  per-`A` `B` outside `setup`, `εDDH`, `hDDH`, and `threshold`. Explicit query-count and
  descriptor-length schedules `(q, mLen)` apply only to
  `advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin`, whereas
  `advantage_thresholdPRFWord_le_of_ddhControlWithin` hoists `(C, deg)` outside `setup`, `εDDH`,
  `hDDH`, and `threshold`, where `C * (n + 1) ^ deg` (`C` absorbing `(|d| + 1) ^ deg ≤ K * 2 ^ |d|`
  into `2 ^ (n + |d|)`) is an existential post-absorption error-numerator polynomial rather than a
  standalone query-count bound on `A`. Both transfers require the static-corruption validity
  assumptions on `corrupt d` (`Nodup` modulo `F.order d`, distinct nonzero corrupt nodes, and
  `(corrupt d).length = threshold d`).
* **Over-threshold coalition break (`thresholdPRFOverThresholdDistinguisher`,
  `one_sub_expected_inv_order_le_advantage_thresholdPRFWord_overThreshold`,
  `not_indistinguishable_thresholdPRFWord_of_overThreshold`)**: `2`-query uniform strict
  oracle-PPT adversary witnessing advantage `≥ 1 - expectedInvOrder` (`≥ 1 / 2`) whenever
  `threshold d < (corrupt d).length` with
  `((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup`
  and a polynomial-time honest party `iStar d ∈ parties d` distinct from `corrupt d` modulo
  `F.order d`.
* **Fixed-group zero-hash lower-bound and refutation witness (`thresholdPRFZeroHashDistinguisher`,
  `advantage_thresholdPRFWord_zeroHash_pure`,
  `not_indistinguishable_thresholdPRFWord_of_fixedGroup`)**: `2`-query uniform strict oracle-PPT
  adversary against valid `(parties, threshold, corrupt)` attaining exact advantage
  `((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2 = (F.order d₀)⁻¹ - (F.order d₀)⁻²` on a
  fixed group `d₀` with honest party `iStar d₀ ∈ parties d₀` outside `corrupt d₀` modulo
  `F.order d₀`. This gives an unconditional lower bound on total threshold-PRF advantage and
  refutes fixed-group asymptotic security, rather than isolating an additive `(F.order d)⁻¹` term
  from `εDDH` (in `thresholdPRFWordError`, `2 * εDDH n B₀` on `ddhZeroDistinguisher` bounds and
  replaces expected inverse group order rather than adding on top of it).

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordError`: concrete word-level threshold
  DDH-PRF error formula.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFOverThresholdDistinguisher`: `2`-query attack
  adversary for over-threshold corruptions.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFZeroHashDistinguisher`: `2`-query zero-hash
  fixed-group attack distinguisher.

## Main results

* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordError_mono`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdPRFWordError_lt_one`: monotonicity and `< 1` regime
  for `thresholdPRFWordError`.
* `Protocols.ThresholdPRF.advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin`:
  hoisted query-bounded existential finite-control `WithinDDHControl` reduction bound.
* `Cslib.Crypto.Protocols.ThresholdPRF.advantage_thresholdPRFWord_le_of_ddhControlWithin`: hoisted
  existential finite-control `WithinDDHControl` reduction bound.
* `Cslib.Crypto.Protocols.ThresholdPRF.isQueryBounded_thresholdPRFOverThresholdDistinguisher`,
  `Cslib.Crypto.Protocols.ThresholdPRF.isOraclePPT_thresholdPRFOverThresholdDistinguisher`:
  `2`-query and uniform strict oracle-PPT witnesses for `thresholdPRFOverThresholdDistinguisher`.
* `Protocols.ThresholdPRF.one_sub_expected_inv_order_le_advantage_thresholdPRFWord_overThreshold`:
  concrete over-threshold coalition break.
* `Cslib.Crypto.Protocols.ThresholdPRF.not_indistinguishable_thresholdPRFWord_of_overThreshold`:
  asymptotic over-threshold coalition refutation.
* `Cslib.Crypto.Protocols.ThresholdPRF.isQueryBounded_thresholdPRFZeroHashDistinguisher`,
  `Cslib.Crypto.Protocols.ThresholdPRF.isOraclePPT_thresholdPRFZeroHashDistinguisher`: `2`-query and
  uniform strict oracle-PPT witnesses for `thresholdPRFZeroHashDistinguisher`.
* `Cslib.Crypto.Protocols.ThresholdPRF.advantage_thresholdPRFWord_zeroHash_pure`,
  `Cslib.Crypto.Protocols.ThresholdPRF.not_indistinguishable_thresholdPRFWord_of_fixedGroup`:
  fixed-group total-advantage lower bound and asymptotic refutation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6 / Definition 10.8),
  Section 10.11 (Exercise 10.8), Section 22.1.1 (Lemma 22.1 / Corollary 22.2), and
  Section 22.5.2.
* Historical context: M. Naor, B. Pinkas, O. Reingold, *Distributed Pseudo-Random Functions and
  KDCs*, EUROCRYPT 1999 (cited for bibliographic attribution; no numbered theorem claim).
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdPRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Concrete error surface and nontrivial `< 1` regime -/

/-- Explicit concrete security error of the word-level ROM threshold DDH-PRF game
(`thresholdPRFWordRealGame` vs `thresholdPRFWordIdealGame`), accumulating the DDH distinguishing
error `εDDH`, the expected inverse group order `invOrder` (bounded by `2 * εDDH₀` under
finite-control DDH), the statistical exponent-sampling slack `2 / 2 ^ n`, and the ROM
query-rerandomization slack `4 * q / 2 ^ (n + mLen)` for at most `q` oracle queries over group
descriptions of length at least `mLen`. -/
@[expose] noncomputable def thresholdPRFWordError (q mLen n : ℕ) (invOrder εDDH : ℝ≥0) : ℝ≥0 :=
  εDDH + invOrder + 2 / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen)

/-- Monotonicity of `thresholdPRFWordError`: non-decreasing in `(q, invOrder, εDDH)` and
non-increasing in `(mLen, n)`. -/
theorem thresholdPRFWordError_mono {q₁ q₂ m₁ m₂ n₁ n₂ : ℕ} {inv₁ inv₂ ε₁ ε₂ : ℝ≥0}
    (hq : q₁ ≤ q₂) (hm : m₂ ≤ m₁) (hn : n₂ ≤ n₁) (hinv : inv₁ ≤ inv₂) (hε : ε₁ ≤ ε₂) :
    thresholdPRFWordError q₁ m₁ n₁ inv₁ ε₁ ≤ thresholdPRFWordError q₂ m₂ n₂ inv₂ ε₂ := by
  unfold thresholdPRFWordError
  have hpow1 : (2 : ℝ≥0) ^ n₂ ≤ 2 ^ n₁ := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hn
  have hpow2 : (2 : ℝ≥0) ^ (n₂ + m₂) ≤ 2 ^ (n₁ + m₁) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add hn hm)
  have h1 : (2 : ℝ≥0) / 2 ^ n₁ ≤ 2 / 2 ^ n₂ :=
    div_le_div_of_nonneg_left zero_le (by positivity) hpow1
  have h2 : 4 * (q₁ : ℝ≥0) / 2 ^ (n₁ + m₁) ≤ 4 * (q₂ : ℝ≥0) / 2 ^ (n₂ + m₂) :=
    div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow2
  exact add_le_add (add_le_add (add_le_add hε hinv) h1) h2

/-- Explicit nontrivial (`< 1`) parameter regime for `thresholdPRFWordError`: whenever the
statistical slack parameters satisfy `4 * 2 ^ mLen + 8 * q < 2 ^ (n + mLen)` and the computational
terms satisfy `invOrder + εDDH ≤ 1 / 2`, the total concrete error stays strictly below `1`. -/
theorem thresholdPRFWordError_lt_one {q mLen n : ℕ} {invOrder εDDH : ℝ≥0}
    (hstat : 4 * 2 ^ mLen + 8 * q < 2 ^ (n + mLen)) (hcomp : invOrder + εDDH ≤ 1 / 2) :
    thresholdPRFWordError q mLen n invOrder εDDH < 1 := by
  have hhalf : (2 : ℝ≥0) / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen) < 1 / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have hpow : (2 : ℝ) ^ (n + mLen) = 2 ^ n * 2 ^ mLen := by rw [pow_add]
    have hmpos : (0 : ℝ) < 2 ^ mLen := by positivity
    have hnmpos : (0 : ℝ) < 2 ^ (n + mLen) := by positivity
    rw [show (2 : ℝ) / 2 ^ n = 2 * 2 ^ mLen / 2 ^ (n + mLen) by
      rw [hpow, mul_div_mul_right _ _ hmpos.ne'], ← add_div, div_lt_div_iff₀ hnmpos (by norm_num)]
    exact_mod_cast (by omega : (2 * 2 ^ mLen + 4 * q) * 2 < 1 * 2 ^ (n + mLen))
  have hsum : thresholdPRFWordError q mLen n invOrder εDDH =
      (invOrder + εDDH) + (2 / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen)) := by
    unfold thresholdPRFWordError
    ring
  rw [hsum]
  calc
    (invOrder + εDDH) + (2 / 2 ^ n + 4 * (q : ℝ≥0) / 2 ^ (n + mLen)) < 1 / 2 + 1 / 2 :=
      add_lt_add_of_le_of_lt hcomp hhalf
    _ = 1 := by norm_num

/-! ### Finite-control `WithinDDHControl` concrete bounds -/

private theorem advantage_thresholdPRFWord_le_of_bound_ddhControlWithin
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      F.WithinDDHControl εDDH)
    {parties corrupt : F.Desc → List ℕ} {threshold : F.Desc → ℕ}
    (hvalid : ∀ n, ∀ d ∈ (setup n).support,
      (corrupt d).length = threshold d ∧
      (∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0) ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (A : ThresholdPRFWordAdversary F)
    {B B₀ : ControlTime.ControlProfile}
    (hwB : ∀ n, F.WithinDDHControl n B (thresholdPRFToDDHWord F parties corrupt A))
    (hwB₀ : ∀ n, F.WithinDDHControl n B₀ (PrimeOrderGroupFamily.ddhZeroDistinguisher F))
    (Q : ℕ → F.Desc → ℕ) (q mLen : ℕ → ℕ)
    (hQ : ∀ n, ∀ d ∈ (setup n).support, ∀ inp : ThresholdPRFWordInput F,
      inp.secParam = n → inp.groupParameters = d →
      inp.corruptShares.length = (corrupt d).length →
      (∀ c ∈ inp.corruptShares, c < F.order d) →
      inp.verificationKeys.length = (parties d).length →
      (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
      ProbOracleComp.IsQueryBounded (A inp) (Q n d))
    (hε : ∀ n, ∀ d ∈ (setup n).support,
      (2 * (Q n d : ℝ≥0)) / 2 ^ (n + (F.encDesc d).length) ≤
        (2 * (q n : ℝ≥0)) / 2 ^ (n + mLen n)) (n : ℕ) :
    Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
      thresholdPRFWordError (q n) (mLen n) n (2 * εDDH n B₀) (εDDH n B) := by
  have hbase :=
    advantage_thresholdPRFWordRealGame_idealGame_le F setup parties threshold corrupt A n
      (Q n) ((2 * (q n : ℝ≥0)) / 2 ^ (n + mLen n)) (hvalid n) (hQ n) (hε n)
  have hddh : Game.advantage (F.ddhRealGame setup (thresholdPRFToDDHWord F parties corrupt A) n)
      (F.ddhRandomGame setup (thresholdPRFToDDHWord F parties corrupt A) n) ≤ εDDH n B :=
    hDDH n B _ (hwB n)
  have hinv := F.expected_inv_order_le_two_mul_epsilon_of_ddhControlWithin hDDH (hwB₀ n)
  have hslack : 2 * ((2 * (q n : ℝ≥0)) / 2 ^ (n + mLen n)) =
      4 * (q n : ℝ≥0) / 2 ^ (n + mLen n) := by
    rw [mul_div_assoc', ← mul_assoc]
    norm_num
  refine hbase.trans ?_
  unfold thresholdPRFWordError
  rw [hslack]
  gcongr

/-- **Existential query-bounded finite-control threshold DDH-PRF bound under `WithinDDHControl`**
(intermediate step toward `#4088` and `#5285`): hoists a fixed polynomially bounded profile `B₀`
realizing `PrimeOrderGroupFamily.ddhZeroDistinguisher F` outside all setup, schedule, and adversary
parameters, and, for each PRF adversary `A` (which remains in `IsOraclePPT`), chooses existentially
after `A` a polynomially bounded profile `B` realizing `thresholdPRFToDDHWord F parties corrupt A`
outside `setup`, `εDDH`, `threshold`, `q`, and `mLen` (no explicit `t`-budget overhead map from the
resources of `A` to `B` and no `Game.IndistinguishableWithin` conclusion; oracle-machine
finite-control bounds are tracked in `#4088` and `#5285`). -/
theorem advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin
    {F : PrimeOrderGroupFamily} :
    ∃ B₀ : ControlTime.ControlProfile,
      PolynomiallyBounded B₀.profile ∧
      (∀ n, F.WithinDDHControl n B₀ (PrimeOrderGroupFamily.ddhZeroDistinguisher F)) ∧
      ∀ {parties corrupt : F.Desc → List ℕ},
        ComputableInPolyTime parties F.encDesc (encList encNat) →
        ComputableInPolyTime corrupt F.encDesc (encList encNat) →
        ∀ {A : ThresholdPRFWordAdversary F}, A.IsOraclePPT →
          ∃ B : ControlTime.ControlProfile,
            PolynomiallyBounded B.profile ∧
            (∀ n, F.WithinDDHControl n B (thresholdPRFToDDHWord F parties corrupt A)) ∧
            ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
              Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
                F.WithinDDHControl εDDH →
              ∀ {threshold : F.Desc → ℕ},
                (∀ n, ∀ d ∈ (setup n).support,
                  (corrupt d).length = threshold d ∧
                  (∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0) ∧
                  ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) →
                ∀ {q mLen : ℕ → ℕ},
                  (∀ n, ∀ d ∈ (setup n).support, ∀ inp : ThresholdPRFWordInput F,
                    inp.secParam = n → inp.groupParameters = d →
                    inp.corruptShares.length = (corrupt d).length →
                    (∀ c ∈ inp.corruptShares, c < F.order d) →
                    inp.verificationKeys.length = (parties d).length →
                    (∀ vk ∈ inp.verificationKeys, vk ∈ Set.range (F.encode d)) →
                    ProbOracleComp.IsQueryBounded (A inp) (q n)) →
                  (∀ n, ∀ d ∈ (setup n).support, mLen n ≤ (F.encDesc d).length) →
                  ∀ n, Game.advantage
                    (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
                    (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
                    thresholdPRFWordError (q n) (mLen n) n (2 * εDDH n B₀) (εDDH n B) := by
  obtain ⟨B₀, hB₀, hwB₀⟩ := F.exists_withinDDHControl_ddhZeroDistinguisher
  refine ⟨B₀, hB₀, hwB₀, fun {_ _} hparties hcorrupt A hA => ?_⟩
  obtain ⟨B, hB, hwB⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_thresholdPRFToDDHWord F hparties hcorrupt hA)
  refine ⟨B, hB, hwB, fun {_ _} hDDH {_} hvalid {q mLen} hq hm n => ?_⟩
  refine advantage_thresholdPRFWord_le_of_bound_ddhControlWithin hDDH hvalid A hwB hwB₀
    (fun m _ => q m) q mLen hq (fun m d hd => ?_) n
  have hpow : 2 ^ (m + mLen m) ≤ 2 ^ (m + (F.encDesc d).length) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_left (hm m d hd) m)
  exact div_le_div_of_nonneg_left zero_le (by positivity) (by exact_mod_cast hpow)

/-- **Existential finite-control threshold DDH-PRF bound under `WithinDDHControl`** (intermediate
step toward `#4088` and `#5285`): hoists `B₀` outside all setup, schedule, and adversary
parameters, and, for each PRF adversary `A` (which remains in `IsOraclePPT`), hoists existential
post-absorption error-numerator parameters `(C, deg)` (`C * (n + 1) ^ deg`, absorbing descriptor
length into `2 ^ (n + |d|)`) and `ControlProfile` `B` (for `thresholdPRFToDDHWord`, chosen
existentially after `A`) outside `setup`, `εDDH`, `hDDH`, and `threshold` (no explicit `t`-budget
overhead map, query schedule on `A`, or `Game.IndistinguishableWithin` conclusion; oracle-machine
finite-control bounds are tracked in `#4088` and `#5285`). -/
theorem advantage_thresholdPRFWord_le_of_ddhControlWithin
    {F : PrimeOrderGroupFamily} :
    ∃ B₀ : ControlTime.ControlProfile,
      PolynomiallyBounded B₀.profile ∧
      (∀ n, F.WithinDDHControl n B₀ (PrimeOrderGroupFamily.ddhZeroDistinguisher F)) ∧
      ∀ {parties corrupt : F.Desc → List ℕ},
        ComputableInPolyTime parties F.encDesc (encList encNat) →
        ComputableInPolyTime corrupt F.encDesc (encList encNat) →
        ∀ {A : ThresholdPRFWordAdversary F}, A.IsOraclePPT →
          ∃ C deg : ℕ, ∃ B : ControlTime.ControlProfile,
            PolynomiallyBounded B.profile ∧
            (∀ n, F.WithinDDHControl n B (thresholdPRFToDDHWord F parties corrupt A)) ∧
            ∀ {setup : ℕ → PMF F.Desc} {εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0},
              Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
                F.WithinDDHControl εDDH →
              ∀ {threshold : F.Desc → ℕ},
                (∀ n, ∀ d ∈ (setup n).support,
                  (corrupt d).length = threshold d ∧
                  (∀ x ∈ corrupt d, (x : ZMod (F.order d)) ≠ 0) ∧
                  ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup) →
                ∀ n, Game.advantage
                  (thresholdPRFWordRealGame F setup parties threshold corrupt A n)
                  (thresholdPRFWordIdealGame F setup parties threshold corrupt A n) ≤
                  thresholdPRFWordError (C * (n + 1) ^ deg) 0 n (2 * εDDH n B₀) (εDDH n B) := by
  obtain ⟨B₀, hB₀, hwB₀⟩ := F.exists_withinDDHControl_ddhZeroDistinguisher
  refine ⟨B₀, hB₀, hwB₀, fun {_ _} hparties hcorrupt A hA => ?_⟩
  obtain ⟨C, deg, hQ⟩ := exists_query_poly_bound F hparties hcorrupt hA
  obtain ⟨K, hK⟩ := exists_mul_pow_div_two_pow_add_le deg
  obtain ⟨B, hB, hwB⟩ := ControlTime.exists_withinControlProfile_of_isPPTOn
    (isPPT_thresholdPRFToDDHWord F hparties hcorrupt hA)
  refine ⟨C * K, deg, B, hB, hwB, fun {_ _} hDDH {_} hvalid n => ?_⟩
  refine advantage_thresholdPRFWord_le_of_bound_ddhControlWithin hDDH hvalid A hwB hwB₀
    (fun m d => C * (m + (F.encDesc d).length + 1) ^ deg)
    (fun m => C * K * (m + 1) ^ deg) (fun _ => 0)
    (fun m d _ => hQ m d) (fun m d _ => ?_) n
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, add_zero] using
    hK (2 * C) m (F.encDesc d).length

/-! ### Shared two-query distinguishing infrastructure -/

private noncomputable def twoQueryThresholdPRF (F : PrimeOrderGroupFamily) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool) :
    ThresholdPRFWordAdversary F := fun inp => do
  let cap := F.elemLenBound inp.groupParameters
  let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
  let pWord ← List.take cap <$> ProbOracleComp.query
    (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar inp.groupParameters, []))
  return pred inp hWord pWord

private theorem isQueryBounded_twoQueryThresholdPRF (F : PrimeOrderGroupFamily) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool)
    (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded (twoQueryThresholdPRF F iStar pred inp) 2 := by
  have hq : ∀ op req, (List.take (F.elemLenBound inp.groupParameters) <$>
      ProbOracleComp.query (spec := fun _ : ThresholdPRFOp × List Bool => List Bool)
        (op, req)).IsQueryBounded 1 := fun _ _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  have h1 := OracleComp.IsCostBounded.bind (hq .hash []) fun hWord =>
    OracleComp.IsCostBounded.bind
      (hq .partialEval (encProd encNat encBits (iStar inp.groupParameters, [])))
      fun pWord => OracleComp.IsCostBounded.pure (pred inp hWord pWord) 0
  exact h1.mono (by norm_num)

private theorem isOraclePPT_twoQueryThresholdPRF (F : PrimeOrderGroupFamily)
    {iStar : F.Desc → ℕ}
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    {pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool}
    (hpred : ComputableInPolyTime
      (fun z : (ThresholdPRFWordInput F × List Bool) × List Bool => pred z.1.1 z.1.2 z.2)
      (encProd (encProd (encThresholdPRFWordInput F) encBits) encBits) encBool) :
    (twoQueryThresholdPRF F iStar pred).IsOraclePPT := by
  have hd : ComputableInPolyTime (fun inp : ThresholdPRFWordInput F => inp.groupParameters)
      (encThresholdPRFWordInput F) F.encDesc := by
    realize_ppt
  have hcap : ComputableInPolyTime
      (fun inp : ThresholdPRFWordInput F => F.elemLenBound inp.groupParameters)
      (encThresholdPRFWordInput F) encUnary :=
    F.computableInPolyTime_elemLenBound hd
  have hreq1 : ComputableInPolyTime (fun _ : ThresholdPRFWordInput F => ([] : List Bool))
      (encThresholdPRFWordInput F) encBits := by
    realize_ppt
  have hq1 : IsOraclePPTOn (encThresholdPRFWordInput F) encBits
      (fun inp : ThresholdPRFWordInput F =>
        List.take (F.elemLenBound inp.groupParameters) <$>
          ProbOracleComp.query (ThresholdPRFOp.hash, [])) :=
    IsOraclePPTOn.query_take ThresholdPRFOp.hash hreq1 hcap
  let encMid := encProd (encThresholdPRFWordInput F) encBits
  have hfst : ComputableInPolyTime (fun p : ThresholdPRFWordInput F × List Bool => p.1)
      encMid (encThresholdPRFWordInput F) :=
    ComputableInPolyTime.fst _ _
  have hreq2 : ComputableInPolyTime
      (fun p : ThresholdPRFWordInput F × List Bool =>
        encProd encNat encBits (iStar p.1.groupParameters, []))
      encMid encBits :=
    ComputableInPolyTime.encoding_comp
      ((hiStar.comp (hd.comp hfst)).prod (ComputableInPolyTime.const []))
  have hq2 : IsOraclePPTOn encMid encBits
      (fun p : ThresholdPRFWordInput F × List Bool =>
        List.take (F.elemLenBound p.1.groupParameters) <$>
          ProbOracleComp.query
            (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar p.1.groupParameters, []))) :=
    IsOraclePPTOn.query_take ThresholdPRFOp.partialEval hreq2 (hcap.comp hfst)
  exact hq1.bind_with (hq2.map_with hpred)

private theorem runWith_realOracle_twoQueryThresholdPRF (F : PrimeOrderGroupFamily)
    (parties : F.Desc → List ℕ) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool)
    (d : F.Desc) {t : ℕ} (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d))
    (inp : ThresholdPRFWordInput F) (hd : inp.groupParameters = d) (hi : iStar d ∈ parties d) :
    (ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
      (twoQueryThresholdPRF F iStar pred inp) []).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun α =>
        let h := α • F.generator d
        pred inp (F.encode d h) (F.encode d (shareAt F d k r (iStar d) • h)) := by
  subst hd
  simp only [twoQueryThresholdPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, thresholdPRFRealOracle, memoize,
    List.lookup_nil, decodePartialQuery_encProd, List.contains_eq_mem, hi, decide_true, ↓reduceIte,
    PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map, Function.comp_def, Prod.map, id_eq,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun α => ?_)
  have htake₁ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters (α • F.generator inp.groupParameters)) =
      F.encode inp.groupParameters (α • F.generator inp.groupParameters) :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  have htake₂ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters
        (shareAt F inp.groupParameters k r (iStar inp.groupParameters) •
          (α • F.generator inp.groupParameters))) =
      F.encode inp.groupParameters
        (shareAt F inp.groupParameters k r (iStar inp.groupParameters) •
          (α • F.generator inp.groupParameters)) :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  simp only [List.lookup_cons, beq_self_eq_true, htake₁, htake₂, PMF.pure_bind]

private theorem runWith_pairSimOracle_twoQueryThresholdPRF (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ)
    (pred : ThresholdPRFWordInput F → List Bool → List Bool → Bool)
    (d : F.Desc) (σ : List ℕ) (randPair : PMF (F.Carrier d × F.Carrier d))
    (inp : ThresholdPRFWordInput F) (hd : inp.groupParameters = d) (hi : iStar d ∈ parties d) :
    (ProbOracleComp.runWith
      (thresholdPRFPairSimOracle F d (parties d) (corrupt d) σ randPair)
      (twoQueryThresholdPRF F iStar pred inp) []).map Prod.fst =
      randPair.map fun hy =>
        let reply := F.lagrangeCombine d (iStar d)
          ((0, hy.2) :: ((corrupt d).zip σ).map fun lc => (lc.1, (lc.2 : ZMod (F.order d)) • hy.1))
        pred inp (F.encode d hy.1) (F.encode d reply) := by
  subst hd
  simp only [twoQueryThresholdPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, thresholdPRFPairSimOracle, memoize,
    List.lookup_nil, decodePartialQuery_encProd, List.contains_eq_mem, hi, decide_true, ↓reduceIte,
    PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map, Function.comp_def, Prod.map, id_eq,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun hy => ?_)
  have htake₁ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters hy.1) = F.encode inp.groupParameters hy.1 :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  have htake₂ : List.take (F.elemLenBound inp.groupParameters)
      (F.encode inp.groupParameters (F.lagrangeCombine inp.groupParameters
        (iStar inp.groupParameters) ((0, hy.2) :: ((corrupt inp.groupParameters).zip σ).map
          fun lc => (lc.1, (lc.2 : ZMod (F.order inp.groupParameters)) • hy.1)))) =
      F.encode inp.groupParameters (F.lagrangeCombine inp.groupParameters
        (iStar inp.groupParameters) ((0, hy.2) :: ((corrupt inp.groupParameters).zip σ).map
          fun lc => (lc.1, (lc.2 : ZMod (F.order inp.groupParameters)) • hy.1))) :=
    List.take_of_length_le (F.length_encode_le_elemLenBound _ _)
  simp only [List.lookup_cons, beq_self_eq_true, htake₁, htake₂, PMF.pure_bind]

/-! ### Over-threshold coalition attack witness -/

/-- Explicit `2`-query uniform strict oracle-PPT adversary against `thresholdPRFWordRealGame` when
a coalition `corrupt d` strictly exceeds `threshold d`: queries `.hash []` for `H([])`, queries
`.partialEval` at honest party `iStar d`, Lagrange-combines `inp.corruptShares` into a single
exponent `wH` via `PrimeOrderGroupFamily.dotProductNat`, computes `F.smul (d, wH, hWord)`, and
compares with the oracle reply. -/
noncomputable def thresholdPRFOverThresholdDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) : ThresholdPRFWordAdversary F :=
  fun inp => do
    let d := inp.groupParameters
    let cap := F.elemLenBound d
    let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
    let pWord ← List.take cap <$> ProbOracleComp.query
      (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar d, []))
    let q := F.order d
    let nodes := corrupt d
    let wH := PrimeOrderGroupFamily.dotProductNat q
      (nodes.map fun node => PrimeOrderGroupFamily.lagrangeWeightNat q nodes node (iStar d))
      inp.corruptShares
    return (pWord == F.smul (d, wH, hWord))

private theorem thresholdPRFOverThresholdDistinguisher_eq (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) :
    thresholdPRFOverThresholdDistinguisher F iStar corrupt =
      twoQueryThresholdPRF F iStar (fun inp hWord pWord =>
        let d := inp.groupParameters
        let q := F.order d
        let nodes := corrupt d
        let wH := PrimeOrderGroupFamily.dotProductNat q
          (nodes.map fun node => PrimeOrderGroupFamily.lagrangeWeightNat q nodes node (iStar d))
          inp.corruptShares
        pWord == F.smul (d, wH, hWord)) :=
  rfl

/-- `thresholdPRFOverThresholdDistinguisher` makes at most `2` oracle queries on every input. -/
theorem isQueryBounded_thresholdPRFOverThresholdDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (corrupt : F.Desc → List ℕ) (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt inp) 2 := by
  rw [thresholdPRFOverThresholdDistinguisher_eq]
  exact isQueryBounded_twoQueryThresholdPRF F iStar _ inp

/-- Uniform strict oracle-PPT certificate for `thresholdPRFOverThresholdDistinguisher` whenever
`iStar` and `corrupt` are computable in polynomial time on group descriptions. -/
theorem isOraclePPT_thresholdPRFOverThresholdDistinguisher (F : PrimeOrderGroupFamily)
    {iStar : F.Desc → ℕ} {corrupt : F.Desc → List ℕ}
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat)) :
    (thresholdPRFOverThresholdDistinguisher F iStar corrupt).IsOraclePPT := by
  rw [thresholdPRFOverThresholdDistinguisher_eq]
  refine isOraclePPT_twoQueryThresholdPRF F hiStar ?_
  have hi := hiStar
  have hc := hcorrupt
  realize_ppt

private theorem lagrangeWeightNat_cons_zero_ne_zero (q : ℕ) [Fact q.Prime] (corrupt : List ℕ)
    (iStar : ℕ) (hnot : (iStar : ZMod q) ∉ corrupt.map (Nat.cast : ℕ → ZMod q)) :
    (PrimeOrderGroupFamily.lagrangeWeightNat q (0 :: corrupt) 0 iStar : ZMod q) ≠ 0 := by
  rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast, List.map_cons, List.prod_cons, Nat.cast_zero]
  simp only [↓reduceIte, one_mul, ne_eq, List.prod_eq_zero_iff, List.mem_map,
    not_exists, not_and]
  intro j hj hzero
  by_cases hj0 : (j : ZMod q) = 0
  · simp [hj0] at hzero
  · have hzero' : ((iStar : ZMod q) - j) / (0 - (j : ZMod q)) = 0 := by
      simpa [hj0] using hzero
    rcases div_eq_zero_iff.mp hzero' with h | h
    · rw [sub_eq_zero] at h
      exact hnot (List.mem_map.mpr ⟨j, hj, h.symm⟩)
    · rw [zero_sub, neg_eq_zero] at h
      exact hj0 h

private theorem map_fst_runWith_overThreshold_real_eq_pure (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (n : ℕ) (d : F.Desc)
    {t : ℕ} (hlt : t < (corrupt d).length) (hi : iStar d ∈ parties d)
    (hcor_nodup : ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    (ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt
        { secParam := n
          groupParameters := d
          corruptShares := (corrupt d).map fun l => (shareAt F d k r l).val
          verificationKeys := (parties d).map fun i =>
            F.encode d (shareAt F d k r i • F.generator d) }) []).map Prod.fst = PMF.pure true := by
  rw [thresholdPRFOverThresholdDistinguisher_eq,
    runWith_realOracle_twoQueryThresholdPRF F parties iStar _ d k r _ rfl hi]
  have hwH : (PrimeOrderGroupFamily.dotProductNat (F.order d)
      ((corrupt d).map fun node =>
        PrimeOrderGroupFamily.lagrangeWeightNat (F.order d) (corrupt d) node (iStar d))
      ((corrupt d).map fun l => (shareAt F d k r l).val) : ZMod (F.order d)) =
      shareAt F d k r (iStar d) := by
    rw [PrimeOrderGroupFamily.dotProductNat_cast, List.zip_map', List.map_map]
    simpa only [shareAt, Function.comp_def, ZMod.natCast_zmod_val] using
      (PrimeOrderGroupFamily.eval_eq_sum_lagrangeWeightNat_mul_eval hcor_nodup
        ((Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ k t r).trans_le
          (by exact_mod_cast hlt)) (iStar d)).symm
  simp only [F.smul_encode, hwH, beq_self_eq_true]
  exact PMF.map_const _ _

private theorem prob_overThreshold_ideal_at_le (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (n : ℕ) (d : F.Desc)
    {t : ℕ} (hi : iStar d ∈ parties d)
    (hi_not : (iStar d : ZMod (F.order d)) ∉ (corrupt d).map (Nat.cast : ℕ → ZMod (F.order d)))
    (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    let σ := (corrupt d).map fun l => (shareAt F d k r l).val
    let inp : ThresholdPRFWordInput F :=
      { secParam := n
        groupParameters := d
        corruptShares := σ
        verificationKeys := (parties d).map fun i =>
          F.encode d (shareAt F d k r i • F.generator d) }
    let randPair : PMF (F.Carrier d × F.Carrier d) := do
      let β ← PMF.uniformOfFintype (ZMod (F.order d))
      let γ ← PMF.uniformOfFintype (ZMod (F.order d))
      return (β • F.generator d, γ • F.generator d)
    ((ProbOracleComp.runWith (thresholdPRFPairSimOracle F d (parties d) (corrupt d) σ randPair)
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt inp) []).map Prod.fst) true ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  intro σ inp randPair
  have hw0 := lagrangeWeightNat_cons_zero_ne_zero (F.order d) (corrupt d) (iStar d) hi_not
  have hlen : (corrupt d).length ≤ σ.length := by simp [σ]
  rw [thresholdPRFOverThresholdDistinguisher_eq,
    runWith_pairSimOracle_twoQueryThresholdPRF F parties corrupt iStar _ d σ randPair inp rfl hi]
  simp only [randPair, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_le_on_support _ fun β _ => ?_
  refine le_of_le_of_eq (PMF.uniformOfFintype_bind_pure_apply_true_le fun γ₁ h₁ γ₂ h₂ => ?_)
    (by rw [ZMod.card])
  have h := F.encode_injective d ((beq_iff_eq.mp h₁).trans (beq_iff_eq.mp h₂).symm)
  simp only [PrimeOrderGroupFamily.lagrangeCombine, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def, List.map_fst_zip hlen, smul_smul] at h
  exact mul_left_cancel₀ hw0 (F.smul_generator_injective d (add_right_cancel h))

/-- **Over-threshold coalition break**: whenever `corrupt d` strictly exceeds `threshold d` with
distinct nodes modulo `F.order d` and an honest party `iStar d ∈ parties d` not congruent to any
corrupt node, the `2`-query adversary `thresholdPRFOverThresholdDistinguisher` achieves
distinguishing advantage at least `1 - expectedInvOrder` (`≥ 1 / 2`). -/
theorem one_sub_expected_inv_order_le_advantage_thresholdPRFWord_overThreshold
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ) (n : ℕ)
    (hover : ∀ d ∈ (setup n).support,
      threshold d < (corrupt d).length ∧ iStar d ∈ parties d ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup ∧
      (iStar d : ZMod (F.order d)) ∉ (corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))) :
    1 - (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤
      Game.advantage
        (thresholdPRFWordRealGame F setup parties threshold corrupt
          (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt
          (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n) := by
  have hreal : thresholdPRFWordRealGame F setup parties threshold corrupt
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n = PMF.pure true := by
    rw [thresholdPRFWordRealGame]
    refine PMF.bind_eq_pure_of_forall_mem_support fun d hd =>
      PMF.bind_eq_pure_of_forall_mem_support fun k _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun r _ => ?_
    exact map_fst_runWith_overThreshold_real_eq_pure F parties corrupt iStar n d (hover d hd).1
      (hover d hd).2.1 (hover d hd).2.2.1 k r
  have hideal : thresholdPRFWordIdealGame F setup parties threshold corrupt
      (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n true ≤
      ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
    rw [thresholdPRFWordIdealGame, PMF.bind_apply]
    refine PMF.tsum_mul_mono_support _ fun d hd => PMF.bind_apply_le_on_support _ fun k _ =>
      PMF.bind_apply_le_on_support _ fun r _ => ?_
    simpa only using prob_overThreshold_ideal_at_le F parties corrupt iStar n d (hover d hd).2.1
      (hover d hd).2.2.2 k r
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left
    (ENNReal.toNNReal_mono (F.expected_inv_order_ne_top (setup n)) hideal) 1

/-- **Asymptotic over-threshold coalition refutation**: if `corrupt d` strictly exceeds
`threshold d` with distinct nodes modulo `F.order d` and a polynomial-time honest node
`iStar d ∈ parties d` not congruent to any corrupt node, word-level threshold DDH-PRF security fails
against uniform strict oracle-PPT adversaries (`advantage ≥ 1 / 2` everywhere). -/
theorem not_indistinguishable_thresholdPRFWord_of_overThreshold
    (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ)
    (hiStar : ComputableInPolyTime iStar F.encDesc encNat)
    (hcorrupt : ComputableInPolyTime corrupt F.encDesc (encList encNat))
    (hover : ∀ n, ∀ d ∈ (setup n).support,
      threshold d < (corrupt d).length ∧ iStar d ∈ parties d ∧
      ((corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup ∧
      (iStar d : ZMod (F.order d)) ∉ (corrupt d).map (Nat.cast : ℕ → ZMod (F.order d))) :
    ¬ Game.Indistinguishable
        (thresholdPRFWordRealGame F setup parties threshold corrupt)
        (thresholdPRFWordIdealGame F setup parties threshold corrupt)
        ThresholdPRFWordAdversary.IsOraclePPT := by
  intro hind
  have hneg := hind (thresholdPRFOverThresholdDistinguisher F iStar corrupt)
    (isOraclePPT_thresholdPRFOverThresholdDistinguisher F hiStar hcorrupt)
  have hge : ∀ n, (1 / 2 : ℝ≥0) ≤ Game.advantage
      (thresholdPRFWordRealGame F setup parties threshold corrupt
        (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n)
      (thresholdPRFWordIdealGame F setup parties threshold corrupt
        (thresholdPRFOverThresholdDistinguisher F iStar corrupt) n) := fun n => by
    have htsum : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ ∑' d, setup n d * (2 : ℝ≥0∞)⁻¹ :=
      tsum_le_tsum fun d => mul_le_mul_of_nonneg_left
        (ENNReal.inv_le_inv.mpr (by exact_mod_cast (F.prime_order d).two_le)) zero_le
    have hle2 : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
      htsum.trans (by simp [ENNReal.tsum_mul_right, PMF.tsum_coe])
    have hinv : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ 1 / 2 := by
      have hle : (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal ≤ ((2 : ℝ≥0∞)⁻¹).toNNReal :=
        ENNReal.toNNReal_mono (by simp) hle2
      refine hle.trans_eq ?_
      ennreal_to_nnreal
      norm_num
    have h12 : (1 / 2 : ℝ≥0) = 1 - 1 / 2 := by
      rw [← NNReal.coe_inj]
      push_cast
      norm_num
    exact h12.symm ▸ (tsub_le_tsub_left hinv 1).trans
      (one_sub_expected_inv_order_le_advantage_thresholdPRFWord_overThreshold
        F setup parties corrupt threshold iStar n (hover n))
  exact not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) (negligible_of_le hneg hge)

/-! ### Fixed-group zero-hash lower-bound witness under valid corruptions -/

/-- Explicit `2`-query uniform strict oracle-PPT adversary against `thresholdPRFWordRealGame` on
valid `(parties, threshold, corrupt)` setups: queries `.hash []` and `.partialEval` at `iStar d`
and tests whether both replies equal the identity encoding `F.encode d 0`, occurring with
probability `(F.order d)⁻¹` in `thresholdPRFWordRealGame` vs `(F.order d)⁻²` in
`thresholdPRFWordIdealGame`. -/
noncomputable def thresholdPRFZeroHashDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) : ThresholdPRFWordAdversary F := fun inp => do
  let d := inp.groupParameters
  let cap := F.elemLenBound d
  let hWord ← List.take cap <$> ProbOracleComp.query (ThresholdPRFOp.hash, [])
  let pWord ← List.take cap <$> ProbOracleComp.query
    (ThresholdPRFOp.partialEval, encProd encNat encBits (iStar d, []))
  let zeroWord := F.encode d 0
  return (hWord == zeroWord && pWord == zeroWord)

private theorem thresholdPRFZeroHashDistinguisher_eq (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) :
    thresholdPRFZeroHashDistinguisher F iStar =
      twoQueryThresholdPRF F iStar (fun inp hWord pWord =>
        let zeroWord := F.encode inp.groupParameters 0
        hWord == zeroWord && pWord == zeroWord) :=
  rfl

/-- `thresholdPRFZeroHashDistinguisher` makes at most `2` oracle queries on every input. -/
theorem isQueryBounded_thresholdPRFZeroHashDistinguisher (F : PrimeOrderGroupFamily)
    (iStar : F.Desc → ℕ) (inp : ThresholdPRFWordInput F) :
    ProbOracleComp.IsQueryBounded (thresholdPRFZeroHashDistinguisher F iStar inp) 2 := by
  rw [thresholdPRFZeroHashDistinguisher_eq]
  exact isQueryBounded_twoQueryThresholdPRF F iStar _ inp

/-- Uniform strict oracle-PPT certificate for `thresholdPRFZeroHashDistinguisher` whenever `iStar`
is computable in polynomial time on group descriptions. -/
theorem isOraclePPT_thresholdPRFZeroHashDistinguisher (F : PrimeOrderGroupFamily)
    {iStar : F.Desc → ℕ} (hiStar : ComputableInPolyTime iStar F.encDesc encNat) :
    (thresholdPRFZeroHashDistinguisher F iStar).IsOraclePPT := by
  rw [thresholdPRFZeroHashDistinguisher_eq]
  refine isOraclePPT_twoQueryThresholdPRF F hiStar ?_
  realize_ppt

private theorem prob_zeroHash_real_at (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (d : F.Desc) {t : ℕ}
    (hi : iStar d ∈ parties d) (n : ℕ) (k : ZMod (F.order d))
    (r : Fin t → ZMod (F.order d)) :
    ((ProbOracleComp.runWith (thresholdPRFRealOracle F d (parties d) k r)
      (thresholdPRFZeroHashDistinguisher F iStar
        { secParam := n
          groupParameters := d
          corruptShares := (corrupt d).map fun l => (shareAt F d k r l).val
          verificationKeys := (parties d).map fun i =>
            F.encode d (shareAt F d k r i • F.generator d) }) []).map Prod.fst) true =
      (F.order d : ℝ≥0∞)⁻¹ := by
  rw [thresholdPRFZeroHashDistinguisher_eq,
    runWith_realOracle_twoQueryThresholdPRF F parties iStar _ d k r _ rfl hi]
  let q := F.order d
  have hzero (α : ZMod q) :
      (true = ((F.encode d (α • F.generator d) == F.encode d 0) &&
        (F.encode d (shareAt F d k r (iStar d) • (α • F.generator d)) == F.encode d 0))) ↔
        α = 0 := by
    rw [eq_comm, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, (F.encode_injective d).eq_iff,
      (F.encode_injective d).eq_iff, ← zero_smul (ZMod q) (F.generator d),
      (F.smul_generator_injective d).eq_iff, and_iff_left_of_imp]
    rintro rfl
    simp
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, ZMod.card, hzero, tsum_ite_eq]

private theorem prob_zeroHash_ideal_at (F : PrimeOrderGroupFamily)
    (parties corrupt : F.Desc → List ℕ) (iStar : F.Desc → ℕ) (d : F.Desc) {t : ℕ}
    (hi : iStar d ∈ parties d)
    (hi_not : (iStar d : ZMod (F.order d)) ∉ (corrupt d).map (Nat.cast : ℕ → ZMod (F.order d)))
    (n : ℕ) (k : ZMod (F.order d)) (r : Fin t → ZMod (F.order d)) :
    let σ := (corrupt d).map fun l => (shareAt F d k r l).val
    let inp : ThresholdPRFWordInput F :=
      { secParam := n
        groupParameters := d
        corruptShares := σ
        verificationKeys := (parties d).map fun i =>
          F.encode d (shareAt F d k r i • F.generator d) }
    let randPair : PMF (F.Carrier d × F.Carrier d) := do
      let β ← PMF.uniformOfFintype (ZMod (F.order d))
      let γ ← PMF.uniformOfFintype (ZMod (F.order d))
      return (β • F.generator d, γ • F.generator d)
    ((ProbOracleComp.runWith (thresholdPRFPairSimOracle F d (parties d) (corrupt d) σ randPair)
      (thresholdPRFZeroHashDistinguisher F iStar inp) []).map Prod.fst) true =
      (F.order d : ℝ≥0∞)⁻¹ * (F.order d : ℝ≥0∞)⁻¹ := by
  intro σ inp randPair
  let _ : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  rw [thresholdPRFZeroHashDistinguisher_eq,
    runWith_pairSimOracle_twoQueryThresholdPRF F parties corrupt iStar _ d σ randPair inp rfl hi]
  dsimp only [inp]
  have hw0 := lagrangeWeightNat_cons_zero_ne_zero q (corrupt d) (iStar d) hi_not
  have hzero (β γ : ZMod q) :
      (true = ((F.encode d (β • F.generator d) == F.encode d 0) &&
        (F.encode d (F.lagrangeCombine d (iStar d)
            ((0, γ • F.generator d) :: ((corrupt d).zip σ).map
              fun lc => (lc.1, (lc.2 : ZMod q) • (β • F.generator d)))) ==
          F.encode d 0))) ↔ (γ = 0 ∧ β = 0) := by
    rw [eq_comm, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, (F.encode_injective d).eq_iff,
      (F.encode_injective d).eq_iff, ← zero_smul (ZMod q) (F.generator d),
      (F.smul_generator_injective d).eq_iff, and_comm]
    refine and_congr_left fun hβ => ?_
    subst hβ
    rw [zero_smul]
    simp only [smul_zero, PrimeOrderGroupFamily.lagrangeCombine, List.map_cons, List.sum_cons,
      List.map_map, Function.comp_def,
      List.map_fst_zip (by simp [σ] : (corrupt d).length ≤ σ.length), smul_smul]
    rw [List.sum_eq_zero (by simp), add_zero, ← zero_smul (ZMod (F.order d)) (F.generator d),
      (F.smul_generator_injective d).eq_iff, mul_eq_zero, or_iff_right hw0]
  simp only [randPair, PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.map,
    Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_apply, PMF.pure_apply,
    PMF.uniformOfFintype_apply, ZMod.card, hzero, ite_and, mul_one, tsum_ite_eq,
    mul_ite, mul_zero]

/-- **Exact fixed-group zero-hash lower bound under valid corruptions**: on any fixed group `d₀`
with `iStar d₀ ∈ parties d₀` not congruent to any corrupt node, the `2`-query strict PPT adversary
`thresholdPRFZeroHashDistinguisher` achieves exact distinguishing advantage
`((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2` between `thresholdPRFWordRealGame` and
`thresholdPRFWordIdealGame` (yielding an unconditional total-advantage lower bound rather than
isolating `(F.order d₀)⁻¹` from `εDDH`). -/
theorem advantage_thresholdPRFWord_zeroHash_pure (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : F.Desc → ℕ) (n : ℕ)
    (hi : iStar d₀ ∈ parties d₀)
    (hi_not :
      (iStar d₀ : ZMod (F.order d₀)) ∉ (corrupt d₀).map (Nat.cast : ℕ → ZMod (F.order d₀))) :
    Game.advantage
        (thresholdPRFWordRealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
          (thresholdPRFZeroHashDistinguisher F iStar) n)
        (thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
          (thresholdPRFZeroHashDistinguisher F iStar) n) =
      ((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2 := by
  have hreal : thresholdPRFWordRealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
      (thresholdPRFZeroHashDistinguisher F iStar) n true = (F.order d₀ : ℝ≥0∞)⁻¹ := by
    simp only [thresholdPRFWordRealGame, PMF.pure_bind, PMF.bind_apply]
    simp_rw [prob_zeroHash_real_at F parties corrupt iStar d₀ hi n,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hideal : thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt
      (thresholdPRFZeroHashDistinguisher F iStar) n true =
      (F.order d₀ : ℝ≥0∞)⁻¹ * (F.order d₀ : ℝ≥0∞)⁻¹ := by
    simp only [thresholdPRFWordIdealGame, PMF.pure_bind, PMF.bind_apply]
    simp_rw [prob_zeroHash_ideal_at F parties corrupt iStar d₀ hi hi_not n,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have h1 : ((F.order d₀ : ℝ≥0∞)⁻¹).toNNReal = (F.order d₀ : ℝ≥0)⁻¹ := by ennreal_to_nnreal
  have h2 : ((F.order d₀ : ℝ≥0∞)⁻¹ * (F.order d₀ : ℝ≥0∞)⁻¹).toNNReal =
      (F.order d₀ : ℝ≥0)⁻¹ * (F.order d₀ : ℝ≥0)⁻¹ := by ennreal_to_nnreal
  have hqpos : (0 : ℝ) < F.order d₀ := by exact_mod_cast (F.prime_order d₀).pos
  have hle : (F.order d₀ : ℝ)⁻¹ * (F.order d₀ : ℝ)⁻¹ ≤ (F.order d₀ : ℝ)⁻¹ :=
    mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by exact_mod_cast (F.prime_order d₀).one_le))
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.succProbability, Game.succProbability, hreal,
    hideal, h1, h2]
  simp only [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast,
    abs_of_nonneg (sub_nonneg.mpr hle), Nat.cast_sub (F.prime_order d₀).one_le, Nat.cast_one]
  field_simp [hqpos.ne']

/-- **Asymptotic fixed-group refutation under valid corruptions**: for any fixed group `d₀` with
fixed honest party `iStar ∈ parties d₀` not congruent to any corrupt node, word-level threshold
DDH-PRF security cannot hold unconditionally without scaling `F.order d₀` (`advantage =
((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2 > 0`). -/
theorem not_indistinguishable_thresholdPRFWord_of_fixedGroup
    (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (iStar : ℕ)
    (hi : iStar ∈ parties d₀)
    (hi_not : (iStar : ZMod (F.order d₀)) ∉ (corrupt d₀).map (Nat.cast : ℕ → ZMod (F.order d₀))) :
    ¬ Game.Indistinguishable
        (thresholdPRFWordRealGame F (fun _ => PMF.pure d₀) parties threshold corrupt)
        (thresholdPRFWordIdealGame F (fun _ => PMF.pure d₀) parties threshold corrupt)
        ThresholdPRFWordAdversary.IsOraclePPT := by
  intro hind
  have hneg := hind (thresholdPRFZeroHashDistinguisher F fun _ => iStar)
    (isOraclePPT_thresholdPRFZeroHashDistinguisher F (ComputableInPolyTime.const iStar))
  have hpos : (0 : ℝ≥0) < ((F.order d₀ - 1 : ℕ) : ℝ≥0) / (F.order d₀ : ℝ≥0) ^ 2 :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (F.prime_order d₀).one_lt))
      (pow_pos (Nat.cast_pos.mpr (F.prime_order d₀).pos) 2)
  exact not_negligible_const hpos.ne' (hneg.congr fun n =>
    advantage_thresholdPRFWord_zeroHash_pure F d₀ parties corrupt threshold (fun _ => iStar) n
      hi hi_not)

end Cslib.Crypto.Protocols.ThresholdPRF
