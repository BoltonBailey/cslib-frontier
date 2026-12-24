/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Security.Extraction
public import CslibFrontier.Crypto.Computational.ChouOrlandiOT.Security.Simulator
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Single-instance, `Bool`-output, PPT-sampled-input ROM sender privacy for Chou–Orlandi OT

Proves single-instance, `Bool`-output, uniform PPT-sampled-input ROM sender privacy
(`COSenderPrivacy`) of the word-level 1-out-of-2 Chou–Orlandi oblivious transfer protocol
(`ChouOrlandiOT.Scheme`) in the random-oracle model under uniform `CDH` and `DDH` of the underlying
`DecodablePrimeOrderGroupFamily`, reusing the word-level Square-DH → CDH reduction in
`CslibFrontier.Crypto.Computational.DiffieHellman.SquareDH`.

Submodules re-exported here: `Security.Simulator` (real/ideal games, `COSenderPrivacy`, universal
simulator `coSim`, `coLookup`/`coPendHit` API), `Security.Hybrid` (uniform-exponent and until-bad
hops), and `Security.Extraction` (Square-DH extractor `coToSqDH`).

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coIdealOTHandler`,
  `coSenderRealGame`, `coSenderIdealGame`, `COSenderPrivacy`: real-world (lazy ROM) and
  ideal-world (single-query `IdealOT`) sender-privacy experiments.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.coSim`, `coToSqDH`: universal strict oracle-PPT
  simulator and strict-PPT Square-DH bad-event extractor.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isOraclePPTOn_coSim`, `isPPTOn_coToSqDH`: uniform
  strict (oracle-)PPT certificates for `coSim` and `coToSqDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.advantage_coSenderReal_coSenderIdeal_le`:
  quantitative ROM sender-privacy bound in terms of `coSim`, `coToSqDH`, and `sqDHWordGame`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.coSenderPrivacy`,
  `CDH.coSenderPrivacy_pure`, `DDH.coSenderPrivacy`: single-instance, `Bool`-output,
  PPT-sampled-input ROM sender privacy under uniform `F.CDH` and `F.DDH`.

## Scope

Inspired by [ChouOrlandi2015] (bibliographic metadata only; primary PDF not consulted), so all
results are standalone word-level ROM theorems rather than cited-paper locator claims.
`COSenderPrivacy` models single-instance static non-UC sender privacy with the following explicit
scope restrictions:
1. The malicious receiver `R` outputs a single `Bool` with no auxiliary input `z` and no separate
   joint `(m₀, m₁)` post-distinguisher `D`; folding any distinguisher `D` into `R` means
   `COSenderPrivacy` quantifies `∀ R, ∃ sim` over `Bool`-outputting `R`, placing `∃ sim` after `D`
   (rather than `∀ R, ∃ sim, ∀ D` over a `List Bool` view), even though `coSim` is a universal
   black-box simulator.
2. The message-pair sampler `gen` is restricted to uniform strict-PPT samplers
   (`IsPPTOn (encProd encUnary F.encDesc) (encProd encBits encBits)`), which is used by
   `isPPTOn_coToSqDH` for the uniform `CDH` reduction.
3. `coSenderEncOracle` hashes `k_i` alone rather than `(A, B, k_i)`.

## References

* [ChouOrlandi2015] T. Chou and C. Orlandi, *The Simplest Protocol for Oblivious Transfer*,
  LATINCRYPT 2015.
-/

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols.BellareMicaliOT PrimeOrderGroupFamily
open scoped NNReal ENNReal

namespace DecodablePrimeOrderGroupFamily

variable (F : DecodablePrimeOrderGroupFamily)

public section

/-! ### Quantitative ROM sender-privacy bound and CDH/DDH sender privacy theorems -/

/-- **Quantitative ROM sender-privacy bound** (for `Bool`-outputting query-bounded receivers `R`
and `coSenderEncOracle` hashing `k_i` alone): for every message-pair sampler `gen` returning
`msgLen n`-bit pairs and every query-bounded receiver `R`, the advantage between
`coSenderRealGame` and `coSenderIdealGame` with universal simulator `coSim` is bounded by
`2 / 2 ^ n`, the trivial zero-exponent CDH success probability, and `(2 * (QMax + 1))²` times the
word-level Square-DH success probability of `coToSqDH`. -/
theorem advantage_coSenderReal_coSenderIdeal_le (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (gen : ℕ → F.Desc → ProbComp (List Bool × List Bool))
    (hgenLen : ∀ n d m, m ∈ (ProbComp.eval (gen n d)).support →
      m.1.length = msgLen n ∧ m.2.length = msgLen n)
    (R : ℕ → List Bool → FunctionOracleComp Bool Bool) {descBound pkBound : ℕ → ℕ}
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    (hpk : ∀ n d (a : ZMod (F.order d)),
      (F.encDesc d).length ≤ descBound n → (F.encode d (a • F.generator d)).length ≤ pkBound n)
    {c deg : ℕ} (hQuery : ∀ n input, (R n input).IsQueryBounded (c * (n + input.length + 2) ^ deg))
    (n : ℕ) :
    let QMax := c * (n + (2 * descBound n + 2 * pkBound n + 3) + 2) ^ deg
    (Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) : ℝ) ≤
      ((1 / 2 ^ n : ℝ≥0) : ℝ) + ((1 / 2 ^ n : ℝ≥0) : ℝ) +
        Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n) +
        ((2 * (QMax + 1) : ℕ) : ℝ) ^ 2 *
          Game.succProbability
            (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n) := by
  intro QMax
  have hQb : ∀ d ∈ (setup n).support, ∀ a : ZMod (F.order d), a ≠ 0 →
      let inp := encProd F.encDesc encBits (d, F.encode d (a • F.generator d))
      let Q := c * (n + inp.length + 2) ^ deg
      (R n inp).IsQueryBounded Q ∧ Q ≤ QMax := by
    intro d hd a _ inp Q
    refine ⟨hQuery n inp, Nat.mul_le_mul_left c (Nat.pow_le_pow_left ?_ deg)⟩
    have hlen0 : inp.length ≤
        2 * (F.encDesc d).length + 2 * (F.encode d (a • F.generator d)).length + 3 := by
      dsimp only [inp]; enc_len
    have h1 := hsetup n d hd
    have h2 := hpk n d a h1
    omega
  have h1 := F.advantage_coSenderRealGame_coRealUniformGame_le setup msgLen gen R n
  have h2 := F.advantage_coRealUniform_coSimJointUniform_le setup msgLen gen hgenLen R n
  have h3 := F.advantage_coSimJointUniform_coSenderIdeal_le setup msgLen gen R n
  have htri : Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) ≤
      (1 / 2 ^ n : ℝ≥0) +
        Game.succProbability (F.coSimBadOrZeroGame setup msgLen gen R n) +
        (1 / 2 ^ n : ℝ≥0) := by
    game_trans [F.coRealUniformGame setup msgLen gen R n,
      F.coSimJointUniformGame setup msgLen gen R n] using [h1, h2, h3]
  have h4 := F.succProbability_coSimBadOrZeroGame_le setup msgLen gen hgenLen R hQb
  have hzero : (Game.succProbability (F.coZeroEventGame setup n) : ℝ) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
        F.toPrimeOrderGroupFamily.wordZeroCDHSolver n) :=
    NNReal.coe_le_coe.mpr (F.succProbability_coZeroEventGame_le_cdhWordGame setup n)
  have htriR := NNReal.coe_le_coe.mpr htri
  simp only [NNReal.coe_add] at htriR
  linarith

/-- **Single-instance, `Bool`-output, PPT-sampled-input ROM sender privacy for Chou–Orlandi OT
under uniform `CDH`**: establishes `F.COSenderPrivacy setup msgLen` (with uniform strict-PPT
`IsPPTOn` message-pair samplers `gen`, no auxiliary input `z` or separate post-simulator
distinguisher `D`, and `coSenderEncOracle` hashing `k_i` alone). -/
theorem CDH.coSenderPrivacy {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    {descBound : ℕ → ℕ} (hdesc : PolynomiallyBounded descBound)
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy setup msgLen := by
  intro R hR
  refine ⟨F.coSim msgLen R, F.isOraclePPTOn_coSim hlen hR, fun gen hgen hgenLen => ?_⟩
  obtain ⟨c, deg, hQuery⟩ := hR.query_bounds
  obtain ⟨ce, ke, henc⟩ := F.toPrimeOrderGroupFamily.exists_length_encode_le
  let pkBound (n : ℕ) : ℕ := ce * (descBound n + 1) ^ ke
  have hpkPoly : PolynomiallyBounded pkBound := by dsimp only [pkBound]; fun_prop
  have hpk : ∀ n d (a : ZMod (F.order d)), (F.encDesc d).length ≤ descBound n →
      (F.encode d (a • F.generator d)).length ≤ pkBound n := fun n d a hd =>
    (henc d (a • F.generator d)).trans
      (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hd 1) ke))
  let QMax (n : ℕ) : ℕ := c * (n + (2 * descBound n + 2 * pkBound n + 3) + 2) ^ deg
  have hQMaxPoly : PolynomiallyBounded QMax := by dsimp only [QMax]; fun_prop
  have hWCDH := (F.cdh_iff_encoded setup).mp hCDH
  have hZero := hWCDH _ F.toPrimeOrderGroupFamily.isPPTOn_wordZeroCDHSolver
  have hSq := (hWCDH _ (F.toPrimeOrderGroupFamily.isPPTOn_sqDHToCDH
    (F.isPPTOn_coToSqDH hgen hR c deg))).sqrt
  have hBound : ∀ n, (Game.advantage (F.coSenderRealGame setup msgLen gen R n)
      (coSenderIdealGame setup gen (F.coSim msgLen R) n) : ℝ) ≤
      ((1 / 2 ^ n : ℝ≥0) : ℝ) + ((1 / 2 ^ n : ℝ≥0) : ℝ) +
        Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          F.toPrimeOrderGroupFamily.wordZeroCDHSolver n) +
        ((2 * (QMax n + 1) : ℕ) : ℝ) ^ 2 * NNReal.sqrt (Game.succProbability
          (F.toPrimeOrderGroupFamily.cdhWordGame setup
            (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R c deg)) n)) := fun n => by
    have hadv := F.advantage_coSenderReal_coSenderIdeal_le setup msgLen gen hgenLen R hsetup hpk
      (fun m inp => (hQuery m inp).1) n
    have hsq : (Game.succProbability
        (F.toPrimeOrderGroupFamily.sqDHWordGame setup (F.coToSqDH gen R c deg) n) : ℝ) ≤
        NNReal.sqrt (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (F.toPrimeOrderGroupFamily.sqDHToCDH (F.coToSqDH gen R c deg)) n)) := by
      rw [Real.coe_sqrt]
      exact Real.le_sqrt_of_sq_le
        (F.toPrimeOrderGroupFamily.sq_succProbability_sqDHWordGame_le_cdhWordGame setup
          (F.coToSqDH gen R c deg) n)
    exact hadv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by positivity)))
  negligible using hBound

/-- **Single-instance, `Bool`-output, PPT-sampled-input ROM sender privacy for deterministic group
setups under uniform `CDH`**: specializes `CDH.coSenderPrivacy` to
`fun n => PMF.pure (description n)`. -/
theorem CDH.coSenderPrivacy_pure {F : DecodablePrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy (fun n => PMF.pure (description n)) msgLen :=
  CDH.coSenderPrivacy hCDH hdescription
    (fun _ d hd => by rw [PMF.mem_support_pure_iff] at hd; rw [hd]) hlen

/-- **Single-instance, `Bool`-output, PPT-sampled-input ROM sender privacy under uniform `DDH`**
when `1 / order` is negligibly bounded: establishes `F.COSenderPrivacy setup msgLen` via `DDH.cdh`
and `CDH.coSenderPrivacy`. -/
theorem DDH.coSenderPrivacy {F : DecodablePrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    {descBound : ℕ → ℕ} (hdesc : PolynomiallyBounded descBound)
    (hsetup : ∀ n, ∀ d ∈ (setup n).support, (F.encDesc d).length ≤ descBound n)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n)
    (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0))
    {msgLen : ℕ → ℕ} (hlen : ComputableInPolyTime msgLen encUnary encUnary) :
    F.COSenderPrivacy setup msgLen :=
  CDH.coSenderPrivacy (hDDH.cdh hm0 hm hinv) hdesc hsetup hlen

end

end DecodablePrimeOrderGroupFamily

end Cslib.Crypto
