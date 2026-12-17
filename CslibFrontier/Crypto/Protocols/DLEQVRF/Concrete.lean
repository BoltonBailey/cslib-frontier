/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.DiffieHellman.WithKey.ControlConcrete
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.DLEQVRF.Security
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.FiatShamir.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.DLEQVRF
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete Bounds and Boundary Lower Bounds for `DLEQVRF`

Provides existential finite-control `ControlProfile` transfers, query-bounded fixed-group ROM
bounds, and boundary lower bounds/refutations as original, library-level complements to
`CslibFrontier/Crypto/Protocols/DLEQVRF.lean` and
`CslibFrontier/Crypto/Protocols/DLEQVRF/Security.lean`:

1. **Existential per-adversary `ControlProfile` word-level DDH bounds (`DLEQVRF.Security`):**
   * `exists_dleqVRFRealWordGame_concrete_le_ddh` and
     `dleqVRFWord_singleChallenge_pseudorandom_of_ddhControlWithin`: single-challenge,
     random-input, non-adaptive programmable-ROM concrete bound `εDDH n B + 7 / 2 ^ n` under
     `PrimeOrderGroupFamily.WithinDDHControl` (for existential `B : ControlProfile` extracted
     after `A` and `chalLen` via `isPPT_dleqVRFToDDH` and `exists_withinControlProfile_of_isPPTOn`,
     not a `(t, q, ε)` resource map, because `IsOraclePPT` / `OracleDistinguisher` does not yet
     carry a uniform finite-control oracle predicate `#5285`) and asymptotic `IsOraclePPT`
     recovery via `PrimeOrderGroupFamily.ddh_of_controlWithin`.
2. **Word-level `0`-query lower bounds, group-order barrier, and `dleqVRFVerify` soundness-error
   floor:**
   * `dleqZeroOutputWordDistinguisher`: explicit `0`-query uniform strict oracle-PPT
     distinguisher testing whether the challenge output encodes `0`. With `q = F.order (d n)`, it
     achieves advantage at least `(q - 1) / q ^ 2 - 3 / 2 ^ n` (truncating to `0` in `ℝ≥0` whenever
     `n ≤ 3`; `advantage_dleqZeroOutputWordDistinguisher_ge`), refutes arbitrary
     `Game.IndistinguishableWithin` bounds below that threshold
     (`not_dleqVRFWord_indistinguishableWithin_of_zeroOutput`), and refutes asymptotic
     single-challenge word pseudorandomness along any group schedule whose order frequently lies at
     most `M` (`not_dleqVRFWord_pseudorandom_of_order_le`).
   * `inv_two_pow_le_dleqVRFVerify_wrongOutput` and `dleqVRFVerify_wrongOutput_chalLen_zero`:
     shows the trivial zero proof `(encode d 0, encode d 0, 0)` convinces `dleqVRFVerify` on
     arbitrary wrong outputs `γ` with probability at least `((2 : ℝ≥0) ^ chalLen n)⁻¹` (and `= 1`
     when `chalLen n = 0`), contrasting pseudorandomness which holds even at `chalLen = 0`.
3. **Fixed-group ROM query bounds and Qro-query wrong-output lower bounds (`DLEQVRF`):**
   * `dleqVRF_zk_withinCalls`, `dleqVRF_honestKey_wrongOutput_soundness_withinQueries`, and
     `dleqVRF_adaptive_honestKey_wrongOutput_soundness_withinCalls`: `n`-indexed query-bounded
     concrete `Game.IndistinguishableWithin` and `Game.SuccWithin` packages in the programmable
     ROM (overwrite simulator; no simulator/extractor efficiency claim, `#5293`), derived directly
     from `DLEQVRF.lean`.
   * `dleqWrongOutputTrialProver` and
     `succProbability_fiatShamirNIZKPokGame_dleqWrongOutputTrialProver_eq`: explicit `Qro`-query
     prover whose commitments are distinct whenever `q` is prime, `g ≠ 0`, and `Qro < q`, achieving
     exact success probability `1 - (1 - |C|⁻¹) ^ (Qro + 1)` on any wrong output `γ ≠ sk • u`
     (matching `(Qro + 1) / |C|` at `Qro = 0`, `= 1` at `|C| = 1`, and strictly below `(Qro + 1) /
     |C|` for `Qro ≥ 1, |C| ≥ 2`), refuting smaller `Game.SuccWithin` bounds even without assuming
     `γ ≠ sk • u` (`not_dleqVRF_honestKey_wrongOutput_succWithin_of_lt`).

## Main definitions

* `Cslib.Crypto.Protocols.DLEQVRF.dleqZeroOutputWordDistinguisher`: `0`-query oracle-PPT
  zero-output word distinguisher.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqWrongOutputTrialProver`: `Qro`-query cheating prover for
  `fiatShamirNIZKPokGame`.

## Main results

* `Cslib.Crypto.Protocols.DLEQVRF.exists_dleqVRFRealWordGame_concrete_le_ddh`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFWord_singleChallenge_pseudorandom_of_ddhControlWithin`:
  word-level existential finite-control transfer and asymptotic recovery.
* `Cslib.Crypto.Protocols.DLEQVRF.isOraclePPT_dleqZeroOutputWordDistinguisher`,
  `Cslib.Crypto.Protocols.DLEQVRF.isQueryBounded_dleqZeroOutputWordDistinguisher`,
  `Cslib.Crypto.Protocols.DLEQVRF.advantage_dleqZeroOutputWordDistinguisher_ge`,
  `Cslib.Crypto.Protocols.DLEQVRF.not_dleqVRFWord_indistinguishableWithin_of_zeroOutput`,
  `Cslib.Crypto.Protocols.DLEQVRF.not_dleqVRFWord_pseudorandom_of_order_le`,
  `Cslib.Crypto.Protocols.DLEQVRF.inv_two_pow_le_dleqVRFVerify_wrongOutput`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRFVerify_wrongOutput_chalLen_zero`: word-level zero-query
  lower bounds, order barrier, and verifier challenge-length bounds.
* `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_zk_withinCalls`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_honestKey_wrongOutput_soundness_withinQueries`,
  `Cslib.Crypto.Protocols.DLEQVRF.dleqVRF_adaptive_honestKey_wrongOutput_soundness_withinCalls`,
  `Cslib.Crypto.Protocols.DLEQVRF.isQueryBounded_dleqWrongOutputTrialProver`,
`Cslib.Crypto.Protocols.DLEQVRF.succProbability_fiatShamirNIZKPokGame_dleqWrongOutputTrialProver_eq`
  and `Cslib.Crypto.Protocols.DLEQVRF.not_dleqVRF_honestKey_wrongOutput_succWithin_of_lt`:
  fixed-group query-bounded concrete security and `Qro`-query wrong-output lower bounds.
-/

public section

namespace Cslib.Crypto.Protocols.DLEQVRF

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Cslib.Probability
open Cslib.Probability.ControlTime Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Word-level existential finite-control DDH bounds and asymptotic recovery -/

section WordConcrete

/-- **Existential finite-control word-level DLEQ-VRF bound under `WithinDDHControl`**: for every
uniform strict oracle-PPT distinguisher `A` and unary-polytime `chalLen`, there exists a
polynomially bounded `ControlProfile` `B` (extracted after `A` and `chalLen`, `#5285`) such that
the single-challenge, random-input, non-adaptive programmable-ROM advantage is at most
`εDDH n B + 7 / 2 ^ n` at every `n`. -/
theorem exists_dleqVRFRealWordGame_concrete_le_ddh (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) {chalLen : ℕ → ℕ} {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hchal : ComputableInPolyTime chalLen encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ ∀ n : ℕ,
      Game.advantage (dleqVRFRealWordGame F setup chalLen A n)
        (dleqVRFRandomWordGame F setup chalLen A n) ≤ εDDH n B + 7 / (2 : ℝ≥0) ^ n := by
  obtain ⟨B, hBpoly, hBwithin⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_dleqVRFToDDH (F := F) hchal hA)
  refine ⟨B, hBpoly, fun n => ?_⟩
  exact (advantage_dleqVRFRealWordGame_randomWordGame_le F setup chalLen A n).trans
    (add_le_add (hDDH n B (dleqVRFToDDH F chalLen A) (hBwithin n)) le_rfl)

/-- **Asymptotic single-challenge, random-input, non-adaptive programmable-ROM DLEQ-VRF
pseudorandomness from finite-control `WithinDDHControl`**: recovers
`dleqVRFWord_singleChallenge_pseudorandom_of_ddh` whenever concrete `εDDH` is negligible along every
polynomially bounded `ControlProfile`. -/
theorem dleqVRFWord_singleChallenge_pseudorandom_of_ddhControlWithin
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} {chalLen : ℕ → ℕ}
    {εDDH : ℕ → ControlProfile → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
      (PrimeOrderGroupFamily.WithinDDHControl F) εDDH)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => εDDH n B)
    (hchal : ComputableInPolyTime chalLen encUnary encUnary) :
    Game.Indistinguishable (dleqVRFRealWordGame F setup chalLen)
      (dleqVRFRandomWordGame F setup chalLen) (IsOraclePPT encBool) :=
  dleqVRFWord_singleChallenge_pseudorandom_of_ddh
    (PrimeOrderGroupFamily.ddh_of_controlWithin hDDH hneg) hchal

end WordConcrete

/-! ### 2. Word-level `0`-query lower bounds, order barrier, and `dleqVRFVerify` floor -/

section WordSharpness

private noncomputable def chalOutputDecoder :
    Decoder (encProd encBits (encProd encBits (encProd encBits (encProd encBits encBits)))) :=
  Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)))

private lemma decode_encDLEQVRFChallenge_output (F : PrimeOrderGroupFamily)
    (c : DLEQVRFChallenge F) :
    (chalOutputDecoder.decode (encDLEQVRFChallenge F c)).2.2.2.1 = c.output := by
  rw [encDLEQVRFChallenge_apply]
  simp [chalOutputDecoder, Decoder.pair, Decoder.bits, undelimit_delimit_append,
    dropDelimited_delimit_append]

/-- `0`-query word-level distinguisher for `DLEQVRFChallenge F`: decodes the `output` word from
the framed challenge bundle and tests whether it equals `F.encode (d n) 0`. -/
noncomputable def dleqZeroOutputWordDistinguisher (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    OracleDistinguisher := fun n challengeWord =>
  let (_, _, _, outputWord, _) := chalOutputDecoder.decode challengeWord
  pure (outputWord == F.encode (d n) 0)

private lemma dleqZeroOutputWordDistinguisher_apply (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (n : ℕ) (challengeWord : List Bool) :
    dleqZeroOutputWordDistinguisher F d n challengeWord =
      pure (chalOutputDecoder.decode challengeWord |>.2.2.2.1 == F.encode (d n) 0) := rfl

/-- `dleqZeroOutputWordDistinguisher F d` is uniform strict oracle-PPT whenever `d` is computable
in polynomial time from unary `n` (automatically satisfied when `d` is constant). -/
theorem isOraclePPT_dleqZeroOutputWordDistinguisher (F : PrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPT encBool (dleqZeroOutputWordDistinguisher F d) := by
  have hdec := chalOutputDecoder.computableInPolyTime
  have henc := PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  realize_ppt [dleqZeroOutputWordDistinguisher]

/-- `dleqZeroOutputWordDistinguisher F d` makes zero random-oracle queries on every input. -/
theorem isQueryBounded_dleqZeroOutputWordDistinguisher (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (n : ℕ) (challengeWord : List Bool) :
    (dleqZeroOutputWordDistinguisher F d n challengeWord).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ 0

private lemma dleqVRFRealWordGame_zeroOutput_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (chalLen : ℕ → ℕ) (n : ℕ) (A : OracleDistinguisher)
    (hA : ∀ c : DLEQVRFChallenge F, c.groupParameters = d n →
      A n (encDLEQVRFChallenge F c) = pure (decide (c.output = F.encode (d n) 0))) :
    dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen A n =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun sk =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun b =>
          PMF.pure (decide ((sk : ZMod (F.order (d n))) = 0 ∨
            (b : ZMod (F.order (d n))) = 0)) := by
  have hAd (pk input output prf) :
      A n (encDLEQVRFChallenge F ⟨d n, pk, input, output, prf⟩) =
        pure (decide (output = F.encode (d n) 0)) := hA _ rfl
  have hzero (sk b : ZMod (F.order (d n))) :
      decide (F.encode (d n) ((sk * b) • F.generator (d n)) = F.encode (d n) 0) =
        decide (sk = 0 ∨ b = 0) := by
    have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
    rw [decide_eq_decide, (F.encode_injective (d n)).eq_iff,
      ← zero_smul (ZMod (F.order (d n))) (F.generator (d n)),
      (F.smul_generator_injective (d n)).eq_iff, mul_eq_zero]
  simp only [dleqVRFRealWordGame, Game.withSetup, dleqVRFKeyGen, dleqVRFEval, hAd,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, ProbOracleComp.runState_map, ProbOracleComp.runState_query,
    ProbOracleComp.runState_pure, StateT.run_bind, StateT.run_lift, StateT.run_map,
    StateT.run_pure, F.smul_encode, smul_smul, pmf_norm, PMF.bind_const, hzero]

private lemma dleqVRFRandomWordGame_zeroOutput_eq (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (chalLen : ℕ → ℕ) (n : ℕ) (A : OracleDistinguisher)
    (hA : ∀ c : DLEQVRFChallenge F, c.groupParameters = d n →
      A n (encDLEQVRFChallenge F c) = pure (decide (c.output = F.encode (d n) 0))) :
    dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen A n =
      (ProbComp.eval (F.sampleExp n (d n))).bind fun rγ =>
        PMF.pure (decide ((rγ : ZMod (F.order (d n))) = 0)) := by
  have hAd (pk input output prf) :
      A n (encDLEQVRFChallenge F ⟨d n, pk, input, output, prf⟩) =
        pure (decide (output = F.encode (d n) 0)) := hA _ rfl
  have hzero (rγ : ZMod (F.order (d n))) :
      decide (F.encode (d n) (rγ • F.generator (d n)) = F.encode (d n) 0) = decide (rγ = 0) := by
    rw [decide_eq_decide, (F.encode_injective (d n)).eq_iff,
      ← zero_smul (ZMod (F.order (d n))) (F.generator (d n)),
      (F.smul_generator_injective (d n)).eq_iff]
  simp only [dleqVRFRandomWordGame, Game.withSetup, dleqVRFKeyGen, dleqVRFSimProof, hAd,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbOracleComp.runState_pure, StateT.run_pure,
    pmf_norm, PMF.bind_const, hzero]

private lemma advantage_zeroOutputTest_ge (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (chalLen : ℕ → ℕ) (n : ℕ) (A : OracleDistinguisher)
    (hA : ∀ c : DLEQVRFChallenge F, c.groupParameters = d n →
      A n (encDLEQVRFChallenge F c) = pure (decide (c.output = F.encode (d n) 0))) :
    ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n ≤
      Game.advantage
        (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen A n)
        (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen A n) := by
  let gReal := dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen A n
  let gRand := dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen A n
  let U := PMF.uniformOfFintype (ZMod (F.order (d n)))
  let g₁ : Game := U.bind fun sk => U.bind fun b => PMF.pure (decide (sk = 0 ∨ b = 0))
  let g₂ : Game := U.bind fun rγ => PMF.pure (decide (rγ = 0))
  have hrealLoss : Game.advantage gReal g₁ ≤ 2 / (2 : ℝ≥0) ^ n := by
    rw [show gReal = dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen A n from rfl,
      dleqVRFRealWordGame_zeroOutput_eq F d chalLen n A hA]
    exact F.advantage_bind_sampleExp_pair_le n (d n) fun sk b => PMF.pure (decide (sk = 0 ∨ b = 0))
  have hrandLoss : Game.advantage g₂ gRand ≤ 1 / (2 : ℝ≥0) ^ n := by
    rw [show gRand = dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen A n from rfl,
      dleqVRFRandomWordGame_zeroOutput_eq F d chalLen n A hA, Game.advantage_comm]
    exact F.advantage_bind_sampleExp_le n (d n) fun rγ => PMF.pure (decide (rγ = 0))
  have hideal : ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 ≤
      Game.advantage g₁ g₂ := by
    have : Fact (F.order (d n)).Prime := ⟨F.prime_order (d n)⟩
    have h1 : g₁.succProbability =
        (2 * (F.order (d n) : ℝ≥0) - 1) / (F.order (d n) : ℝ≥0) ^ 2 := by
      simpa only [g₁, U, Game.succProbability, ZMod.card] using
        Probability.PMF.uniformOfFintype_bind_decide_or_eq_apply_true_toNNReal
          (0 : ZMod (F.order (d n))) 0
    have h2 : g₂.succProbability = (F.order (d n) : ℝ≥0)⁻¹ := by
      rw [Game.succProbability, Probability.PMF.bind_pure_decide_eq_apply_true']
      simp [U, PMF.uniformOfFintype_apply, ZMod.card]
    have hq0 : (F.order (d n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (F.prime_order (d n)).ne_zero
    have hq1 : 1 ≤ F.order (d n) := (F.prime_order (d n)).one_le
    rw [← NNReal.coe_le_coe]
    have hsub2 : (1 : ℝ≥0) ≤ 2 * (F.order (d n) : ℝ≥0) := by
      exact_mod_cast (by omega : 1 ≤ 2 * F.order (d n))
    have hsub : (((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 : ℝ) =
        (g₁.succProbability : ℝ) - (g₂.succProbability : ℝ) := by
      rw [h1, h2]
      simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_sub hsub2,
        NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, NNReal.coe_natCast,
        Nat.cast_sub hq1, Nat.cast_one]
      field_simp [hq0]
      ring
    exact le_trans (le_of_eq hsub) (Game.sub_le_coe_advantage_of_le le_rfl le_rfl)
  have hmain : Game.advantage g₁ g₂ ≤ 2 / (2 : ℝ≥0) ^ n + Game.advantage gReal gRand +
      1 / (2 : ℝ≥0) ^ n := by
    game_trans [gReal, gRand] using [hrealLoss, le_rfl, hrandLoss]
  refine tsub_le_iff_right.mpr (hideal.trans (hmain.trans_eq ?_))
  rw [add_right_comm, ← add_div]
  norm_num
  rw [add_comm]

/-- **Concrete `0`-query DLEQ-VRF lower bound**: with `q = F.order (d n)`,
`dleqZeroOutputWordDistinguisher F d` distinguishes `dleqVRFRealWordGame` from
`dleqVRFRandomWordGame` over `fun m => PMF.pure (d m)` with advantage at least
`(q - 1) / q ^ 2 - 3 / 2 ^ n` (truncating to `0` in `ℝ≥0` for `n ≤ 3`), independently of
`chalLen`. -/
theorem advantage_dleqZeroOutputWordDistinguisher_ge (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (chalLen : ℕ → ℕ) (n : ℕ) :
    ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n ≤
      Game.advantage
        (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen
          (dleqZeroOutputWordDistinguisher F d) n)
        (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen
          (dleqZeroOutputWordDistinguisher F d) n) :=
  advantage_zeroOutputTest_ge F d chalLen n _ fun c _ => by
    rw [dleqZeroOutputWordDistinguisher_apply, decode_encDLEQVRFChallenge_output,
      Bool.beq_eq_decide_eq]

/-- Any concrete resource predicate `Within` admitting `dleqZeroOutputWordDistinguisher F d` at
`(n, r)` cannot satisfy `Game.IndistinguishableWithin` below `(q - 1) / q ^ 2 - 3 / 2 ^ n`
(where `q = F.order (d n)`; vacuous in `ℝ≥0` for `n ≤ 3`). -/
theorem not_dleqVRFWord_indistinguishableWithin_of_zeroOutput (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (chalLen : ℕ → ℕ) {Resource : Type*}
    {Within : ℕ → Resource → OracleDistinguisher → Prop} {ε : ℕ → Resource → ℝ≥0}
    {n : ℕ} {r : Resource} (hw : Within n r (dleqZeroOutputWordDistinguisher F d))
    (hlt : ε n r <
      ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n) :
    ¬ Game.IndistinguishableWithin
      (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen)
      (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r (dleqZeroOutputWordDistinguisher F d) hw
    (hlt.trans_le (advantage_dleqZeroOutputWordDistinguisher_ge F d chalLen n))

/-- **Asymptotic small-order refutation for word-level DLEQ-VRF**: along any group schedule `d`
whose prime order is frequently at most `M`, a uniform strict oracle-PPT `0`-query distinguisher
refutes `Game.Indistinguishable` against `IsOraclePPT encBool`, independently of `chalLen` and
without requiring `d` to be polynomial-time computable. -/
theorem not_dleqVRFWord_pseudorandom_of_order_le (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (chalLen : ℕ → ℕ) {M : ℕ}
    (hfreq : ∃ᶠ n in Filter.atTop, F.order (d n) ≤ M) :
    ¬ Game.Indistinguishable
      (dleqVRFRealWordGame F (fun m => PMF.pure (d m)) chalLen)
      (dleqVRFRandomWordGame F (fun m => PMF.pure (d m)) chalLen) (IsOraclePPT encBool) := by
  intro hind
  have hpoly : ComputableInPolyTime
      (fun c : DLEQVRFChallenge F => decide (c.output = F.encode c.groupParameters 0))
      (encDLEQVRFChallenge F) encBool :=
    ComputableInPolyTime.decide_eq' (by fun_prop)
      (PrimeOrderGroupFamily.computableInPolyTime_encode_zero (by fun_prop))
  obtain ⟨g, hg_poly, hg_eq⟩ := hpoly.exists_bool_extension
  let A : OracleDistinguisher := fun _ w => pure (g w)
  have hA_ppt : IsOraclePPT encBool A :=
    (hg_poly.comp (.snd encUnary encBits)).isOraclePPTOn
  have hneg := hind A hA_ppt
  obtain ⟨n₀, hn₀⟩ := hfreq.exists
  have hMge2 : 2 ≤ M := le_trans (F.prime_order (d n₀)).two_le hn₀
  let δ : ℝ≥0 := (1 : ℝ≥0) / (4 * (M : ℝ≥0) ^ 2)
  have hδpos : 0 < δ := by positivity
  have hsmall : ∀ᶠ n in Filter.atTop, (3 : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((3 : ℝ) / (δ : ℝ))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hN_le : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hN_lt : (3 : ℝ) / (δ : ℝ) < (2 : ℝ) ^ n := hN.trans (hN_le.trans_lt hn_lt)
    refine (div_le_iff₀ (by positivity)).mpr ?_
    rw [mul_comm]
    exact ((div_lt_iff₀ (NNReal.coe_pos.mpr hδpos)).mp hN_lt).le
  refine not_negligible_of_frequently_ge hδpos.ne'
    ((hfreq.and_eventually hsmall).mono fun n ⟨hle, h3⟩ => ?_) hneg
  have hqpos : (0 : ℝ) < F.order (d n) := Nat.cast_pos.mpr (F.prime_order (d n)).pos
  have hqleM : (F.order (d n) : ℝ) ≤ M := by exact_mod_cast hle
  have hq1 : (1 : ℝ) ≤ ((F.order (d n) - 1 : ℕ) : ℝ) := by
    have : 1 ≤ F.order (d n) - 1 := Nat.le_sub_of_add_le (F.prime_order (d n)).two_le
    exact_mod_cast this
  have hgeHalf : 2 * δ ≤ ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 := by
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_natCast]
    have hMpos : (0 : ℝ) < M := lt_of_lt_of_le hqpos hqleM
    have hq2le : (F.order (d n) : ℝ) ^ 2 ≤ 2 * (M : ℝ) ^ 2 := by nlinarith
    calc 2 * (δ : ℝ) = 1 / (2 * (M : ℝ) ^ 2) := by
          simp only [δ, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat,
            NNReal.coe_pow, NNReal.coe_natCast]
          ring
      _ ≤ 1 / (F.order (d n) : ℝ) ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hqpos) hq2le
      _ ≤ ((F.order (d n) - 1 : ℕ) : ℝ) / (F.order (d n) : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hq1 (by positivity)
  calc δ = 2 * δ - δ := by
        rw [two_mul, add_tsub_cancel_right]
    _ ≤ ((F.order (d n) - 1 : ℕ) : ℝ≥0) / (F.order (d n) : ℝ≥0) ^ 2 - 3 / (2 : ℝ≥0) ^ n :=
        tsub_le_tsub hgeHalf h3
    _ ≤ _ := advantage_zeroOutputTest_ge F d chalLen n A fun c hc => by
      dsimp only [A]
      rw [hg_eq, hc]

private lemma run_dleqVRFVerify_zeroProof (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (pk u γ : F.Carrier d) :
    ProbComp.eval (Prod.fst <$>
      ((dleqVRFVerify F chalLen n d (F.encode d pk) (F.encode d u) (F.encode d γ)
        { commitBase := F.encode d 0, commitInput := F.encode d 0, response := 0 }).runState
        (dleqWordRO (chalLen n))).run []) =
      (BitString.uniformList (chalLen n)).map fun w =>
        decide ((ofBits (List.take (chalLen n) w) : ZMod (F.order d)) • pk = 0 ∧
          (ofBits (List.take (chalLen n) w) : ZMod (F.order d)) • γ = 0) := by
  have hcond (w : List Bool) :
      (decide (0 < F.order d) &&
          decide (F.smul (d, 0, F.encode d (F.generator d)) =
            F.add (d, F.encode d 0, F.smul (d, ofBits (List.take (chalLen n) w), F.encode d pk))) &&
          decide (F.smul (d, 0, F.encode d u) =
            F.add (d, F.encode d 0, F.smul (d, ofBits (List.take (chalLen n) w), F.encode d γ)))) =
        decide ((ofBits (List.take (chalLen n) w) : ZMod (F.order d)) • pk = 0 ∧
          (ofBits (List.take (chalLen n) w) : ZMod (F.order d)) • γ = 0) := by
    rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
    simp only [(F.prime_order d).pos, true_and, F.smul_encode, Nat.cast_zero, zero_smul,
      F.add_encode, zero_add, (F.encode_injective d).eq_iff, @eq_comm _ (0 : F.Carrier d)]
  have hro : ∀ q,
      ProbComp.eval ((dleqWordRO (chalLen n) ((), q)).run []) =
        (BitString.uniformList (chalLen n)).map fun w => (w, [(q, w)]) := fun q => by
    change ProbComp.eval (Cslib.memoize (fun _ => BitString.sampleList (chalLen n)) q []) = _
    simp only [Cslib.memoize_of_none _ _ [] rfl, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure]
    rfl
  simp only [dleqVRFVerify, ProbComp.eval_map, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_map, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_map, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    hro, PMF.map_bind, PMF.bind_map, _root_.PMF.pure_map, Function.comp_def, hcond]
  rfl

/-- **Word-level `dleqVRFVerify` wrong-output soundness-error floor**: starting from the empty
random-oracle cache, the trivial zero proof `(encode d 0, encode d 0, 0)` is accepted for every
`(pk, u, γ)`—including any wrong output `γ ≠ sk • u`—with probability at least
`((2 : ℝ≥0) ^ chalLen n)⁻¹`, demonstrating that `chalLen n` must grow superlogarithmically for
computational wrong-output soundness (contrasting single-challenge pseudorandomness, which holds
even at `chalLen = 0`). -/
theorem inv_two_pow_le_dleqVRFVerify_wrongOutput (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (pk u γ : F.Carrier d) :
    ((2 : ℝ≥0) ^ chalLen n)⁻¹ ≤
      Game.succProbability (ProbComp.eval (Prod.fst <$>
        ((dleqVRFVerify F chalLen n d (F.encode d pk) (F.encode d u) (F.encode d γ)
          { commitBase := F.encode d 0, commitInput := F.encode d 0, response := 0 }).runState
          (dleqWordRO (chalLen n))).run [])) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr ?_
  rw [run_dleqVRFVerify_zeroProof, PMF.map_apply]
  have hz :
      decide ((ofBits (List.take (chalLen n) (List.replicate (chalLen n) false)) :
          ZMod (F.order d)) • pk = 0 ∧
        (ofBits (List.take (chalLen n) (List.replicate (chalLen n) false)) :
          ZMod (F.order d)) • γ = 0) = true := by
    simp [List.take_replicate, ofBits_replicate_false]
  refine le_trans ?_ (le_tsum _ (List.replicate (chalLen n) false))
  simp only [hz, ↓reduceIte, BitString.uniformList_apply, List.length_replicate,
    ENNReal.coe_inv (pow_ne_zero (chalLen n) two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat,
    le_rfl]

/-- **Total collapse of `dleqVRFVerify` at `chalLen n = 0`**: when the challenge length is zero,
the trivial zero proof `(encode d 0, encode d 0, 0)` convinces `dleqVRFVerify` on any
`(pk, u, γ)` with probability `1`. -/
theorem dleqVRFVerify_wrongOutput_chalLen_zero (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ)
    (n : ℕ) (h0 : chalLen n = 0) (d : F.Desc) (pk u γ : F.Carrier d) :
    ProbComp.eval (Prod.fst <$>
      ((dleqVRFVerify F chalLen n d (F.encode d pk) (F.encode d u) (F.encode d γ)
        { commitBase := F.encode d 0, commitInput := F.encode d 0, response := 0 }).runState
        (dleqWordRO (chalLen n))).run []) = PMF.pure true := by
  have hnil : ofBits ([] : List Bool) = 0 := by simpa using ofBits_replicate_false 0
  rw [run_dleqVRFVerify_zeroProof, h0, BitString.uniformList_zero, _root_.PMF.pure_map]
  simp [hnil]

end WordSharpness

/-! ### 3. Fixed-group ROM query bounds and `Qro`-query wrong-output lower bounds -/

section FixedGroupConcrete

/-- `n`-indexed query-bounded concrete `(Qp, Qro)` adaptive multi-theorem NIZK zero-knowledge step
for Chaum–Pedersen DLEQ-VRF proofs in the programmable ROM (`Game.IndistinguishableWithin` under
`WithinNIZKCalls`, computationally unbounded distinguishers with no simulator efficiency claim,
`#5293`), derived directly from `dleqVRF_advantage_fiatShamirNIZKRealGame_simGame_le`. -/
theorem dleqVRF_zk_withinCalls {q : ℕ → ℕ} {G C : ℕ → Type}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
    [∀ n, NeZero (q n)] [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    {ι : ∀ n, C n ↪ ZMod (q n)} {g : ∀ n, G n}
    (hg : ∀ n, Function.Injective fun r : ZMod (q n) => r • g n) :
    Game.IndistinguishableWithin
      (fun (D : ∀ n,
          OracleComp (NIZKDistinguisherSpec (ZMod (q n)) (G n × G n × G n) (G n × G n)
            (C n) (ZMod (q n))) Bool) n =>
        fiatShamirNIZKRealGame (chaumPedersen (ι n) (g n))
          (fun α (u, v, w) => decide (α • g n = v ∧ α • u = w)) (D n))
      (fun D n =>
        fiatShamirNIZKSimGame
          (linearSimulate (fun s => (LinearMap.toSpanSingleton (ZMod (q n)) (G n) (g n)).prod
            (LinearMap.toSpanSingleton (ZMod (q n)) (G n) s.fst)) Prod.snd (ι n))
          (fun α (u, v, w) => decide (α • g n = v ∧ α • u = w)) (D n))
      (WithinNIZKCalls (fun n => ZMod (q n)) (fun n => G n × G n × G n) (fun n => G n × G n)
        C (fun n => ZMod (q n)))
      (fun n r => nizkZKError r.1 r.2 (q n : ℝ≥0)⁻¹) := by
  intro n r D hD
  refine NNReal.coe_le_coe.mp
    ((dleqVRF_advantage_fiatShamirNIZKRealGame_simGame_le (ι := ι n) (hg n) hD).trans_eq ?_)
  simp only [nizkZKError, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv]
  push_cast
  ring

/-- `n`-indexed query-bounded concrete `Qro` single-statement honest-key wrong-output ROM
soundness bound for Chaum–Pedersen DLEQ-VRF (`Game.SuccWithin` under `WithinNIZKPlainQueries`, no
extractor efficiency claim, `#5293`), derived directly from
`dleqVRF_honestKey_wrongOutput_soundness_rom_le`. -/
theorem dleqVRF_honestKey_wrongOutput_soundness_withinQueries {q : ℕ → ℕ} {G C : ℕ → Type}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
    [∀ n, Fact (q n).Prime] [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    {ι : ∀ n, C n ↪ ZMod (q n)} {g : ∀ n, G n}
    (hg : ∀ n, g n ≠ 0) (sk : ∀ n, ZMod (q n)) (u γ : ∀ n, G n)
    (hγ : ∀ n, γ n ≠ sk n • u n) :
    Game.SuccWithin
      (fun (A : ∀ n, NIZKProver (G n × G n × G n) (G n × G n) (C n) (ZMod (q n))) n =>
        fiatShamirNIZKPokGame (chaumPedersen (ι n) (g n)) (A n) (u n, sk n • g n, γ n))
      (WithinNIZKPlainQueries (fun n => G n × G n × G n) (fun n => G n × G n) C
        (fun n => ZMod (q n)) (fun n => (u n, sk n • g n, γ n)))
      (fun n Qro => ((Qro + 1 : ℕ) : ℝ≥0) / (Fintype.card (C n) : ℝ≥0)) := by
  intro n Qro A hQro
  rw [← NNReal.coe_le_coe]
  push_cast
  exact dleqVRF_honestKey_wrongOutput_soundness_rom_le (ι := ι n) (hg n) (sk n) (u n) (γ n)
    (hγ n) (A n) hQro

/-- `n`-indexed query-bounded concrete `(Qp, Qro)` adaptive multi-proof honest-key wrong-output
ROM soundness bound for Chaum–Pedersen DLEQ-VRF (`Game.SuccWithin` under
`WithinNIZKSimProverCalls`, no simulator or extractor efficiency claim, `#5293`), derived directly
from `dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le`. -/
theorem dleqVRF_adaptive_honestKey_wrongOutput_soundness_withinCalls {q : ℕ → ℕ} {G C : ℕ → Type}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
    [∀ n, Fact (q n).Prime] [∀ n, Fintype (C n)] [∀ n, Nonempty (C n)]
    {ι : ∀ n, C n ↪ ZMod (q n)} {g : ∀ n, G n}
    (hg : ∀ n, g n ≠ 0) (sk : ∀ n, ZMod (q n)) :
    Game.SuccWithin
      (fun (A : ∀ n,
          NIZKSimProver (ZMod (q n)) (G n × G n × G n) (G n × G n) (C n) (ZMod (q n))) n =>
        fiatShamirNIZKRealExtGameOn
          (fun (u, v, w) => decide (v = sk n • g n ∧ w ≠ sk n • u))
          (chaumPedersen (ι n) (g n))
          (fun α (u, v, w) => decide (α • g n = v ∧ α • u = w)) (A n))
      (WithinNIZKSimProverCalls (fun n => ZMod (q n)) (fun n => G n × G n × G n)
        (fun n => G n × G n) C (fun n => ZMod (q n)))
      (fun n r => nizkAdaptiveSoundnessError r.1 r.2 (Fintype.card (C n)) (q n : ℝ≥0)⁻¹) := by
  intro n r A hA
  refine NNReal.coe_le_coe.mp
    ((dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le (ι := ι n) (hg n)
      (sk n) hA).trans_eq ?_)
  simp only [nizkAdaptiveSoundnessError, nizkZKError, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_div, NNReal.coe_inv, NNReal.coe_natCast]
  push_cast
  ring

section TrialProver

variable {q : ℕ} {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
  {ι : C ↪ ZMod q} {g : G}

private def dleqWrongOutputTrialCommit {q : ℕ} {G C : Type} [AddCommGroup G] [Module (ZMod q) G]
    (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) (j : ℕ) : G × G :=
  ((j : ZMod q) • g - ι c₀ • pk, (j : ZMod q) • u - ι c₀ • γ)

private def dleqWrongOutputTrialLoop {q : ℕ} {G C : Type} [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq C] (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) :
    ℕ → ℕ → OracleComp (NIZKHashSpec (G × G × G) (G × G) C) ((G × G) × ZMod q)
  | i, 0 => pure (dleqWrongOutputTrialCommit ι g pk u γ c₀ i, (i : ZMod q))
  | i, k + 1 => do
    let t := dleqWrongOutputTrialCommit ι g pk u γ c₀ i
    let c ← OracleComp.query (spec := NIZKHashSpec (G × G × G) (G × G) C) ((u, pk, γ), t)
    if c = c₀ then pure (t, (i : ZMod q))
    else dleqWrongOutputTrialLoop ι g pk u γ c₀ (i + 1) k

/-- Explicit `Qro`-query cheating prover against Chaum–Pedersen DLEQ-VRF proofs: tries up to
`Qro` commitments `((j • g - ι c₀ • pk), (j • u - ι c₀ • γ))` (distinct whenever `q` is prime,
`g ≠ 0`, and `Qro < q`) against the random oracle looking for target challenge `c₀`, and
otherwise outputs the `(Qro + 1)`-th unqueried commitment with response `Qro`. -/
noncomputable def dleqWrongOutputTrialProver {q : ℕ} {G C : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq C] (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) (Qro : ℕ) :
    NIZKProver (G × G × G) (G × G) C (ZMod q) where
  Coins := Unit
  coins := PMF.pure ()
  prove _ _ := dleqWrongOutputTrialLoop ι g pk u γ c₀ 0 Qro

private lemma isQueryBounded_dleqWrongOutputTrialLoop {q : ℕ} {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq C]
    (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) (i k : ℕ) :
    OracleComp.IsQueryBounded (dleqWrongOutputTrialLoop ι g pk u γ c₀ i k) k := by
  induction k generalizing i with
  | zero => exact .pure _ 0
  | succ k ih =>
    refine .liftBind _ _ k fun c => ?_
    split_ifs
    · exact .pure _ k
    · exact ih (i + 1)

/-- `dleqWrongOutputTrialProver ι g pk u γ c₀ Qro` makes at most `Qro` random-oracle calls for
every coin state and input statement. -/
theorem isQueryBounded_dleqWrongOutputTrialProver {q : ℕ} {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq C]
    (ι : C ↪ ZMod q) (g pk u γ : G) (c₀ : C) (Qro : ℕ) (y : G × G × G)
    (s : (dleqWrongOutputTrialProver ι g pk u γ c₀ Qro).Coins) :
    OracleComp.IsQueryBounded
      ((dleqWrongOutputTrialProver ι g pk u γ c₀ Qro).prove y s) Qro :=
  isQueryBounded_dleqWrongOutputTrialLoop ι g pk u γ c₀ 0 Qro

private lemma dleqWrongOutputTrialCommit_inj {q : ℕ} {G C : Type}
    [AddCommGroup G] [Module (ZMod q) G] [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (ι : C ↪ ZMod q) (pk u γ : G) (c₀ : C) {i j : ℕ} (hi : i < q) (hj : j < q)
    (heq : dleqWrongOutputTrialCommit ι g pk u γ c₀ i =
      dleqWrongOutputTrialCommit ι g pk u γ c₀ j) : i = j := by
  have h1 : (i : ZMod q) • g = (j : ZMod q) • g := sub_left_injective (congrArg Prod.fst heq)
  have hz : (i : ZMod q) = (j : ZMod q) := smul_left_injective (ZMod q) hg h1
  have := congrArg ZMod.val hz
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at this

private lemma verify_dleqWrongOutputTrialCommit_target [NeZero q]
    (pk u γ : G) (c₀ : C) (j : ℕ) :
    (chaumPedersen ι g).verify (u, pk, γ)
        (dleqWrongOutputTrialCommit ι g pk u γ c₀ j) c₀ (j : ZMod q) = true := by
  classical
  change (chaumPedersen ι g).Accepts (u, pk, γ)
    (dleqWrongOutputTrialCommit ι g pk u γ c₀ j) c₀ (j : ZMod q)
  simp [chaumPedersen_accepts_iff, dleqWrongOutputTrialCommit]

private lemma verify_dleqWrongOutputTrialCommit_eq [Fact q.Prime] [DecidableEq C]
    (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (hγ : γ ≠ sk • u) (c₀ : C) (j : ℕ) (c : C) :
    (chaumPedersen ι g).verify (u, sk • g, γ)
        (dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) c (j : ZMod q) =
      decide (c = c₀) := by
  by_cases hc : c = c₀
  · subst hc
    simpa only [decide_true] using
      verify_dleqWrongOutputTrialCommit_target (ι := ι) (sk • g) u γ c j
  · simp only [hc, decide_false]
    refine Bool.eq_false_of_ne_true fun hvis => ?_
    obtain ⟨hpk, hα⟩ := chaumPedersen_specialSoundness (ι := ι) (g := g) _ _ _ _ _ _ hc
      hvis (verify_dleqWrongOutputTrialCommit_target (ι := ι) (sk • g) u γ c₀ j)
    exact hγ (hα.symm.trans (congrArg (· • u) (smul_left_injective (ZMod q) hg hpk)))

private lemma fiatShamirNIZKVerify_run_some [NeZero q] [Fintype C] [Nonempty C]
    (y : G × G × G) (t : G × G) (z : ZMod q) (cache : List (((G × G × G) × (G × G)) × C))
    (c : C) (hlook : cache.lookup (y, t) = some c) :
    ((OracleComp.interpret (ROMSignature.oracle C)
      (fiatShamirNIZKVerify (chaumPedersen ι g) y (t, z))).run cache) =
      PMF.pure ((chaumPedersen ι g).verify y t c z, cache) := by
  classical
  simp only [fiatShamirNIZKVerify, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map, ROMSignature.run_oracle_of_lookup_eq_some hlook, PMF.monad_map_eq_map,
    _root_.PMF.pure_map]

private lemma fiatShamirNIZKVerify_run_none [NeZero q] [Fintype C] [Nonempty C]
    (y : G × G × G) (t : G × G) (z : ZMod q) (cache : List (((G × G × G) × (G × G)) × C))
    (hlook : cache.lookup (y, t) = none) :
    ((OracleComp.interpret (ROMSignature.oracle C)
        (fiatShamirNIZKVerify (chaumPedersen ι g) y (t, z))).run cache).map Prod.fst =
      (PMF.uniformOfFintype C).map fun c => (chaumPedersen ι g).verify y t c z := by
  classical
  simp only [fiatShamirNIZKVerify, OracleComp.interpret_map, OracleComp.interpret_query,
    StateT.run_map, ROMSignature.run_oracle_of_lookup_eq_none hlook, PMF.monad_map_eq_map,
    PMF.map_bind, _root_.PMF.pure_map]
  rfl

private lemma sum_ite_ne_inv_mul {C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (c₀ : C) (w : ℝ≥0∞) :
    (∑ c : C, if c = c₀ then (0 : ℝ≥0∞) else (Fintype.card C : ℝ≥0∞)⁻¹ * w) =
      (1 - (Fintype.card C : ℝ≥0∞)⁻¹) * w := by
  have hc0 : (Fintype.card C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsub : ((Fintype.card C - 1 : ℕ) : ℝ≥0∞) = (Fintype.card C : ℝ≥0∞) - 1 := by
    refine ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_
    exact_mod_cast Nat.sub_add_cancel Fintype.card_pos
  have hfilt : Finset.univ.filter (fun c : C => c ≠ c₀) = Finset.univ.erase c₀ := by
    ext c
    simp
  simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    hfilt, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, ← mul_assoc, hsub,
    ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.mpr hc0), one_mul,
    ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _)]

private lemma dleqWrongOutputTrialLoop_false_spec [Fact q.Prime] [Fintype C] [Nonempty C]
    [DecidableEq C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (c₀ : C) :
    ∀ (k i : ℕ) (cache : List (((G × G × G) × (G × G)) × C)),
      i + k < q →
      (∀ j, i ≤ j → j ≤ i + k →
        cache.lookup ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) = none) →
      let p := (do
          let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle C)
            (dleqWrongOutputTrialLoop ι g (sk • g) u γ c₀ i k)).run cache
          let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle C)
            (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, γ) prf)).run cache'
          return acc) false
      p ≤ (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (k + 1) ∧
        (γ ≠ sk • u → p = (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro i cache _ hmiss
    have hbase : (do
        let (prf, cache') ← (OracleComp.interpret (ROMSignature.oracle C)
          (dleqWrongOutputTrialLoop ι g (sk • g) u γ c₀ i 0)).run cache
        let (acc, _) ← (OracleComp.interpret (ROMSignature.oracle C)
          (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, γ) prf)).run cache'
        return acc) false =
      ((PMF.uniformOfFintype C).map fun c => (chaumPedersen ι g).verify
        (u, sk • g, γ) (dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i) c (i : ZMod q))
        false := by
      simp only [dleqWrongOutputTrialLoop, OracleComp.interpret_pure, StateT.run_pure,
        PMF.monad_pure_eq_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
      exact congrArg (fun μ => μ false)
        (fiatShamirNIZKVerify_run_none (ι := ι) (g := g) _ _ _ _
          (hmiss i le_rfl (Nat.le_refl i)))
    rw [zero_add, pow_one, hbase, PMF.map_apply, tsum_fintype]
    refine ⟨(Finset.sum_le_sum fun c _ => ?_).trans_eq
        ((sum_ite_ne_inv_mul c₀ 1).trans (mul_one _)),
      fun hγ => (Finset.sum_congr rfl fun c _ => ?_).trans
        ((sum_ite_ne_inv_mul c₀ 1).trans (mul_one _))⟩
    · by_cases hc : c = c₀
      · simp [hc, verify_dleqWrongOutputTrialCommit_target (ι := ι) (sk • g) u γ c₀ i]
      · simp only [hc, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply]
        split_ifs <;> simp
    · rw [verify_dleqWrongOutputTrialCommit_eq (ι := ι) hg sk u γ hγ c₀ i c]
      by_cases hc : c = c₀ <;> simp [hc, PMF.uniformOfFintype_apply]
  | succ k ih =>
    intro i cache hik hmiss
    simp only [dleqWrongOutputTrialLoop, OracleComp.interpret_bind, OracleComp.interpret_query,
      StateT.run_bind, ROMSignature.run_oracle_of_lookup_eq_none
        (hmiss i le_rfl (Nat.le_add_right i (k + 1))),
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_apply, tsum_fintype]
    let cache' (c : C) : List (((G × G × G) × (G × G)) × C) :=
      (((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i), c) :: cache
    have hmiss' (c : C) : ∀ j, i + 1 ≤ j → j ≤ i + 1 + k →
        (cache' c).lookup
          ((u, sk • g, γ), dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ j) = none := by
      intro j hj1 hj2
      dsimp only [cache']
      rw [List.lookup_cons_eq_ite]
      split_ifs with h
      · exact absurd (dleqWrongOutputTrialCommit_inj hg ι (sk • g) u γ c₀ (by omega) (by omega)
          (congrArg Prod.snd h)) (by omega)
      · exact hmiss j (by omega) (by omega)
    let stepFun (c : C) : ℝ≥0∞ :=
      (((OracleComp.interpret (ROMSignature.oracle C)
        (if c = c₀ then pure (dleqWrongOutputTrialCommit ι g (sk • g) u γ c₀ i, (i : ZMod q))
         else dleqWrongOutputTrialLoop ι g (sk • g) u γ c₀ (i + 1) k)).run (cache' c)).bind
        fun r => ((OracleComp.interpret (ROMSignature.oracle C)
          (fiatShamirNIZKVerify (chaumPedersen ι g) (u, sk • g, γ) r.1)).run r.2).bind
          fun x => PMF.pure x.1) false
    have hzeroAt : stepFun c₀ = 0 := by
      simp only [stepFun, ↓reduceIte, OracleComp.interpret_pure, StateT.run_pure,
        PMF.monad_pure_eq_pure, PMF.pure_bind]
      rw [fiatShamirNIZKVerify_run_some (ι := ι) (g := g) _ _ _ _ c₀ List.lookup_cons_self,
        verify_dleqWrongOutputTrialCommit_target (ι := ι) (sk • g) u γ c₀ i, PMF.pure_bind,
        PMF.pure_apply]
      simp
    have hterm (c : C) (hc : c ≠ c₀) :
        (PMF.uniformOfFintype C) c * stepFun c ≤
          (Fintype.card C : ℝ≥0∞)⁻¹ * (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (k + 1) ∧
        (γ ≠ sk • u → (PMF.uniformOfFintype C) c * stepFun c =
          (Fintype.card C : ℝ≥0∞)⁻¹ * (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (k + 1)) := by
      have hrec := ih (i + 1) (cache' c) (by omega) (hmiss' c)
      simp only [stepFun, hc, ↓reduceIte, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.uniformOfFintype_apply] at hrec ⊢
      refine ⟨?_, fun hγ => by rw [hrec.2 hγ]⟩
      gcongr
      exact hrec.1
    change (∑ c : C, (PMF.uniformOfFintype C) c * stepFun c) ≤ _ ∧
      (γ ≠ sk • u → (∑ c : C, (PMF.uniformOfFintype C) c * stepFun c) = _)
    refine ⟨(Finset.sum_le_sum fun c _ => ?_).trans_eq
        ((sum_ite_ne_inv_mul c₀ _).trans (pow_succ' _ _).symm),
      fun hγ => (Finset.sum_congr rfl fun c _ => ?_).trans
        ((sum_ite_ne_inv_mul c₀ _).trans (pow_succ' _ _).symm)⟩
    · by_cases hc : c = c₀
      · subst hc
        simp only [↓reduceIte, hzeroAt, mul_zero, le_rfl]
      · simp only [hc, ↓reduceIte, (hterm c hc).1]
    · by_cases hc : c = c₀
      · subst hc
        simp only [↓reduceIte, hzeroAt, mul_zero]
      · simp only [hc, ↓reduceIte, (hterm c hc).2 hγ]

private lemma dleqWrongOutputTrialProver_false_spec [Fact q.Prime] [Fintype C] [Nonempty C]
    [DecidableEq C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G) (c₀ : C) {Qro : ℕ} (hQ : Qro < q) :
    let G₀ := fiatShamirNIZKPokGame (chaumPedersen ι g)
      (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ)
    G₀ false ≤ (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (Qro + 1) ∧
      (γ ≠ sk • u → G₀ false = (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (Qro + 1)) ∧
      ((1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1) : ℝ≥0) : ℝ≥0∞) =
        1 - (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (Qro + 1) := by
  have hspec := dleqWrongOutputTrialLoop_false_spec (ι := ι) hg sk u γ c₀ Qro 0 []
    (by simpa only [Nat.zero_add] using hQ) (fun _ _ _ => List.lookup_nil)
  have hcard0 : (Fintype.card C : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, fun hγ => ?_, ?_⟩
  · simpa only [fiatShamirNIZKPokGame, dleqWrongOutputTrialProver, PMF.monad_pure_eq_pure,
      PMF.monad_bind_eq_bind, PMF.pure_bind] using hspec.1
  · simpa only [fiatShamirNIZKPokGame, dleqWrongOutputTrialProver, PMF.monad_pure_eq_pure,
      PMF.monad_bind_eq_bind, PMF.pure_bind] using hspec.2 hγ
  · rw [ENNReal.coe_sub, ENNReal.coe_one, ENNReal.coe_pow, ENNReal.coe_sub, ENNReal.coe_one,
      ENNReal.coe_inv hcard0, ENNReal.coe_natCast]

/-- **Exact `Qro`-query wrong-output success probability for `dleqWrongOutputTrialProver`**: for
any wrong output `γ ≠ sk • u`, generator `g ≠ 0`, target challenge `c₀ : C`, and query count
`Qro < q`, `dleqWrongOutputTrialProver` succeeds in `fiatShamirNIZKPokGame` with exact probability
`1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1)` (matching `(Qro + 1) / |C|` at `Qro = 0`, `= 1` at
`Fintype.card C = 1`, and strictly below `(Qro + 1) / |C|` whenever `Qro ≥ 1` and `|C| ≥ 2`). -/
theorem succProbability_fiatShamirNIZKPokGame_dleqWrongOutputTrialProver_eq [Fact q.Prime]
    [Fintype C] [Nonempty C] [DecidableEq C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G)
    (hγ : γ ≠ sk • u) (c₀ : C) {Qro : ℕ} (hQ : Qro < q) :
    Game.succProbability
        (fiatShamirNIZKPokGame (chaumPedersen ι g)
          (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ)) =
      1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1) := by
  obtain ⟨_, hfalse_eq, hcoe⟩ := dleqWrongOutputTrialProver_false_spec (ι := ι) hg sk u γ c₀ hQ
  have hsum := Cslib.Probability.PMF.apply_true_add_apply_false
    (fiatShamirNIZKPokGame (chaumPedersen ι g)
      (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ))
  have hpowTop : (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (Qro + 1) ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hsum' :
      fiatShamirNIZKPokGame (chaumPedersen ι g)
          (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ) true +
        (1 - (Fintype.card C : ℝ≥0∞)⁻¹) ^ (Qro + 1) = 1 := by
    simpa only [hfalse_eq hγ] using hsum
  have htrue :
      fiatShamirNIZKPokGame (chaumPedersen ι g)
          (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ) true =
        ((1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1) : ℝ≥0) : ℝ≥0∞) :=
    (ENNReal.eq_sub_of_add_eq hpowTop hsum').trans hcoe.symm
  rw [Game.succProbability, htrue, ENNReal.toNNReal_coe]

/-- Concrete `Game.SuccWithin` refutation for single-statement honest-key soundness whenever
`Within` admits `dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro` at `(n, r)` with `Qro < q`
and `ε n r < 1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1)` (holding for any `(sk, u, γ)`,
including wrong outputs `γ ≠ sk • u`). -/
theorem not_dleqVRF_honestKey_wrongOutput_succWithin_of_lt [Fact q.Prime] [Fintype C]
    [Nonempty C] [DecidableEq C] (hg : g ≠ 0) (sk : ZMod q) (u γ : G)
    (c₀ : C) {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → NIZKProver (G × G × G) (G × G) C (ZMod q)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n Qro : ℕ} {r : Resource} (hQ : Qro < q)
    (hw : Within n r fun _ => dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro)
    (hlt : ε n r < 1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1)) :
    ¬ Game.SuccWithin
        (fun (A : ℕ → NIZKProver (G × G × G) (G × G) C (ZMod q)) m =>
          fiatShamirNIZKPokGame (chaumPedersen ι g) (A m) (u, sk • g, γ))
        Within ε := by
  obtain ⟨hfalse, _, hcoe⟩ := dleqWrongOutputTrialProver_false_spec (ι := ι) hg sk u γ c₀ hQ
  have hsum := Cslib.Probability.PMF.apply_true_add_apply_false
    (fiatShamirNIZKPokGame (chaumPedersen ι g)
      (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ))
  have htrue :
      ((1 - (1 - (Fintype.card C : ℝ≥0)⁻¹) ^ (Qro + 1) : ℝ≥0) : ℝ≥0∞) ≤
        fiatShamirNIZKPokGame (chaumPedersen ι g)
          (dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) (u, sk • g, γ) true := by
    rw [hcoe, ← ENNReal.add_le_add_iff_right
        (ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)),
      tsub_add_cancel_of_le (pow_le_one₀ zero_le tsub_le_self)]
    calc (1 : ℝ≥0∞) = _ := hsum.symm
      _ ≤ _ := by gcongr
  exact Game.SuccWithin.not_of_lt n r
    (fun _ => dleqWrongOutputTrialProver ι g (sk • g) u γ c₀ Qro) hw
    (hlt.trans_le (Game.le_succProbability_iff_le_apply_true.mpr htrue))

end TrialProver

end FixedGroupConcrete

end Cslib.Crypto.Protocols.DLEQVRF
