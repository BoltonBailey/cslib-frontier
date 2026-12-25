/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Asymptotic EUF-CMA and SUF-CMA security of native BLS signatures from co-CDH

This module proves [BonehShoup2023], Section 15.5.1, Theorem 15.1 (pp. 627-629) for the native
word-level BLS signature scheme `DecodablePairingGroupFamily.blsNativeROMScheme` against uniform
oracle-PPT word forgers under the co-Computational Diffie-Hellman assumption
`PrimeOrderGroupFamily.CoCDH`, in both the parameter-aware setup-averaged model passing
`(1^n, d, pk)` (`DecodablePairingGroupFamily.BLSSetupEUFCMA` and
`DecodablePairingGroupFamily.BLSSetupSUFCMA`) and the `pk`-only `ROMSignature.EUFCMA` /
`ROMSignature.SUFCMA` interface:

* `DecodablePairingGroupFamily.succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh`:
  pointwise saved-coin Coron co-CDH bound parameterized by separate signing-query and hash-query
  schedules `(Qs, Qro)` with multiplicative loss `5.44 * (Qs n + 1) = 2 * 2.72 * (Qs n + 1)`.
* `Cslib.Crypto.DecodablePairingGroupFamily.exists_blsSetupEufCmaGame_le_coCdh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.blsSetupEufCma`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.blsSetupSufCma`:
  existential saved-coin Coron co-CDH bound and asymptotic parameter-aware EUF-CMA and SUF-CMA
  security over arbitrary setup distributions `setup : ℕ → PMF P.G₀.Desc` with polynomially
  bounded supported `encDesc` lengths.
* `Cslib.Crypto.DecodablePairingGroupFamily.exists_wordEufCmaGame_blsNativeROMScheme_le_coCdh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme`:
  `pk`-only deterministic-schedule counterparts for `ROMSignature.EUFCMA` and
  `ROMSignature.SUFCMA`.

## Main definitions

* `Cslib.Crypto.DecodablePairingGroupFamily.BLSBankSample`,
  `Cslib.Crypto.DecodablePairingGroupFamily.BLSBankEntry`,
  `Cslib.Crypto.DecodablePairingGroupFamily.BLSBankState`,
  `Cslib.Crypto.DecodablePairingGroupFamily.BLSBankCaller`: encoded state and caller records for
  word-level Coron simulation.
* `Cslib.Crypto.DecodablePairingGroupFamily.blsBankedCoCDHAdversary`: uniform strict-PPT banked
  Coron co-CDH reduction parameterized by `(Qs, Qro)` and `withDesc`.
* `Cslib.Crypto.DecodablePairingGroupFamily.blsSetupEufCmaGame`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsSetupSufCmaGame`,
  `Cslib.Crypto.DecodablePairingGroupFamily.BLSSetupEUFCMA`,
  `Cslib.Crypto.DecodablePairingGroupFamily.BLSSetupSUFCMA`,
  `Cslib.Crypto.DecodablePairingGroupFamily.blsZeroSigParamForger`: parameter-aware setup-averaged
  ROM EUF-CMA and SUF-CMA games, security predicates, and `0`-query zero-signature witness forger.

## Main results

* `Cslib.Crypto.DecodablePairingGroupFamily.isPPT_blsBankedCoCDHAdversary`: uniform strict-PPT
  certificate for `blsBankedCoCDHAdversary`.
* `DecodablePairingGroupFamily.succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh`:
  concrete saved-coin Coron co-CDH bound with signing-query multiplicative factor
  `5.44 * (Qs n + 1)`.
* `Cslib.Crypto.DecodablePairingGroupFamily.blsSetupSufCmaGame_eq_blsSetupEufCmaGame`,
  `DecodablePairingGroupFamily.inv_order_le_succProbability_blsSetupEufCmaGame_zeroSig`,
  `DecodablePairingGroupFamily.inv_order_le_succProbability_blsSetupSufCmaGame_zeroSig`:
  parameter-aware `SUF-CMA = EUF-CMA` equality and `(order d)⁻¹` `0`-query guessing floor.
* `Cslib.Crypto.DecodablePairingGroupFamily.exists_blsSetupEufCmaGame_le_coCdh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.blsSetupEufCma`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.blsSetupSufCma`: parameter-aware setup-averaged Coron
  bound and asymptotic EUF-CMA/SUF-CMA security.
* `Cslib.Crypto.DecodablePairingGroupFamily.exists_wordEufCmaGame_blsNativeROMScheme_le_coCdh`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`,
  `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme`: `pk`-only deterministic
  `ROMSignature.EUFCMA` and `ROMSignature.SUFCMA` bounds.

## Proof structure

1. Given any uniform oracle-PPT word forger (`IsOraclePPT` on `(1^n, pk)` or `IsOraclePPTOn`
   `P.G₀.encDiscreteLogInput` on `(1^n, d, pk)`), `exists_eufCmaGame_savedCoinForger` (resp.
   `IsOraclePPTOn.exists_savedCoins`) compiles it once into a saved-coin replay forger with full
   step and coin-tape clock `budget n = savedCoinBudget c e keyC keyD n` using
   `exists_length_encode_le` and the caller's polynomial length bound on supported group
   descriptions.
2. Replacing `schnorrSigKeyGen` with the ideal key law costs at most `1 / 2 ^ n`
   (`closeTo_schnorrSigKeyGen`), and decoding signature queries and candidate forgeries
   (`blsDecodedForger`) reduces the native word game to `eufCmaGame (P.blsTypedROMScheme d)`.
3. For any saved-coin call bound `CallBounded (Qs n) (Qro n)`, applying
   `succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw` with the dyadic biased coin
   `sampleDyadicCoin (Qs n) 1` (probability `1 / dyadicSize (Qs n) ≤ 1 / (Qs n + 1)` and
   `dyadicSize (Qs n) ≤ 2 * (Qs n + 1)`) and sampled exponent distribution
   `(ProbComp.eval (P.G₀.sampleExp n d)).map Nat.cast` (`closeTo_uniform_sampleExp`, incurring
   additive loss at most `(Qs n + Qro n + 1) / 2 ^ n` inside `2.72 * dyadicSize (Qs n)`) yields
   multiplicative loss `5.44 * (Qs n + 1) = 2 * 2.72 * (Qs n + 1)` against `blsBankedReduction`.
4. The exact `PMF` law equality `coCdhGame_blsBankedCoCDHAdversary_eq` equates this
   `blsBankedReduction` experiment with `P.G₀.coCdhGame` on the uniform strict-PPT co-CDH adversary
   `blsBankedCoCDHAdversary` (`isPPT_blsBankedCoCDHAdversary`), and affine averaging across
   `d ← setup n` (`Game.coe_advantage_bind_le_affine_tsum`) lifts the bound to arbitrary
   polynomially bounded setup distributions.

## Deviations from [BonehShoup2023]

* **Group parameters in the adversary's input and setup laws:**
  `blsSetupEufCmaGame` and `blsSetupSufCmaGame` (`CoCDH.blsSetupEufCma`, `CoCDH.blsSetupSufCma`)
  draw `d ← setup n` from any setup law whose supported `P.G₀.encDesc d` lengths are polynomially
  bounded and pass `(1^n, d, pk)` (encoded via `P.G₀.encDiscreteLogInput`) to the uniform forger,
  matching [BonehShoup2023], Theorem 15.1 whenever `setup` is efficiently samplable. By contrast,
  `P.blsNativeROMScheme n (description n)` omits `description n` from `pk`, so in the `pk`-only
  `ROMSignature.EUFCMA` and `ROMSignature.SUFCMA` theorems (`CoCDH.eufCma_blsNativeROMScheme`,
  `CoCDH.sufCma_blsNativeROMScheme`) over deterministic `fun n => PMF.pure (description n)`, the
  uniform `IsOraclePPT` forger receives only `(1^n, pk)`; those `pk`-only conclusions coincide
  with public-parameter EUF-CMA/SUF-CMA only when `description` is polynomial-time computable from
  `1^n` (or recoverable from `pk` and oracle replies).
* **Dyadic coin factor `5.44 * (Qs n + 1)` vs. saved-coin step clock `budget n`:**
  `blsBankedCoCDHAdversary` uses the dyadic coin `sampleDyadicCoin (Qs n) 1` of bias
  `1 / dyadicSize (Qs n) ∈ [1 / (2 * (Qs n + 1)), 1 / (Qs n + 1)]` with bank size
  `K = Qs n + Qro n + 1`. In `succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh`,
  this yields concrete multiplicative loss `5.44 * (Qs n + 1)` (within an exact factor of `2` of
  Theorem 15.1 eq. (15.9)'s `2.72 * (Q_s + 1)`) whenever the saved-coin forger satisfies
  `CallBounded (Qs n) (Qro n)`, plus finite-precision `sampleExp` / `schnorrSigKeyGen` slack
  `((Qs n + Qro n + 1) / 2 ^ n)` and `1 / 2 ^ n`. When compiling an arbitrary uniform oracle-PPT
  word forger without a separate signing-query bound
  (`exists_wordEufCmaGame_blsNativeROMScheme_le_coCdh` and `exists_blsSetupEufCmaGame_le_coCdh`),
  both `Qs n` and `Qro n` default via `callBounded_savedCoinForger` to the full step and coin-tape
  clock `budget n = savedCoinBudget c e keyC keyD n` rather than the program's signing-query count
  (forfeiting `Q_s`-only tightness on hash-heavy programs, which holds at the typed distribution
  level in `PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le` and for separately
  signing-bounded saved-coin machines in
  `succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh`).
-/

public section

namespace Cslib.Crypto

open Probability Protocols Protocols.ROMSignature
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

namespace DecodablePairingGroupFamily

/-! ### Shared word-level structures for Coron's banked reduction -/

/-- A single banked `(c, ρ)` sample encoded as a coin bit and scalar natural number. -/
structure BLSBankSample where
  /-- Coron biased coin (`true` embeds the challenge `v₀`, `false` embeds `ρ • g₀`). -/
  coin : Bool
  /-- Sampled exponent reduced modulo the group order. -/
  exponent : ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BLSBankSample`. -/
enc_structure encBLSBankSample : BLSBankSample where
  coin : encBool,
  exponent : encNat

/-- Cached random-oracle table entry pairing a query word with its banked Coron sample. -/
structure BLSBankEntry where
  /-- Queried message word. -/
  query : List Bool
  /-- Banked Coron coin bit for `query`. -/
  coin : Bool
  /-- Banked Coron exponent for `query`. -/
  exponent : ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BLSBankEntry`. -/
enc_structure encBLSBankEntry : BLSBankEntry where
  query : encBits,
  coin : encBool,
  exponent : encNat

/-- State threaded through word-level Coron execution: query cache, signing-abort flag, and the
unconsumed tail of the presampled coin-and-exponent bank. -/
structure BLSBankState where
  /-- Memoized query table. -/
  table : List BLSBankEntry
  /-- Whether a signing query encountered a `coin = true` entry. -/
  aborted : Bool
  /-- Remaining presampled `(coin, exponent)` bank. -/
  remaining : List BLSBankSample

/-- Canonical framed encoding of `BLSBankState`. -/
enc_structure encBLSBankState : BLSBankState where
  table : (encList encBLSBankEntry),
  aborted : encBool,
  remaining : (encList encBLSBankSample)

/-- Complete input passed into `runState` during word-level Coron simulation. -/
structure BLSBankCaller (P : PairingGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description. -/
  groupParameters : P.G₀.Desc
  /-- Encoded `u₀ = α • g₀ ∈ G₀`. -/
  leftZeroWord : List Bool
  /-- Encoded `u₁ = α • g₁ ∈ G₁` (`P.G₁.encode d u₁` when `withDesc = false`, or
  `encProd P.G₀.encDesc encBits (d, P.G₁.encode d u₁)` when `withDesc = true`). -/
  leftOneWord : List Bool
  /-- Encoded `v₀ = β • g₀ ∈ G₀`. -/
  rightZeroWord : List Bool
  /-- Forger's presampled coin tape. -/
  forgerCoins : List Bool
  /-- Presampled Coron bank of `(coin, exponent)` pairs. -/
  bank : List BLSBankSample

/-- Canonical framed encoding of `BLSBankCaller`. -/
enc_structure encBLSBankCaller (P : PairingGroupFamily) : BLSBankCaller P where
  secParam : encUnary,
  groupParameters : (P.G₀.encDesc),
  leftZeroWord : encBits,
  leftOneWord : encBits,
  rightZeroWord : encBits,
  forgerCoins : encBits,
  bank : (encList encBLSBankSample)

/-! ### Word-level Coron step and finish programs -/

private def coronSampleWord (P : PairingGroupFamily) (d : P.G₀.Desc) (v₀Word : List Bool)
    (s : BLSBankSample) : List Bool :=
  let masked := P.G₀.smul (d, s.exponent, P.G₀.encode d (P.G₀.generator d))
  if s.coin then P.G₀.add (d, v₀Word, masked) else masked

/-- Look up the first cached `BLSBankEntry` for query word `q`. -/
@[expose] def blsBankLookupEntry (table : List BLSBankEntry) (q : List Bool) :
    Option BLSBankEntry :=
  table.find? (fun e => q == e.query)

private def blsBankReplyWord (P : PairingGroupFamily) (d : P.G₀.Desc)
    (leftZeroWord rightZeroWord : List Bool) (isHash : Bool) (sample : BLSBankSample) :
    List Bool :=
  if isHash then coronSampleWord P d rightZeroWord sample
  else if sample.coin then P.G₀.encode d 0
  else P.G₀.smul (d, sample.exponent, leftZeroWord)

/-- One word-level step of Coron's banked signing/hash oracle. -/
def blsBankWordStep (P : PairingGroupFamily) (caller : BLSBankCaller P)
    (request : Bool × List Bool) (st : BLSBankState) : List Bool × BLSBankState :=
  let found := blsBankLookupEntry st.table request.2
  let sample : BLSBankSample :=
    (found.map fun e => ⟨e.coin, e.exponent⟩).getD (st.remaining.headD ⟨false, 0⟩)
  let table' :=
    if found.isSome then st.table else ⟨request.2, sample.coin, sample.exponent⟩ :: st.table
  let aborted' := st.aborted || (!request.1 && sample.coin)
  let reply := blsBankReplyWord P caller.groupParameters caller.leftZeroWord caller.rightZeroWord
    request.1 sample
  (reply, ⟨table', aborted', st.remaining.tail⟩)

private def blsBankWordFinish (P : DecodablePairingGroupFamily)
    (caller : BLSBankCaller P.toPairingGroupFamily)
    (msig : List Bool × List Bool) (st : BLSBankState) : List Bool :=
  let d := caller.groupParameters
  if st.aborted then P.G₀.encode d 0
  else
    let sample : BLSBankSample :=
      ((blsBankLookupEntry st.table msig.1).map fun e => ⟨e.coin, e.exponent⟩).getD
        (st.remaining.headD ⟨false, 0⟩)
    if sample.coin then
      let q := P.G₀.order d
      let sigWord := if P.isElem₀ (d, msig.2) then msig.2 else P.G₀.encode d 0
      P.G₀.add (d, sigWord, P.G₀.smul (d, q - sample.exponent % q, caller.leftZeroWord))
    else P.G₀.encode d 0

/-! ### Explicit strict-PPT banked co-CDH reduction -/

/-- Run a guarded saved-coin native machine `machine` against `blsBankWordStep`, returning the raw
output word and final banked state. -/
@[expose] noncomputable def blsBankReplayRaw (P : PairingGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (caller : BLSBankCaller P) : ProbComp (List Bool × BLSBankState) :=
  let replayProg : FunctionOracleComp Bool (List Bool) :=
    savedRawWordReplay machine (fun op word => ProbOracleComp.query (op, word))
      c e keyC keyD (caller.secParam, caller.leftOneWord, caller.forgerCoins)
  (replayProg.runState (fun req st => pure (blsBankWordStep P caller req st))).run
    ⟨[], false, caller.bank⟩

private noncomputable def blsBankReplay (P : PairingGroupFamily) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (caller : BLSBankCaller P) : ProbComp ((List Bool × List Bool) × BLSBankState) :=
  let replayProg : FunctionOracleComp Bool (List Bool × List Bool) :=
    savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
      c e keyC keyD (caller.secParam, caller.leftOneWord, caller.forgerCoins)
  (replayProg.runState (fun req st => pure (blsBankWordStep P caller req st))).run
    ⟨[], false, caller.bank⟩

/-- Explicit Coron banked co-CDH reduction (`[BonehShoup2023]`, Section 15.5.1, Attack Game 15.1,
p. 628, and Theorem 15.1, p. 629) built
from the compiled saved-coin native machine `machine`, polynomial parameters `(c, e, keyC, keyD)`,
signing-query and hash-query bound schedules `(Qs, Qro)` (defaulting to `savedCoinBudget c e keyC
keyD`), and flag `withDesc` selecting whether the forger receives `(d, pk)` encoded via
`encProd P.G₀.encDesc encBits` (`true`) or `pk` alone (`false`): samples the forger's coin tape
`s` of length `budget = savedCoinBudget c e keyC keyD n`, `K = Qs n + Qro n + 1` dyadic biased
coins via `sampleDyadicCoin (Qs n) 1` and approximate random exponents via `P.G₀.sampleExp n d`,
runs the replay machine once against the word-level Coron oracle, and outputs
`(msig.2 - rhostar • u₀)` when `cstar = true` and no signing query aborted. -/
noncomputable def blsBankedCoCDHAdversary (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ)
    (Qs Qro : ℕ → ℕ := savedCoinBudget c e keyC keyD)
    (withDesc : Bool := false) : P.G₀.CoCDHAdversary P.G₁ :=
  fun n d u₀ u₁ v₀ => do
    let budget := savedCoinBudget c e keyC keyD n
    let K := Qs n + Qro n + 1
    let s ← BitString.sampleList budget
    let cs ← OracleComp.replicate K (ProbComp.sampleDyadicCoin (Qs n) 1)
    let rhos ← OracleComp.replicate K (P.G₀.sampleExp n d)
    let bank := (cs.zip rhos).map fun p => ⟨p.1, p.2⟩
    let pkWord :=
      if withDesc then encProd P.G₀.encDesc encBits (d, P.G₁.encode d u₁) else P.G₁.encode d u₁
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d u₀, pkWord, P.G₀.encode d v₀, s, bank⟩
    let res ← blsBankReplay P.toPairingGroupFamily machine c e keyC keyD caller
    let outWord := blsBankWordFinish P caller res.1 res.2
    return (P.decode₀ d outWord).getD 0

/-! ### Polynomial-time certificates for `blsBankedCoCDHAdversary` -/

@[local fun_prop]
private theorem computableInPolyTime_blsBankReplyWord (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × List Bool × List Bool × Bool × BLSBankSample =>
        blsBankReplyWord P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd P.G₀.encDesc (encProd encBits (encProd encBits (encProd encBool encBLSBankSample))))
      encBits := by
  realize_ppt [blsBankReplyWord, coronSampleWord]

private theorem computableInPolyTime_blsBankWordStep (P : PairingGroupFamily) :
    ComputableInPolyTime
      (fun p : BLSBankCaller P × (Bool × List Bool) × BLSBankState =>
        blsBankWordStep P p.1 p.2.1 p.2.2)
      (encHandlerCall (encBLSBankCaller P) (encFinEnum Bool) encBLSBankState)
      (encProd encBits encBLSBankState) := by
  have _ : ComputableInPolyTime
      (fun p : BLSBankCaller P × (Bool × List Bool) × BLSBankState => p.2.1.1)
      (encHandlerCall (encBLSBankCaller P) (encFinEnum Bool) encBLSBankState) encBool :=
    (ComputableInPolyTime.of_finite (encIn := encFinEnum Bool) (encOut := encBool) id).comp
      (by realize_ppt [encHandlerCall])
  realize_ppt [encHandlerCall, blsBankWordStep, blsBankLookupEntry]

private theorem computableInPolyTime_blsBankWordFinish (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : BLSBankCaller P.toPairingGroupFamily × (List Bool × List Bool) × BLSBankState =>
        blsBankWordFinish P p.1 p.2.1 p.2.2)
      (encProd (encBLSBankCaller P.toPairingGroupFamily)
        (encProd (encProd encBits encBits) encBLSBankState))
      encBits := by
  realize_ppt [blsBankWordFinish, blsBankLookupEntry]

/-- The encoded length of `remaining.headD ⟨false, 0⟩` is bounded by the encoded list length plus
the default sample length. -/
theorem length_encBLSBankSample_headD_le (remaining : List BLSBankSample) :
    (encBLSBankSample (remaining.headD ⟨false, 0⟩)).length ≤
      (encList encBLSBankSample remaining).length + (encBLSBankSample ⟨false, 0⟩).length := by
  cases remaining with
  | nil => exact Nat.le_add_left _ _
  | cons _ _ =>
    exact (length_le_encList_of_mem encBLSBankSample List.mem_cons_self).trans
      (Nat.le_add_right _ _)

/-- Running a guarded saved-coin native machine against `blsBankWordStep` is uniform strict PPT. -/
theorem isPPTOn_blsBankReplayRaw (P : PairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encBLSBankCaller P) (encProd encBits encBLSBankState)
      (blsBankReplayRaw P machine c e keyC keyD) := by
  unfold blsBankReplayRaw
  obtain ⟨cR, dR, hlenR⟩ := (computableInPolyTime_blsBankReplyWord P).polyBounded_length.exists_le
  let bankMax (caller : BLSBankCaller P) : ℕ :=
    (encList encBLSBankSample caller.bank).length + (encBLSBankSample ⟨false, 0⟩).length
  let argLen (caller : BLSBankCaller P) : ℕ :=
    2 * (P.G₀.encDesc caller.groupParameters).length + 2 * caller.leftZeroWord.length +
      2 * caller.rightZeroWord.length + bankMax caller + 64
  let resources (caller : BLSBankCaller P) (req : List Bool) : ℕ :=
    max (cR * (argLen caller + 1) ^ dR) (8 * req.length + 4 * bankMax caller + 64)
  let invariant (caller : BLSBankCaller P) (st : BLSBankState) : Prop :=
    (∀ entry ∈ st.table, (encBLSBankSample ⟨entry.coin, entry.exponent⟩).length ≤ bankMax caller) ∧
      (encList encBLSBankSample st.remaining).length ≤
        (encList encBLSBankSample caller.bank).length
  refine IsOraclePPTOn.isPPTOn_runState (isOraclePPTOn_savedRawWordReplay machine c e keyC keyD)
    (prepare := fun c : BLSBankCaller P => (c.secParam, c.leftOneWord, c.forgerCoins))
    (by realize_ppt [encReplayInput]) (computableInPolyTime_blsBankWordStep P).isPPTOn
    (by realize_ppt) invariant (fun _ => ⟨fun _ h => (by cases h), le_rfl⟩)
    (resources := resources) (by realize_ppt [resources, argLen, bankMax]) ?_
  intro caller request state hinv result hres
  obtain rfl : result = blsBankWordStep P caller request state := by
    simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hres
  dsimp only [blsBankWordStep]
  set found := blsBankLookupEntry state.table request.2
  set sample := (found.map fun e => BLSBankSample.mk e.coin e.exponent).getD
    (state.remaining.headD ⟨false, 0⟩)
  have hbool (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
  have hsampleLen : (encBLSBankSample sample).length ≤ bankMax caller := by
    cases hf : found with
    | some entry => simpa [sample, hf] using hinv.1 entry (List.mem_of_find?_eq_some hf)
    | none =>
      simpa only [sample, hf, Option.map_none, Option.getD_none] using
        (length_encBLSBankSample_headD_le state.remaining).trans (Nat.add_le_add_right hinv.2 _)
  have hreply : (blsBankReplyWord P caller.groupParameters caller.leftZeroWord
      caller.rightZeroWord request.1 sample).length ≤ resources caller request.2 := by
    have _ := hbool request.1
    refine (hlenR (caller.groupParameters, caller.leftZeroWord, caller.rightZeroWord,
      request.1, sample)).trans ((Nat.mul_le_mul_left cR (Nat.pow_le_pow_left ?_ dR)).trans
      (le_max_left _ _))
    enc_len [argLen]
  have htail := length_encList_sublist encBLSBankSample state.remaining.tail_sublist
  have _ : (encBool (state.aborted || (!request.1 && sample.coin))).length =
      (encBool state.aborted).length := (hbool _).trans (hbool _).symm
  cases hf : found with
  | some entry =>
    simp only [Option.isSome_some, ↓reduceIte]
    exact ⟨⟨hinv.1, htail.trans hinv.2⟩, hreply,
      (by enc_len [encBLSBankState_apply] : _ ≤ (encBLSBankState state).length).trans
        (Nat.le_add_right _ _)⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨fun entry he => (List.mem_cons.mp he).elim (fun h => h ▸ hsampleLen) (hinv.1 entry),
        htail.trans hinv.2⟩, hreply,
      (by enc_len [encBLSBankSample_apply, encBLSBankEntry_apply, encBLSBankEntryFields,
          encBLSBankState_apply] at hsampleLen ⊢ :
        _ ≤ (encBLSBankState state).length + (8 * request.2.length + 4 * bankMax caller + 64)).trans
        (Nat.add_le_add_left (le_max_right _ _) _)⟩

private theorem isPPTOn_blsBankReplay (P : PairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encBLSBankCaller P) (encProd (encProd encBits encBits) encBLSBankState)
      (blsBankReplay P machine c e keyC keyD) := by
  have hraw := (isPPTOn_blsBankReplayRaw P machine c e keyC keyD).map
    (f := fun r : List Bool × BLSBankState => ((Decoder.bits.pair Decoder.bits).decode r.1, r.2))
    (by realize_ppt)
  refine hraw.congr fun caller => ?_
  simp only [blsBankReplay, blsBankReplayRaw, savedWordReplay, ProbOracleComp.runState,
    OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map]

attribute [local fun_prop] PrimeOrderGroupFamily.encCoCDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftZero_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftOne_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_rightZero_polyTime

/-- **The explicit banked co-CDH reduction is uniform strict PPT** (`[BonehShoup2023]`, Section
15.5.1, Attack Game 15.1, p. 628, and Theorem 15.1, p. 629) whenever `Qs` and `Qro` are unary
polynomial-time computable. -/
theorem isPPT_blsBankedCoCDHAdversary (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (Qs Qro : ℕ → ℕ := savedCoinBudget c e keyC keyD)
    (withDesc : Bool := false)
    (hQs : ComputableInPolyTime Qs encUnary encUnary := by realize_ppt [savedCoinBudget])
    (hQro : ComputableInPolyTime Qro encUnary encUnary := by realize_ppt [savedCoinBudget]) :
    (blsBankedCoCDHAdversary P machine c e keyC keyD Qs Qro withDesc).IsPPT := by
  have _ := isPPTOn_blsBankReplay P.toPairingGroupFamily machine c e keyC keyD
  have _ := computableInPolyTime_blsBankWordFinish P
  have _ : ComputableInPolyTime (fun x : P.G₀.CoCDHInput P.G₁ => Qs x.secParam)
      (P.G₀.encCoCDHInput P.G₁) encUnary := by fun_prop
  have _ : ComputableInPolyTime (fun x : P.G₀.CoCDHInput P.G₁ => Qro x.secParam)
      (P.G₀.encCoCDHInput P.G₁) encUnary := by fun_prop
  refine (by realize_ppt : IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBits fun x => do
    let budget := savedCoinBudget c e keyC keyD x.secParam
    let K := Qs x.secParam + Qro x.secParam + 1
    let s ← BitString.sampleList budget
    let cs ← OracleComp.replicate K (ProbComp.sampleDyadicCoin (Qs x.secParam) 1)
    let rhos ← OracleComp.replicate K (P.G₀.sampleExp x.secParam x.groupParameters)
    let pkWord :=
      if withDesc then
        encProd P.G₀.encDesc encBits
          (x.groupParameters, P.G₁.encode x.groupParameters x.leftOne)
      else P.G₁.encode x.groupParameters x.leftOne
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨x.secParam, x.groupParameters, P.G₀.encode x.groupParameters x.leftZero, pkWord,
        P.G₀.encode x.groupParameters x.rightZero, s, (cs.zip rhos).map fun p => ⟨p.1, p.2⟩⟩
    let res ← blsBankReplay P.toPairingGroupFamily machine c e keyC keyD caller
    let outWord := blsBankWordFinish P caller res.1 res.2
    return if P.isElem₀ (x.groupParameters, outWord) then outWord
      else P.G₀.encode x.groupParameters 0).congr fun x => ?_
  dsimp only [blsBankedCoCDHAdversary]
  simp only [pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun s _ =>
    PMF.bind_congr_on_support _ _ _ fun cs _ =>
      PMF.bind_congr_on_support _ _ _ fun rhos _ =>
        PMF.bind_congr_on_support _ _ _ fun res _ =>
          congrArg PMF.pure
            (P.toDecodableG₀.encode_decode_getD x.groupParameters _
              (0 : P.G₀.Carrier x.groupParameters)).symm

/-! ### Bridging native word forgers to typed BLS and banked co-CDH -/

/-- Route a word-signing/typed-hash forger program to a typed-signing/typed-hash program by
encoding typed signing replies into `G₀` words. -/
@[expose] def blsEncodeSignRoute (P : PairingGroupFamily) (d : P.G₀.Desc) :
    (q : List Bool ⊕ List Bool) →
      OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
        (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q) :=
  OracleComp.sumHandler
    (fun msg => P.G₀.encode d <$> OracleComp.query (Sum.inl msg))
    (fun q => OracleComp.query (Sum.inr q))

/-- `blsEncodeSignRoute` preserves both signing-query and hash-query cost bounds. -/
theorem callBounded_blsEncodeSignRoute {α : Type} (P : PairingGroupFamily) (d : P.G₀.Desc)
    {prog : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) α}
    {Qs Qro : ℕ}
    (hs : prog.IsCostBounded signingCost Qs) (hh : prog.IsCostBounded hashCost Qro) :
    (OracleComp.interpret (blsEncodeSignRoute P d) prog).IsCostBounded signingCost Qs ∧
      (OracleComp.interpret (blsEncodeSignRoute P d) prog).IsCostBounded hashCost Qro := by
  have hroute (cost : List Bool ⊕ List Bool → ℕ) (q : List Bool ⊕ List Bool) :
      OracleComp.IsCostBounded cost (blsEncodeSignRoute P d q) (cost q) := by
    cases q
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
    · exact .query _
  exact ⟨.interpret (hroute _) hs, .interpret (hroute _) hh⟩

/-- Running a word-signing/typed-hash program against `blsNativeROMScheme` under `encScalar d α`
equals routing signing replies via `blsEncodeSignRoute` and running against `blsTypedROMScheme`. -/
theorem interpret_handler_blsNative_eq_typed {α : Type} (P : DecodablePairingGroupFamily)
    (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (αs : ZMod (P.G₀.order d))
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) α)
    (state : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    (OracleComp.interpret
        (handler (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d αs)) prog).run state =
      (OracleComp.interpret (handler (P.toPairingGroupFamily.blsTypedROMScheme d) αs)
        (OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d) prog)).run state := by
  have hsk : (Turing.MultiTapeTM.ofBits (P.G₁.toFamily.encScalar d αs) : ZMod (P.G₀.order d)) =
      αs :=
    (congrArg Nat.cast (Turing.MultiTapeTM.Decoder.nat.decode_enc αs.val)).trans
      (ZMod.natCast_zmod_val αs)
  induction prog using OracleComp.induction generalizing state with
  | pure a => rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    cases q <;>
      simp only [interp_norm, blsEncodeSignRoute, OracleComp.sumHandler, handler,
        blsNativeROMScheme, PairingGroupFamily.blsTypedROMScheme, PMF.bind_const, pmf_norm] <;>
      dsimp only [StateT.run] <;>
      simp only [pmf_norm] <;>
      refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    · simpa only [StateT.run, blsNativeROMScheme, PairingGroupFamily.blsTypedROMScheme,
        blsEncodeSignRoute, hsk, P.G₀.smul_encode] using
        ih (P.G₀.encode d (αs • r.1)) (r.2, _ :: state.2)
    · simpa only [StateT.run, blsNativeROMScheme, PairingGroupFamily.blsTypedROMScheme,
        blsEncodeSignRoute] using ih r.1 (r.2, state.2)

/-- Any group-description schedule with polynomially bounded encoding lengths induces a uniform
polynomial upper bound on encoded `G₁` public-key lengths. -/
theorem exists_keyLenBound_G₁ (P : PairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    ∃ keyC keyD : ℕ, ∀ n (u : P.G₁.Carrier (description n)),
      (P.G₁.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨c₂, k₂, hlen₂⟩ := polynomiallyBounded_iff_le.mp hdescription
  obtain ⟨keyC, keyD, hkeyBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁ by fun_prop)
  exact ⟨keyC, keyD, fun n u =>
    (hlen₁ (description n) u).trans
      ((Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.succ_le_succ (hlen₂ n)) k₁)).trans
        (hkeyBound n))⟩

/-- Any group-description schedule with polynomially bounded encoding lengths induces a uniform
polynomial upper bound on encoded `(d, pk)` words `encProd P.G₀.encDesc encBits (d, pk)`. -/
theorem exists_descKeyLenBound_G₁ (P : PairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    ∃ keyC keyD : ℕ, ∀ n (u : P.G₁.Carrier (description n)),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyC * (n + 1) ^ keyD := by
  obtain ⟨c₁, d₁, hpk⟩ := exists_keyLenBound_G₁ P description hdescription
  obtain ⟨c₀, d₀, hdesc⟩ := polynomiallyBounded_iff_le.mp hdescription
  obtain ⟨keyC, keyD, hbound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => 2 * (c₀ * (n + 1) ^ d₀) + 2 + c₁ * (n + 1) ^ d₁ by fun_prop)
  exact ⟨keyC, keyD, fun n u => by
    have _ := hdesc n
    have _ := hpk n u
    exact (by enc_len : _ ≤ 2 * (c₀ * (n + 1) ^ d₀) + 2 + c₁ * (n + 1) ^ d₁).trans (hbound n)⟩

/-- Route a word-level ROM forger through `encProd P.G₀.encDesc encBits (d, pk)` when
`withDesc = true`, or pass `pk` unchanged when `withDesc = false`. -/
@[expose] def blsWithDescForger (P : PairingGroupFamily) (d : P.G₀.Desc) (withDesc : Bool)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) :
    Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) where
  Coins := A.Coins
  coins := A.coins
  forge pk s := A.forge (if withDesc then encProd P.G₀.encDesc encBits (d, pk) else pk) s

/-- When `withDesc = false`, `blsWithDescForger` is the identity on `A`. -/
@[simp] theorem blsWithDescForger_false (P : PairingGroupFamily) (d : P.G₀.Desc)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) :
    blsWithDescForger P d false A = A := by
  cases A
  rfl

private def blsDecodedForger (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) :
    Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool) (P.G₀.Carrier d) where
  Coins := A.Coins
  coins := A.coins
  forge u s :=
    Prod.map id (fun sigWord => (P.decode₀ d sigWord).getD 0) <$>
      OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
        (A.forge (P.G₁.encode d u) s)

private theorem callBounded_blsDecodedForger (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (blsDecodedForger P d A).CallBounded Qs Qro := fun u s => by
  have ⟨hs, hh⟩ := callBounded_blsEncodeSignRoute P.toPairingGroupFamily d
    (hA (P.G₁.encode d u) s).1 (hA (P.G₁.encode d u) s).2
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr hs,
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hh⟩

private theorem succProbability_eufCmaGame_blsNativeROMScheme_le
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d)) :
    (Game.succProbability (eufCmaGame (P.blsNativeROMScheme n d) A) : ℝ) ≤
      (Game.succProbability (eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d)
        (blsDecodedForger P d A)) : ℝ) + (1 : ℝ) / 2 ^ n := by
  let idealScheme : Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)
      (P.G₀.Carrier d) :=
    { P.blsNativeROMScheme n d with keyGen := P.G₁.toFamily.schnorrIdealKeyGen d }
  have hcloseGame :
      CloseTo (eufCmaGame (P.blsNativeROMScheme n d) A) (eufCmaGame idealScheme A)
        ((1 : ℝ≥0) / 2 ^ n : ℝ≥0) :=
    (P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).symm.bind_left _
  have hadv := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hcloseGame))
  have hideal_le :
      Game.succProbability (eufCmaGame idealScheme A) ≤
        Game.succProbability (eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d)
          (blsDecodedForger P d A)) := by
    apply Game.succProbability_mono
    unfold eufCmaGame
    rw [show idealScheme.keyGen = P.G₁.toFamily.schnorrIdealKeyGen d from rfl]
    dsimp only [PrimeOrderGroupFamily.schnorrIdealKeyGen,
      PairingGroupFamily.blsTypedROMScheme, blsDecodedForger,
      PrimeOrderGroupFamily.Companion.toFamily]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_map]
    refine PMF.bind_apply_mono_on_support _ _ fun α _ =>
      PMF.bind_apply_mono_on_support _ _ fun s _ => ?_
    rw [show handler idealScheme = handler (P.blsNativeROMScheme n d) from rfl,
      interpret_handler_blsNative_eq_typed]
    simp only [OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.bind_map]
    refine PMF.bind_apply_mono_on_support _ _ fun forged _ => ?_
    dsimp only [idealScheme, blsNativeROMScheme, PairingGroupFamily.blsTypedROMScheme]
    simp only [OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map,
      PMF.monad_map_eq_map, PMF.bind_map, Function.comp_def, Prod.map, id_eq]
    refine PMF.bind_apply_mono_on_support _ _ fun r _ => ?_
    simp only [PMF.monad_pure_eq_pure, PMF.pure_apply]
    split_ifs with hwin1 hwin2
    · exact le_rfl
    · exfalso
      simp only [eq_comm (a := true), Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not, decide_eq_true_eq] at hwin1
      obtain ⟨⟨helem, hpair⟩, hfresh⟩ := hwin1
      obtain ⟨σ', hdec, hσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem helem
      let σ : P.G₀.Carrier d := σ'
      change P.G₀.encode d σ = _ at hσ
      change P.decode₀ d forged.1.2 = some σ at hdec
      rw [← hσ, P.pairEncoded_encode, P.pairEncoded_encode,
        (P.GT.encode_injective d).eq_iff] at hpair
      exact hwin2 (by simp [List.contains_eq_mem, hdec, hpair, hfresh])
    · exact zero_le
    · exact zero_le
  refine hadv.trans ?_
  push_cast
  exact add_le_add (mod_cast hideal_le) le_rfl

/-- Word-level banked table lookup matches typed table lookup modulo `q`. -/
theorem blsBankLookupEntry_map_eq (q : ℕ) (key : List Bool)
    (tabW : List BLSBankEntry) (tabT : List (List Bool × ((Bool × ZMod q) × ℕ)))
    (htab : tabW.map (fun e => (e.query, (e.coin, (e.exponent : ZMod q)))) =
      tabT.map (Prod.map id Prod.fst)) :
    ((blsBankLookupEntry tabW key).map fun e => (e.coin, (e.exponent : ZMod q))) =
      (tabT.lookup key).map Prod.fst := by
  induction tabW generalizing tabT with
  | nil => cases tabT <;> simp_all [blsBankLookupEntry]
  | cons hdW tlW ihW =>
    cases tabT with
    | nil => cases htab
    | cons hdT tlT =>
      simp only [List.map_cons, Prod.map, id_eq, List.cons.injEq, Prod.mk.injEq] at htab
      obtain ⟨⟨hqhd, hvalhd⟩, htl⟩ := htab
      dsimp only [blsBankLookupEntry]
      rw [List.find?_cons, List.lookup_cons_eq_ite, ← hqhd]
      by_cases heq : key = hdW.query
      · simp [heq, hvalhd]
      · simpa [blsBankLookupEntry, heq, beq_false_of_ne heq] using ihW tlT htl

/-- Selecting the next Coron sample from a word-level banked state matches the typed banked state
modulo `q`. -/
theorem blsBankSelectSample_eq (q : ℕ) (key : List Bool)
    (samples : List BLSBankSample) (stW : BLSBankState)
    (tabT : List (List Bool × ((Bool × ZMod q) × ℕ))) (count : ℕ)
    (hrem : stW.remaining = samples.drop count)
    (htab : stW.table.map (fun e => (e.query, (e.coin, (e.exponent : ZMod q)))) =
      tabT.map (Prod.map id Prod.fst)) :
    let sW : BLSBankSample :=
      ((blsBankLookupEntry stW.table key).map fun e => ⟨e.coin, e.exponent⟩).getD
        (stW.remaining.headD ⟨false, 0⟩)
    (sW.coin, (sW.exponent : ZMod q)) =
      ((tabT.lookup key).map Prod.fst).getD
        ((samples.map fun s => (s.coin, (s.exponent : ZMod q))).getD count (false, 0)) := by
  have hlook := blsBankLookupEntry_map_eq q key stW.table tabT htab
  have hdef : (fun s : BLSBankSample => (s.coin, (s.exponent : ZMod q)))
      (stW.remaining.headD ⟨false, 0⟩) =
      (samples.map fun s => (s.coin, (s.exponent : ZMod q))).getD count (false, 0) := by
    rw [hrem, List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop,
      List.getElem?_map]
    cases samples[count]? <;> simp
  cases hfW : blsBankLookupEntry stW.table key <;> cases hfT : tabT.lookup key <;>
    simp_all

private theorem blsBankedReductionStep_wordQuery_eq
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (u₀ v₀ : P.G₀.Carrier d) (op : Bool) (word : List Bool)
    (samples : List BLSBankSample) (sW : BLSBankSample)
    (tabT : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)))
    (aborted : Bool) (count : ℕ)
    (hsel : (sW.coin, (sW.exponent : ZMod (P.G₀.order d))) =
      ((tabT.lookup word).map Prod.fst).getD
        ((samples.map fun s => (s.coin, (s.exponent : ZMod (P.G₀.order d)))).getD
          count (false, 0))) :
    let samplesT := samples.map fun s => (s.coin, (s.exponent : ZMod (P.G₀.order d)))
    let sT := ((tabT.lookup word).map Prod.fst).getD (samplesT.getD count (false, 0))
    (OracleComp.interpret (P.toPairingGroupFamily.blsBankedReductionStep d u₀ v₀ samplesT)
      (OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
        (wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ op word))).run
      (tabT, aborted, count) =
      (blsBankReplyWord P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₀.encode d v₀) op sW,
        (if (tabT.lookup word).isSome then tabT else (word, (sT, count)) :: tabT,
          aborted || (!op && sW.coin), count + 1)) := by
  intro samplesT sT
  have hc : sW.coin = sT.1 := congrArg Prod.fst hsel
  have hre : (sW.exponent : ZMod (P.G₀.order d)) = sT.2 := congrArg Prod.snd hsel
  cases op <;>
    simp only [wordQuery, blsEncodeSignRoute, OracleComp.sumHandler, interp_norm,
      blsBankReplyWord, coronSampleWord, StateT.run_map, hc] <;>
    dsimp only [StateT.run, Functor.map, Id.run, PairingGroupFamily.blsBankedReductionStep]
  · cases hfl : tabT.lookup word with
    | some entry =>
      simp only [Option.isSome_some, ↓reduceIte, Bool.not_false, Bool.true_and,
        show entry.1 = sT from by simp [sT, hfl]]
      cases sT.1 <;> simp [P.G₀.smul_encode, hre]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.true_and, show samplesT.getD count (false, 0) = sT from by simp [sT, hfl]]
      cases sT.1 <;> simp [P.G₀.smul_encode, hre]
  · cases hfl : tabT.lookup word with
    | some entry =>
      simp only [Option.isSome_some, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.or_false,
        show entry.1 = sT from by simp [sT, hfl], PairingGroupFamily.coronSampleElem]
      cases sT.1 <;> simp [P.G₀.smul_encode, P.G₀.add_encode, hre]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
        Bool.false_and, Bool.or_false,
        show samplesT.getD count (false, 0) = sT from by simp [sT, hfl],
        PairingGroupFamily.coronSampleElem]
      cases sT.1 <;> simp [P.G₀.smul_encode, P.G₀.add_encode, hre]

/-- Exact deterministic simulation between `blsBankWordStep` and
`PairingGroupFamily.blsBankedReductionStep` for any caller `leftOneWord` word `pkWord` (such as
`P.G₁.encode d u₁` or `encProd P.G₀.encDesc encBits (d, P.G₁.encode d u₁)`) and any raw
function-oracle program `prog`. -/
theorem blsWordBankStep_eq_blsBankedReductionStep_word {α : Type}
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (pkWord : List Bool) (v₀ : P.G₀.Carrier d)
    (forgerCoins : List Bool) (n : ℕ)
    (samples : List BLSBankSample)
    (prog : OracleComp RawWordSpec α)
    (tabW : List BLSBankEntry) (tabT : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)))
    (aborted : Bool) (count : ℕ)
    (htab : tabW.map (fun e => (e.query, (e.coin, (e.exponent : ZMod (P.G₀.order d))))) =
      tabT.map (Prod.map id Prod.fst)) :
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d u₀, pkWord, P.G₀.encode d v₀, forgerCoins, samples⟩
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    let samplesT : List (Bool × ZMod (P.G₀.order d)) :=
      samples.map fun s => (s.coin, (s.exponent : ZMod (P.G₀.order d)))
    ∃ wVal wState tTab tAborted tCount,
      (OracleComp.interpret (m := StateT BLSBankState Id)
        (blsBankWordStep P.toPairingGroupFamily caller) prog).run
        ⟨tabW, aborted, samples.drop count⟩ = (wVal, wState) ∧
      (OracleComp.interpret
        (P.toPairingGroupFamily.blsBankedReductionStep d u₀ v₀ samplesT)
        (OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
          (OracleComp.interpret (fun request => wordQuery digestEnc request.1 request.2)
            prog))).run (tabT, aborted, count) = (wVal, (tTab, tAborted, tCount)) ∧
      wState.aborted = tAborted ∧
      wState.remaining = samples.drop tCount ∧
      wState.table.map (fun e => (e.query, (e.coin, (e.exponent : ZMod (P.G₀.order d))))) =
        tTab.map (Prod.map id Prod.fst) := by
  induction prog using OracleComp.induction generalizing tabW tabT aborted count with
  | pure a =>
    exact ⟨a, ⟨tabW, aborted, samples.drop count⟩, tabT, aborted, count, rfl, rfl, rfl, rfl, htab⟩
  | query_bind q cont ih =>
    rcases q with ⟨op, word⟩
    let stW : BLSBankState := ⟨tabW, aborted, samples.drop count⟩
    let sW : BLSBankSample :=
      ((blsBankLookupEntry tabW word).map fun e => ⟨e.coin, e.exponent⟩).getD
        (stW.remaining.headD ⟨false, 0⟩)
    have hisSome : (blsBankLookupEntry tabW word).isSome = (tabT.lookup word).isSome := by
      simpa only [Option.isSome_map] using
        congrArg Option.isSome (blsBankLookupEntry_map_eq (P.G₀.order d) word tabW tabT htab)
    have hsel := blsBankSelectSample_eq (P.G₀.order d) word samples stW tabT count rfl htab
    have hstepT := P.blsBankedReductionStep_wordQuery_eq d u₀ v₀ op word samples sW
      tabT aborted count hsel
    dsimp only at hstepT ⊢
    rw [PFunctor.FreeM.bind_eq_bind]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    rw [hstepT]
    dsimp only [StateT.run, Functor.map, Id.run, blsBankWordStep, stW, sW]
    rw [List.tail_drop]
    have hid : ∀ {β γ : Type} (x : β) (f : β → Id γ), Bind.bind (m := Id) x f = f x :=
      fun _ _ => rfl
    rw [hid, hid]
    refine ih _ _ _ _ (count + 1) ?_
    rw [hisSome]
    split_ifs
    · exact htab
    · simp only [List.map_cons, Prod.map, id_eq, htab]
      exact congrArg (fun x => (word, x) :: _) hsel

/-- Exact deterministic simulation between `blsBankWordStep` and
`PairingGroupFamily.blsBankedReductionStep` for any raw function-oracle program `prog`. -/
theorem blsWordBankStep_eq_blsBankedReductionStep {α : Type}
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (forgerCoins : List Bool) (n : ℕ)
    (samples : List BLSBankSample)
    (prog : OracleComp RawWordSpec α)
    (tabW : List BLSBankEntry) (tabT : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ)))
    (aborted : Bool) (count : ℕ)
    (htab : tabW.map (fun e => (e.query, (e.coin, (e.exponent : ZMod (P.G₀.order d))))) =
      tabT.map (Prod.map id Prod.fst)) :
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d u₀, P.G₁.encode d u₁, P.G₀.encode d v₀, forgerCoins, samples⟩
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    let samplesT : List (Bool × ZMod (P.G₀.order d)) :=
      samples.map fun s => (s.coin, (s.exponent : ZMod (P.G₀.order d)))
    ∃ wVal wState tTab tAborted tCount,
      (OracleComp.interpret (m := StateT BLSBankState Id)
        (blsBankWordStep P.toPairingGroupFamily caller) prog).run
        ⟨tabW, aborted, samples.drop count⟩ = (wVal, wState) ∧
      (OracleComp.interpret
        (P.toPairingGroupFamily.blsBankedReductionStep d u₀ v₀ samplesT)
        (OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
          (OracleComp.interpret (fun request => wordQuery digestEnc request.1 request.2)
            prog))).run (tabT, aborted, count) = (wVal, (tTab, tAborted, tCount)) ∧
      wState.aborted = tAborted ∧
      wState.remaining = samples.drop tCount ∧
      wState.table.map (fun e => (e.query, (e.coin, (e.exponent : ZMod (P.G₀.order d))))) =
        tTab.map (Prod.map id Prod.fst) :=
  P.blsWordBankStep_eq_blsBankedReductionStep_word d u₀ (P.G₁.encode d u₁) v₀ forgerCoins n
    samples prog tabW tabT aborted count htab

private theorem blsWordBankFinish_eq
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (pkWord : List Bool) (v₀ : P.G₀.Carrier d)
    (forgerCoins : List Bool) (n : ℕ)
    (samples : List BLSBankSample)
    (msig : List Bool × List Bool) (stW : BLSBankState)
    (tabT : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ))) (abortedT : Bool) (countT : ℕ)
    (hab : stW.aborted = abortedT)
    (hrem : stW.remaining = samples.drop countT)
    (htab : stW.table.map (fun e => (e.query, (e.coin, (e.exponent : ZMod (P.G₀.order d))))) =
      tabT.map (Prod.map id Prod.fst)) :
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d u₀, pkWord, P.G₀.encode d v₀, forgerCoins, samples⟩
    let samplesT : List (Bool × ZMod (P.G₀.order d)) :=
      samples.map fun s => (s.coin, (s.exponent : ZMod (P.G₀.order d)))
    (P.decode₀ d (blsBankWordFinish P caller msig stW)).getD 0 =
      P.toPairingGroupFamily.blsBankedReductionFinish d u₀ samplesT
        (msig.1, (P.decode₀ d msig.2).getD 0) (tabT, abortedT, countT) := by
  intro caller samplesT
  cases abortedT with
  | true =>
    simp [blsBankWordFinish, PairingGroupFamily.blsBankedReductionFinish, caller, hab,
      P.decode₀_encode]
  | false =>
    let sW : BLSBankSample :=
      ((blsBankLookupEntry stW.table msig.1).map fun e => ⟨e.coin, e.exponent⟩).getD
        (stW.remaining.headD ⟨false, 0⟩)
    let sT := ((tabT.lookup msig.1).map Prod.fst).getD (samplesT.getD countT (false, 0))
    have hfinT :
        P.toPairingGroupFamily.blsBankedReductionFinish d u₀ samplesT
          (msig.1, (P.decode₀ d msig.2).getD 0) (tabT, false, countT) =
          if sT.1 then (P.decode₀ d msig.2).getD 0 - sT.2 • u₀ else 0 := by
      unfold PairingGroupFamily.blsBankedReductionFinish
      cases hfl : tabT.lookup msig.1 <;> simp [sT, hfl]
    have hsel := blsBankSelectSample_eq (P.G₀.order d) msig.1 samples stW tabT countT hrem htab
    have hc : sW.coin = sT.1 := congrArg Prod.fst hsel
    have hre : (sW.exponent : ZMod (P.G₀.order d)) = sT.2 := congrArg Prod.snd hsel
    rw [hfinT]
    simp only [blsBankWordFinish, caller, hab, Bool.false_eq_true, ↓reduceIte]
    change (P.decode₀ d (if sW.coin then _ else _)).getD 0 = _
    rw [hc]
    cases sT.1
    · simp [P.decode₀_encode]
    · simp only [↓reduceIte]
      have hsigW : (if P.isElem₀ (d, msig.2) then msig.2 else P.G₀.encode d 0) =
          P.G₀.encode d ((P.decode₀ d msig.2).getD (0 : P.G₀.Carrier d)) :=
        (P.toDecodableG₀.encode_decode_getD d msig.2 (0 : P.G₀.Carrier d)).symm
      rw [hsigW, P.G₀.smul_encode, ZMod.natCast_sub_mod_eq_neg, hre, neg_smul, P.G₀.add_encode,
        ← sub_eq_add_neg, P.decode₀_encode]
      rfl

private theorem coCdhExperiment_blsBanked_det
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD K n : ℕ) (withDesc : Bool)
    (α β : ZMod (P.G₀.order d)) (s : List Bool)
    (cs : Fin K → Bool) (rhosN : Fin K → ℕ) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    let A := blsDecodedForger P d
      (blsWithDescForger P.toPairingGroupFamily d withDesc
        (savedCoinForger machine digestEnc c e keyC keyD n))
    let samplesW := List.ofFn fun i : Fin K => (⟨cs i, rhosN i⟩ : BLSBankSample)
    let samplesT := List.ofFn fun i : Fin K => (cs i, (rhosN i : ZMod (P.G₀.order d)))
    let pkWord :=
      if withDesc then encProd P.G₀.encDesc encBits (d, P.G₁.encode d (α • P.G₁.generator d))
      else P.G₁.encode d (α • P.G₁.generator d)
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • P.G₀.generator d), pkWord,
        P.G₀.encode d (β • P.G₀.generator d), s, samplesW⟩
    let prog :=
      savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, pkWord, s)
    let wRun := (OracleComp.interpret (m := StateT BLSBankState Id)
      (blsBankWordStep P.toPairingGroupFamily caller) prog).run ⟨[], false, samplesW⟩
    let tRun := (OracleComp.interpret
      (P.toPairingGroupFamily.blsBankedReductionStep d (α • P.G₀.generator d)
        (β • P.G₀.generator d) samplesT)
      (A.forge (α • P.G₁.generator d) s)).run ([], false, 0)
    (P.decode₀ d (blsBankWordFinish P caller wRun.1 wRun.2)).getD 0 =
      P.toPairingGroupFamily.blsBankedReductionFinish d (α • P.G₀.generator d) samplesT
        tRun.1 tRun.2 := by
  intro digestEnc A samplesW samplesT pkWord caller prog wRun tRun
  have hsamplesT :
      samplesW.map (fun s : BLSBankSample => (s.coin, (s.exponent : ZMod (P.G₀.order d)))) =
        samplesT := by
    simp only [samplesW, samplesT, List.map_ofFn, Function.comp_def]
  have hstep := P.blsWordBankStep_eq_blsBankedReductionStep_word d (α • P.G₀.generator d)
    pkWord (β • P.G₀.generator d) s n samplesW prog [] [] false 0 rfl
  simp only [List.drop_zero, hsamplesT] at hstep
  obtain ⟨wVal, wState, tTab, tAborted, tCount, hw, htRaw, h2, h3, h4⟩ := hstep
  have ht : tRun = (Prod.map id (fun sigWord => (P.decode₀ d sigWord).getD 0) wVal,
      (tTab, tAborted, tCount)) := by
    have hforge : A.forge (α • P.G₁.generator d) s =
        Prod.map id (fun sigWord => (P.decode₀ d sigWord).getD 0) <$>
          OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
            (savedWordReplay machine (wordQuery digestEnc) c e keyC keyD (n, pkWord, s)) := by
      cases withDesc <;> rfl
    dsimp only [tRun]
    rw [hforge, savedWordReplay_eq_interpret, OracleComp.interpret_map, StateT.run_map]
    dsimp only [Functor.map, Id.run]
    exact congrArg (Prod.map (Prod.map id fun sigWord => (P.decode₀ d sigWord).getD 0) id) htRaw
  have hw' : wRun = (wVal, wState) := hw
  rw [hw', ht]
  simpa only [hsamplesT, Prod.map, id_eq] using
    P.blsWordBankFinish_eq d (α • P.G₀.generator d) pkWord
      (β • P.G₀.generator d) s n samplesW wVal wState tTab tAborted tCount h2 h3 h4

/-- Exact `PMF` law equality linking `coCdhExperiment` of the certified word-level adversary
`blsBankedCoCDHAdversary` to `PairingGroupFamily.blsBankedReduction` on the decoded saved-coin
forger with sampled exponent distribution `P.G₀.sampleExp n d`. -/
private theorem coCdhExperiment_blsBankedCoCDHAdversary_eq
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (Qs Qro : ℕ → ℕ) (withDesc : Bool) (n : ℕ) :
    ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      (blsBankedCoCDHAdversary P machine c e keyC keyD Qs Qro withDesc n d)) =
    (do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let z ← P.toPairingGroupFamily.blsBankedReduction d
        (blsDecodedForger P d (blsWithDescForger P.toPairingGroupFamily d withDesc
          (savedCoinForger machine ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ c e keyC keyD n)))
        (Qs n + Qro n + 1)
        (ProbComp.eval (ProbComp.sampleDyadicCoin (Qs n) 1))
        (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
      return decide (z = (α * β) • P.G₀.generator d)) := by
  let K := Qs n + Qro n + 1
  dsimp only [coCdhExperiment, blsBankedCoCDHAdversary, blsBankReplay,
    PairingGroupFamily.blsBankedReduction, blsDecodedForger, blsWithDescForger, savedCoinForger]
  simp only [pmf_norm, ProbComp.eval_uniform, BitString.eval_sampleList,
    ProbComp.eval_replicate_iid, PMF.iid_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    PMF.bind_congr_on_support _ _ _ fun β _ =>
      PMF.bind_congr_on_support _ _ _ fun s _ =>
        PMF.bind_congr_on_support _ _ _ fun cs _ =>
          PMF.bind_congr_on_support _ _ _ fun rhosN _ => ?_
  have hzip :
      ((List.ofFn cs).zip (List.ofFn rhosN)).map (fun p => (⟨p.1, p.2⟩ : BLSBankSample)) =
        List.ofFn fun i : Fin K => (⟨cs i, rhosN i⟩ : BLSBankSample) :=
    List.ext_getElem
      (by simp only [List.length_map, List.length_zip, List.length_ofFn, min_self, K])
      fun i _ _ => by simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  rw [hzip, ProbOracleComp.runState, interpret_sumHandler_savedWordReplay,
    ← OracleComp.map_run_interpret (m := Id) (n := ProbComp)
      (IsMonadHom.mk' (fun _ => rfl) (fun _ _ => (pure_bind _ _).symm)),
    ProbComp.eval_pure, PMF.pure_bind]
  have hdet := P.coCdhExperiment_blsBanked_det d machine c e keyC keyD K n withDesc α β s cs rhosN
  dsimp only [blsDecodedForger, blsWithDescForger, savedCoinForger] at hdet
  exact congrArg (fun z => PMF.pure (decide (z = (α * β) • P.G₀.generator d))) hdet

/-- Setup-lifted exact `PMF` law equality connecting `P.G₀.coCdhGame` on `blsBankedCoCDHAdversary`
to `PairingGroupFamily.blsBankedReduction` with `sampleExp`. -/
private theorem coCdhGame_blsBankedCoCDHAdversary_eq
    (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (Qs Qro : ℕ → ℕ) (withDesc : Bool) (n : ℕ) :
    P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
        (blsBankedCoCDHAdversary P machine c e keyC keyD Qs Qro withDesc) n =
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order (description n)))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order (description n)))
        let z ← P.toPairingGroupFamily.blsBankedReduction (description n)
          (blsDecodedForger P (description n)
            (blsWithDescForger P.toPairingGroupFamily (description n) withDesc
              (savedCoinForger machine
                ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
                c e keyC keyD n)))
          (Qs n + Qro n + 1)
          (ProbComp.eval (ProbComp.sampleDyadicCoin (Qs n) 1))
          (α • P.G₀.generator (description n)) (α • P.G₁.generator (description n))
          (β • P.G₀.generator (description n))
          ((ProbComp.eval (P.G₀.sampleExp n (description n))).map
            (Nat.cast : ℕ → ZMod (P.G₀.order (description n))))
        return decide (z = (α * β) • P.G₀.generator (description n))) := by
  dsimp only [PrimeOrderGroupFamily.coCdhGame, Game.withSetup]
  rw [PMF.pure_bind]
  exact P.coCdhExperiment_blsBankedCoCDHAdversary_eq (description n) machine c e keyC keyD
    Qs Qro withDesc n

/-- Concrete saved-coin Coron co-CDH bound for `P.blsNativeROMScheme n (description n)` in terms
of the certified word-level adversary `P.blsBankedCoCDHAdversary`, parameterized by separate
signing-query and hash-query bound schedules `(Qs, Qro)` and `withDesc` (`true` when the saved-coin
forger expects `(d, pk)` encoded via `encProd P.G₀.encDesc encBits`, `false` for `pk` alone),
achieving multiplicative loss `5.44 * (Qs n + 1) = 2 * 2.72 * (Qs n + 1)`. -/
theorem succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh
    (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ)
    (Qs Qro : ℕ → ℕ := savedCoinBudget c e keyC keyD)
    (withDesc : Bool := false)
    (hcall : (savedCoinForger machine
      ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
      c e keyC keyD n).CallBounded (Qs n) (Qro n) := by
        exact ROMSignature.callBounded_savedCoinForger machine _ c e keyC keyD n) :
    let d := description n
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    let K := Qs n + Qro n + 1
    let adv := P.blsBankedCoCDHAdversary machine c e keyC keyD Qs Qro withDesc
    (Game.succProbability (eufCmaGame (P.blsNativeROMScheme n d)
      (blsWithDescForger P.toPairingGroupFamily d withDesc
        (savedCoinForger machine digestEnc c e keyC keyD n))) : ℝ) ≤
      5.44 * ((Qs n + 1 : ℕ) : ℝ) *
        ((Game.succProbability
          (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
          (K : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  intro d digestEnc K adv
  let Aword := blsWithDescForger P.toPairingGroupFamily d withDesc
    (savedCoinForger machine digestEnc c e keyC keyD n)
  let A := blsDecodedForger P d Aword
  let coin := ProbComp.eval (ProbComp.sampleDyadicCoin (Qs n) 1)
  have hcoin : (coin true).toReal = (dyadicSize (Qs n) : ℝ)⁻¹ := by
    simp [coin, ProbComp.eval_sampleDyadicCoin_true_toReal,
      Nat.min_eq_right (dyadicSize_pos (Qs n)), one_div]
  have hcallWord : Aword.CallBounded (Qs n) (Qro n) := by
    cases withDesc <;> exact fun pk s => hcall _ s
  have hcoron := P.toPairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw
    d A (P.callBounded_blsDecodedForger d hcallWord)
    coin hcoin (by exact_mod_cast lt_dyadicSize (Qs n))
    ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
    (P.G₀.closeTo_uniform_sampleExp n d)
  rw [← P.coCdhGame_blsBankedCoCDHAdversary_eq description machine c e keyC keyD Qs Qro
    withDesc n] at hcoron
  have hK_eq : ((Qs n + Qro n + 1 : ℕ) : ℝ) = (K : ℝ) := rfl
  rw [hK_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
    mul_one_div] at hcoron
  have hdy : (dyadicSize (Qs n) : ℝ) ≤ 2 * ((Qs n + 1 : ℕ) : ℝ) := by
    exact_mod_cast dyadicSize_le (Qs n)
  have h544 : 2.72 * (dyadicSize (Qs n) : ℝ) ≤ 5.44 * ((Qs n + 1 : ℕ) : ℝ) := by
    linarith
  calc (Game.succProbability (eufCmaGame (P.blsNativeROMScheme n d) Aword) : ℝ)
      ≤ (Game.succProbability (eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d) A) : ℝ) +
          1 / 2 ^ n := P.succProbability_eufCmaGame_blsNativeROMScheme_le n d Aword
    _ ≤ 2.72 * (dyadicSize (Qs n) : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            (K : ℝ) / 2 ^ n) + 1 / 2 ^ n := add_le_add hcoron le_rfl
    _ ≤ 5.44 * ((Qs n + 1 : ℕ) : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            (K : ℝ) / 2 ^ n) + 1 / 2 ^ n := by gcongr

/-! ### Parameter-aware setup-averaged ROM EUF-CMA and SUF-CMA games and security -/

/-- Parameter-aware random-oracle EUF-CMA game for native BLS signatures under setup law `setup`
([BonehShoup2023], Section 15.5.1, Theorem 15.1, pp. 627-629): draws group parameters
`d ← setup n`, runs `wordEufCmaGame` of `P.blsNativeROMScheme n d`, and passes `(d, pk)` to
`forger n`. -/
@[expose] noncomputable def blsSetupEufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (forger : ℕ → P.G₀.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) : Game :=
  (setup n).bind fun d =>
    ROMSignature.wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
      (P.blsNativeROMScheme n d) (fun pk => forger n (d, pk))

/-- Parameter-aware random-oracle SUF-CMA game for native BLS signatures under setup law `setup`
([BonehShoup2023], Section 15.5.1, Theorem 15.1, pp. 627-629): draws group parameters
`d ← setup n`, runs `wordSufCmaGame` of `P.blsNativeROMScheme n d`, and passes `(d, pk)` to
`forger n`. -/
@[expose] noncomputable def blsSetupSufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (forger : ℕ → P.G₀.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) : Game :=
  (setup n).bind fun d =>
    ROMSignature.wordSufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
      (P.blsNativeROMScheme n d) (fun pk => forger n (d, pk))

/-- **Strong = existential unforgeability for parameter-aware native BLS**: `blsSetupSufCmaGame`
and `blsSetupEufCmaGame` coincide for every setup law and parameter-aware word forger. -/
@[simp] theorem blsSetupSufCmaGame_eq_blsSetupEufCmaGame (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)]
    (forger : ℕ → P.G₀.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool))
    (n : ℕ) :
    P.blsSetupSufCmaGame setup forger n = P.blsSetupEufCmaGame setup forger n := by
  unfold blsSetupSufCmaGame blsSetupEufCmaGame
  exact congrArg ((setup n).bind ·) (funext fun d =>
    P.wordSufCmaGame_blsNativeROMScheme_eq_wordEufCmaGame n d (fun pk => forger n (d, pk)))

/-- Parameter-aware random-oracle EUF-CMA security for native BLS signatures under setup law
`setup` ([BonehShoup2023], Attack Game 13.1, Definition 13.2, pp. 529-530, and Section 15.5.1,
Theorem 15.1, pp. 627-629): every uniform strict oracle-PPT word forger receiving `(1^n, d, pk)`
(encoded via `P.G₀.encDiscreteLogInput`) wins `P.blsSetupEufCmaGame setup` with negligible
probability. -/
@[expose] def BLSSetupEUFCMA (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)] : Prop :=
  Game.Indistinguishable
    (fun forger n => P.blsSetupEufCmaGame setup forger n)
    (fun _ _ => PMF.pure false)
    (fun forger => IsOraclePPTOn P.G₀.encDiscreteLogInput (encProd encBits encBits)
      fun input => forger input.1 input.2)

/-- Parameter-aware random-oracle SUF-CMA security for native BLS signatures under setup law
`setup` ([BonehShoup2023], Attack Game 13.2, Definition 13.3, p. 530, and Section 15.5.1,
Theorem 15.1, pp. 627-629): every uniform strict oracle-PPT word forger receiving `(1^n, d, pk)`
(encoded via `P.G₀.encDiscreteLogInput`) wins `P.blsSetupSufCmaGame setup` with negligible
probability. -/
@[expose] def BLSSetupSUFCMA (P : DecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) [∀ d, Fintype (P.G₀.Carrier d)] : Prop :=
  Game.Indistinguishable
    (fun forger n => P.blsSetupSufCmaGame setup forger n)
    (fun _ _ => PMF.pure false)
    (fun forger => IsOraclePPTOn P.G₀.encDiscreteLogInput (encProd encBits encBits)
      fun input => forger input.1 input.2)

/-- Uniform `0`-query parameter-aware zero-signature guesser outputting `([], P.G₀.encode d 0)`. -/
@[expose] def blsZeroSigParamForger (P : PairingGroupFamily) :
    ℕ → P.G₀.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun _ dp => pure ([], P.G₀.encode dp.1 0)

/-- `blsZeroSigParamForger` is uniform strict oracle-PPT on `P.G₀.encDiscreteLogInput`. -/
theorem isOraclePPTOn_blsZeroSigParamForger (P : PairingGroupFamily) :
    IsOraclePPTOn P.G₀.encDiscreteLogInput (encProd encBits encBits)
      (fun input => blsZeroSigParamForger P input.1 input.2) := by
  realize_ppt [PrimeOrderGroupFamily.encDiscreteLogInput, blsZeroSigParamForger]

/-- On any fixed group description `d`, `blsZeroSigParamForger` wins `blsSetupEufCmaGame` with
probability at least `(P.G₀.order d)⁻¹` (since `H([]) = 0` suffices regardless of the sampled
secret key). -/
theorem inv_order_le_succProbability_blsSetupEufCmaGame_zeroSig
    (P : DecodablePairingGroupFamily) [∀ d, Fintype (P.G₀.Carrier d)] (d : P.G₀.Desc) (n : ℕ) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (P.blsSetupEufCmaGame (fun _ => PMF.pure d) (blsZeroSigParamForger P.toPairingGroupFamily)
          n) := by
  refine Game.le_succProbability_iff_le_apply_true.mpr (ENNReal.coe_inv_le.trans ?_)
  simp only [blsSetupEufCmaGame, PMF.pure_bind,
    ROMSignature.wordEufCmaGame_eq_handler_bind, blsZeroSigParamForger,
    ROMSignature.routeWordProgram, OracleComp.interpret_pure, ProbOracleComp.runWith_pure,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
  refine Probability.PMF.le_bind_apply_on_support _ fun keys hkeys => ?_
  have hkeys' : keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)).support := hkeys
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys'
  dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hkeys'
  obtain ⟨α, -, rfl⟩ := hkeys'
  simp only [blsNativeROMScheme, interp_norm,
    ROMSignature.run_oracle_of_lookup_eq_none List.lookup_nil,
    List.contains_nil, Bool.not_false, Bool.and_true, pmf_norm, PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (0 : P.G₀.Carrier d))
  have hcard : Fintype.card (P.G₀.Carrier d) = P.G₀.order d := by
    simpa only [Nat.card_eq_fintype_card] using P.G₀.card_carrier d
  have h0 : P.isElem₀ (d, P.G₀.encode d (0 : P.G₀.Carrier d)) = true :=
    DecodablePrimeOrderGroupFamily.isElem_encode P.toDecodableG₀ d (0 : P.G₀.Carrier d)
  simp [h0, P.pairEncoded_encode, PMF.uniformOfFintype_apply, hcard]

/-- On any fixed group description `d`, `blsZeroSigParamForger` wins `blsSetupSufCmaGame` with
probability at least `(P.G₀.order d)⁻¹`. -/
theorem inv_order_le_succProbability_blsSetupSufCmaGame_zeroSig
    (P : DecodablePairingGroupFamily) [∀ d, Fintype (P.G₀.Carrier d)] (d : P.G₀.Desc) (n : ℕ) :
    (P.G₀.order d : ℝ≥0)⁻¹ ≤
      Game.succProbability
        (P.blsSetupSufCmaGame (fun _ => PMF.pure d) (blsZeroSigParamForger P.toPairingGroupFamily)
          n) := by
  rw [P.blsSetupSufCmaGame_eq_blsSetupEufCmaGame]
  exact P.inv_order_le_succProbability_blsSetupEufCmaGame_zeroSig d n

private theorem exists_setupDescKeyLenBound_G₁ (P : PairingGroupFamily)
    {setup : ℕ → PMF P.G₀.Desc}
    (hsetup : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n) :
    ∃ keyC keyD : ℕ, ∀ n, ∀ d ∈ (setup n).support, ∀ u : P.G₁.Carrier d,
      (encProd P.G₀.encDesc encBits (d, P.G₁.encode d u)).length ≤ keyC * (n + 1) ^ keyD := by
  obtain ⟨c₁, k₁, hlen₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨upper, hupperPoly, hupper⟩ := hsetup
  obtain ⟨keyC, keyD, hkeyBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => 2 * upper n + 2 + c₁ * (upper n + 1) ^ k₁ by fun_prop)
  refine ⟨keyC, keyD, fun n d hd u => ?_⟩
  have hdLen := hupper n d hd
  have huLen : (P.G₁.encode d u).length ≤ c₁ * (upper n + 1) ^ k₁ :=
    (hlen₁ d u).trans (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.succ_le_succ hdLen) k₁))
  exact (by enc_len : (encProd P.G₀.encDesc encBits (d, P.G₁.encode d u)).length ≤
    2 * upper n + 2 + c₁ * (upper n + 1) ^ k₁).trans (hkeyBound n)

private theorem runWith_routeWordProgram_withDesc_eq
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (pk : List Bool)
    (hpk : (encProd P.G₀.encDesc encBits (d, pk)).length ≤ keyC * (n + 1) ^ keyD)
    {forger : ℕ → P.G₀.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hrun : ∀ a (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> forger a.1 a.2) s =
        (BitString.uniformList (c * ((P.G₀.encDiscreteLogInput a).length + 1) ^ e)).bind
          fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                coins (P.G₀.encDiscreteLogInput a)) s)
    (Store : Type)
    (handler : (q : List Bool ⊕ List Bool) →
      StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q))
    (s : Store) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    ProbOracleComp.runWith handler (routeWordProgram digestEnc (forger n (d, pk))) s =
      (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
        ProbOracleComp.runWith handler
          (liftOracleForger
            (savedWordReplay machine (wordQuery digestEnc) c e keyC keyD
              (n, encProd P.G₀.encDesc encBits (d, pk), coins))) s := by
  intro digestEnc
  let dec := Decoder.bits.pair Decoder.bits
  let pkWord := encProd P.G₀.encDesc encBits (d, pk)
  have hinput : P.G₀.encDiscreteLogInput (n, (d, pk)) = encProd encUnary encBits (n, pkWord) := rfl
  have heq := congrArg (PMF.map (Prod.map dec.decode id))
    (hrun (n, (d, pk)) Store
      (fun req => OracleComp.interpret handler (wordQuery digestEnc req.1 req.2)) s)
  rw [hinput, ← BitString.uniformList_take (clock_le_savedCoinBudget c e keyC keyD n hpk),
    PMF.bind_map] at heq
  simp only [PMF.map_bind, ← ProbOracleComp.runWith_map, Functor.map_map, dec.decode_enc,
    id_map'] at heq
  rw [← run_interpret_routeWordProgram] at heq
  refine heq.trans (PMF.bind_congr_on_support _ _ _ fun coins _ => ?_)
  have hrep : (dec.decode <$>
      machine.runCoins (fun op word => ProbOracleComp.query (op, word))
        (coins.take (c * ((encProd encUnary encBits (n, pkWord)).length + 1) ^ e))
        (encProd encUnary encBits (n, pkWord)) :
        FunctionOracleComp Bool (List Bool × List Bool)) =
      savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
        c e keyC keyD (n, pkWord, coins) := by
    dsimp only [savedWordReplay, savedRawWordReplay, dec]
    rw [ite_eq_left hpk]
  dsimp only [Function.comp_def, pkWord]
  rw [← ProbOracleComp.runWith_map, hrep, ← run_interpret_routeWordProgram,
    routeWordProgram_savedWordReplay]
  rfl

/-- **Parameter-aware saved-coin ROM EUF-CMA bridge**: for any group description `d`, when
supported public keys `u` satisfy `(encProd P.G₀.encDesc encBits (d, P.G₁.encode d u)).length ≤
keyC * (n + 1) ^ keyD`, running `ROMSignature.wordEufCmaGame` on `(fun pk => forger n (d, pk))`
equals `eufCmaGame` on `blsWithDescForger P.toPairingGroupFamily d true (savedCoinForger ...)`. -/
private theorem wordEufCmaGame_withDesc_eq_savedCoin
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ)
    {forger : ℕ → P.G₀.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hkey : ∀ u : P.G₁.Carrier d,
      (encProd P.G₀.encDesc encBits (d, P.G₁.encode d u)).length ≤ keyC * (n + 1) ^ keyD)
    (hrun : ∀ a (Store : Type) (oracle : Bool × List Bool → StateT Store PMF (List Bool)) s,
      ProbOracleComp.runWith oracle ((encProd encBits encBits) <$> forger a.1 a.2) s =
        (BitString.uniformList (c * ((P.G₀.encDiscreteLogInput a).length + 1) ^ e)).bind
          fun coins =>
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op word => ProbOracleComp.query (op, word))
                coins (P.G₀.encDiscreteLogInput a)) s) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    ROMSignature.wordEufCmaGame digestEnc (P.blsNativeROMScheme n d) (fun pk => forger n (d, pk)) =
      eufCmaGame (P.blsNativeROMScheme n d)
        (blsWithDescForger P.toPairingGroupFamily d true
          (savedCoinForger machine digestEnc c e keyC keyD n)) := by
  intro digestEnc
  rw [eufCmaGame_eq_worldGame]
  unfold ROMSignature.wordEufCmaGame worldGame
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hkeys' : keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)).support := hkeys
  rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys'
  dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hkeys'
  obtain ⟨α, -, rfl⟩ := hkeys'
  have hmem (l : List (List Bool)) (m : List Bool) :
      @List.contains _ instBEqOfDecidableEq l m = l.contains m :=
    Bool.eq_iff_iff.mpr (by simp)
  dsimp only [blsWithDescForger, savedCoinForger]
  simpa only [PMF.monad_bind_eq_bind, ↓reduceIte, hmem] using
    ROMSignature.eval_worldRealize_eq_bind (P.blsNativeROMScheme n d) _ _
      (routeWordProgram digestEnc (forger n (d, P.G₁.encode d (α • P.G₁.generator d))))
      (BitString.uniformList (savedCoinBudget c e keyC keyD n))
      (fun coins : List Bool =>
        savedWordReplay machine (wordQuery digestEnc) c e keyC keyD
          (n, encProd P.G₀.encDesc encBits (d, P.G₁.encode d (α • P.G₁.generator d)), coins))
      (P.runWith_routeWordProgram_withDesc_eq d machine c e keyC keyD n _
        (hkey (α • P.G₁.generator d)) hrun)
      (fun verified ⟨msg, _⟩ pairs => verified && !(pairs.map Prod.fst).contains msg)

private theorem succProbability_bind_le_linear_on_support {α : Type*} (μ : PMF α)
    (f g : α → Game) {M δ₁ δ₂ : ℝ} (hM : 0 ≤ M) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hle : ∀ a ∈ μ.support,
      (Game.succProbability (f a) : ℝ) ≤ M * ((Game.succProbability (g a) : ℝ) + δ₁) + δ₂) :
    (Game.succProbability (μ.bind f) : ℝ) ≤
      M * ((Game.succProbability (μ.bind g) : ℝ) + δ₁) + δ₂ := by
  have hbind := Game.coe_advantage_bind_le_affine_tsum μ f (fun _ => PMF.pure false)
    (err := fun a => g a true) (b := ENNReal.ofReal (M * δ₁ + δ₂)) (c := ENNReal.ofReal M)
    fun a ha => by
      have hof := ENNReal.ofReal_le_ofReal (show (Game.succProbability (f a) : ℝ) ≤
          (M * δ₁ + δ₂) + M * (Game.succProbability (g a) : ℝ) from (hle a ha).trans_eq (by ring))
      rw [ENNReal.ofReal_coe_nnreal, ← Game.advantage_pure_false,
        ENNReal.ofReal_add (add_nonneg (mul_nonneg hM hδ₁) hδ₂)
          (mul_nonneg hM (NNReal.coe_nonneg _)),
        ENNReal.ofReal_mul hM, ENNReal.ofReal_coe_nnreal, Game.coe_succProbability_ennreal] at hof
      exact hof
  rw [PMF.bind_const, Game.advantage_pure_false, Game.coe_succProbability_ennreal,
    show (∑' a, μ a * g a true) = (μ.bind g) true from (PMF.bind_apply _ _ _).symm] at hbind
  have hmul_ne : ENNReal.ofReal M * (μ.bind g) true ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)
  have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hmul_ne⟩)
    hbind
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hmul_ne, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal hM] at htoReal
  simpa only [Game.coe_succProbability] using htoReal.trans_eq (by ring)

/-- **Existential saved-coin Coron co-CDH bound for parameter-aware `P.blsSetupEufCmaGame`**:
for every setup law `setup` whose supported `P.G₀.encDesc d` lengths admit a polynomial upper bound
and every uniform strict oracle-PPT parameter-aware word forger `forger`, compiles `forger` once
into a saved-coin native machine `(k, Control, machine)` with polynomial parameters `(c, e, keyC,
keyD)` so that `P.blsSetupEufCmaGame setup forger n` obeys the Coron co-CDH bound against
`P.blsBankedCoCDHAdversary machine c e keyC keyD (withDesc := true)` at every `n`
([BonehShoup2023], Section 15.5.1, Theorem 15.1, pp. 627-629). Here `budget = savedCoinBudget c e
keyC keyD n` is the compiled step and coin-tape clock rather than `forger`'s signing-query count. -/
theorem exists_blsSetupEufCmaGame_le_coCdh
    (P : DecodablePairingGroupFamily)
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    (hsetup : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n)
    {forger : ℕ → P.G₀.Desc × List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hforger : IsOraclePPTOn P.G₀.encDiscreteLogInput (encProd encBits encBits)
      fun input => forger input.1 input.2) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      ∀ n : ℕ,
        let budget := savedCoinBudget c e keyC keyD n
        (Game.succProbability (P.blsSetupEufCmaGame setup forger n) : ℝ) ≤
          5.44 * ((budget + 1 : ℕ) : ℝ) *
            ((Game.succProbability
              (P.G₀.coCdhGame P.G₁ setup
                (P.blsBankedCoCDHAdversary machine c e keyC keyD (withDesc := true)) n) : ℝ) +
              ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  obtain ⟨keyC, keyD, hkeyBound⟩ := exists_setupDescKeyLenBound_G₁ P.toPairingGroupFamily hsetup
  obtain ⟨k, Control, hfinite, machine, c, e, -, hrun⟩ := hforger.exists_savedCoins
  refine ⟨k, Control, hfinite, machine, c, e, keyC, keyD, fun n => ?_⟩
  let budget := savedCoinBudget c e keyC keyD n
  let adv := P.blsBankedCoCDHAdversary machine c e keyC keyD (withDesc := true)
  refine succProbability_bind_le_linear_on_support (setup n)
    (fun d => ROMSignature.wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
      (P.blsNativeROMScheme n d) (fun pk => forger n (d, pk)))
    (fun d => ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      (adv n d)))
    (M := 5.44 * ((budget + 1 : ℕ) : ℝ)) (δ₁ := ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n)
    (δ₂ := 1 / 2 ^ n) (by positivity) (by positivity) (by positivity) fun d hd => ?_
  rw [P.wordEufCmaGame_withDesc_eq_savedCoin d machine c e keyC keyD n (hkeyBound n d hd) hrun]
  simpa only [PrimeOrderGroupFamily.coCdhGame, Game.withSetup, PMF.pure_bind] using
    P.succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh (fun _ => d)
      machine c e keyC keyD n (withDesc := true)

/-- **Existential saved-coin Coron co-CDH bound for `P.blsNativeROMScheme`**: for every
polynomial-length group description schedule `description` and uniform strict oracle-PPT word
forger `program`, compiles `program` once into a saved-coin native machine `(k, Control, machine)`
with polynomial parameters `(c, e, keyC, keyD)` so that `wordEufCmaGame` obeys the pointwise Coron
inequality of `succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh` against
`P.blsBankedCoCDHAdversary machine c e keyC keyD` at every `n`
([BonehShoup2023], Section 15.5.1, Theorem 15.1, pp. 627-629). Here `budget = savedCoinBudget c e
keyC keyD n` is the full step and coin-tape clock rather than `program`'s signing-query count. -/
theorem exists_wordEufCmaGame_blsNativeROMScheme_le_coCdh
    (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      ∀ n : ℕ,
        let budget := savedCoinBudget c e keyC keyD n
        (Game.succProbability (ROMSignature.wordEufCmaGame
          ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
          (P.blsNativeROMScheme n (description n)) (program n)) : ℝ) ≤
          5.44 * ((budget + 1 : ℕ) : ℝ) *
            ((Game.succProbability
              (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
                (P.blsBankedCoCDHAdversary machine c e keyC keyD) n) : ℝ) +
              ((budget + budget + 1 : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  obtain ⟨keyC, keyD, hkeyBound⟩ :=
    exists_keyLenBound_G₁ P.toPairingGroupFamily description hdescription
  have hgen : ∀ n keys,
      keys ∈ (ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n (description n))).support →
        keys.1.length ≤ keyC * (n + 1) ^ keyD := by
    intro n keys hkeys
    rw [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
    dsimp only [PrimeOrderGroupFamily.Companion.toFamily] at hkeys
    obtain ⟨α, _, rfl⟩ := hkeys
    exact hkeyBound n (α • P.G₁.generator (description n))
  obtain ⟨k, Control, hfinite, machine, c, e, -, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger
      (gen := fun n => P.G₁.toFamily.schnorrSigKeyGen n (description n))
      hgen hprogram
  refine ⟨k, Control, hfinite, machine, c, e, keyC, keyD, fun n => ?_⟩
  let d := description n
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  obtain ⟨-, heqGame⟩ := hgame n (P.G₀.Carrier d) digestEnc (P.blsNativeROMScheme n d) rfl
  rw [heqGame]
  exact P.succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh
    description machine c e keyC keyD n

end DecodablePairingGroupFamily

namespace PrimeOrderGroupFamily

open DecodablePairingGroupFamily

/-- **Parameter-aware asymptotic EUF-CMA security of native BLS signatures from co-CDH**
(`[BonehShoup2023]`, Section 15.5.1, Theorem 15.1, pp. 627-629): if `P.G₀.CoCDH P.G₁ setup`
holds for any setup distribution `setup` whose supported `P.G₀.encDesc d` lengths admit a
polynomial upper bound, then native BLS satisfies `P.BLSSetupEUFCMA setup` against every uniform
strict oracle-PPT word forger receiving `(1^n, d, pk)`. -/
theorem CoCDH.blsSetupEufCma (P : DecodablePairingGroupFamily)
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    (hCoCDH : P.G₀.CoCDH P.G₁ setup)
    (hsetup : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n) :
    P.BLSSetupEUFCMA setup := by
  refine Game.Indistinguishable.of_negligible_succProbability fun forger hforger => ?_
  obtain ⟨k, Control, _, machine, c, e, keyC, keyD, hle⟩ :=
    P.exists_blsSetupEufCmaGame_le_coCdh hsetup hforger
  have hbreak : Negligible fun n =>
      Game.succProbability (P.G₀.coCdhGame P.G₁ setup
        (P.blsBankedCoCDHAdversary machine c e keyC keyD (withDesc := true)) n) :=
    hCoCDH _ (P.isPPT_blsBankedCoCDHAdversary machine c e keyC keyD (withDesc := true))
  have hbudget : PolynomiallyBounded (savedCoinBudget c e keyC keyD) :=
    polynomiallyBounded_savedCoinBudget c e keyC keyD
  negligible using hle

/-- **Parameter-aware asymptotic SUF-CMA security of native BLS signatures from co-CDH**
(`[BonehShoup2023]`, Section 15.5.1, Theorem 15.1, pp. 627-629): strong existential unforgeability
for parameter-aware word forgers receiving `(1^n, d, pk)` over any polynomially bounded setup law
`setup` follows from `CoCDH.blsSetupEufCma` and `blsSetupSufCmaGame_eq_blsSetupEufCmaGame`. -/
theorem CoCDH.blsSetupSufCma (P : DecodablePairingGroupFamily)
    {setup : ℕ → PMF P.G₀.Desc} [∀ d, Fintype (P.G₀.Carrier d)]
    (hCoCDH : P.G₀.CoCDH P.G₁ setup)
    (hsetup : ∃ upper : ℕ → ℕ, PolynomiallyBounded upper ∧
      ∀ n, ∀ d ∈ (setup n).support, (P.G₀.encDesc d).length ≤ upper n) :
    P.BLSSetupSUFCMA setup := by
  have hEuf := CoCDH.blsSetupEufCma P hCoCDH hsetup
  refine Game.Indistinguishable.of_negligible_succProbability fun forger hforger => ?_
  simpa only [blsSetupSufCmaGame_eq_blsSetupEufCmaGame] using
    Game.Indistinguishable.negligible_succProbability hEuf forger hforger

/-- **Asymptotic `pk`-only EUF-CMA security of `blsNativeROMScheme` from co-CDH**
(`[BonehShoup2023]`, Section 15.5.1, Theorem 15.1, pp. 627-629): if
`P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` holds for a sequence of group descriptions
with polynomially bounded encoding lengths, then `P.blsNativeROMScheme n (description n)` (with
`schnorrSigKeyGen` / `sampleExp` key generation and deterministic per-parameter group descriptions
`description n`) satisfies `ROMSignature.EUFCMA` against every uniform oracle-PPT word forger in
the random-oracle model. Because `P.blsNativeROMScheme` omits `description n` from `pk`, the
forger in `ROMSignature.EUFCMA` receives only `(1^n, pk)` (guaranteeing public-parameter EUF-CMA
only when `description` is polynomial-time computable from `1^n`; see `CoCDH.blsSetupEufCma` for
the full `(1^n, d, pk)` game over arbitrary randomized setups). -/
theorem CoCDH.eufCma_blsNativeROMScheme (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    ROMSignature.EUFCMA
      (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) := by
  refine ROMSignature.EUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨k, Control, _, machine, c, e, keyC, keyD, hle⟩ :=
    P.exists_wordEufCmaGame_blsNativeROMScheme_le_coCdh hdescription hprogram
  have hbreak : Negligible fun n =>
      Game.succProbability (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
        (P.blsBankedCoCDHAdversary machine c e keyC keyD) n) :=
    hCoCDH _ (P.isPPT_blsBankedCoCDHAdversary machine c e keyC keyD)
  have hbudget : PolynomiallyBounded (savedCoinBudget c e keyC keyD) :=
    polynomiallyBounded_savedCoinBudget c e keyC keyD
  negligible using hle

/-- **Asymptotic `pk`-only SUF-CMA security of `blsNativeROMScheme` from co-CDH**
(`[BonehShoup2023]`, Section 15.5.1, Theorem 15.1, pp. 627-629): strong existential unforgeability
in `ROMSignature.SUFCMA` follows from `CoCDH.eufCma_blsNativeROMScheme` and canonical signature
uniqueness (`DecodablePairingGroupFamily.sufCma_iff_eufCma_blsNativeROMScheme`). As in
`CoCDH.eufCma_blsNativeROMScheme`, `pk` omits `description n` and the forger receives only
`(1^n, pk)` (see `CoCDH.blsSetupSufCma` for the parameter-aware `(1^n, d, pk)` game over arbitrary
randomized setups). -/
theorem CoCDH.sufCma_blsNativeROMScheme (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    ROMSignature.SUFCMA
      (fun n => ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩)
      (fun n => P.blsNativeROMScheme n (description n)) :=
  (P.sufCma_iff_eufCma_blsNativeROMScheme description).mpr
    (CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescription)

end PrimeOrderGroupFamily

end Cslib.Crypto
