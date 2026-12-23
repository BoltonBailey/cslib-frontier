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

This module proves [BonehShoup2023], Section 15.5.1, Theorem 15.1 (pp. 627–629) for the native
word-level BLS signature scheme `DecodablePairingGroupFamily.blsNativeROMScheme` against uniform
oracle-PPT word forgers (`ROMSignature.EUFCMA` and `ROMSignature.SUFCMA`) under the
co-Computational Diffie–Hellman assumption `PrimeOrderGroupFamily.CoCDH`:

* `Cslib.Crypto.DecodablePairingGroupFamily.exists_wordEufCmaGame_blsNativeROMScheme_le_coCdh`:
  existential saved-coin Coron co-CDH bound for any uniform oracle-PPT word forger against
  `blsNativeROMScheme`.
* `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`: existential
  unforgeability under chosen message attack in the random-oracle model.
* `Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.sufCma_blsNativeROMScheme`: strong existential
  unforgeability under chosen message attack in the random-oracle model.

## Proof structure

1. Given any uniform oracle-PPT word forger `program`, `exists_eufCmaGame_savedCoinForger` compiles
   it against `blsNativeROMScheme` into a saved-coin replay forger with a polynomial call budget
   `Qs n = savedCoinBudget c e keyC keyD n` using `exists_length_encode_le` and the caller's
   polynomial length bound on `description`.
2. Replacing `schnorrSigKeyGen` with the ideal key law costs at most `1 / 2 ^ n`
   (`closeTo_schnorrSigKeyGen`), and decoding signature queries and candidate forgeries
   (`blsDecodedForger`) reduces the native word game to `eufCmaGame (P.blsTypedROMScheme d)`.
3. Applying `succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw` with the dyadic biased
   coin `sampleDyadicCoin (Qs n) 1` (probability `1 / dyadicSize (Qs n) ≤ 1 / (Qs n + 1)` and
   `dyadicSize (Qs n) ≤ 2 * (Qs n + 1)`) and sampled exponent distribution
   `(ProbComp.eval (P.G₀.sampleExp n d)).map Nat.cast` (`closeTo_uniform_sampleExp`, incurring
   loss at most `(2 * Qs n + 1) / 2 ^ n` inside `2.72 * a`) directly connects the EUF-CMA bound to
   `blsBankedReduction`.
4. The exact `PMF` law equality `coCdhGame_blsBankedCoCDHAdversary_eq` equates this
   `blsBankedReduction` experiment with `P.G₀.coCdhGame` on the uniform strict-PPT co-CDH adversary
   `blsBankedCoCDHAdversary` (`isPPT_blsBankedCoCDHAdversary`).

## Deviations from [BonehShoup2023]

* Each security parameter `n` fixes group parameters `description n : P.G₀.Desc` with
  polynomially bounded encoding length `(P.G₀.encDesc (description n)).length`, in place of an
  efficient randomized group-generation algorithm; `CoCDH` is assumed for the deterministic
  setup `fun n => PMF.pure (description n)`.
* `blsBankedCoCDHAdversary` uses the dyadic coin `sampleDyadicCoin (savedCoinBudget ...) 1` of
  bias `1 / dyadicSize (Qs n) ∈ [1 / (2 * (Qs n + 1)), 1 / (Qs n + 1)]`, yielding a concrete
  loss factor bounded by `6 * (Qs n + 1)` instead of `2.72 * (Qs n + 1)` while preserving
  asymptotic reduction tightness up to a factor of `2`.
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
  /-- Encoded `u₁ = α • g₁ ∈ G₁`. -/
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

/-- Explicit Coron banked co-CDH reduction (`[BonehShoup2023]`, Theorem 15.1, pp. 628–629) built
from the compiled saved-coin native machine `machine` and polynomial parameters `(c, e, keyC,
keyD)`: samples the forger's coin tape `s`, `K = 2 * budget + 1` dyadic biased coins via
`sampleDyadicCoin budget 1` and approximate random exponents via `P.G₀.sampleExp n d`, runs the
replay machine once against the word-level Coron oracle, and outputs `(msig.2 - rhostar • u₀)`
when `cstar = true` and no signing query aborted. -/
noncomputable def blsBankedCoCDHAdversary (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) : P.G₀.CoCDHAdversary P.G₁ :=
  fun n d u₀ u₁ v₀ => do
    let budget := savedCoinBudget c e keyC keyD n
    let s ← BitString.sampleList budget
    let cs ← OracleComp.replicate (budget + budget + 1) (ProbComp.sampleDyadicCoin budget 1)
    let rhos ← OracleComp.replicate (budget + budget + 1) (P.G₀.sampleExp n d)
    let bank := (cs.zip rhos).map fun p => ⟨p.1, p.2⟩
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d u₀, P.G₁.encode d u₁, P.G₀.encode d v₀, s, bank⟩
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

/-- **The explicit banked co-CDH reduction is uniform strict PPT** (`[BonehShoup2023]`,
Theorem 15.1, pp. 628–629). -/
theorem isPPT_blsBankedCoCDHAdversary (P : DecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    (blsBankedCoCDHAdversary P machine c e keyC keyD).IsPPT := by
  have _ := isPPTOn_blsBankReplay P.toPairingGroupFamily machine c e keyC keyD
  have _ := computableInPolyTime_blsBankWordFinish P
  refine (by realize_ppt : IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBits fun x => do
    let budget := savedCoinBudget c e keyC keyD x.secParam
    let s ← BitString.sampleList budget
    let cs ← OracleComp.replicate (budget + budget + 1) (ProbComp.sampleDyadicCoin budget 1)
    let rhos ← OracleComp.replicate (budget + budget + 1)
      (P.G₀.sampleExp x.secParam x.groupParameters)
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨x.secParam, x.groupParameters, P.G₀.encode x.groupParameters x.leftZero,
        P.G₁.encode x.groupParameters x.leftOne, P.G₀.encode x.groupParameters x.rightZero,
        s, (cs.zip rhos).map fun p => ⟨p.1, p.2⟩⟩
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
    let samplesT := samples.map fun s => (s.coin, (s.exponent : ZMod (P.G₀.order d)))
    let sT := ((tabT.lookup word).map Prod.fst).getD (samplesT.getD count (false, 0))
    have hisSome : (blsBankLookupEntry tabW word).isSome = (tabT.lookup word).isSome := by
      simpa only [Option.isSome_map] using
        congrArg Option.isSome (blsBankLookupEntry_map_eq (P.G₀.order d) word tabW tabT htab)
    have hsel : (sW.coin, (sW.exponent : ZMod (P.G₀.order d))) = sT :=
      blsBankSelectSample_eq (P.G₀.order d) word samples stW tabT count rfl htab
    have hc : sW.coin = sT.1 := congrArg Prod.fst hsel
    have hre : (sW.exponent : ZMod (P.G₀.order d)) = sT.2 := congrArg Prod.snd hsel
    have hstepT :
        (OracleComp.interpret (P.toPairingGroupFamily.blsBankedReductionStep d u₀ v₀ samplesT)
          (OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
            (wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ op word))).run
          (tabT, aborted, count) =
          (blsBankReplyWord P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₀.encode d v₀) op sW,
            (if (tabT.lookup word).isSome then tabT else (word, (sT, count)) :: tabT,
              aborted || (!op && sW.coin), count + 1)) := by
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
    dsimp only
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

private theorem blsWordBankFinish_eq
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (forgerCoins : List Bool) (n : ℕ)
    (samples : List BLSBankSample)
    (msig : List Bool × List Bool) (stW : BLSBankState)
    (tabT : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ))) (abortedT : Bool) (countT : ℕ)
    (hab : stW.aborted = abortedT)
    (hrem : stW.remaining = samples.drop countT)
    (htab : stW.table.map (fun e => (e.query, (e.coin, (e.exponent : ZMod (P.G₀.order d))))) =
      tabT.map (Prod.map id Prod.fst)) :
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d u₀, P.G₁.encode d u₁, P.G₀.encode d v₀, forgerCoins, samples⟩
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
    (c e keyC keyD n : ℕ)
    (α β : ZMod (P.G₀.order d)) (s : List Bool)
    (cs : Fin (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n + 1) → Bool)
    (rhosN : Fin (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n + 1) → ℕ) :
    let K := savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n + 1
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    let A := blsDecodedForger P d (savedCoinForger machine digestEnc c e keyC keyD n)
    let samplesW := List.ofFn fun i : Fin K => (⟨cs i, rhosN i⟩ : BLSBankSample)
    let samplesT := List.ofFn fun i : Fin K => (cs i, (rhosN i : ZMod (P.G₀.order d)))
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d (α • P.G₀.generator d), P.G₁.encode d (α • P.G₁.generator d),
        P.G₀.encode d (β • P.G₀.generator d), s, samplesW⟩
    let prog :=
      savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, P.G₁.encode d (α • P.G₁.generator d), s)
    let wRun := (OracleComp.interpret (m := StateT BLSBankState Id)
      (blsBankWordStep P.toPairingGroupFamily caller) prog).run ⟨[], false, samplesW⟩
    let tRun := (OracleComp.interpret
      (P.toPairingGroupFamily.blsBankedReductionStep d (α • P.G₀.generator d)
        (β • P.G₀.generator d) samplesT)
      (A.forge (α • P.G₁.generator d) s)).run ([], false, 0)
    (P.decode₀ d (blsBankWordFinish P caller wRun.1 wRun.2)).getD 0 =
      P.toPairingGroupFamily.blsBankedReductionFinish d (α • P.G₀.generator d) samplesT
        tRun.1 tRun.2 := by
  intro K digestEnc A samplesW samplesT caller prog wRun tRun
  have hsamplesT :
      samplesW.map (fun s : BLSBankSample => (s.coin, (s.exponent : ZMod (P.G₀.order d)))) =
        samplesT := by
    simp only [samplesW, samplesT, List.map_ofFn, Function.comp_def]
  have hstep := P.blsWordBankStep_eq_blsBankedReductionStep d (α • P.G₀.generator d)
    (α • P.G₁.generator d) (β • P.G₀.generator d) s n samplesW prog [] [] false 0 rfl
  simp only [List.drop_zero, hsamplesT] at hstep
  obtain ⟨wVal, wState, tTab, tAborted, tCount, hw, htRaw, h2, h3, h4⟩ := hstep
  have ht : tRun = (Prod.map id (fun sigWord => (P.decode₀ d sigWord).getD 0) wVal,
      (tTab, tAborted, tCount)) := by
    dsimp only [tRun, A, blsDecodedForger, savedCoinForger]
    rw [savedWordReplay_eq_interpret, OracleComp.interpret_map, StateT.run_map]
    dsimp only [Functor.map, Id.run]
    exact congrArg (Prod.map (Prod.map id fun sigWord => (P.decode₀ d sigWord).getD 0) id) htRaw
  have hw' : wRun = (wVal, wState) := hw
  rw [hw', ht]
  simpa only [hsamplesT, Prod.map, id_eq] using
    P.blsWordBankFinish_eq d (α • P.G₀.generator d) (α • P.G₁.generator d)
      (β • P.G₀.generator d) s n samplesW wVal wState tTab tAborted tCount h2 h3 h4

/-- Exact `PMF` law equality linking `coCdhExperiment` of the certified word-level adversary
`blsBankedCoCDHAdversary` to `PairingGroupFamily.blsBankedReduction` on the decoded saved-coin
forger with sampled exponent distribution `P.G₀.sampleExp n d`. -/
private theorem coCdhExperiment_blsBankedCoCDHAdversary_eq
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      (blsBankedCoCDHAdversary P machine c e keyC keyD n d)) =
    (do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let z ← P.toPairingGroupFamily.blsBankedReduction d
        (blsDecodedForger P d (savedCoinForger machine
          ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ c e keyC keyD n))
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n + 1)
        (ProbComp.eval (ProbComp.sampleDyadicCoin (savedCoinBudget c e keyC keyD n) 1))
        (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
      return decide (z = (α * β) • P.G₀.generator d)) := by
  let budget := savedCoinBudget c e keyC keyD n
  let K := budget + budget + 1
  dsimp only [coCdhExperiment, blsBankedCoCDHAdversary, blsBankReplay,
    PairingGroupFamily.blsBankedReduction, blsDecodedForger, savedCoinForger]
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
      (by simp only [List.length_map, List.length_zip, List.length_ofFn, min_self, budget, K])
      fun i _ _ => by simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  rw [hzip, ProbOracleComp.runState, interpret_sumHandler_savedWordReplay,
    ← OracleComp.map_run_interpret (m := Id) (n := ProbComp)
      (IsMonadHom.mk' (fun _ => rfl) (fun _ _ => (pure_bind _ _).symm)),
    ProbComp.eval_pure, PMF.pure_bind]
  have hdet := P.coCdhExperiment_blsBanked_det d machine c e keyC keyD n α β s cs rhosN
  dsimp only [blsDecodedForger, savedCoinForger] at hdet
  exact congrArg (fun z => PMF.pure (decide (z = (α * β) • P.G₀.generator d))) hdet

/-- Setup-lifted exact `PMF` law equality connecting `P.G₀.coCdhGame` on `blsBankedCoCDHAdversary`
to `PairingGroupFamily.blsBankedReduction` with `sampleExp`. -/
private theorem coCdhGame_blsBankedCoCDHAdversary_eq
    (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
        (blsBankedCoCDHAdversary P machine c e keyC keyD) n =
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order (description n)))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order (description n)))
        let z ← P.toPairingGroupFamily.blsBankedReduction (description n)
          (blsDecodedForger P (description n) (savedCoinForger machine
            ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
            c e keyC keyD n))
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n + 1)
          (ProbComp.eval (ProbComp.sampleDyadicCoin (savedCoinBudget c e keyC keyD n) 1))
          (α • P.G₀.generator (description n)) (α • P.G₁.generator (description n))
          (β • P.G₀.generator (description n))
          ((ProbComp.eval (P.G₀.sampleExp n (description n))).map
            (Nat.cast : ℕ → ZMod (P.G₀.order (description n))))
        return decide (z = (α * β) • P.G₀.generator (description n))) := by
  dsimp only [PrimeOrderGroupFamily.coCdhGame, Game.withSetup]
  rw [PMF.pure_bind]
  exact P.coCdhExperiment_blsBankedCoCDHAdversary_eq (description n) machine c e keyC keyD n

/-- Concrete saved-coin Coron co-CDH bound for `P.blsNativeROMScheme n (description n)` in terms
of the certified word-level adversary `P.blsBankedCoCDHAdversary`. -/
theorem succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh
    (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    let d := description n
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    let budget := savedCoinBudget c e keyC keyD n
    let K := budget + budget + 1
    let adv := P.blsBankedCoCDHAdversary machine c e keyC keyD
    (Game.succProbability (eufCmaGame (P.blsNativeROMScheme n d)
      (savedCoinForger machine digestEnc c e keyC keyD n)) : ℝ) ≤
      3 * ((2 * (budget + 1) : ℕ) : ℝ) *
        ((Game.succProbability
          (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
          (K : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  intro d digestEnc budget K adv
  let Aword := savedCoinForger machine digestEnc c e keyC keyD n
  let A := blsDecodedForger P d Aword
  let coin := ProbComp.eval (ProbComp.sampleDyadicCoin budget 1)
  have hcoin : (coin true).toReal = (dyadicSize budget : ℝ)⁻¹ := by
    simp [coin, ProbComp.eval_sampleDyadicCoin_true_toReal,
      Nat.min_eq_right (dyadicSize_pos budget), one_div]
  have hcoron := P.toPairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le_of_expLaw
    d A (P.callBounded_blsDecodedForger d
      (ROMSignature.callBounded_savedCoinForger machine digestEnc c e keyC keyD n))
    coin hcoin (by exact_mod_cast lt_dyadicSize budget)
    ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
    (P.G₀.closeTo_uniform_sampleExp n d)
  rw [← P.coCdhGame_blsBankedCoCDHAdversary_eq description machine c e keyC keyD n] at hcoron
  have hK_eq : ((budget + budget + 1 : ℕ) : ℝ) = (K : ℝ) := rfl
  rw [hK_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
    mul_one_div] at hcoron
  have hdy : (dyadicSize budget : ℝ) ≤ (2 * (budget + 1) : ℕ) := mod_cast dyadicSize_le budget
  calc (Game.succProbability (eufCmaGame (P.blsNativeROMScheme n d) Aword) : ℝ)
      ≤ (Game.succProbability (eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme d) A) : ℝ) +
          1 / 2 ^ n := P.succProbability_eufCmaGame_blsNativeROMScheme_le n d Aword
    _ ≤ 2.72 * (dyadicSize budget : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            (K : ℝ) / 2 ^ n) + 1 / 2 ^ n := add_le_add hcoron le_rfl
    _ ≤ 3 * ((2 * (budget + 1) : ℕ) : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            (K : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
          gcongr
          norm_num

/-- **Existential saved-coin Coron co-CDH bound for `P.blsNativeROMScheme`**: for every
polynomial-length group description schedule `description` and uniform strict oracle-PPT word
forger `program`, compiles `program` once into a saved-coin native machine `(k, Control, machine)`
with polynomial parameters `(c, e, keyC, keyD)` so that `wordEufCmaGame` obeys the pointwise Coron
inequality of `succProbability_eufCmaGame_blsNativeROMScheme_savedCoin_le_coCdh` against
`P.blsBankedCoCDHAdversary machine c e keyC keyD` at every `n`
([BonehShoup2023], Section 15.5.1, Theorem 15.1, pp. 627–629). -/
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
          3 * ((2 * (budget + 1) : ℕ) : ℝ) *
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

/-- **Asymptotic EUF-CMA security of native BLS signatures from co-CDH** (`[BonehShoup2023]`,
Section 15.5.1, Theorem 15.1, pp. 627–629): if `P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))`
holds for a sequence of group descriptions with polynomially bounded encoding lengths, then
`P.blsNativeROMScheme n (description n)` (with `schnorrSigKeyGen` / `sampleExp` key generation and
deterministic per-parameter group descriptions `description n`; randomized group-generation setups
are not covered) is existentially unforgeable under chosen message attack (`ROMSignature.EUFCMA`)
against every uniform oracle-PPT word forger in the random-oracle model. -/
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

/-- **Asymptotic SUF-CMA security of native BLS signatures from co-CDH** (`[BonehShoup2023]`,
Section 15.5.1, Theorem 15.1, pp. 627–629): strong existential unforgeability follows directly from
`CoCDH.eufCma_blsNativeROMScheme` and canonical signature uniqueness
(`DecodablePairingGroupFamily.sufCma_iff_eufCma_blsNativeROMScheme`). -/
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
