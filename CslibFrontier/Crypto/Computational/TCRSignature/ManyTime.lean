/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TCRSignature
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Iteration.Add
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Many-time fresh-key TCR hash-and-sign on arbitrary-length bit words

`TCRSignature.scheme` instantiates construction `(13.2)` of [BonehShoup2023], Section 13.2.1 over a
**one-time** signature scheme `S` to build a capacity-`1` `IndexedSignatureScheme`. This module
formalizes [BonehShoup2023], Section 13.2.1 (construction `(13.2)` on p. 533 and Theorem 13.2 on
p. 534) in its full **many-time** form: given any stateless many-time `EUFCMA`-secure
`SignatureScheme` `S` on fixed-length bit strings and any unrestricted target collision-resistant
`KeyedHashFamily` `H` on `List Bool`, `TCRSignature.wordScheme S H` is a stateless many-time
`WordSignatureScheme` satisfying `WordSignatureScheme.EUFCMA` on **arbitrary-length `List Bool`
messages**:

1. **Construction (`TCRSignature.wordScheme`)**: reuses `TCRSignature.keyGen S H`, signs any
   `msg : List Bool` via `TCRSignature.sign S H sk 0 msg` (sampling a fresh `H.keyLen n`-bit hash
   key `k` per signature and signing `otsMsg H n k (H.eval n k msg)` under `S`), and verifies via
   `TCRSignature.verify S H pk 0 msg sig`.
2. **Many-query security reduction (`exists_reduction_wordScheme_eufCmaGame_le`,
   `SignatureScheme.EUFCMA.eufCMA_wordScheme`)**: following [BonehShoup2023], Theorem 13.2
   (p. 534), whose proof is delegated on p. 533 to Theorem 8.14 (Section 8.11.4.2, pp. 342-343),
   every valid forgery `(m*, (k*, ots*))` against `wordScheme S H` after arbitrarily
   many adaptive signing queries `(m_1, k_1), …, (m_Q, k_Q)` satisfies one of two cases:
   * **Type I (`manyTimeForger`)**: `M* = otsMsg H n k* (H.eval n k* m*)` differs from every word
     `otsMsg H n k_r (H.eval n k_r m_r)` signed during the run, winning `S.eufCmaGame` with factor
     `1`.
   * **Type II (`tcrMultiAdversary`)**: `M* = otsMsg H n k_r (H.eval n k_r m_r)` for some signing
     query step, so `otsMsg_inj` forces `k* = k_r` and `H.eval n k_r m_r = H.eval n k_r m*` while
     freshness `m* ∉ queried` forces `m_r ≠ m*`. Guessing the challenge machine step via
     `sampleDyadicIndex (fuelUpper ... n)` commits `m_r` before `k_r` is sampled, implants the
     external challenge hash key at that step, and finishes the remaining steps locally under `S`,
     winning `targetCollisionGame` with polynomial loss `dyadicSize (fuelUpper ... n)`.
3. **Cryptographic consequences (`WordSignatureScheme.EUFCMA.exists_oneWay`,
   `OneWay.exists_wordEUFCMA_of_targetCollisionResistant`, `OneWayPermutation.exists_wordEUFCMA`)**:
   combining `OneWay.exists_eufCMA_of_targetCollisionResistant` with `eufCMA_wordScheme` yields
   stateless many-time `WordSignatureScheme`s on unrestricted `List Bool` messages from any one-way
   function plus a target collision-resistant `KeyedHashFamily` (and unconditionally from any
   `OneWayPermutation` via `naorYungHash`).

## Main definitions

* `Cslib.Crypto.TCRSignature.wordScheme`: stateless many-time `WordSignatureScheme` on arbitrary
  `List Bool` messages via per-signature fresh-key TCR hash-and-sign.
* `Cslib.Crypto.TCRSignature.manyTimeHandler`, `Cslib.Crypto.TCRSignature.manyTimeForger`: open
  oracle reduction to `SignatureScheme.eufCmaGame`.
* `Cslib.Crypto.TCRSignature.TraceStep`, `Cslib.Crypto.TCRSignature.TcrSavedState`,
  `Cslib.Crypto.TCRSignature.replayStep`, `Cslib.Crypto.TCRSignature.replayCfg`,
  `Cslib.Crypto.TCRSignature.queryOf`, `Cslib.Crypto.TCRSignature.appendTraceStep`,
  `Cslib.Crypto.TCRSignature.sampleStep`, `Cslib.Crypto.TCRSignature.tcrMultiAdversary`:
  clocked step-guessing two-stage target-collision reduction across polynomially many signing
  queries.

## Main results

* `Cslib.Crypto.TCRSignature.isOraclePPT_manyTimeForger`,
  `Cslib.Crypto.TCRSignature.isPPT_tcrMultiAdversary`: uniform strict PPT certificates for both
  many-query reductions, proved with zero tidy-calculus bridge steps.
* `Cslib.Crypto.TCRSignature.succProbability_wordScheme_eufCmaGame_le_of_machine`,
  `Cslib.Crypto.TCRSignature.exists_reduction_wordScheme_eufCmaGame_le`: concrete Theorem 13.2
  security bound with polynomial query-slot loss `dyadicSize (fuelUpper ... n)`.
* `Cslib.Crypto.SignatureScheme.EUFCMA.eufCMA_wordScheme`: `TCRSignature.wordScheme S H` satisfies
  `WordSignatureScheme.EUFCMA` whenever `S` satisfies `SignatureScheme.EUFCMA` and `H` is target
  collision-resistant.
* `Cslib.Crypto.WordSignatureScheme.EUFCMA.exists_oneWay`,
  `Cslib.Crypto.OneWay.exists_wordEUFCMA_of_targetCollisionResistant`,
  `Cslib.Crypto.OneWayPermutation.exists_wordEUFCMA`: necessity and sufficiency bridges for
  unrestricted-message signatures (the last two are steps toward [NaorYung1989]: no inspection of
  the primary source is recorded).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 13.2.1 (construction `(13.2)` on p. 533 and Theorem 13.2 on p. 534).
* [M. Naor, M. Yung, *Universal One-Way Hash Functions and their Cryptographic
  Applications*][NaorYung1989], Section 4.
* [J. Rompel, *One-Way Functions are Necessary and Sufficient for Secure Signatures*][Rompel1990].
-/

public section

namespace Cslib.Crypto

open Probability ProbComp _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapePTM
  _root_.Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace TCRSignature

/-! ### Stateless many-time `WordSignatureScheme` via fresh-key TCR hash-and-sign -/

/-- **Fresh-key TCR hash-and-sign stateless `WordSignatureScheme`** ([BonehShoup2023], Section
13.2.1, construction `(13.2)`, p. 533): signs arbitrary-length `List Bool` messages by sampling a
fresh `H.keyLen n`-bit hash key `k` inside every signature and signing `otsMsg H n k (H.eval n k m)`
under the fixed-length signature scheme `S` at security parameter `otsParam H n`. -/
@[expose]
noncomputable def wordScheme (S : SignatureScheme) (H : KeyedHashFamily) :
    WordSignatureScheme where
  keyGen := keyGen S H
  sign sk msg := sign S H sk 0 msg
  verify pk msg sig := verify S H pk 0 msg sig
  keyGen_ppt := (scheme S H).keyGen_ppt
  sign_ppt := (scheme S H).sign_ppt.preprocess
    (prepare := fun p : List Bool × List Bool => (p.1, 0, p.2)) (by realize_ppt)
  verify_polyTime := (by realize_ppt : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool => (p.1, 0, p.2.1, p.2.2)) _ _).trans
    (scheme S H).verify_polyTime
  verify_sign n pk sk hkeys msg sig hsig :=
    (scheme S H).verify_sign n (pk, sk) hkeys 0 Nat.zero_lt_one msg sig hsig

@[simp] theorem wordScheme_keyGen (S : SignatureScheme) (H : KeyedHashFamily) :
    (wordScheme S H).keyGen = keyGen S H := rfl

@[simp] theorem wordScheme_sign (S : SignatureScheme) (H : KeyedHashFamily)
    (sk msg : List Bool) :
    (wordScheme S H).sign sk msg = sign S H sk 0 msg := rfl

@[simp] theorem wordScheme_verify (S : SignatureScheme) (H : KeyedHashFamily)
    (pk msg sig : List Bool) :
    (wordScheme S H).verify pk msg sig = verify S H pk 0 msg sig := rfl

/-! ### Type-I reduction: open stateless signing-oracle simulation (`manyTimeForger`) -/

/-- Open stateless handler answering each signing query `msg` at parameter `n` by sampling a fresh
`H.keyLen n`-bit hash key `k`, querying the external `S`-signing oracle on
`otsMsg H n k (H.eval n k msg)` (truncated to `sigBound n`), and returning `(k, ots)`. -/
noncomputable def manyTimeHandler (H : KeyedHashFamily) (sigBound : ℕ → ℕ) (n : ℕ)
    (request : Unit × List Bool) (_ : Unit) : FunctionOracleComp Unit (List Bool × Unit) := do
  let k ← ProbOracleComp.sample (BitString.sampleList (H.keyLen n))
  let ots ← List.take (sigBound n) <$>
    ProbOracleComp.query ((), otsMsg H n k (H.eval n k request.2))
  return (encProd encBits encBits (k, ots), ())

/-- Many-time signature forger against `S` at parameter `M = otsParam H n`: recovers
`n := otsParamInv H M`, runs `adversary n (encProd encUnary encBits (n, otvk))` against
`manyTimeHandler H sigBound n`, and translates any output `(m*, (k*, ots*))` into the fixed-length
`S`-forgery `(otsMsg H n k* (H.eval n k* m*), ots*)`. -/
noncomputable def manyTimeForger (H : KeyedHashFamily) (sigBound : ℕ → ℕ)
    (adversary : Forger) : Forger :=
  fun M otvk =>
    let n := otsParamInv H M
    if otsParam H n = M then do
      let pk := simPkOf n otvk
      let ((msg, sig), _) ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (manyTimeHandler H sigBound n))
        (adversary n pk)).run ()
      return otsForgeryOf H n msg sig
    else
      pure ([], [])

attribute [local fun_prop] computableInPolyTime_otsMsg_eval_comp
  computableInPolyTime_otsForgeryOf_comp

private theorem isOraclePPTOn_manyTimeHandler (H : KeyedHashFamily) {sigBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime sigBound encUnary encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd encUnary encBits)
        (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨caller, request, state⟩ => manyTimeHandler H sigBound caller.1 request state) := by
  realize_ppt [manyTimeHandler]

private theorem isOraclePPTOn_run_manyTimeHandler (H : KeyedHashFamily) {sigBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime sigBound encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encFinEnum Unit))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (manyTimeHandler H sigBound caller.1))
          (adversary caller.1 (encProd encUnary encBits (caller.1, caller.2)))).run ()) := by
  refine hadversary.run_interpret_preprocess_open
    (handler := fun (caller : ℕ × List Bool) req st =>
      manyTimeHandler H sigBound caller.1 req st)
    (prepare := fun caller => (caller.1, encProd encUnary encBits (caller.1, caller.2)))
    (initial := fun _ => ())
    (resources := fun caller _ => 2 * H.keyLen caller.1 + sigBound caller.1 + 2)
    (by realize_ppt) (isOraclePPTOn_manyTimeHandler H hsigBound) (.const ())
    (fun _ _ => True) (fun _ => trivial) (by realize_ppt) ?_
  intro caller _ state _ _ hres
  cases state
  supp_cases hres [manyTimeHandler, bind_map_left] with ⟨k, hk, raw, _, rfl⟩
  have hkLen : k.length = H.keyLen caller.1 := BitString.length_of_mem_support_uniformList <| by
    simpa [BitString.eval_sampleList] using
      (ProbOracleComp.support_sample (BitString.sampleList (H.keyLen caller.1))).subset hk
  have := List.length_take_le (sigBound caller.1) raw
  refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
  enc_len [hkLen]

/-- `manyTimeForger` is uniformly strict oracle PPT whenever `sigBound` is computable in plain
polynomial time on unary `n`. -/
theorem isOraclePPT_manyTimeForger (H : KeyedHashFamily) {sigBound : ℕ → ℕ}
    (hsigBound : ComputableInPolyTime sigBound encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (manyTimeForger H sigBound adversary) := by
  have := computableInPolyTime_otsParamInv H
  have := computableInPolyTime_otsParam H
  have := isOraclePPTOn_run_manyTimeHandler H hsigBound hadversary
  realize_ppt [manyTimeForger, simPkOf]

/-! ### Deterministic step replay and bounded-growth trace sampling (`tcrMultiAdversary`) -/

section MultiSimulator

/-- One recorded machine step of the many-query trace sampler. -/
@[ext]
structure TraceStep where
  /-- Fair coin bit supplied to the machine transition at this step. -/
  coin : Bool
  /-- Fresh hash key chosen when this step queries the signing oracle. -/
  hashKey : List Bool
  /-- Signature from the underlying signature scheme (or `[]` when no query occurs). -/
  ots : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Standard encoding of a `TraceStep`. -/
dec_structure encTraceStep traceStepDecoder : TraceStep where
  coin : Decoder.bool, hashKey : Decoder.bits, ots : Decoder.bits

attribute [fun_prop] encTraceStep_coin_polyTime encTraceStep_hashKey_polyTime
  encTraceStep_ots_polyTime encTraceStep_mk_polyTime

/-- Total decoder for raw `Forger` outputs `(msg, sig)`. -/
@[expose]
def msgSigDecoder : Decoder (encProd encBits encBits) :=
  sigDecoder

/-- Deterministically advance `cfg` by one `TraceStep`, truncating any query reply
`encProd encBits encBits (step.hashKey, step.ots)` to `limit` bits. -/
def replayStep {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (limit : ℕ) (cfg : FiniteConfig k Bool Control Unit)
    (step : TraceStep) : FiniteConfig k Bool Control Unit :=
  match cfg.tapes.state with
  | none => cfg
  | some state =>
    match machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols step.coin with
    | .step action symbol move => cfg.step action symbol move
    | .query () next =>
      cfg.receive () next ((encProd encBits encBits (step.hashKey, step.ots)).take limit)

/-- Replay a full `List TraceStep` from `FiniteConfig.init machine.initial word`. -/
def replayCfg {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (limit : ℕ) (word : List Bool) (trace : List TraceStep) :
    FiniteConfig k Bool Control Unit :=
  trace.foldl (replayStep machine limit) (FiniteConfig.init machine.initial word)

/-- Inspect whether `machine` issues an external query from `cfg` on fair coin `coin`, returning
`some (cfg.channels ()).1` when it does and `none` otherwise. -/
def queryOf {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Unit)
    (cfg : FiniteConfig k Bool Control Unit) (coin : Bool) : Option (List Bool) :=
  match cfg.tapes.state with
  | none => none
  | some state =>
    match machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
        cfg.answerSymbols coin with
    | .step _ _ _ => none
    | .query () _ => some (cfg.channels ()).1

private theorem computableInPolyTime_replayStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    ComputableInPolyTime
      (fun q : (ℕ × FiniteConfig k Bool Control Unit) × TraceStep =>
        replayStep machine q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encFiniteConfig) encTraceStep)
      encFiniteConfig := by
  have hcfg : ComputableInPolyTime
      (fun q : (ℕ × FiniteConfig k Bool Control Unit) × TraceStep => q.1.2)
      (encProd (encProd encUnary encFiniteConfig) encTraceStep) encFiniteConfig := by realize_ppt
  exact (computableInPolyTime_finiteConfig_cases machine hcfg (by realize_ppt) hcfg
    (fun action symbol move =>
      (ComputableInPolyTime.finiteConfig_step action symbol move).comp hcfg)
    (fun next =>
      ComputableInPolyTime.finiteConfig_receive hcfg (by realize_ppt) () next)).of_enc_eq
    fun _ => rfl

private theorem computableInPolyTime_replayCfg_raw {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List TraceStep => replayCfg machine p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList encTraceStep)))
      encFiniteConfig := by
  obtain ⟨cCfg, hcCfg⟩ := length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Unit)
  refine (ComputableInPolyTime.foldlWith_spec
    (encA := encTraceStep) (encL := encList encTraceStep) (encB := encFiniteConfig)
    (par := fun p : ℕ × List Bool × List TraceStep => p.1) (list := fun p => p.2.2)
    (init := fun p => FiniteConfig.init machine.initial p.2.1) (step := replayStep machine)
    (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.finiteConfig_init (k := k) (Oracle := Unit)
      (by realize_ppt) machine.initial)
    (computableInPolyTime_replayStep machine)
    (fun p consumed cfg => FiniteConfig.SpaceBound p.2.1.length consumed.length p.1 cfg)
    (fun p => FiniteConfig.spaceBound_init machine.initial p.2.1 p.1)
    (fun p consumed cfg item _ hinv => by
      dsimp only [replayStep]
      simp only [List.length_append, List.length_singleton]
      cases cfg.tapes.state with
      | none => exact hinv.mono le_rfl (Nat.le_succ _) le_rfl
      | some state =>
        dsimp only
        cases machine.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
            cfg.answerSymbols item.coin with
        | step action symbol move => exact hinv.step action symbol move
        | query ch next =>
          cases ch
          exact hinv.receive () next _ (List.length_take_le _ _))
    (size := fun p : ℕ × List Bool × List TraceStep =>
      cCfg * (p.2.1.length + (encList encTraceStep p.2.2).length + p.1 + 1))
    (by growth_poly)
    (fun ⟨lim, w, trace⟩ consumed cfg hpre hinv => by
      have hlenPre := hpre.length_le.trans (length_le_length_encList encTraceStep trace)
      refine (hcCfg w.length consumed.length lim cfg hinv).trans (Nat.mul_le_mul_left cCfg ?_)
      dsimp only
      omega)).1

/-- `replayCfg` is computable in plain polynomial time for every finite-control `MultiTapePTM`. -/
theorem computableInPolyTime_replayCfg_comp {k : ℕ} {Control α : Type} [Finite Control]
    {input : α ↪ List Bool}
    (machine : MultiTapePTM k Bool Control Unit)
    {limit : α → ℕ} {word : α → List Bool} {trace : α → List TraceStep}
    (hlimit : ComputableInPolyTime limit input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (htrace : ComputableInPolyTime trace input (encList encTraceStep)) :
    ComputableInPolyTime (fun a => replayCfg machine (limit a) (word a) (trace a))
      input encFiniteConfig :=
  ((hlimit.prod (hword.prod htrace)).trans
    (computableInPolyTime_replayCfg_raw machine)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_queryOf_comp {k : ℕ} {Control α : Type} [Finite Control]
    {input : α ↪ List Bool}
    (machine : MultiTapePTM k Bool Control Unit)
    {cfg : α → FiniteConfig k Bool Control Unit} {coin : α → Bool}
    (hcfg : ComputableInPolyTime cfg input encFiniteConfig)
    (hcoin : ComputableInPolyTime coin input encBool) :
    ComputableInPolyTime (fun a => queryOf machine (cfg a) (coin a))
      input (encSilentOption encBits) :=
  (computableInPolyTime_finiteConfig_cases machine hcfg hcoin (.const none)
    (fun _ _ _ => .const none)
    (fun _ =>
      (ComputableInPolyTime.optionSome encBits).comp
        (computableInPolyTime_finiteConfig_reqWord hcfg))).of_enc_eq fun _ => rfl

/-- Advance `trace` by one step under coin `b` and key `hashKey`, appending
`⟨b, hashKey, []⟩` when step `trace.length` does not query and signing
`(hashKey, H.eval n hashKey msg)` to append `⟨b, hashKey, ots⟩` when it queries `msg`. -/
noncomputable def appendTraceStep {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit)
    (n : ℕ) (otsk : List Bool) (limit : ℕ) (word : List Bool)
    (trace : List TraceStep) (b : Bool) (hashKey : List Bool) :
    ProbComp (List TraceStep) :=
  match queryOf machine (replayCfg machine limit word trace) b with
  | none => pure (trace ++ [⟨b, hashKey, []⟩])
  | some msg => do
    let ots ← S.sign otsk (otsMsg H n hashKey (H.eval n hashKey msg))
    return trace ++ [⟨b, hashKey, ots⟩]

/-- Sample one local simulation step on `trace`, appending `⟨b, k, []⟩` when step `trace.length`
does not query and `⟨b, k, ots⟩` (with `ots ← S.sign otsk (otsMsg H n k (H.eval n k msg))`) when
it queries `msg`. -/
noncomputable def sampleStep {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit)
    (n : ℕ) (otsk : List Bool) (limit : ℕ) (word : List Bool)
    (trace : List TraceStep) : ProbComp (List TraceStep) := do
  let b ← ProbComp.uniform Bool
  let hashKey ← BitString.sampleList (H.keyLen n)
  appendTraceStep S H machine n otsk limit word trace b hashKey

@[local fun_prop]
private theorem isPPTOn_appendTraceStep {k : ℕ} {Control α : Type} [Finite Control]
    {input : α ↪ List Bool}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit)
    {n : α → ℕ} {otsk : α → List Bool} {limit : α → ℕ} {word : α → List Bool}
    {trace : α → List TraceStep} {b : α → Bool} {hashKey : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hotsk : ComputableInPolyTime otsk input encBits)
    (hlimit : ComputableInPolyTime limit input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (htrace : ComputableInPolyTime trace input (encList encTraceStep))
    (hb : ComputableInPolyTime b input encBool)
    (hhashKey : ComputableInPolyTime hashKey input encBits) :
    IsPPTOn input (encList encTraceStep)
      (fun a => appendTraceStep S H machine (n a) (otsk a) (limit a) (word a)
        (trace a) (b a) (hashKey a)) := by
  have := computableInPolyTime_queryOf_comp machine
    (computableInPolyTime_replayCfg_comp machine hlimit hword htrace) hb
  realize_ppt [appendTraceStep]

private theorem exists_ots_of_mem_support_appendTraceStep {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit)
    (n : ℕ) (otsk : List Bool) (limit : ℕ) (word : List Bool)
    (trace : List TraceStep) (b : Bool) (hashKey : List Bool) {next : List TraceStep}
    (hnext : next ∈ (ProbComp.eval
      (appendTraceStep S H machine n otsk limit word trace b hashKey)).support) :
    ∃ ots, next = trace ++ [⟨b, hashKey, ots⟩] ∧
      (ots = [] ∨ ∃ msg, ots ∈ (ProbComp.eval
        (S.sign otsk (otsMsg H n hashKey (H.eval n hashKey msg)))).support) := by
  unfold appendTraceStep at hnext
  cases hq : queryOf machine (replayCfg machine limit word trace) b with
  | none =>
    supp_cases hnext [hq]
    exact ⟨[], rfl, Or.inl rfl⟩
  | some msg =>
    supp_cases hnext [hq] with ⟨ots, hots, rfl⟩
    exact ⟨ots, rfl, Or.inr ⟨msg, hots⟩⟩

@[local fun_prop]
private theorem isPPTOn_iterate_sampleStep {k : ℕ} {Control α : Type} [Finite Control]
    {input : α ↪ List Bool}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit)
    {count : α → ℕ} {n : α → ℕ} {otsk : α → List Bool}
    {limit : α → ℕ} {word : α → List Bool} {initTrace : α → List TraceStep}
    (hcount : ComputableInPolyTime count input encUnary)
    (hn : ComputableInPolyTime n input encUnary)
    (hotsk : ComputableInPolyTime otsk input encBits)
    (hlimit : ComputableInPolyTime limit input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (hinit : ComputableInPolyTime initTrace input (encList encTraceStep)) :
    IsPPTOn input (encList encTraceStep)
      (fun a => OracleComp.iterate (count a)
        (sampleStep S H machine (n a) (otsk a) (limit a) (word a)) (initTrace a)) := by
  let encSIn := encProd input (encList encTraceStep)
  have hstep : IsPPTOn encSIn (encList encTraceStep)
      (fun p => sampleStep S H machine (n p.1) (otsk p.1) (limit p.1) (word p.1) p.2) := by
    have := H.keyLen_polyTime
    realize_ppt [sampleStep]
  obtain ⟨csg, dsg, hsgLen⟩ := S.sign_ppt.length_le
  let sigGrowth (a : α) : ℕ := csg * (2 * (otsk a).length + otsParam H (n a) + 2) ^ dsg
  let growth (a : α) : ℕ := 4 * H.keyLen (n a) + 2 * sigGrowth a + 10
  have _ := (computableInPolyTime_otsParam H).comp hn
  have _ := H.keyLen_polyTime.comp hn
  refine IsPPTOn.iterateWith_of_bounded_growth hcount hinit hstep (growth := growth)
    (by growth_poly [growth, sigGrowth]) ?_
  intro a tr next hnext
  supp_cases hnext [sampleStep, BitString.eval_sampleList] with ⟨b, k, hk, hrest⟩
  have hkLen : k.length = H.keyLen (n a) := BitString.length_of_mem_support_uniformList hk
  obtain ⟨ots, rfl, hotsCases⟩ := exists_ots_of_mem_support_appendTraceStep S H machine
    (n a) (otsk a) (limit a) (word a) tr b k hrest
  have hotsLen : ots.length ≤ sigGrowth a := by
    rcases hotsCases with rfl | ⟨msg, hots⟩
    · exact Nat.zero_le _
    · have hs := hsgLen (otsk a, otsMsg H (n a) k (H.eval (n a) k msg)) ots hots
      simp only [length_encProd, encBits_apply, length_otsMsg] at hs
      exact hs.trans (Nat.mul_le_mul_left csg (Nat.pow_le_pow_left (by omega) dsg))
  rw [encList_append]
  enc_len [List.append_nil, encTraceStep_apply, List.length_singleton, hkLen, growth]

/-- Uniform polynomial upper bound on the machine clock `c * ((wordOf n otvk).length + 1) ^ d`
across all `otvk` of length at most `ckg * (otsParam H n + 1) ^ dkg`. -/
@[expose]
def fuelUpper (H : KeyedHashFamily) (ckg dkg c d n : ℕ) : ℕ :=
  c * (4 * n + ckg * (otsParam H n + 1) ^ dkg + 3) ^ d

theorem computableInPolyTime_fuelUpper (H : KeyedHashFamily) (ckg dkg c d : ℕ) :
    ComputableInPolyTime (fuelUpper H ckg dkg c d) encUnary encUnary := by
  have hM := computableInPolyTime_otsParam H
  unfold fuelUpper
  fun_prop

/-- Saved state passed from `tcrMultiAdversary.choose` to `tcrMultiAdversary.find`. -/
@[ext]
structure TcrSavedState where
  /-- Whether `choose` sampled a step slot strictly before the machine fuel limit. -/
  active : Bool
  /-- Verification and signing key pair `(pk, sk)` sampled once for this execution. -/
  keys : List Bool × List Bool
  /-- Fair coin bit pre-committed for the target query step. -/
  coinAtSlot : Bool
  /-- Remaining simulation steps after the implanted challenge hash key. -/
  remSteps : ℕ
  /-- Prefix trace simulated locally before the implanted query step. -/
  preTrace : List TraceStep
  deriving DecidableEq, Repr, Inhabited

/-- Standard encoding of `TcrSavedState`. -/
dec_structure encTcrSavedState tcrStateDecoder : TcrSavedState where
  active : Decoder.bool, keys : (Decoder.pair Decoder.bits Decoder.bits),
  coinAtSlot : Decoder.bool, remSteps : Decoder.unary, preTrace : (Decoder.list traceStepDecoder)

attribute [fun_prop] encTcrSavedState_active_polyTime encTcrSavedState_keys_polyTime
  encTcrSavedState_coinAtSlot_polyTime encTcrSavedState_remSteps_polyTime
  encTcrSavedState_preTrace_polyTime encTcrSavedState_mk_polyTime

/-- Many-query two-stage target-collision adversary against `H` ([BonehShoup2023], Theorem 13.2,
p. 534, whose proof is delegated on p. 533 to Theorem 8.14, Section 8.11.4.2, pp. 342-343):
`choose n` samples `keys ← S.keyGen (otsParam H n)` and a uniform dyadic
step index `slot ← sampleDyadicIndex (fuelUpper H ckg dkg c d n)`; when `slot < B`, it locally
simulates `slot` machine steps via `sampleStep`, draws the next step coin `b`, commits the queried
message `(queryOf machine cfg b).getD []` before `hashKey` is sampled, and saves the state; `find`
implants the external `hashKey` at step `slot`, finishes the remaining `B - 1 - slot` steps via
`sampleStep`, and outputs the forged message `m*`. -/
noncomputable def tcrMultiAdversary {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (ckg dkg c d : ℕ) :
    TargetCollisionFinder where
  choose n := do
    let keys ← S.keyGen (otsParam H n)
    let slot ← sampleDyadicIndex (fuelUpper H ckg dkg c d n)
    let word := simWordOf n keys.1
    let fuel := simFuelOf c d n keys.1
    if slot < fuel then do
      let preTrace ← OracleComp.iterate slot (sampleStep S H machine n keys.2 fuel word) []
      let b ← ProbComp.uniform Bool
      let cfg := replayCfg machine fuel word preTrace
      pure ((queryOf machine cfg b).getD [],
        encTcrSavedState ⟨true, keys, b, fuel - 1 - slot, preTrace⟩)
    else
      pure ([], encTcrSavedState ⟨false, keys, false, 0, []⟩)
  find n stateWord hashKey := do
    let saved := tcrStateDecoder.decode stateWord
    if saved.active then do
      let keys := saved.keys
      let b := saved.coinAtSlot
      let remSteps := saved.remSteps
      let preTrace := saved.preTrace
      let word := simWordOf n keys.1
      let fuel := simFuelOf c d n keys.1
      let midTrace ← appendTraceStep S H machine n keys.2 fuel word preTrace b hashKey
      let fullTrace ← OracleComp.iterate remSteps
        (sampleStep S H machine n keys.2 fuel word) midTrace
      let finalCfg := replayCfg machine fuel word fullTrace
      pure (msgSigDecoder.decode finalCfg.tapes.output).1
    else
      pure []

attribute [local fun_prop] computableInPolyTime_wordOf computableInPolyTime_fuelOf

private theorem isPPTOn_tcrMultiAdversary_choose {k : ℕ} {Control : Type} [Finite Control]
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (ckg dkg c d : ℕ) :
    IsPPTOn encUnary (encProd encBits encBits)
      (tcrMultiAdversary S H machine ckg dkg c d).choose := by
  have := computableInPolyTime_otsParam H
  have := computableInPolyTime_fuelUpper H ckg dkg c d
  have := computableInPolyTime_replayCfg_raw machine
  have := computableInPolyTime_queryOf_comp machine (input := encProd encFiniteConfig encBool)
    (cfg := Prod.fst) (coin := Prod.snd) (by realize_ppt) (by realize_ppt)
  realize_ppt [tcrMultiAdversary]

private theorem isPPTOn_tcrMultiAdversary_find {k : ℕ} {Control : Type} [Finite Control]
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (ckg dkg c d : ℕ) :
    IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨n, stateWord, hashKey⟩ =>
        (tcrMultiAdversary S H machine ckg dkg c d).find n stateWord hashKey) := by
  have := computableInPolyTime_replayCfg_raw machine
  realize_ppt [tcrMultiAdversary]

/-- Both stages of `tcrMultiAdversary` are uniformly strict PPT. -/
theorem isPPT_tcrMultiAdversary {k : ℕ} {Control : Type} [Finite Control]
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (ckg dkg c d : ℕ) :
    (tcrMultiAdversary S H machine ckg dkg c d).IsPPT where
  choose := isPPTOn_tcrMultiAdversary_choose S H machine ckg dkg c d
  find := isPPTOn_tcrMultiAdversary_find S H machine ckg dkg c d

/-! ### Exact trace coupling and Boneh–Shoup Theorem 13.2 security proof -/

/-- Enriched signing oracle recording every `(queriedMsg, freshHashKey)` pair in reverse
chronological order. -/
private noncomputable def pairSigningOracle (S : SignatureScheme) (H : KeyedHashFamily)
    (n : ℕ) (otsk : List Bool) (request : Unit × List Bool)
    (pairs : List (List Bool × List Bool)) :
    PMF (List Bool × List (List Bool × List Bool)) := do
  let k ← BitString.uniformList (H.keyLen n)
  (ProbComp.eval (S.sign otsk (otsMsg H n k (H.eval n k request.2)))).map fun ots =>
    (encProd encBits encBits (k, ots), (request.2, k) :: pairs)

/-- Deterministic step accumulating both `FiniteConfig` and `(msg, hashKey)` query pairs. -/
private def replayPairStep {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (limit : ℕ)
    (acc : FiniteConfig k Bool Control Unit × List (List Bool × List Bool))
    (step : TraceStep) :
    FiniteConfig k Bool Control Unit × List (List Bool × List Bool) :=
  (replayStep machine limit acc.1 step,
    match queryOf machine acc.1 step.coin with
    | none => acc.2
    | some msg => (msg, step.hashKey) :: acc.2)

private theorem replayPairStep_fst {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (limit : ℕ)
    (cfg : FiniteConfig k Bool Control Unit)
    (pairs : List (List Bool × List Bool)) (trace : List TraceStep) :
    (trace.foldl (replayPairStep machine limit) (cfg, pairs)).1 =
      trace.foldl (replayStep machine limit) cfg := by
  induction trace generalizing cfg pairs with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

private theorem iterate_finiteStep_pairSigningOracle {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit)
    (n : ℕ) (otsk : List Bool) (limit : ℕ) (word : List Bool) (steps : ℕ) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
        (pairSigningOracle S H n otsk))
      (OracleComp.iterate steps
        (machine.finiteStep
          (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
          (fun op req => List.take limit <$> ProbOracleComp.query (op, req)))
        (FiniteConfig.init machine.initial word))).run [] =
    (ProbComp.eval (OracleComp.iterate steps
      (sampleStep S H machine n otsk limit word) [])).map fun trace =>
        trace.foldl (replayPairStep machine limit)
          (FiniteConfig.init machine.initial word, []) := by
  induction steps with
  | zero =>
    simp only [OracleComp.iterate_zero, ProbComp.eval_pure, List.foldl_nil, runWith_norm, pmf_norm]
  | succ steps ih =>
    rw [OracleComp.iterate_succ, OracleComp.interpret_bind, StateT.run_bind,
      Probability.PMF.monad_bind_eq_bind, ih,
      OracleComp.iterate_succ, ProbComp.eval_bind, PMF.map_bind, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun trace _ => ?_
    dsimp only [Function.comp_def]
    generalize haccEq : trace.foldl (replayPairStep machine limit)
      (FiniteConfig.init machine.initial word, []) = acc
    have hcfg : acc.1 = replayCfg machine limit word trace :=
      haccEq ▸ replayPairStep_fst machine limit _ [] trace
    simp only [sampleStep, appendTraceStep, ← hcfg]
    cases hs : acc.1.tapes.state with
    | none =>
      simp only [finiteStep, queryOf, hs, replayPairStep, replayStep, List.foldl_append,
        List.foldl_cons, List.foldl_nil, haccEq, ProbComp.eval_uniform, BitString.eval_sampleList,
        PMF.bind_const, runWith_norm, pmf_norm]
    | some state =>
      simp only [finiteStep, queryOf, hs, bind_map_left, OracleComp.interpret_bind, StateT.run_bind,
        ProbOracleComp.run_interpret_sample, ProbComp.eval_uniform, BitString.eval_sampleList,
        pmf_norm]
      congr 1
      funext bit
      cases htr : machine.tr state acc.1.tapes.inputSymbol acc.1.tapes.workTapeSymbols
          acc.1.answerSymbols bit with
      | step action symbol move =>
        simp only [replayPairStep, replayStep, queryOf, hs, htr, List.foldl_append,
          List.foldl_cons, List.foldl_nil, haccEq, PMF.bind_const, runWith_norm, pmf_norm]
      | query ch next =>
        cases ch
        simp only [replayPairStep, replayStep, queryOf, hs, htr, List.foldl_append,
          List.foldl_cons, List.foldl_nil, haccEq, pairSigningOracle, _root_.PMF.map,
          runWith_norm, pmf_norm]

private theorem mem_support_iterate_sampleStep_props {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit)
    (n : ℕ) (otsk : List Bool) (limit : ℕ) (word : List Bool)
    (count : ℕ) (init : List TraceStep) {trace : List TraceStep}
    (h : trace ∈ (ProbComp.eval
      (OracleComp.iterate count (sampleStep S H machine n otsk limit word) init)).support) :
    init <+: trace ∧ trace.length = init.length + count ∧
      ((∀ item ∈ init, item.hashKey.length = H.keyLen n) →
        ∀ item ∈ trace, item.hashKey.length = H.keyLen n) := by
  refine ProbComp.iterate_invariant count (sampleStep S H machine n otsk limit word) init
    (fun i tr => init <+: tr ∧ tr.length = init.length + i ∧
      ((∀ item ∈ init, item.hashKey.length = H.keyLen n) →
        ∀ item ∈ tr, item.hashKey.length = H.keyLen n))
    ⟨List.prefix_refl init, Nat.add_zero _, id⟩
    (fun _ _ tr ⟨hpre, hlen, hkeys⟩ _ hnext => ?_) trace h
  supp_cases hnext [sampleStep, BitString.eval_sampleList] with ⟨b, hashKey, hk, hrest⟩
  obtain ⟨_, rfl, _⟩ := exists_ots_of_mem_support_appendTraceStep S H machine
    n otsk limit word tr b hashKey hrest
  refine ⟨hpre.trans (List.prefix_append tr _), by simp [hlen, Nat.add_assoc], fun h0 item hi => ?_⟩
  rcases List.mem_append.mp hi with htr | hsing
  · exact hkeys h0 item htr
  · rw [List.mem_singleton.mp hsing]
    exact BitString.length_of_mem_support_uniformList hk

private theorem exists_slot_of_mem_replayPairs {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (limit : ℕ) (word : List Bool)
    (trace : List TraceStep) {mJ kJ : List Bool}
    (hmem : (mJ, kJ) ∈
      (trace.foldl (replayPairStep machine limit)
        (FiniteConfig.init machine.initial word, [])).2) :
    ∃ j < trace.length,
      let stepJ := trace.getD j ⟨false, [], []⟩
      queryOf machine (replayCfg machine limit word (trace.take j)) stepJ.coin = some mJ ∧
        stepJ.hashKey = kJ := by
  induction trace using List.reverseRecOn with
  | nil => simp at hmem
  | append_singleton pre item ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, replayPairStep] at hmem
    rw [show (pre.foldl (replayPairStep machine limit)
        (FiniteConfig.init machine.initial word, [])).1 = replayCfg machine limit word pre from
      replayPairStep_fst machine limit _ [] pre] at hmem
    have hstep : (queryOf machine (replayCfg machine limit word pre) item.coin = some mJ ∧
        item.hashKey = kJ) ∨
        (mJ, kJ) ∈ (pre.foldl (replayPairStep machine limit)
          (FiniteConfig.init machine.initial word, [])).2 := by
      cases hq : queryOf machine (replayCfg machine limit word pre) item.coin with
      | none =>
        rw [hq] at hmem
        exact Or.inr hmem
      | some msg =>
        rw [hq, List.mem_cons, Prod.mk.injEq] at hmem
        exact hmem.imp_left fun ⟨hm, hk⟩ => ⟨congrArg some hm.symm, hk.symm⟩
    rcases hstep with ⟨hq, hk⟩ | hold
    · refine ⟨pre.length, by simp, ?_⟩
      simpa [List.getD_eq_getElem?_getD] using ⟨hq, hk⟩
    · obtain ⟨j, hj, hq, hk⟩ := ih hold
      refine ⟨j, Nat.lt_trans hj (by simp), ?_⟩
      simpa [List.take_append_of_le_length hj.le, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hj] using ⟨hq, hk⟩

private noncomputable def traceSamplePMF {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (c d n : ℕ) :
    PMF ((List Bool × List Bool) × List TraceStep) := do
  let keys ← ProbComp.eval (S.keyGen (otsParam H n))
  (ProbComp.eval (OracleComp.iterate (simFuelOf c d n keys.1)
    (sampleStep S H machine n keys.2 (simFuelOf c d n keys.1) (simWordOf n keys.1)) [])).map
    fun trace => (keys, trace)

private def winTcrAt {k : ℕ} {Control : Type}
    (H : KeyedHashFamily) (machine : MultiTapePTM k Bool Control Unit)
    (c d n slot : ℕ) (sample : (List Bool × List Bool) × List TraceStep) : Bool :=
  let keys := sample.1
  let trace := sample.2
  let B := simFuelOf c d n keys.1
  decide (slot < B) &&
    let stepJ := trace.getD slot ⟨false, [], []⟩
    let cfgJ := replayCfg machine B (simWordOf n keys.1) (trace.take slot)
    match queryOf machine cfgJ stepJ.coin with
    | none => false
    | some mJ =>
      let finalCfg := replayCfg machine B (simWordOf n keys.1) trace
      let mOut := (msgSigDecoder.decode finalCfg.tapes.output).1
      isCollision (H.eval n) (fun _ _ => true) n stepJ.hashKey mJ mOut

private noncomputable def tcrSlotTrial {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (c d n slot : ℕ) : Game := do
  let keys ← ProbComp.eval (S.keyGen (otsParam H n))
  let B := simFuelOf c d n keys.1
  let word := simWordOf n keys.1
  if slot < B then
    let preTrace ← ProbComp.eval (OracleComp.iterate slot
      (sampleStep S H machine n keys.2 B word) [])
    let b ← PMF.uniformOfFintype Bool
    let cfg := replayCfg machine B word preTrace
    let mTarget := (queryOf machine cfg b).getD []
    let kStar ← BitString.uniformList (H.keyLen n)
    let midTrace ← ProbComp.eval (appendTraceStep S H machine n keys.2 B word preTrace b kStar)
    (ProbComp.eval (OracleComp.iterate (B - 1 - slot)
      (sampleStep S H machine n keys.2 B word) midTrace)).map fun fullTrace =>
        let finalCfg := replayCfg machine B word fullTrace
        let mOut := (msgSigDecoder.decode finalCfg.tapes.output).1
        isCollision (H.eval n) (fun _ _ => true) n kStar mTarget mOut
  else
    (BitString.uniformList (H.keyLen n)).map fun kStar =>
      isCollision (H.eval n) (fun _ _ => true) n kStar [] []

private theorem eval_targetCollisionGame_tcrMultiAdversary {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (ckg dkg c d n : ℕ) :
    have : NeZero (dyadicSize (fuelUpper H ckg dkg c d n)) := ⟨(dyadicSize_pos _).ne'⟩
    ProbComp.eval
      (targetCollisionGame H.keyLen H.eval (fun _ _ => true)
        (tcrMultiAdversary S H machine ckg dkg c d) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (fuelUpper H ckg dkg c d n)))).bind fun i =>
        tcrSlotTrial S H machine c d n i.val := by
  intro _
  simp only [targetCollisionGame, tcrMultiAdversary, tcrSlotTrial, simFuelOf, simWordOf, simPkOf,
    eval_sampleDyadicIndex, BitString.eval_sampleList, pmf_norm]
  peel_binds keys i
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte, ProbComp.eval_uniform, tcrStateDecoder.decode_enc,
      _root_.PMF.map, pmf_norm]
  · simp only [hlt, ↓reduceIte, tcrStateDecoder.decode_enc, Bool.false_eq_true,
      _root_.PMF.map, pmf_norm]

private theorem winTcrAt_apply_true_le_trial {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (c d n slot : ℕ) :
    ((traceSamplePMF S H machine c d n).map (winTcrAt H machine c d n slot)) true ≤
      (tcrSlotTrial S H machine c d n slot) true := by
  simp only [traceSamplePMF, tcrSlotTrial, PMF.monad_bind_eq_bind, PMF.map_bind]
  refine PMF.bind_apply_mono_on_support _ true fun keys _ => ?_
  set B := simFuelOf c d n keys.1
  set word := simWordOf n keys.1
  let stepFn := sampleStep S H machine n keys.2 B word
  by_cases hlt : slot < B
  · simp only [hlt, ↓reduceIte, PMF.map_comp, Function.comp_def]
    nth_rw 1 [show B = slot + 1 + (B - 1 - slot) by omega]
    rw [OracleComp.iterate_add, OracleComp.iterate_succ]
    simp only [sampleStep, ProbComp.eval_bind, ProbComp.eval_uniform,
      BitString.eval_sampleList, PMF.map_bind, PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ true fun preTrace hpreSupp => ?_
    have hpreLen : preTrace.length = slot := by
      simpa using (mem_support_iterate_sampleStep_props S H machine n keys.2 B word
        slot [] hpreSupp).2.1
    refine PMF.bind_apply_mono_on_support _ true fun b _ => ?_
    refine PMF.bind_apply_mono_on_support _ true fun kStar _ => ?_
    refine PMF.bind_apply_mono_on_support _ true fun midTrace hmidSupp => ?_
    refine PMF.map_true_mono _ fun fullTrace hfullSupp hwin => ?_
    obtain ⟨postTrace, rfl⟩ :=
      (mem_support_iterate_sampleStep_props S H machine n keys.2 B word
        (B - 1 - slot) midTrace hfullSupp).1
    obtain ⟨ots, rfl, _⟩ := exists_ots_of_mem_support_appendTraceStep S H machine
      n keys.2 B word preTrace b kStar hmidSupp
    dsimp only [winTcrAt, B, word] at hlt hwin ⊢
    rw [← hpreLen] at hlt
    simp only [decide_eq_true hlt, Bool.true_and, List.append_assoc, List.singleton_append,
      ← hpreLen, List.take_left, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl,
      Nat.sub_self, List.getElem?_cons_zero] at hwin ⊢
    cases hq : queryOf machine
        (replayCfg machine (simFuelOf c d n keys.1) (simWordOf n keys.1) preTrace) b with
    | none => simp [hq] at hwin
    | some mJ => simpa only [hq, Option.getD_some] using hwin
  · dsimp only [B] at hlt
    simp [hlt, PMF.map_comp, PMF.map_apply, winTcrAt]

end MultiSimulator

/-! ### Concrete and asymptotic security theorems ([BonehShoup2023], Theorem 13.2) -/

private def replayWinOf {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Unit) (c d n : ℕ)
    (keys : List Bool × List Bool) (trace : List TraceStep) :
    (List Bool × List Bool) × List (List Bool × List Bool) :=
  let res := trace.foldl (replayPairStep machine (simFuelOf c d n keys.1))
    (FiniteConfig.init machine.initial (simWordOf n keys.1), [])
  (msgSigDecoder.decode res.1.tapes.output, res.2)

private def winWordGame {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (c d n : ℕ)
    (sample : (List Bool × List Bool) × List TraceStep) : Bool :=
  let (msig, pairs) := replayWinOf machine c d n sample.1 sample.2
  !(pairs.map Prod.fst).contains msig.1 &&
    verify S H (simPkOf n sample.1.1) 0 msig.1 msig.2

private def winSigGame {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (c d n : ℕ)
    (sample : (List Bool × List Bool) × List TraceStep) : Bool :=
  let (msig, pairs) := replayWinOf machine c d n sample.1 sample.2
  let parsed := sigDecoder.decode msig.2
  let MStar := otsMsg H n parsed.1 (H.eval n parsed.1 msig.1)
  let queriedS := pairs.map fun p => otsMsg H n p.2 (H.eval n p.2 p.1)
  (MStar.length == otsParam H n) && !queriedS.contains MStar &&
    S.verify sample.1.1 MStar parsed.2

private theorem runWith_pairSigningOracle_eq_map {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily) (adversary : Forger)
    (machine : MultiTapePTM k Bool Control Unit) (c d n : ℕ)
    (hmachine : ∀ (input : ℕ × List Bool) (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
          ((encProd encBits encBits) <$> adversary input.1 input.2)).run s =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
          (machine.runOracle (c * ((encProd encUnary encBits input).length + 1) ^ d)
            (encProd encUnary encBits input))).run s)
    (keys : List Bool × List Bool) :
    ProbOracleComp.runWith (pairSigningOracle S H n keys.2)
      (adversary n (simPkOf n keys.1)) [] =
    (ProbComp.eval (OracleComp.iterate (simFuelOf c d n keys.1)
      (sampleStep S H machine n keys.2 (simFuelOf c d n keys.1) (simWordOf n keys.1)) [])).map
      (replayWinOf machine c d n keys) := by
  have hdecode : adversary n (simPkOf n keys.1) =
      msgSigDecoder.decode <$> ((encProd encBits encBits) <$> adversary n (simPkOf n keys.1)) := by
    simp only [Functor.map_map, msgSigDecoder.decode_enc]
    exact (id_map _).symm
  rw [ProbOracleComp.runWith_eq_run_interpret, hdecode, OracleComp.interpret_map,
    StateT.run_map, _root_.PMF.monad_map_eq_map, hmachine (n, simPkOf n keys.1) _ _ []]
  erw [← machine.finiteRunFrom_take_runOracle (simFuelOf c d n keys.1) (simWordOf n keys.1)]
  simp only [finiteRunFrom, OracleComp.interpret_map, StateT.run_map,
    _root_.PMF.monad_map_eq_map, PMF.map_comp]
  rw [iterate_finiteStep_pairSigningOracle, PMF.map_comp]
  rfl

private theorem winWordGame_imp_winSigGame_or_winTcrAt {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (machine : MultiTapePTM k Bool Control Unit) (ckg dkg c d n : ℕ)
    (hpkBound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support →
      pk.length ≤ ckg * (otsParam H n + 1) ^ dkg)
    {sample : (List Bool × List Bool) × List TraceStep}
    (hsupp : sample ∈ (traceSamplePMF S H machine c d n).support)
    (hwin : winWordGame S H machine c d n sample = true) :
    winSigGame S H machine c d n sample = true ∨
      ∃ i : Fin (dyadicSize (fuelUpper H ckg dkg c d n)),
        winTcrAt H machine c d n i.val sample = true := by
  rcases sample with ⟨_, _⟩
  supp_cases hsupp [traceSamplePMF] with ⟨keys, hkeys, trace, htrace, rfl, rfl⟩
  have hpkLen := hpkBound keys.1 keys.2 hkeys
  have hfuelLtD : simFuelOf c d n keys.1 < dyadicSize (fuelUpper H ckg dkg c d n) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (Nat.pow_le_pow_left
      (by enc_len [simWordOf, simPkOf]) d)) (lt_dyadicSize _)
  have hprops := mem_support_iterate_sampleStep_props S H machine n keys.2
    (simFuelOf c d n keys.1) (simWordOf n keys.1) (simFuelOf c d n keys.1) [] htrace
  have htraceLen : trace.length = simFuelOf c d n keys.1 := by simpa using hprops.2.1
  let res := trace.foldl (replayPairStep machine (simFuelOf c d n keys.1))
    (FiniteConfig.init machine.initial (simWordOf n keys.1), [])
  let msig := msgSigDecoder.decode res.1.tapes.output
  let parsed := sigDecoder.decode msig.2
  let MStar := otsMsg H n parsed.1 (H.eval n parsed.1 msig.1)
  let queriedS := res.2.map fun p => otsMsg H n p.2 (H.eval n p.2 p.1)
  simp only [winWordGame, replayWinOf, verify, simPkOf, keyDecoder.decode_enc,
    Bool.and_eq_true, Bool.not_eq_true', beq_self_eq_true, Bool.true_and, Bool.and_assoc,
    beq_iff_eq] at hwin
  obtain ⟨hnotQueried, -, hkStarLen, hverifyS⟩ := hwin
  by_cases hMemS : MStar ∈ queriedS
  · right
    obtain ⟨⟨mJ, kJ⟩, hpMem, hMEq⟩ := List.mem_map.mp hMemS
    obtain ⟨j, hjLt, hqJ, hkJEq⟩ := exists_slot_of_mem_replayPairs machine
      (simFuelOf c d n keys.1) (simWordOf n keys.1) trace hpMem
    have hjFuel : j < simFuelOf c d n keys.1 := hjLt.trans_eq htraceLen
    have hkJLen : kJ.length = H.keyLen n := by
      rw [← hkJEq, List.getD_eq_getElem _ _ hjLt]
      exact hprops.2.2 (by simp) _ (List.getElem_mem hjLt)
    obtain ⟨hkEq, hdEq⟩ := otsMsg_inj H hkJLen (H.length_eq n kJ mJ hkJLen)
      hkStarLen (H.length_eq n parsed.1 msig.1 hkStarLen) hMEq
    rw [← hkEq] at hdEq
    refine ⟨⟨j, hjFuel.trans hfuelLtD⟩, ?_⟩
    have hresFst : res.1 = replayCfg machine (simFuelOf c d n keys.1) (simWordOf n keys.1) trace :=
      replayPairStep_fst machine _ _ [] trace
    simp only [winTcrAt, decide_eq_true hjFuel, Bool.true_and, hqJ, hkJEq, ← hresFst,
      isCollision]
    dsimp only [msig] at hdEq
    simp only [hdEq, beq_self_eq_true, Bool.and_true, bne_iff_ne]
    intro hEq
    exact Bool.false_ne_true
      (hnotQueried.symm.trans (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(mJ, kJ), hpMem, hEq⟩)))
  · left
    simp only [winSigGame, replayWinOf, length_otsMsg, beq_self_eq_true, Bool.true_and,
      Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨Bool.eq_false_iff.mpr (mt List.contains_iff_mem.mp hMemS), hverifyS⟩

/-- **Concrete security bound for `TCRSignature.wordScheme` with an explicit realizing machine**
([BonehShoup2023], Section 13.2.1, Theorem 13.2, p. 534): at every security parameter `n`, the
adaptive EUF-CMA forging probability against `wordScheme S H` on unrestricted `List Bool` messages
is at most the `SignatureScheme.eufCmaGame` forging probability of `manyTimeForger` against `S` at
`otsParam H n` plus `dyadicSize (fuelUpper H ckg dkg c d n)` times the target-collision probability
of `tcrMultiAdversary` against `H` at `n`. -/
theorem succProbability_wordScheme_eufCmaGame_le_of_machine {k : ℕ} {Control : Type}
    (S : SignatureScheme) (H : KeyedHashFamily)
    (ckg dkg : ℕ)
    (hpkBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support →
      pk.length ≤ ckg * (otsParam H n + 1) ^ dkg)
    (sigBound : ℕ → ℕ)
    (hsigBound : ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen (otsParam H n))).support →
      ∀ msg, msg.length = otsParam H n →
      ∀ ots ∈ (ProbComp.eval (S.sign sk msg)).support, ots.length ≤ sigBound n)
    (adversary : Forger)
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hmachine : ∀ (input : ℕ × List Bool) (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
          ((encProd encBits encBits) <$> adversary input.1 input.2)).run s =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) oracle)
          (machine.runOracle
            (c * ((encProd encUnary encBits input).length + 1) ^ d)
            (encProd encUnary encBits input))).run s)
    (n : ℕ) :
    Game.succProbability (ProbComp.eval ((wordScheme S H).eufCmaGame adversary n)) ≤
      Game.succProbability
        (ProbComp.eval (S.eufCmaGame (manyTimeForger H sigBound adversary) (otsParam H n))) +
      (dyadicSize (fuelUpper H ckg dkg c d n) : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval
            (targetCollisionGame H.keyLen H.eval (fun _ _ => true)
              (tcrMultiAdversary S H machine ckg dkg c d) n)) := by
  let D : ℕ := dyadicSize (fuelUpper H ckg dkg c d n)
  have hDpos : 0 < D := dyadicSize_pos _
  have : NeZero D := ⟨hDpos.ne'⟩
  let μ := traceSamplePMF S H machine c d n
  have hrun := runWith_pairSigningOracle_eq_map S H adversary machine c d n hmachine
  have hwordEq : ProbComp.eval ((wordScheme S H).eufCmaGame adversary n) =
      μ.map (winWordGame S H machine c d n) := by
    simp only [WordSignatureScheme.eufCmaGame, wordScheme_keyGen, wordScheme_verify, keyGen,
      μ, traceSamplePMF, runWith_norm, pmf_norm]
    peel_binds keys
    have hsim := ProbOracleComp.runWith_map_state (pairSigningOracle S H n keys.2)
      (fun q s => ProbComp.eval ((wordScheme S H).signingOracle (simPkOf n keys.2) q s))
      (List.map Prod.fst) (fun ⟨⟨⟩, msg⟩ pairs => by
        simp only [pairSigningOracle, WordSignatureScheme.signingOracle,
          SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, wordScheme_sign, sign,
          simPkOf, keyDecoder.decode_enc, ↓reduceIte, BitString.eval_sampleList, List.map_cons,
          _root_.PMF.map, pmf_norm])
      (adversary n (simPkOf n keys.1)) []
    have hrk := hrun keys
    simp only [List.map_nil, simPkOf] at hsim hrk
    rw [← hsim, hrk]
    simp only [_root_.PMF.map, winWordGame, replayWinOf, simPkOf, pmf_norm]
  have hsigEq : ProbComp.eval (S.eufCmaGame (manyTimeForger H sigBound adversary) (otsParam H n)) =
      μ.map (winSigGame S H machine c d n) := by
    simp only [SignatureScheme.eufCmaGame, manyTimeForger, simPkOf, otsParamInv_otsParam,
      ↓reduceIte, μ, traceSamplePMF, runWith_norm, pmf_norm]
    peel_binds keys
    have hsim := ProbOracleComp.runWith_map_state (pairSigningOracle S H n keys.2)
      (fun q (st : Unit × List (List Bool)) =>
        (ProbOracleComp.runWith
          (fun req s => ProbComp.eval (S.signingOracle (otsParam H n) keys.2 req s))
          (StateT.run (manyTimeHandler H sigBound n q) st.1) st.2).map
          fun p => (p.1.1, p.1.2, p.2))
      (fun ps : List (List Bool × List Bool) =>
        ((), ps.map fun p => otsMsg H n p.2 (H.eval n p.2 p.1)))
      (fun ⟨⟨⟩, msg⟩ pairs => by
        change _ = (ProbOracleComp.runWith _ (manyTimeHandler H sigBound n ((), msg) ()) _).map
          fun p => (p.1.1, p.1.2, p.2)
        simp only [manyTimeHandler, SignatureScheme.signingOracle, SignatureScheme.signingOracleOn,
          length_otsMsg, beq_self_eq_true, ↓reduceIte, pairSigningOracle, BitString.eval_sampleList,
          List.map_cons, _root_.PMF.map, runWith_norm, pmf_norm]
        peel_binds hashKey ots
        rw [List.take_of_length_le (hsigBound n keys.1 keys.2 keys_mem
          (otsMsg H n hashKey (H.eval n hashKey msg)) (length_otsMsg H n hashKey _) ots ots_mem)])
      (adversary n (simPkOf n keys.1)) []
    have hrk := hrun keys
    simp only [List.map_nil, simPkOf] at hsim hrk
    rw [← hsim, hrk]
    simp only [_root_.PMF.map, winSigGame, replayWinOf, otsForgeryOf, pmf_norm]
  rw [hwordEq, hsigEq, eval_targetCollisionGame_tcrMultiAdversary S H machine ckg dkg c d n,
    Game.succProbability_uniform, Fintype.card_fin,
    mul_div_cancel₀ _ (show (D : ℝ≥0) ≠ 0 by exact_mod_cast hDpos.ne')]
  ennreal_to_nnreal [Game.succProbability] using
    (PMF.map_true_le_add μ
      (B := fun x => decide (∃ i : Fin D, winTcrAt H machine c d n i.val x = true))
      fun _ hsupp hw => (winWordGame_imp_winSigGame_or_winTcrAt S H machine ckg dkg c d n
        (hpkBound n) hsupp hw).imp_right fun ⟨i, hi⟩ => decide_eq_true ⟨i, hi⟩).trans
      (add_le_add le_rfl ((PMF.map_true_le_sum μ Finset.univ fun _ _ hx =>
        Exists.elim (of_decide_eq_true hx) fun i hi => ⟨i, Finset.mem_univ i, hi⟩).trans
        (Finset.sum_le_sum fun i _ => winTcrAt_apply_true_le_trial S H machine c d n i.val)))

/-- **Existential many-query reduction for `TCRSignature.wordScheme`** ([BonehShoup2023], Section
13.2.1, Theorem 13.2, p. 534): every strict oracle-PPT forger `adversary` against
`wordScheme S H` induces a strict oracle-PPT forger `sigForger` against `S`, a strict PPT
two-stage `TargetCollisionFinder` `tcrAdv` against `H`, and a `PolynomiallyBounded` loss schedule
`loss` bounding `adversary`'s forging probability at every security parameter `n`. -/
theorem exists_reduction_wordScheme_eufCmaGame_le (S : SignatureScheme) (H : KeyedHashFamily)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    ∃ (sigForger : Forger) (tcrAdv : TargetCollisionFinder) (loss : ℕ → ℕ),
      IsOraclePPT (encProd encBits encBits) sigForger ∧
      tcrAdv.IsPPT ∧
      PolynomiallyBounded loss ∧
      ∀ n, Game.succProbability (ProbComp.eval ((wordScheme S H).eufCmaGame adversary n)) ≤
        Game.succProbability (ProbComp.eval (S.eufCmaGame sigForger (otsParam H n))) +
          (loss n : ℝ≥0) *
            Game.succProbability
              (ProbComp.eval
                (targetCollisionGame H.keyLen H.eval (fun _ _ => true) tcrAdv n)) := by
  obtain ⟨k, Control, hfinite, machine, c, d, hmachine⟩ := hadversary.on.exists_halting_polyClock
  obtain ⟨ckg, dkg, sigBound, hsigBoundPoly, hpkBoundLe, hsigBoundLe⟩ := exists_ots_bounds S H
  exact ⟨manyTimeForger H sigBound adversary,
    tcrMultiAdversary S H machine ckg dkg c d,
    fun n => dyadicSize (fuelUpper H ckg dkg c d n),
    isOraclePPT_manyTimeForger H hsigBoundPoly hadversary,
    isPPT_tcrMultiAdversary S H machine ckg dkg c d,
    (ComputableInPolyTime.unary_dyadicSize.comp
      (computableInPolyTime_fuelUpper H ckg dkg c d)).polynomiallyBounded,
    succProbability_wordScheme_eufCmaGame_le_of_machine S H ckg dkg
      (fun n pk sk h => hpkBoundLe n (pk, sk) h) sigBound
      (fun n pk sk h => hsigBoundLe n (pk, sk) h) adversary machine c d
      fun input State oracle s => by
        simpa only [← ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_map] using
          (hmachine input State oracle s).1⟩

end TCRSignature

/-- **Boneh–Shoup Theorem 13.2** ([BonehShoup2023], Section 13.2.1, p. 534): if `S` is a secure
signature scheme (`EUFCMA`) and `H` is target collision resistant, then the derived scheme
`TCRSignature.wordScheme S H` of construction `(13.2)` (p. 533) is a secure signature scheme, here
on messages of any length.

`S` is a `SignatureScheme`, whose message space at security parameter `p` is the `p`-bit words.
The source's `S` signs the pairs `(r, h)` of `K_H × T` at the same security parameter. Here, at
parameter `n`, the derived scheme runs `S` at the parameter `otsParam H n` (injective, computable
in polynomial time and above `H.keyLen n + H.digestLen n`) on the `otsParam H n`-bit word
`otsMsg H n r h`: `r`, then `h`, then zero padding. So the premise `S.EUFCMA` is Attack Game 13.1
for `S` on all `otsParam H n`-bit words, which contain the encoded pairs, and the bound at `n` uses
the advantage against `S` at `otsParam H n`, which is negligible in `n` since `otsParam H n ≥ n`
(`TCRSignature.negligible_comp_otsParam`). The keys of the derived scheme also carry `n`; its
signature is `(r, σ)`, and verification checks canonical framing of the public key and signature
and that `r` has `H.keyLen n` bits.

`H.TargetCollisionResistant` is Attack Game 8.5 and Definition 8.7 (pp. 337–338) with every word a
message, and the conclusion is Attack Game 13.1 on every word: security on every message space of
polynomially bounded word length at once. Adversaries are uniform strict (oracle) PPT machines.
`TCRSignature.exists_reduction_wordScheme_eufCmaGame_le` gives the certified reductions and the
bound, with a polynomially bounded loss in place of the source's factor `Q`. -/
theorem SignatureScheme.EUFCMA.eufCMA_wordScheme
    {S : SignatureScheme} (hS : S.EUFCMA)
    {H : KeyedHashFamily} (hH : H.TargetCollisionResistant) :
    (TCRSignature.wordScheme S H).EUFCMA := by
  refine WordSignatureScheme.EUFCMA.of_negligible fun adversary hadversary => ?_
  obtain ⟨sigForger, tcrAdv, loss, hsigPPT, htcrPPT, hlossPoly, hbound⟩ :=
    TCRSignature.exists_reduction_wordScheme_eufCmaGame_le S H hadversary
  have := TCRSignature.negligible_comp_otsParam (hS.negligible sigForger hsigPPT) H
  have := hH.negligible tcrAdv htcrPPT
  negligible using hbound

/-- Any `EUFCMA`-secure `WordSignatureScheme` implies the existence of a uniform `OneWay`
function. -/
theorem WordSignatureScheme.EUFCMA.exists_oneWay {S : WordSignatureScheme} (hS : S.EUFCMA) :
    ∃ f, OneWay f :=
  hS.toSignatureScheme.exists_oneWay

/-- Step toward the signatures of [NaorYung1989], Section 4, for messages of any length, not the
cited result: no inspection of the primary source is recorded (`manual/sources.md` lists the
authors' manuscript without a check), so this statement has not been checked against it (#5293).
[BonehShoup2023], Sections 13.2.1 and 14.6, give the route but state no theorem of this form.

Any uniform `OneWay` function and any unrestricted target collision-resistant `KeyedHashFamily`
yield a stateless many-time `WordSignatureScheme` satisfying `EUFCMA` on all `List Bool`
messages. -/
theorem OneWay.exists_wordEUFCMA_of_targetCollisionResistant
    {f : List Bool → List Bool} (hf : OneWay f)
    {H : KeyedHashFamily} (hH : H.TargetCollisionResistant) :
    ∃ W : WordSignatureScheme, W.EUFCMA := by
  obtain ⟨S, hS⟩ := hf.exists_eufCMA_of_targetCollisionResistant hH
  exact ⟨TCRSignature.wordScheme S H, hS.eufCMA_wordScheme hH⟩

/-- Step toward the Naor–Yung signature theorem ([NaorYung1989], Theorem 2 / Section 4), for
messages of any length, not the cited result: no inspection of the primary source is recorded
(`manual/sources.md` lists the authors' manuscript without a check), so this statement has not been
checked against it (#5293).

Every one-way permutation implies the existence of a stateless many-time `EUFCMA`-secure
`WordSignatureScheme` on arbitrary-length `List Bool` messages; the extension to all lengths is
[BonehShoup2023], Theorem 13.2 (`SignatureScheme.EUFCMA.eufCMA_wordScheme`). -/
theorem OneWayPermutation.exists_wordEUFCMA
    {f : List Bool → List Bool} (hf : OneWayPermutation f) :
    ∃ W : WordSignatureScheme, W.EUFCMA := by
  obtain ⟨H, hH⟩ := hf.exists_targetCollisionResistant_keyedHashFamily
  exact hf.oneWay.exists_wordEUFCMA_of_targetCollisionResistant hH

end Cslib.Crypto
