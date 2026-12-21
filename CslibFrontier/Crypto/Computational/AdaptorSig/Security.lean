/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.AdaptorSig.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.EncodedROM
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Restricted random-oracle hardness results for word-level Schnorr adaptor signatures

This module proves two restricted asymptotic random-oracle hardness results for the word-level
Schnorr adaptor signature operations in `CslibFrontier.Crypto.Computational.AdaptorSig.Scheme`
under the standard discrete-logarithm assumption `PrimeOrderGroupFamily.DiscreteLog`, with zero
new hardness assumptions:

1. **Known-witness signing-only pre-signature unforgeability
   (`DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor`)**: given `(d, pk)` and adaptive access
   only to standard `Sign` and `H` oracles (no `PreSign` oracle), every uniform oracle-PPT forger
   wins `knownWitnessPreSigEufCmaGame` — outputting a fresh `(msg, stmt, wit, preSig)` passing
   `schnorrPreVerify` and `schnorrCommitBits (d, wit) = stmt` — with negligible probability, via a
   direct uniform oracle-PPT reduction `knownWitnessPreSigToSigForger` to
   `DiscreteLog.eufCma_schnorrNativeROMScheme`.
2. **Hardness of witness-free committed adaptation under a random challenge statement
   (`DiscreteLog.witnessFreeAdapt_schnorrAdaptor`)**: given a public key `pk` and a uniformly
   sampled challenge statement `stmtStar = F.encode d (tStar • g)`, every uniform oracle-PPT
   adversary with full adaptive access to `Sign`, arbitrary-statement `PreSign`, and `Hash` wins
   `witnessFreeAdaptGame` — outputting `(msg, ps, sig)` passing `schnorrPreVerify` on `stmtStar`,
   `schnorrROMVerify`, and the commitment relation `sig.R = F.add (d, ps.R, stmtStar)` — with
   negligible probability, via a direct zero-rewinding uniform strict-PPT reduction
   `witnessFreeAdaptToDLAdversary` to `F.DiscreteLog`.

**Scope (not full `aEUF-CMA` or `aWitExt`).** Neither theorem is the full adaptor-signature
security notion of Aumayr et al. (EUROCRYPT 2021):

* Full `aEUF-CMA` (giving the adversary an adaptive `PreSign` oracle and allowing forgeries
  without revealing a witness `wit`, including unadapted forgeries on previously pre-signed
  messages) remains open (tracked in `#5293` and `#640`).
* Full adaptor witness extractability `aWitExt` (Aumayr et al., EUROCRYPT 2021, Def. 6 — where
  the adversary chooses `(m*, Y*)`, receives `ps ← PreSign(sk, m*, Y*)`, and wins by outputting
  any valid signature `sig` on fresh `m* ∉ Q_Sign` for which witness extraction fails, without
  requiring `sig.R = ps.R + Y*`) remains open (tracked in `#5293` and `#640`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.AdaptorOp`: signing, pre-signing, and hash oracle channels.
* `Cslib.Crypto.PrimeOrderGroupFamily.knownWitnessPreSigEufCmaGame`: signing-only ROM
  pre-signature forgery experiment where the forger also outputs a valid witness for `stmt`.
* `Cslib.Crypto.PrimeOrderGroupFamily.witnessFreeAdaptGame`: full-oracle experiment for producing
  a valid `(ps, sig)` pair with `sig.R = F.add (d, ps.R, stmtStar)` under a random challenge
  statement `stmtStar`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor`:
  known-witness signing-only pre-signature unforgeability under `F.DiscreteLog` (for computable
  group-description families).
* `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.witnessFreeAdapt_schnorrAdaptor`: hardness of
  witness-free committed adaptation under a random challenge statement from `F.DiscreteLog`.

## References

This module formalizes an unregistered step; the adaptor-signature paper below is cited for
background context and is not yet registered in `references.bib`.

* L. Aumayr, O. Ersoy, A. Erwig, S. Faust, K. Hostáková, M. Maffei, P. Moreno-Sanchez, and
  S. Riahi, *Generalized Channels from Limited Blockchain Scripts and Adaptor Signatures*,
  EUROCRYPT 2021.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 10.5 and 19.2.2.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability OracleComp Turing.MultiTapeTM Protocols Protocols.AdaptorSig
open Protocols.ROMSignature
open scoped ENNReal NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### Oracle channel specification -/

/-- The oracle channels exposed to an adaptor-signature adversary: standard signing (`sign`),
pre-signing (`preSign`), and random-oracle queries (`hash`). -/
inductive AdaptorOp
  | sign
  | preSign
  | hash
  deriving DecidableEq, Fintype

/-- Explicit `FinEnum` instance for `AdaptorOp`, providing the computable embedding
`encFinEnum AdaptorOp : AdaptorOp ↪ List Bool`. -/
instance instFinEnumAdaptorOp : FinEnum AdaptorOp :=
  FinEnum.ofList [.sign, .preSign, .hash] (fun op => by cases op <;> simp)

/-! ### Encodings -/

/-- Three bit words `(x, y, z)`; `x` and `y` are framed, `z` is not. Used for adaptor
pre-signature payloads `(stmt, wit, preSig)` and committed-adaptation outputs `(msg, ps, sig)`. -/
abbrev encAdaptorTriple : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-! ### 1. Known-witness signing-only pre-signature unforgeability -/

/-- Known-witness signing-only ROM pre-signature forgery game for word-level Schnorr adaptor
signatures: the adversary has only standard `Sign` and `H` oracles (no `PreSign` oracle) and must
output a fresh `(msg, stmt, wit, preSig)` passing `schnorrPreVerify` together with a valid witness
`wit` satisfying `schnorrCommitBits (d, wit) = stmt`. This is a restricted step toward full
`aEUF-CMA` (tracked in `#5293` and `#640`). -/
@[expose] noncomputable def knownWitnessPreSigEufCmaGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)) : Game := do
  let (pk, sk) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((out, pairs), cache) ←
    ProbOracleComp.runWith (forgerWorldImpl (F.schnorrNativeROMScheme n d m) sk)
      (runLoggedForger (routeWordProgram (encBitString m)
        (do
          let (msg, stmt, wit, preSig) ← forger (d, pk)
          return (msg, encAdaptorTriple (stmt, wit, preSig))))) []
  let (msg, payload) := out
  let (decStmt, decWit, decPreSig) :=
    (Decoder.bits.pair (Decoder.bits.pair Decoder.bits)).decode payload
  let (preOk, _) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrPreVerify d m pk decStmt msg decPreSig) cache
  return (preOk && decide (F.schnorrCommitBits (d, decWit) = decStmt) &&
    !(pairs.map Prod.fst).contains msg)

/-- Reduction transforming a known-witness signing-only pre-signature forger `forger` into a
native Schnorr EUF-CMA forger for `wordEufCmaGame`: forward `Sign` and `H` calls directly, and
adapt the output pre-signature with its returned witness word. -/
@[expose] def knownWitnessPreSigToSigForger (description : ℕ → F.Desc)
    (forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool))
    (n : ℕ) (pk : List Bool) : FunctionOracleComp Bool (List Bool × List Bool) := do
  let d := description n
  let (msg, _stmt, wit, preSig) ← forger n (d, pk)
  return (msg, F.schnorrAdapt d preSig wit)

/-- When `description` is computable in polynomial time and `forger` is uniformly strict oracle-PPT,
the reduced signature forger `knownWitnessPreSigToSigForger` is uniformly strict oracle-PPT. -/
theorem isOraclePPT_knownWitnessPreSigToSigForger {description : ℕ → F.Desc}
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn F.encDiscreteLogInput
      (encProd encBits encAdaptorTriple)
      (fun input => forger input.1 input.2)) :
    IsOraclePPT (encProd encBits encBits)
      (F.knownWitnessPreSigToSigForger description forger) := by
  realize_ppt [knownWitnessPreSigToSigForger]

/-- Pointwise win-probability domination: `knownWitnessPreSigEufCmaGame` wins at most as often as
`wordEufCmaGame` of the reduced signature forger `knownWitnessPreSigToSigForger`. -/
theorem succProbability_knownWitnessPreSigEufCmaGame_le_wordEufCmaGame
    (description : ℕ → F.Desc) (m : ℕ)
    (forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)) (n : ℕ) :
    Game.succProbability (F.knownWitnessPreSigEufCmaGame n (description n) m (forger n)) ≤
      Game.succProbability (wordEufCmaGame (encBitString m)
        (F.schnorrNativeROMScheme n (description n) m)
        (F.knownWitnessPreSigToSigForger description forger n)) := by
  refine Game.succProbability_mono ?_
  simp only [knownWitnessPreSigEufCmaGame, wordEufCmaGame, worldGame, eval_world_worldRealize,
    knownWitnessPreSigToSigForger, routeWordProgram, runLoggedForger, OracleComp.interpret_bind,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure, runWith_norm, pmf_norm,
    Decoder.decode_enc]
  refine PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  supp_cases hkeys [eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨msg, stmt, wit, preSig⟩, pairs, cache⟩ _ => ?_
  by_cases hwit : F.schnorrCommitBits (description n, wit) = stmt
  · have hstmt := hwit.symm.trans (F.schnorrCommitBits_eq_encode _ wit)
    subst hstmt
    unfold roWordReply
    rw [F.runWith_schnorrPreVerify, F.schnorrAdapt_eq_encScalar_ofBits _ preSig wit]
    simp only [schnorrNativeROMScheme, schnorrEncodedROMScheme, OracleComp.interpret_map,
      StateT.run_map, OracleComp.interpret_query, hwit, decide_true, Bool.and_true, pmf_norm,
      Function.comp_def]
    rw [show ((Decoder.bits.pair Decoder.bits).decode (F.schnorrAdapt _ preSig _)).1 = _ from
      (congrArg Prod.fst (F.decode_schnorrAdapt ..)).trans (by rw [schnorrCommitBits_encScalar])]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨c, _⟩ _ => ?_
    cases hpre : F.schnorrSigVerifyBits (description n, _, msg, _, List.ofFn c)
    · simp
    · rw [F.schnorrSigVerifyBits_schnorrAdapt_of_preVerify _ _ _ _ _ _ hpre]
  · simp [hwit]

/-- **Known-witness signing-only pre-signature unforgeability under
`PrimeOrderGroupFamily.DiscreteLog`**: against an adversary with only standard `Sign` and `H`
oracles (no `PreSign` oracle) that must output a witness `wit` satisfying
`schnorrCommitBits (d, wit) = stmt`, winning `knownWitnessPreSigEufCmaGame` has negligible
probability for any computable group-description family `description` and challenge width `width`
satisfying `2 ^ width n ≤ F.order (description n)` and negligible `1 / 2 ^ width n`. This is a
restricted step and does not prove full `aEUF-CMA` (tracked in `#5293` and `#640`). -/
theorem DiscreteLog.knownWitnessPreSigEufCma_schnorrAdaptor {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary F.encDesc)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0))
    {forger : ℕ → F.Desc × List Bool →
      FunctionOracleComp Bool (List Bool × List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn F.encDiscreteLogInput
      (encProd encBits encAdaptorTriple)
      (fun input => forger input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability
        (F.knownWitnessPreSigEufCmaGame n (description n) (width n) (forger n)) :=
  negligible_of_le
    ((DiscreteLog.eufCma_schnorrNativeROMScheme (F := F) hDL
        ((ComputableInPolyTime.encoding_length F.encDesc).comp hdesc).polynomiallyBounded
        hwidth hwq hchallenge).negligible _
      (F.isOraclePPT_knownWitnessPreSigToSigForger hdesc hforger))
    fun n => F.succProbability_knownWitnessPreSigEufCmaGame_le_wordEufCmaGame description
      (width n) forger n

/-! ### 2. Hardness of witness-free committed adaptation (`witnessFreeAdaptGame`) -/

/-- The oracle handler for `witnessFreeAdaptGame`, serving `Sign`, arbitrary-statement `PreSign`,
and `Hash` queries against a shared `ROMSignature.oracle (BitString m)` cache. -/
@[expose] noncomputable def witnessFreeAdaptHandler (n : ℕ) (d : F.Desc) (m : ℕ) (sk : List Bool) :
    AdaptorOp × List Bool → StateT (List (List Bool × BitString m)) PMF (List Bool)
  | (.sign, msg), cache =>
    ProbOracleComp.runWith (roWordReply m) (F.schnorrROMSign n d m sk msg) cache
  | (.preSign, req), cache =>
    let sm := (Decoder.bits.pair Decoder.bits).decode req
    ProbOracleComp.runWith (roWordReply m) (F.schnorrPreSign n d m sk sm.1 sm.2) cache
  | (.hash, q), cache => roWordReply m ((), q) cache

/-- Random-oracle game for witness-free committed adaptation under a random challenge statement:
draw `tStar ← uniform ZMod q`, `stmtStar := F.encode d (tStar • g)`, `(pk, sk) ← schnorrSigKeyGen`,
give `forger` `(d, pk, stmtStar)` and full adaptive access to `Sign`, arbitrary-statement `PreSign`,
and `H`, and accept when the output `(msg, ps, sig)` passes `schnorrPreVerify` on `stmtStar`,
passes `schnorrROMVerify`, and satisfies `sig.R = F.add (d, ps.R, stmtStar)`. Note: this is not
Aumayr et al.'s `aWitExt` (EUROCRYPT 2021, Def. 6), where the adversary chooses `(m*, Y*)` and
wins with any valid `sig` on fresh `m* ∉ Q_Sign` failing extraction without requiring
`sig.R = ps.R + Y*` (tracked in `#5293` and `#640`). -/
@[expose] noncomputable def witnessFreeAdaptGame (n : ℕ) (d : F.Desc) (m : ℕ)
    (forger : F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)) : Game := do
  let tStar ← PMF.uniformOfFintype (ZMod (F.order d))
  let stmtStar := F.encode d (tStar • F.generator d)
  let (pk, sk) ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let ((msg, ps, sig), cache) ← ProbOracleComp.runWith (F.witnessFreeAdaptHandler n d m sk)
    (forger (d, pk, stmtStar)) []
  let (preOk, cache₁) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrPreVerify d m pk stmtStar msg ps) cache
  let (sigOk, _) ← ProbOracleComp.runWith (roWordReply m)
    (F.schnorrROMVerify d m pk msg sig) cache₁
  let psR := ((Decoder.bits.pair Decoder.bits).decode ps).1
  let sigR := ((Decoder.bits.pair Decoder.bits).decode sig).1
  return (preOk && sigOk && decide (sigR = F.add (d, psR, stmtStar)))

/-- Closed `ProbComp` realization of `schnorrROMSign` (`stmt? = none`) and `schnorrPreSign`
(`stmt? = some stmt`) against a list-based random-oracle cache. -/
private noncomputable def schnorrSignCached (n : ℕ) (d : F.Desc) (m : ℕ) (sk msg : List Bool)
    (stmt? : Option (List Bool)) (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) := do
  let r ← F.sampleExp n d
  let nonce := (r % F.order d).bits
  let rPoint := F.schnorrCommitBits (d, nonce)
  let qPt := stmt?.elim rPoint fun stmt => F.add (d, rPoint, stmt)
  let (c, cache') ← memoize (fun _ => BitString.sampleList m)
    (encProd encBits encBits (msg, qPt)) cache
  return (encProd encBits encBits
    (rPoint, F.schnorrRespondBits (d, sk, nonce, List.take m c)), cache')

/-- Closed `ProbComp` oracle handler substituting into `forger` inside
`witnessFreeAdaptToDLAdversary`. -/
private noncomputable def witnessFreeAdaptClosedHandler (width : ℕ → ℕ)
    (caller : (ℕ × F.Desc × List Bool) × (List Bool × List Bool))
    (req : AdaptorOp × List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp (List Bool × List (List Bool × List Bool)) :=
  let n := caller.1.1
  let d := caller.1.2.1
  let sk := caller.2.2
  if req.1 == .sign then
    F.schnorrSignCached n d (width n) sk req.2 none cache
  else if req.1 == .preSign then
    let sm := (Decoder.bits.pair Decoder.bits).decode req.2
    F.schnorrSignCached n d (width n) sk sm.2 (some sm.1) cache
  else
    memoize (fun _ => BitString.sampleList (width n)) req.2 cache

/-- Direct zero-rewinding reduction from `witnessFreeAdaptGame` to `F.discreteLogGame`: generate
`(pk, sk) ← schnorrSigKeyGen`, simulate `forger` honestly using `sk` and a memoized random oracle
over `BitString.sampleList`, and extract the witness for `stmtStar` via `schnorrExtractWit`. -/
noncomputable def witnessFreeAdaptToDLAdversary (width : ℕ → ℕ)
    (forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool))
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, stmtStar) := input
  let (pk, sk) ← F.schnorrSigKeyGen n d
  (fun ((_msg, ps, sig), _cache) => F.schnorrExtractWit d ps sig) <$>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (witnessFreeAdaptClosedHandler F width ((n, d, stmtStar), (pk, sk))))
      (forger n (d, pk, stmtStar))).run []

private abbrev WitnessFreeAdaptCaller (F : PrimeOrderGroupFamily) :=
  (ℕ × F.Desc × List Bool) × (List Bool × List Bool)

private abbrev encWitnessFreeAdaptCaller (F : PrimeOrderGroupFamily) :
    WitnessFreeAdaptCaller F ↪ List Bool :=
  encProd (encProd encUnary (encProd F.encDesc encBits)) (encProd encBits encBits)

/-- The committed-adaptation reduction `witnessFreeAdaptToDLAdversary` is uniformly strict PPT in
the discrete-logarithm input `(n, (d, stmtStar))`. -/
theorem isPPTOn_witnessFreeAdaptToDLAdversary (width : ℕ → ℕ)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn (encProd encUnary (encDescBitsPair F.encDesc))
      encAdaptorTriple
      (fun input => forger input.1 input.2)) :
    IsPPTOn F.encDiscreteLogInput encBits
      (fun input => F.witnessFreeAdaptToDLAdversary width forger input.1 input.2) := by
  have := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  let queries (p : (ℕ × F.Desc) × List Bool) : ProbComp (List Bool × List Bool) := do
    let r ← F.sampleExp p.1.1 p.1.2
    let t := F.schnorrCommitBits (p.1.2, (r % F.order p.1.2).bits)
    let sm := (Decoder.bits.pair Decoder.bits).decode p.2
    return (encProd encBits encBits (p.2, t),
      encProd encBits encBits (sm.2, F.add (p.1.2, t, sm.1)))
  obtain ⟨c, e, hqlen⟩ := (show IsPPTOn (encProd (encProd encUnary F.encDesc) encBits)
      (encProd encBits encBits) queries by realize_ppt [queries]).length_le
  have hwb : PolyBounded (fun p : WitnessFreeAdaptCaller F × List Bool =>
      (encProd (encWitnessFreeAdaptCaller F) encBits p).length) (fun p => width p.1.1.1) :=
    (hwidth.comp (by dsimp only [encWitnessFreeAdaptCaller]; fun_prop)).polyBounded
  let qB (p : (ℕ × F.Desc) × List Bool) :=
    c * ((encProd (encProd encUnary F.encDesc) encBits p).length + 1) ^ e + p.2.length
  have hsub := hforger.run_interpret_preprocess_of_bounded_growth
    (input := encWitnessFreeAdaptCaller F) (operationEncoding := encFinEnum AdaptorOp)
    (stateEncoding := encMemoCache encBits encBits)
    (handler := witnessFreeAdaptClosedHandler F width)
    (prepare := fun c => (c.1.1, (c.1.2.1, c.2.1, c.1.2.2)))
    (by realize_ppt [encWitnessFreeAdaptCaller, encDescBitsPair])
    (by
      have _ : IsPPTOn (encProd encUnary (encProd encBits (encMemoCache encBits encBits)))
          (encProd encBits (encMemoCache encBits encBits))
          (fun p : ℕ × List Bool × List (List Bool × List Bool) =>
            memoize (fun _ => BitString.sampleList (width p.1)) p.2.1 p.2.2) :=
        IsPPTOn.memoize (by realize_ppt) (by realize_ppt) (by realize_ppt)
      realize_ppt [witnessFreeAdaptClosedHandler, encHandlerCall, encWitnessFreeAdaptCaller,
        schnorrSignCached, Option.elim])
    (.const []) (fun _ _ => True) (fun _ => trivial)
    (growth := fun caller w => 4 * qB ((caller.1.1, caller.1.2.1), w) + 2 * width caller.1.1 + 3)
    (by dsimp only [qB, encWitnessFreeAdaptCaller]; growth_poly)
    fun ⟨⟨n, d, _⟩, ⟨_, sk⟩⟩ ⟨op, w⟩ cache _ result hres => by
      dsimp only
      refine ⟨trivial, ?_⟩
      have hstep {q v}
          (hmc : (v, result.2) ∈
            (ProbComp.eval (memoize (fun _ => BitString.sampleList (width n)) q cache)).support)
          (hql : q.length ≤ qB ((n, d), w)) :
          (encMemoCache encBits encBits result.2).length ≤
            (encMemoCache encBits encBits cache).length +
              (4 * qB ((n, d), w) + 2 * width n + 3) := by
        rw [ProbComp.eval_memoize] at hmc
        have h3 := memoize_cache_growth_le encBits encBits _ q cache (width n)
          (fun _ hu => (BitString.mem_support_uniformList_iff.mp
            (BitString.eval_sampleList _ ▸ hu)).le) (v, result.2) hmc
        simp only [encBits_apply] at h3
        omega
      cases op with
      | hash => exact hstep hres (Nat.le_add_left _ _)
      | sign | preSign =>
        supp_cases hres [witnessFreeAdaptClosedHandler, schnorrSignCached, Option.elim,
          beq_iff_eq, reduceCtorEq, ↓reduceIte] with ⟨r, hr, ⟨cc, cache'⟩, hc, rfl⟩
        have hq := hqlen ((n, d), w) _ (by simpa only [queries, supp_norm] using ⟨r, hr, rfl⟩)
        exact hstep hc (Nat.le_trans (by enc_len) (hq.trans (Nat.le_add_right _ _)))
  dsimp only [encWitnessFreeAdaptCaller] at hsub
  have _ := F.isPPTOn_schnorrSigKeyGen
  realize_ppt [witnessFreeAdaptToDLAdversary, encDiscreteLogInput]

/-- Encode a typed `BitString m` hash cache into a bit-word hash cache. -/
private def encodeROCache {m : ℕ} (c : List (List Bool × BitString m)) :
    List (List Bool × List Bool) :=
  c.map fun e => (e.1, List.ofFn e.2)

private theorem memoize_sampleList_encodeROCache {m : ℕ} (q : List Bool)
    (c : List (List Bool × BitString m)) :
    (oracle (BitString m) q c).map (fun (ans, c') => (List.ofFn ans, encodeROCache c')) =
      ProbComp.eval (memoize (fun _ => BitString.sampleList m) q (encodeROCache c)) := by
  simpa only [oracle, ProbComp.eval_memoize, encodeROCache, PMF.monad_map_eq_map,
    Function.Embedding.refl_apply] using
    @memoize_map (List Bool) (BitString m) PMF _ instBEqOfDecidableEq _ _ (List Bool) (List Bool)
      List.instBEq _ (.refl _) List.ofFn (fun _ => PMF.uniformOfFintype (BitString m))
      (fun _ => ProbComp.eval (BitString.sampleList m)) (fun _ => BitString.eval_sampleList m) q c

private theorem adaptorHandler_encodeROCache (width : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (sk pk stmtStar : List Bool) (req : AdaptorOp × List Bool)
    (c : List (List Bool × BitString (width n))) :
    (F.witnessFreeAdaptHandler n d (width n) sk req c).map
        (fun (ans, c') => (ans, encodeROCache c')) =
      ProbComp.eval
        (witnessFreeAdaptClosedHandler F width ((n, d, stmtStar), (pk, sk)) req
          (encodeROCache c)) := by
  rcases req with ⟨op, w⟩
  cases op with
  | hash =>
    simpa [witnessFreeAdaptHandler, witnessFreeAdaptClosedHandler, roWordReply, PMF.map_comp,
      Prod.map_apply, Function.comp_def] using memoize_sampleList_encodeROCache w c
  | sign | preSign =>
    simp only [witnessFreeAdaptHandler, witnessFreeAdaptClosedHandler, schnorrSignCached,
      schnorrROMSign, schnorrPreSign, Option.elim, beq_iff_eq, reduceCtorEq, ↓reduceIte,
      runWith_norm, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    rw [← memoize_sampleList_encodeROCache]
    simp [roWordReply, pmf_norm, Function.comp_def]

/-- Pointwise win-probability domination: every winning run of `witnessFreeAdaptGame` induces an
exact witness extraction in `F.discreteLogGame` of `witnessFreeAdaptToDLAdversary`. -/
theorem succProbability_witnessFreeAdaptGame_le_discreteLogGame
    (description : ℕ → F.Desc) (width : ℕ → ℕ)
    (forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)) (n : ℕ) :
    Game.succProbability (F.witnessFreeAdaptGame n (description n) (width n) (forger n)) ≤
      Game.succProbability (F.discreteLogGame (fun n => PMF.pure (description n))
        (F.witnessFreeAdaptToDLAdversary width forger) n) := by
  refine Game.succProbability_mono ?_
  simp only [witnessFreeAdaptGame, discreteLogGame, witnessFreeAdaptToDLAdversary, pmf_norm,
    Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ true fun tStar _ =>
    PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  supp_cases hkeys [eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  dsimp only
  rw [ProbOracleComp.eval_run_interpret_eq_runWith,
    show ([] : List (List Bool × List Bool)) = encodeROCache (m := width n) [] from rfl,
    ← ProbOracleComp.runWith_map_state (F.witnessFreeAdaptHandler n _ _ _) _ encodeROCache
      (F.adaptorHandler_encodeROCache width n _ _ _ _), PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨msg, ps, sig⟩, cache⟩ _ => ?_
  by_cases hext : (ofBits (F.schnorrExtractWit (description n) ps sig) :
      ZMod (F.order (description n))) = tStar
  · simp only [Function.comp_apply, hext, decide_true, PMF.pure_apply, ↓reduceIte, PMF.coe_le_one]
  · simp only [Function.comp_apply, hext, decide_false, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, nonpos_iff_eq_zero, PMF.apply_eq_zero_iff]
    intro hwin
    supp_cases hwin with ⟨⟨preOk, cache₁⟩, hpre, ⟨sigOk, cache₂⟩, hsig, heq⟩
    simp only [eq_comm (a := true), Bool.and_eq_true, decide_eq_true_eq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, hR⟩
    exact hext (F.ofBits_schnorrExtractWit_eq_of_verify _ _ _ _ _ _ _ _ _ _ hpre hsig hR)

/-- **Hardness of witness-free committed adaptation under `PrimeOrderGroupFamily.DiscreteLog`**:
given a random challenge statement `stmtStar = F.encode d (tStar • g)`, every uniform oracle-PPT
adversary with adaptive `Sign`, arbitrary-statement `PreSign`, and `Hash` access wins
`witnessFreeAdaptGame` — producing a valid `(ps, sig)` pair with `sig.R = F.add (d, ps.R, stmtStar)`
— with negligible probability. This does not prove Aumayr et al.'s `aWitExt` (EUROCRYPT 2021,
Def. 6), which remains open (tracked in `#5293` and `#640`). -/
theorem DiscreteLog.witnessFreeAdapt_schnorrAdaptor {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    {forger : ℕ → F.Desc × List Bool × List Bool →
      FunctionOracleComp AdaptorOp (List Bool × List Bool × List Bool)}
    (hforger : IsOraclePPTOn (encProd encUnary (encDescBitsPair F.encDesc))
      encAdaptorTriple
      (fun input => forger input.1 input.2)) :
    Negligible fun n =>
      Game.succProbability (F.witnessFreeAdaptGame n (description n) (width n) (forger n)) :=
  negligible_of_le
    (hDL _ (F.isPPTOn_witnessFreeAdaptToDLAdversary width hwidth hforger))
    (F.succProbability_witnessFreeAdaptGame_le_discreteLogGame description width forger)

end Cslib.Crypto.PrimeOrderGroupFamily
