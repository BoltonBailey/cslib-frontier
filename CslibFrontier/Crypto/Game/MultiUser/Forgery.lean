/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.MultiUser
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Generic Multi-User Forgery and Search Guessing Engine

This module provides a generic `n`-user lift and uniform guessing reduction for stateful
oracle-logging forgery and integrity games (`MUForgeSpec`), unifying multi-user ciphertext
integrity (`INT-CTXT-MU`), multi-user digital signatures (`EUF-CMA-MU`), and multi-user message
authentication codes (`SUF-CMA-MU` and `EUF-CMA-MU`).

A `MUForgeSpec Out LogEntry` specifies:

* `keyGen`: samples a `(pk, sk)` pair (with `pk = []` for symmetric primitives),
* `exposePK`: whether the public key(s) are given to the adversary as auxiliary input,
* `oracleStep`: answers a query `(n, sk, payload)` returning `(reply, Option LogEntry)`, logging
  `some entry` to the queried user's log or skipping logging on `none`,
* `wins`: decides whether candidate forgery `out : Out` is a valid fresh forgery for a user given
  its `(n, pk, sk)` and per-user log `List LogEntry`.

The multi-user game `muForgeGame` samples `users n` independent key pairs, routes framed queries
`encMultiKeyRequest (u, payload)` to user `u`'s secret key while tagging log entries with `u`, and
accepts a candidate `(targetUser, forgery)` when `targetUser < users n` and `wins` holds against
user `targetUser`'s projected log (`projectUserLog`).

The single-user guessing reduction `muForgeToSingle` is completely stateless
(`ProbOracleComp.simulate`): it draws a challenge slot from `sampleSlot n`, samples `slot`
independent key pairs before the challenge and `users n - 1 - slot` after it, splices the challenge
public key at `slot`, forwards only slot `slot` queries to the single-user challenger (which
maintains user `slot`'s log itself), answers all other users locally, and outputs the adversary's
candidate forgery.

## Main definitions

* `Cslib.Crypto.MUForgeSpec`: parametric specification of a single-user logging forgery game.
* `Cslib.Crypto.projectUserLog`: extract one user's log entries from a tagged multi-user log.
* `Cslib.Crypto.MUForgeSpec.singleForgeOracle`, `Cslib.Crypto.MUForgeSpec.singleForgeGame`,
  `Cslib.Crypto.MUForgeSpec.muForgeOracle`, `Cslib.Crypto.MUForgeSpec.muForgeGame`: single-user
  and `users n`-user logging forgery experiments.
* `Cslib.Crypto.MUForgeSpec.muForgeToSingle`: stateless single-user guessing reduction.

## Main results

* `Cslib.Crypto.MUForgeSpec.isQueryBounded_muForgeToSingle`: `1:1` external query preservation.
* `Cslib.Crypto.MUForgeSpec.isOraclePPT_muForgeToSingle`: explicit strict oracle-PPT efficiency
  certificate for the guessing reduction.
* `Cslib.Crypto.MUForgeSpec.succProbability_muForgeGame_le_mul_single`,
  `Cslib.Crypto.MUForgeSpec.succProbability_muForgeGame_le_mul_unif`,
  `Cslib.Crypto.MUForgeSpec.succProbability_muForgeGame_le_two_mul_dyadic`: concrete `ℝ≥0`
  guessing bounds (`succProbability_muForge ≤ n * succProbability_singleForge` for uniform slot
  sampling, and `≤ 2 * n * ...` for strict fair-coin dyadic sampling).
* `Cslib.Crypto.MUForgeSpec.muForgeSecure_of_single`: asymptotic multi-user unforgeability from
  single-user unforgeability for any unary polynomial-time user count `users : ℕ → ℕ`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped BigOperators NNReal

/-- Parametric specification of a single-user logging forgery or ciphertext-integrity game with
candidate forgery output type `Out` and per-query log entry type `LogEntry`. -/
structure MUForgeSpec (Out LogEntry : Type) where
  /-- Sample a `(pk, sk)` key pair at security parameter `n` (with `pk = []` for symmetric
  primitives). -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Whether the adversary receives the public key (or list of public keys in the multi-user
  game) as its auxiliary input word. -/
  exposePK : Bool
  /-- Answer one oracle query `(n, sk, payload)`, returning the reply word together with an
  optional log entry to prepend to the user's log. -/
  oracleStep : ℕ → List Bool → List Bool → ProbComp (List Bool × Option LogEntry)
  /-- Decide whether candidate forgery `out` wins for a user with `(n, pk, sk)` and `log`. -/
  wins : ℕ → List Bool → List Bool → List LogEntry → Out → Bool

/-- Encoding of a single-user forgery oracle input `(n, (sk, payload))`: unary security parameter,
user secret key bit word, and request payload bit word. -/
abbrev encMUForgeOracleInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Extract the log entries belonging to user `user` from a tagged multi-user log, preserving
order. -/
@[expose] def projectUserLog {LogEntry : Type} (user : ℕ) (logs : List (ℕ × LogEntry)) :
    List LogEntry :=
  logs.filterMap fun entry => if entry.1 == user then some entry.2 else none

namespace MUForgeSpec

variable {Out LogEntry : Type}

/-- Stateful single-user logging oracle induced by `spec`. -/
@[expose] def singleForgeOracle (spec : MUForgeSpec Out LogEntry) (n : ℕ) (sk : List Bool)
    (req : Unit × List Bool) : StateT (List LogEntry) ProbComp (List Bool) :=
  fun log => do
    let step ← spec.oracleStep n sk req.2
    return (step.1, step.2.elim log (· :: log))

/-- Single-user logging forgery experiment induced by `spec`. -/
@[expose] def singleForgeGame (spec : MUForgeSpec Out LogEntry)
    (A : ℕ → List Bool → FunctionOracleComp Unit Out) (n : ℕ) : Experiment := do
  let keys ← spec.keyGen n
  let aux := if spec.exposePK then keys.1 else []
  let out ← ((A n aux).runState (spec.singleForgeOracle n keys.2)).run []
  return spec.wins n keys.1 keys.2 out.2 out.1

/-- Stateful `users n`-user logging oracle induced by `spec`: decodes `decodeMultiKeyRequest req.2`,
routes in-range indices `u < users n` to user `u`'s secret key, tags any logged entry with `u`,
and returns `[]` on out-of-range indices without modifying the log. -/
@[expose] def muForgeOracle (spec : MUForgeSpec Out LogEntry) (users : ℕ → ℕ) (n : ℕ)
    (keys : List (List Bool × List Bool)) (req : Unit × List Bool) :
    StateT (List (ℕ × LogEntry)) ProbComp (List Bool) :=
  fun logs =>
    let decoded := decodeMultiKeyRequest req.2
    if decoded.1 < users n then do
      let step ← spec.oracleStep n (keys.getD decoded.1 ([], [])).2 decoded.2
      return (step.1, step.2.elim logs (fun e => (decoded.1, e) :: logs))
    else
      return ([], logs)

/-- Multi-user logging forgery experiment with `users n` independent users induced by `spec`:
samples `users n` independent key pairs, runs `A` with framed public keys (when `spec.exposePK`),
and accepts a candidate `(target, forgery)` when `target < users n` and `spec.wins` holds against
user `target`'s projected log. -/
@[expose] def muForgeGame (spec : MUForgeSpec Out LogEntry) (users : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out)) (n : ℕ) : Experiment := do
  let keys ← OracleComp.replicate (users n) (spec.keyGen n)
  let aux := if spec.exposePK then encList encBits (keys.map Prod.fst) else []
  let ((target, forgery), logs) ← ((A n aux).runState (spec.muForgeOracle users n keys)).run []
  if target < users n then
    let kp := keys.getD target ([], [])
    return spec.wins n kp.1 kp.2 (projectUserLog target logs) forgery
  else
    return false

/-! ### Stateless Single-User Guessing Reduction -/

/-- Stateless open handler routing slot `slot` to the external single-user challenger (capping
external replies to `replyBound n payload`) and answering all other in-range users locally using
`preKeys` (for `< slot`) and `postKeys` (for `> slot`). -/
private def muForgeHandlerAtSlot (spec : MUForgeSpec Out LogEntry) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ) (n slot : ℕ)
    (preKeys postKeys : List (List Bool × List Bool))
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let decoded := decodeMultiKeyRequest req.2
  if decoded.1 < users n then
    if decoded.1 < slot then
      Prod.fst <$> ProbOracleComp.sample
        (spec.oracleStep n (preKeys.getD decoded.1 ([], [])).2 decoded.2)
    else if decoded.1 = slot then
      List.take (replyBound n decoded.2) <$> ProbOracleComp.query ((), decoded.2)
    else
      Prod.fst <$> ProbOracleComp.sample
        (spec.oracleStep n (postKeys.getD (decoded.1 - slot - 1) ([], [])).2 decoded.2)
  else
    pure []

/-- Generic stateless `n`-user-to-single-user guessing reduction: samples a challenge slot from
`sampleSlot n`, generates independent local key pairs for all other users, splices the challenge
public key `pk` at `slot`, simulates `A` with the challenge oracle at `slot`, and outputs `A`'s
forgery. Returns `defaultOut` without querying the challenger when `users n = 0` or
`slot ≥ users n`. -/
def muForgeToSingle (spec : MUForgeSpec Out LogEntry) (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (replyBound : ℕ → List Bool → ℕ) (defaultOut : Out)
    (A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out)) :
    ℕ → List Bool → FunctionOracleComp Unit Out :=
  fun n pk => do
    if 0 < users n then
      let slot ← ProbOracleComp.sample (sampleSlot n)
      if slot < users n then
        let preKeys ← ProbOracleComp.sample (OracleComp.replicate slot (spec.keyGen n))
        let postKeys ← ProbOracleComp.sample
          (OracleComp.replicate (users n - 1 - slot) (spec.keyGen n))
        let aux :=
          if spec.exposePK then
            encList encBits (preKeys.map Prod.fst ++ pk :: postKeys.map Prod.fst)
          else []
        let out ← ProbOracleComp.simulate
          (spec.muForgeHandlerAtSlot users replyBound n slot preKeys postKeys)
          (A n aux)
        return out.2
      else
        return defaultOut
    else
      return defaultOut

/-! ### Query-Count Preservation -/

/-- The guessing reduction forwards at most one external query per query made by `A`. -/
theorem isQueryBounded_muForgeToSingle (spec : MUForgeSpec Out LogEntry) (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (replyBound : ℕ → List Bool → ℕ) (defaultOut : Out)
    {A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out)} {n budget : ℕ} {pk : List Bool}
    (hA : ∀ aux, (A n aux).IsQueryBounded budget) :
    (spec.muForgeToSingle users sampleSlot replyBound defaultOut A n pk).IsQueryBounded budget := by
  simp only [muForgeToSingle]
  by_cases hpos : 0 < users n
  · simp only [hpos, ↓reduceIte]
    refine ProbOracleComp.isCostBounded_sample_bind fun slot => ?_
    by_cases hslot : slot < users n
    · simp only [hslot, ↓reduceIte]
      refine ProbOracleComp.isCostBounded_sample_bind fun preKeys =>
        ProbOracleComp.isCostBounded_sample_bind fun postKeys => ?_
      refine OracleComp.IsCostBounded.bind_pure ?_
      rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
      refine OracleComp.IsCostBounded.interpret (fun q => ?_) (hA _)
      cases q with
      | inl m =>
        exact ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin m)
      | inr req =>
        simp only [OracleComp.sumHandler, Sum.elim_inr, muForgeHandlerAtSlot]
        split_ifs
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1))
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
        · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
            ((ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1))
        · exact OracleComp.IsCostBounded.pure _ 1
    · simp only [hslot, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ budget
  · simp only [hpos, ↓reduceIte]
    exact OracleComp.IsCostBounded.pure _ budget

/-! ### Explicit Strict Oracle-PPT Efficiency Certificate -/

section Efficiency

/-- Caller state supplied to `muForgeHandlerAtSlot`: unary security parameter, unary slot,
challenge public key, and lists of local key pairs before and after `slot`. -/
private structure MUForgeCaller where
  secParam : ℕ
  slot : ℕ
  pk : List Bool
  preKeys : List (List Bool × List Bool)
  postKeys : List (List Bool × List Bool)

private enc_structure encMUForgeCaller : MUForgeCaller where
  secParam : encUnary,
  slot : encUnary,
  pk : encBits,
  preKeys : (encList (encProd encBits encBits)),
  postKeys : (encList (encProd encBits encBits))

private structure MUForgeParam where
  secParam : ℕ
  pk : List Bool
  slot : ℕ

private enc_structure encMUForgeParam : MUForgeParam where
  secParam : encUnary,
  pk : encBits,
  slot : encUnary

private structure MUForgeWithPre where
  param : MUForgeParam
  preKeys : List (List Bool × List Bool)

private enc_structure encMUForgeWithPre : MUForgeWithPre where
  param : encMUForgeParam,
  preKeys : (encList (encProd encBits encBits))

private structure MUForgeCall where
  caller : MUForgeCaller
  word : List Bool

private enc_structure encMUForgeCall : MUForgeCall where
  caller : encMUForgeCaller,
  word : encBits

private theorem isOraclePPTOn_muForgeHandlerAtSlot (spec : MUForgeSpec Out LogEntry)
    {users : ℕ → ℕ} {replyBound : ℕ → List Bool → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (horacleReply : IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$> spec.oracleStep p.1 p.2.1 p.2.2))
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary) :
    IsOraclePPTOn (encStatelessHandlerCall encMUForgeCaller (encFinEnum Unit)) encBits
      (fun p => spec.muForgeHandlerAtSlot users replyBound
        p.1.secParam p.1.slot p.1.preKeys p.1.postKeys p.2) := by
  have hpreReply := horacleReply.preprocess
    (prepare := fun c : MUForgeCall =>
      (c.caller.secParam, (c.caller.preKeys.getD (decodeMultiKeyRequest c.word).1 ([], [])).2,
        (decodeMultiKeyRequest c.word).2)) (by realize_ppt [decodeMultiKeyRequest])
  have hpostReply := horacleReply.preprocess
    (prepare := fun c : MUForgeCall =>
      (c.caller.secParam,
        (c.caller.postKeys.getD ((decodeMultiKeyRequest c.word).1 - c.caller.slot - 1) ([], [])).2,
        (decodeMultiKeyRequest c.word).2)) (by realize_ppt [decodeMultiKeyRequest])
  have _ : IsOraclePPTOn (Operation := Unit) encMUForgeCall encBits
      (fun c : MUForgeCall => Prod.fst <$> ProbOracleComp.sample
        (spec.oracleStep c.caller.secParam
          (c.caller.preKeys.getD (decodeMultiKeyRequest c.word).1 ([], [])).2
          (decodeMultiKeyRequest c.word).2)) := by
    simpa only [ProbOracleComp.sample_map] using hpreReply.isOraclePPTOn (Operation := Unit)
  have _ : IsOraclePPTOn (Operation := Unit) encMUForgeCall encBits
      (fun c : MUForgeCall => Prod.fst <$> ProbOracleComp.sample
        (spec.oracleStep c.caller.secParam
          (c.caller.postKeys.getD ((decodeMultiKeyRequest c.word).1 - c.caller.slot - 1) ([], [])).2
          (decodeMultiKeyRequest c.word).2)) := by
    simpa only [ProbOracleComp.sample_map] using hpostReply.isOraclePPTOn (Operation := Unit)
  have _ : IsOraclePPTOn (Operation := Unit) encMUForgeCall encBits
      (fun c : MUForgeCall => List.take (replyBound c.caller.secParam
        (decodeMultiKeyRequest c.word).2) <$>
        ProbOracleComp.query ((), (decodeMultiKeyRequest c.word).2)) :=
    IsOraclePPTOn.query_take ()
      (by realize_ppt [decodeMultiKeyRequest]) (by realize_ppt [decodeMultiKeyRequest])
  have hcall : IsOraclePPTOn (Operation := Unit) encMUForgeCall encBits
      (fun c : MUForgeCall => spec.muForgeHandlerAtSlot users replyBound
        c.caller.secParam c.caller.slot c.caller.preKeys c.caller.postKeys ((), c.word)) := by
    realize_ppt [muForgeHandlerAtSlot, decodeMultiKeyRequest]
  exact hcall.preprocess (input := encStatelessHandlerCall encMUForgeCaller (encFinEnum Unit))
    (prepare := fun p : MUForgeCaller × (Unit × List Bool) => ⟨p.1, p.2.2⟩) (by realize_ppt)

/-- Explicit strict oracle-PPT certificate for the stateless guessing reduction
`muForgeToSingle`. -/
theorem isOraclePPT_muForgeToSingle (spec : MUForgeSpec Out LogEntry)
    {encOut : Out ↪ List Bool} {users : ℕ → ℕ} {sampleSlot : ℕ → ProbComp ℕ}
    {replyBound : ℕ → List Bool → ℕ} (defaultOut : Out)
    {A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out)}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) spec.keyGen)
    (horacleReply : IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$> spec.oracleStep p.1 p.2.1 p.2.2))
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hA : IsOraclePPT (encProd encUnary encOut) A) :
    IsOraclePPT encOut
      (spec.muForgeToSingle users sampleSlot replyBound defaultOut A) := by
  let mkAux (preKeys : List (List Bool × List Bool)) (pk : List Bool)
      (postKeys : List (List Bool × List Bool)) : List Bool :=
    if spec.exposePK then encList encBits (preKeys.map Prod.fst ++ pk :: postKeys.map Prod.fst)
    else []
  let simAt (n slot : ℕ) (pk : List Bool) (preKeys postKeys : List (List Bool × List Bool)) :
      FunctionOracleComp Unit Out := do
    let out ← ProbOracleComp.simulate
      (spec.muForgeHandlerAtSlot users replyBound n slot preKeys postKeys)
      (A n (mkAux preKeys pk postKeys))
    return out.2
  have haux : ComputableInPolyTime
      (fun caller : MUForgeCaller =>
        (caller.secParam, mkAux caller.preKeys caller.pk caller.postKeys))
      encMUForgeCaller (encProd encUnary encBits) := by
    dsimp only [mkAux]
    cases spec.exposePK <;> realize_ppt
  have hsim : IsOraclePPTOn encMUForgeCaller (encProd encUnary encOut) (fun caller =>
      ProbOracleComp.simulate
        (spec.muForgeHandlerAtSlot users replyBound
          caller.secParam caller.slot caller.preKeys caller.postKeys)
        (A caller.secParam (mkAux caller.preKeys caller.pk caller.postKeys))) :=
    hA.isOraclePPTOn_simulate (input := encMUForgeCaller)
      (operationEncoding := encFinEnum Unit) haux
      (spec.isOraclePPTOn_muForgeHandlerAtSlot husers horacleReply hreplyBound)
  have hsimOut : IsOraclePPTOn encMUForgeCaller encOut
      (fun c => simAt c.secParam c.slot c.pk c.preKeys c.postKeys) := by
    simpa only [simAt, bind_pure_comp] using hsim.map (ComputableInPolyTime.snd encUnary encOut)
  have hstep2 : IsOraclePPTOn encMUForgeWithPre encOut (fun w : MUForgeWithPre => do
      let postKeys ← ProbOracleComp.sample
        (OracleComp.replicate (users w.param.secParam - 1 - w.param.slot)
          (spec.keyGen w.param.secParam))
      simAt w.param.secParam w.param.slot w.param.pk w.preKeys postKeys) :=
    (((hkeyGen.preprocess (prepare := fun w : MUForgeWithPre => w.param.secParam)
      (by realize_ppt)).replicate (by realize_ppt)).isOraclePPTOn (Operation := Unit)).bind_with
      (hsimOut.preprocess (prepare := fun p : MUForgeWithPre × List (List Bool × List Bool) =>
        ⟨p.1.param.secParam, p.1.param.slot, p.1.param.pk, p.1.preKeys, p.2⟩) (by realize_ppt))
  have hstep1 : IsOraclePPTOn encMUForgeParam encOut (fun p : MUForgeParam => do
      let preKeys ← ProbOracleComp.sample (OracleComp.replicate p.slot (spec.keyGen p.secParam))
      let postKeys ← ProbOracleComp.sample
        (OracleComp.replicate (users p.secParam - 1 - p.slot) (spec.keyGen p.secParam))
      simAt p.secParam p.slot p.pk preKeys postKeys) :=
    (((hkeyGen.preprocess (prepare := fun p : MUForgeParam => p.secParam)
      (by realize_ppt)).replicate (by realize_ppt)).isOraclePPTOn (Operation := Unit)).bind_with
      (hstep2.preprocess (prepare := fun q : MUForgeParam × List (List Bool × List Bool) =>
        ⟨q.1, q.2⟩) (by realize_ppt))
  have _ : IsOraclePPTOn (encProd (encProd encUnary encBits) encUnary) encOut
      (fun q : (ℕ × List Bool) × ℕ => do
        let preKeys ← ProbOracleComp.sample (OracleComp.replicate q.2 (spec.keyGen q.1.1))
        let postKeys ← ProbOracleComp.sample
          (OracleComp.replicate (users q.1.1 - 1 - q.2) (spec.keyGen q.1.1))
        simAt q.1.1 q.2 q.1.2 preKeys postKeys) :=
    hstep1.preprocess (prepare := fun q : (ℕ × List Bool) × ℕ => ⟨q.1.1, q.1.2, q.2⟩)
      (by realize_ppt)
  have _ := hsampleSlot.preprocess (ComputableInPolyTime.fst encUnary encBits)
  have _ : ComputableInPolyTime (fun _ : (ℕ × List Bool) × ℕ => defaultOut)
      (encProd (encProd encUnary encBits) encUnary) encOut := ComputableInPolyTime.const defaultOut
  have _ : ComputableInPolyTime (fun _ : ℕ × List Bool => defaultOut)
      (encProd encUnary encBits) encOut := ComputableInPolyTime.const defaultOut
  exact IsOraclePPTOn.isOraclePPT (by realize_ppt [muForgeToSingle])

/-- Any strict-PPT forgery specification admits a polynomial-time uniform reply-length bound on
all supported oracle replies under supported secret keys. -/
private theorem exists_muForge_reply_length_bound (spec : MUForgeSpec Out LogEntry)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) spec.keyGen)
    (horacleReply : IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$> spec.oracleStep p.1 p.2.1 p.2.2)) :
    ∃ replyBound : ℕ → List Bool → ℕ,
      ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
        (encProd encUnary encBits) encUnary ∧
      ∀ n, ∀ kp ∈ (ProbComp.eval (spec.keyGen n)).support, ∀ payload,
        ∀ step ∈ (ProbComp.eval (spec.oracleStep n kp.2 payload)).support,
          step.1.length ≤ replyBound n payload := by
  obtain ⟨ck, dk, hlenK⟩ := hkeyGen.length_le
  obtain ⟨co, do_, hlenO⟩ := horacleReply.length_le
  let bound (n : ℕ) (w : List Bool) : ℕ :=
    co * (2 * n + 2 * (ck * (n + 1) ^ dk) + w.length + 5) ^ do_
  refine ⟨bound, by dsimp only [bound]; fun_prop, fun n kp hkp payload step hstep => ?_⟩
  have hk := hlenK n kp hkp
  have hr : step.1 ∈ (ProbComp.eval (Prod.fst <$> spec.oracleStep n kp.2 payload)).support := by
    rw [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨step, hstep, rfl⟩
  have ho := hlenO (n, kp.2, payload) step.1 hr
  exact ho.trans (Nat.mul_le_mul_left co (Nat.pow_le_pow_left (by enc_len at hk ⊢) do_))

end Efficiency

/-! ### Guessing Reduction Correctness and Concrete Bounds -/

private theorem list_getD_splice {α : Type*} (pre post : List α) (x d : α) (u : ℕ) :
    (pre ++ x :: post).getD u d =
      if u < pre.length then pre.getD u d
      else if u = pre.length then x
      else post.getD (u - pre.length - 1) d := by
  split_ifs with hlt heq
  · exact List.getD_append pre (x :: post) d u hlt
  · exact heq ▸ List.getD_append_cons_length pre post x d
  · rw [List.getD_append_right pre (x :: post) d u (by omega)]
    conv_lhs => rw [show u - pre.length = (u - pre.length - 1) + 1 by omega]
    rfl

private theorem runWith_muForgeHandlerAtSlot (spec : MUForgeSpec Out LogEntry) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ) {n slot : ℕ}
    (preKeys postKeys : List (List Bool × List Bool)) (kp : List Bool × List Bool)
    (hpreLen : preKeys.length = slot)
    (hbound : ∀ payload, ∀ step ∈ (ProbComp.eval (spec.oracleStep n kp.2 payload)).support,
      step.1.length ≤ replyBound n payload)
    (program : FunctionOracleComp Unit (ℕ × Out)) :
    ProbOracleComp.runWith (fun q s => ProbComp.eval (spec.singleForgeOracle n kp.2 q s))
        (ProbOracleComp.simulate
          (spec.muForgeHandlerAtSlot users replyBound n slot preKeys postKeys) program) [] =
      (ProbOracleComp.runWith
        (fun q s => ProbComp.eval (spec.muForgeOracle users n (preKeys ++ kp :: postKeys) q s))
        program []).map (fun (out, logs) => (out, projectUserLog slot logs)) := by
  rw [ProbOracleComp.runWith_simulate]
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun q s =>
      ProbComp.eval (spec.muForgeOracle users n (preKeys ++ kp :: postKeys) q s))
    (oracle' := fun q =>
      ProbOracleComp.runWith (fun q' s => ProbComp.eval (spec.singleForgeOracle n kp.2 q' s))
        (spec.muForgeHandlerAtSlot users replyBound n slot preKeys postKeys q))
    (represent := projectUserLog slot) (fun req logs => ?_) program []
  · simpa only [projectUserLog, List.filterMap_nil] using hsim.symm
  simp only [muForgeOracle, muForgeHandlerAtSlot]
  by_cases hu : (decodeMultiKeyRequest req.2).1 < users n
  · by_cases hlt : (decodeMultiKeyRequest req.2).1 < slot
    · simp only [hu, hlt, ↓reduceIte, list_getD_splice, hpreLen, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_sample, pmf_norm, Function.comp_def]
      congr 1 with step : 1
      cases step.2 <;> simp [projectUserLog, Nat.ne_of_lt hlt]
    · by_cases heq : (decodeMultiKeyRequest req.2).1 = slot
      · simp only [hu, hlt, ↓reduceIte, list_getD_splice, hpreLen]
        simp only [heq, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
          singleForgeOracle, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun step hstep => ?_
        have htake := List.take_of_length_le (hbound (decodeMultiKeyRequest req.2).2 step hstep)
        cases step.2 <;> simp [projectUserLog, htake]
      · simp only [hu, hlt, heq, ↓reduceIte, list_getD_splice, hpreLen,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, pmf_norm, Function.comp_def]
        congr 1 with step : 1
        cases step.2 <;> simp [projectUserLog, heq]
  · simp [hu, ProbOracleComp.runWith_pure, pmf_norm]

private noncomputable def muForgeTargetWin (spec : MUForgeSpec Out LogEntry) (users : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out)) (n slot : ℕ) : Game :=
  ProbComp.eval (do
    let keys ← OracleComp.replicate (users n) (spec.keyGen n)
    let aux := if spec.exposePK then encList encBits (keys.map Prod.fst) else []
    let out ← ((A n aux).runState (spec.muForgeOracle users n keys)).run []
    if out.1.1 = slot then
      let kp := keys.getD slot ([], [])
      return spec.wins n kp.1 kp.2 (projectUserLog slot out.2) out.1.2
    else return false : Experiment)

private noncomputable def muForgeSlotWin (spec : MUForgeSpec Out LogEntry) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ) (A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out))
    (n slot : ℕ) : Game :=
  ProbComp.eval (do
    let kp ← spec.keyGen n
    let preKeys ← OracleComp.replicate slot (spec.keyGen n)
    let postKeys ← OracleComp.replicate (users n - 1 - slot) (spec.keyGen n)
    let aux := if spec.exposePK then
      encList encBits (preKeys.map Prod.fst ++ kp.1 :: postKeys.map Prod.fst) else []
    let out ← ((ProbOracleComp.simulate
      (spec.muForgeHandlerAtSlot users replyBound n slot preKeys postKeys)
      (A n aux)).runState (spec.singleForgeOracle n kp.2)).run []
    return spec.wins n kp.1 kp.2 out.2 out.1.2 : Experiment)

private theorem succProbability_target_le_single_atSlot (spec : MUForgeSpec Out LogEntry)
    (users : ℕ → ℕ) (replyBound : ℕ → List Bool → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out)) {n slot : ℕ} (hslot : slot < users n)
    (hbound : ∀ kp ∈ (ProbComp.eval (spec.keyGen n)).support, ∀ payload,
      ∀ step ∈ (ProbComp.eval (spec.oracleStep n kp.2 payload)).support,
        step.1.length ≤ replyBound n payload) :
    Game.succProbability (spec.muForgeTargetWin users A n slot) ≤
      Game.succProbability (spec.muForgeSlotWin users replyBound A n slot) := by
  have hlen : slot + (users n - 1 - slot + 1) = users n := by omega
  have hsplice := ProbComp.eval_replicate_splice (spec.keyGen n) slot (users n - 1 - slot)
  rw [hlen] at hsplice
  rw [muForgeTargetWin, muForgeSlotWin, ProbComp.eval_bind, ← hsplice]
  simp only [pmf_norm, ProbOracleComp.eval_runState]
  refine Game.succProbability_bind_mono_on_support _ fun kp hkp => ?_
  refine Game.succProbability_bind_mono_on_support _ fun preKeys hpre => ?_
  have hpreLen : preKeys.length = slot :=
    ((ProbComp.mem_support_replicate_iff _ _ _).mp hpre).1
  refine Game.succProbability_bind_mono_on_support _ fun postKeys _ => ?_
  have hmap : (preKeys ++ kp :: postKeys).map Prod.fst =
      preKeys.map Prod.fst ++ kp.1 :: postKeys.map Prod.fst := by
    simp
  simp only [hmap, runWith_muForgeHandlerAtSlot spec users replyBound preKeys postKeys kp hpreLen
    (hbound kp hkp), pmf_norm, list_getD_splice, hpreLen, lt_self_iff_false, ↓reduceIte]
  refine Game.succProbability_bind_mono_on_support _ fun ⟨⟨target, forgery⟩, logs⟩ _ => ?_
  by_cases htarget : target = slot
  · simp [htarget]
  · simp [htarget, Game.succProbability]

private theorem succProbability_bind_le_sum {α : Type} (s : Finset ℕ) (μ : PMF α)
    (f : α → Game) (g : ℕ → α → Game)
    (hfg : ∀ a, Game.succProbability (f a) ≤ ∑ slot ∈ s, Game.succProbability (g slot a)) :
    Game.succProbability (μ.bind f) ≤ ∑ slot ∈ s, Game.succProbability (μ.bind (g slot)) := by
  have hcoe : ∀ G : Game, (Game.succProbability G : ENNReal) = G true :=
    fun G => ENNReal.coe_toNNReal (PMF.apply_ne_top G true)
  rw [← ENNReal.coe_le_coe]
  push_cast
  simp only [hcoe, PMF.bind_apply]
  have hsum_tsum : ∀ t : Finset ℕ,
      ∑ slot ∈ t, ∑' a, μ a * g slot a true = ∑' a, ∑ slot ∈ t, μ a * g slot a true := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih => simp only [Finset.sum_insert hx, ih, tsum_add]
  rw [hsum_tsum]
  refine tsum_le_tsum fun a => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have h := ENNReal.coe_le_coe.mpr (hfg a)
  push_cast at h
  simpa only [hcoe] using h

/-- **Generic `n`-user forgery guessing bound**: whenever `sampleSlot n` is uniform on
`Fin capacity` with `users n ≤ capacity` and `replyBound` bounds supported oracle replies, the
multi-user forgery success probability is at most `capacity` times the single-user forgery success
probability of `muForgeToSingle`. -/
theorem succProbability_muForgeGame_le_mul_single (spec : MUForgeSpec Out LogEntry)
    (users : ℕ → ℕ) (sampleSlot : ℕ → ProbComp ℕ) (replyBound : ℕ → List Bool → ℕ)
    (defaultOut : Out) (A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out))
    (n capacity : ℕ) [NeZero capacity] (hcap : users n ≤ capacity)
    (hlaw : 0 < users n →
      ProbComp.eval (sampleSlot n) = (PMF.uniformOfFintype (Fin capacity)).map Fin.val)
    (hbound : ∀ kp ∈ (ProbComp.eval (spec.keyGen n)).support, ∀ payload,
      ∀ step ∈ (ProbComp.eval (spec.oracleStep n kp.2 payload)).support,
        step.1.length ≤ replyBound n payload) :
    Game.succProbability (ProbComp.eval (spec.muForgeGame users A n)) ≤
      (capacity : ℝ≥0) *
        Game.succProbability (ProbComp.eval (spec.singleForgeGame
          (spec.muForgeToSingle users sampleSlot replyBound defaultOut A) n)) := by
  by_cases hpos : 0 < users n
  · let slotGame (slot : ℕ) : Game :=
      if slot < users n then spec.muForgeSlotWin users replyBound A n slot
      else ProbComp.eval (do let kp ← spec.keyGen n; return spec.wins n kp.1 kp.2 [] defaultOut)
    have hsplit : Game.succProbability (ProbComp.eval (spec.muForgeGame users A n)) ≤
        ∑ slot ∈ Finset.range (users n),
          Game.succProbability (spec.muForgeTargetWin users A n slot) := by
      simp only [muForgeGame, muForgeTargetWin, ProbComp.eval_bind]
      refine succProbability_bind_le_sum _ _ _ _ fun keys =>
        succProbability_bind_le_sum _ _ _ _ fun out => ?_
      by_cases hu : out.1.1 < users n
      · simp only [hu, ↓reduceIte]
        refine le_trans ?_
          (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hu))
        simp
      · simp [hu, Game.succProbability]
    have hsingleEq :
        ProbComp.eval (spec.singleForgeGame
          (spec.muForgeToSingle users sampleSlot replyBound defaultOut A) n) =
        (PMF.uniformOfFintype (Fin capacity)).bind fun i => slotGame i.val := by
      simp only [singleForgeGame, muForgeToSingle, hpos, ↓reduceIte,
        ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
        hlaw hpos, pmf_norm, Function.comp_def]
      pmf_swap with i
      by_cases hi : i.val < users n
      · simp only [slotGame, muForgeSlotWin, hi, ↓reduceIte, ProbOracleComp.eval_runState,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
          pmf_norm, Function.comp_def]
        cases spec.exposePK <;> simp
      · simp [slotGame, hi, ProbOracleComp.runWith_pure, pmf_norm, PMF.map]
    rw [hsingleEq, Game.succProbability_uniform, Fintype.card_fin,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne capacity)),
      Fin.sum_univ_eq_sum_range (f := fun slot => Game.succProbability (slotGame slot))]
    exact hsplit.trans ((Finset.sum_le_sum fun slot hslot => by
      have hlt : slot < users n := Finset.mem_range.mp hslot
      simp only [slotGame, hlt, ↓reduceIte]
      exact spec.succProbability_target_le_single_atSlot users replyBound A hlt hbound).trans
        (Finset.sum_le_sum_of_subset (Finset.range_mono hcap)))
  · have hzero : users n = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero, muForgeGame, Game.succProbability, pmf_norm]

/-- Concrete `ℝ≥0` multi-user forgery guessing bound with exact factor `users n` using the uniform
slot sampler `muUniformSlot`. -/
theorem succProbability_muForgeGame_le_mul_unif (spec : MUForgeSpec Out LogEntry)
    (users : ℕ → ℕ) (replyBound : ℕ → List Bool → ℕ) (defaultOut : Out)
    (A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out)) (n : ℕ)
    (hbound : ∀ kp ∈ (ProbComp.eval (spec.keyGen n)).support, ∀ payload,
      ∀ step ∈ (ProbComp.eval (spec.oracleStep n kp.2 payload)).support,
        step.1.length ≤ replyBound n payload) :
    Game.succProbability (ProbComp.eval (spec.muForgeGame users A n)) ≤
      (users n : ℝ≥0) *
        Game.succProbability (ProbComp.eval (spec.singleForgeGame
          (spec.muForgeToSingle users (muUniformSlot users) replyBound defaultOut A) n)) := by
  by_cases hpos : 0 < users n
  · have : NeZero (users n) := ⟨Nat.ne_of_gt hpos⟩
    exact spec.succProbability_muForgeGame_le_mul_single users (muUniformSlot users)
      replyBound defaultOut A n (users n) le_rfl (fun _ => eval_muUniformSlot) hbound
  · have hzero : users n = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero, muForgeGame, Game.succProbability, pmf_norm]

/-- Concrete `ℝ≥0` multi-user forgery guessing bound for the strict fair-coin oracle-PPT reduction
using `muDyadicSlot`, with factor at most `2 * users n`. -/
theorem succProbability_muForgeGame_le_two_mul_dyadic (spec : MUForgeSpec Out LogEntry)
    (users : ℕ → ℕ) (replyBound : ℕ → List Bool → ℕ) (defaultOut : Out)
    (A : ℕ → List Bool → FunctionOracleComp Unit (ℕ × Out)) (n : ℕ)
    (hbound : ∀ kp ∈ (ProbComp.eval (spec.keyGen n)).support, ∀ payload,
      ∀ step ∈ (ProbComp.eval (spec.oracleStep n kp.2 payload)).support,
        step.1.length ≤ replyBound n payload) :
    Game.succProbability (ProbComp.eval (spec.muForgeGame users A n)) ≤
      ((2 * users n : ℕ) : ℝ≥0) *
        Game.succProbability (ProbComp.eval (spec.singleForgeGame
          (spec.muForgeToSingle users (muDyadicSlot users) replyBound defaultOut A) n)) := by
  by_cases hpos : 0 < users n
  · refine le_two_mul_of_dyadic_bound hpos fun hcap => ?_
    exact spec.succProbability_muForgeGame_le_mul_single users (muDyadicSlot users)
      replyBound defaultOut A n (dyadicSize (users n - 1)) hcap
      (fun _ => eval_muDyadicSlot hpos) hbound
  · have hzero : users n = 0 := Nat.eq_zero_of_not_pos hpos
    simp [hzero, muForgeGame, Game.succProbability, pmf_norm]

/-! ### Asymptotic Multi-User Unforgeability -/

/-- **Asymptotic multi-user forgery theorem**: single-user unforgeability implies `users n`-user
unforgeability for any unary polynomial-time user count `users : ℕ → ℕ`, via the certified strict
oracle-PPT dyadic guessing reduction `muForgeToSingle`. -/
theorem muForgeSecure_of_single (spec : MUForgeSpec Out LogEntry)
    {encOut : Out ↪ List Bool} {users : ℕ → ℕ} (defaultOut : Out)
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) spec.keyGen)
    (horacleReply : IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$> spec.oracleStep p.1 p.2.1 p.2.2))
    (hsingle : Game.Indistinguishable
      (fun A n => ProbComp.eval (spec.singleForgeGame A n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encOut)) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (spec.muForgeGame users A n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT (encProd encUnary encOut)) := by
  obtain ⟨replyBound, hreplyPoly, hbound⟩ :=
    spec.exists_muForge_reply_length_bound hkeyGen horacleReply
  refine Game.Indistinguishable.of_reduction hsingle
    (spec.muForgeToSingle users (muDyadicSlot users) replyBound defaultOut)
    (fun A hA => spec.isOraclePPT_muForgeToSingle defaultOut husers (isPPTOn_muDyadicSlot husers)
      hkeyGen horacleReply hreplyPoly hA)
    (fun A _ => ⟨fun n => 2 * users n, fun _ => 0,
      polynomiallyBounded_two_mul_of_unary husers, negligible_zero, fun n => ?_⟩)
  simpa only [Game.advantage_pure_false, add_zero] using
    spec.succProbability_muForgeGame_le_two_mul_dyadic users replyBound defaultOut A n (hbound n)

end MUForgeSpec

end Cslib.Crypto
