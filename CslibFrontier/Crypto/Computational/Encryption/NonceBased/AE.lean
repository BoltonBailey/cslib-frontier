/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Real-or-random nonce-respecting authenticated encryption (`AE`)

This module defines real-or-random nonce-respecting authenticated encryption (`NonceCipher.AE`)
for deterministic nonce-based ciphers with associated data (`NonceCipher`), and proves that `AE`
implies both associated-data chosen-plaintext security (`INDCPAAD`) and ciphertext integrity
(`INTCTXT`, and hence single-forgery `CiphertextIntegrity` and Boneh–Shoup `AEAD`), via explicit
uniform strict oracle-PPT reductions with concrete advantage bounds.

In the real world (`aeRealOracle`, `aeRealExperiment`, `aeRealGame`), a key `k ← sampleKey` is
sampled once, encryption queries `(msg, ad, nonce)` satisfying `validMsg`, `validNonce`, and
nonce uniqueness return `some (E.encrypt k msg ad nonce)` while logging `(ct, ad, nonce)`, and
decryption queries `(ct, ad, nonce)` with `ok = true`, `validNonce nonce`, and
`(ct, ad, nonce) ∉ log` return `E.decrypt k ct ad nonce` (replayed triples and invalid-nonce
queries return `none`). In the ideal world (`aeIdealOracle`, `aeIdealExperiment`, `aeIdealGame`),
admissible unique-nonce encryption queries return a fresh uniform ciphertext sampled from
`sampleCt msg` (at word level, `BitString.sampleList (ctLen n msg.length)`), and every decryption
query returns `none`. In both worlds, any invalid or nonce-repeating encryption query sets
`ok := false`, returns `none` on all subsequent queries, and forces the final experiment output
`ok && guess` to `false`.

## Main definitions

* `Cslib.Crypto.NonceCipher.AEState`, `Cslib.Crypto.NonceCipher.AEIdealState`: structured states
  for the real and ideal nonce-respecting AE challengers.
* `Cslib.Crypto.NonceCipher.aeRealOracle`, `Cslib.Crypto.NonceCipher.aeIdealOracle`,
  `Cslib.Crypto.NonceCipher.aeRealExperiment`, `Cslib.Crypto.NonceCipher.aeIdealExperiment`,
  `Cslib.Crypto.NonceCipher.aeRealGame`, `Cslib.Crypto.NonceCipher.aeIdealGame`,
  `Cslib.Crypto.NonceCipher.AE`: real-or-random nonce-respecting AE experiments and asymptotic
  security predicate.
* `Cslib.Crypto.NonceCipher.cpaToAEHandler`, `Cslib.Crypto.NonceCipher.cpaToAEAdversary`:
  explicit reduction from `INDCPAAD` to `AE`.
* `Cslib.Crypto.NonceCipher.intCtxtToAEHandler`, `Cslib.Crypto.NonceCipher.intCtxtToAEAdversary`:
  explicit reduction from `INTCTXT` to `AE`.

## Main results

* `Cslib.Crypto.NonceCipher.eval_aeRealExperiment`,
  `Cslib.Crypto.NonceCipher.eval_aeIdealExperiment`: `ProbOracleComp.runWith` output-distribution
  equations.
* `Cslib.Crypto.NonceCipher.isOraclePPT_cpaToAEAdversary`,
  `Cslib.Crypto.NonceCipher.advantage_cpaExperiment_le_ae`,
  `Cslib.Crypto.NonceCipher.AE.indcpaAD`: `AE` implies `INDCPAAD` with concrete triangle bound.
* `Cslib.Crypto.NonceCipher.isOraclePPT_intCtxtToAEAdversary`,
  `Cslib.Crypto.NonceCipher.succProbability_verifyIntCtxtGame_eq_ae`,
  `Cslib.Crypto.NonceCipher.AE.intCtxt`, `Cslib.Crypto.NonceCipher.AE.ciphertextIntegrity`,
  `Cslib.Crypto.NonceCipher.AE.aead`:
  `AE` implies `INTCTXT`, `CiphertextIntegrity`, and `AEAD`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 9.5 (Definitions 9.7–9.9, printed pp. 378–379).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 5.2.1 (Definition 5.4, real/ideal AE paradigm, pp. 152–153).
-/

public section

namespace Cslib.Crypto.NonceCipher

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Typed real and ideal nonce-respecting AE experiments -/

section Typed

variable {K M D C N : Type}

/-- State of the real nonce-respecting AE challenger: tracks encryption admissibility `ok`, used
nonces `seenNonces`, and logged `(ct, ad, nonce)` triples `log`. -/
structure AEState (C D N : Type) where
  /-- Whether all encryption queries so far satisfied domain and unique-nonce rules. -/
  ok : Bool
  /-- Nonces already used in encryption queries. -/
  seenNonces : List N
  /-- `(ct, ad, nonce)` triples returned by earlier encryption queries. -/
  log : List (DecQuery C D N)

/-- State of the ideal nonce-respecting AE challenger: tracks encryption admissibility `ok` and
used nonces `seenNonces`. -/
structure AEIdealState (N : Type) where
  /-- Whether all encryption queries so far satisfied domain and unique-nonce rules. -/
  ok : Bool
  /-- Nonces already used in encryption queries. -/
  seenNonces : List N

/-- Real-world two-channel oracle for nonce-respecting AE:
* `Sum.inl q` (encryption): if `st.ok`, `validMsg q.msg`, `validNonce q.nonce`, and
  `q.nonce ∉ st.seenNonces`, encrypt `ct := E.encrypt k q.msg q.ad q.nonce`, log
  `⟨ct, q.ad, q.nonce⟩`, and return `some ct`; otherwise set `ok := false` and return `none`.
* `Sum.inr q` (decryption): if `st.ok`, `validNonce q.nonce`, and `q ∉ st.log`, return
  `E.decrypt k q.ct q.ad q.nonce`; otherwise return `none`. -/
@[expose]
def aeRealOracle [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validNonce : N → Bool) (k : K)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (AEState C D N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query) :=
  fun st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q.nonce ∉ st.seenNonces) then
        let ct := E.encrypt k q.msg q.ad q.nonce
        pure (some ct, ⟨true, q.nonce :: st.seenNonces, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
      else
        pure (none, ⟨false, st.seenNonces, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        pure (E.decrypt k q.ct q.ad q.nonce, st)
      else
        pure (none, st)

/-- Ideal-world two-channel oracle for nonce-respecting real-or-random AE:
* `Sum.inl q` (encryption): if `st.ok`, `validMsg q.msg`, `validNonce q.nonce`, and
  `q.nonce ∉ st.seenNonces`, draw a fresh ciphertext `ct ← sampleCt q.msg`, record `q.nonce`, and
  return `some ct`; otherwise set `ok := false` and return `none`.
* `Sum.inr _` (decryption): always returns `none` without changing `st`. -/
@[expose]
def aeIdealOracle [DecidableEq N] (sampleCt : M → ProbComp C)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (AEIdealState N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query) :=
  fun st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q.nonce ∉ st.seenNonces) then do
        let ct ← sampleCt q.msg
        return (some ct, ⟨true, q.nonce :: st.seenNonces⟩)
      else
        pure (none, ⟨false, st.seenNonces⟩)
    | Sum.inr _ =>
      pure (none, st)

/-- Typed real-world nonce-respecting AE experiment: sample `k ← sampleKey`, run `adversary`
against `E.aeRealOracle validMsg validNonce k`, and return `st.ok && guess`. -/
@[expose]
noncomputable def aeRealExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp Bool := do
  let k ← sampleKey
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.aeRealOracle validMsg validNonce k))
      adversary).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Typed ideal-world nonce-respecting AE experiment: run `adversary` against
`aeIdealOracle sampleCt validMsg validNonce`, and return `st.ok && guess`. -/
@[expose]
noncomputable def aeIdealExperiment [DecidableEq N]
    (sampleCt : M → ProbComp C) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (aeIdealOracle (D := D) sampleCt validMsg validNonce))
      adversary).run ⟨true, []⟩
  return (st.ok && guess)

/-- Output distribution of `NonceCipher.aeRealExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_aeRealExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (E.aeRealExperiment sampleKey validMsg validNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.aeRealOracle validMsg validNonce k q st))
          adversary ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [aeRealExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

/-- Output distribution of `NonceCipher.aeIdealExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_aeIdealExperiment [DecidableEq N]
    (sampleCt : M → ProbComp C) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (aeIdealExperiment (D := D) sampleCt validMsg validNonce adversary) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval (aeIdealOracle (D := D) sampleCt validMsg validNonce q st))
        adversary ⟨true, []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [aeIdealExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

end Typed

/-! ### Word-level real-or-random nonce-respecting AE games -/

/-- Word-level real nonce-respecting AE game, adapting a two-channel distinguisher via
`aeadTwoChannelCodec`. -/
@[expose]
noncomputable def aeRealGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Bool Bool) : ProbComp Bool :=
  E.aeRealExperiment sampleKey validMsg validNonce (aeadTwoChannelCodec.adapt adversary)

/-- Word-level ideal nonce-respecting AE game with ciphertext-length schedule `ctLen`, sampling
uniform `(ctLen msg.length)`-bit ciphertexts on admissible unique-nonce encryption queries and
rejecting every decryption query. -/
@[expose]
noncomputable def aeIdealGame (ctLen : ℕ → ℕ) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Bool Bool) : ProbComp Bool :=
  aeIdealExperiment (D := List Bool) (fun msg => BitString.sampleList (ctLen msg.length))
    validMsg validNonce (aeadTwoChannelCodec.adapt adversary)

/-- Real-or-random nonce-respecting authenticated encryption (`AE`) for a family of word-level
nonce-based ciphers with associated data and ciphertext-length schedule `ctLen`. This uniform
strict oracle-PPT totalization with fixed canonical word codec `aeadTwoChannelCodec` is novel to
this library (modeled on the real-or-random nonce-based AEAD paradigm of Rogaway (2002) and the
real/ideal AE paradigm of Katz and Lindell, omitting primary-paper page locators). It implies
`INDCPAAD`, `INTCTXT`, `CiphertextIntegrity`, and `AEAD`, and is implied by misuse-resistant
`MRAE`. -/
@[expose]
def AE (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval ((E n).aeRealGame (sampleKey n) (validMsg n) (validNonce n)
      (A n [])))
    (fun A n => ProbComp.eval (aeIdealGame (ctLen n) (validMsg n) (validNonce n) (A n [])))
    (IsOraclePPT encBool)

/-! ### `AE` implies `INDCPAAD` -/

/-- Stateful 1-bit handler for `cpaToAEAdversary`: tracks whether every decodable CPA query so far
satisfied `valid pair.msg₀ pair.msg₁`. On a decodable query with `okValid && valid`, forwards
`⟨pair.select b, ad, nonce⟩` to the AE encryption channel `false`, truncating the reply to
`ctLen (pair.select b).length + 1`. -/
@[expose]
noncomputable def cpaToAEHandler (valid : List Bool → List Bool → Bool) (ctLen : ℕ → ℕ) (b : Bool)
    (request : Unit × List Bool) : StateT Bool (FunctionOracleComp Bool) (List Bool) :=
  fun okValid =>
    match adCPACodec.decodeQuery request with
    | none => pure ([], okValid)
    | some (pair, ad, nonce) =>
      if okValid && valid pair.msg₀ pair.msg₁ then
        let msg := pair.select b
        (fun ct => (ct, true)) <$>
          (List.take (ctLen msg.length + 1) <$>
            ProbOracleComp.query (false, encEncQuery encBits encBits encBits ⟨msg, ad, nonce⟩))
      else
        pure ([], false)

/-- Reduction from `INDCPAAD` (`cpaExperiment`) to `AE` (`aeRealGame` / `aeIdealGame`): run the
CPA distinguisher against `cpaToAEHandler (valid n) (ctLen n) b` and return `okValid && guess`. -/
@[expose]
noncomputable def cpaToAEAdversary (valid : ℕ → List Bool → List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) (b : Bool) (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun n _ => do
    let (guess, okValid) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (cpaToAEHandler (valid n) (ctLen n) b))
      (adversary n [])).run true
    return (okValid && guess)

private theorem cpaToAEHandler_eq_ite (valid : List Bool → List Bool → Bool) (ctLen : ℕ → ℕ)
    (b : Bool) (request : Unit × List Bool) (okValid : Bool) :
    cpaToAEHandler valid ctLen b request okValid =
      let m₀ := undelimit request.2
      let rest₁ := dropDelimited request.2
      let m₁ := undelimit rest₁
      let rest₂ := dropDelimited rest₁
      let ad := undelimit rest₂
      let nonce := dropDelimited rest₂
      if delimit m₀ ++ delimit m₁ ++ delimit ad ++ nonce == request.2 then
        if okValid && valid m₀ m₁ then
          let msg := if b then m₁ else m₀
          (fun ct => (ct, true)) <$>
            (List.take (ctLen msg.length + 1) <$>
              ProbOracleComp.query (false, encEncQuery encBits encBits encBits ⟨msg, ad, nonce⟩))
        else
          pure ([], false)
      else
        pure ([], okValid) := by
  unfold cpaToAEHandler
  rw [adCPACodec_decodeQuery_eq_ite]
  dsimp only [MessagePair.select]
  split_ifs <;> simp_all

/-- `cpaToAEAdversary` preserves uniform strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_cpaToAEAdversary {valid : ℕ → List Bool → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hvalid : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => valid n m₀ m₁)
      encValidPairInput encBool)
    (hctLen : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (b : Bool) {adversary : ℕ → List Bool → FunctionOracleComp Unit Bool}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cpaToAEAdversary valid ctLen b adversary) := by
  have hhandler : IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) (encFinEnum Unit) encBool)
      (encProd encBits encBool)
      (fun ((caller, req, okValid) : (ℕ × List Bool) × (Unit × List Bool) × Bool) =>
        cpaToAEHandler (valid caller.1) (ctLen caller.1) b req okValid) := by
    simp_rw [cpaToAEHandler_eq_ite]
    cases b <;> realize_ppt [encHandlerCall, encEncQuery]
  have _ := hadversary.run_interpret_preprocess_open_of_finite
    (input := encProd encUnary encBits) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encBool)
    (handler := fun caller : ℕ × List Bool => cpaToAEHandler (valid caller.1) (ctLen caller.1) b)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => true) (by realize_ppt) hhandler (.const true)
  realize_ppt [cpaToAEAdversary]

/-- In the real AE world, `cpaToAEAdversary valid ctLen b adversary` has the exact same output
distribution as `cpaExperiment` with challenge bit `b`. -/
theorem eval_aeRealGame_cpaToAEAdversary
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → Bool) (validMsg validNonce : List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool)
    (b : Bool) (n : ℕ)
    (hadm : ∀ m₀ m₁, valid n m₀ m₁ = true → validMsg m₀ = true ∧ validMsg m₁ = true)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctLen n)) :
    ProbComp.eval (E.aeRealGame sampleKey validMsg validNonce
        (cpaToAEAdversary valid ctLen b adversary n [])) =
      ProbComp.eval (E.cpaExperiment sampleKey (valid n) validNonce
        (adCPACodec.adapt (adversary n [])) b) := by
  simp only [aeRealGame, eval_aeRealExperiment, eval_cpaExperiment, cpaToAEAdversary]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [aeadTwoChannelCodec.runWith_adapt, adCPACodec.runWith_adapt]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  let oOuter : Bool × List Bool →
      StateT (AEState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    aeadTwoChannelCodec.functionOracle (fun q st =>
      ProbComp.eval (E.aeRealOracle validMsg validNonce k q st))
  let oTarget : Unit × List Bool →
      StateT (Bool × List (List Bool)) PMF (List Bool) :=
    adCPACodec.functionOracle (fun q st =>
      ProbComp.eval (E.cpaOracle (valid n) validNonce k b q st))
  let rep : Bool → AEState (List Bool) (List Bool) (List Bool) → Bool × List (List Bool) :=
    fun okValid st => (okValid && st.ok, st.seenNonces)
  have hsim := ProbOracleComp.runWith_run_interpret_map_state
    (cpaToAEHandler (valid n) (ctLen n) b) oOuter oTarget rep (fun req okValid st => ?_)
    (adversary n []) true ⟨true, [], []⟩
  · have hmap := congrArg (PMF.map fun (guess, ok, _) => ok && guess) hsim
    simp only [PMF.map_comp, Function.comp_def, rep, Bool.and_comm, Bool.true_and] at hmap
    simpa only [PMF.map, Function.comp_def, Bool.and_comm, Bool.and_left_comm] using hmap
  · dsimp only [cpaToAEHandler, StateT.run, rep]
    cases hdec : adCPACodec.decodeQuery req with
    | none =>
      dsimp only [oTarget]
      rw [OracleCodec.functionOracle_stateT_of_none _ _ hdec]
      simp only [runWith_norm, pmf_norm]
    | some q =>
      rcases q with ⟨pair, ad, nonce⟩
      by_cases hv : (okValid && valid n pair.msg₀ pair.msg₁) = true
      · have hqOut :
            aeadTwoChannelCodec.decodeQuery
              (false, encEncQuery encBits encBits encBits ⟨pair.select b, ad, nonce⟩) =
              some (Sum.inl ⟨pair.select b, ad, nonce⟩) := by
          simp [aeadTwoChannelCodec]
        simp only [hv, ↓reduceIte, Functor.map_map, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query]
        dsimp only [oOuter, oTarget]
        rw [OracleCodec.functionOracle_stateT_of_some _ _ hqOut,
          OracleCodec.functionOracle_stateT_of_some _ _ hdec]
        dsimp only [aeRealOracle, cpaOracle]
        simp only [Bool.and_eq_true] at hv
        have hmsg : validMsg (pair.select b) = true := by
          cases b <;> [exact (hadm _ _ hv.2).1; exact (hadm _ _ hv.2).2]
        simp only [hv.1, hv.2, hmsg, Bool.true_and, Bool.and_true]
        split_ifs with hcond
        · simp only [pmf_norm, Prod.map, id_eq, Bool.true_and, aeadTwoChannelCodec_encodeReply_inl]
          dsimp only [adCPACodec]
          simp only [Bool.and_eq_true] at hcond
          rw [take_encSilentOption_some_of_le (hct k hk (pair.select b) ad nonce hmsg hcond.1.2)]
        · simp only [pmf_norm, Prod.map, id_eq, Bool.true_and, aeadTwoChannelCodec_encodeReply_inl]
          dsimp only [adCPACodec]
          simp only [encSilentOption_none, List.take_nil]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]
        dsimp only [oTarget]
        rw [OracleCodec.functionOracle_stateT_of_some _ _ hdec]
        dsimp only [cpaOracle, adCPACodec]
        have hv' : (okValid && st.ok && valid n pair.msg₀ pair.msg₁) = false := by
          cases okValid <;> cases hval : valid n pair.msg₀ pair.msg₁ <;> simp_all
        simp only [hv', Bool.false_and, Bool.false_eq_true, ↓reduceIte, pmf_norm,
          encSilentOption_none]

/-- In the ideal AE world, `cpaToAEAdversary` does not depend on the challenge bit `b` whenever
admissible pairs `(m₀, m₁)` satisfy `validMsg m₀`, `validMsg m₁`, and
`ctLen n m₀.length = ctLen n m₁.length`. -/
theorem eval_aeIdealGame_cpaToAEAdversary
    (valid : ℕ → List Bool → List Bool → Bool) (validMsg validNonce : List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ)
    (hadm : ∀ m₀ m₁, valid n m₀ m₁ = true →
      validMsg m₀ = true ∧ validMsg m₁ = true ∧ ctLen n m₀.length = ctLen n m₁.length) :
    ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce
        (cpaToAEAdversary valid ctLen true adversary n [])) =
      ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce
        (cpaToAEAdversary valid ctLen false adversary n [])) := by
  simp only [aeIdealGame, eval_aeIdealExperiment, cpaToAEAdversary]
  rw [aeadTwoChannelCodec.runWith_adapt, aeadTwoChannelCodec.runWith_adapt]
  simp only [runWith_norm, pmf_norm]
  congr 1
  congr 1
  funext req ⟨okValid, st⟩
  dsimp only [cpaToAEHandler, StateT.run]
  cases hdec : adCPACodec.decodeQuery req with
  | none => rfl
  | some q =>
    rcases q with ⟨pair, ad, nonce⟩
    by_cases hv : (okValid && valid n pair.msg₀ pair.msg₁) = true
    · have hq₁ :
          aeadTwoChannelCodec.decodeQuery
            (false, encEncQuery encBits encBits encBits ⟨pair.select true, ad, nonce⟩) =
            some (Sum.inl ⟨pair.select true, ad, nonce⟩) := by
        simp [aeadTwoChannelCodec]
      have hq₀ :
          aeadTwoChannelCodec.decodeQuery
            (false, encEncQuery encBits encBits encBits ⟨pair.select false, ad, nonce⟩) =
            some (Sum.inl ⟨pair.select false, ad, nonce⟩) := by
        simp [aeadTwoChannelCodec]
      simp only [hv, ↓reduceIte, Functor.map_map, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query]
      rw [OracleCodec.functionOracle_stateT_of_some _ _ hq₁,
        OracleCodec.functionOracle_stateT_of_some _ _ hq₀]
      dsimp only [aeIdealOracle, aeadTwoChannelCodec]
      simp only [Bool.and_eq_true] at hv
      obtain ⟨hm₀, hm₁, hlen⟩ := hadm pair.msg₀ pair.msg₁ hv.2
      simp only [MessagePair.select, Bool.cond_true, Bool.cond_false, hm₀, hm₁, hlen]
      rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- Concrete triangle bound: the `INDCPAAD` advantage of `adversary` is at most the sum of the
`AE` advantages of `cpaToAEAdversary valid ctLen false adversary` and
`cpaToAEAdversary valid ctLen true adversary`. -/
theorem advantage_cpaExperiment_le_ae
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → Bool) (validMsg validNonce : List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ)
    (hadm : ∀ m₀ m₁, valid n m₀ m₁ = true →
      validMsg m₀ = true ∧ validMsg m₁ = true ∧ ctLen n m₀.length = ctLen n m₁.length)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctLen n)) :
    Game.advantage
        (ProbComp.eval (E.cpaExperiment sampleKey (valid n) validNonce
          (adCPACodec.adapt (adversary n [])) false))
        (ProbComp.eval (E.cpaExperiment sampleKey (valid n) validNonce
          (adCPACodec.adapt (adversary n [])) true)) ≤
      Game.advantage
          (ProbComp.eval (E.aeRealGame sampleKey validMsg validNonce
            (cpaToAEAdversary valid ctLen false adversary n [])))
          (ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce
            (cpaToAEAdversary valid ctLen false adversary n []))) +
        Game.advantage
          (ProbComp.eval (E.aeRealGame sampleKey validMsg validNonce
            (cpaToAEAdversary valid ctLen true adversary n [])))
          (ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce
            (cpaToAEAdversary valid ctLen true adversary n []))) := by
  have hadm' : ∀ m₀ m₁, valid n m₀ m₁ = true → validMsg m₀ = true ∧ validMsg m₁ = true := by
    intro m₀ m₁ h
    rcases hadm m₀ m₁ h with ⟨hm₀, hm₁, _⟩
    exact ⟨hm₀, hm₁⟩
  game_trans using [
    eval_aeRealGame_cpaToAEAdversary E sampleKey valid validMsg validNonce ctLen adversary false n
      hadm' hct,
    le_rfl,
    (eval_aeIdealGame_cpaToAEAdversary valid validMsg validNonce ctLen adversary n hadm).symm,
    le_rfl,
    eval_aeRealGame_cpaToAEAdversary E sampleKey valid validMsg validNonce ctLen adversary true n
      hadm' hct]

/-- Real-or-random nonce-respecting AE security implies associated-data IND-CPA security
(`INDCPAAD`). -/
theorem AE.indcpaAD
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → Bool}
    {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hvalidPoly : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => valid n m₀ m₁)
      encValidPairInput encBool)
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadm : ∀ n m₀ m₁, valid n m₀ m₁ = true →
      validMsg n m₀ = true ∧ validMsg n m₁ = true ∧ ctLen n m₀.length = ctLen n m₁.length)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hae : AE E sampleKey validMsg validNonce ctLen) :
    INDCPAAD E sampleKey valid validNonce := by
  intro adversary hadversary
  have hfalse := hae _ (isOraclePPT_cpaToAEAdversary hvalidPoly hctLenPoly false hadversary)
  have htrue := hae _ (isOraclePPT_cpaToAEAdversary hvalidPoly hctLenPoly true hadversary)
  negligible using fun n =>
    advantage_cpaExperiment_le_ae (E n) (sampleKey n) valid (validMsg n) (validNonce n) ctLen
      adversary n (hadm n) (hct n)

/-! ### `AE` implies `INTCTXT` and `AEAD` -/

/-- Stateful 1-bit handler for `intCtxtToAEAdversary`: forwards decodable encryption requests on
channel `false` (truncating replies to `ctLen q.msg.length + 1`), forwards decodable verification
requests on channel `true` using `List.take 1` of the AE decryption reply, latches `forged := true`
whenever a decryption reply starts with `true`, and returns `encBool accepted` to the `INT-CTXT`
adversary. -/
@[expose]
noncomputable def intCtxtToAEHandler (ctLen : ℕ → ℕ) (request : Bool × List Bool) :
    StateT Bool (FunctionOracleComp Bool) (List Bool) :=
  fun forged =>
    if request.1 then
      match decodeDecQuery request.2 with
      | none => pure ([], forged)
      | some _ =>
        (fun head =>
          let accepted := head == [true]
          (encBool accepted, forged || accepted)) <$>
          (List.take 1 <$> ProbOracleComp.query (true, request.2))
    else
      match decodeEncQuery request.2 with
      | none => pure ([], forged)
      | some q =>
        (fun ct => (ct, forged)) <$>
          (List.take (ctLen q.msg.length + 1) <$> ProbOracleComp.query (false, request.2))

/-- Reduction from `INTCTXT` (`verifyIntCtxtGame`) to `AE` (`aeRealGame` / `aeIdealGame`): run
`adversary n []` against `intCtxtToAEHandler (ctLen n)` starting from `forged = false`, and output
the final `forged` bit. -/
@[expose]
noncomputable def intCtxtToAEAdversary (ctLen : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun n _ => do
    let (_, forged) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (intCtxtToAEHandler (ctLen n)))
      (adversary n [])).run false
    return forged

private theorem intCtxtToAEHandler_eq_ite (ctLen : ℕ → ℕ) (request : Bool × List Bool)
    (forged : Bool) :
    intCtxtToAEHandler ctLen request forged =
      let w₀ := undelimit request.2
      let rest := dropDelimited request.2
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if request.1 then
        if delimit w₀ ++ delimit ad ++ nonce == request.2 then
          (fun head =>
            let accepted := head == [true]
            (encBool accepted, forged || accepted)) <$>
            (List.take 1 <$> ProbOracleComp.query (true, request.2))
        else
          pure ([], forged)
      else
        if delimit w₀ ++ delimit ad ++ nonce == request.2 then
          (fun ct => (ct, forged)) <$>
            (List.take (ctLen w₀.length + 1) <$> ProbOracleComp.query (false, request.2))
        else
          pure ([], forged) := by
  unfold intCtxtToAEHandler
  rw [decodeDecQuery_eq_ite, decodeEncQuery_eq_ite]
  dsimp only
  split_ifs <;> rfl

/-- `intCtxtToAEAdversary` preserves uniform strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_intCtxtToAEAdversary {ctLen : ℕ → ℕ → ℕ}
    (hctLen : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (intCtxtToAEAdversary ctLen adversary) := by
  have hhandler : IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) encBool encBool)
      (encProd encBits encBool)
      (fun ((caller, req, forged) : (ℕ × List Bool) × (Bool × List Bool) × Bool) =>
        intCtxtToAEHandler (ctLen caller.1) req forged) := by
    simp_rw [intCtxtToAEHandler_eq_ite]
    realize_ppt [encHandlerCall]
  have _ := hadversary.run_interpret_preprocess_open_of_finite
    (input := encProd encUnary encBits) (operationEncoding := encBool)
    (stateEncoding := encBool)
    (handler := fun caller : ℕ × List Bool => intCtxtToAEHandler (ctLen caller.1))
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => false) (by realize_ppt) hhandler (.const false)
  realize_ppt [intCtxtToAEAdversary]

/-- In the real AE world, `intCtxtToAEAdversary ctLen adversary` has the exact same output
distribution as `verifyIntCtxtGame`. -/
theorem eval_aeRealGame_intCtxtToAEAdversary
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctLen n)) :
    ProbComp.eval (E.aeRealGame sampleKey validMsg validNonce
        (intCtxtToAEAdversary ctLen adversary n [])) =
      ProbComp.eval (E.verifyIntCtxtGame sampleKey validMsg validNonce (adversary n [])) := by
  simp only [aeRealGame, verifyIntCtxtGame, eval_aeRealExperiment, eval_verifyIntCtxtExperiment,
    intCtxtToAEAdversary]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [aeadTwoChannelCodec.runWith_adapt, intCtxtTwoChannelCodec.runWith_adapt]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  let oOuter : Bool × List Bool →
      StateT (AEState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    aeadTwoChannelCodec.functionOracle (fun q st =>
      ProbComp.eval (E.aeRealOracle validMsg validNonce k q st))
  let oTarget : Bool × List Bool →
      StateT (VerifyIntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    intCtxtTwoChannelCodec.functionOracle (fun q st =>
      ProbComp.eval (E.verifyIntCtxtOracle validMsg validNonce k q st))
  let rep : Bool → AEState (List Bool) (List Bool) (List Bool) →
      VerifyIntCtxtState (List Bool) (List Bool) (List Bool) :=
    fun forged st => ⟨st.ok, forged, st.seenNonces, st.log⟩
  have hsim := ProbOracleComp.runWith_run_interpret_map_state
    (intCtxtToAEHandler (ctLen n)) oOuter oTarget rep (fun req forged st => ?_)
    (adversary n []) false ⟨true, [], []⟩
  · have hmap := congrArg (PMF.map fun (_, st) => st.ok && st.forged) hsim
    simp only [PMF.map_comp, Function.comp_def, rep] at hmap
    simpa only [PMF.map, Function.comp_def] using hmap
  · rcases req with ⟨ch, word⟩
    cases ch
    · dsimp only [intCtxtToAEHandler, StateT.run, rep]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hdec : decodeEncQuery word with
      | none =>
        have hqTar : intCtxtTwoChannelCodec.decodeQuery (false, word) = none := by
          simp [intCtxtTwoChannelCodec, hdec]
        dsimp only [oTarget]
        rw [OracleCodec.functionOracle_stateT_of_none _ _ hqTar]
        simp only [runWith_norm, pmf_norm]
      | some q =>
        have hqOut : aeadTwoChannelCodec.decodeQuery (false, word) = some (Sum.inl q) := by
          simp [aeadTwoChannelCodec, hdec]
        have hqTar : intCtxtTwoChannelCodec.decodeQuery (false, word) = some (Sum.inl q) := by
          simp [intCtxtTwoChannelCodec, hdec]
        simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
        dsimp only [oOuter, oTarget]
        rw [OracleCodec.functionOracle_stateT_of_some _ _ hqOut,
          OracleCodec.functionOracle_stateT_of_some _ _ hqTar]
        dsimp only [aeRealOracle, verifyIntCtxtOracle]
        split_ifs with hcond
        · simp only [pmf_norm, Prod.map, id_eq, aeadTwoChannelCodec_encodeReply_inl,
            intCtxtTwoChannelCodec_encodeReply_inl]
          simp only [Bool.and_eq_true] at hcond
          rw [take_encSilentOption_some_of_le (hct k hk q.msg q.ad q.nonce hcond.1.1.2 hcond.1.2)]
        · simp only [pmf_norm, Prod.map, id_eq, aeadTwoChannelCodec_encodeReply_inl,
            intCtxtTwoChannelCodec_encodeReply_inl, encSilentOption_none, List.take_nil]
    · dsimp only [intCtxtToAEHandler, StateT.run, rep]
      simp only [↓reduceIte]
      cases hdec : decodeDecQuery word with
      | none =>
        have hqTar : intCtxtTwoChannelCodec.decodeQuery (true, word) = none := by
          simp [intCtxtTwoChannelCodec, hdec]
        dsimp only [oTarget]
        rw [OracleCodec.functionOracle_stateT_of_none _ _ hqTar]
        simp only [runWith_norm, pmf_norm]
      | some q =>
        have hqOut : aeadTwoChannelCodec.decodeQuery (true, word) = some (Sum.inr q) := by
          simp [aeadTwoChannelCodec, hdec]
        have hqTar : intCtxtTwoChannelCodec.decodeQuery (true, word) = some (Sum.inr q) := by
          simp [intCtxtTwoChannelCodec, hdec]
        simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
        dsimp only [oOuter, oTarget]
        rw [OracleCodec.functionOracle_stateT_of_some _ _ hqOut,
          OracleCodec.functionOracle_stateT_of_some _ _ hqTar]
        dsimp only [aeRealOracle, verifyIntCtxtOracle]
        split_ifs with hcond
        · simp only [pmf_norm, Prod.map, id_eq, aeadTwoChannelCodec_encodeReply_inr,
            intCtxtTwoChannelCodec_encodeReply_inr]
          simp only [Bool.and_eq_true] at hcond
          cases E.decrypt k q.ct q.ad q.nonce <;> simp [hcond.1.1]
        · have hne : (([] : List Bool) == [true]) = false := rfl
          simp only [pmf_norm, Prod.map, id_eq, aeadTwoChannelCodec_encodeReply_inr,
            intCtxtTwoChannelCodec_encodeReply_inr, encSilentOption_none, List.take_nil, hne,
            Bool.or_false]

/-- In the ideal AE world, `intCtxtToAEAdversary` always outputs `false` because every ideal
decryption query returns `none` (`[]`). -/
theorem eval_aeIdealGame_intCtxtToAEAdversary
    (validMsg validNonce : List Bool → Bool) (ctLen : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce
        (intCtxtToAEAdversary ctLen adversary n [])) = PMF.pure false := by
  simp only [aeIdealGame, eval_aeIdealExperiment, intCtxtToAEAdversary]
  rw [aeadTwoChannelCodec.runWith_adapt]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  let oOuter : Bool × List Bool → StateT (AEIdealState (List Bool)) PMF (List Bool) :=
    aeadTwoChannelCodec.functionOracle (fun q s =>
      ProbComp.eval (aeIdealOracle (D := List Bool)
        (fun msg => BitString.sampleList (ctLen n msg.length)) validMsg validNonce q s))
  have hinv := ProbOracleComp.runWith_invariant
    (fun req (st : Bool × AEIdealState (List Bool)) =>
      (ProbOracleComp.runWith oOuter
        ((intCtxtToAEHandler (ctLen n) req).run st.1) st.2).map
        fun ((a, s'), e') => (a, s', e'))
    (fun st => st.1 = false)
    (fun req st hst a st' hmem => by
      rcases st with ⟨f, s⟩
      rcases st' with ⟨f', s'⟩
      dsimp only at hst ⊢
      supp_cases hmem with ⟨⟨⟨_, _⟩, _⟩, hsupp, ⟨_, rfl, rfl⟩⟩
      rcases req with ⟨ch, word⟩
      cases ch
      · dsimp only [intCtxtToAEHandler, StateT.run] at hsupp
        simp only [Bool.false_eq_true, ↓reduceIte] at hsupp
        cases hdec : decodeEncQuery word with
        | none =>
          simp only [hdec, runWith_norm] at hsupp
          supp_cases hsupp
          exact hst
        | some q =>
          have hqOut : aeadTwoChannelCodec.decodeQuery (false, word) = some (Sum.inl q) := by
            simp [aeadTwoChannelCodec, hdec]
          simp only [hdec, Functor.map_map, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query] at hsupp
          dsimp only [oOuter] at hsupp
          rw [OracleCodec.functionOracle_stateT_of_some _ _ hqOut] at hsupp
          dsimp only [aeIdealOracle] at hsupp
          split_ifs at hsupp <;> (supp_cases hsupp; exact hst)
      · dsimp only [intCtxtToAEHandler, StateT.run] at hsupp
        simp only [↓reduceIte] at hsupp
        cases hdec : decodeDecQuery word with
        | none =>
          simp only [hdec, runWith_norm] at hsupp
          supp_cases hsupp
          exact hst
        | some q =>
          have hqOut : aeadTwoChannelCodec.decodeQuery (true, word) = some (Sum.inr q) := by
            simp [aeadTwoChannelCodec, hdec]
          simp only [hdec, Functor.map_map, ProbOracleComp.runWith_map,
            ProbOracleComp.runWith_query] at hsupp
          dsimp only [oOuter] at hsupp
          rw [OracleCodec.functionOracle_stateT_of_some _ _ hqOut] at hsupp
          dsimp only [aeIdealOracle] at hsupp
          supp_cases hsupp
          simp only [aeadTwoChannelCodec_encodeReply_inr, encSilentOption_none, List.take_nil, hst]
          decide)
    (adversary n []) (false, ⟨true, []⟩) rfl
  have hrun_eq := ProbOracleComp.runWith_run_interpret
    (intCtxtToAEHandler (ctLen n)) oOuter (adversary n []) false ⟨true, []⟩
  refine (PMF.bind_congr_on_support _ _ _ fun x hx => ?_).trans (PMF.bind_const _ _)
  rw [hrun_eq] at hx
  supp_cases hx with ⟨⟨guess, forged, st⟩, hmem, hy⟩
  cases hy
  have hf : forged = false := hinv guess (forged, st) hmem
  simp [hf]

/-- Exact concrete equality: the `INT-CTXT` forging probability of `adversary` equals the `AE`
advantage of `intCtxtToAEAdversary ctLen adversary`. -/
theorem succProbability_verifyIntCtxtGame_eq_ae
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ)
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctLen n)) :
    Game.succProbability (ProbComp.eval (E.verifyIntCtxtGame sampleKey validMsg validNonce
        (adversary n []))) =
      Game.advantage
        (ProbComp.eval (E.aeRealGame sampleKey validMsg validNonce
          (intCtxtToAEAdversary ctLen adversary n [])))
        (ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce
          (intCtxtToAEAdversary ctLen adversary n []))) := by
  rw [eval_aeIdealGame_intCtxtToAEAdversary, Game.advantage_pure_false,
    eval_aeRealGame_intCtxtToAEAdversary E sampleKey validMsg validNonce ctLen adversary n hct]

/-- Real-or-random nonce-respecting AE security implies multi-query ciphertext integrity
(`INTCTXT`). -/
theorem AE.intCtxt
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hae : AE E sampleKey validMsg validNonce ctLen) :
    INTCTXT E sampleKey validMsg validNonce := by
  apply INTCTXT.of_negligible
  intro adversary hadversary
  have hneg := hae _ (isOraclePPT_intCtxtToAEAdversary hctLenPoly hadversary)
  refine hneg.congr fun n => ?_
  exact (succProbability_verifyIntCtxtGame_eq_ae (E n) (sampleKey n) (validMsg n) (validNonce n)
    ctLen adversary n (hct n)).symm

/-- Real-or-random nonce-respecting AE security implies single-forgery ciphertext integrity
(`CiphertextIntegrity`). -/
theorem AE.ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hae : AE E sampleKey validMsg validNonce ctLen) :
    CiphertextIntegrity E sampleKey validMsg validNonce :=
  (hae.intCtxt hctLenPoly hct).ciphertextIntegrity hctLenPoly hct

/-- Real-or-random nonce-respecting AE security implies `AEAD`
(`INDCPAAD ∧ CiphertextIntegrity`). -/
theorem AE.aead
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)}
    {valid : ℕ → List Bool → List Bool → Bool}
    {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hvalidPoly : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => valid n m₀ m₁)
      encValidPairInput encBool)
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadm : ∀ n m₀ m₁, valid n m₀ m₁ = true →
      validMsg n m₀ = true ∧ validMsg n m₁ = true ∧ ctLen n m₀.length = ctLen n m₁.length)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hae : AE E sampleKey validMsg validNonce ctLen) :
    AEAD E sampleKey valid validMsg validNonce :=
  ⟨hae.indcpaAD hvalidPoly hctLenPoly hadm hct, hae.ciphertextIntegrity hctLenPoly hct⟩

end Cslib.Crypto.NonceCipher
