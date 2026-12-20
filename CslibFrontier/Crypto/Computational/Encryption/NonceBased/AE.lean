/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Languages.Probabilistic.BitString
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
  simp only [aeRealExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map, Function.comp_def]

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
  simp only [aeIdealExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map, Function.comp_def]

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
  have hrun := hadversary.run_interpret_preprocess_open_of_finite
    (input := encProd encUnary encBits) (operationEncoding := encUnit) (stateEncoding := encBool)
    (handler := fun c : ℕ × List Bool => cpaToAEHandler (valid c.1) (ctLen c.1) b)
    (prepare := fun c => (c.1, [])) (initial := fun _ => true)
    (by realize_ppt) (by
      simp only [cpaToAEHandler_eq_ite]
      cases b <;> realize_ppt [encHandlerCall, encEncQuery]) (.const true)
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
  simp only [aeRealGame, eval_aeRealExperiment, eval_cpaExperiment, cpaToAEAdversary,
    aeadTwoChannelCodec.runWith_adapt, adCPACodec.runWith_adapt]
  peel_binds k
  refine Eq.trans (by simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      pmf_norm, PMF.map, Bool.and_comm, Bool.and_left_comm])
    (congrArg (PMF.map fun (guess, ok, _) => ok && guess)
      (ProbOracleComp.runWith_run_interpret_map_state (cpaToAEHandler (valid n) (ctLen n) b)
        (aeadTwoChannelCodec.functionOracle (m := StateT _ PMF)
          (fun q st => ProbComp.eval (E.aeRealOracle validMsg validNonce k q st))) _
        (fun okValid st => (okValid && st.ok, st.seenNonces)) (fun req okValid st => ?_)
        (adversary n []) true ⟨true, [], []⟩))
  dsimp only [cpaToAEHandler, StateT.run]
  rcases hdec : adCPACodec.decodeQuery req with _ | ⟨pair, ad, nonce⟩
  · simp [OracleCodec.functionOracle_stateT_of_none _ _ hdec, runWith_norm, pmf_norm]
  · simp only [OracleCodec.functionOracle_stateT_of_some _ _ hdec, cpaOracle]
    by_cases hv : okValid && valid n pair.msg₀ pair.msg₁
    · obtain ⟨hok, hval⟩ := (Bool.and_eq_true _ _).mp hv
      have hmsg : validMsg (pair.select b) = true := by
        cases b <;> [exact (hadm _ _ hval).1; exact (hadm _ _ hval).2]
      simp only [hok, hval, hmsg, Bool.true_and, Bool.and_true, ↓reduceIte, Functor.map_map,
        runWith_norm, aeadTwoChannelCodec_functionOracle_inl _ (decodeEncQuery_encEncQuery _),
        aeRealOracle]
      split_ifs with hcond
      · simp [pmf_norm, adCPACodec,
          List.take_of_length_le (hct k k_mem (pair.select b) ad nonce hmsg (by grind))]
      · simp [pmf_norm, adCPACodec]
    · simp [hv, show (okValid && st.ok && valid n pair.msg₀ pair.msg₁) = false by grind,
        runWith_norm, pmf_norm, adCPACodec]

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
  simp only [aeIdealGame, eval_aeIdealExperiment, cpaToAEAdversary,
    aeadTwoChannelCodec.runWith_adapt, runWith_norm, pmf_norm]
  congr 2 with req ⟨okValid, st⟩ : 2
  dsimp only [cpaToAEHandler, StateT.run]
  rcases adCPACodec.decodeQuery req with _ | ⟨pair, ad, nonce⟩ <;> dsimp only
  split_ifs with hv
  · obtain ⟨hm₀, hm₁, hlen⟩ := hadm _ _ ((Bool.and_eq_true _ _).mp hv).2
    simp only [Functor.map_map, runWith_norm,
      aeadTwoChannelCodec_functionOracle_inl _ (decodeEncQuery_encEncQuery _),
      aeIdealOracle, MessagePair.select, Bool.cond_true, Bool.cond_false, hm₀, hm₁, hlen]
    rfl
  · rfl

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
  have hadm' := fun m₀ m₁ h => And.intro (hadm m₀ m₁ h).1 (hadm m₀ m₁ h).2.1
  game_trans using [
    eval_aeRealGame_cpaToAEAdversary E sampleKey valid validMsg validNonce ctLen adversary false n
      hadm' hct, le_rfl,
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
  have := hae _ (isOraclePPT_cpaToAEAdversary hvalidPoly hctLenPoly false hadversary)
  have := hae _ (isOraclePPT_cpaToAEAdversary hvalidPoly hctLenPoly true hadversary)
  negligible using fun n => advantage_cpaExperiment_le_ae _ _ _ _ _ _ _ n (hadm n) (hct n)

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
  simp only [intCtxtToAEHandler, decodeDecQuery_eq_ite, decodeEncQuery_eq_ite]
  split_ifs <;> rfl

/-- `intCtxtToAEAdversary` preserves uniform strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_intCtxtToAEAdversary {ctLen : ℕ → ℕ → ℕ}
    (hctLen : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (intCtxtToAEAdversary ctLen adversary) := by
  have hrun := hadversary.run_interpret_preprocess_open_of_finite
    (input := encProd encUnary encBits) (operationEncoding := encBool) (stateEncoding := encBool)
    (handler := fun c : ℕ × List Bool => intCtxtToAEHandler (ctLen c.1))
    (prepare := fun c => (c.1, [])) (initial := fun _ => false) (by realize_ppt)
    (by simp only [intCtxtToAEHandler_eq_ite]; realize_ppt [encHandlerCall]) (.const false)
  realize_ppt [intCtxtToAEAdversary]

private theorem runWith_intCtxtToAEHandler_dec {State : Type} (ctLen : ℕ → ℕ)
    (o : (q : EncQuery (List Bool) (List Bool) (List Bool) ⊕
        DecQuery (List Bool) (List Bool) (List Bool)) →
      StateT State PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    {word : List Bool} {q : DecQuery (List Bool) (List Bool) (List Bool)}
    (h : decodeDecQuery word = some q) (forged : Bool) (st : State) :
    ProbOracleComp.runWith (aeadTwoChannelCodec.functionOracle o)
        ((intCtxtToAEHandler ctLen (true, word)).run forged) st =
      (o (Sum.inr q) st).map fun (a, st') =>
        ((encBool a.isSome, forged || a.isSome), st') := by
  simp only [intCtxtToAEHandler, StateT.run, ↓reduceIte, h, Functor.map_map, runWith_norm,
    aeadTwoChannelCodec_functionOracle_inr o h, pmf_norm]
  congr 1 with ⟨_ | _, _⟩ <;> rfl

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
    intCtxtToAEAdversary, aeadTwoChannelCodec.runWith_adapt, intCtxtTwoChannelCodec.runWith_adapt]
  peel_binds k
  refine Eq.trans (by simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
      pmf_norm, PMF.map])
    (congrArg (PMF.map fun (_, (st : VerifyIntCtxtState _ _ _)) => st.ok && st.forged)
      (ProbOracleComp.runWith_run_interpret_map_state (intCtxtToAEHandler (ctLen n))
        (aeadTwoChannelCodec.functionOracle (m := StateT _ PMF)
          (fun q st => ProbComp.eval (E.aeRealOracle validMsg validNonce k q st))) _
        (fun forged st => VerifyIntCtxtState.mk st.ok forged st.seenNonces st.log)
        (fun ⟨ch, word⟩ forged st => ?_) (adversary n []) false ⟨true, [], []⟩))
  cases ch
  · rcases hdec : decodeEncQuery word with _ | q
    · simp only [intCtxtTwoChannelCodec.functionOracle_stateT_of_none _ (request := (false, word))
        (by simp [intCtxtTwoChannelCodec, hdec]), intCtxtToAEHandler, StateT.run,
        Bool.false_eq_true, ↓reduceIte, hdec, runWith_norm, pmf_norm]
    · simp only [intCtxtToAEHandler, StateT.run, Bool.false_eq_true, ↓reduceIte, hdec,
        Functor.map_map, runWith_norm, aeadTwoChannelCodec_functionOracle_inl _ hdec,
        intCtxtTwoChannelCodec_functionOracle_inl _ hdec, aeRealOracle, verifyIntCtxtOracle,
        pmf_norm]
      split_ifs with hcond
      · simp [pmf_norm,
          List.take_of_length_le (hct k k_mem q.msg q.ad q.nonce (by grind) (by grind))]
      · simp [pmf_norm]
  · rcases hdec : decodeDecQuery word with _ | q
    · simp only [intCtxtTwoChannelCodec.functionOracle_stateT_of_none _ (request := (true, word))
        (by simp [intCtxtTwoChannelCodec, hdec]), intCtxtToAEHandler, StateT.run, ↓reduceIte, hdec,
        runWith_norm, pmf_norm]
    · rw [runWith_intCtxtToAEHandler_dec _ _ hdec,
        intCtxtTwoChannelCodec_functionOracle_inr _ hdec]
      dsimp only [aeRealOracle, verifyIntCtxtOracle]
      split_ifs <;> simp_all [pmf_norm]

/-- In the ideal AE world, `intCtxtToAEAdversary` always outputs `false` because every ideal
decryption query returns `none` (`[]`). -/
theorem eval_aeIdealGame_intCtxtToAEAdversary
    (validMsg validNonce : List Bool → Bool) (ctLen : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce
        (intCtxtToAEAdversary ctLen adversary n [])) = PMF.pure false := by
  simp only [aeIdealGame, eval_aeIdealExperiment, intCtxtToAEAdversary,
    aeadTwoChannelCodec.runWith_adapt, runWith_norm, pmf_norm]
  refine (PMF.bind_congr_on_support _ _ _ fun ⟨guess, forged, st⟩ hmem => ?_).trans
    (PMF.bind_const _ _)
  rw [ProbOracleComp.runWith_invariant _ (fun st => st.1 = false)
      (fun ⟨ch, word⟩ ⟨f, s⟩ hst a ⟨f', s'⟩ hsupp => ?_)
      (adversary n []) (false, ⟨true, []⟩) rfl guess (forged, st) hmem, Bool.and_false]
  supp_cases hsupp with ⟨⟨⟨_, _⟩, _⟩, hstep, ⟨_, rfl, rfl⟩⟩
  cases ch
  · cases hdec : decodeEncQuery word <;>
      supp_cases hstep [intCtxtToAEHandler, StateT.run, Bool.false_eq_true, ↓reduceIte, hdec,
        Functor.map_map, runWith_norm] <;> simpa using hst
  · cases hdec : decodeDecQuery word <;>
      (try rw [runWith_intCtxtToAEHandler_dec _ _ hdec] at hstep) <;>
      supp_cases hstep [intCtxtToAEHandler, StateT.run, ↓reduceIte, hdec, runWith_norm,
        aeIdealOracle] <;>
      simpa using hst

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
  refine INTCTXT.of_negligible fun adversary hadversary =>
    (hae _ (isOraclePPT_intCtxtToAEAdversary hctLenPoly hadversary)).congr fun n =>
      (succProbability_verifyIntCtxtGame_eq_ae _ _ _ _ _ _ n (hct n)).symm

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
