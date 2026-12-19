/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Init
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.AE
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Misuse-resistant authenticated encryption (`MRAE`)

Defines real-or-random misuse-resistant authenticated encryption (`NonceCipher.MRAE`, Rogaway and
Shrimpton, EUROCRYPT 2006) for deterministic nonce-based ciphers with associated data, proves
`MRAE.ae` via `aeToMRAEAdversary` with exact advantage equality (`advantage_ae_eq_mrae`), and
derives `MRAE.indcpaAD`, `MRAE.intCtxt`, `MRAE.ciphertextIntegrity`, and `MRAE.aead` without a
decryption-length bound.

## Main definitions

* `Cslib.Crypto.NonceCipher.MRAEState`, `Cslib.Crypto.NonceCipher.MRAEIdealState`,
  `Cslib.Crypto.NonceCipher.mraeRealOracle`, `Cslib.Crypto.NonceCipher.mraeIdealOracle`,
  `Cslib.Crypto.NonceCipher.mraeRealExperiment`, `Cslib.Crypto.NonceCipher.mraeIdealExperiment`,
  `Cslib.Crypto.NonceCipher.mraeRealGame`, `Cslib.Crypto.NonceCipher.mraeIdealGame`,
  `Cslib.Crypto.NonceCipher.MRAE`: MRAE challenger states, experiments, games, and security.
* `Cslib.Crypto.NonceCipher.aeToMRAEHandler`, `Cslib.Crypto.NonceCipher.aeToMRAEAdversary`:
  reduction from nonce-respecting `AE` to `MRAE`.

## Main results

* `Cslib.Crypto.NonceCipher.eval_mraeRealExperiment`,
  `Cslib.Crypto.NonceCipher.eval_mraeIdealExperiment`,
  `Cslib.Crypto.NonceCipher.isOraclePPT_aeToMRAEAdversary`,
  `Cslib.Crypto.NonceCipher.advantage_ae_eq_mrae`, `Cslib.Crypto.NonceCipher.MRAE.ae`,
  `Cslib.Crypto.NonceCipher.MRAE.indcpaAD`, `Cslib.Crypto.NonceCipher.MRAE.intCtxt`,
  `Cslib.Crypto.NonceCipher.MRAE.ciphertextIntegrity`, `Cslib.Crypto.NonceCipher.MRAE.aead`.
-/

public section

namespace Cslib.Crypto.NonceCipher

open Probability Turing.MultiTapeTM
open scoped NNReal

attribute [local enc_simps] eval_aeRealExperiment eval_aeIdealExperiment

/-! ### Typed real and ideal MRAE experiments -/

section Typed

variable {K M D C N : Type}

/-- State of the real MRAE challenger: admissibility `ok`, queried triples `seenQueries`, and
logged `(ct, ad, nonce)` triples `log`. -/
structure MRAEState (M D C N : Type) where
  /-- Whether all encryption queries so far satisfied domain and distinct-triple rules. -/
  ok : Bool
  /-- Encryption triples `(msg, ad, nonce)` already queried. -/
  seenQueries : List (EncQuery M D N)
  /-- `(ct, ad, nonce)` triples returned by earlier encryption queries. -/
  log : List (DecQuery C D N)

/-- State of the ideal MRAE challenger: admissibility `ok` and queried triples `seenQueries`. -/
structure MRAEIdealState (M D N : Type) where
  /-- Whether all encryption queries so far satisfied domain and distinct-triple rules. -/
  ok : Bool
  /-- Encryption triples `(msg, ad, nonce)` already queried. -/
  seenQueries : List (EncQuery M D N)

/-- Real-world two-channel oracle for misuse-resistant AE (`MRAE`). -/
@[expose]
def mraeRealOracle [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validNonce : N → Bool) (k : K)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEState M D C N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query) :=
  fun st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        let ct := E.encrypt k q.msg q.ad q.nonce
        pure (some ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
      else pure (none, ⟨false, st.seenQueries, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        pure (E.decrypt k q.ct q.ad q.nonce, st)
      else pure (none, st)

/-- Ideal-world two-channel oracle for misuse-resistant real-or-random AE (`MRAE`). -/
@[expose]
def mraeIdealOracle [DecidableEq M] [DecidableEq D] [DecidableEq N]
    (sampleCt : M → ProbComp C) (validMsg : M → Bool) (validNonce : N → Bool)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (MRAEIdealState M D N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Option M) query) :=
  fun st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then do
        let ct ← sampleCt q.msg
        return (some ct, ⟨true, q :: st.seenQueries⟩)
      else pure (none, ⟨false, st.seenQueries⟩)
    | Sum.inr _ => pure (none, st)

/-- Typed real-world MRAE experiment. -/
@[expose]
noncomputable def mraeRealExperiment [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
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
        (E.mraeRealOracle validMsg validNonce k))
      adversary).run ⟨true, [], []⟩
  return (st.ok && guess)

/-- Typed ideal-world MRAE experiment. -/
@[expose]
noncomputable def mraeIdealExperiment [DecidableEq M] [DecidableEq D] [DecidableEq N]
    (sampleCt : M → ProbComp C) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp Bool := do
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (mraeIdealOracle (D := D) sampleCt validMsg validNonce))
      adversary).run ⟨true, []⟩
  return (st.ok && guess)

/-- Output distribution of `NonceCipher.mraeRealExperiment` via `ProbOracleComp.runWith`. -/
@[enc_simps]
theorem eval_mraeRealExperiment [DecidableEq M] [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (E.mraeRealExperiment sampleKey validMsg validNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.mraeRealOracle validMsg validNonce k q st))
          adversary ⟨true, [], []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [mraeRealExperiment, runWith_norm, pmf_norm, PMF.map]

/-- Output distribution of `NonceCipher.mraeIdealExperiment` via `ProbOracleComp.runWith`. -/
@[enc_simps]
theorem eval_mraeIdealExperiment [DecidableEq M] [DecidableEq D] [DecidableEq N]
    (sampleCt : M → ProbComp C) (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp
      (Sum.elim (fun _ : EncQuery M D N => Option C)
        (fun _ : DecQuery C D N => Option M)) Bool) :
    ProbComp.eval (mraeIdealExperiment (D := D) sampleCt validMsg validNonce adversary) =
      (ProbOracleComp.runWith
        (fun q st => ProbComp.eval (mraeIdealOracle (D := D) sampleCt validMsg validNonce q st))
        adversary ⟨true, []⟩).map fun (guess, st) => st.ok && guess := by
  simp only [mraeIdealExperiment, runWith_norm, pmf_norm, PMF.map]

end Typed

/-! ### Word-level MRAE games and security predicate -/

/-- Word-level real MRAE game, adapting a two-channel distinguisher via `aeadTwoChannelCodec`. -/
@[expose]
noncomputable def mraeRealGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Bool Bool) : ProbComp Bool :=
  E.mraeRealExperiment sampleKey validMsg validNonce (aeadTwoChannelCodec.adapt adversary)

/-- Word-level ideal MRAE game with ciphertext-length schedule `ctLen`. -/
@[expose]
noncomputable def mraeIdealGame (ctLen : ℕ → ℕ) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Bool Bool) : ProbComp Bool :=
  mraeIdealExperiment (D := List Bool) (fun msg => BitString.sampleList (ctLen msg.length))
    validMsg validNonce (aeadTwoChannelCodec.adapt adversary)

/-- Real-or-random misuse-resistant authenticated encryption (`MRAE`) for a family of word-level
nonce-based ciphers with associated data and ciphertext-length schedule `ctLen`. This uniform
strict oracle-PPT totalization with fixed canonical word codec `aeadTwoChannelCodec` is novel to
this library (modeled on the deterministic / misuse-resistant AE definition of Rogaway and
Shrimpton, EUROCRYPT 2006; primary-source section/page locators have not been verified against
the published PDF). It implies nonce-respecting `AE`, `INDCPAAD`, `INTCTXT`, `CiphertextIntegrity`,
and `AEAD`. -/
@[expose]
def MRAE (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval ((E n).mraeRealGame (sampleKey n) (validMsg n) (validNonce n)
      (A n [])))
    (fun A n => ProbComp.eval (mraeIdealGame (ctLen n) (validMsg n) (validNonce n) (A n [])))
    (IsOraclePPT encBool)

/-! ### `MRAE` implies nonce-respecting `AE`, `INDCPAAD`, and `INTCTXT` -/

/-- Stateful handler for `aeToMRAEAdversary` enforcing nonce uniqueness on encryption queries and
forwarding valid queries to the MRAE oracle with explicit reply truncation. -/
@[expose]
noncomputable def aeToMRAEHandler (ctLen decBound : ℕ → ℕ) (request : Bool × List Bool) :
    StateT (Bool × List (List Bool)) (FunctionOracleComp Bool) (List Bool)
  | (ok, seen) =>
    if request.1 then
      match decodeDecQuery request.2 with
      | none => pure ([], (ok, seen))
      | some q =>
        if ok then
          (fun pt => (pt, (true, seen))) <$>
            (List.take (decBound q.ct.length + 1) <$> ProbOracleComp.query (true, request.2))
        else pure ([], (false, seen))
    else
      match decodeEncQuery request.2 with
      | none => pure ([], (ok, seen))
      | some q =>
        if ok && decide (q.nonce ∉ seen) then
          (fun ct => if ct.isEmpty then (ct, (false, seen)) else (ct, (true, q.nonce :: seen))) <$>
            (List.take (ctLen q.msg.length + 1) <$> ProbOracleComp.query (false, request.2))
        else pure ([], (false, seen))

/-- Reduction from nonce-respecting `AE` to misuse-resistant `MRAE`. -/
@[expose]
noncomputable def aeToMRAEAdversary (ctLen decBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun n _ => do
    let (guess, ok, _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (aeToMRAEHandler (ctLen n) (decBound n)))
      (adversary n [])).run (true, [])
    return (ok && guess)

private theorem aeToMRAEHandler_eq_ite (ctLen decBound : ℕ → ℕ) (ch : Bool) (word : List Bool)
    (ok : Bool) (seen : List (List Bool)) :
    aeToMRAEHandler ctLen decBound (ch, word) (ok, seen) =
      let w₀ := undelimit word
      let rest := dropDelimited word
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if ch then
        if delimit w₀ ++ delimit ad ++ nonce == word then
          if ok then
            (fun pt => (pt, (true, seen))) <$>
              (List.take (decBound w₀.length + 1) <$> ProbOracleComp.query (true, word))
          else pure ([], (false, seen))
        else pure ([], (ok, seen))
      else
        if delimit w₀ ++ delimit ad ++ nonce == word then
          if ok && decide (nonce ∉ seen) then
            (fun ct => if ct.isEmpty then (ct, (false, seen)) else (ct, (true, nonce :: seen))) <$>
              (List.take (ctLen w₀.length + 1) <$> ProbOracleComp.query (false, word))
          else pure ([], (false, seen))
        else pure ([], (ok, seen)) := by
  unfold aeToMRAEHandler
  rw [decodeDecQuery_eq_ite, decodeEncQuery_eq_ite]
  dsimp only
  split_ifs <;> simp_all

private theorem isOraclePPTOn_aeToMRAEHandler {ctLen decBound : ℕ → ℕ → ℕ}
    (hctLen : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hdecBound : ComputableInPolyTime (fun p : ℕ × ℕ => decBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) encBool (encProd encBool (encList encBits)))
      (encProd encBits (encProd encBool (encList encBits)))
      (fun x => aeToMRAEHandler (ctLen x.1.1) (decBound x.1.1) x.2.1 x.2.2) := by
  have heq : (fun x : (ℕ × List Bool) × (Bool × List Bool) × Bool × List (List Bool) =>
      aeToMRAEHandler (ctLen x.1.1) (decBound x.1.1) x.2.1 x.2.2) =
      fun x => aeToMRAEHandler (ctLen x.1.1) (decBound x.1.1) (x.2.1.1, x.2.1.2)
        (x.2.2.1, x.2.2.2) := rfl
  rw [heq]
  simp_rw [aeToMRAEHandler_eq_ite]
  realize_ppt [encHandlerCall]

local notation "WordEncQ" => EncQuery (List Bool) (List Bool) (List Bool)
local notation "WordDecQ" => DecQuery (List Bool) (List Bool) (List Bool)
local notation "WordNonceCipher" =>
  NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- `aeToMRAEAdversary` preserves uniform strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_aeToMRAEAdversary {ctLen decBound : ℕ → ℕ → ℕ}
    (hctLen : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hdecBound : ComputableInPolyTime (fun p : ℕ × ℕ => decBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (aeToMRAEAdversary ctLen decBound adversary) := by
  have hrun : IsOraclePPTOn (encProd encUnary encBits)
      (encProd encBool (encProd encBool (encList encBits)))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (aeToMRAEHandler (ctLen caller.1) (decBound caller.1)))
          (adversary caller.1 [])).run (true, [])) := by
    refine hadversary.run_interpret_preprocess_open
      (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
      (initial := fun _ => (true, ([] : List (List Bool))))
      (resources := fun caller word =>
        ctLen caller.1 (undelimit word).length + decBound caller.1 (undelimit word).length +
          2 * word.length + 4)
      (by realize_ppt) (isOraclePPTOn_aeToMRAEHandler hctLen hdecBound)
      (ComputableInPolyTime.const _) (fun _ _ => True) (fun _ => trivial) (by realize_ppt) ?_
    rintro caller ⟨ch, word⟩ ⟨ok, seen⟩ _ result hresult
    unfold aeToMRAEHandler at hresult
    cases ch
    · simp only [Bool.false_eq_true, ↓reduceIte] at hresult
      cases hdec : decodeEncQuery word with
      | none =>
        supp_cases hresult [hdec]
        exact ⟨trivial, by simp, by
          dsimp only
          omega⟩
      | some q =>
        have hw : delimit q.msg ++ delimit q.ad ++ q.nonce = word := by
          simpa [encEncQuery_apply, encBits_apply] using (decodeEncQuery_eq_some_iff word q).mp hdec
        have hmsg : q.msg = undelimit word := by
          rw [← hw, List.append_assoc, undelimit_delimit_append]
        have hnonceLen : q.nonce.length ≤ word.length := by
          rw [← hw]
          simp
          omega
        simp only [hdec] at hresult
        split_ifs at hresult
        · supp_cases hresult with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
          have htk := List.length_take_le (ctLen caller.1 q.msg.length + 1) raw
          split_ifs <;> exact ⟨trivial, by
            dsimp only
            rw [hmsg] at htk ⊢
            omega, by enc_len⟩
        · supp_cases hresult
          exact ⟨trivial, by simp, by enc_len⟩
    · simp only [↓reduceIte] at hresult
      cases hdec : decodeDecQuery word with
      | none =>
        supp_cases hresult [hdec]
        exact ⟨trivial, by simp, by
          dsimp only
          omega⟩
      | some q =>
        have hctw : q.ct = undelimit word := by
          have hw : delimit q.ct ++ delimit q.ad ++ q.nonce = word := by
            simpa [encForgery_apply, encBits_apply] using
              (decodeDecQuery_eq_some_iff word q).mp hdec
          rw [← hw, List.append_assoc, undelimit_delimit_append]
        simp only [hdec] at hresult
        split_ifs at hresult
        · supp_cases hresult with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
          have htk := List.length_take_le (decBound caller.1 q.ct.length + 1) raw
          exact ⟨trivial, by
            dsimp only
            rw [hctw] at htk ⊢
            omega, by enc_len⟩
        · supp_cases hresult
          exact ⟨trivial, by simp, by enc_len⟩
  realize_ppt [aeToMRAEAdversary]

section AEToMRAEStep

variable {State : Type} (ctLen decBound : ℕ → ℕ)
  (o : (q : WordEncQ ⊕ WordDecQ) →
    StateT State PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))

private theorem runWith_aeToMRAEHandler_enc {word : List Bool} {q : WordEncQ}
    (h : decodeEncQuery word = some q) (hOk : Bool) (hSeen : List (List Bool)) (st : State) :
    ProbOracleComp.runWith (aeadTwoChannelCodec.functionOracle o)
        ((aeToMRAEHandler ctLen decBound (false, word)).run (hOk, hSeen)) st =
      if hOk && decide (q.nonce ∉ hSeen) then
        (o (Sum.inl q) st).map fun (a, st') =>
          let ct := List.take (ctLen q.msg.length + 1) (encSilentOption encBits a)
          (if ct.isEmpty then (ct, (false, hSeen)) else (ct, (true, q.nonce :: hSeen)), st')
      else PMF.pure (([], (false, hSeen)), st) := by
  dsimp only [aeToMRAEHandler, StateT.run]
  simp only [Bool.false_eq_true, ↓reduceIte, h]
  split_ifs
  · simp only [Functor.map_map, runWith_norm, aeadTwoChannelCodec_functionOracle_inl o h,
      PMF.map_comp]
    rfl
  · simp only [runWith_norm]

private theorem runWith_aeToMRAEHandler_dec {word : List Bool} {q : WordDecQ}
    (h : decodeDecQuery word = some q) (hOk : Bool) (hSeen : List (List Bool)) (st : State) :
    ProbOracleComp.runWith (aeadTwoChannelCodec.functionOracle o)
        ((aeToMRAEHandler ctLen decBound (true, word)).run (hOk, hSeen)) st =
      if hOk then
        (o (Sum.inr q) st).map fun (a, st') =>
          ((List.take (decBound q.ct.length + 1) (encSilentOption encBits a), (true, hSeen)), st')
      else PMF.pure (([], (false, hSeen)), st) := by
  dsimp only [aeToMRAEHandler, StateT.run]
  simp only [↓reduceIte, h]
  split_ifs
  · simp only [Functor.map_map, runWith_norm, aeadTwoChannelCodec_functionOracle_inr o h,
      PMF.map_comp]
    rfl
  · simp only [runWith_norm]

end AEToMRAEStep

private noncomputable def tupleAEADOracle {Seen L : Type} [DecidableEq Seen] (key : WordEncQ → Seen)
    (validMsg validNonce : List Bool → Bool) (sampleEnc : WordEncQ → PMF (List Bool))
    (push : WordEncQ → List Bool → L → L) (decAns : Bool → L → WordDecQ → Option (List Bool))
    (query : WordEncQ ⊕ WordDecQ) : StateT (Bool × List Seen × L) PMF
      (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) query)
  | (ok, seen, log) =>
  match query with
  | Sum.inl q =>
    if ok && validMsg q.msg && validNonce q.nonce && decide (key q ∉ seen) then
      (sampleEnc q).map fun ct => (some ct, (true, key q :: seen, push q ct log))
    else PMF.pure (none, (false, seen, log))
  | Sum.inr q => PMF.pure (decAns ok log q, (ok, seen, log))

section TupleSim

variable {L : Type} (validMsg validNonce : List Bool → Bool) (ctLen decBound : ℕ → ℕ)
  (sampleEnc : WordEncQ → PMF (List Bool)) (push : WordEncQ → List Bool → L → L)
  (decAns : Bool → L → WordDecQ → Option (List Bool))

private abbrev MRAETupleInv (h : Bool × List (List Bool)) (m : Bool × List WordEncQ × L) : Prop :=
  m.1 = true → ∀ q' ∈ m.2.1, q'.nonce ∈ h.2

private theorem mraeTuple_preserves :
    ∀ req s mSt, MRAETupleInv s mSt →
      ∀ a s' mSt', ((a, s'), mSt') ∈
        (ProbOracleComp.runWith
          (aeadTwoChannelCodec.functionOracle
            (tupleAEADOracle id validMsg validNonce sampleEnc push decAns))
          ((aeToMRAEHandler ctLen decBound req).run s) mSt).support →
        MRAETupleInv s' mSt' := by
  rintro ⟨ch, word⟩ ⟨hOk, hSeen⟩ ⟨mOk, mSeen, log⟩ hinv a ⟨hOk', hSeen'⟩ mSt' hmem
  cases ch
  · cases hdecQ : decodeEncQuery word with
    | none =>
      supp_cases hmem [aeToMRAEHandler, StateT.run, Bool.false_eq_true, ↓reduceIte, hdecQ,
        runWith_norm]
      exact hinv
    | some q =>
      rw [runWith_aeToMRAEHandler_enc _ _ _ hdecQ] at hmem
      dsimp only [tupleAEADOracle, id_eq] at hmem
      split_ifs at hmem with hlocal hcond
      · supp_cases hmem [pmf_norm, encSilentOption_some, List.take_succ_cons,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        intro _ q' hq'
        rcases List.mem_cons.mp hq' with rfl | htail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv (by simp_all) q' htail)
      · supp_cases hmem [pmf_norm]
        exact Bool.noConfusion
      · supp_cases hmem
        exact hinv
  · cases hdecQ : decodeDecQuery word with
    | none =>
      supp_cases hmem [aeToMRAEHandler, StateT.run, hdecQ, runWith_norm]
      exact hinv
    | some q =>
      rw [runWith_aeToMRAEHandler_dec _ _ _ hdecQ] at hmem
      cases hOk <;> supp_cases hmem [tupleAEADOracle, pmf_norm] <;> exact hinv

private theorem mraeTuple_step
    (hdecFalse : ∀ log q, decAns false log q = none)
    (hctLen : ∀ q ct, validMsg q.msg = true → validNonce q.nonce = true →
      ct ∈ (sampleEnc q).support → ct.length ≤ ctLen q.msg.length)
    (hdecLen : ∀ ok log q m, decAns ok log q = some m → m.length ≤ decBound q.ct.length) :
    ∀ req s mSt, MRAETupleInv s mSt →
      (ProbOracleComp.runWith
        (aeadTwoChannelCodec.functionOracle
          (tupleAEADOracle id validMsg validNonce sampleEnc push decAns))
        ((aeToMRAEHandler ctLen decBound req).run s) mSt).map
          (fun ((a, (hOk', hSeen')), (mOk', _, log')) => (a, (hOk' && mOk', hSeen', log'))) =
        aeadTwoChannelCodec.functionOracle
          (tupleAEADOracle EncQuery.nonce validMsg validNonce sampleEnc push decAns) req
          (s.1 && mSt.1, s.2, mSt.2.2) := by
  rintro ⟨ch, word⟩ ⟨hOk, hSeen⟩ ⟨mOk, mSeen, log⟩ hinv
  cases ch
  · cases hdecQ : decodeEncQuery word with
    | none =>
      rw [OracleCodec.functionOracle_stateT_of_none _ _ (by simp [aeadTwoChannelCodec, hdecQ])]
      simp only [aeToMRAEHandler, StateT.run, Bool.false_eq_true, ↓reduceIte, hdecQ,
        runWith_norm, pmf_norm]
    | some q =>
      rw [runWith_aeToMRAEHandler_enc _ _ _ hdecQ, aeadTwoChannelCodec_functionOracle_inl _ hdecQ]
      simp only [tupleAEADOracle, id_eq]
      cases hlocal : hOk && decide (q.nonce ∉ hSeen)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs with hr
        · simp_all
        · simp only [pmf_norm, encSilentOption_none, Bool.false_and]
      · simp only [↓reduceIte]
        split_ifs with h1 h2 h2
        · simp only [pmf_norm, PMF.map]
          refine PMF.bind_congr_on_support _ _ _ fun ct hctSupp => ?_
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlocal h1 h2
          rw [take_encSilentOption_some_of_le (hctLen q ct h1.1.1.2 h1.1.2 hctSupp)]
          simp only [encSilentOption_some, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            Bool.true_and]
        · simp_all
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hlocal h1 h2
          exact absurd ⟨⟨⟨h2.1.1.1.2, h2.1.1.2⟩, h2.1.2⟩,
            fun hm => h2.2 (hinv h2.1.1.1.2 q hm)⟩ h1
        · simp only [pmf_norm, encSilentOption_none, List.take_nil, List.isEmpty_nil,
            ↓reduceIte, Bool.false_and]
  · cases hdecQ : decodeDecQuery word with
    | none =>
      rw [OracleCodec.functionOracle_stateT_of_none _ _ (by simp [aeadTwoChannelCodec, hdecQ])]
      simp only [aeToMRAEHandler, StateT.run, ↓reduceIte, hdecQ, runWith_norm, pmf_norm]
    | some q =>
      rw [runWith_aeToMRAEHandler_dec _ _ _ hdecQ, aeadTwoChannelCodec_functionOracle_inr _ hdecQ]
      dsimp only [tupleAEADOracle]
      cases hOk
      · simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm, encSilentOption_none, Bool.false_and,
          hdecFalse]
      · simp only [↓reduceIte, pmf_norm, Bool.true_and]
        cases hd : decAns mOk log q with
        | none => simp only [encSilentOption_none, List.take_nil]
        | some m => rw [take_encSilentOption_some_of_le (hdecLen mOk log q m hd)]

private theorem runWith_map_state_aeadCodec {S₁ S₂ α : Type}
    (o₁ : (q : WordEncQ ⊕ WordDecQ) →
      StateT S₁ PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    (o₂ : (q : WordEncQ ⊕ WordDecQ) →
      StateT S₂ PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    (rep : S₁ → S₂)
    (hstep : ∀ q s, (o₁ q s).map (fun (a, s') => (a, rep s')) = o₂ q (rep s))
    (prog : FunctionOracleComp Bool α) (s₀ : S₁) :
    (ProbOracleComp.runWith (aeadTwoChannelCodec.functionOracle o₁) prog s₀).map
        (fun (a, s) => (a, rep s)) =
      ProbOracleComp.runWith (aeadTwoChannelCodec.functionOracle o₂) prog (rep s₀) := by
  simpa only [Prod.map_def, id_eq] using
    ProbOracleComp.runWith_map_state _ _ rep (fun req s => by
      cases hq : aeadTwoChannelCodec.decodeQuery req with
      | none =>
        rw [OracleCodec.functionOracle_stateT_of_none _ _ hq,
          OracleCodec.functionOracle_stateT_of_none _ _ hq, PMF.pure_map]
      | some q =>
        rw [OracleCodec.functionOracle_stateT_of_some _ _ hq,
          OracleCodec.functionOracle_stateT_of_some _ _ hq, PMF.map_comp, ← hstep q s, PMF.map_comp]
        rfl) prog s₀

private theorem eval_aeToMRAE_via_tuple {SM SA : Type}
    (mOracle : (q : WordEncQ ⊕ WordDecQ) →
      StateT SM PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    (aOracle : (q : WordEncQ ⊕ WordDecQ) →
      StateT SA PMF (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    (mRep : SM → Bool × List WordEncQ × L) (aRep : SA → Bool × List (List Bool) × L)
    (mInit : SM) (aInit : SA) (log₀ : L)
    (hmInit : mRep mInit = (true, [], log₀)) (haInit : aRep aInit = (true, [], log₀))
    (hmStep : ∀ q s, (mOracle q s).map (fun (a, s') => (a, mRep s')) =
      tupleAEADOracle id validMsg validNonce sampleEnc push decAns q (mRep s))
    (haStep : ∀ q s, (aOracle q s).map (fun (a, s') => (a, aRep s')) =
      tupleAEADOracle EncQuery.nonce validMsg validNonce sampleEnc push decAns q (aRep s))
    (hdecFalse : ∀ log q, decAns false log q = none)
    (hctLen : ∀ q ct, validMsg q.msg = true → validNonce q.nonce = true →
      ct ∈ (sampleEnc q).support → ct.length ≤ ctLen q.msg.length)
    (hdecLen : ∀ ok log q m, decAns ok log q = some m → m.length ≤ decBound q.ct.length)
    (program : FunctionOracleComp Bool Bool) :
    (ProbOracleComp.runWith (aeadTwoChannelCodec.functionOracle mOracle)
      (do
        let (guess, ok, _) ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (aeToMRAEHandler ctLen decBound))
          program).run (true, [])
        return (ok && guess)) mInit).map (fun (g, st) => (mRep st).1 && g) =
      (ProbOracleComp.runWith (aeadTwoChannelCodec.functionOracle aOracle) program aInit).map
        (fun (g, st) => (aRep st).1 && g) := by
  change PMF.map ((fun x : Bool × Bool × List WordEncQ × L => x.2.1 && x.1) ∘
        (fun (a, s) => (a, mRep s))) _ =
    PMF.map ((fun x : Bool × Bool × List (List Bool) × L => x.2.1 && x.1) ∘
        (fun (a, s) => (a, aRep s))) _
  rw [← PMF.map_comp, runWith_map_state_aeadCodec mOracle _ mRep hmStep _ mInit, hmInit,
    ← PMF.map_comp, runWith_map_state_aeadCodec aOracle _ aRep haStep _ aInit, haInit]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  have hsim := ProbOracleComp.runWith_run_interpret_map_state_of_invariant
    (aeToMRAEHandler ctLen decBound)
    (aeadTwoChannelCodec.functionOracle
      (tupleAEADOracle id validMsg validNonce sampleEnc push decAns))
    (aeadTwoChannelCodec.functionOracle
      (tupleAEADOracle EncQuery.nonce validMsg validNonce sampleEnc push decAns))
    (fun (hOk, hSeen) (mOk, _, log) => (hOk && mOk, hSeen, log)) MRAETupleInv
    (mraeTuple_preserves validMsg validNonce ctLen decBound sampleEnc push decAns)
    (mraeTuple_step validMsg validNonce ctLen decBound sampleEnc push decAns
      hdecFalse hctLen hdecLen)
    program (true, []) (true, [], log₀) (by simp [MRAETupleInv])
  have hmap := congrArg (PMF.map fun (g, st) => st.1 && g) hsim
  simp only [PMF.map_comp, Function.comp_def, Bool.true_and] at hmap
  simpa only [PMF.map, Function.comp_def, Bool.and_comm, Bool.and_left_comm] using hmap

end TupleSim

section WordMRAE

variable (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
  (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
  (ctLen decBound : ℕ → ℕ → ℕ)
  (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ)

/-- In the real MRAE world, `aeToMRAEAdversary` has the exact same output law as `aeRealGame`. -/
theorem eval_mraeRealGame_aeToMRAEAdversary
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctLen n))
    (hdec : E.DecryptionLengthLE sampleKey validNonce (decBound n)) :
    ProbComp.eval (E.mraeRealGame sampleKey validMsg validNonce
        (aeToMRAEAdversary ctLen decBound adversary n [])) =
      ProbComp.eval (E.aeRealGame sampleKey validMsg validNonce (adversary n [])) := by
  simp only [mraeRealGame, aeRealGame, enc_simps, aeToMRAEAdversary]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [aeadTwoChannelCodec.runWith_adapt, aeadTwoChannelCodec.runWith_adapt]
  exact eval_aeToMRAE_via_tuple validMsg validNonce (ctLen n) (decBound n)
    (fun q => PMF.pure (E.encrypt k q.msg q.ad q.nonce))
    (fun q ct log => ⟨ct, q.ad, q.nonce⟩ :: log)
    (fun ok log q =>
      if ok && validNonce q.nonce && decide (q ∉ log) then E.decrypt k q.ct q.ad q.nonce else none)
    (fun q st => ProbComp.eval (E.mraeRealOracle validMsg validNonce k q st))
    (fun q st => ProbComp.eval (E.aeRealOracle validMsg validNonce k q st))
    (fun st => (st.ok, st.seenQueries, st.log)) (fun st => (st.ok, st.seenNonces, st.log))
    ⟨true, [], []⟩ ⟨true, [], []⟩ [] rfl rfl
    (fun q ⟨_, _, _⟩ => by
      cases q <;> dsimp only [mraeRealOracle, tupleAEADOracle, id_eq] <;>
        split_ifs <;> simp_all [pmf_norm])
    (fun q ⟨_, _, _⟩ => by
      cases q <;> dsimp only [aeRealOracle, tupleAEADOracle] <;>
        split_ifs <;> simp_all [pmf_norm])
    (fun _ _ => rfl)
    (fun q _ hvm hvn hmem => by
      supp_cases hmem
      exact hct k hk q.msg q.ad q.nonce hvm hvn)
    (fun _ _ q m h => by
      split_ifs at h with hc
      exact hdec k hk q.ct q.ad q.nonce m (by simp_all) h)
    (adversary n [])

/-- In the ideal MRAE world, `aeToMRAEAdversary` has the exact same output law as `aeIdealGame`. -/
theorem eval_mraeIdealGame_aeToMRAEAdversary :
    ProbComp.eval (mraeIdealGame (ctLen n) validMsg validNonce
        (aeToMRAEAdversary ctLen decBound adversary n [])) =
      ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce (adversary n [])) := by
  simp only [mraeIdealGame, aeIdealGame, enc_simps, aeToMRAEAdversary]
  rw [aeadTwoChannelCodec.runWith_adapt, aeadTwoChannelCodec.runWith_adapt]
  exact eval_aeToMRAE_via_tuple (L := Unit) validMsg validNonce (ctLen n) (decBound n)
    (fun q => ProbComp.eval (BitString.sampleList (ctLen n q.msg.length)))
    (fun _ _ _ => ()) (fun _ _ _ => none)
    (fun q st => ProbComp.eval (mraeIdealOracle (D := List Bool)
      (fun msg => BitString.sampleList (ctLen n msg.length)) validMsg validNonce q st))
    (fun q st => ProbComp.eval (aeIdealOracle (D := List Bool)
      (fun msg => BitString.sampleList (ctLen n msg.length)) validMsg validNonce q st))
    (fun st => (st.ok, st.seenQueries, ())) (fun st => (st.ok, st.seenNonces, ()))
    ⟨true, []⟩ ⟨true, []⟩ () rfl rfl
    (fun q ⟨_, _⟩ => by
      cases q
      · dsimp only [mraeIdealOracle, tupleAEADOracle, id_eq]
        split_ifs <;> simp_all [pmf_norm, PMF.map]
      · simp [mraeIdealOracle, tupleAEADOracle, pmf_norm])
    (fun q ⟨_, _⟩ => by
      cases q
      · dsimp only [aeIdealOracle, tupleAEADOracle]
        split_ifs <;> simp_all [pmf_norm, PMF.map]
      · simp [aeIdealOracle, tupleAEADOracle, pmf_norm])
    (fun _ _ => rfl)
    (fun _ _ _ _ hmem => by
      rw [BitString.eval_sampleList] at hmem
      exact (BitString.length_of_mem_support_uniformList hmem).le)
    (fun _ _ _ _ h => nomatch h) (adversary n [])

/-- Exact concrete advantage equality: nonce-respecting `AE` advantage equals `MRAE` advantage
of `aeToMRAEAdversary`. -/
theorem advantage_ae_eq_mrae
    (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctLen n))
    (hdec : E.DecryptionLengthLE sampleKey validNonce (decBound n)) :
    Game.advantage
        (ProbComp.eval (E.aeRealGame sampleKey validMsg validNonce (adversary n [])))
        (ProbComp.eval (aeIdealGame (ctLen n) validMsg validNonce (adversary n []))) =
      Game.advantage
        (ProbComp.eval (E.mraeRealGame sampleKey validMsg validNonce
          (aeToMRAEAdversary ctLen decBound adversary n [])))
        (ProbComp.eval (mraeIdealGame (ctLen n) validMsg validNonce
          (aeToMRAEAdversary ctLen decBound adversary n []))) := by
  rw [eval_mraeRealGame_aeToMRAEAdversary E sampleKey validMsg validNonce ctLen decBound
      adversary n hct hdec,
    eval_mraeIdealGame_aeToMRAEAdversary validMsg validNonce ctLen decBound adversary n]

end WordMRAE

/-- Misuse-resistant AE security (`MRAE`) implies nonce-respecting AE security (`AE`). -/
theorem MRAE.ae
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen decBound : ℕ → ℕ → ℕ}
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hdecBoundPoly : ComputableInPolyTime (fun p : ℕ × ℕ => decBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hdec : ∀ n, (E n).DecryptionLengthLE (sampleKey n) (validNonce n) (decBound n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    AE E sampleKey validMsg validNonce ctLen := fun adversary hadversary =>
  (hmrae _ (isOraclePPT_aeToMRAEAdversary hctLenPoly hdecBoundPoly hadversary)).congr fun n =>
    (advantage_ae_eq_mrae (E n) (sampleKey n) (validMsg n) (validNonce n) ctLen decBound
      adversary n (hct n) (hdec n)).symm

/-! ### Direct `MRAE` implications without a decryption-length bound -/

private def zeroPlaintextCipher (E : WordNonceCipher) : WordNonceCipher where
  encrypt := E.encrypt
  decrypt k c d nonce := (E.decrypt k c d nonce).map fun _ => []

private theorem decryptionLengthLE_zeroPlaintextCipher (E : WordNonceCipher)
    (sampleKey : ProbComp (List Bool)) (validNonce : List Bool → Bool) :
    (zeroPlaintextCipher E).DecryptionLengthLE sampleKey validNonce (fun _ => 0) :=
  fun _ _ _ _ _ _ _ hdec => by
    simp only [zeroPlaintextCipher, Option.map_eq_some_iff] at hdec
    rcases hdec with ⟨_, _, rfl⟩
    exact Nat.le_refl 0

private theorem eval_mraeRealGame_aeToMRAE_zero_eq_zeroPlaintext (E : WordNonceCipher)
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctLen : ℕ → ℕ → ℕ) (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ) :
    ProbComp.eval (E.mraeRealGame sampleKey validMsg validNonce
        (aeToMRAEAdversary ctLen (fun _ _ => 0) adversary n [])) =
      ProbComp.eval ((zeroPlaintextCipher E).mraeRealGame sampleKey validMsg validNonce
        (aeToMRAEAdversary ctLen (fun _ _ => 0) adversary n [])) := by
  simp only [mraeRealGame, enc_simps, aeToMRAEAdversary]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  rw [aeadTwoChannelCodec.runWith_adapt, aeadTwoChannelCodec.runWith_adapt]
  simp only [runWith_norm, pmf_norm]
  congr 2
  funext ⟨ch, word⟩ ⟨⟨hOk, hSeen⟩, mSt⟩
  cases ch
  · cases hdecQ : decodeEncQuery word with
    | none =>
      simp only [aeToMRAEHandler, StateT.run, Bool.false_eq_true, ↓reduceIte, hdecQ, runWith_norm]
    | some q =>
      rw [runWith_aeToMRAEHandler_enc _ _ _ hdecQ, runWith_aeToMRAEHandler_enc _ _ _ hdecQ]
      rfl
  · cases hdecQ : decodeDecQuery word with
    | none => simp only [aeToMRAEHandler, StateT.run, ↓reduceIte, hdecQ, runWith_norm]
    | some q =>
      rw [runWith_aeToMRAEHandler_dec _ _ _ hdecQ, runWith_aeToMRAEHandler_dec _ _ _ hdecQ]
      dsimp only [mraeRealOracle, zeroPlaintextCipher]
      split_ifs <;> simp only [pmf_norm]
      cases E.decrypt k q.ct q.ad q.nonce <;> simp [pmf_norm]

private theorem MRAE.ae_zeroPlaintextCipher {E : ℕ → WordNonceCipher}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctLen : ℕ → ℕ → ℕ}
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    AE (fun n => zeroPlaintextCipher (E n)) sampleKey validMsg validNonce ctLen :=
  fun adversary hadversary =>
    (hmrae _ (isOraclePPT_aeToMRAEAdversary (decBound := fun _ _ => 0) hctLenPoly
      (ComputableInPolyTime.const 0) hadversary)).congr fun n => by
      dsimp only
      rw [eval_mraeRealGame_aeToMRAE_zero_eq_zeroPlaintext,
        eval_mraeRealGame_aeToMRAEAdversary (zeroPlaintextCipher (E n)) (sampleKey n)
          (validMsg n) (validNonce n) ctLen (fun _ _ => 0) adversary n (hct n)
          (decryptionLengthLE_zeroPlaintextCipher (E n) (sampleKey n) (validNonce n)),
        eval_mraeIdealGame_aeToMRAEAdversary]

section DirectImplications

variable {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
  {sampleKey : ℕ → ProbComp (List Bool)}

section IntegrityOnly

variable {validMsg validNonce : ℕ → List Bool → Bool} {ctLen : ℕ → ℕ → ℕ}
  (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
    (encProd encUnary encUnary) encUnary)
  (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
  (hmrae : MRAE E sampleKey validMsg validNonce ctLen)
include hctLenPoly hct hmrae

/-- `MRAE` implies multi-query ciphertext integrity (`INTCTXT`) without a decryption bound. -/
theorem MRAE.intCtxt : INTCTXT E sampleKey validMsg validNonce := by
  have hintZero := AE.intCtxt (E := fun n => zeroPlaintextCipher (E n)) hctLenPoly hct
    (hmrae.ae_zeroPlaintextCipher hctLenPoly hct)
  refine INTCTXT.of_negligible fun adversary hadversary =>
    (hintZero.negligible adversary hadversary).congr fun n => ?_
  have horacle (k : List Bool) :
      (E n).verifyIntCtxtOracle (validMsg n) (validNonce n) k =
        (zeroPlaintextCipher (E n)).verifyIntCtxtOracle (validMsg n) (validNonce n) k := by
    funext q st
    cases q <;> simp [verifyIntCtxtOracle, zeroPlaintextCipher]
  simp only [verifyIntCtxtGame, verifyIntCtxtExperiment, horacle]

/-- `MRAE` implies single-forgery `CiphertextIntegrity` without a decryption bound. -/
theorem MRAE.ciphertextIntegrity : CiphertextIntegrity E sampleKey validMsg validNonce :=
  (hmrae.intCtxt hctLenPoly hct).ciphertextIntegrity hctLenPoly hct

end IntegrityOnly

section WithValid

variable {valid : ℕ → List Bool → List Bool → Bool}
  {validMsg validNonce : ℕ → List Bool → Bool} {ctLen : ℕ → ℕ → ℕ}

/-- `MRAE` implies associated-data IND-CPA (`INDCPAAD`) without a decryption bound. -/
theorem MRAE.indcpaAD
    (hvalidPoly : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => valid n m₀ m₁)
      encValidPairInput encBool)
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadm : ∀ n m₀ m₁, valid n m₀ m₁ = true →
      validMsg n m₀ = true ∧ validMsg n m₁ = true ∧ ctLen n m₀.length = ctLen n m₁.length)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    INDCPAAD E sampleKey valid validNonce :=
  AE.indcpaAD (E := fun n => zeroPlaintextCipher (E n)) hvalidPoly hctLenPoly hadm hct
    (hmrae.ae_zeroPlaintextCipher hctLenPoly hct)

/-- `MRAE` implies `AEAD` (`INDCPAAD ∧ CiphertextIntegrity`) without a decryption bound. -/
theorem MRAE.aead
    (hvalidPoly : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => valid n m₀ m₁)
      encValidPairInput encBool)
    (hctLenPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctLen p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadm : ∀ n m₀ m₁, valid n m₀ m₁ = true →
      validMsg n m₀ = true ∧ validMsg n m₁ = true ∧ ctLen n m₀.length = ctLen n m₁.length)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctLen n))
    (hmrae : MRAE E sampleKey validMsg validNonce ctLen) :
    AEAD E sampleKey valid validMsg validNonce :=
  ⟨hmrae.indcpaAD hvalidPoly hctLenPoly hadm hct, hmrae.ciphertextIntegrity hctLenPoly hct⟩

end WithValid

end DirectImplications

end Cslib.Crypto.NonceCipher
