/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.ForgerBridge
public import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Shared word-level Attack Game 6.2 adapters and Theorem 6.1 reduction

Provides the shared computational word-level Attack Game 6.2 adversary interface (`VqForger`),
separate signing/verification query budgets (`IsWordSigningQueryBounded`,
`IsWordVerificationQueryBounded`), multi-tape state encodings (`encVqState`), the single-query
embedding `sufToVqForgerOn` (`SUFCMAVq → SUFCMA`), and the uniform planted-query guessing
reduction `wordVqToForger` (`SUFCMA → SUFCMAVq`, [BonehShoup2023], Section 6.2, Theorem 6.1,
pp. 221–223) shared by `MAC.VerificationQueries` (restricted message lengths) and
`Signature.VerificationQueries` (unrestricted `WordSignatureScheme`).

## Main definitions

* `Cslib.Crypto.VqForger`, `Cslib.Crypto.VqForger.toTyped`,
  `Cslib.Crypto.IsWordSigningQueryBounded`, `Cslib.Crypto.IsWordVerificationQueryBounded`:
  word-level Attack Game 6.2 adversaries, typed view adapter, and pathwise signing/verification
  query budgets.
* `Cslib.Crypto.encVqState`: multi-tape encoding of `VqOracleState (List Bool) (List Bool)`.
* `Cslib.Crypto.sufToVqForgerOn`, `Cslib.Crypto.sufToVqForger`: embed a `Forger` into `VqForger`
  using one verification query.
* `Cslib.Crypto.wordVqToForger`: shared uniform planted-query guessing reduction sampling its
  verification-query index via `ProbComp.sampleModIndex (width n) (Qv n)` and checking signing
  admissibility via `admit n msg`.

## Main results

* `Cslib.Crypto.vqOracle_sign_step_bound`, `Cslib.Crypto.isPPTOn_run_vqOracle`:
  shared signing-branch length bound and strict-PPT certificate for running a `VqForger` against
  a `VqOracleState` handler.
* `Cslib.Crypto.isOraclePPT_sufToVqForgerOn`, `Cslib.Crypto.isOraclePPT_sufToVqForger`,
  `Cslib.Crypto.eval_vqForgeExperimentWithFreshness_sufToVqForgerOn`:
  strict oracle-PPT preservation and exact typed experiment-equality bridge for `sufToVqForgerOn`
  and `sufToVqForger`.
* `Cslib.Crypto.isOraclePPT_wordVqToForger`, `Cslib.Crypto.isQueryBounded_wordVqToForger`,
  `Cslib.Crypto.eval_wordVqToForger_run_eq`: strict oracle-PPT certificate, signing-query
  preservation, and exact simulation bridge to `vqToForgerOn`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.2 (Attack Game 6.2 and Theorem 6.1, pp. 220–223).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-! ### Word-level Attack Game 6.2 adversaries and query budgets -/

/-- Word-level adversary for Attack Game 6.2: given unary security parameter `n` and auxiliary
input, interacts with a `Bool`-tagged word channel (`false` for signing, `true` for verification)
and returns `Unit`. -/
abbrev VqForger : Type := ℕ → List Bool → FunctionOracleComp Bool Unit

/-- Pathwise budget of at most `Q_s` signing queries (`(false, msg)`) on a `Bool`-tagged word
channel. -/
abbrev IsWordSigningQueryBounded {α : Type} (program : FunctionOracleComp Bool α)
    (Q_s : ℕ) : Prop :=
  OracleComp.IsCostBounded
    (Sum.elim (fun _ => 0) (fun req => if req.1 then 0 else 1)) program Q_s

/-- Pathwise budget of at most `Q_v` verification queries (`(true, raw)`) on a `Bool`-tagged word
channel. -/
abbrev IsWordVerificationQueryBounded {α : Type} (program : FunctionOracleComp Bool α)
    (Q_v : ℕ) : Prop :=
  OracleComp.IsCostBounded
    (Sum.elim (fun _ => 0) (fun req => if req.1 then 1 else 0)) program Q_v

/-- One word-level signing query `(false, msg)` costs `1` signing query. -/
theorem IsWordSigningQueryBounded.query_sign (msg : List Bool) :
    IsWordSigningQueryBounded
      (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, msg)) 1 :=
  ProbOracleComp.isCostBounded_query _ (false, msg)

/-- One word-level verification query `(true, raw)` costs `0` signing queries. -/
theorem IsWordSigningQueryBounded.query_verify (raw : List Bool) :
    IsWordSigningQueryBounded
      (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, raw)) 0 :=
  ProbOracleComp.isCostBounded_query _ (true, raw)

/-- One word-level signing query `(false, msg)` costs `0` verification queries. -/
theorem IsWordVerificationQueryBounded.query_sign (msg : List Bool) :
    IsWordVerificationQueryBounded
      (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, msg)) 0 :=
  ProbOracleComp.isCostBounded_query _ (false, msg)

/-- One word-level verification query `(true, raw)` costs `1` verification query. -/
theorem IsWordVerificationQueryBounded.query_verify (raw : List Bool) :
    IsWordVerificationQueryBounded
      (ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, raw)) 1 :=
  ProbOracleComp.isCostBounded_query _ (true, raw)

/-- A total external query budget bounds the number of signing queries. -/
theorem IsWordSigningQueryBounded.of_isQueryBounded {α : Type} {program : FunctionOracleComp Bool α}
    {Q : ℕ} (h : program.IsQueryBounded Q) : IsWordSigningQueryBounded program Q :=
  h.of_le fun q => by rcases q with k | ⟨⟨⟩, raw⟩ <;> simp

/-- A total external query budget bounds the number of verification queries. -/
theorem IsWordVerificationQueryBounded.of_isQueryBounded {α : Type}
    {program : FunctionOracleComp Bool α} {Q : ℕ} (h : program.IsQueryBounded Q) :
    IsWordVerificationQueryBounded program Q :=
  h.of_le fun q => by rcases q with k | ⟨⟨⟩, raw⟩ <;> simp

/-- Separate word signing and verification query budgets yield a total external query budget of
`Q_s + Q_v`. -/
theorem IsQueryBounded.of_word_signing_and_verification {α : Type}
    {program : FunctionOracleComp Bool α} {Q_s Q_v : ℕ}
    (hs : IsWordSigningQueryBounded program Q_s)
    (hv : IsWordVerificationQueryBounded program Q_v) :
    program.IsQueryBounded (Q_s + Q_v) :=
  (hs.add hv).of_le fun q => by rcases q with k | ⟨⟨⟩, raw⟩ <;> simp

/-- Adapt a word-level `VqForger` at `(n, aux)` into a typed Attack Game 6.2 program over
`forgeVqSpec (List Bool) (List Bool)`: `(false, msg)` becomes `Sum.inl msg`, and `(true, raw)`
becomes `Sum.inr (undelimit raw, dropDelimited raw)` with its `Bool` verdict encoded as `[ok]`. -/
@[expose] def VqForger.toTyped (adversary : VqForger) (n : ℕ) (aux : List Bool) :
    ProbOracleComp (forgeVqSpec (List Bool) (List Bool)) Unit :=
  OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
      (fun req : Bool × List Bool =>
        if req.1 then
          (fun ok : Bool => [ok]) <$>
            ProbOracleComp.query (spec := forgeVqSpec (List Bool) (List Bool))
              (Sum.inr (undelimit req.2, dropDelimited req.2))
        else
          ProbOracleComp.query (spec := forgeVqSpec (List Bool) (List Bool)) (Sum.inl req.2)))
    (adversary n aux)

/-- `VqForger.toTyped` preserves signing query budgets. -/
theorem VqForger.isSigningQueryBounded_toTyped {adversary : VqForger} {n : ℕ} {aux : List Bool}
    {Q_s : ℕ} (h : IsWordSigningQueryBounded (adversary n aux) Q_s) :
    IsSigningQueryBounded (adversary.toTyped n aux) Q_s :=
  h.interpret fun
    | .inl k => ProbOracleComp.isCostBounded_sample _ (ProbComp.unifFin k)
    | .inr ⟨false, raw⟩ => IsSigningQueryBounded.query_sign raw
    | .inr ⟨true, raw⟩ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (IsSigningQueryBounded.query_verify (undelimit raw, dropDelimited raw))

/-- `VqForger.toTyped` preserves verification query budgets. -/
theorem VqForger.isVerificationQueryBounded_toTyped {adversary : VqForger} {n : ℕ}
    {aux : List Bool} {Q_v : ℕ} (h : IsWordVerificationQueryBounded (adversary n aux) Q_v) :
    IsVerificationQueryBounded (adversary.toTyped n aux) Q_v :=
  h.interpret fun
    | .inl k => ProbOracleComp.isCostBounded_sample _ (ProbComp.unifFin k)
    | .inr ⟨false, raw⟩ => IsVerificationQueryBounded.query_sign raw
    | .inr ⟨true, raw⟩ => (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (IsVerificationQueryBounded.query_verify (undelimit raw, dropDelimited raw))

/-- Multi-tape encoding of `VqOracleState (List Bool) (List Bool)` as the framed pair
`encProd (encList (encProd encBits encBits)) encBool` of the chronological `(msg, tag)` signing
`log` and the `won` latch. -/
enc_structure encVqState : VqOracleState (List Bool) (List Bool) where
  log : (encList (encProd encBits encBits)),
  won : encBool

/-- Shared per-call output and log bound for the signing branch of a `VqOracleState` handler. -/
theorem vqOracle_sign_step_bound {c d : ℕ}
    {signFn : List Bool → List Bool → ProbComp (List Bool)}
    (hlen : ∀ a : List Bool × List Bool, ∀ tag ∈ (ProbComp.eval (signFn a.1 a.2)).support,
      (encBits tag).length ≤ c * ((encProd encBits encBits a).length + 1) ^ d)
    {key msg : List Bool} {st : VqOracleState (List Bool) (List Bool)}
    {result : List Bool × VqOracleState (List Bool) (List Bool)}
    (hresult : result ∈ (ProbComp.eval (do
      let tag ← signFn key msg
      pure (tag, ⟨(msg, tag) :: st.log, st.won⟩))).support) :
    result.1.length ≤ c * (2 * key.length + msg.length + 2) ^ d + 1 ∧
      (result.2.log = st.log ∨
        ∃ tag, tag.length ≤ c * (2 * key.length + msg.length + 2) ^ d ∧
          result.2.log = (msg, tag) :: st.log) := by
  supp_cases hresult with ⟨tag, htag, rfl⟩
  have htagLen := hlen (key, msg) tag htag
  simp only [encBits_apply, length_encProd] at htagLen
  have htag_le : tag.length ≤ c * (2 * key.length + msg.length + 2) ^ d :=
    htagLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  exact ⟨Nat.le_succ_of_le htag_le, Or.inr ⟨tag, htag_le, rfl⟩⟩

/-- Shared strict-PPT certificate for running an oracle-PPT `VqForger` against any `VqOracleState`
handler whose per-call reply and log growth are polynomially bounded in a caller-extracted key
word and the query payload. -/
theorem isPPTOn_run_vqOracle {Caller : Type} {encCaller : Caller ↪ List Bool}
    {oracle : Caller → Bool × List Bool →
      StateT (VqOracleState (List Bool) (List Bool)) ProbComp (List Bool)}
    (prepare : Caller → ℕ × List Bool)
    (hprep : ComputableInPolyTime prepare encCaller (encProd encUnary encBits))
    (keyFn : Caller → List Bool)
    (hkey : ComputableInPolyTime keyFn encCaller encBits)
    (horacle : IsPPTOn (encHandlerCall encCaller encBool encVqState)
      (encProd encBits encVqState)
      (fun ⟨caller, request, st⟩ => oracle caller request st))
    (c d : ℕ)
    (hstep : ∀ caller request st result,
      result ∈ (ProbComp.eval (oracle caller request st)).support →
      result.1.length ≤ c * (2 * (keyFn caller).length + request.2.length + 2) ^ d + 1 ∧
        (result.2.log = st.log ∨
          ∃ tag, tag.length ≤ c * (2 * (keyFn caller).length + request.2.length + 2) ^ d ∧
            result.2.log = (request.2, tag) :: st.log))
    {adversary : VqForger} (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsPPTOn encCaller (encProd (encFinEnum Unit) encVqState)
      (fun caller =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (oracle caller))
          (adversary (prepare caller).1 (prepare caller).2)).run ⟨[], false⟩) := by
  have _ := hkey
  apply hadversary.run_interpret_preprocess
    (operationEncoding := encBool)
    (stateEncoding := encVqState)
    (prepare := prepare)
    (initial := fun _ => (⟨[], false⟩ : VqOracleState (List Bool) (List Bool)))
    (resources := fun caller query =>
      4 * (c * (2 * (keyFn caller).length + query.length + 2) ^ d) + 8 * query.length + 12)
    hprep horacle (by fun_prop) (fun _ _ => True) (fun _ => trivial) (by fun_prop)
  intro caller request st _ result hresult
  rcases result with ⟨res, ⟨log', won'⟩⟩
  dsimp only at hresult ⊢
  rcases hstep caller request st (res, ⟨log', won'⟩) hresult with
    ⟨hresLen, hlog | ⟨tag, htagLen, hlog⟩⟩
  · subst hlog
    dsimp only at hresLen
    refine ⟨trivial, by omega, ?_⟩
    enc_len [encVqState_apply, encVqStateFields]
  · subst hlog
    dsimp only at hresLen
    refine ⟨trivial, by omega, ?_⟩
    enc_len [encVqState_apply, encVqStateFields]

private enc_structure encMsgTagPlanted : ProbOracleComp.PlantedState (List Bool × List Bool) where
  rem : encUnary,
  hasCaptured : encBool,
  candidate : (encProd encBits encBits)

private enc_structure encVqPlantedState :
    ProbOracleComp.PlantedOracleState (List Bool × List Bool) (List (List Bool × List Bool)) where
  planted : encMsgTagPlanted,
  oracleState : (encList (encProd encBits encBits))

/-! ### Attack Game 6.2 to Attack Game 6.1 embedding (`sufToVqForgerOn`, `sufToVqForger`) -/

private def sufToVqStep (tagCap : ℕ → ℕ) (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Bool) (List Bool) :=
  fun u =>
    (·, u) <$> (List.take (tagCap request.2.length) <$> ProbOracleComp.query (false, request.2))

/-- Embed a standard Attack Game 6.1 `Forger` into Attack Game 6.2 (`VqForger`): forward every
signing query `((), msg)` to `(false, msg)` (truncating the reply to `tagBound n msg.length` bits)
and submit the final candidate `(msg, sig)` as a single verification query
`(true, encProd encBits encBits (msg, sig))`. -/
def sufToVqForgerOn (tagBound : ℕ → ℕ → ℕ) (adversary : Forger) : VqForger :=
  fun n aux => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (sufToVqStep (tagBound n)))
      (adversary n aux)).run ()
    let _ ← List.take 0 <$> ProbOracleComp.query (true, encProd encBits encBits out.1)
    return ()

/-- Embed a `Forger` into `VqForger` using a message-length-independent tag bound `tagBound n`. -/
abbrev sufToVqForger (tagBound : ℕ → ℕ) (adversary : Forger) : VqForger :=
  sufToVqForgerOn (fun n _ => tagBound n) adversary

/-- `sufToVqForgerOn tagBound adversary` is uniformly strict oracle-PPT whenever `tagBound` is
polynomial-time computable in unary and `adversary` is oracle-PPT. -/
theorem isOraclePPT_sufToVqForgerOn {tagBound : ℕ → ℕ → ℕ}
    (htagBound : ComputableInPolyTime (fun p : ℕ × ℕ => tagBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encFinEnum Unit) (sufToVqForgerOn tagBound adversary) := by
  have hrun : IsOraclePPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encFinEnum Unit))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (sufToVqStep (tagBound caller.1)))
          (adversary caller.1 caller.2)).run ()) := by
    apply hadversary.run_interpret_preprocess_open
      (operationEncoding := encFinEnum Unit)
      (stateEncoding := encFinEnum Unit)
      (prepare := id)
      (initial := fun _ => ())
      (resources := fun caller req => tagBound caller.1 req.length)
      (by fun_prop)
      (by realize_ppt [sufToVqStep])
      (ComputableInPolyTime.const ())
      (fun _ _ => True) (fun _ => trivial) (by fun_prop)
    intro caller request _ _ result hresult
    unfold sufToVqStep at hresult
    supp_cases hresult
    exact ⟨trivial, List.length_take_le _ _, by simp⟩
  realize_ppt [sufToVqForgerOn]

/-- `sufToVqForger tagBound adversary` is uniformly strict oracle-PPT whenever `tagBound` is
polynomial-time computable in unary and `adversary` is oracle-PPT. -/
theorem isOraclePPT_sufToVqForger {tagBound : ℕ → ℕ}
    (htagBound : ComputableInPolyTime tagBound encUnary encUnary)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encFinEnum Unit) (sufToVqForger tagBound adversary) :=
  isOraclePPT_sufToVqForgerOn (htagBound.comp' (ComputableInPolyTime.fst _ _)) hadversary

/-- When `tagBound n msg.length` upper-bounds every honest signature returned by `signer`, running
`(sufToVqForgerOn tagBound adversary).toTyped n (aux pk)` in `vqForgeExperimentWithFreshness` has
the exact Boolean law of running `adversary.toTyped n (aux pk)` in `forgeExperiment` with the same
`keyGen`, `signer`, `verify`, and `fresh`. -/
theorem eval_vqForgeExperimentWithFreshness_sufToVqForgerOn
    {PK SK : Type} (keyGen : ProbComp (PK × SK))
    (signer : Signer SK (List Bool) (List Bool))
    (verify : PK → SK → List Bool → List Bool → Bool)
    (fresh : List Bool → List Bool → List (List Bool × List Bool) → Bool)
    {tagBound : ℕ → ℕ → ℕ} {n : ℕ} (aux : PK → List Bool)
    (htagBound : ∀ pk sk, (pk, sk) ∈ (ProbComp.eval keyGen).support →
      ∀ log msg prog, signer sk log msg = some prog →
      ∀ tag ∈ (ProbComp.eval prog).support, tag.length ≤ tagBound n msg.length)
    (adversary : Forger) :
    ProbComp.eval
        (vqForgeExperimentWithFreshness keyGen signer verify fresh
          (fun pk => (sufToVqForgerOn tagBound adversary).toTyped n (aux pk))) =
      ProbComp.eval
        (forgeExperiment keyGen signer verify fresh
          (fun pk => adversary.toTyped n (aux pk))) := by
  simp only [vqForgeExperimentWithFreshness, forgeExperiment, pmf_norm,
    ProbOracleComp.runLogWith, ProbOracleComp.eval_runState]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  dsimp only [VqForger.toTyped, Forger.toTyped, sufToVqForgerOn]
  have hsample (k : ℕ) :
      OracleComp.query (spec := probOracleSpec (fun _ : List Bool => List Bool)) (.inl k) =
        ProbOracleComp.sample (ProbComp.unifFin k) := rfl
  simp only [hsample, ProbOracleComp.runWith_interpret_sumHandler]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret,
    PMF.bind_map, PMF.bind_bind]
  let typedStep (q : List Bool ⊕ (List Bool × List Bool)) (st : VqOracleState _ _) :=
    ProbComp.eval (vqOracleWithFreshness signer verify fresh pk sk q st)
  let wordStep (q : Bool × List Bool) :=
    ProbOracleComp.runWith typedStep
      (if q.1 then (fun ok : Bool => [ok]) <$>
        ProbOracleComp.query (Sum.inr (undelimit q.2, dropDelimited q.2))
      else ProbOracleComp.query (Sum.inl q.2))
  let represent (log : List (List Bool × List Bool)) :
      Unit × VqOracleState (List Bool) (List Bool) := ((), ⟨log, false⟩)
  have hsim := ProbOracleComp.runWith_map_state
    (oracle := fun req =>
      ProbOracleComp.runWith (fun q s => ProbComp.eval (ProbOracleComp.logOracle (signer sk) q s))
        (ProbOracleComp.query req.2))
    (oracle' := fun req state =>
      (ProbOracleComp.runWith wordStep ((sufToVqStep (tagBound n) req).run state.1)
        state.2).map (fun ⟨⟨a, b⟩, c⟩ => (a, b, c)))
    (represent := represent)
    (step := fun ⟨⟨⟩, msg⟩ log => by
      dsimp only [sufToVqStep, StateT.run, represent, wordStep, typedStep]
      simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, vqOracleWithFreshness, ProbOracleComp.logOracle, pmf_norm]
      cases hsign : signer sk log msg with
      | none =>
        simp [ProbOracleComp.logOracle, hsign, StateT.run, Prod.map, pmf_norm,
          show (default : List Bool) = [] from rfl]
      | some prog =>
        simp only [ProbOracleComp.logOracle, hsign, StateT.run, ProbComp.eval_map, PMF.map_comp,
          Function.comp_def, Prod.map, id_eq]
        rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
        refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
        simp only [Function.comp_apply,
          List.take_of_length_le (htagBound pk sk hkeys log msg prog hsign tag htag)])
    (adversary n (aux pk)) []
  have hinit : ((), (⟨[], false⟩ : VqOracleState (List Bool) (List Bool))) = represent [] := rfl
  rw [hinit, ← hsim, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨msg, tag⟩, log⟩ _ => ?_
  simp [represent, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    vqOracleWithFreshness, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, pmf_norm]

/-! ### Shared Theorem 6.1 planted-query reduction (`wordVqToForger`) -/

private def wordVqToForgerHandler (admit : ℕ → List Bool → Bool) (n : ℕ)
    (replyBound : ℕ → ℕ) (request : Bool × List Bool) :
    StateT
      (ProbOracleComp.PlantedOracleState (List Bool × List Bool) (List (List Bool × List Bool)))
      (FunctionOracleComp Unit) (List Bool) :=
  fun st =>
    if st.planted.hasCaptured then
      if request.1 then pure ([false], st) else pure ([], st)
    else if request.1 then
      let cand := (undelimit request.2, dropDelimited request.2)
      if st.planted.rem == 0 then
        pure ([false], ⟨⟨0, true, cand⟩, st.oracleState⟩)
      else
        pure ([st.oracleState.contains cand],
          ⟨⟨st.planted.rem - 1, false, ([], [])⟩, st.oracleState⟩)
    else
      if admit n request.2 then
        (fun tag => (tag, ⟨st.planted, (request.2, tag) :: st.oracleState⟩)) <$>
          (List.take (replyBound request.2.length) <$> ProbOracleComp.query ((), request.2))
      else
        pure ([], st)

/-- Executable word-level implementation of `wordVqToForger` used to certify `IsOraclePPT`. -/
private noncomputable def wordVqToForgerImpl (admit : ℕ → List Bool → Bool)
    (replyBound : ℕ → ℕ → ℕ) (width Qv : ℕ → ℕ) (passAux : Bool) (adversary : VqForger) :
    Forger :=
  fun n aux => do
    let j ← ProbOracleComp.sample (ProbComp.sampleModIndex (width n) (Qv n))
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (wordVqToForgerHandler admit n (replyBound n)))
      (adversary n (if passAux then aux else []))).run
        (ProbOracleComp.PlantedOracleState.init j ([], []) [])
    return out.2.planted.candidate

/-- Shared uniform Attack Game 6.2 to Attack Game 6.1 reduction ([BonehShoup2023], Section 6.2,
Theorem 6.1, pp. 221–223): wraps `vqToForgerOn` with `ProbComp.sampleModIndex (width n) (Qv n)`
and `admit n`, truncating every external signing-oracle reply to `replyBound n msg.length` bits. -/
noncomputable def wordVqToForger (admit : ℕ → List Bool → Bool) (replyBound : ℕ → ℕ → ℕ)
    (width Qv : ℕ → ℕ) (passAux : Bool) (adversary : VqForger) : Forger :=
  fun n aux =>
    ProbOracleComp.simulate
      (fun msg => List.take (replyBound n msg.length) <$> ProbOracleComp.query ((), msg))
      (vqToForgerOn (fun _ msg => admit n msg) (ProbComp.sampleModIndex (width n) (Qv n))
        (fun _ => adversary.toTyped n (if passAux then aux else [])) ())

private theorem runWith_wordVqToForgerImpl_eq (admit : ℕ → List Bool → Bool)
    (replyBound : ℕ → ℕ → ℕ) (width Qv : ℕ → ℕ) (passAux : Bool) (adversary : VqForger)
    (n : ℕ) (aux : List Bool) {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) (state : State) :
    ProbOracleComp.runWith oracle
        (wordVqToForgerImpl admit replyBound width Qv passAux adversary n aux) state =
      ProbOracleComp.runWith oracle
        (wordVqToForger admit replyBound width Qv passAux adversary n aux) state := by
  dsimp only [wordVqToForgerImpl, wordVqToForger, vqToForgerOn]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_sample_bind,
    ProbOracleComp.runWith_sample_bind]
  refine PMF.bind_congr_on_support _ _ _ fun j _ => ?_
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind]
  conv_rhs =>
    rw [ProbOracleComp.runWith_run_interpret]
    dsimp only [VqForger.toTyped]
    rw [ProbOracleComp.runWith_interpret_sumHandler]
  simp only [ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def]
  conv_rhs =>
    rw [show (fun x : Unit × (ProbOracleComp.PlantedOracleState (List Bool × List Bool)
          (List (List Bool × List Bool)) × State) => PMF.pure (x.2.1.planted.candidate, x.2.2)) =
        (fun y : (Unit × ProbOracleComp.PlantedOracleState (List Bool × List Bool)
          (List (List Bool × List Bool))) × State => PMF.pure (y.1.2.planted.candidate, y.2)) ∘
        (fun x => ((x.1, ⟨x.2.1.planted, x.2.1.oracleState.reverse⟩), x.2.2)) from rfl,
      ← PMF.bind_map]
  refine congrArg (PMF.bind · _) ?_
  refine ProbOracleComp.runWith_run_interpret_map
    (rep₂ := fun st : ProbOracleComp.PlantedOracleState (List Bool × List Bool)
        (List (List Bool × List Bool)) × State =>
      ProbOracleComp.PlantedOracleState.mk st.1.planted st.1.oracleState.reverse)
    (repE := Prod.snd) (hstep := ?_)
    (prog := adversary n (if passAux then aux else []))
    (s₁ := (ProbOracleComp.PlantedOracleState.init j default [], state))
  rintro ⟨b, raw⟩ ⟨st, s⟩
  dsimp only [wordVqToForgerHandler, vqToForgerHandler, StateT.run]
  cases hcap : st.planted.hasCaptured
  · cases b
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_query]
      by_cases hadm : admit n raw = true
      · simp [hadm, runWith_norm, pmf_norm, Function.comp_def]
      · simp [hadm, show (default : List Bool) = [] from rfl, runWith_norm, pmf_norm]
    · simp only [hcap, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query]
      cases st.planted.rem == 0
      · simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
          Prod.map, id_eq, List.contains_eq_mem, List.mem_reverse,
          show (default : List Bool × List Bool) = ([], []) from rfl]
        convert rfl
      · simp
  · cases b <;> simp [hcap, show (default : List Bool) = [] from rfl, runWith_norm, pmf_norm]

private theorem isOraclePPTOn_wordVqToForgerHandler
    {admit : ℕ → List Bool → Bool}
    (hadmit : ComputableInPolyTime (fun p : ℕ × List Bool => admit p.1 p.2)
      (encProd encUnary encBits) encBool)
    {replyBound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    let ECaller := encProd (encProd encUnary encBits) encUnary
    IsOraclePPTOn
      (encProd ECaller (encProd (encProd encBool encBits) encVqPlantedState))
      (encProd encBits encVqPlantedState)
      (fun pair : ((ℕ × List Bool) × ℕ) ×
          ((Bool × List Bool) ×
            ProbOracleComp.PlantedOracleState (List Bool × List Bool)
              (List (List Bool × List Bool))) =>
        wordVqToForgerHandler admit pair.1.1.1 (replyBound pair.1.1.1) pair.2.1 pair.2.2) := by
  intro ECaller
  have hpair := ComputableInPolyTime.fst
    ECaller (encProd (encProd encBool encBits) encVqPlantedState)
  have hreq := ComputableInPolyTime.snd
    ECaller (encProd (encProd encBool encBits) encVqPlantedState)
  have hadm := hadmit.comp' (hpair.fst'.fst'.prod hreq.fst'.snd')
  have hbnd := hbound.comp'
    (hpair.fst'.fst'.prod (ComputableInPolyTime.length_bits.comp' hreq.fst'.snd'))
  simp only [wordVqToForgerHandler, List.contains_eq_mem]
  realize_ppt

private theorem isOraclePPTOn_run_wordVqToForger
    {admit : ℕ → List Bool → Bool}
    (hadmit : ComputableInPolyTime (fun p : ℕ × List Bool => admit p.1 p.2)
      (encProd encUnary encBits) encBool)
    {replyBound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (passAux : Bool) {adversary : VqForger}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsOraclePPTOn (encProd (encProd encUnary encBits) encUnary)
      (encProd (encFinEnum Unit) encVqPlantedState)
      (fun caller : (ℕ × List Bool) × ℕ =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (wordVqToForgerHandler admit caller.1.1 (replyBound caller.1.1)))
          (adversary caller.1.1 (if passAux then caller.1.2 else []))).run
          (ProbOracleComp.PlantedOracleState.init caller.2 ([], []) [])) := by
  have hbndRes : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
        4 * replyBound p.1.1.1 p.2.length + 8 * p.2.length + 16)
      (encProd (encProd (encProd encUnary encBits) encUnary) encBits) encUnary := by
    have _ := hbound
    realize_ppt
  apply hadversary.run_interpret_preprocess_open
    (operationEncoding := encBool)
    (stateEncoding := encVqPlantedState)
    (prepare := fun caller : (ℕ × List Bool) × ℕ =>
      (caller.1.1, if passAux then caller.1.2 else []))
    (initial := fun caller : (ℕ × List Bool) × ℕ =>
      ProbOracleComp.PlantedOracleState.init caller.2 ([], []) [])
    (resources := fun caller query =>
      4 * replyBound caller.1.1 query.length + 8 * query.length + 16)
    (by
      cases passAux
      · simp only [Bool.false_eq_true, ↓reduceIte]
        fun_prop
      · simp only [↓reduceIte]
        fun_prop)
    (isOraclePPTOn_wordVqToForgerHandler hadmit hbound)
    (by
      dsimp only [ProbOracleComp.PlantedOracleState.init, ProbOracleComp.PlantedState.init]
      fun_prop)
    (fun _ _ => True) (fun _ => trivial) hbndRes
  intro caller request st _ result hresult
  unfold wordVqToForgerHandler at hresult
  have hframe := length_undelimit_add_dropDelimited_le request.2
  split_ifs at hresult
  pick_goal 5
  · supp_cases hresult with ⟨tag, ⟨rawTag, -, rfl⟩, rfl⟩
    have htake := List.length_take_le (replyBound caller.1.1 request.2.length) rawTag
    refine ⟨trivial, by dsimp only; omega, ?_⟩
    enc_len [encVqPlantedState_apply, encVqPlantedStateFields,
      encMsgTagPlanted_apply, encMsgTagPlantedFields]
  all_goals
    rw [OracleComp.eq_of_mem_supportWith_pure hresult]
    refine ⟨trivial, by simp, ?_⟩
    enc_len [encVqPlantedState_apply, encVqPlantedStateFields,
      encMsgTagPlanted_apply, encMsgTagPlantedFields]

/-- `wordVqToForger` preserves uniform strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_wordVqToForger
    {admit : ℕ → List Bool → Bool}
    (hadmit : ComputableInPolyTime (fun p : ℕ × List Bool => admit p.1 p.2)
      (encProd encUnary encBits) encBool)
    {replyBound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => replyBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {width Qv : ℕ → ℕ}
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hQv : ComputableInPolyTime Qv encUnary encUnary)
    (passAux : Bool) {adversary : VqForger}
    (hadversary : IsOraclePPT (encFinEnum Unit) adversary) :
    IsOraclePPT (encProd encBits encBits)
      (wordVqToForger admit replyBound width Qv passAux adversary) := by
  have himpl : IsOraclePPT (encProd encBits encBits)
      (wordVqToForgerImpl admit replyBound width Qv passAux adversary) := by
    have _ := (isPPTOn_sampleModIndex (input := encProd encUnary encBits)
      (width := fun p : ℕ × List Bool => width p.1)
      (bound := fun p : ℕ × List Bool => Qv p.1)
      (by fun_prop) (by fun_prop)).isOraclePPTOn (Operation := Unit)
    have _ := isOraclePPTOn_run_wordVqToForger hadmit hbound passAux hadversary
    realize_ppt [wordVqToForgerImpl]
  exact himpl.congr fun n aux _ oracle state =>
    runWith_wordVqToForgerImpl_eq admit replyBound width Qv passAux adversary n aux oracle state

/-- `wordVqToForger` makes at most `Q_s` signing queries whenever the simulated `VqForger`
execution makes at most `Q_s` signing queries. -/
theorem isQueryBounded_wordVqToForger (admit : ℕ → List Bool → Bool) (replyBound : ℕ → ℕ → ℕ)
    (width Qv : ℕ → ℕ) (passAux : Bool) {adversary : VqForger} {n Q_s : ℕ} {aux : List Bool}
    (hs : IsWordSigningQueryBounded (adversary n (if passAux then aux else [])) Q_s) :
    (wordVqToForger admit replyBound width Qv passAux adversary n aux).IsQueryBounded Q_s :=
  (isQueryBounded_vqToForgerOn _ _ (VqForger.isSigningQueryBounded_toTyped hs)).simulate
    fun msg => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query ((), msg))

/-- Exact simulation bridge equating running `wordVqToForger` against a signing-pair function oracle
`pairOracle` with running `vqToForgerOn (fun _ m => admit n m)` inside `ProbOracleComp.runLogWith`
against the logging signer `signer`. -/
theorem eval_wordVqToForger_run_eq (admit : ℕ → List Bool → Bool) (replyBound : ℕ → ℕ → ℕ)
    (width Qv : ℕ → ℕ) (passAux : Bool) (adversary : VqForger) (n : ℕ) (aux : List Bool)
    (signer : List (List Bool × List Bool) → List Bool → Option (ProbComp (List Bool)))
    (pairOracle : Unit × List Bool → StateT (List (List Bool × List Bool)) ProbComp (List Bool))
    (hstep : ∀ req extLog,
      ProbComp.eval (pairOracle req extLog.reverse) =
        (ProbComp.eval (ProbOracleComp.logOracle signer req.2 extLog)).map
          fun x => (x.1, x.2.reverse))
    (hbound : ∀ extLog m prog, signer extLog m = some prog →
      ∀ tag ∈ (ProbComp.eval prog).support, tag.length ≤ replyBound n m.length) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) pairOracle)
      (wordVqToForger admit replyBound width Qv passAux adversary n aux)).run []) =
    (ProbComp.eval (ProbOracleComp.runLogWith
      (vqToForgerOn (fun _ m => admit n m) (ProbComp.sampleModIndex (width n) (Qv n))
        (fun _ => adversary.toTyped n (if passAux then aux else [])) ())
      signer)).map (fun (cand, extLog) => (cand, extLog.reverse)) := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runLogWith,
    ProbOracleComp.eval_runState]
  dsimp only [wordVqToForger]
  rw [ProbOracleComp.runWith_simulate]
  refine (ProbOracleComp.runWith_map_state
    (oracle := fun m l => ProbComp.eval (ProbOracleComp.logOracle signer m l))
    (oracle' := fun msg s =>
      ProbOracleComp.runWith (fun q st => ProbComp.eval (pairOracle q st))
        (List.take (replyBound n msg.length) <$> ProbOracleComp.query ((), msg)) s)
    (represent := List.reverse)
    (step := fun msg extLog => by
      simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hstep ((), msg) extLog,
        PMF.map_comp, Function.comp_def, Prod.map, id_eq]
      cases hprog : signer extLog msg with
      | none =>
        simp [ProbOracleComp.logOracle, hprog, show (default : List Bool) = [] from rfl]
      | some prog =>
        simp only [ProbOracleComp.logOracle, hprog, ProbComp.eval_map, PMF.map_comp,
          Function.comp_def]
        refine PMF.map_congr_on_support _ _ _ fun tag htag => ?_
        simp only [List.take_of_length_le (hbound extLog msg prog hprog tag htag)])
    _ []).symm

end Cslib.Crypto
