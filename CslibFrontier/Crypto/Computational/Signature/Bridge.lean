/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ForgerBridge
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Computational.WordSignature
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Word-level signature games as typed forgery experiments

At each security parameter `n`, the word-level EUF-CMA signature games are typed forgery
experiments of one fixed scheme, played by the word forger with its requests adapted to the
scheme's message domain.

* `SignatureScheme.toScheme` at parameter `n` restricts the message type directly to the proper
  subtype `{m : List Bool // m.length = n}` of `n`-bit words (rather than signing out-of-length
  words as a sentinel `[]`), so `(S.toScheme n).Correct` holds unconditionally
  (`SignatureScheme.correct_toScheme`) and embeds back into ambient `List Bool` via
  `Signature.Scheme.ofSubtype` to recover `Signature.Scheme.restrict`
  (`SignatureScheme.ofSubtype_toScheme_eq_restrict`,
  `Signature.Scheme.correct_iff_correctOn_ofSubtype`). `SignatureScheme.eufCmaGame` equals
  `eufCmaExperiment` of `S.toScheme n` played by `adversary.toNBit n`.
* `WordSignatureScheme.eufCmaGame` is `eufCmaExperiment` of `S.toScheme n`, with no length
  restriction, played by `adversary.toTyped n`.

The word games keep the list of queried messages, newest first; the typed experiment keeps the log
of answered pairs, oldest first, and the two agree up to that representation.

## Main definitions

* `Cslib.Crypto.Signature.Scheme.ofSubtype`: embed a typed scheme on `{m : M // p m}` into `M`,
  refusing excluded messages with `pure default` and `false`.
* `Cslib.Crypto.Forger.toNBit`: adapt a word-level `Forger` at parameter `n` to the `n`-bit message
  subtype `{m : List Bool // m.length = n}`.
* `Cslib.Crypto.SignatureScheme.toScheme`, `Cslib.Crypto.WordSignatureScheme.toScheme`: the typed
  scheme of a word-level scheme at parameter `n`.

## Main results

* `Cslib.Crypto.Signature.Scheme.restrict_ofSubtype`,
  `Cslib.Crypto.Signature.Scheme.correct_iff_correctOn_ofSubtype`: `Scheme.ofSubtype` compatibility
  with `Scheme.restrict`, `Scheme.Correct`, and `Scheme.CorrectOn`.
* `Cslib.Crypto.Forger.eval_eufCmaExperiment_toTyped`,
  `Cslib.Crypto.Forger.eval_eufCmaExperiment_restrict_toTyped`: the EUF-CMA experiment of any typed
  scheme on words, unrestricted or on a message space, played by a word forger, is the word-level
  game against the signing oracle on that space that records the queried messages.
* `Cslib.Crypto.SignatureScheme.correct_toScheme`,
  `Cslib.Crypto.SignatureScheme.ofSubtype_toScheme_eq_restrict`,
  `Cslib.Crypto.SignatureScheme.correctOn_ofSubtype_toScheme`: total `Scheme.Correct` on
  `{m : List Bool // m.length = n}` and exact `Scheme.restrict` / `Scheme.CorrectOn` agreement.
* `Cslib.Crypto.SignatureScheme.eufCmaGame_eq_eufCmaExperiment`,
  `Cslib.Crypto.WordSignatureScheme.eufCmaGame_eq_eufCmaExperiment`: the word games have the
  distributions of the typed experiments.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability
open OracleComp (sumHandler)

/-- Running a word forger with renamed requests against a logging signer, and keeping only the
queries of the log, newest first, is running it against the function oracle whose state is the list
of queries, whenever each oracle call agrees under that representation. -/
private theorem eval_runLogWith_rename {Q α : Type} (program : FunctionOracleComp Unit α)
    (decode : List Bool → Q) (signer : List (Q × List Bool) → Q → Option (ProbComp (List Bool)))
    (oracle : Unit × List Bool → StateT (List Q) ProbComp (List Bool))
    (step : ∀ (request : Unit × List Bool) (log : List (Q × List Bool)),
      (ProbComp.eval (ProbOracleComp.logOracle signer (decode request.2) log)).map
          (fun (a, log') => (a, (log'.map Prod.fst).reverse)) =
        ProbComp.eval (oracle request ((log.map Prod.fst).reverse))) :
    (ProbComp.eval (ProbOracleComp.runLogWith (OracleComp.interpret
        (sumHandler (fun k => OracleComp.query (spec := probOracleSpec fun _ : Q => List Bool)
          (.inl k)) (fun request => ProbOracleComp.query (decode request.2)))
        program) signer)).map
        (fun (a, log) => (a, (log.map Prod.fst).reverse)) =
      ProbComp.eval ((OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) oracle) program).run []) :=
  Forger.eval_runLogWith_rename_state program decode signer oracle
    (fun log => (log.map Prod.fst).reverse) step

/-- The EUF-CMA experiment of a typed scheme on words, played by `adversary.toTyped n`, is the
word-level game: run the word forger against the signing oracle that records the queried messages,
newest first, and accept a valid signature on a message that was never queried. -/
theorem Forger.eval_eufCmaExperiment_toTyped
    (S : Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool)) (adversary : Forger)
    (n : ℕ) :
    ProbComp.eval (S.eufCmaExperiment (adversary.toTyped n)) = ProbComp.eval (do
      let (pk, sk) ← S.keyGen
      let ((msg, sig), queried) ← (OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (SignatureScheme.signingOracleOf S.sign sk)) (adversary n pk)).run []
      return !queried.contains msg && S.verify pk msg sig) := by
  simp only [forgeExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1 with ⟨pk, sk⟩ : 1
  dsimp only
  rw [← eval_runLogWith_rename (adversary n pk) (fun w => w) (Signer.ofSign S.sign sk)
    (SignatureScheme.signingOracleOf S.sign sk) fun request log => by
      simp [ProbOracleComp.logOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, ProbComp.eval_map, PMF.map_comp, Function.comp_def]]
  rw [PMF.bind_map]
  congr 1 with ⟨⟨msg, sig⟩, log⟩ : 1
  simp only [Function.comp_apply, freshMessage, List.contains_reverse]
  cases S.verify pk msg sig <;> simp

/-- Running a word forger against the logging signer of `S.restrict adm`, and keeping only the
admissible messages of the log, newest first, is running it against the word signing oracle on
`adm`. The typed signer answers a query outside `adm` with `[]` and logs it, while the function
oracle answers `[]` and does not record it. -/
private theorem eval_runLogWith_restrict
    (S : Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool)) (adm : List Bool → Bool)
    {α : Type} (program : FunctionOracleComp Unit α) (sk : List Bool) :
    (ProbComp.eval (ProbOracleComp.runLogWith (OracleComp.interpret
        (sumHandler (fun k => OracleComp.query
          (spec := probOracleSpec fun _ : List Bool => List Bool) (.inl k))
          (fun request => ProbOracleComp.query request.2))
        program) (Signer.ofSign (S.restrict adm).sign sk))).map
        (fun (a, log) => (a, ((log.filter (fun p => adm p.1)).map Prod.fst).reverse)) =
      ProbComp.eval ((OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (SignatureScheme.signingOracleOn adm S.sign sk)) program).run []) :=
  Forger.eval_runLogWith_rename_state program (fun w => w) (Signer.ofSign (S.restrict adm).sign sk)
    (SignatureScheme.signingOracleOn adm S.sign sk)
    (fun log => ((log.filter (fun p => adm p.1)).map Prod.fst).reverse) fun request log => by
      have hd : (default : List Bool) = [] := rfl
      cases hadm : adm request.2 <;>
        simp [ProbOracleComp.logOracle, SignatureScheme.signingOracleOn, hadm, List.filter_append,
          ProbComp.eval_map, PMF.map_comp, Function.comp_def, hd]

/-- The EUF-CMA experiment of a scheme on words restricted to the message space `adm`, played by
`adversary.toTyped n`, is the word-level game against the signing oracle on `adm`, which also
requires the forged message to be admissible. The typed signer answers a query outside `adm` with
`[]` and logs it; the function oracle answers `[]` without recording it. The laws agree because such
a log entry never names an admissible forgery. -/
theorem Forger.eval_eufCmaExperiment_restrict_toTyped
    (S : Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool)) (adm : List Bool → Bool)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval ((S.restrict adm).eufCmaExperiment (adversary.toTyped n)) = ProbComp.eval (do
      let (pk, sk) ← S.keyGen
      let ((msg, sig), queried) ← (OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (SignatureScheme.signingOracleOn adm S.sign sk)) (adversary n pk)).run []
      return adm msg && !queried.contains msg && S.verify pk msg sig) := by
  simp only [forgeExperiment, Signature.Scheme.restrict_keyGen, ProbComp.eval_bind,
    ProbComp.eval_pure]
  congr 1 with ⟨pk, sk⟩ : 1
  dsimp only
  rw [← eval_runLogWith_restrict S adm (adversary n pk) sk, PMF.bind_map]
  congr 1 with ⟨⟨msg, sig⟩, log⟩ : 1
  -- On an admissible message, the filtered log names it exactly when the full log does.
  simp only [Function.comp_apply, Signature.Scheme.restrict_verify, freshMessage,
    List.contains_reverse]
  congr 1
  cases hadm : adm msg <;> cases S.verify pk msg sig <;> simp [List.contains_eq_mem, hadm]

namespace Signature.Scheme

/-- Embed a typed signature scheme on a subtype `{m : M // p m}` into the ambient message type `M`,
returning `pure default` when signing and `false` when verifying outside `p`. -/
def ofSubtype {PK SK M Sig : Type} [Inhabited Sig] {p : M → Prop} [DecidablePred p]
    (T : Scheme PK SK {m : M // p m} Sig) : Scheme PK SK M Sig where
  keyGen := T.keyGen
  sign sk m := if h : p m then T.sign sk ⟨m, h⟩ else pure default
  verify pk m σ := if h : p m then T.verify pk ⟨m, h⟩ σ else false

@[simp] theorem ofSubtype_keyGen {PK SK M Sig : Type} [Inhabited Sig] {p : M → Prop}
    [DecidablePred p] (T : Scheme PK SK {m : M // p m} Sig) :
    T.ofSubtype.keyGen = T.keyGen := rfl

@[simp] theorem ofSubtype_sign {PK SK M Sig : Type} [Inhabited Sig] {p : M → Prop}
    [DecidablePred p] (T : Scheme PK SK {m : M // p m} Sig) (sk : SK) (m : M) :
    T.ofSubtype.sign sk m = if h : p m then T.sign sk ⟨m, h⟩ else pure default := rfl

@[simp] theorem ofSubtype_verify {PK SK M Sig : Type} [Inhabited Sig] {p : M → Prop}
    [DecidablePred p] (T : Scheme PK SK {m : M // p m} Sig) (pk : PK) (m : M) (σ : Sig) :
    T.ofSubtype.verify pk m σ = if h : p m then T.verify pk ⟨m, h⟩ σ else false := rfl

/-- `Scheme.ofSubtype` is already restricted to `fun m => decide (p m)` under `Scheme.restrict`. -/
@[simp] theorem restrict_ofSubtype {PK SK M Sig : Type} [Inhabited Sig] {p : M → Prop}
    [DecidablePred p] (T : Scheme PK SK {m : M // p m} Sig) :
    T.ofSubtype.restrict (fun m => decide (p m)) = T.ofSubtype := by
  cases T
  dsimp only [Scheme.restrict, ofSubtype]
  congr
  · funext sk m
    by_cases h : p m <;> simp [h]
  · funext pk m σ
    by_cases h : p m <;> simp [h]

/-- Total correctness `T.Correct` on `{m : M // p m}` is equivalent to restricted-domain
correctness `T.ofSubtype.CorrectOn (fun m => decide (p m))` on `M`. -/
theorem correct_iff_correctOn_ofSubtype {PK SK M Sig : Type} [Inhabited Sig] {p : M → Prop}
    [DecidablePred p] (T : Scheme PK SK {m : M // p m} Sig) :
    T.Correct ↔ T.ofSubtype.CorrectOn (fun m => decide (p m)) := by
  constructor
  · intro h keys hk m hm σ hσ
    have hp : p m := of_decide_eq_true hm
    simp only [ofSubtype_keyGen, ofSubtype_sign, ofSubtype_verify,
      dite_eq_left_of_eq_true (eq_true hp)] at hk hσ ⊢
    exact h keys hk ⟨m, hp⟩ σ hσ
  · intro h keys hk m σ hσ
    have hσ' : σ ∈ (ProbComp.eval (T.ofSubtype.sign keys.2 m.val)).support := by
      simpa only [ofSubtype_sign, dite_eq_left_of_eq_true (eq_true m.property)] using hσ
    simpa only [ofSubtype_verify, dite_eq_left_of_eq_true (eq_true m.property)] using
      h keys hk m.val (decide_eq_true m.property) σ hσ'

end Signature.Scheme

/-- Adapt a word-level `Forger` at security parameter `n` to the `n`-bit message subtype
`{m : List Bool // m.length = n}`: `n`-bit queries are forwarded to the signing oracle, queries of
any other length return `[]` locally without querying the oracle, `n`-bit output candidates are
returned on the subtype, and out-of-length output candidates fall back to querying `0 ^ n` and
replaying that pair (which is never fresh under `Signer.ofSign`, i.e., in `eufCmaExperiment` and
`sufCmaExperiment`; under query-capped signers such as `Signer.oneTime`, only forgers whose final
output already has length `n` avoid this fallback). -/
def Forger.toNBit (adversary : Forger) (n : ℕ) :
    Signature.Forger (List Bool) {m : List Bool // m.length = n} (List Bool) :=
  fun pk => do
    let (msg, sig) ←
      OracleComp.interpret
        (sumHandler
          (fun k => OracleComp.query
            (spec := probOracleSpec fun _ : {m : List Bool // m.length = n} => List Bool) (.inl k))
          (fun request =>
            if h : request.2.length = n then
              ProbOracleComp.query ⟨request.2, h⟩
            else
              pure []))
        (adversary n pk)
    if h : msg.length = n then
      return (⟨msg, h⟩, sig)
    else
      let dummy : {m : List Bool // m.length = n} :=
        ⟨List.replicate n false, List.length_replicate⟩
      let σ ← ProbOracleComp.query dummy
      return (dummy, σ)

namespace SignatureScheme

/-- The typed scheme of `S` at parameter `n`: the same algorithms at `n`, restricted at the type
level to `{m : List Bool // m.length = n}`. -/
def toScheme (S : SignatureScheme) (n : ℕ) :
    Signature.Scheme (List Bool) (List Bool) {m : List Bool // m.length = n} (List Bool) where
  keyGen := S.keyGen n
  sign sk msg := S.sign sk msg.val
  verify pk msg sig := S.verify pk msg.val sig

@[simp] theorem toScheme_keyGen (S : SignatureScheme) (n : ℕ) :
    (S.toScheme n).keyGen = S.keyGen n := rfl

@[simp] theorem toScheme_sign (S : SignatureScheme) (n : ℕ) (sk : List Bool)
    (msg : {m : List Bool // m.length = n}) :
    (S.toScheme n).sign sk msg = S.sign sk msg.val := rfl

@[simp] theorem toScheme_verify (S : SignatureScheme) (n : ℕ) (pk : List Bool)
    (msg : {m : List Bool // m.length = n}) (sig : List Bool) :
    (S.toScheme n).verify pk msg sig = S.verify pk msg.val sig := rfl

/-- Every `SignatureScheme` induces a totally `Signature.Scheme.Correct` typed scheme on
`{m : List Bool // m.length = n}`. -/
theorem correct_toScheme (S : SignatureScheme) (n : ℕ) : (S.toScheme n).Correct :=
  fun keys hkeys msg sig hsig => S.verify_sign n keys hkeys msg.val msg.property sig hsig

/-- Embedding `S.toScheme n` back into ambient `List Bool` messages via `Signature.Scheme.ofSubtype`
recovers `Signature.Scheme.restrict` on `(·.length == n)`. -/
theorem ofSubtype_toScheme_eq_restrict (S : SignatureScheme) (n : ℕ) :
    (S.toScheme n).ofSubtype =
      Signature.Scheme.restrict ⟨S.keyGen n, S.sign, S.verify⟩ (·.length == n) := by
  dsimp only [Signature.Scheme.ofSubtype, Signature.Scheme.restrict, toScheme]
  congr
  · funext sk msg
    by_cases h : msg.length = n <;> simp [h]
  · funext pk msg sig
    by_cases h : msg.length = n <;> simp [h]

/-- `(S.toScheme n).ofSubtype` satisfies `Signature.Scheme.CorrectOn (·.length == n)`. -/
theorem correctOn_ofSubtype_toScheme (S : SignatureScheme) (n : ℕ) :
    (S.toScheme n).ofSubtype.CorrectOn (·.length == n) := by
  intro keys hkeys msg hmsg sig hsig
  have hcorr := (Signature.Scheme.correct_iff_correctOn_ofSubtype (S.toScheme n)).mp
    (S.correct_toScheme n)
  exact hcorr keys hkeys msg (decide_eq_true (beq_iff_eq.mp hmsg)) sig hsig

/-- At each parameter `n`, the word-level EUF-CMA game is the typed EUF-CMA experiment of
`S.toScheme n` played by `adversary.toNBit n`. -/
theorem eufCmaGame_eq_eufCmaExperiment (S : SignatureScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame adversary n) =
      ProbComp.eval ((S.toScheme n).eufCmaExperiment (adversary.toNBit n)) := by
  symm
  simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, SignatureScheme.eufCmaGame,
    toScheme_keyGen, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind _) (funext fun ⟨pk, sk⟩ => ?_)
  dsimp only [Forger.toNBit, ProbOracleComp.runLogWith]
  simp only [ProbOracleComp.runState_bind, StateT.run_bind, ProbComp.eval_bind, PMF.bind_bind]
  let O := ProbOracleComp.logOracle (Signer.ofSign (S.toScheme n).sign sk)
  let stepQ : Unit × List Bool →
      ProbOracleComp (fun _ : {m : List Bool // m.length = n} => List Bool) (List Bool) :=
    fun req => if h : req.2.length = n then ProbOracleComp.query ⟨req.2, h⟩ else pure []
  let rep : List ({m : List Bool // m.length = n} × List Bool) → List (List Bool) :=
    fun log => (log.map (fun q => q.1.val)).reverse
  have hbody : (ProbComp.eval ((ProbOracleComp.runState
      (OracleComp.interpret (sumHandler (fun k => OracleComp.query (.inl k)) stepQ)
        (adversary n pk)) O).run [])).map (fun p => (p.1, rep p.2)) =
      ProbComp.eval ((OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) (S.signingOracle n sk))
        (adversary n pk)).run []) := by
    dsimp only [ProbOracleComp.runState]
    rw [OracleComp.interpret_interpret, show (fun q => OracleComp.interpret
        (sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) O)
        (sumHandler (fun k => OracleComp.query (.inl k)) stepQ q)) =
        sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun req => if h : req.2.length = n then O ⟨req.2, h⟩ else pure []) from
        funext fun
          | .inl _ => by simp [OracleComp.sumHandler]
          | .inr req => by
            by_cases h : req.2.length = n <;>
              simp [OracleComp.sumHandler, stepQ, ProbOracleComp.query, h],
      ProbOracleComp.eval_run_interpret, ProbOracleComp.eval_run_interpret]
    refine ProbOracleComp.run_interpret_map_state _ _ rep (fun req log => ?_) (adversary n pk) []
    by_cases h : req.2.length = n
    · simp [O, rep, dite_eq_left_of_eq_true (eq_true h), beq_iff_eq.mpr h,
        ProbOracleComp.logOracle, SignatureScheme.signingOracle,
        SignatureScheme.signingOracleOn, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      simp [rep, beq_eq_false_iff_ne.mpr h, SignatureScheme.signingOracle,
        SignatureScheme.signingOracleOn,
        show (pure [] : StateT _ ProbComp (List Bool)) log = pure ([], log) from rfl,
        ProbComp.eval_pure]
  rw [← hbody, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨msg, sig⟩, log⟩ => ?_)
  dsimp only [Function.comp_apply, rep]
  by_cases h : msg.length = n
  · simp only [dite_eq_left_of_eq_true (eq_true h), ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.pure_bind, toScheme_verify, beq_iff_eq.mpr h, Bool.true_and,
      freshMessage, List.contains_eq_mem, List.mem_reverse]
    have hmem : (⟨msg, h⟩ : {m : List Bool // m.length = n}) ∈ log.map Prod.fst ↔
        msg ∈ log.map (fun q => q.1.val) := by simp [Subtype.ext_iff]
    by_cases hmem' : msg ∈ log.map (fun q => q.1.val) <;>
      cases S.verify pk msg sig <;> simp [hmem, hmem']
  · simp only [dite_eq_right_of_eq_false (eq_false h), beq_eq_false_iff_ne.mpr h, Bool.false_and,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      ProbOracleComp.logOracle_run, Signer.ofSign_apply, toScheme_sign, StateT.run_bind,
      StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, toScheme_verify,
      freshMessage, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
      or_true, not_true_eq_false, decide_false, Bool.and_false, PMF.bind_const]

end SignatureScheme

namespace WordSignatureScheme

/-- The typed scheme of `S` at parameter `n`: the same algorithms at `n`, on all messages. -/
def toScheme (S : WordSignatureScheme) (n : ℕ) :
    Signature.Scheme (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨S.keyGen n, S.sign, S.verify⟩

@[simp] theorem toScheme_keyGen (S : WordSignatureScheme) (n : ℕ) :
    (S.toScheme n).keyGen = S.keyGen n := rfl

@[simp] theorem toScheme_sign (S : WordSignatureScheme) (n : ℕ) :
    (S.toScheme n).sign = S.sign := rfl

@[simp] theorem toScheme_verify (S : WordSignatureScheme) (n : ℕ) :
    (S.toScheme n).verify = S.verify := rfl

/-- At each parameter `n`, the unrestricted word-level EUF-CMA game is the typed EUF-CMA
experiment of `S.toScheme n` played by `adversary.toTyped n`. -/
theorem eufCmaGame_eq_eufCmaExperiment (S : WordSignatureScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (S.eufCmaGame adversary n) =
      ProbComp.eval ((S.toScheme n).eufCmaExperiment (adversary.toTyped n)) :=
  (Forger.eval_eufCmaExperiment_toTyped (S.toScheme n) adversary n).symm

end WordSignatureScheme

end Cslib.Crypto
