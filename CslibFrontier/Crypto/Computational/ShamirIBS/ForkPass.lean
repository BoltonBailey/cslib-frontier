/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.Scheme
public import CslibFrontier.Computability.Probabilistic.Oracle.ReplayParameter
public import CslibFrontier.Languages.Probabilistic.Forking
public import Cslib.Foundations.Data.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Native forking pass for RSA Shamir IBS

This module implements one strict-PPT pass of the adaptive EUF-ID-CMA forking reduction for RSA
Shamir identity-based signatures (`ShamirIBS`), together with its exact agreement with the typed
forking program `OracleComp.forkingAlgorithm`.

* **Oracle channels (`ShamirOracleOp`):** `hashId` (`H₁`), `hashMsg` (`H₂`), `extract`
  (identity key extraction), and `sign` (message signing).
* **Guarded saved-coin replay (`savedShamirReplay`):** truncates the forger's coins at the
  input-dependent clock while rejecting keys above `keyC * (n + 1) ^ keyD`.
* **Native pass (`shamirForkStep`, `shamirForkRun`, `shamirForkFinish`, `shamirForkPass`):**
  runs the replay against pre-sampled identity units `uSlots`, simulated signing
  randomness/challenges `(signNonces, signChals)`, `H₂` answer bank `answers`, challenge residue
  `y`, and guessed target slot `targetIdx`. Certified in `isPPTOn_shamirForkPass`
  via `IsOraclePPTOn.run_interpret_preprocess`.
* **Typed agreement (`shamirTypedProgram`, `eval_shamirForkPass`):** proves that when `answers`
  has length `savedCoinBudget c d keyC keyD n + 1`, the native pass computes the exact outcome of
  `OracleComp.forkingAlgorithm`.
-/

public section

namespace Cslib.Crypto.ShamirIBS

open Probability OracleComp Turing.MultiTapeTM
open _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Oracle operations and encodings -/

/-- The four oracle channels of the adaptive EUF-ID-CMA game for Shamir IBS. -/
inductive ShamirOracleOp : Type
  | hashId
  | hashMsg
  | extract
  | sign
  deriving DecidableEq

/-- Map `ShamirOracleOp` bijectively to `Bool × Bool` for compact binary encoding. -/
@[expose] def ShamirOracleOp.toBoolPair : ShamirOracleOp → Bool × Bool
  | .hashId => (false, false)
  | .hashMsg => (false, true)
  | .extract => (true, false)
  | .sign => (true, true)

private theorem ShamirOracleOp.toBoolPair_injective :
    Function.Injective ShamirOracleOp.toBoolPair := by
  intro a b h
  cases a <;> cases b <;> simp_all [ShamirOracleOp.toBoolPair]

instance : Finite ShamirOracleOp :=
  Finite.of_injective _ ShamirOracleOp.toBoolPair_injective

/-- Canonical binary encoding of `ShamirOracleOp`, mapping each channel through
`ShamirOracleOp.toBoolPair` to `encProd encBool encBool` (the first bit framed by `delimit`,
followed by the unframed second bit). -/
@[expose] def encShamirOracleOp : ShamirOracleOp ↪ List Bool :=
  ⟨fun op => encProd encBool encBool op.toBoolPair, fun a b h => by
    have h' := (encProd encBool encBool).injective h
    cases a <;> cases b <;> simp_all [ShamirOracleOp.toBoolPair]⟩

@[simp] theorem encShamirOracleOp_apply (op : ShamirOracleOp) :
    encShamirOracleOp op = encProd encBool encBool op.toBoolPair := rfl

/-- Encoding of a Shamir IBS forgery tuple `(id, msg, sig)` with `id` and `msg` framed and
`sig` unframed (`encProd encBits (encProd encBits encBits)`). -/
abbrev encShamirForgery : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Total word decoder returning `(id, msg, sig)`. -/
@[expose] def shamirForgeryDecoder : Decoder encShamirForgery :=
  Decoder.bits.pair (Decoder.bits.pair Decoder.bits)

theorem decode_encShamirForgery (x : List Bool × List Bool × List Bool) :
    shamirForgeryDecoder.decode (encShamirForgery x) = x :=
  shamirForgeryDecoder.decode_enc x

/-- The raw oracle calls of a Shamir IBS word forger. -/
abbrev RawShamirSpec : OracleSpec (ShamirOracleOp × List Bool) :=
  fun _ => List Bool

/-- Guard the public key length, truncate the saved coin tape, and decode `(id, msg, sig)` with
external channels passed explicitly. -/
@[expose] def savedShamirReplay {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (query : ShamirOracleOp → List Bool → OracleComp spec (List Bool))
    (c d keyC keyD : ℕ) :
    ℕ × List Bool × List Bool → OracleComp spec (List Bool × List Bool × List Bool)
  | (n, pk, tape) =>
    if pk.length ≤ keyC * (n + 1) ^ keyD then
      shamirForgeryDecoder.decode <$>
        machine.runCoins query
          (tape.take (c * ((encProd encUnary encBits (n, pk)).length + 1) ^ d))
          (encProd encUnary encBits (n, pk))
    else pure ([], [], [])

@[fun_prop] theorem isOraclePPTOn_savedShamirReplay {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) :
    IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) encShamirForgery
      (savedShamirReplay machine (fun op word => ProbOracleComp.query (op, word))
        c d keyC keyD) := by
  have _ := machine.isOraclePPTOn_runCoins
  have _ := shamirForgeryDecoder.computableInPolyTime
  have _ := @ComputableInPolyTime.bitsTakeWithInput
  realize_ppt [savedShamirReplay]

theorem savedShamirReplay_eq_interpret {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (query : ShamirOracleOp → List Bool → OracleComp spec (List Bool))
    (c d keyC keyD : ℕ) (input : ℕ × List Bool × List Bool) :
    savedShamirReplay machine query c d keyC keyD input =
      interpret (fun request => query request.1 request.2)
        (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
          (op, word)) c d keyC keyD input) := by
  rcases input with ⟨n, pk, tape⟩
  simp only [savedShamirReplay]
  split_ifs <;> simp [interpret_map, interpret_runCoins]

theorem interpret_sumHandler_savedShamirReplay {k : ℕ} {Control : Type}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (left : (n : ℕ) → m (Fin (n + 1)))
    (right : (q : ShamirOracleOp × List Bool) → m (List Bool))
    (c d keyC keyD : ℕ) (input : ℕ × List Bool × List Bool) :
    interpret (sumHandler left right)
      (savedShamirReplay machine (fun op word => ProbOracleComp.query (op, word))
        c d keyC keyD input) =
      interpret right
        (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
          (op, word)) c d keyC keyD input) := by
  rw [savedShamirReplay_eq_interpret, interpret_interpret]
  congr 1 with q
  exact ProbOracleComp.interpret_query left right (q.1, q.2)

theorem isQueryBounded_savedShamirReplay {k : ℕ} {Control Query : Type} {spec : OracleSpec Query}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (query : ShamirOracleOp → List Bool → OracleComp spec (List Bool))
    (hquery : ∀ op word, IsQueryBounded (query op word) 1) (c d keyC keyD n : ℕ)
    (pk coins : List Bool) :
    IsQueryBounded (savedShamirReplay machine query c d keyC keyD (n, pk, coins))
      (savedCoinBudget c d keyC keyD n) := by
  dsimp only [savedShamirReplay]
  split_ifs with hpk
  · refine (isCostBounded_map_iff _ _ _).mpr
      ((machine.isCostBounded_runCoins query 1 hquery _ _).mono ?_)
    simpa only [List.length_take, Nat.mul_one] using
      (Nat.min_le_left _ _).trans (clock_le_savedCoinBudget c d keyC keyD n hpk)
  · exact .pure _ _

/-! ### Pass state, banks, step, and final check -/

/-- Entry in the `H₁` table binding identity `id` to call slot `slot` and residue `idVal`. -/
structure ShamirH1Entry where
  /-- Identity bitstring queried to `H₁`. -/
  id : List Bool
  /-- Assigned pre-sampled identity slot index. -/
  slot : ℕ
  /-- Derived `H₁` group residue modulo `N`. -/
  idVal : ℕ

/-- Encoding of a `ShamirH1Entry` (`slot` in unary so lookup and cloning stay linear). -/
enc_structure encShamirH1Entry : ShamirH1Entry where
  id : encBits, slot : encUnary, idVal : encNat

/-- Entry in the `H₂` table matching `SchnorrForkEntry`. -/
structure ShamirForkEntry where
  /-- Encoded `H₂` point `(id, t, msg)`. -/
  point : List Bool
  /-- Assigned `H₂` challenge bitstring. -/
  challenge : List Bool
  /-- `0` when programmed by `sign`, `i + 1` for the reduction's own `H₂` query `i`. -/
  tag : ℕ

/-- Encoding of a `ShamirForkEntry`. -/
enc_structure encShamirForkEntry : ShamirForkEntry where
  point : encBits, challenge : encBits, tag : encUnary

/-- Presampled inputs and banks for one pass of the Shamir IBS reduction. -/
structure ShamirForkBanks where
  /-- Target RSA challenge residue `y = x ^ e % N`. -/
  y : ℕ
  /-- Guessed identity slot index for embedding `y`. -/
  targetIdx : ℕ
  /-- Pre-sampled unit exponents `u_i` for identity slots. -/
  uSlots : List ℕ
  /-- Pre-sampled signing nonces modulo `N`. -/
  signNonces : List ℕ
  /-- Pre-sampled simulated challenge bitstrings for signing queries. -/
  signChals : List (List Bool)
  /-- Forking-lemma `H₂` answer bank. -/
  answers : List (List Bool)

/-- Encoding of `ShamirForkBanks`. -/
enc_structure encShamirForkBanks : ShamirForkBanks where
  y : encNat, targetIdx : encUnary, uSlots : (encList encNat),
  signNonces : (encList encNat), signChals : (encList encBits), answers : (encList encBits)

/-- Mutable state of one pass of the Shamir IBS reduction. -/
structure ShamirForkState where
  /-- Association list caching `H₁` identity mappings. -/
  h1Table : List ShamirH1Entry
  /-- Association list caching `H₂` point mappings and fork tags. -/
  h2Table : List ShamirForkEntry
  /-- Identities queried to the `extract` oracle. -/
  extractLog : List (List Bool)
  /-- Identity-message pairs queried to the `sign` oracle. -/
  signLog : List (List Bool × List Bool)
  /-- True once `extract` is called on the guessed `targetIdx`. -/
  aborted : Bool
  /-- Count of distinct adversary-side `H₂` queries served from `answers`. -/
  count : ℕ
  /-- Total number of oracle calls executed so far. -/
  used : ℕ

/-- Encoding of `ShamirForkState`. -/
enc_structure encShamirForkState : ShamirForkState where
  h1Table : (encList encShamirH1Entry), h2Table : (encList encShamirForkEntry),
  extractLog : (encList encBits), signLog : (encList (encProd encBits encBits)),
  aborted : encBool, count : encUnary, used : encUnary

/-- Full input of one native pass. -/
structure ShamirForkPassInput where
  /-- Security parameter `n`. -/
  secParam : ℕ
  /-- Target RSA public key `(N, e)`. -/
  publicKey : RSAPublicKey
  /-- Saved random coin tape for replay. -/
  tape : List Bool
  /-- Pre-sampled oracle banks and challenge data. -/
  banks : ShamirForkBanks

/-- Encoding of `ShamirForkPassInput`. -/
enc_structure encShamirForkPassInput : ShamirForkPassInput where
  secParam : encUnary, publicKey : encRSAPublicKey, tape : encBits, banks : encShamirForkBanks

/-- Output of one native pass. -/
structure ShamirForkResult where
  /-- Forking-lemma `H₂` query tag (`0` for abort/invalid, `i + 1` for query `i`). -/
  forkTag : ℕ
  /-- Identity slot index of the forged identity. -/
  slot : ℕ
  /-- Challenge bitstring at the forgery point. -/
  challenge : List Bool
  /-- Forged identity bitstring. -/
  id : List Bool
  /-- Forged message bitstring. -/
  msg : List Bool
  /-- Encoded forged signature word `(t, s)`. -/
  sig : List Bool

/-- Encoding of `ShamirForkResult`. -/
enc_structure encShamirForkResult : ShamirForkResult where
  forkTag : encUnary, slot : encUnary, challenge : encBits,
  id : encBits, msg : encBits, sig : encBits

/-- Look up `id` in `st.h1Table` or register it at slot `st.used` when `uSlots` suffices. -/
@[expose] def shamirEnsureId (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) : ℕ × ℕ × ShamirForkState :=
  (st.h1Table.find? (fun entry => entry.id == id)).elim
    (if st.used < banks.uSlots.length then
      let slot := st.used
      let u := banks.uSlots.getD slot 1
      let uPow := powMod pk.N u pk.e
      let idVal := if pk.N = 0 then 0 else
        if slot == banks.targetIdx then (banks.y * uPow) % pk.N else uPow % pk.N
      (slot, idVal, ShamirForkState.mk (⟨id, slot, idVal⟩ :: st.h1Table)
        st.h2Table st.extractLog st.signLog st.aborted st.count st.used)
    else
      (0, if pk.N = 0 then 0 else 1 % pk.N, st))
    fun entry => (entry.slot, if pk.N = 0 then 0 else entry.idVal % pk.N, st)

/-- Handle a `hashId` call in the native pass. -/
@[expose] def shamirStepHashId (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) : List Bool × ShamirForkState :=
  let (_, idVal, st₁) := shamirEnsureId pk banks st word
  (encNat idVal, ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog st₁.signLog
    st₁.aborted st₁.count (st₁.used + 1))

/-- Handle a `hashMsg` call in the native pass. -/
@[expose] def shamirStepHashMsg (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) : List Bool × ShamirForkState :=
  let (_, _, st₁) := shamirEnsureId pk banks st (idOfHashPoint word)
  (st₁.h2Table.find? (fun entry => entry.point == word)).elim
    (if st₁.count < banks.answers.length then
      let ch := banks.answers.getD st₁.count []
      (ch, ShamirForkState.mk st₁.h1Table (⟨word, ch, st₁.count + 1⟩ :: st₁.h2Table)
        st₁.extractLog st₁.signLog st₁.aborted (st₁.count + 1) (st₁.used + 1))
    else
      ([], ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog st₁.signLog
        st₁.aborted st₁.count (st₁.used + 1)))
    fun entry => (entry.challenge, ShamirForkState.mk st₁.h1Table st₁.h2Table st₁.extractLog
      st₁.signLog st₁.aborted st₁.count (st₁.used + 1))

/-- Handle an `extract` call in the native pass, aborting if `slot == banks.targetIdx`. -/
@[expose] def shamirStepExtract (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) : List Bool × ShamirForkState :=
  let (slot, _, st₁) := shamirEnsureId pk banks st word
  if slot == banks.targetIdx then
    ([], ShamirForkState.mk st₁.h1Table st₁.h2Table (word :: st₁.extractLog) st₁.signLog
      true st₁.count (st₁.used + 1))
  else
    let sk := if pk.N = 0 then 0 else (banks.uSlots.getD slot 1) % pk.N
    (encNat sk, ShamirForkState.mk st₁.h1Table st₁.h2Table (word :: st₁.extractLog) st₁.signLog
      st₁.aborted st₁.count (st₁.used + 1))

/-- Handle a `sign` call in the native pass without a secret key for the target slot. -/
@[expose] def shamirStepSign (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) : List Bool × ShamirForkState :=
  let im := (Decoder.bits.pair Decoder.bits).decode word
  let (_, idVal, st₁) := shamirEnsureId pk banks st im.1
  let r := if pk.N = 0 then 0 else (banks.signNonces.getD st₁.used 1) % pk.N
  let chBits := banks.signChals.getD st₁.used []
  let sig := if pk.N = 0 then encodeSig (0, 0) else
    simSignCoreWord pk.N pk.e idVal r (challengeVal chBits)
  let t := (decodeSig sig).1
  let pt := hashPoint im.1 t im.2
  (sig, ShamirForkState.mk st₁.h1Table (⟨pt, chBits, 0⟩ :: st₁.h2Table) st₁.extractLog
    (im :: st₁.signLog) st₁.aborted st₁.count (st₁.used + 1))

/-- Execute one oracle call of the native pass. -/
@[expose] def shamirForkStep (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (request : ShamirOracleOp × List Bool) (st : ShamirForkState) :
    List Bool × ShamirForkState :=
  if request.1 = .hashId then shamirStepHashId pk banks request.2 st
  else if request.1 = .hashMsg then shamirStepHashMsg pk banks request.2 st
  else if request.1 = .extract then shamirStepExtract pk banks request.2 st
  else shamirStepSign pk banks request.2 st

/-- Run the guarded replay of a forger against `shamirForkStep`. -/
@[expose] noncomputable def shamirForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (input : ShamirForkPassInput) :
    ProbComp ((List Bool × List Bool × List Bool) × ShamirForkState) :=
  (interpret
    (sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (fun request st => pure (shamirForkStep input.publicKey input.banks request st)))
    (savedShamirReplay machine (fun op word => ProbOracleComp.query (op, word))
      c d keyC keyD
      (input.secParam, encRSAPublicKey input.publicKey, input.tape))).run
    ⟨[], [], [], [], false, 0, 0⟩

/-- Final check of one native pass. -/
@[expose] def shamirForkFinish (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (out : (List Bool × List Bool × List Bool) × ShamirForkState) : ShamirForkResult :=
  let ((id, msg, sig), st) := out
  let (slot, idVal, st₁) := shamirEnsureId pk banks st id
  let t := (decodeSig sig).1
  let pt := hashPoint id t msg
  let (chBits, tag, queries) :=
    (st₁.h2Table.find? (fun entry => entry.point == pt)).elim
      (banks.answers.getD st₁.count [], st₁.count + 1, st₁.count + 1)
      fun entry => (entry.challenge, entry.tag, st₁.count)
  let won := (!st₁.aborted) &&
    verifyWord pk idVal (challengeVal chBits) sig &&
    (!st₁.extractLog.contains id) &&
    (!st₁.signLog.contains (id, msg))
  let valid := won && (0 < tag) && (tag ≤ banks.answers.length) && (tag ≤ queries)
  ⟨if valid then tag else 0, slot, chBits, id, msg, sig⟩

/-- Complete native pass of the Shamir IBS forking reduction. -/
@[expose] noncomputable def shamirForkPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD : ℕ) (input : ShamirForkPassInput) : ProbComp ShamirForkResult :=
  shamirForkFinish input.publicKey input.banks <$>
    shamirForkRun machine c d keyC keyD input

/-! ### Polynomial-time certificates for `shamirForkStep`, `shamirForkFinish`, and `shamirForkPass`
-/

@[fun_prop]
private theorem poly_shamirEnsureId {α : Type} {enc : α ↪ List Bool}
    {pk : α → RSAPublicKey} {banks : α → ShamirForkBanks}
    {st : α → ShamirForkState} {idWord : α → List Bool}
    (hpk : ComputableInPolyTime pk enc encRSAPublicKey)
    (hb : ComputableInPolyTime banks enc encShamirForkBanks)
    (hst : ComputableInPolyTime st enc encShamirForkState)
    (hid : ComputableInPolyTime idWord enc encBits) :
    ComputableInPolyTime (fun a => shamirEnsureId (pk a) (banks a) (st a) (idWord a))
      enc (encProd encUnary (encProd encNat encShamirForkState)) := by
  have _ := @computableInPolyTime_powMod
  realize_ppt [shamirEnsureId]

theorem computableInPolyTime_shamirForkStep :
    ComputableInPolyTime
      (fun x : RSAPublicKey × ShamirForkBanks × (ShamirOracleOp × List Bool) × ShamirForkState =>
        shamirForkStep x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encProd encRSAPublicKey (encProd encShamirForkBanks
        (encProd (encProd encShamirOracleOp encBits) encShamirForkState)))
      (encProd encBits encShamirForkState) := by
  have _ := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  realize_ppt [shamirForkStep, shamirStepHashId, shamirStepHashMsg, shamirStepExtract,
    shamirStepSign]

private theorem idVal_encLength_le (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) :
    (encNat (shamirEnsureId pk banks st id).2.1).length ≤ (encNat pk.N).length := by
  unfold shamirEnsureId
  by_cases h0 : pk.N = 0
  · cases st.h1Table.find? _ <;> dsimp only <;> split_ifs <;> simp [h0]
  · have hpos := Nat.pos_of_ne_zero h0
    cases st.h1Table.find? _ <;> dsimp only <;> simp only [h0, ↓reduceIte]
    · split_ifs <;> exact length_encNat_mono (Nat.mod_lt _ hpos).le
    · exact length_encNat_mono (Nat.mod_lt _ hpos).le

private theorem length_getD_le_of_encList {l : List (List Bool)} {bound : ℕ}
    (hl : (encList encBits l).length ≤ bound) (idx : ℕ) :
    (l.getD idx []).length ≤ bound := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : l[idx]? with
  | none => simp
  | some ch =>
    simpa only [encBits_apply, Option.getD_some] using
      (length_le_encList_of_mem encBits (List.mem_of_getElem? hg)).trans hl

private theorem shamirForkInvariant_step (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (request : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hinv : ∀ entry ∈ st.h2Table, entry.challenge.length ≤ (encShamirForkBanks banks).length) :
    ∀ entry ∈ (shamirForkStep pk banks request st).2.h2Table,
      entry.challenge.length ≤ (encShamirForkBanks banks).length := by
  have hbank_ans : (encList encBits banks.answers).length ≤ (encShamirForkBanks banks).length := by
    enc_len [encShamirForkBanks_apply]
  have hbank_ch : (encList encBits banks.signChals).length ≤ (encShamirForkBanks banks).length := by
    enc_len [encShamirForkBanks_apply]
  have hens_tab (id : List Bool) :
      (shamirEnsureId pk banks st id).2.2.h2Table = st.h2Table := by
    unfold shamirEnsureId
    cases st.h1Table.find? _ with
    | some _ => rfl
    | none => split_ifs <;> rfl
  rcases request with ⟨op, word⟩
  cases op <;> simp only [shamirForkStep, reduceCtorEq, ↓reduceIte]
  · simp only [shamirStepHashId, hens_tab]; exact hinv
  · simp only [shamirStepHashMsg]
    cases (shamirEnsureId pk banks st (idOfHashPoint word)).2.2.h2Table.find? _ with
    | some _ => simp only [Option.elim_some, hens_tab]; exact hinv
    | none =>
      simp only [Option.elim_none]
      split_ifs
      · rintro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact length_getD_le_of_encList hbank_ans _
        · exact hinv e (hens_tab _ ▸ he)
      · rw [hens_tab]; exact hinv
  · simp only [shamirStepExtract]
    split_ifs <;> exact fun e he => hinv e (hens_tab _ ▸ he)
  · simp only [shamirStepSign]
    rintro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact length_getD_le_of_encList hbank_ch _
    · exact hinv e (hens_tab _ ▸ he)

private theorem polyBounded_stepAux :
    ∃ c₀ d₀ : ℕ, ∀ w : List Bool,
      (idOfHashPoint w).length ≤ c₀ * (w.length + 1) ^ d₀ ∧
      (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode w)).length ≤
        c₀ * (w.length + 1) ^ d₀ := by
  obtain ⟨c₁, d₁, hc₁⟩ := computableInPolyTime_idOfHashPoint.polyBounded_length.exists_le
  obtain ⟨c₂, d₂, hc₂⟩ :=
    (Decoder.bits.pair Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  refine ⟨c₁ + c₂, max d₁ d₂, fun w => ?_⟩
  have hb₁ := (hc₁ w).trans (Nat.mul_le_mul_left c₁
    (Nat.pow_le_pow_right (Nat.succ_pos w.length) (le_max_left d₁ d₂)))
  have hb₂ := (hc₂ w).trans (Nat.mul_le_mul_left c₂
    (Nat.pow_le_pow_right (Nat.succ_pos w.length) (le_max_right d₁ d₂)))
  simp only [encBits_apply] at hb₁ hb₂ ⊢
  exact ⟨hb₁.trans (Nat.mul_le_mul_right _ (Nat.le_add_right c₁ c₂)),
    hb₂.trans (Nat.mul_le_mul_right _ (Nat.le_add_left c₂ c₁))⟩

private theorem encShamirForkState_length_add (st st' : ShamirForkState)
    {d1 d2 d3 d4 dc du : ℕ}
    (h1 : (encList encShamirH1Entry st'.h1Table).length ≤
      (encList encShamirH1Entry st.h1Table).length + d1)
    (h2 : (encList encShamirForkEntry st'.h2Table).length ≤
      (encList encShamirForkEntry st.h2Table).length + d2)
    (h3 : (encList encBits st'.extractLog).length ≤ (encList encBits st.extractLog).length + d3)
    (h4 : (encList (encProd encBits encBits) st'.signLog).length ≤
      (encList (encProd encBits encBits) st.signLog).length + d4)
    (hc : st'.count ≤ st.count + dc) (hu : st'.used ≤ st.used + du) :
    (encShamirForkState st').length ≤
      (encShamirForkState st).length + 2 * d1 + 2 * d2 + 2 * d3 + 2 * d4 + 2 * dc + du := by
  enc_len [encShamirForkState_apply]

private theorem shamirEnsureId_growth (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) (stepCap : ℕ) (hstep_pos : 1 ≤ stepCap)
    (hNcap : (encNat pk.N).length ≤ stepCap) (huSlots_cap : banks.uSlots.length ≤ stepCap)
    (hid : id.length ≤ stepCap) :
    (encList encShamirH1Entry (shamirEnsureId pk banks st id).2.2.h1Table).length ≤
      (encList encShamirH1Entry st.h1Table).length + 15 * stepCap ∧
    (shamirEnsureId pk banks st id).2.2.h2Table = st.h2Table ∧
    (shamirEnsureId pk banks st id).2.2.extractLog = st.extractLog ∧
    (shamirEnsureId pk banks st id).2.2.signLog = st.signLog ∧
    (shamirEnsureId pk banks st id).2.2.count = st.count ∧
    (shamirEnsureId pk banks st id).2.2.used = st.used := by
  unfold shamirEnsureId
  cases h : st.h1Table.find? _ with
  | some _ => exact ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [Option.elim_none]
    by_cases hlt : st.used < banks.uSlots.length
    · simp only [hlt, ↓reduceIte]
      have hnat : (encNat (if pk.N = 0 then 0 else
          if st.used == banks.targetIdx then
            (banks.y * powMod pk.N (banks.uSlots.getD st.used 1) pk.e) % pk.N
          else powMod pk.N (banks.uSlots.getD st.used 1) pk.e % pk.N)).length ≤ stepCap := by
        by_cases h0 : pk.N = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte]
          refine (length_encNat_mono ?_).trans hNcap
          split_ifs <;> exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le
      have hslot_le : st.used ≤ stepCap := hlt.le.trans huSlots_cap
      refine ⟨?_, trivial, trivial, trivial, trivial, trivial⟩
      enc_len [encShamirH1Entry_apply]
    · simp only [hlt, ↓reduceIte]
      exact ⟨by simp, trivial, trivial, trivial, trivial, trivial⟩

private theorem shamirEnsureId_count (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (st : ShamirForkState) (id : List Bool) :
    (shamirEnsureId pk banks st id).2.2.count = st.count := by
  unfold shamirEnsureId
  cases st.h1Table.find? _ with
  | some _ => rfl
  | none =>
    dsimp only
    split_ifs <;> rfl

private theorem encShamirForkState_length_add_ensureId (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (st st' : ShamirForkState) (id : List Bool)
    {stepCap d2 d3 d4 dc du : ℕ} (hstep_pos : 1 ≤ stepCap)
    (hNcap : (encNat pk.N).length ≤ stepCap) (huSlots_cap : banks.uSlots.length ≤ stepCap)
    (hid : id.length ≤ stepCap)
    (h2 : (encList encShamirForkEntry st'.h2Table).length ≤
      (encList encShamirForkEntry (shamirEnsureId pk banks st id).2.2.h2Table).length + d2)
    (h3 : (encList encBits st'.extractLog).length ≤
      (encList encBits (shamirEnsureId pk banks st id).2.2.extractLog).length + d3)
    (h4 : (encList (encProd encBits encBits) st'.signLog).length ≤
      (encList (encProd encBits encBits) (shamirEnsureId pk banks st id).2.2.signLog).length + d4)
    (hc : st'.count ≤ (shamirEnsureId pk banks st id).2.2.count + dc)
    (hu : st'.used ≤ (shamirEnsureId pk banks st id).2.2.used + du)
    (hsum : 30 * stepCap + 2 * d2 + 2 * d3 + 2 * d4 + 2 * dc + du ≤ 200 * stepCap)
    (hh1 : st'.h1Table = (shamirEnsureId pk banks st id).2.2.h1Table := by rfl) :
    (encShamirForkState st').length ≤ (encShamirForkState st).length + 200 * stepCap := by
  obtain ⟨h1, hh2, hh3, hh4, hcnt, hused⟩ :=
    shamirEnsureId_growth pk banks st id stepCap hstep_pos hNcap huSlots_cap hid
  have h := encShamirForkState_length_add st st' (hh1 ▸ h1) (hh2 ▸ h2) (hh3 ▸ h3) (hh4 ▸ h4)
    (hcnt ▸ hc) (hused ▸ hu)
  omega

private theorem shamirStepHashMsg_bounds (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) (stepCap : ℕ) (hstep_pos : 1 ≤ stepCap)
    (hinv : ∀ entry ∈ st.h2Table, entry.challenge.length ≤ (encShamirForkBanks banks).length)
    (hbLen : (encShamirForkBanks banks).length ≤ stepCap)
    (hNcap : (encNat pk.N).length ≤ stepCap) (huSlots_cap : banks.uSlots.length ≤ stepCap)
    (hbans_cap : (encList encBits banks.answers).length ≤ stepCap)
    (hdec1 : (idOfHashPoint word).length ≤ stepCap) (hreq : word.length ≤ stepCap) :
    (shamirStepHashMsg pk banks word st).1.length ≤ 40 * stepCap ∧
    (encShamirForkState (shamirStepHashMsg pk banks word st).2).length ≤
      (encShamirForkState st).length + 200 * stepCap := by
  simp only [shamirStepHashMsg]
  have hg := shamirEnsureId_growth pk banks st (idOfHashPoint word) stepCap hstep_pos hNcap
    huSlots_cap hdec1
  set st₁ := (shamirEnsureId pk banks st (idOfHashPoint word)).2.2
  cases hfind : st₁.h2Table.find? (fun entry => entry.point == word) with
  | some entry =>
    have hmem := (hinv entry (hg.2.1 ▸ List.mem_of_find?_eq_some hfind)).trans hbLen
    simp only [Option.elim_some]
    refine ⟨hmem.trans (by omega), ?_⟩
    exact encShamirForkState_length_add_ensureId pk banks st _ (idOfHashPoint word)
      hstep_pos hNcap huSlots_cap hdec1 (d2 := 0) (d3 := 0) (d4 := 0) (dc := 0) (du := 1)
      le_rfl le_rfl le_rfl le_rfl le_rfl (by omega)
  | none =>
    simp only [Option.elim_none]
    by_cases hcnt : st₁.count < banks.answers.length
    · simp only [hcnt, ↓reduceIte]
      have hch_len := length_getD_le_of_encList hbans_cap st₁.count
      have hcnt_len : st₁.count ≤ stepCap :=
        (hcnt.le.trans (length_le_length_encList encBits banks.answers)).trans hbans_cap
      have h2add : (encList encShamirForkEntry (⟨word, banks.answers.getD st₁.count [],
          st₁.count + 1⟩ :: st₁.h2Table)).length ≤
          (encList encShamirForkEntry st₁.h2Table).length + 20 * stepCap := by
        enc_len [encShamirForkEntry_apply]
      refine ⟨hch_len.trans (by omega), ?_⟩
      exact encShamirForkState_length_add_ensureId pk banks st _ (idOfHashPoint word)
        hstep_pos hNcap huSlots_cap hdec1 (d2 := 20 * stepCap) (d3 := 0) (d4 := 0) (dc := 1)
        (du := 1) h2add le_rfl le_rfl le_rfl le_rfl (by omega)
    · simp only [hcnt, ↓reduceIte]
      refine ⟨by simp, ?_⟩
      exact encShamirForkState_length_add_ensureId pk banks st _ (idOfHashPoint word)
        hstep_pos hNcap huSlots_cap hdec1 (d2 := 0) (d3 := 0) (d4 := 0) (dc := 0) (du := 1)
        le_rfl le_rfl le_rfl le_rfl le_rfl (by omega)

private theorem shamirStepExtract_bounds (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) (stepCap : ℕ) (hstep_pos : 1 ≤ stepCap)
    (hNcap : (encNat pk.N).length ≤ stepCap) (huSlots_cap : banks.uSlots.length ≤ stepCap)
    (hreq : word.length ≤ stepCap) :
    (shamirStepExtract pk banks word st).1.length ≤ 40 * stepCap ∧
    (encShamirForkState (shamirStepExtract pk banks word st).2).length ≤
      (encShamirForkState st).length + 200 * stepCap := by
  simp only [shamirStepExtract]
  set st₁ := (shamirEnsureId pk banks st word).2.2
  have hexAdd : (encList encBits (word :: st₁.extractLog)).length ≤
      (encList encBits st₁.extractLog).length + 3 * stepCap := by
    enc_len
  by_cases hslot : (shamirEnsureId pk banks st word).1 == banks.targetIdx
  · simp only [hslot, ↓reduceIte]
    refine ⟨by simp, ?_⟩
    exact encShamirForkState_length_add_ensureId pk banks st _ word hstep_pos hNcap
      huSlots_cap hreq (d2 := 0) (d3 := 3 * stepCap) (d4 := 0) (dc := 0) (du := 1)
      le_rfl hexAdd le_rfl le_rfl le_rfl (by omega)
  · simp only [hslot, Bool.false_eq_true, ↓reduceIte]
    have hsk_cap : (encNat (if pk.N = 0 then 0 else
        (banks.uSlots.getD (shamirEnsureId pk banks st word).1 1) % pk.N)).length ≤
        stepCap := by
      by_cases h0 : pk.N = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        exact (length_encNat_mono (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le).trans hNcap
    refine ⟨hsk_cap.trans (by omega), ?_⟩
    exact encShamirForkState_length_add_ensureId pk banks st _ word hstep_pos hNcap
      huSlots_cap hreq (d2 := 0) (d3 := 3 * stepCap) (d4 := 0) (dc := 0) (du := 1)
      le_rfl hexAdd le_rfl le_rfl le_rfl (by omega)

private theorem shamirStepSign_bounds (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (word : List Bool) (st : ShamirForkState) (stepCap : ℕ)
    (hstep_pos : 1 ≤ stepCap)
    (hNcap : (encNat pk.N).length ≤ stepCap) (huSlots_cap : banks.uSlots.length ≤ stepCap)
    (hbch_cap : (encList encBits banks.signChals).length ≤ stepCap)
    (hdec2 : (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode word)).length ≤
      stepCap) :
    (shamirStepSign pk banks word st).1.length ≤ 40 * stepCap ∧
    (encShamirForkState (shamirStepSign pk banks word st).2).length ≤
      (encShamirForkState st).length + 200 * stepCap := by
  simp only [shamirStepSign]
  set im := (Decoder.bits.pair Decoder.bits).decode word
  have him1_len : im.1.length ≤ stepCap := by enc_len at hdec2 ⊢
  have him2_len : im.2.length ≤ stepCap := by enc_len at hdec2 ⊢
  set st₁ := (shamirEnsureId pk banks st im.1).2.2
  set sig := if pk.N = 0 then encodeSig (0, 0) else
    simSignCoreWord pk.N pk.e (shamirEnsureId pk banks st im.1).2.1
      (if pk.N = 0 then 0 else banks.signNonces.getD st₁.used 1 % pk.N)
      (challengeVal (banks.signChals.getD st₁.used []))
  have ⟨ht_len, hs_len, hsig_eq⟩ : (decodeSig sig).1 ≤ pk.N ∧ (decodeSig sig).2 ≤ pk.N ∧
      sig = encodeSig ((decodeSig sig).1, (decodeSig sig).2) := by
    by_cases h0 : pk.N = 0
    · simp [sig, h0, decodeSig_encodeSig]
    · have hpos := Nat.pos_of_ne_zero h0
      simp only [sig, h0, ↓reduceIte, simSignCoreWord, decodeSig_encodeSig]
      exact ⟨(simCommitWord_lt hpos _ _ _ _).le, (simRespondWord_lt hpos _ _ _ _).le, trivial⟩
  have hb1 := (length_encNat_mono ht_len).trans hNcap
  have hb2 := (length_encNat_mono hs_len).trans hNcap
  have hsig_len : sig.length ≤ 4 * stepCap + 8 := by
    rw [hsig_eq]
    enc_len [encodeSig] at hb1 hb2 ⊢
  have hpt_len : (hashPoint im.1 (decodeSig sig).1 im.2).length ≤ 6 * stepCap + 8 := by
    enc_len [hashPoint] at him1_len him2_len hb1 ⊢
  have hch_len := length_getD_le_of_encList hbch_cap st₁.used
  have h2add : (encList encShamirForkEntry
      (⟨hashPoint im.1 (decodeSig sig).1 im.2, banks.signChals.getD st₁.used [], 0⟩ ::
        st₁.h2Table)).length ≤
      (encList encShamirForkEntry st₁.h2Table).length + 65 * stepCap := by
    enc_len [encShamirForkEntry_apply]
  have hsgAdd : (encList (encProd encBits encBits) (im :: st₁.signLog)).length ≤
      (encList (encProd encBits encBits) st₁.signLog).length + 3 * stepCap := by
    enc_len at hdec2 ⊢
  refine ⟨hsig_len.trans (by omega), ?_⟩
  exact encShamirForkState_length_add_ensureId pk banks st _ im.1 hstep_pos hNcap huSlots_cap
    him1_len (d2 := 65 * stepCap) (d3 := 0) (d4 := 3 * stepCap) (dc := 0) (du := 1)
    h2add le_rfl hsgAdd le_rfl le_rfl (by omega)

private theorem shamirForkStep_bounds (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (request : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hinv : ∀ entry ∈ st.h2Table, entry.challenge.length ≤ (encShamirForkBanks banks).length)
    (c₀ d₀ : ℕ)
    (hdec : (idOfHashPoint request.2).length ≤ c₀ * (request.2.length + 1) ^ d₀ ∧
      (encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode request.2)).length ≤
        c₀ * (request.2.length + 1) ^ d₀) :
    (shamirForkStep pk banks request st).1.length ≤
      40 * ((encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length +
        c₀ * (request.2.length + 1) ^ d₀ + request.2.length + 1) ∧
    (encShamirForkState (shamirForkStep pk banks request st).2).length ≤
      (encShamirForkState st).length +
        200 * ((encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length +
          c₀ * (request.2.length + 1) ^ d₀ + request.2.length + 1) := by
  set stepCap := (encProd encRSAPublicKey encShamirForkBanks (pk, banks)).length +
    c₀ * (request.2.length + 1) ^ d₀ + request.2.length + 1
  have hbLen : (encShamirForkBanks banks).length ≤ stepCap := by enc_len [stepCap]
  have hNcap : (encNat pk.N).length ≤ stepCap := by enc_len [stepCap, encRSAPublicKey_apply]
  have huSlots : (encList encNat banks.uSlots).length ≤ stepCap := by
    enc_len [stepCap, encShamirForkBanks_apply]
  have hbans : (encList encBits banks.answers).length ≤ stepCap := by
    enc_len [stepCap, encShamirForkBanks_apply]
  have hbch : (encList encBits banks.signChals).length ≤ stepCap := by
    enc_len [stepCap, encShamirForkBanks_apply]
  have huSlots_cap : banks.uSlots.length ≤ stepCap :=
    (length_le_length_encList encNat banks.uSlots).trans huSlots
  cases h1 : request.1 <;> simp only [shamirForkStep, h1, reduceCtorEq, ↓reduceIte]
  · simp only [shamirStepHashId]
    have hlen := (idVal_encLength_le pk banks st request.2).trans hNcap
    refine ⟨hlen.trans (by omega), ?_⟩
    exact encShamirForkState_length_add_ensureId pk banks st _ request.2 (by omega) hNcap
      huSlots_cap (by omega) (d2 := 0) (d3 := 0) (d4 := 0) (dc := 0) (du := 1)
      le_rfl le_rfl le_rfl le_rfl le_rfl (by omega)
  · exact shamirStepHashMsg_bounds pk banks request.2 st stepCap (by omega) hinv hbLen hNcap
      huSlots_cap hbans (hdec.1.trans (by omega)) (by omega)
  · exact shamirStepExtract_bounds pk banks request.2 st stepCap (by omega) hNcap huSlots_cap
      (by omega)
  · exact shamirStepSign_bounds pk banks request.2 st stepCap (by omega) hNcap huSlots_cap
      hbch (hdec.2.trans (by omega))

theorem isPPTOn_shamirForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp) (c d keyC keyD : ℕ) :
    IsPPTOn encShamirForkPassInput
      (encProd encShamirForgery encShamirForkState)
      (shamirForkRun machine c d keyC keyD) := by
  obtain ⟨c₀, d₀, hdec⟩ := polyBounded_stepAux
  have hhandler : IsPPTOn
      (encProd encShamirForkPassInput
        (encProd (encProd encShamirOracleOp encBits) encShamirForkState))
      (encProd encBits encShamirForkState)
      (fun (caller, request, st) =>
        pure (shamirForkStep caller.publicKey caller.banks request st)) :=
    (computableInPolyTime_shamirForkStep.comp
      (show ComputableInPolyTime
        (fun x : ShamirForkPassInput × (ShamirOracleOp × List Bool) × ShamirForkState =>
          (x.1.publicKey, x.1.banks, x.2.1, x.2.2)) _ _ by fun_prop)).isPPTOn
  refine (isOraclePPTOn_savedShamirReplay machine c d keyC keyD).run_interpret_preprocess
    (input := encShamirForkPassInput) (operationEncoding := encShamirOracleOp)
    (stateEncoding := encShamirForkState)
    (handler := fun caller request st =>
      pure (shamirForkStep caller.publicKey caller.banks request st))
    (prepare := fun caller : ShamirForkPassInput =>
      (caller.secParam, encRSAPublicKey caller.publicKey, caller.tape))
    (initial := fun _ => (⟨[], [], [], [], false, 0, 0⟩ : ShamirForkState))
    (resources := fun caller word => 200 * ((encShamirForkPassInput caller).length +
      c₀ * (word.length + 1) ^ d₀ + word.length + 1))
    (by fun_prop) hhandler (ComputableInPolyTime.const _)
    (fun caller st =>
      ∀ e ∈ st.h2Table, e.challenge.length ≤ (encShamirForkBanks caller.banks).length)
    (fun _ _ => by simp) (by fun_prop) ?_
  intro caller request st hinv result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst hresult
  have hb := shamirForkStep_bounds caller.publicKey caller.banks request st hinv c₀ d₀
    (hdec request.2)
  have hpb :
      (encProd encRSAPublicKey encShamirForkBanks (caller.publicKey, caller.banks)).length ≤
        (encShamirForkPassInput caller).length := by
    enc_len [encShamirForkPassInput_apply]
  exact ⟨shamirForkInvariant_step caller.publicKey caller.banks request st hinv, by omega, by omega⟩

theorem computableInPolyTime_shamirForkFinish :
    ComputableInPolyTime
      (fun x : (RSAPublicKey × ShamirForkBanks) ×
          ((List Bool × List Bool × List Bool) × ShamirForkState) =>
        shamirForkFinish x.1.1 x.1.2 x.2)
      (encProd (encProd encRSAPublicKey encShamirForkBanks)
        (encProd encShamirForgery encShamirForkState))
      encShamirForkResult := by
  realize_ppt [shamirForkFinish]

theorem isPPTOn_shamirForkPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp) (c d keyC keyD : ℕ) :
    IsPPTOn encShamirForkPassInput encShamirForkResult
      (shamirForkPass machine c d keyC keyD) := by
  have hrun := isPPTOn_shamirForkRun machine c d keyC keyD
  have hprep : ComputableInPolyTime
      (fun p : ShamirForkPassInput × ((List Bool × List Bool × List Bool) × ShamirForkState) =>
        ((p.1.publicKey, p.1.banks), p.2))
      (encProd encShamirForkPassInput
        (encProd (encProd encBits (encProd encBits encBits)) encShamirForkState))
      (encProd (encProd encRSAPublicKey encShamirForkBanks)
        (encProd (encProd encBits (encProd encBits encBits)) encShamirForkState)) := by fun_prop
  exact (hrun.map_with (computableInPolyTime_shamirForkFinish.comp hprep)).congr fun _ => rfl

/-! ### Typed forking program and exact agreement -/

/-- The `H₂` oracle specification of the typed Shamir IBS forking program: queries carry
`(point, slot, idVal)` so a successful fork shares `slot` and `idVal` across both passes. -/
abbrev ShamirH2Spec (w : ℕ) : OracleSpec (List Bool × ℕ × ℕ) :=
  fun _ => BitString w

/-- Execute one oracle call of the typed Shamir IBS forking program. -/
@[expose] def shamirTypedStep {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (request : ShamirOracleOp × List Bool) (st : ShamirForkState) :
    OracleComp (ShamirH2Spec w) (List Bool × ShamirForkState) :=
  if request.1 = .hashMsg then
    let (_, _, st₁) := shamirEnsureId pk banks st (idOfHashPoint request.2)
    (st₁.h2Table.find? (fun entry => entry.point == request.2)).elim
      (let (slot, idVal, _) := shamirEnsureId pk banks st (idOfHashPoint request.2)
      (fun ch => (List.ofFn ch, ShamirForkState.mk st₁.h1Table
        (⟨request.2, List.ofFn ch, st₁.count + 1⟩ :: st₁.h2Table)
        st₁.extractLog st₁.signLog st₁.aborted (st₁.count + 1) (st₁.used + 1))) <$>
        OracleComp.query (spec := ShamirH2Spec w) (request.2, slot, idVal))
      fun entry => pure (entry.challenge, ShamirForkState.mk st₁.h1Table st₁.h2Table
        st₁.extractLog st₁.signLog st₁.aborted st₁.count (st₁.used + 1))
  else pure (shamirForkStep pk banks request st)

/-- Typed final check returning `(validIndexInput, result)`. -/
@[expose] def shamirTypedFinish {w : ℕ} (answersLen : ℕ) (pk : RSAPublicKey)
    (banks : ShamirForkBanks)
    (out : (List Bool × List Bool × List Bool) × ShamirForkState) :
    OracleComp (ShamirH2Spec w) (Option ℕ × ShamirForkResult) :=
  let ((id, msg, sig), st) := out
  let (slot, idVal, st₁) := shamirEnsureId pk banks st id
  let t := (decodeSig sig).1
  let pt := hashPoint id t msg
  let checkWith (chBits : List Bool) (pos : Option ℕ) (queries : ℕ) :
      Option ℕ × ShamirForkResult :=
    let won := (!st₁.aborted) &&
      verifyWord pk idVal (challengeVal chBits) sig &&
      (!st₁.extractLog.contains id) &&
      (!st₁.signLog.contains (id, msg))
    let tag := pos.elim 0 (· + 1)
    let valid := won && (0 < tag) && (tag ≤ answersLen) && (tag ≤ queries)
    (if won then pos else none, ⟨if valid then tag else 0, slot, chBits, id, msg, sig⟩)
  (st₁.h2Table.find? (fun entry => entry.point == pt)).elim
    ((fun ch => checkWith (List.ofFn ch) (some st₁.count) (st₁.count + 1)) <$>
      OracleComp.query (spec := ShamirH2Spec w) (pt, slot, idVal))
    fun entry =>
      let pos := if entry.tag = 0 then none else some (entry.tag - 1)
      pure (checkWith entry.challenge pos st₁.count)

/-- The typed Shamir IBS forking program over saved replay coins and presampled banks. -/
@[expose] def shamirTypedProgram {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks) (tape : List Bool) :
    OracleComp (ShamirH2Spec w) (Option ℕ × ShamirForkResult) :=
  ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
      (fun req => shamirTypedStep pk banks req)
      (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
        (op, word)) c d keyC keyD (n, encRSAPublicKey pk, tape))).run
      ⟨[], [], [], [], false, 0, 0⟩) >>=
    shamirTypedFinish banks.answers.length pk banks

private theorem shamirForkStep_eq_typed {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (answers : List (BitString w)) (hb_ans : banks.answers = answers.map List.ofFn)
    (default : BitString w) (req : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hle : st.count + 1 ≤ answers.length) :
    runWithAnswers default (shamirTypedStep (w := w) pk banks req st) (answers.drop st.count) =
      (shamirForkStep pk banks req st,
        if req.1 = .hashMsg ∧
            ((shamirEnsureId pk banks st (idOfHashPoint req.2)).2.2.h2Table.find?
              (fun entry => entry.point == req.2)).isNone
          then [(req.2, (shamirEnsureId pk banks st (idOfHashPoint req.2)).1,
            (shamirEnsureId pk banks st (idOfHashPoint req.2)).2.1)]
          else []) := by
  have hcount : st.count < answers.length := by omega
  cases h1 : req.1
  · simp only [shamirTypedStep, shamirForkStep, h1, reduceCtorEq, ↓reduceIte, false_and,
      runWithAnswers_pure]
  · rw [shamirTypedStep, shamirForkStep]
    simp only [h1, reduceCtorEq, ↓reduceIte, shamirStepHashMsg, true_and]
    set ens := shamirEnsureId pk banks st (idOfHashPoint req.2)
    have hlen_ans : banks.answers.length = answers.length := by simp [hb_ans]
    cases hfind : ens.2.2.h2Table.find? (fun entry => entry.point == req.2) with
    | some entry =>
      simp only [Option.elim_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        runWithAnswers_pure]
    | none =>
      simp only [Option.elim_none, Option.isNone_none, ↓reduceIte, runWithAnswers_map_query]
      have hcnt1 : ens.2.2.count = st.count := shamirEnsureId_count pk banks st _
      have hdrop : (answers.drop st.count).headD default = answers[st.count] := by
        rw [List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hcount,
          Option.getD_some]
      have hget : banks.answers.getD st.count [] = List.ofFn answers[st.count] := by
        rw [hb_ans, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hcount]
        rfl
      simp only [hcnt1, hcount, hlen_ans, ↓reduceIte, hdrop, hget]
  · simp only [shamirTypedStep, shamirForkStep, h1, reduceCtorEq, ↓reduceIte, false_and,
      runWithAnswers_pure]
  · simp only [shamirTypedStep, shamirForkStep, h1, reduceCtorEq, ↓reduceIte, false_and,
      runWithAnswers_pure]

private theorem shamirForkStep_count_eq {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (answers : List (BitString w)) (hb_ans : banks.answers = answers.map List.ofFn)
    (req : ShamirOracleOp × List Bool) (st : ShamirForkState)
    (hle : st.count + 1 ≤ answers.length) :
    (shamirForkStep pk banks req st).2.count = st.count +
      (if req.1 = .hashMsg ∧
          ((shamirEnsureId pk banks st (idOfHashPoint req.2)).2.2.h2Table.find?
            (fun entry => entry.point == req.2)).isNone
        then 1 else 0) := by
  have hcnt0 : ∀ id, (shamirEnsureId pk banks st id).2.2.count = st.count :=
    shamirEnsureId_count pk banks st
  cases h1 : req.1 <;> simp only [shamirForkStep, h1, shamirStepHashId, shamirStepHashMsg,
    shamirStepExtract, shamirStepSign, reduceCtorEq, ↓reduceIte, false_and]
  · simp [hcnt0]
  · cases hfind : (shamirEnsureId pk banks st (idOfHashPoint req.2)).2.2.h2Table.find? _
    · have hlt : st.count < banks.answers.length := by rw [hb_ans, List.length_map]; omega
      simp [Option.elim_none, hcnt0, hlt]
    · simp [Option.elim_some, hcnt0]
  · split_ifs <;> simp [hcnt0]
  · simp [hcnt0]

private theorem run_shamirFork_eq_typed {α : Type} {w : ℕ} (pk : RSAPublicKey)
    (banks : ShamirForkBanks) (answers : List (BitString w))
    (hb_ans : banks.answers = answers.map List.ofFn) (default : BitString w)
    (prog : OracleComp RawShamirSpec α) (q : ℕ) (hq : IsQueryBounded prog q)
    (st : ShamirForkState) (hle : st.count + q + 1 ≤ answers.length) :
    ∃ r, runWithAnswers default
      ((interpret (m := StateT ShamirForkState (OracleComp (ShamirH2Spec w)))
        (fun req => shamirTypedStep pk banks req) prog).run st)
      (answers.drop st.count) = r ∧
      r.1.1 = ((interpret (m := StateT ShamirForkState Id)
        (fun req st => pure (shamirForkStep pk banks req st)) prog).run st).1 ∧
      r.1.2 = ((interpret (m := StateT ShamirForkState Id)
        (fun req st => pure (shamirForkStep pk banks req st)) prog).run st).2 ∧
      r.1.2.count = st.count + r.2.length ∧
      r.1.2.count + 1 ≤ answers.length := by
  induction hq generalizing st with
  | pure a n =>
    refine ⟨((a, st), []), ?_, rfl, rfl, by simp, by dsimp only; omega⟩
    simp [interp_norm, runWithAnswers_pure]
  | @liftBind req cont rem hrem ih =>
    have hstep := shamirForkStep_eq_typed pk banks answers hb_ans default req st (by omega)
    have hcnt_step := shamirForkStep_count_eq pk banks answers hb_ans req st (by omega)
    have hq_next : (shamirForkStep pk banks req st).2.count + rem + 1 ≤ answers.length := by
      rw [hcnt_step]
      split_ifs <;> omega
    obtain ⟨r₂, hr₂, hr₂_1, hr₂_2, hr₂_cnt, hr₂_le⟩ :=
      ih ((shamirForkStep pk banks req st).1) ((shamirForkStep pk banks req st).2) hq_next
    let qs := if req.1 = .hashMsg ∧
        ((shamirEnsureId pk banks st (idOfHashPoint req.2)).2.2.h2Table.find?
          (fun entry => entry.point == req.2)).isNone
      then [(req.2, (shamirEnsureId pk banks st (idOfHashPoint req.2)).1,
        (shamirEnsureId pk banks st (idOfHashPoint req.2)).2.1)]
      else []
    refine ⟨(r₂.1, qs ++ r₂.2), ?_, hr₂_1, hr₂_2, ?_, hr₂_le⟩
    · simp only [interp_norm, StateT.run_bind, runWithAnswers_bind]
      rw [show StateT.run (shamirTypedStep pk banks req) st =
        shamirTypedStep pk banks req st from rfl, hstep]
      dsimp only
      split_ifs with hsplit
      · simp only [qs, hsplit, and_self, ite_true, List.length_singleton, List.drop_drop]
        rw [show st.count + 1 = (shamirForkStep pk banks req st).2.count from by
          simp only [hcnt_step, hsplit, and_self, ite_true]]
        rw [hr₂]
      · simp only [qs, hsplit, ite_false, List.length_nil, List.drop_drop, Nat.add_zero]
        rw [show st.count = (shamirForkStep pk banks req st).2.count from by
          simp only [hcnt_step, hsplit, ite_false, Nat.add_zero]]
        rw [hr₂]
    · dsimp only [qs]
      rw [hr₂_cnt, hcnt_step, List.length_append]
      split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

private theorem eval_interpret_pure_step {α : Type} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (prog : OracleComp RawShamirSpec α) (q : ℕ) (hq : IsQueryBounded prog q)
    (st : ShamirForkState) :
    ProbComp.eval ((interpret (m := StateT ShamirForkState ProbComp)
      (fun req s => pure (shamirForkStep pk banks req s)) prog).run st) =
      PMF.pure ((interpret (m := StateT ShamirForkState Id)
        (fun req s => pure (shamirForkStep pk banks req s)) prog).run st) := by
  induction hq generalizing st with
  | pure a n =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure]
    rfl
  | @liftBind req cont rem hrem ih =>
    simp only [interp_norm, StateT.run_bind]
    have hL : StateT.run (fun s => (pure (shamirForkStep pk banks req s) : ProbComp _)) st =
        pure (shamirForkStep pk banks req st) := rfl
    have hR : StateT.run (fun s => (pure (shamirForkStep pk banks req s) : Id _)) st =
        pure (shamirForkStep pk banks req st) := rfl
    rw [hL, hR]
    simp only [pure_bind]
    exact ih _ _

private theorem shamirForkFinish_eq_typed {w : ℕ} (pk : RSAPublicKey) (banks : ShamirForkBanks)
    (answers : List (BitString w)) (hb_ans : banks.answers = answers.map List.ofFn)
    (default : BitString w) (id msg sig : List Bool) (st : ShamirForkState)
    (queries : List (List Bool × ℕ × ℕ)) (hcnt : st.count = queries.length)
    (hbound : st.count < answers.length) :
    shamirForkFinish pk banks ((id, msg, sig), st) =
      (runWithAnswers default
        (shamirTypedFinish (w := w) answers.length pk banks ((id, msg, sig), st))
        (answers.drop queries.length)).1.2 := by
  unfold shamirForkFinish shamirTypedFinish
  dsimp only
  set ens := shamirEnsureId pk banks st id
  have hcnt_st1 : ens.2.2.count = st.count := shamirEnsureId_count pk banks st id
  cases hfind : ens.2.2.h2Table.find? (fun entry => entry.point ==
      hashPoint id (decodeSig sig).1 msg) with
  | some entry =>
    simp only [Option.elim_some, runWithAnswers_pure, hb_ans, List.length_map]
    have htag : (if entry.tag = 0 then (none : Option ℕ) else some (entry.tag - 1)).elim 0
        (· + 1) = entry.tag := by
      cases entry.tag <;> simp
    rw [htag]
  | none =>
    simp only [Option.elim_none, runWithAnswers_map_query, hb_ans, List.length_map]
    have hdrop : (answers.drop queries.length).headD default = answers[st.count] := by
      rw [← hcnt, List.headD_eq_head?_getD, List.head?_drop,
        List.getElem?_eq_getElem hbound, Option.getD_some]
    have hget : (answers.map List.ofFn).getD ens.2.2.count [] = List.ofFn answers[st.count] := by
      rw [hcnt_st1, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hbound, Option.map_some, Option.getD_some]
    rw [hget, hdrop, hcnt_st1]
    dsimp only [Option.elim]
    congr 1

/-- **Native pass agrees exactly with `OracleComp.forkingAlgorithm` on `shamirTypedProgram`.** -/
theorem eval_shamirForkPass {k w : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control ShamirOracleOp)
    (c d keyC keyD n : ℕ) (pk : RSAPublicKey) (banks : ShamirForkBanks) (tape : List Bool)
    (answers : Fin (savedCoinBudget c d keyC keyD n + 1) → BitString w)
    (hb_ans : banks.answers = (List.ofFn answers).map List.ofFn) (default : BitString w) :
    ProbComp.eval (shamirForkPass machine c d keyC keyD ⟨n, pk, tape, banks⟩) =
      PMF.pure ((OracleComp.runWithAnswersOutput
        (OracleComp.forkingAlgorithm default (savedCoinBudget c d keyC keyD n + 1)
          (fun t => shamirTypedProgram machine c d keyC keyD n pk banks t)
          tape answers).2).2) := by
  have hbd := isQueryBounded_savedShamirReplay machine
    (fun op word => OracleComp.query (spec := RawShamirSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c d keyC keyD n (encRSAPublicKey pk) tape
  have hrun_eq : ProbComp.eval (shamirForkRun machine c d keyC keyD ⟨n, pk, tape, banks⟩) =
      PMF.pure (((interpret (m := StateT ShamirForkState Id)
        (fun req st => pure (shamirForkStep pk banks req st))
        (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
          (op, word)) c d keyC keyD (n, encRSAPublicKey pk, tape))).run
          ⟨[], [], [], [], false, 0, 0⟩)) := by
    simp only [shamirForkRun, interpret_sumHandler_savedShamirReplay]
    exact eval_interpret_pure_step pk banks _ _ hbd _
  rw [shamirForkPass, ProbComp.eval_map, hrun_eq, PMF.pure_map]
  apply congrArg PMF.pure
  obtain ⟨r, hr, hr1, hr2, hrcnt, hle⟩ := run_shamirFork_eq_typed pk banks (List.ofFn answers)
    hb_ans default _ (savedCoinBudget c d keyC keyD n) hbd ⟨[], [], [], [], false, 0, 0⟩
    (by simp)
  simp only [List.drop_zero] at hr
  rcases hres : ((interpret (m := StateT ShamirForkState Id)
    (fun req st => pure (shamirForkStep pk banks req st))
    (savedShamirReplay machine (fun op word => OracleComp.query (spec := RawShamirSpec)
      (op, word)) c d keyC keyD (n, encRSAPublicKey pk, tape))).run
      ⟨[], [], [], [], false, 0, 0⟩) with ⟨⟨id, msg, sig⟩, st⟩
  rw [hres] at hr1 hr2
  have hr_pair : r.1 = ((id, msg, sig), st) := Prod.ext hr1 hr2
  simp only [OracleComp.forkingAlgorithm, OracleComp.runWithAnswersOutput, shamirTypedProgram,
    runWithAnswers_bind, hr, hr_pair]
  simp only [List.length_ofFn, Nat.zero_add] at hrcnt hle
  rw [hr2] at hrcnt hle
  dsimp only at hrcnt hle
  rw [hb_ans, List.length_map]
  exact shamirForkFinish_eq_typed pk banks (List.ofFn answers) hb_ans default id msg sig st r.2
    hrcnt (by rw [List.length_ofFn]; omega)

end Cslib.Crypto.ShamirIBS
