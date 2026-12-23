/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.Oracle.Replay
public import CslibFrontier.Crypto.Computational.Commitment.Basic
public import CslibFrontier.Crypto.Computational.Commitment.MultiHiding
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.DyadicSum
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time adaptive multi-commitment hiding reduction witness

This module provides a uniform strict-PPT word-level realization of
`Cslib.Crypto.Commitment.slotHidingReduction`
(`CslibFrontier/Crypto/Computational/Commitment/MultiHiding.lean`) for any
`CommitmentScheme Key` equipped with a strict-PPT commitment sampler `commit` and unrestricted
message validity (`∀ k m, S.ValidMessage k m`, matching `Commitment.Scheme` and
`WordOpeningCommitment.toCommitmentScheme`).

The typed `slotHidingReduction` pauses an adaptive oracle program at a guessed slot and stores a
Lean closure `Com → ProbComp Bool`. To eliminate the closure in strict polynomial time,
`slotHidingReductionWord` operates on a saved-coin oracle-PTM realization `machine` (supplied for
every `IsOraclePPT encBool P` by `IsOraclePPTOn.exists_savedCoins`):

* `choose` samples `slot ← ProbComp.sampleDyadicIndex (Q n)`. When `slot < Q n`, it draws a fresh
  polynomial-length coin tape `coins`, replays `machine.runCoins` while committing `msg₁` on
  queries `< slot` (recording the prefix commitments in reverse), captures the `slot`-th query
  pair `(msg₀, msg₁)`, and feeds `[]` on queries `≥ slot`.
* `guess` returns `false` on padding indices `slot ≥ Q n`, returns the saved stage-1 bit when the
  program terminated before query `slot`, and otherwise replays `machine.runCoins` on the same
  `coins`, feeding the saved prefix commitments on queries `< slot`, the challenger's `cStar` on
  query `slot`, and fresh `msg₀` commitments on queries `> slot`.

Each oracle request word `w` on the single `Unit` port is decoded totally as
`(undelimit w, dropDelimited w)`, matching `encProd encBits encBits`.

## Main definitions

* `Cslib.Crypto.Commitment.encWordCommitInput`: framed `(1ⁿ, ckWord, msg)` encoding for a
  strict-PPT commitment sampler.
* `Cslib.Crypto.Commitment.WordMultiCommitAdversary`,
  `Cslib.Crypto.Commitment.WordMultiCommitAdversary.toTyped`: adaptive word-level left-or-right
  multi-commitment adversary and its typed adapter.
* `Cslib.Crypto.Commitment.typedCommitmentScheme`: typed `Commitment.Scheme` view of
  `(S, keyGen, commit)` at security parameter `n`.
* `Cslib.Crypto.Commitment.multiCommitWordGame`: word-level adaptive left-or-right
  multi-commitment experiment.
* `Cslib.Crypto.Commitment.slotHidingReductionWord`: saved-coin two-stage `Encryption.WordAdversary`
  realizing `slotHidingReduction`.

## Main results

* `Cslib.Crypto.Commitment.isPPT_slotHidingReductionWord`: uniform strict-PPT certificate for
  `slotHidingReductionWord`.
* `Cslib.Crypto.Commitment.advantage_hidingGame_slotHidingReductionWord_eq`: exact dyadic-scaled
  hiding-advantage equality with `slotHidingReduction` whenever `(machine, c, d)` is a saved-coin
  realization of `P`.
* `Cslib.Crypto.Commitment.advantage_multiCommitWordGame_eq`: exact `dyadicSize (Q n)`-factor
  word-level adaptive multi-commitment hiding identity.
* `Cslib.Crypto.Commitment.negligible_multiCommitWordGame_of_hiding`: asymptotic adaptive
  multi-commitment hiding from `CommitmentScheme.ComputationalHiding` for any unary
  polynomial-time query bound `Q`.

## References

Original saved-coin strict-PPT certification of `Commitment.slotHidingReduction` over
`CommitmentScheme.ComputationalHiding` ([BonehShoup2023], Section 8.12, Definition 8.8, p. 344).
-/

public section

namespace Cslib.Crypto.Commitment

open Cslib Cslib.Crypto Cslib.Probability Turing Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Encryption

/-! ### Word-level interface, encodings, and reduction -/

/-- Framed input encoding `(1ⁿ, ckWord, msg)` for a word-level commitment sampler: unary `n`,
encoded commitment key `ckWord`, and message word `msg`. -/
abbrev encWordCommitInput : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- Adaptive word-level multi-commitment distinguisher receiving unary `n` and `S.encodeKey k`,
querying left-or-right message pairs encoded as `encProd encBits encBits (m₀, m₁)` on the single
`Unit` port. -/
abbrev WordMultiCommitAdversary : Type :=
  ℕ → List Bool → FunctionOracleComp Unit Bool

/-- Adapt a `WordMultiCommitAdversary` to the typed `MessagePair (List Bool)` oracle interface at
security parameter `n` by decoding each query word `w` as `⟨undelimit w, dropDelimited w⟩`. -/
@[expose] def WordMultiCommitAdversary.toTyped {Key : Type} (S : CommitmentScheme Key)
    (P : WordMultiCommitAdversary) (n : ℕ) :
    Key → ProbOracleComp (fun _ : MessagePair (List Bool) => List Bool) Bool :=
  fun k => ProbOracleComp.simulate
    (fun req => ProbOracleComp.query ⟨undelimit req.2, dropDelimited req.2⟩)
    (P n (S.encodeKey k))

/-- Typed `Commitment.Scheme` induced by `(S, keyGen, commit)` at security parameter `n`. -/
@[expose] def typedCommitmentScheme {Key : Type} (S : CommitmentScheme Key)
    (keyGen : ℕ → ProbComp Key)
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool)) (n : ℕ) :
    Scheme Key (List Bool) (List Bool) (List Bool) where
  keyGen := keyGen n
  commit k m := commit n (S.encodeKey k) m
  verify := S.verify
  nontrivial_msg := ⟨[], [true], by decide⟩

/-- Word-level adaptive left-or-right multi-commitment experiment at security parameter `n`. -/
@[expose] def multiCommitWordGame {Key : Type} (S : CommitmentScheme Key)
    (keyGen : ℕ → ProbComp Key)
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (P : WordMultiCommitAdversary) (b : Bool) (n : ℕ) : ProbComp Bool := do
  let k ← keyGen n
  (P n (S.encodeKey k)).run fun req =>
    Prod.fst <$> commit n (S.encodeKey k) (if b then dropDelimited req.2 else undelimit req.2)

/-- Stage-1 replay state for `slotHidingReductionWord`: query counter, reversed prefix of `msg₁`
commitments returned before `slot`, and the captured `slot`-th message pair (if reached). -/
private structure SlotChooseState where
  /-- Number of commitment queries observed so far. -/
  idx : ℕ
  /-- Prefix commitments returned on queries `< slot`, newest first. -/
  revPrefix : List (List Bool)
  /-- Captured `(msg₀, msg₁)` pair at query `slot`, or `none` if not yet reached. -/
  target : Option (List Bool × List Bool)
  deriving DecidableEq

/-- Internal framed encoding of `SlotChooseState`. -/
private enc_structure encSlotChooseState : SlotChooseState where
  idx : encUnary, revPrefix : (encList encBits),
  target : (encSilentOption (encProd encBits encBits))

/-- Saved state passed from `choose` to `guess` in `slotHidingReductionWord`. -/
private structure SlotSavedState where
  /-- Whether the sampled dyadic index satisfied `slot < Q n`. -/
  active : Bool
  /-- Whether stage 1 reached query index `slot`. -/
  paused : Bool
  /-- Decoded Boolean output from stage 1 (used when `paused = false`). -/
  doneRes : Bool
  /-- Encoded commitment key word received in stage 1. -/
  ckWord : List Bool
  /-- Sampled target slot index (unary). -/
  slot : ℕ
  /-- Saved fair-coin tape for deterministic replay of `machine`. -/
  coins : List Bool
  /-- Prefix commitments returned on queries `< slot`, in query order. -/
  prefixComs : List (List Bool)
  deriving DecidableEq

/-- Internal framed encoding and total decoder for `SlotSavedState`. -/
private dec_structure encSlotSavedState slotSavedStateDecoder : SlotSavedState where
  active : Decoder.bool, paused : Decoder.bool, doneRes : Decoder.bool,
  ckWord : Decoder.bits, slot : Decoder.unary, coins : Decoder.bits,
  prefixComs : (Decoder.list Decoder.bits)

/-- Stage-1 stateful oracle handler for `slotHidingReductionWord`: commits `msg₁` and records each
reply on queries `< slot`, captures `(msg₀, msg₁)` at query `slot`, and returns `[]` on queries
`≥ slot`. -/
private def slotChooseHandler
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (n : ℕ) (ckWord : List Bool) (slot : ℕ)
    (req : Unit × List Bool) (st : SlotChooseState) :
    ProbComp (List Bool × SlotChooseState) :=
  if st.idx < slot then do
    let co ← commit n ckWord (dropDelimited req.2)
    return (co.1, ⟨st.idx + 1, co.1 :: st.revPrefix, st.target⟩)
  else if st.idx = slot then
    pure ([], ⟨st.idx + 1, st.revPrefix, some (undelimit req.2, dropDelimited req.2)⟩)
  else
    pure ([], ⟨st.idx + 1, st.revPrefix, st.target⟩)

/-- Stage-2 stateful oracle handler for `slotHidingReductionWord`: replays saved `prefixComs` on
queries `< slot`, injects the challenge commitment `cStar` at query `slot`, and freshly commits
`msg₀` on queries `> slot`. -/
private def slotGuessHandler
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (n : ℕ) (ckWord : List Bool) (slot : ℕ) (prefixComs : List (List Bool)) (cStar : List Bool)
    (req : Unit × List Bool) (idx : ℕ) : ProbComp (List Bool × ℕ) :=
  if idx < slot then
    pure (prefixComs.getD idx [], idx + 1)
  else if idx = slot then
    pure (cStar, idx + 1)
  else do
    let co ← commit n ckWord (undelimit req.2)
    return (co.1, idx + 1)

/-- Saved-coin strict-PPT `Encryption.WordAdversary` realizing `slotHidingReduction` for a
saved-coin oracle-PTM `machine` with clock `c * (|(1ⁿ, ckWord)| + 1) ^ d` and query budget `Q`. -/
noncomputable def slotHidingReductionWord
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (Q : ℕ → ℕ) (k : ℕ) (Control : Type)
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    Encryption.WordAdversary where
  choose n ckWord := do
    let slot ← ProbComp.sampleDyadicIndex (Q n)
    if slot < Q n then
      let inp := encProd encUnary encBits (n, ckWord)
      let coins ← BitString.sampleList (c * (inp.length + 1) ^ d)
      let res ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (slotChooseHandler commit n ckWord slot))
        (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins inp)).run
          ⟨0, [], none⟩
      let pair := res.2.target.getD ([], [])
      let saved : SlotSavedState :=
        ⟨true, res.2.target.isSome, Decoder.bool.decode res.1, ckWord, slot, coins,
          res.2.revPrefix.reverse⟩
      return ⟨⟨pair.1, pair.2⟩, encSlotSavedState saved⟩
    else
      return ⟨⟨[], []⟩, encSlotSavedState ⟨false, false, false, [], 0, [], []⟩⟩
  guess n stWord cStar :=
    let st := slotSavedStateDecoder.decode stWord
    if st.active then
      if st.paused then do
        let inp := encProd encUnary encBits (n, st.ckWord)
        let res ← (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (slotGuessHandler commit n st.ckWord st.slot st.prefixComs cStar))
          (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) st.coins inp)).run 0
        return Decoder.bool.decode res.1
      else
        pure st.doneRes
    else
      pure false

/-! ### Uniform strict-PPT certificate -/

/-- `slotHidingReductionWord` is a uniform strict-PPT `Encryption.WordAdversary` whenever `commit`
is uniform strict PPT, `Q` is unary polynomial-time computable, and `Control` is finite. -/
theorem isPPT_slotHidingReductionWord
    {commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool)}
    {Q : ℕ → ℕ}
    (hcommit : IsPPTOn encWordCommitInput (encProd encBits encBits)
      (fun p => commit p.1 p.2.1 p.2.2))
    (hQ : ComputableInPolyTime Q encUnary encUnary)
    (k : ℕ) (Control : Type) [Finite Control]
    (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ) :
    (slotHidingReductionWord commit Q k Control machine c d).IsPPT := by
  obtain ⟨cc, dc, hcomLen⟩ := hcommit.length_le
  have hreplay := machine.isOraclePPTOn_runCoins
  let chooseCallerEnc : ((ℕ × List Bool) × ℕ) × List Bool ↪ List Bool :=
    encProd (encProd (encProd encUnary encBits) encUnary) encBits
  have hChooseRun := hreplay.run_interpret_preprocess_of_bounded_growth
    (input := chooseCallerEnc) (operationEncoding := encUnit)
    (stateEncoding := encSlotChooseState)
    (handler := fun a req st => slotChooseHandler commit a.1.1.1 a.1.1.2 a.1.2 req st)
    (prepare := fun a => (a.2, encProd encUnary encBits (a.1.1.1, a.1.1.2)))
    (initial := fun _ => (⟨0, [], none⟩ : SlotChooseState))
    (growth := fun a w =>
      8 * (cc * (4 * a.1.1.1 + 4 * a.1.1.2.length + 2 * w.length + 8) ^ dc) +
        8 * w.length + 32)
    (by dsimp only [chooseCallerEnc]; realize_ppt)
    (by dsimp only [chooseCallerEnc, encHandlerCall, slotChooseHandler]; realize_ppt)
    (by dsimp only [chooseCallerEnc]; realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    (fun ⟨⟨⟨n, ckWord⟩, slot⟩, coins⟩ req ⟨idx, revPref, tgt⟩ _ res hres => by
      refine ⟨trivial, ?_⟩
      have hdrop := length_dropDelimited_le req.2
      have hund := length_undelimit_le req.2
      dsimp only [slotChooseHandler] at hres
      split_ifs at hres
      · supp_cases hres with ⟨co, hco, rfl⟩
        have hlen := hcomLen (n, ckWord, dropDelimited req.2) co hco
        simp only [encWordCommitInput, length_encProd, encUnary_apply, List.length_replicate,
          encBits_apply] at hlen
        have hco1 : co.1.length ≤
            cc * (4 * n + 4 * ckWord.length + 2 * req.2.length + 8) ^ dc :=
          (Nat.le_trans (by omega) hlen).trans
            (Nat.mul_le_mul_left cc (Nat.pow_le_pow_left (by omega) dc))
        enc_len [encSlotChooseState_apply]
      · supp_cases hres with ⟨rfl⟩
        enc_len [encSlotChooseState_apply]
      · supp_cases hres with ⟨rfl⟩
        enc_len [encSlotChooseState_apply])
  let guessCallerEnc : (ℕ × SlotSavedState) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encSlotSavedState) encBits
  have hGuessRun := hreplay.run_interpret_preprocess_of_bounded_growth
    (input := guessCallerEnc) (operationEncoding := encUnit)
    (stateEncoding := encUnary)
    (handler := fun a req idx =>
      slotGuessHandler commit a.1.1 a.1.2.ckWord a.1.2.slot a.1.2.prefixComs a.2 req idx)
    (prepare := fun a => (a.1.2.coins, encProd encUnary encBits (a.1.1, a.1.2.ckWord)))
    (initial := fun _ => (0 : ℕ))
    (growth := fun _ _ => 1)
    (by dsimp only [guessCallerEnc]; realize_ppt)
    (by dsimp only [guessCallerEnc, encHandlerCall, slotGuessHandler]; realize_ppt)
    (by dsimp only [guessCallerEnc]; realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    (fun _ _ idx _ res hres => by
      refine ⟨trivial, ?_⟩
      dsimp only [slotGuessHandler] at hres
      split_ifs at hres
      · supp_cases hres with ⟨rfl⟩; enc_len
      · supp_cases hres with ⟨rfl⟩; enc_len
      · supp_cases hres with ⟨co, _, rfl⟩; enc_len)
  have hDyad : IsPPTOn (encProd encUnary encBits) encUnary
      (fun p : ℕ × List Bool => ProbComp.sampleDyadicIndex (Q p.1)) :=
    isPPTOn_sampleDyadicIndex (hQ.comp (ComputableInPolyTime.fst _ _))
  have hCoins : IsPPTOn (encProd encUnary encBits) encBits
      (fun p : ℕ × List Bool =>
        BitString.sampleList (c * ((encProd encUnary encBits (p.1, p.2)).length + 1) ^ d)) := by
    realize_ppt
  refine ⟨?_, ?_⟩
  · dsimp only [slotHidingReductionWord]
    realize_ppt
  · dsimp only [slotHidingReductionWord, Encryption.encGuessInput]
    realize_ppt

/-! ### Deterministic-replay equivalence with `slotHidingReduction` -/

private abbrev RawWordSpec : Unit × List Bool → Type := fun _ => List Bool

private noncomputable def hybridWordStep (cDist : List Bool → PMF (List Bool))
    (cutoff : ℕ) (req : Unit × List Bool) : StateT ℕ PMF (List Bool) :=
  fun idx =>
    (cDist (if idx < cutoff then dropDelimited req.2 else undelimit req.2)).map (·, idx + 1)

private noncomputable def chooseWordStep (cDist : List Bool → PMF (List Bool))
    (slot : ℕ) (req : Unit × List Bool) : StateT SlotChooseState PMF (List Bool) :=
  fun st =>
    if st.idx < slot then
      (cDist (dropDelimited req.2)).map fun c => (c, ⟨st.idx + 1, c :: st.revPrefix, st.target⟩)
    else if st.idx = slot then
      PMF.pure ([], ⟨st.idx + 1, st.revPrefix, some (undelimit req.2, dropDelimited req.2)⟩)
    else
      PMF.pure ([], ⟨st.idx + 1, st.revPrefix, st.target⟩)

private noncomputable def guessWordStep (cDist : List Bool → PMF (List Bool))
    (slot : ℕ) (pref : List (List Bool)) (cStar : List Bool)
    (req : Unit × List Bool) : StateT ℕ PMF (List Bool) :=
  fun idx =>
    if idx < slot then PMF.pure (pref.getD idx [], idx + 1)
    else if idx = slot then PMF.pure (cStar, idx + 1)
    else (cDist (undelimit req.2)).map (·, idx + 1)

private theorem run_interpret_liftBind {σ α : Type}
    (h : Unit × List Bool → StateT σ PMF (List Bool))
    (req : Unit × List Bool) (cont : List Bool → OracleComp RawWordSpec α) (s : σ) :
    (OracleComp.interpret h (.liftBind req cont)).run s =
      (h req s).bind fun r => (OracleComp.interpret h (cont r.1)).run r.2 := rfl

private theorem chooseWordStep_after {α : Type} (cDist : List Bool → PMF (List Bool))
    (slot : ℕ) (comp : OracleComp RawWordSpec α) :
    ∀ st : SlotChooseState, slot < st.idx →
      ∃ a idx', (OracleComp.interpret (chooseWordStep cDist slot) comp).run st =
        PMF.pure (a, ⟨idx', st.revPrefix, st.target⟩) := by
  induction comp with
  | pure a => intro st _; exact ⟨a, st.idx, rfl⟩
  | liftBind req cont ih =>
    intro st hgt
    have hlt : ¬ st.idx < slot := by omega
    have hne : st.idx ≠ slot := by omega
    rw [run_interpret_liftBind]
    simp only [chooseWordStep, hlt, hne, ↓reduceIte, PMF.pure_bind]
    exact ih [] ⟨st.idx + 1, st.revPrefix, st.target⟩ (by dsimp only; omega)

private theorem chooseWordStep_revPrefix_suffix {α : Type} (cDist : List Bool → PMF (List Bool))
    (slot : ℕ) (comp : OracleComp RawWordSpec α) :
    ∀ (st : SlotChooseState) (res : α × SlotChooseState),
      res ∈ ((OracleComp.interpret (chooseWordStep cDist slot) comp).run st).support →
      ∃ extra, res.2.revPrefix = extra ++ st.revPrefix := by
  induction comp with
  | pure a =>
    intro st res hres
    simp only [OracleComp.interpret, PFunctor.FreeM.liftM, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.mem_support_pure_iff] at hres
    subst hres
    exact ⟨[], rfl⟩
  | liftBind req cont ih =>
    intro st res hres
    rw [run_interpret_liftBind] at hres
    simp only [chooseWordStep] at hres
    split_ifs at hres with hlt heq
    · simp only [PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff] at hres
      obtain ⟨c, _, hres'⟩ := hres
      obtain ⟨extra, hex⟩ := ih c ⟨st.idx + 1, c :: st.revPrefix, st.target⟩ res hres'
      exact ⟨extra ++ [c], by simpa only [List.append_assoc, List.singleton_append] using hex⟩
    · simp only [PMF.pure_bind] at hres
      exact ih [] ⟨st.idx + 1, st.revPrefix, some (undelimit req.2, dropDelimited req.2)⟩ res hres
    · simp only [PMF.pure_bind] at hres
      exact ih [] ⟨st.idx + 1, st.revPrefix, st.target⟩ res hres

private theorem guessWordStep_after {α : Type} (cDist : List Bool → PMF (List Bool))
    (slot : ℕ) (pref : List (List Bool)) (cStar : List Bool) (b : Bool)
    (comp : OracleComp RawWordSpec α) :
    ∀ idx : ℕ, slot < idx →
      (OracleComp.interpret (guessWordStep cDist slot pref cStar) comp).run idx =
        (OracleComp.interpret (hybridWordStep cDist (if b then slot + 1 else slot)) comp).run
          idx := by
  induction comp with
  | pure _ => intro _ _; rfl
  | liftBind req cont ih =>
    intro idx hgt
    have hlt : ¬ idx < slot := by omega
    have hne : idx ≠ slot := by omega
    have hcut : ¬ idx < (if b then slot + 1 else slot) := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [run_interpret_liftBind, run_interpret_liftBind]
    simp only [guessWordStep, hybridWordStep, hlt, hne, hcut, ↓reduceIte,
      PMF.bind_map, Function.comp_def]
    exact congrArg _ (funext fun c => ih c (idx + 1) (by omega))

private theorem choose_then_guess_eq_hybrid {α : Type} (cDist : List Bool → PMF (List Bool))
    (slot : ℕ) (b : Bool) (decode : α → Bool) (comp : OracleComp RawWordSpec α) :
    ∀ revPref : List (List Bool), revPref.length ≤ slot →
      ((OracleComp.interpret (chooseWordStep cDist slot) comp).run
          ⟨revPref.length, revPref, none⟩).bind (fun res =>
        let pair := res.2.target.getD ([], [])
        (cDist (if b then pair.2 else pair.1)).bind fun cStar =>
          if res.2.target.isSome then
            ((OracleComp.interpret (guessWordStep cDist slot res.2.revPrefix.reverse cStar)
              comp).run revPref.length).map (fun r => decode r.1)
          else
            PMF.pure (decode res.1)) =
      ((OracleComp.interpret (hybridWordStep cDist (if b then slot + 1 else slot)) comp).run
        revPref.length).map (fun r => decode r.1) := by
  induction comp with
  | pure a =>
    intro revPref _
    simp only [OracleComp.interpret, PFunctor.FreeM.liftM, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.pure_bind, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      PMF.bind_const, PMF.pure_map]
  | liftBind req cont ih =>
    intro revPref hle
    by_cases hlt : revPref.length < slot
    · have hcut : revPref.length < (if b then slot + 1 else slot) := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      simp only [run_interpret_liftBind, chooseWordStep, hybridWordStep, hlt, hcut, ↓reduceIte,
        pmf_norm]
      refine congrArg _ (funext fun c => ?_)
      have hih := ih c (c :: revPref) (by simp; omega)
      simp only [List.length_cons] at hih
      rw [← hih]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun res hres => ?_
      obtain ⟨extra, hex⟩ := chooseWordStep_revPrefix_suffix cDist slot (cont c)
        ⟨revPref.length + 1, c :: revPref, none⟩ res hres
      have hget : res.2.revPrefix.reverse.getD revPref.length [] = c := by
        rw [hex, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
          List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp),
          List.length_reverse, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      refine congrArg _ (funext fun cStar => ?_)
      cases res.2.target.isSome with
      | false => rfl
      | true =>
        simp only [↓reduceIte, guessWordStep, hlt, hget, PMF.pure_bind]
    · have heq : revPref.length = slot := by omega
      obtain ⟨a', idx', hafter⟩ := chooseWordStep_after cDist slot (cont [])
        ⟨slot + 1, revPref, some (undelimit req.2, dropDelimited req.2)⟩
        (by dsimp only; omega)
      simp only [run_interpret_liftBind, chooseWordStep, hybridWordStep, heq, Nat.lt_irrefl,
        ↓reduceIte, PMF.pure_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
      rw [hafter, PMF.pure_bind]
      simp only [Option.getD_some, Option.isSome_some, ↓reduceIte, guessWordStep,
        Nat.lt_irrefl, PMF.pure_bind]
      have hmsg : (if slot < (if b then slot + 1 else slot) then dropDelimited req.2
          else undelimit req.2) = if b then dropDelimited req.2 else undelimit req.2 := by
        cases b <;> simp
      rw [hmsg]
      refine congrArg _ (funext fun cStar => ?_)
      rw [guessWordStep_after cDist slot revPref.reverse cStar b (cont cStar) (slot + 1)
        (Nat.lt_succ_self slot)]

private theorem runWith_runCoins_eq_interpret {k : ℕ} {Control σ : Type}
    (machine : MultiTapePTM k Bool Control Unit)
    (oracle : Unit × List Bool → StateT σ PMF (List Bool))
    (coins inp : List Bool) (s : σ) :
    ProbOracleComp.runWith oracle
        (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins inp) s =
      (OracleComp.interpret oracle
        (machine.runCoins (fun op w => OracleComp.query (spec := RawWordSpec) (op, w))
          coins inp)).run s := by
  have hsub := machine.interpret_runCoins
    (fun op w => OracleComp.query (spec := RawWordSpec) (op, w))
    (fun req => ProbOracleComp.query req) coins inp
  simp only [OracleComp.interpret_query] at hsub
  rw [← hsub, ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  congr 2
  funext req
  simp [ProbOracleComp.query, OracleComp.interpret_query]

private theorem runWith_liftBind_inl {Query σ α : Type} {spec : Query → Type}
    (O : (q : Query) → StateT σ PMF (spec q)) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp spec α) (s : σ) :
    ProbOracleComp.runWith O (.liftBind (.inl m) cont) s =
      (ProbComp.eval (ProbComp.unifFin m)).bind fun x =>
        ProbOracleComp.runWith O (cont x) s := by
  simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret, PFunctor.FreeM.liftM,
    StateT.run_bind, StateT.run_lift, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, ProbComp.eval_unifFin]
  rfl

private theorem runWith_liftBind_inr {Query σ α : Type} {spec : Query → Type}
    (O : (q : Query) → StateT σ PMF (spec q)) (q : Query)
    (cont : spec q → ProbOracleComp spec α) (s : σ) :
    ProbOracleComp.runWith O (.liftBind (.inr q) cont) s =
      (O q s).bind fun r => ProbOracleComp.runWith O (cont r.1) r.2 := by
  simp only [ProbOracleComp.runWith_eq_run_interpret]
  rfl

private theorem eval_pauseAtSlot_eq_runWith_hybrid {K : Type}
    (T : Scheme K (List Bool) (List Bool) (List Bool)) (key : K) (defaultMsg : List Bool)
    (prog : ProbOracleComp (fun _ : MessagePair (List Bool) => List Bool) Bool)
    (b : Bool) :
    ∀ (idx slot : ℕ), idx ≤ slot →
      ProbComp.eval (do
        let (p, cont) ← pauseAtSlot T key defaultMsg prog (slot - idx)
        let c ← T.commitment key (p.select b)
        match cont with
        | .done res => pure res
        | .paused resume => resume c) =
      (ProbOracleComp.runWith
        (fun (p : MessagePair (List Bool)) (i : ℕ) =>
          (ProbComp.eval (T.commitment key
            (if i < (if b then slot + 1 else slot) then p.msg₁ else p.msg₀))).map (·, i + 1))
        prog idx).map Prod.fst := by
  induction prog with
  | pure res =>
    intro idx slot _
    simp only [pauseAtSlot, pmf_norm, PMF.bind_const]
    exact (PMF.pure_map Prod.fst (res, idx)).symm
  | liftBind q cont ih =>
    intro idx slot hle
    cases q with
    | inl m =>
      simp only [pauseAtSlot, bind_assoc, ProbComp.eval_bind, runWith_liftBind_inl, PMF.map_bind]
      exact congrArg _ (funext fun x => by
        simpa only [ProbComp.eval_bind] using ih x idx slot hle)
    | inr p =>
      by_cases hlt : idx < slot
      · have hsub : slot - idx = (slot - (idx + 1)) + 1 := by omega
        have hcut : idx < (if b then slot + 1 else slot) := by
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        simp only [hsub, pauseAtSlot, bind_assoc, ProbComp.eval_bind, runWith_liftBind_inr,
          hcut, ↓reduceIte, PMF.bind_map, PMF.map_bind, Function.comp_def]
        exact congrArg _ (funext fun c => by
          simpa only [ProbComp.eval_bind] using ih c (idx + 1) slot (by omega))
      · have heq : idx = slot := by omega
        subst heq
        have hsel : (if idx < (if b then idx + 1 else idx) then p.msg₁ else p.msg₀) =
            p.select b := by cases b <;> simp
        simp only [Nat.sub_self, pauseAtSlot, pure_bind, ProbComp.eval_bind, runWith_liftBind_inr,
          hsel, PMF.bind_map, PMF.map_bind, Function.comp_def]
        refine congrArg _ (funext fun c => ?_)
        have htail : ∀ (q' : ProbOracleComp (fun _ : MessagePair (List Bool) => List Bool) Bool)
            (j : ℕ), idx < j →
            ProbComp.eval (ProbOracleComp.run q' fun r => T.commitment key r.msg₀) =
              (ProbOracleComp.runWith
                (fun (r : MessagePair (List Bool)) (i : ℕ) =>
                  (ProbComp.eval (T.commitment key
                    (if i < (if b then idx + 1 else idx) then r.msg₁ else r.msg₀))).map
                    (·, i + 1)) q' j).map Prod.fst := by
          intro q'
          induction q' with
          | pure r => intro j _; exact (PMF.pure_map Prod.fst (r, j)).symm
          | liftBind qq cc ihq =>
            intro j hj
            cases qq with
            | inl m =>
              simpa only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
                ProbComp.eval_bind, runWith_liftBind_inl, PMF.map_bind] using
                congrArg _ (funext fun x => ihq x j hj)
            | inr r =>
              have hnc : ¬ j < (if b then idx + 1 else idx) := by cases b <;> simp <;> omega
              simpa only [ProbOracleComp.run, OracleComp.interpret, PFunctor.FreeM.liftM,
                ProbComp.eval_bind, runWith_liftBind_inr, hnc, ↓reduceIte, PMF.bind_map,
                PMF.map_bind, Function.comp_def] using
                congrArg _ (funext fun z => ihq z (j + 1) (by omega))
        exact htail (cont c) (idx + 1) (Nat.lt_succ_self idx)

private noncomputable def multiCommitSlotGame {Key : Type} (S : CommitmentScheme Key)
    (keyGen : ℕ → ProbComp Key)
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (P : WordMultiCommitAdversary) (n : ℕ) (b : Bool) (slot : ℕ) : Game :=
  (ProbComp.eval (keyGen n)).bind fun key =>
    (ProbOracleComp.runWith
      (hybridWordStep (fun m => (ProbComp.eval (commit n (S.encodeKey key) m)).map Prod.fst)
        (if b then slot + 1 else slot))
      (P n (S.encodeKey key)) 0).map Prod.fst

private theorem eval_typed_slotHiding_eq_uniform {Key : Type} (S : CommitmentScheme Key)
    (keyGen : ℕ → ProbComp Key)
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (defaultMsg : List Bool) (P : WordMultiCommitAdversary) (n q : ℕ) (b : Bool) :
    ProbComp.eval ((typedCommitmentScheme S keyGen commit n).hidingExperiment
        (slotHidingReduction (typedCommitmentScheme S keyGen commit n) defaultMsg (q + 1)
          (P.toTyped S n)) b) =
      (PMF.uniformOfFintype (Fin (q + 1))).bind fun i =>
        multiCommitSlotGame S keyGen commit P n b i.val := by
  simp only [Scheme.hidingExperiment, lrExperiment, slotHidingReduction_choose_succ,
    ↓reduceIte, pmf_norm, ProbComp.eval_unifFin, multiCommitSlotGame]
  pmf_swap with i
  refine congrArg _ (funext fun key => ?_)
  have hp := eval_pauseAtSlot_eq_runWith_hybrid (typedCommitmentScheme S keyGen commit n)
    key defaultMsg (P.toTyped S n key) b 0 i.val (Nat.zero_le _)
  simp only [Nat.sub_zero, pmf_norm] at hp
  have hguess : ∀ cont c,
      (slotHidingReduction (typedCommitmentScheme S keyGen commit n) defaultMsg (q + 1)
        (P.toTyped S n)).guess cont c =
      match cont with | .done res => pure res | .paused resume => resume c := by
    intro cont c
    cases cont <;> simp [slotHidingReduction_guess_done, slotHidingReduction_guess_paused]
  simp only [hguess]
  rw [hp]
  simp only [WordMultiCommitAdversary.toTyped, ProbOracleComp.runWith_simulate,
    Scheme.commitment, typedCommitmentScheme, ProbComp.eval_map]
  congr 2
  funext req j
  simp only [ProbOracleComp.runWith_query, hybridWordStep]

private theorem eval_word_slotHiding_eq_uniform {Key : Type} (S : CommitmentScheme Key)
    (keyGen : ℕ → ProbComp Key)
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (hcommit_eq : ∀ n k m, ProbComp.eval (commit n (S.encodeKey k) m) = S.commitDist n k m)
    (hvalid : ∀ k m, S.ValidMessage k m)
    (Q : ℕ → ℕ) (P : WordMultiCommitAdversary)
    (k : ℕ) (Control : Type) (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (n : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> P n ckWord) s =
        (BitString.uniformList (c * ((encProd encUnary encBits (n, ckWord)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
              (encProd encUnary encBits (n, ckWord))) s)
    (n : ℕ) (b : Bool) :
    S.hidingGame (fun m => ProbComp.eval (keyGen m))
        (slotHidingReductionWord commit Q k Control machine c d) b n =
      (PMF.uniformOfFintype (Fin (dyadicSize (Q n)))).bind fun i =>
        if i.val < Q n then multiCommitSlotGame S keyGen commit P n b i.val
        else PMF.pure false := by
  simp only [CommitmentScheme.hidingGame, CommitmentScheme.hidingForKey, slotHidingReductionWord,
    hvalid, and_true, ProbComp.eval_sampleDyadicIndex, pmf_norm]
  pmf_swap with i
  by_cases hi : i.val < Q n
  · simp only [hi, ↓reduceIte, multiCommitSlotGame, pmf_norm, BitString.eval_sampleList,
      Decoder.decode_enc, ProbOracleComp.eval_run_interpret_eq_runWith]
    refine congrArg _ (funext fun key => ?_)
    let cDist : List Bool → PMF (List Bool) :=
      fun m => (ProbComp.eval (commit n (S.encodeKey key) m)).map Prod.fst
    have hrun := hreal n (S.encodeKey key) ℕ
      (hybridWordStep cDist (if b then i.val + 1 else i.val)) 0
    have hdec :
        (ProbOracleComp.runWith (hybridWordStep cDist (if b then i.val + 1 else i.val))
          (P n (S.encodeKey key)) 0).map Prod.fst =
        (ProbOracleComp.runWith (hybridWordStep cDist (if b then i.val + 1 else i.val))
          (encBool <$> P n (S.encodeKey key)) 0).map (fun r => Decoder.bool.decode r.1) := by
      rw [ProbOracleComp.runWith_map, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun ⟨res, _⟩ => (Decoder.bool.decode_enc res).symm)
    rw [hdec, hrun, PMF.map_bind]
    refine congrArg _ (funext fun coins => ?_)
    let raw := machine.runCoins (fun op w => OracleComp.query (spec := RawWordSpec) (op, w))
      coins (encProd encUnary encBits (n, S.encodeKey key))
    have hch : (fun req st => ProbComp.eval
        (slotChooseHandler commit n (S.encodeKey key) i.val req st)) =
        chooseWordStep cDist i.val := by
      funext req st
      simp only [slotChooseHandler, chooseWordStep, cDist]
      split_ifs <;> simp [pmf_norm, PMF.map_comp, Function.comp_def]
    rw [hch, runWith_runCoins_eq_interpret, runWith_runCoins_eq_interpret]
    have hmain := choose_then_guess_eq_hybrid cDist i.val b Decoder.bool.decode raw []
      (Nat.zero_le _)
    simp only [List.length_nil] at hmain
    rw [← hmain]
    refine congrArg _ (funext fun res => ?_)
    rw [← hcommit_eq n key]
    simp only [cDist, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun co => ?_)
    cases res.2.target.isSome with
    | false => simp [pmf_norm]
    | true =>
      have hgu : (fun req idx => ProbComp.eval
          (slotGuessHandler commit n (S.encodeKey key) i.val res.2.revPrefix.reverse co.1
            req idx)) =
          guessWordStep cDist i.val res.2.revPrefix.reverse co.1 := by
        funext req idx
        simp only [slotGuessHandler, guessWordStep, cDist]
        split_ifs <;> simp [pmf_norm, PMF.map_comp, Function.comp_def]
      simp only [↓reduceIte, pmf_norm, ProbOracleComp.eval_run_interpret_eq_runWith, hgu,
        runWith_runCoins_eq_interpret, PMF.map]
      rfl
  · simp only [hi, ↓reduceIte, pmf_norm, Decoder.decode_enc, Bool.false_eq_true, PMF.bind_const]

/-- Exact dyadic-scaled hiding-advantage equality between `slotHidingReduction` and
`slotHidingReductionWord` at security parameter `n`, whenever `(machine, c, d)` is a saved-coin
realization of `P`, `commit` matches `S.commitDist`, and every message word is valid for `S`. -/
theorem advantage_hidingGame_slotHidingReductionWord_eq {Key : Type} (S : CommitmentScheme Key)
    (keyGen : ℕ → ProbComp Key)
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (hcommit_eq : ∀ n k m, ProbComp.eval (commit n (S.encodeKey k) m) = S.commitDist n k m)
    (hvalid : ∀ k m, S.ValidMessage k m)
    (defaultMsg : List Bool) (Q : ℕ → ℕ) (P : WordMultiCommitAdversary)
    (k : ℕ) (Control : Type) (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (n : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> P n ckWord) s =
        (BitString.uniformList (c * ((encProd encUnary encBits (n, ckWord)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
              (encProd encUnary encBits (n, ckWord))) s)
    (n : ℕ) :
    ((Q n : ℕ) : ℝ) *
        (Experiment.advantage
          ((typedCommitmentScheme S keyGen commit n).hidingExperiment
            (slotHidingReduction (typedCommitmentScheme S keyGen commit n) defaultMsg (Q n)
              (P.toTyped S n)) false)
          ((typedCommitmentScheme S keyGen commit n).hidingExperiment
            (slotHidingReduction (typedCommitmentScheme S keyGen commit n) defaultMsg (Q n)
              (P.toTyped S n)) true) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (S.hidingGame (fun m => ProbComp.eval (keyGen m))
            (slotHidingReductionWord commit Q k Control machine c d) false n)
          (S.hidingGame (fun m => ProbComp.eval (keyGen m))
            (slotHidingReductionWord commit Q k Control machine c d) true n) : ℝ) := by
  have hw (b : Bool) := eval_word_slotHiding_eq_uniform S keyGen commit hcommit_eq hvalid
    Q P k Control machine c d hreal n b
  cases hQ : Q n with
  | zero =>
    have h0 (b : Bool) :
        S.hidingGame (fun m => ProbComp.eval (keyGen m))
          (slotHidingReductionWord commit Q k Control machine c d) b n = PMF.pure false := by
      rw [hw b]
      simp [hQ, PMF.bind_const]
    rw [h0 false, h0 true, Game.advantage_self]
    simp
  | succ q =>
    let f (i : ℕ) : ℝ :=
      (Game.succProbability (multiCommitSlotGame S keyGen commit P n false i) : ℝ) -
        Game.succProbability (multiCommitSlotGame S keyGen commit P n true i)
    have hdiff (i : Fin (dyadicSize (q + 1))) :
        (Game.succProbability (if i.val < q + 1 then
            multiCommitSlotGame S keyGen commit P n false i.val else PMF.pure false) : ℝ) -
          Game.succProbability (if i.val < q + 1 then
            multiCommitSlotGame S keyGen commit P n true i.val else PMF.pure false) =
        if i.val < q + 1 then f i.val else 0 := by
      by_cases hi : i.val < q + 1 <;>
        simp only [f, hi, ↓reduceIte, sub_self]
    have hwf := hw false
    have hwt := hw true
    rw [hQ] at hwf hwt
    simp_rw [Experiment.advantage, Game.coe_advantage, eval_typed_slotHiding_eq_uniform,
      hwf, hwt, Game.succProbability_uniform, Fintype.card_fin]
    simp only [NNReal.coe_div, NNReal.coe_sum, NNReal.coe_natCast, ← sub_div,
      ← Finset.sum_sub_distrib, hdiff]
    have heq := congrArg abs (mul_uniform_eq_padded_ite (q + 1) (dyadicSize (q + 1))
      (Nat.succ_pos q) (lt_dyadicSize _).le f)
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at heq
    simpa only [f] using heq

/-! ### Concrete and asymptotic word-level multi-commitment hiding -/

/-- Exact dyadic-scaled word-level adaptive multi-commitment hiding identity for any `Q n`-query
`WordMultiCommitAdversary` realized by `(machine, c, d)`. -/
theorem advantage_multiCommitWordGame_eq {Key : Type} (S : CommitmentScheme Key)
    (keyGen : ℕ → ProbComp Key)
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (hcommit_eq : ∀ n k m, ProbComp.eval (commit n (S.encodeKey k) m) = S.commitDist n k m)
    (hvalid : ∀ k m, S.ValidMessage k m)
    (Q : ℕ → ℕ) (P : WordMultiCommitAdversary)
    (k : ℕ) (Control : Type) (machine : MultiTapePTM k Bool Control Unit) (c d : ℕ)
    (hreal : ∀ (n : ℕ) (ckWord : List Bool) (Store : Type)
      (oracle : Unit × List Bool → StateT Store PMF (List Bool)) (s : Store),
      ProbOracleComp.runWith oracle (encBool <$> P n ckWord) s =
        (BitString.uniformList (c * ((encProd encUnary encBits (n, ckWord)).length + 1) ^ d)).bind
          fun coins => ProbOracleComp.runWith oracle
            (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) coins
              (encProd encUnary encBits (n, ckWord))) s)
    (n : ℕ)
    (hQ : ∀ key ∈ (ProbComp.eval (keyGen n)).support,
      (P n (S.encodeKey key)).IsQueryBounded (Q n)) :
    (Game.advantage
        (ProbComp.eval (multiCommitWordGame S keyGen commit P false n))
        (ProbComp.eval (multiCommitWordGame S keyGen commit P true n)) : ℝ) =
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (S.hidingGame (fun m => ProbComp.eval (keyGen m))
            (slotHidingReductionWord commit Q k Control machine c d) false n)
          (S.hidingGame (fun m => ProbComp.eval (keyGen m))
            (slotHidingReductionWord commit Q k Control machine c d) true n) : ℝ) := by
  have hgame (b : Bool) :
      ProbComp.eval (multiCommitWordGame S keyGen commit P b n) =
        ProbComp.eval (multiCommitExperiment (typedCommitmentScheme S keyGen commit n)
          (P.toTyped S n) b) := by
    cases b <;>
      simp only [multiCommitWordGame, multiCommitExperiment, typedCommitmentScheme,
        WordMultiCommitAdversary.toTyped, Scheme.commitment, ProbOracleComp.run_simulate,
        ProbOracleComp.run_query, MessagePair.select_false, MessagePair.select_true,
        Bool.false_eq_true, ↓reduceIte]
  have hQt : ∀ key ∈ (typedCommitmentScheme S keyGen commit n).keyGen.eval.support,
      (P.toTyped S n key).IsQueryBounded (Q n) := fun key hkey =>
    ProbOracleComp.IsQueryBounded.simulate
      (fun req : Unit × List Bool =>
        ProbOracleComp.IsQueryBounded.query
          (spec := fun _ : MessagePair (List Bool) => List Bool)
          ⟨undelimit req.2, dropDelimited req.2⟩)
      (hQ key hkey)
  have hbase :
      (Experiment.advantage
        (multiCommitExperiment (typedCommitmentScheme S keyGen commit n) (P.toTyped S n) false)
        (multiCommitExperiment (typedCommitmentScheme S keyGen commit n) (P.toTyped S n) true) :
          ℝ) =
      ((Q n : ℕ) : ℝ) *
        (Experiment.advantage
          ((typedCommitmentScheme S keyGen commit n).hidingExperiment
            (slotHidingReduction (typedCommitmentScheme S keyGen commit n) [] (Q n)
              (P.toTyped S n)) false)
          ((typedCommitmentScheme S keyGen commit n).hidingExperiment
            (slotHidingReduction (typedCommitmentScheme S keyGen commit n) [] (Q n)
              (P.toTyped S n)) true) : ℝ) := by
    exact_mod_cast adaptiveMultiCommit_hiding_eq (typedCommitmentScheme S keyGen commit n) []
      (P.toTyped S n) hQt
  rw [hgame false, hgame true]
  exact hbase.trans (advantage_hidingGame_slotHidingReductionWord_eq S keyGen commit
    hcommit_eq hvalid [] Q P k Control machine c d hreal n)

/-- Asymptotic adaptive multi-commitment hiding step: if `S` satisfies
`CommitmentScheme.ComputationalHiding` ([BonehShoup2023], Section 8.12, Definition 8.8, p. 344)
with a strict-PPT commitment sampler `commit` and unrestricted message validity, then every
uniform strict oracle-PPT `WordMultiCommitAdversary` making at most `Q n` queries (for unary
polynomial-time `Q`) has negligible advantage in `multiCommitWordGame`. -/
theorem negligible_multiCommitWordGame_of_hiding {Key : Type} (S : CommitmentScheme Key)
    (keyGen : ℕ → ProbComp Key)
    (commit : ℕ → List Bool → List Bool → ProbComp (List Bool × List Bool))
    (hcommit_ppt : IsPPTOn encWordCommitInput (encProd encBits encBits)
      (fun p => commit p.1 p.2.1 p.2.2))
    (hcommit_eq : ∀ n k m, ProbComp.eval (commit n (S.encodeKey k) m) = S.commitDist n k m)
    (hvalid : ∀ k m, S.ValidMessage k m)
    (hhide : S.ComputationalHiding (fun n => ProbComp.eval (keyGen n)))
    {Q : ℕ → ℕ} (hQ_poly : ComputableInPolyTime Q encUnary encUnary)
    (P : WordMultiCommitAdversary) (hP : IsOraclePPT encBool P)
    (hQ : ∀ n, ∀ key ∈ (ProbComp.eval (keyGen n)).support,
      (P n (S.encodeKey key)).IsQueryBounded (Q n)) :
    Negligible fun n =>
      Game.advantage
        (ProbComp.eval (multiCommitWordGame S keyGen commit P false n))
        (ProbComp.eval (multiCommitWordGame S keyGen commit P true n)) := by
  obtain ⟨k, Control, hfin, machine, c, d, _, hreal⟩ := hP.on.exists_savedCoins
  let := hfin
  have hsingle := hhide (slotHidingReductionWord commit Q k Control machine c d)
    (isPPT_slotHidingReductionWord hcommit_ppt hQ_poly k Control machine c d)
  have hle : ∀ n,
      (Game.advantage
        (ProbComp.eval (multiCommitWordGame S keyGen commit P false n))
        (ProbComp.eval (multiCommitWordGame S keyGen commit P true n)) : ℝ) ≤
      ((dyadicSize (Q n) : ℕ) : ℝ) *
        (Game.advantage
          (S.hidingGame (fun m => ProbComp.eval (keyGen m))
            (slotHidingReductionWord commit Q k Control machine c d) false n)
          (S.hidingGame (fun m => ProbComp.eval (keyGen m))
            (slotHidingReductionWord commit Q k Control machine c d) true n) : ℝ) :=
    fun n => (advantage_multiCommitWordGame_eq S keyGen commit hcommit_eq hvalid Q P
      k Control machine c d (fun m w => hreal (m, w)) n (hQ n)).le
  negligible using hle

end Cslib.Crypto.Commitment
