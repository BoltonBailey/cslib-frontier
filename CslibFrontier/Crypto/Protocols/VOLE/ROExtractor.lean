/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FAEST.Conversion
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import CslibFrontier.Languages.Probabilistic.RandomOracle.Sum
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.SuppCases

/-!
# Straight-line ROM VOLE-in-the-head leaf extraction

This module formalizes straight-line knowledge extraction in the classical random oracle model
(ROM) for flat all-but-one `2 ^ d`-leaf (one-repetition, `µ = 1`) `leaf_hash::shake`-style
VOLE-in-the-head vector commitments, together with an adaptive multi-verify bound and a shared
verify-gated handler soundness-transfer interface.

## Protocol model and extraction mechanism

* **Two-channel ROM (`VOLEITHROSpec`)**: a leaf commitment oracle `H_leaf(k, iv, idx) ↦ (sd, com)`
  ([BaumEtAl2023FAEST], v1.0 `H0` (`SHAKE`) leaf commitments; `faest-arch-opt` `leaf_hash::shake`)
  paired with a Fiat–Shamir challenge oracle `H_FS(stmt, iv, coms, d_corr, preMsg) ↦ Δ`
  (`FSQuery`). Including `d_corr` and `preMsg` inside `H_FS` binds `w* = d_corr + u` and `preMsg`
  before `Δ` is drawn, matching [BaumBMRS2023Eprint] and [BaumEtAl2026FAEST].
* **`FAEST.Conversion` reconstruction**: verifying the `2 ^ d - 1` opened indices `pIdx = i ^^^ Δ`
  (`collectOpenRows`) produces `FAEST.verifierRows`, so `FAEST.convertExpandedRows` satisfies
  `FAEST.convertExpandedRows_correlation` ([BaumEtAl2026FAEST], Section 5.4, Figure 5.6 /
  Proposition 5.2) whenever the prover's `H_leaf` queries uniquely determine all `2 ^ d` leaves.
* **Zero-rewinding extraction (`extractWitnessFromTrace`)**: reading only the `H_leaf` query trace
  recorded *prior* to running verification recovers all `2 ^ d` leaves and `u`, yielding the witness
  `decWit (d_corr + u)` straight-line. Using a two-channel sticky bad-state handler
  (`voleithStickyMemoize`) via `ProbOracleComp.toOuterMeasure_runWith_le_of_good` (`Flag`),
  extraction failure across a single proof or an adaptive `m`-call verification oracle is bounded by
  `Q_leaf * (Q_leaf + 2 ^ d * Q_FS) / 2 ^ comLen + Q_FS * ε_rel`.
* **Verify-gated handler transfer (`VerifyGatedBridge`)**: `verifyGatedHandlerProg`,
  `verifyGatedHandler`, and `toOuterMeasure_runWith_verifyGatedHandler_le`
  package adaptive ROM verification gating (including dependent reply types, state-dependent
  `Option`-gated verification with non-verified bypasses, and per-request verification costs) so
  downstream protocol bridges (such as `AnonymousToken.ROBridge` and
  `AnonymousToken.DraftROBridge`) can transfer acceptance predicates to extracted-witness
  continuations without exposing internal sticky-flag state.

## Main definitions

* `LeafQuery`, `LeafOutput`, `FSQuery`, `VOLEITHProof`, `VOLEITHROSpec`, `LeafTrace`, `FSTrace`,
  `VOLEITHTraceState`: two-channel lazy ROM interface and traces.
* `voleithMemoizeProg`, `voleithMemoize`, `collectOpenRows`, `voleithVerifyROM`,
  `honestCommitLeaves`, `voleithProveLeafFS`, `voleithProveROM`, `voleithHonestGame`: lazy
  two-channel verifier and honest prover.
* `extractLeafFromTrace`, `extractRowsFromTrace`, `extractVOLEFromTrace`, `extractWitnessFromTrace`:
  straight-line witness extraction from `H_leaf` query logs.
* `voleithKSBound`, `VOLEITHSoundnessError`, `voleithKSFailurePMF`, `voleithMultiVerifyHandler`,
  `verifyGatedHandlerProg`, `verifyGatedHandler`: concrete error bound, multi-verify oracle, and
  verify-gated oracle handler.

## Main results

* `isCostBounded_leaf_voleithVerifyROM`, `isCostBounded_fs_voleithVerifyROM`,
  `isCostBounded_leaf_voleithProveLeafFS`, `isCostBounded_fs_voleithProveLeafFS`: exact prover and
  verifier RO query budgets.
* `voleithProveLeafFS_verify_of_fresh`, `voleithHonestGame_eq_pure_true`: honest completeness in the
  two-channel ROM.
* `voleithKnowledgeSoundness_bound`: bounded conditional single-proof extraction error bound.
* `voleithMultiVerifyROM_sound_bound`: bounded conditional adaptive multi-verify extraction bound.
* `verifyGatedHandlerProg_eval`, `runWith_verifyGatedHandler_liftRight`,
  `toOuterMeasure_runWith_verifyGatedHandler_le`: executable-to-PMF equivalence and verify-gated
  acceptance transfer.

## Scope and gaps

* Bounded conditional step toward #7068 (#4987): models a single-repetition flat `2 ^ d`-leaf
  `leaf_hash::shake` commitment taking `VOLEITHSoundnessError` (`ε_rel`) as a hypothesis;
  multi-tree BAVC (`T_open`, grinding bits), full `VOLEHash`/`ZKHash` reductions (#4987),
  ideal-cipher AES-CTR extraction, and multi-tape TM / Word-RAM `IsPPT`/`IsOraclePPT` efficiency
  certificates remain open under #7068. All reductions are explicit `ProbComp`/`ProbOracleComp`
  programs with query-cost bounds, not Word-RAM or Turing-machine time bounds.

## References

* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head* (full version, ePrint 2023/996)][BaumBMRS2023Eprint], Section 4 (Lemma 4,
  pp. 19–20, specialised here to one challenge round and RO leaf commitments).
* [C. Baum et al., *FAEST: Algorithm Specifications*, version 1.0][BaumEtAl2023FAEST]: `H0`
  (`SHAKE`) leaf hashing.
* [C. Baum et al., *FAEST v3: Algorithm Specifications*, version 3.0][BaumEtAl2026FAEST],
  Section 5.4 (Figure 5.6 / Proposition 5.2) and Section 5.5 (Figure 5.7).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.FAEST
open scoped BigOperators ENNReal NNReal
/-! ### Two-Channel `leaf_hash::shake` ROM Interface and `FAEST.Conversion` Extraction -/

section ROProtocol

/-- Input query `(k, iv, idx)` to the `leaf_hash::shake`-style random oracle `H_leaf`. -/
structure LeafQuery (d : ℕ) (Seed IV : Type) where
  /-- Leaf root seed key `k_idx`. -/
  seed : Seed
  /-- Proof initialization vector `iv`. -/
  iv : IV
  /-- Leaf index `idx : Fin (2 ^ d)`. -/
  index : Fin (2 ^ d)
  deriving DecidableEq

/-- Output `(sd, com)` of `H_leaf(k, iv, idx)`. -/
structure LeafOutput (sdLen comLen : ℕ) where
  /-- Expanded leaf seed bits `sd_idx`. -/
  seedOut : BitString sdLen
  /-- Leaf commitment digest `com_idx`. -/
  com : BitString comLen
  deriving DecidableEq

/-- Reorder `LeafOutput sdLen comLen` so the commitment digest is the first coordinate. -/
private def leafOutputEquiv (sdLen comLen : ℕ) :
    LeafOutput sdLen comLen ≃ BitString comLen × BitString sdLen where
  toFun out := (out.com, out.seedOut)
  invFun p := ⟨p.2, p.1⟩
  left_inv out := by cases out; rfl
  right_inv p := by cases p; rfl

instance (sdLen comLen : ℕ) : Fintype (LeafOutput sdLen comLen) :=
  Fintype.ofEquiv (BitString comLen × BitString sdLen)
    { toFun := fun p => ⟨p.2, p.1⟩
      invFun := fun out => (out.com, out.seedOut)
      left_inv := fun p => by cases p; rfl
      right_inv := fun out => by cases out; rfl }

instance (sdLen comLen : ℕ) : Nonempty (LeafOutput sdLen comLen) :=
  ⟨⟨0, 0⟩⟩

/-- Input query to the Fiat–Shamir oracle `H_FS`, hashing `(stmt, iv, coms, dCorr, preMsg)` before
drawing challenge `Δ`. -/
structure FSQuery (d comLen rowLen : ℕ) (Stmt IV PreMsg : Type) where
  /-- Public instance statement. -/
  stmt : Stmt
  /-- Proof initialization vector `iv`. -/
  iv : IV
  /-- Committed leaf digests `coms`. -/
  coms : Fin (2 ^ d) → BitString comLen
  /-- Witness correction `d_corr` binding `w* = decWit (dCorr + u)` prior to `Δ`. -/
  dCorr : BitString rowLen
  /-- Any pre-challenge check commitments fixed prior to `Δ`. -/
  preMsg : PreMsg
  deriving DecidableEq

/-- Combined non-interactive `leaf_hash::shake` VOLEitH proof. -/
structure VOLEITHProof (d comLen rowLen : ℕ) (Seed IV PreMsg : Type) where
  /-- Proof initialization vector `iv`. -/
  iv : IV
  /-- Leaf commitments `coms`. -/
  coms : Fin (2 ^ d) → BitString comLen
  /-- Witness correction `d_corr`. -/
  dCorr : BitString rowLen
  /-- Pre-challenge check message. -/
  preMsg : PreMsg
  /-- Opened keys `k_idx` (checked by verifier for all `idx ≠ Δ`). -/
  openKeys : Fin (2 ^ d) → Seed
  deriving DecidableEq

/-- Leaf random-oracle specification `H_leaf`. -/
abbrev VOLEITHLeafSpec (d sdLen comLen : ℕ) (Seed IV : Type) :
    OracleSpec (LeafQuery d Seed IV) :=
  fun _ => LeafOutput sdLen comLen

/-- Fiat–Shamir random-oracle specification `H_FS`. -/
abbrev VOLEITHFSSpec (d comLen rowLen : ℕ) (Stmt IV PreMsg Chal : Type) :
    OracleSpec (FSQuery d comLen rowLen Stmt IV PreMsg) :=
  fun _ => Chal

/-- Two-channel VOLEitH ROM oracle specification: leaf oracle on `Sum.inl`, Fiat–Shamir oracle on
`Sum.inr`. -/
abbrev VOLEITHROSpec (d sdLen comLen rowLen : ℕ) (Stmt Seed IV PreMsg Chal : Type) :=
  VOLEITHLeafSpec d sdLen comLen Seed IV ⊕ₒ VOLEITHFSSpec d comLen rowLen Stmt IV PreMsg Chal

/-- Association-list trace recorded by `H_leaf`. -/
abbrev LeafTrace (d sdLen comLen : ℕ) (Seed IV : Type) :=
  List (LeafQuery d Seed IV × LeafOutput sdLen comLen)

/-- Association-list trace recorded by `H_FS`. -/
abbrev FSTrace (d comLen rowLen : ℕ) (Stmt IV PreMsg Chal : Type) :=
  List (FSQuery d comLen rowLen Stmt IV PreMsg × Chal)

/-- Combined two-channel lazy ROM trace `(tr_leaf, tr_FS)`. -/
abbrev VOLEITHTraceState (d sdLen comLen rowLen : ℕ) (Stmt Seed IV PreMsg Chal : Type) :=
  LeafTrace d sdLen comLen Seed IV × FSTrace d comLen rowLen Stmt IV PreMsg Chal

/-- Extract the Fiat–Shamir query corresponding to `(stmt, prf)`. -/
@[expose] def VOLEITHProof.fsQuery {d comLen rowLen : ℕ} {Stmt Seed IV PreMsg : Type}
    (stmt : Stmt) (prf : VOLEITHProof d comLen rowLen Seed IV PreMsg) :
    FSQuery d comLen rowLen Stmt IV PreMsg :=
  ⟨stmt, prf.iv, prf.coms, prf.dCorr, prf.preMsg⟩

/-- Query-cost indicator charging `1` per `H_leaf` query (`0` on `H_FS`). -/
@[expose] def voleithLeafCost {d : ℕ} {comLen rowLen : ℕ} {Stmt Seed IV PreMsg : Type} :
    LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg → ℕ
  | .inl _ => 1
  | .inr _ => 0

/-- Query-cost indicator charging `1` per `H_FS` query (`0` on `H_leaf`). -/
@[expose] def voleithFSCost {d : ℕ} {comLen rowLen : ℕ} {Stmt Seed IV PreMsg : Type} :
    LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Two-channel association-list memoizer inside `ProbComp`, evaluating to
`RandomOracle.memoizeSum`. -/
@[expose] noncomputable def voleithMemoizeProg {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal : Type}
    [BEq (LeafQuery d Seed IV)] [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [Fintype Chal] [Nonempty Chal] :
    (q : LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg) →
      StateT (VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) ProbComp
        (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal q) :=
  OracleComp.sumHandler
    (fun q => RandomOracle.zoomStateT Prod.fst (fun st tr₁ => (tr₁, st.2))
      (Cslib.memoize (fun _ => ProbComp.uniform (LeafOutput sdLen comLen)) q))
    (fun q => RandomOracle.zoomStateT Prod.snd (fun st tr₂ => (st.1, tr₂))
      (Cslib.memoize (fun _ => ProbComp.uniform Chal) q))

/-- PMF-level two-channel lazy random-oracle handler for `VOLEITHROSpec`. -/
@[expose] noncomputable def voleithMemoize {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal : Type}
    [BEq (LeafQuery d Seed IV)] [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [Fintype Chal] [Nonempty Chal] :
    (q : LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg) →
      StateT (VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) PMF
        (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal q) :=
  RandomOracle.memoizeSum
    (fun _ : LeafQuery d Seed IV => PMF.uniformOfFintype (LeafOutput sdLen comLen))
    (fun _ : FSQuery d comLen rowLen Stmt IV PreMsg => PMF.uniformOfFintype Chal)


/-- Evaluating `voleithMemoizeProg` in `PMF` equals `voleithMemoize`. -/
theorem eval_voleithMemoizeProg {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal : Type}
    [BEq (LeafQuery d Seed IV)] [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (q : LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg)
    (st : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) :
    ProbComp.eval (voleithMemoizeProg q st) = voleithMemoize q st := by
  rcases st with ⟨tr₁, tr₂⟩
  rcases q with q | q <;>
    simp only [voleithMemoizeProg, voleithMemoize, OracleComp.sumHandler,
      RandomOracle.memoizeSum_inl, RandomOracle.memoizeSum_inr,
      RandomOracle.eval_zoomStateT_memoize, ProbComp.eval_uniform]


/-- Query `H_leaf` for indices `i = 1, ..., k - 1` (`vIdx ≠ 0`) at prover positions
`pIdx = FAEST.xorIndex i hidden`, matching `FAEST.verifierRows` (`0` at position `0`). -/
@[expose] def collectOpenRows {d sdLen comLen rowLen : ℕ} {Seed IV : Type}
    (expand : BitString sdLen → BitString rowLen)
    (iv : IV) (openKeys : Fin (2 ^ d) → Seed) (coms : Fin (2 ^ d) → BitString comLen)
    (hidden : Fin (2 ^ d)) :
    (k : ℕ) → k ≤ 2 ^ d →
    OracleComp (VOLEITHLeafSpec d sdLen comLen Seed IV) (Option (Fin (2 ^ d) → BitString rowLen))
  | 0, _ => pure (some (fun _ => 0))
  | k + 1, hk => do
    let vIdx : Fin (2 ^ d) := ⟨k, hk⟩
    let rest ← collectOpenRows expand iv openKeys coms hidden k (Nat.le_of_lt hk)
    if vIdx = 0 then
      pure rest
    else do
      let pIdx := FAEST.xorIndex vIdx hidden
      let out ← OracleComp.query ⟨openKeys pIdx, iv, pIdx⟩
      if out.com = coms pIdx then
        pure (rest.map fun rows => Function.update rows vIdx (expand out.seedOut))
      else
        pure none

private theorem isCostBounded_collectOpenRows {d sdLen comLen rowLen : ℕ} {Seed IV : Type}
    (expand : BitString sdLen → BitString rowLen)
    (iv : IV) (openKeys : Fin (2 ^ d) → Seed) (coms : Fin (2 ^ d) → BitString comLen)
    (hidden : Fin (2 ^ d)) (k : ℕ) (hk : k ≤ 2 ^ d) :
    (collectOpenRows expand iv openKeys coms hidden k hk).IsQueryBounded (k - 1) := by
  induction k with
  | zero => exact IsCostBounded.pure _ 0
  | succ k ih =>
    unfold collectOpenRows
    by_cases hk0 : (⟨k, hk⟩ : Fin (2 ^ d)) = 0
    · obtain rfl : k = 0 := congrArg Fin.val hk0
      simpa only [Nat.zero_sub, hk0, ↓reduceIte] using (ih (Nat.le_of_lt hk)).bind_pure
    · have hkne : k ≠ 0 := fun h => hk0 (Fin.ext h)
      rw [show k + 1 - 1 = (k - 1) + 1 by omega]
      refine (ih (Nat.le_of_lt hk)).bind fun rest => ?_
      simp only [hk0, ↓reduceIte]
      refine (IsCostBounded.query
        (spec := VOLEITHLeafSpec d sdLen comLen Seed IV) _).bind_zero_right fun out => ?_
      split_ifs <;> exact .pure _ 0


/-- VOLEitH verifier in the two-channel ROM (`VOLEITHROSpec`): queries `H_FS` on `prf.fsQuery stmt`
to draw `Δ`, opens the `2 ^ d - 1` non-hidden leaves via `collectOpenRows`, runs
`FAEST.convertExpandedRows` to compute `qCols`, and evaluates `checkRel`. -/
@[expose] def voleithVerifyROM {d sdLen comLen rowLen : ℕ} {Stmt Seed IV PreMsg Chal : Type}
    (expand : BitString sdLen → BitString rowLen)
    (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (stmt : Stmt) (prf : VOLEITHProof d comLen rowLen Seed IV PreMsg) :
    ProbOracleComp (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) Bool := do
  let delta ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftRight (spec₁ := VOLEITHLeafSpec d sdLen comLen Seed IV)
      (OracleComp.query (prf.fsQuery stmt)))
  let hidden := chalToIdx delta
  let vRows ← OracleComp.liftRight (spec₁ := unifSpec)
    (OracleComp.liftLeft (spec₂ := VOLEITHFSSpec d comLen rowLen Stmt IV PreMsg Chal)
      (collectOpenRows expand prf.iv prf.openKeys prf.coms hidden (2 ^ d) le_rfl))
  match vRows with
  | none => return false
  | some rows =>
    let qCols := (FAEST.convertExpandedRows d rows).columns
    return checkRel stmt qCols prf.dCorr prf.preMsg delta

theorem isCostBounded_leaf_voleithVerifyROM {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal : Type}
    (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (stmt : Stmt) (prf : VOLEITHProof d comLen rowLen Seed IV PreMsg) :
    IsCostBounded (Sum.elim (fun _ => 0) (voleithLeafCost (Stmt := Stmt) (PreMsg := PreMsg)))
      (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt prf) (2 ^ d - 1) := by
  unfold voleithVerifyROM
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl) _)
    (fun _ => le_rfl)).bind_zero_left fun delta =>
    (IsCostBounded.liftRight
      ((isCostBounded_collectOpenRows expand prf.iv prf.openKeys prf.coms _ (2 ^ d)
        le_rfl).liftLeft fun _ => le_rfl)
      (fun _ => le_rfl)).bind_zero_right fun vRows => by
      cases vRows <;> exact .pure _ 0

theorem isCostBounded_fs_voleithVerifyROM {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal : Type}
    (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (stmt : Stmt) (prf : VOLEITHProof d comLen rowLen Seed IV PreMsg) :
    IsCostBounded (Sum.elim (fun _ => 0) (voleithFSCost (Stmt := Stmt) (PreMsg := PreMsg)))
      (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt prf) 1 := by
  unfold voleithVerifyROM
  refine (IsCostBounded.liftRight
    (IsCostBounded.liftRight (IsCostBounded.query _) fun _ => le_rfl)
    (fun _ => le_rfl)).bind_zero_right fun delta =>
    (IsCostBounded.liftRight
      (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
      (fun _ => le_rfl)).bind_zero_left fun vRows => by
      cases vRows <;> exact .pure _ 0

/-- Look up a `leaf_hash::shake` leaf query `(k, iv, idx) ↦ (sd, com)` in `tr_leaf` matching
`iv`, `idx`, and target commitment `coms idx`. -/
@[expose] def extractLeafFromTrace {d sdLen comLen : ℕ} {Seed IV : Type} [DecidableEq IV]
    (tr : LeafTrace d sdLen comLen Seed IV) (iv : IV)
    (coms : Fin (2 ^ d) → BitString comLen) (idx : Fin (2 ^ d)) :
    Option (Seed × BitString sdLen) :=
  (tr.find? fun e => decide (e.1.iv = iv ∧ e.1.index = idx ∧ e.2.com = coms idx)).map
    fun e => (e.1.seed, e.2.seedOut)

/-- Straight-line extraction of all `2 ^ d` expanded VOLE rows from `tr_leaf` using `expand`,
defaulting unqueried leaves to `0`. -/
@[expose] def extractRowsFromTrace {d sdLen comLen rowLen : ℕ} {Seed IV : Type} [DecidableEq IV]
    (expand : BitString sdLen → BitString rowLen)
    (tr : LeafTrace d sdLen comLen Seed IV) (iv : IV)
    (coms : Fin (2 ^ d) → BitString comLen) :
    Fin (2 ^ d) → BitString rowLen :=
  fun idx => (extractLeafFromTrace tr iv coms idx).elim 0 (fun p => expand p.2)

/-- Straight-line extraction of the binary VOLE `(u, v₀, ..., v_{d-1})` conversion from
`tr_leaf` using `FAEST.convertExpandedRows`. -/
@[expose] def extractVOLEFromTrace {d sdLen comLen rowLen : ℕ} {Seed IV : Type} [DecidableEq IV]
    (expand : BitString sdLen → BitString rowLen)
    (tr : LeafTrace d sdLen comLen Seed IV) (iv : IV)
    (coms : Fin (2 ^ d) → BitString comLen) :
    FAEST.Conversion d rowLen :=
  FAEST.convertExpandedRows d (extractRowsFromTrace expand tr iv coms)

/-- Zero-rewinding straight-line witness extractor: reads ONLY `tr_leaf` and `prf`, recovering
`decWit (prf.dCorr + u)`. -/
@[expose] def extractWitnessFromTrace {d sdLen comLen rowLen : ℕ} {Seed IV PreMsg Wit : Type}
    [DecidableEq IV]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → Wit)
    (tr : LeafTrace d sdLen comLen Seed IV) (prf : VOLEITHProof d comLen rowLen Seed IV PreMsg) :
    Wit :=
  decWit (prf.dCorr + (extractVOLEFromTrace expand tr prf.iv prf.coms).u)


private theorem xorIndex_ne_right {d : ℕ} {i hidden : Fin (2 ^ d)} (hi : i ≠ 0) :
    FAEST.xorIndex i hidden ≠ hidden := by
  intro h
  apply hi
  apply Fin.ext
  have hv : i.val ^^^ hidden.val = hidden.val := congrArg Fin.val h
  calc
    i.val = (i.val ^^^ hidden.val) ^^^ hidden.val := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = hidden.val ^^^ hidden.val := by rw [hv]
    _ = 0 := Nat.xor_self _

/-- When every non-hidden leaf `(openKeys idx, iv, idx)` is already memoized in `tr₁` with the
matching commitment `coms idx` and expanded row `rows idx`, `collectOpenRows` hits only the leaf
cache and returns `FAEST.verifierRows rows hidden` without modifying the ROM trace. -/
private theorem collectOpenRows_of_trace {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal : Type}
    [BEq (LeafQuery d Seed IV)] [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (iv : IV) (openKeys : Fin (2 ^ d) → Seed) (coms : Fin (2 ^ d) → BitString comLen)
    (rows : Fin (2 ^ d) → BitString rowLen) (hidden : Fin (2 ^ d))
    (tr₁ : LeafTrace d sdLen comLen Seed IV) (tr₂ : FSTrace d comLen rowLen Stmt IV PreMsg Chal)
    (htr : ∀ idx : Fin (2 ^ d), idx ≠ hidden →
      ∃ out, tr₁.lookup ⟨openKeys idx, iv, idx⟩ = some out ∧
        out.com = coms idx ∧ expand out.seedOut = rows idx) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ d),
      (OracleComp.interpret
        (voleithMemoize (d := d) (sdLen := sdLen) (comLen := comLen) (rowLen := rowLen)
          (Stmt := Stmt) (Seed := Seed) (IV := IV) (PreMsg := PreMsg) (Chal := Chal))
        (OracleComp.liftLeft (spec₂ := VOLEITHFSSpec d comLen rowLen Stmt IV PreMsg Chal)
          (collectOpenRows expand iv openKeys coms hidden k hk))).run (tr₁, tr₂) =
        PMF.pure
          (some (fun i : Fin (2 ^ d) =>
            if (i : ℕ) < k then FAEST.verifierRows rows hidden i else 0),
            (tr₁, tr₂)) := by
  intro k hk
  induction k with
  | zero =>
    simp [collectOpenRows, OracleComp.liftLeft_pure, PMF.monad_pure_eq_pure]
  | succ k ih =>
    unfold collectOpenRows
    rw [OracleComp.liftLeft_bind, OracleComp.run_interpret_bind, ih (Nat.le_of_lt hk),
      PMF.monad_bind_eq_bind, PMF.pure_bind]
    by_cases hk0 : (⟨k, hk⟩ : Fin (2 ^ d)) = 0
    · obtain rfl : k = 0 := congrArg Fin.val hk0
      simp only [hk0, ↓reduceIte, OracleComp.liftLeft_pure, interp_norm, pmf_norm]
      refine congrArg (fun f => PMF.pure (some f, (tr₁, tr₂))) (funext fun i => ?_)
      by_cases hi : (i : ℕ) < 1
      · obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
        simp [FAEST.verifierRows]
      · simp [hi]
    · simp only [hk0, ↓reduceIte, OracleComp.liftLeft_bind, OracleComp.liftLeft_query,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
        voleithMemoize, RandomOracle.memoizeSum_inl]
      set pIdx := FAEST.xorIndex ⟨k, hk⟩ hidden
      obtain ⟨out, hlook, hcom, hrow⟩ := htr pIdx (xorIndex_ne_right hk0)
      rw [Cslib.memoize_of_some _ _ _ out hlook]
      simp only [hcom, ↓reduceIte, OracleComp.liftLeft_pure, interp_norm, pmf_norm]
      refine congrArg (fun f => PMF.pure (some f, (tr₁, tr₂))) (funext fun i => ?_)
      by_cases hik : i = ⟨k, hk⟩
      · subst hik
        simp [pIdx, FAEST.verifierRows, hk0, hrow]
      · have : (i : ℕ) ≠ k := Fin.val_ne_of_ne hik
        simp [Function.update, hik, show ((i : ℕ) < k + 1) ↔ ((i : ℕ) < k) by omega]

/-- Query `H_leaf` across all `k` leaves `0, ..., k - 1` under fresh `keys`, returning the
expanded rows `rows` and leaf commitment digests `coms`. -/
@[expose] def honestCommitLeaves {d sdLen comLen rowLen : ℕ} {Seed IV : Type}
    (expand : BitString sdLen → BitString rowLen)
    (iv : IV) (keys : Fin (2 ^ d) → Seed) :
    (k : ℕ) → k ≤ 2 ^ d →
    OracleComp (VOLEITHLeafSpec d sdLen comLen Seed IV)
      ((Fin (2 ^ d) → BitString rowLen) × (Fin (2 ^ d) → BitString comLen))
  | 0, _ => pure (fun _ => 0, fun _ => 0)
  | k + 1, hk => do
    let (rows, coms) ← honestCommitLeaves expand iv keys k (Nat.le_of_lt hk)
    let idx : Fin (2 ^ d) := ⟨k, hk⟩
    let out ← OracleComp.query ⟨keys idx, iv, idx⟩
    return (Function.update rows idx (expand out.seedOut), Function.update coms idx out.com)

/-- Leaf-and-FS oracle program for the honest `leaf_hash::shake` prover: commits all `2 ^ d` leaves
via `H_leaf`, masks the witness with `conv.u`, queries `H_FS` on `(stmt, iv, coms, dCorr, preMsg)`,
and outputs `openKeys` for all `idx ≠ hidden`. -/
@[expose] def voleithProveLeafFS {d sdLen comLen rowLen : ℕ} {Stmt Seed IV PreMsg Chal Wit : Type}
    (expand : BitString sdLen → BitString rowLen)
    (encWit : Wit → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (mkPreMsg : (Fin d → BitString rowLen) → BitString rowLen → BitString rowLen → PreMsg)
    (defaultSeed : Seed) (iv : IV) (keys : Fin (2 ^ d) → Seed) (stmt : Stmt) (w : Wit) :
    OracleComp (VOLEITHLeafSpec d sdLen comLen Seed IV ⊕ₒ
      VOLEITHFSSpec d comLen rowLen Stmt IV PreMsg Chal)
      (VOLEITHProof d comLen rowLen Seed IV PreMsg) := do
  let (rows, coms) ← OracleComp.liftLeft
    (honestCommitLeaves expand iv keys (2 ^ d) le_rfl)
  let conv := FAEST.convertExpandedRows d rows
  let dCorr := encWit w + conv.u
  let preMsg := mkPreMsg conv.columns conv.u dCorr
  let delta ← OracleComp.liftRight (OracleComp.query ⟨stmt, iv, coms, dCorr, preMsg⟩)
  let hidden := chalToIdx delta
  let openKeys : Fin (2 ^ d) → Seed := fun idx => if idx = hidden then defaultSeed else keys idx
  return ⟨iv, coms, dCorr, preMsg, openKeys⟩

/-- Honest `leaf_hash::shake` prover in `VOLEITHROSpec`. -/
@[expose] def voleithProveROM {d sdLen comLen rowLen : ℕ} {Stmt Seed IV PreMsg Chal Wit : Type}
    (expand : BitString sdLen → BitString rowLen)
    (encWit : Wit → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (mkPreMsg : (Fin d → BitString rowLen) → BitString rowLen → BitString rowLen → PreMsg)
    (defaultSeed : Seed) (iv : IV) (keys : Fin (2 ^ d) → Seed) (stmt : Stmt) (w : Wit) :
    ProbOracleComp (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
      (VOLEITHProof d comLen rowLen Seed IV PreMsg) :=
  OracleComp.liftRight (spec₁ := unifSpec)
    (voleithProveLeafFS expand encWit chalToIdx mkPreMsg defaultSeed iv keys stmt w)


/-- `honestCommitLeaves` makes at most `k` `H_leaf` queries. -/
private theorem isCostBounded_honestCommitLeaves {d sdLen comLen rowLen : ℕ} {Seed IV : Type}
    (expand : BitString sdLen → BitString rowLen) (iv : IV) (keys : Fin (2 ^ d) → Seed) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ d),
      IsCostBounded (fun _ : LeafQuery d Seed IV => 1)
        (honestCommitLeaves (comLen := comLen) expand iv keys k hk) k
  | 0, _ => OracleComp.IsCostBounded.pure _ 0
  | k + 1, hk => by
    unfold honestCommitLeaves
    exact (isCostBounded_honestCommitLeaves expand iv keys k (Nat.le_of_lt hk)).bind fun _ =>
      (OracleComp.IsCostBounded.query (spec := VOLEITHLeafSpec d sdLen comLen Seed IV)
        ⟨keys ⟨k, hk⟩, iv, ⟨k, hk⟩⟩).bind_pure

/-- `voleithProveLeafFS` makes at most `2 ^ d` `H_leaf` queries. -/
theorem isCostBounded_leaf_voleithProveLeafFS {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal Wit : Type}
    (expand : BitString sdLen → BitString rowLen)
    (encWit : Wit → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (mkPreMsg : (Fin d → BitString rowLen) → BitString rowLen → BitString rowLen → PreMsg)
    (defaultSeed : Seed) (iv : IV) (keys : Fin (2 ^ d) → Seed) (stmt : Stmt) (w : Wit) :
    IsCostBounded (voleithLeafCost (Stmt := Stmt) (PreMsg := PreMsg))
      (voleithProveLeafFS expand encWit chalToIdx mkPreMsg defaultSeed iv keys stmt w :
        OracleComp (VOLEITHLeafSpec d sdLen comLen Seed IV ⊕ₒ
          VOLEITHFSSpec d comLen rowLen Stmt IV PreMsg Chal)
          (VOLEITHProof d comLen rowLen Seed IV PreMsg))
      (2 ^ d) :=
  ((isCostBounded_honestCommitLeaves expand iv keys (2 ^ d) le_rfl).liftLeft
    fun _ => le_rfl).bind_zero_right fun _ =>
    (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl) _).bind_pure

/-- `voleithProveLeafFS` makes at most `1` `H_FS` query. -/
theorem isCostBounded_fs_voleithProveLeafFS {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal Wit : Type}
    (expand : BitString sdLen → BitString rowLen)
    (encWit : Wit → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (mkPreMsg : (Fin d → BitString rowLen) → BitString rowLen → BitString rowLen → PreMsg)
    (defaultSeed : Seed) (iv : IV) (keys : Fin (2 ^ d) → Seed) (stmt : Stmt) (w : Wit) :
    IsCostBounded (voleithFSCost (Stmt := Stmt) (PreMsg := PreMsg))
      (voleithProveLeafFS expand encWit chalToIdx mkPreMsg defaultSeed iv keys stmt w :
        OracleComp (VOLEITHLeafSpec d sdLen comLen Seed IV ⊕ₒ
          VOLEITHFSSpec d comLen rowLen Stmt IV PreMsg Chal)
          (VOLEITHProof d comLen rowLen Seed IV PreMsg))
      1 :=
  (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _).bind_zero_left fun _ =>
    (IsCostBounded.liftRight (IsCostBounded.query _) fun _ => le_rfl).bind_pure

/-- Honest prover-then-verifier execution in `VOLEITHROSpec`. -/
@[expose] def voleithHonestGame {d sdLen comLen rowLen : ℕ} {Stmt Seed IV PreMsg Chal Wit : Type}
    (expand : BitString sdLen → BitString rowLen)
    (encWit : Wit → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (mkPreMsg : (Fin d → BitString rowLen) → BitString rowLen → BitString rowLen → PreMsg)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (defaultSeed : Seed) (iv : IV) (keys : Fin (2 ^ d) → Seed) (stmt : Stmt) (w : Wit) :
    ProbOracleComp (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) Bool := do
  let prf ← voleithProveROM expand encWit chalToIdx mkPreMsg defaultSeed iv keys stmt w
  voleithVerifyROM expand chalToIdx checkRel stmt prf

private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨_, _, heq⟩ := List.lookup_eq_some_iff.mp h
  simp [heq.1]

private theorem honestCommitLeaves_trace_invariant {d sdLen comLen rowLen : ℕ}
    {Seed IV : Type} [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    (expand : BitString sdLen → BitString rowLen)
    (iv : IV) (keys : Fin (2 ^ d) → Seed) (tr₁₀ : LeafTrace d sdLen comLen Seed IV)
    (hiv₁₀ : ∀ e ∈ tr₁₀, e.1.iv ≠ iv) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ d)
      (rows : Fin (2 ^ d) → BitString rowLen) (coms : Fin (2 ^ d) → BitString comLen)
      (tr₁ : LeafTrace d sdLen comLen Seed IV),
      ((rows, coms), tr₁) ∈
        ((OracleComp.interpret
          (Cslib.memoize (fun _ : LeafQuery d Seed IV =>
            PMF.uniformOfFintype (LeafOutput sdLen comLen)))
          (honestCommitLeaves expand iv keys k hk)).run tr₁₀).support →
      (∀ idx : Fin (2 ^ d), (idx : ℕ) < k →
        ∃ out, tr₁.lookup ⟨keys idx, iv, idx⟩ = some out ∧
          out.com = coms idx ∧ expand out.seedOut = rows idx) ∧
      (∀ e ∈ tr₁, (e.1.iv = iv ∧ (e.1.index : ℕ) < k) ∨ e ∈ tr₁₀) := by
  intro k
  induction k with
  | zero =>
    intro hk rows coms tr₁ hsupp
    supp_cases hsupp [honestCommitLeaves, interp_norm]
    exact ⟨fun idx hlt => absurd hlt (Nat.not_lt_zero _), fun e he => Or.inr he⟩
  | succ k ih =>
    intro hk rows coms tr₁ hsupp
    unfold honestCommitLeaves at hsupp
    supp_cases hsupp [interp_norm] with ⟨⟨⟨rows₀, coms₀⟩, tr₀⟩, hsupp₀, ⟨out, tr_next⟩, hmem_out,
      ⟨rfl, rfl⟩, rfl⟩
    obtain ⟨hlook₀, hbound₀⟩ := ih (Nat.le_of_lt hk) rows₀ coms₀ tr₀ hsupp₀
    have hnone : tr₀.lookup ⟨keys ⟨k, hk⟩, iv, ⟨k, hk⟩⟩ = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun _ hv => by
        rcases hbound₀ _ (mem_of_lookup_eq_some hv) with ⟨_, hlt⟩ | hmem₁₀
        · simp at hlt
        · exact hiv₁₀ _ hmem₁₀ rfl
    change (out, tr₁) ∈ PMF.support (Cslib.memoize _ _ tr₀) at hmem_out
    rw [Cslib.memoize_of_none _ _ _ hnone] at hmem_out
    supp_cases hmem_out
    refine ⟨fun idx hlt => ?_, fun e he => ?_⟩
    · by_cases hik : idx = ⟨k, hk⟩
      · subst hik
        exact ⟨out, by simp, by simp, by simp⟩
      · obtain ⟨out', hlook', hcom', hrow'⟩ := hlook₀ idx
          ((Nat.lt_succ_iff.mp hlt).lt_of_ne (Fin.val_ne_of_ne hik))
        have hne : (⟨keys idx, iv, idx⟩ : LeafQuery d Seed IV) ≠ ⟨keys ⟨k, hk⟩, iv, ⟨k, hk⟩⟩ :=
          fun heq => hik (congrArg LeafQuery.index heq)
        exact ⟨out', by simp [List.lookup_cons, hlook', beq_false_of_ne hne],
          by simp [Function.update, hik, hcom'], by simp [Function.update, hik, hrow']⟩
    · rcases List.mem_cons.mp he with rfl | he₀
      · exact Or.inl ⟨rfl, Nat.lt_succ_self k⟩
      · exact (hbound₀ e he₀).imp (fun ⟨hiv, hlt⟩ => ⟨hiv, Nat.lt_succ_of_lt hlt⟩) id

/-- Generalized completeness of `voleithProveLeafFS` followed by `voleithVerifyROM` from any ROM
trace `st₀` free of prior queries tagged with `iv`. Every generated proof verifies to `true`
without modifying `st_mid`, and all newly added trace entries carry `iv`. -/
theorem voleithProveLeafFS_verify_of_fresh {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal Wit : Type}
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (encWit : Wit → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (mkPreMsg : (Fin d → BitString rowLen) → BitString rowLen → BitString rowLen → PreMsg)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (defaultSeed : Seed) (iv : IV) (keys : Fin (2 ^ d) → Seed) (stmt : Stmt) (w : Wit)
    (hRel : ∀ (pCols : Fin d → BitString rowLen) (u : BitString rowLen) (delta : Chal),
      checkRel stmt
        (fun j => pCols j + fun k => (BitString.equivFin d).symm (chalToIdx delta) j * u k)
        (encWit w + u) (mkPreMsg pCols u (encWit w + u)) delta = true)
    (st₀ : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
    (hiv₁ : ∀ e ∈ st₀.1, e.1.iv ≠ iv) (hiv₂ : ∀ e ∈ st₀.2, e.1.iv ≠ iv)
    {prf : VOLEITHProof d comLen rowLen Seed IV PreMsg}
    {st_mid : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal}
    (hprove : (prf, st_mid) ∈
      ((OracleComp.interpret
        (voleithMemoize (d := d) (sdLen := sdLen) (comLen := comLen) (rowLen := rowLen)
          (Stmt := Stmt) (Seed := Seed) (IV := IV) (PreMsg := PreMsg) (Chal := Chal))
        (voleithProveLeafFS expand encWit chalToIdx mkPreMsg defaultSeed iv keys stmt w)).run
        st₀).support) :
    ProbOracleComp.runWith
        (voleithMemoize (d := d) (sdLen := sdLen) (comLen := comLen) (rowLen := rowLen)
          (Stmt := Stmt) (Seed := Seed) (IV := IV) (PreMsg := PreMsg) (Chal := Chal))
        (voleithVerifyROM expand chalToIdx checkRel stmt prf) st_mid =
      PMF.pure (true, st_mid) ∧
    (∀ e ∈ st_mid.1, e.1.iv = iv ∨ e ∈ st₀.1) ∧
    (∀ e ∈ st_mid.2, e.1.iv = iv ∨ e ∈ st₀.2) := by
  rcases st₀ with ⟨tr₁₀, tr₂₀⟩
  supp_cases hprove [voleithProveLeafFS, OracleComp.run_interpret_bind,
    OracleComp.run_interpret_query, OracleComp.run_interpret_pure, OracleComp.liftRight_query]
    with ⟨⟨⟨rows, coms⟩, st_leaf⟩, hleaf, ⟨d0, tr₂'⟩, hfs_mem, rfl, rfl⟩
  supp_cases hleaf [voleithMemoize, RandomOracle.run_interpret_memoizeSum_liftLeft] with
    ⟨⟨rc, tr₁⟩, hleaf_supp, rfl, rfl⟩
  supp_cases hfs_mem [voleithMemoize, RandomOracle.memoizeSum_inr] with
    ⟨⟨delta, tr₂_inner⟩, hmemo_fs, rfl, rfl⟩
  obtain ⟨hlook₁, hbound₁⟩ := honestCommitLeaves_trace_invariant expand iv keys tr₁₀ hiv₁
    (2 ^ d) le_rfl rows coms tr₁ hleaf_supp
  let q_fs : FSQuery d comLen rowLen Stmt IV PreMsg :=
    ⟨stmt, iv, coms, encWit w + (FAEST.convertExpandedRows d rows).u,
      mkPreMsg (FAEST.convertExpandedRows d rows).columns
        (FAEST.convertExpandedRows d rows).u
        (encWit w + (FAEST.convertExpandedRows d rows).u)⟩
  have hnone₂ : tr₂₀.lookup q_fs = none :=
    Option.eq_none_iff_forall_ne_some.mpr fun _ hv => hiv₂ _ (mem_of_lookup_eq_some hv) rfl
  rw [Cslib.memoize_of_none _ _ _ hnone₂] at hmemo_fs
  supp_cases hmemo_fs
  refine ⟨?_, fun e he => (hbound₁ e he).imp And.left id,
    fun e he => (List.mem_cons.mp he).imp (fun h => by subst h; rfl) id⟩
  have hcollect := collectOpenRows_of_trace (Stmt := Stmt) (PreMsg := PreMsg) (Chal := Chal)
    expand iv (fun idx => if idx = chalToIdx delta then defaultSeed else keys idx) coms rows
    (chalToIdx delta) tr₁ ((q_fs, delta) :: tr₂₀)
    (fun idx hne => by simpa only [hne, ↓reduceIte] using hlook₁ idx idx.isLt) (2 ^ d) le_rfl
  have hfs_hit :
      voleithMemoize (d := d) (sdLen := sdLen) (comLen := comLen) (rowLen := rowLen)
        (Stmt := Stmt) (Seed := Seed) (IV := IV) (PreMsg := PreMsg) (Chal := Chal)
        (.inr q_fs) (tr₁, (q_fs, delta) :: tr₂₀) =
        PMF.pure (delta, (tr₁, (q_fs, delta) :: tr₂₀)) := by
    simp [voleithMemoize, RandomOracle.memoizeSum_inr, Cslib.memoize]
  dsimp only
  simp only [voleithVerifyROM, VOLEITHProof.fsQuery, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_liftRight, OracleComp.runWith_eq_run_interpret]
  simp only [OracleComp.run_interpret_query, OracleComp.liftRight_query]
  rw [hfs_hit, PMF.pure_bind, hcollect, PMF.pure_bind]
  simp only [Fin.isLt, ↓reduceIte, ProbOracleComp.runWith_pure,
    funext (FAEST.convertExpandedRows_correlation rows (chalToIdx delta)),
    hRel (FAEST.convertExpandedRows d rows).columns (FAEST.convertExpandedRows d rows).u delta]

/-- Exact completeness of the `leaf_hash::shake` VOLEitH protocol in the two-channel lazy ROM:
running the honest prover and verifier against `voleithMemoize` from an empty trace accepts with
probability `1`. -/
theorem voleithHonestGame_eq_pure_true {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal Wit : Type}
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (encWit : Wit → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
    (mkPreMsg : (Fin d → BitString rowLen) → BitString rowLen → BitString rowLen → PreMsg)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (defaultSeed : Seed) (iv : IV) (keys : Fin (2 ^ d) → Seed) (stmt : Stmt) (w : Wit)
    (hRel : ∀ (pCols : Fin d → BitString rowLen) (u : BitString rowLen) (delta : Chal),
      checkRel stmt
        (fun j => pCols j + fun k => (BitString.equivFin d).symm (chalToIdx delta) j * u k)
        (encWit w + u) (mkPreMsg pCols u (encWit w + u)) delta = true) :
    ((ProbOracleComp.runWith
      (voleithMemoize (d := d) (sdLen := sdLen) (comLen := comLen) (rowLen := rowLen)
        (Stmt := Stmt) (Seed := Seed) (IV := IV) (PreMsg := PreMsg) (Chal := Chal))
      (voleithHonestGame expand encWit chalToIdx mkPreMsg checkRel defaultSeed iv keys stmt w)
      ([], [])).map Prod.fst) = PMF.pure true := by
  refine PMF.map_eq_pure_iff.mpr fun ⟨b, st_end⟩ hsupp => ?_
  supp_cases hsupp [voleithHonestGame, voleithProveROM, runWith_norm,
    OracleComp.runWith_eq_run_interpret] with ⟨⟨prf, st_mid⟩, hprove, hver⟩
  have hres := (voleithProveLeafFS_verify_of_fresh expand encWit chalToIdx mkPreMsg checkRel
    defaultSeed iv keys stmt w hRel ([], []) (by simp) (by simp) hprove).1
  supp_cases hver [hres]
  rfl

end ROProtocol


/-! ### Sticky Two-Channel Bad-Event Bound and Straight-Line Knowledge Extraction -/

section StickySoundness

/-- Concrete knowledge-soundness error bound `ε_KS` for `leaf_hash::shake` VOLEitH in the
two-channel ROM: leaf collision + post-`H_FS` preimage hit + Fiat–Shamir unsound challenge hit. -/
@[expose] noncomputable def voleithKSBound (d comLen Q_leaf Q_FS : ℕ) (ε_rel : ℝ≥0) : ℝ≥0 :=
  ((Q_leaf : ℝ≥0) * ((Q_leaf : ℝ≥0) + (2 ^ d : ℝ≥0) * (Q_FS : ℝ≥0)) / (2 ^ comLen : ℝ≥0)) +
    (Q_FS : ℝ≥0) * ε_rel

/-- Soundness error assumption on the underlying non-ROM check predicate `checkRel`: whenever the
reconstructed witness `w* = decWit (dCorr + conv.u)` fails `Rel stmt`, a uniform challenge
`Δ ← Chal` passes `checkRel` on `FAEST.verifierRows rows (chalToIdx Δ)` with probability at
most `ε_rel : ℝ≥0`. -/
@[expose] def VOLEITHSoundnessError {d rowLen : ℕ}
    {Stmt PreMsg Chal Wit : Type} [Fintype Chal] [Nonempty Chal]
    (decWit : BitString rowLen → Wit) (chalToIdx : Chal → Fin (2 ^ d))
    (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (ε_rel : ℝ≥0) : Prop :=
  ∀ (stmt : Stmt) (rows : Fin (2 ^ d) → BitString rowLen)
    (dCorr : BitString rowLen) (preMsg : PreMsg),
    Rel stmt (decWit (dCorr + (FAEST.convertExpandedRows d rows).u)) = false →
    (PMF.uniformOfFintype Chal).toOuterMeasure
      {delta : Chal |
        checkRel stmt
          (FAEST.convertExpandedRows d (FAEST.verifierRows rows (chalToIdx delta))).columns
          dCorr preMsg delta = true} ≤ (ε_rel : ℝ≥0∞)

section StickyCore

variable {d sdLen comLen rowLen : ℕ} {Stmt Seed IV PreMsg Chal Wit : Type}

/-- Combined trace-and-bad-flag state `(tr, bad)` for sticky ROM soundness accounting. -/
private abbrev VOLEITHStickyState (d sdLen comLen rowLen : ℕ)
    (Stmt Seed IV PreMsg Chal : Type) :=
  VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Bool

/-- All leaf commitments recorded in `tr₁` and inside `FSQuery.coms` entries of `tr₂`. -/
private def seenComList
    (st : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) :
    List (BitString comLen) :=
  (st.1.map fun e => e.2.com) ++ (st.2.flatMap fun e => List.ofFn e.1.coms)

private theorem seenComList_length
    (st : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) :
    (seenComList st).length = st.1.length + 2 ^ d * st.2.length := by
  simp only [seenComList, List.length_append, List.length_map, List.length_flatMap,
    List.length_ofFn, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

private theorem voleithKSBound_coe {Q_leaf Q_FS : ℕ} {ε_rel : ℝ≥0} :
    ((voleithKSBound d comLen Q_leaf Q_FS ε_rel : ℝ≥0) : ℝ≥0∞) =
      (Q_leaf : ℝ≥0∞) *
          ((Q_leaf : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ comLen) +
            (Q_FS : ℝ≥0∞) * ((2 ^ d : ℝ≥0∞) / 2 ^ comLen)) +
        (Q_FS : ℝ≥0∞) * (ε_rel : ℝ≥0∞) := by
  have hpow : (2 ^ comLen : ℝ≥0) ≠ 0 := by positivity
  simp only [voleithKSBound, ENNReal.coe_add, ENNReal.coe_div hpow, ENNReal.coe_mul,
    ENNReal.coe_natCast, ENNReal.coe_pow]
  simp only [div_eq_mul_inv]
  push_cast
  ring

/-- Bad event on a fresh `H_FS` query `(stmt, iv, coms, dCorr, preMsg) ↦ Δ`: the witness already
determined in `tr₁` fails `Rel`, yet `checkRel` accepts `Δ` on `FAEST.verifierRows`. -/
private def fsLuckyBad [DecidableEq IV]
    (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
    (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (tr₁ : LeafTrace d sdLen comLen Seed IV)
    (q : FSQuery d comLen rowLen Stmt IV PreMsg) (delta : Chal) : Bool :=
  let rows := extractRowsFromTrace expand tr₁ q.iv q.coms
  let w := decWit (q.dCorr + (FAEST.convertExpandedRows d rows).u)
  !Rel q.stmt w &&
    checkRel q.stmt
      (FAEST.convertExpandedRows d (FAEST.verifierRows rows (chalToIdx delta))).columns
      q.dCorr q.preMsg delta

/-- Structural trace invariant preserved by every unflagged transition of `voleithStickyMemoize`:
`tr₁` is commitment-collision-free, and every `FSQuery` in `tr₂` either decodes a valid `Rel`
witness or fails `checkRel`. -/
private def VOLEITHGoodInv [DecidableEq IV]
    (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
    (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (tr : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) : Prop :=
  tr.1.Pairwise (fun a b => a.2.com ≠ b.2.com) ∧
  ∀ e ∈ tr.2,
    let rows := extractRowsFromTrace expand tr.1 e.1.iv e.1.coms
    let w := decWit (e.1.dCorr + (FAEST.convertExpandedRows d rows).u)
    Rel e.1.stmt w = true ∨
      checkRel e.1.stmt
        (FAEST.convertExpandedRows d (FAEST.verifierRows rows (chalToIdx e.2))).columns
        e.1.dCorr e.1.preMsg e.2 = false

private theorem extractLeafFromTrace_cons_of_ne [DecidableEq IV]
    (ql : LeafQuery d Seed IV) (out : LeafOutput sdLen comLen)
    (tr : LeafTrace d sdLen comLen Seed IV) (iv : IV) (coms : Fin (2 ^ d) → BitString comLen)
    (idx : Fin (2 ^ d)) (hne : out.com ≠ coms idx) :
    extractLeafFromTrace ((ql, out) :: tr) iv coms idx =
      extractLeafFromTrace tr iv coms idx := by
  simp [extractLeafFromTrace, List.find?, hne]

private theorem extractLeafFromTrace_eq_of_mem_pairwise [DecidableEq IV]
    {tr : LeafTrace d sdLen comLen Seed IV} (hpw : tr.Pairwise (fun a b => a.2.com ≠ b.2.com))
    {q : LeafQuery d Seed IV} {out : LeafOutput sdLen comLen} (hmem : (q, out) ∈ tr)
    {iv : IV} {coms : Fin (2 ^ d) → BitString comLen} {idx : Fin (2 ^ d)}
    (hiv : q.iv = iv) (hidx : q.index = idx) (hcom : out.com = coms idx) :
    extractLeafFromTrace tr iv coms idx = some (q.seed, out.seedOut) := by
  induction tr with
  | nil => simp at hmem
  | cons hd tl ih =>
    obtain ⟨hhead, htl⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · simp [extractLeafFromTrace, hiv, hidx, hcom]
    · rw [extractLeafFromTrace_cons_of_ne _ _ _ _ _ _
        fun h => hhead _ hmem_tl (h.trans hcom.symm)]
      exact ih htl hmem_tl

private theorem extractRowsFromTrace_of_not_mem_seenComList [DecidableEq IV]
    (expand : BitString sdLen → BitString rowLen)
    {tr₁ : LeafTrace d sdLen comLen Seed IV}
    {tr₂ : FSTrace d comLen rowLen Stmt IV PreMsg Chal}
    {ql : LeafQuery d Seed IV} {out : LeafOutput sdLen comLen}
    (hnot : out.com ∉ seenComList (tr₁, tr₂))
    {e : FSQuery d comLen rowLen Stmt IV PreMsg × Chal} (he : e ∈ tr₂) :
    extractRowsFromTrace expand ((ql, out) :: tr₁) e.1.iv e.1.coms =
      extractRowsFromTrace expand tr₁ e.1.iv e.1.coms := by
  funext idx
  simp only [extractRowsFromTrace]
  rw [extractLeafFromTrace_cons_of_ne]
  intro hcom_eq
  apply hnot
  simp only [seenComList, List.mem_append, List.mem_flatMap, List.mem_ofFn]
  exact Or.inr ⟨e, he, ⟨idx, hcom_eq.symm⟩⟩

variable [BEq (LeafQuery d Seed IV)] [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
  [DecidableEq IV] [Fintype Chal] [Nonempty Chal]

/-- Step kernel flagging leaf commitment collisions (`out.com ∈ seenComList`) on `H_leaf` and
unsound Fiat–Shamir challenges (`fsLuckyBad`) on `H_FS`. -/
private noncomputable def voleithStepKernel
    (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
    (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool) :
    (q : LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg) →
      VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal →
      PMF (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal q ×
        VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
  | .inl ql, (tr₁, tr₂) =>
    match tr₁.lookup ql with
    | some out => PMF.pure (out, ((tr₁, tr₂), false))
    | none =>
      (PMF.uniformOfFintype (LeafOutput sdLen comLen)).map fun out =>
        (out, (((ql, out) :: tr₁, tr₂), decide (out.com ∈ seenComList (tr₁, tr₂))))
  | .inr qf, (tr₁, tr₂) =>
    match tr₂.lookup qf with
    | some delta => PMF.pure (delta, ((tr₁, tr₂), false))
    | none =>
      (PMF.uniformOfFintype Chal).map fun delta =>
        (delta, ((tr₁, (qf, delta) :: tr₂),
          fsLuckyBad expand decWit chalToIdx Rel checkRel tr₁ qf delta))

/-- Sticky two-channel ROM handler built with `OracleComp.withBadFlag`. -/
private noncomputable def voleithStickyMemoize
    (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
    (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool) :
    (q : LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg) →
      StateT (VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) PMF
        (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal q) :=
  OracleComp.withBadFlag (voleithStepKernel expand decWit chalToIdx Rel checkRel)

variable (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
  (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
  (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)

private theorem voleithStepKernel_map_fst
    (q : LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg)
    (st : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) :
    (voleithStepKernel expand decWit chalToIdx Rel checkRel q st).map (Prod.map id Prod.fst) =
      voleithMemoize q st := by
  rcases st with ⟨tr₁, tr₂⟩
  rcases q with ql | qf
  · cases h : tr₁.lookup ql <;>
      simp [voleithStepKernel, voleithMemoize, RandomOracle.memoizeSum_inl, Cslib.memoize, h,
        PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
  · cases h : tr₂.lookup qf <;>
      simp [voleithStepKernel, voleithMemoize, RandomOracle.memoizeSum_inr, Cslib.memoize, h,
        PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]

/-- Dropping the sticky bad flag from `voleithStickyMemoize` recovers `voleithMemoize`. -/
private theorem voleithStickyMemoize_map_forget {α : Type}
    (program : ProbOracleComp (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) α)
    (st : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) (b : Bool) :
    (ProbOracleComp.runWith (voleithStickyMemoize expand decWit chalToIdx Rel checkRel)
        program (st, b)).map (Prod.map id Prod.fst) =
      ProbOracleComp.runWith voleithMemoize program st :=
  ProbOracleComp.runWith_withBadFlag_map_fst
    (voleithStepKernel expand decWit chalToIdx Rel checkRel)
    voleithMemoize (voleithStepKernel_map_fst expand decWit chalToIdx Rel checkRel) program st b

private theorem voleithStickyMemoize_preserves_goodInv
    (q : LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg)
    (st : VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
    (hinv : st.2 = false → VOLEITHGoodInv expand decWit chalToIdx Rel checkRel st.1)
    (a : VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal q)
    (st' : VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
    (hsupp : (a, st') ∈ (voleithStickyMemoize expand decWit chalToIdx Rel checkRel q st).support)
    (hclean : st'.2 = false) :
    VOLEITHGoodInv expand decWit chalToIdx Rel checkRel st'.1 := by
  rcases st with ⟨⟨tr₁, tr₂⟩, false | true⟩
  · obtain ⟨hpw, hfsInv⟩ := hinv rfl
    simp only [voleithStickyMemoize, OracleComp.withBadFlag_false] at hsupp
    rcases q with ql | qf
    · cases hlook : tr₁.lookup ql with
      | some out =>
        supp_cases hsupp [voleithStepKernel, hlook]
        exact ⟨hpw, hfsInv⟩
      | none =>
        supp_cases hsupp [voleithStepKernel, hlook] with ⟨out, rfl, rfl⟩
        have hnot : a.com ∉ seenComList (tr₁, tr₂) := by
          simpa only [decide_eq_false_iff_not] using hclean
        refine ⟨List.pairwise_cons.mpr ⟨fun e he heq => hnot ?_, hpw⟩, fun e he => ?_⟩
        · simp only [seenComList, List.mem_append, List.mem_map]
          exact .inl ⟨e, he, heq.symm⟩
        · dsimp only
          rw [extractRowsFromTrace_of_not_mem_seenComList (ql := ql) expand hnot he]
          exact hfsInv e he
    · cases hlook : tr₂.lookup qf with
      | some delta =>
        supp_cases hsupp [voleithStepKernel, hlook]
        exact ⟨hpw, hfsInv⟩
      | none =>
        supp_cases hsupp [voleithStepKernel, hlook] with ⟨delta, rfl, rfl⟩
        refine ⟨hpw, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he_tl
        · exact or_iff_not_imp_left.mpr fun h => by
            simpa [fsLuckyBad, Bool.eq_false_iff.mpr h] using hclean
        · exact hfsInv e he_tl
  · exact absurd (hclean.symm.trans
      (OracleComp.isFlagMonotone_withBadFlag _ q (tr₁, tr₂) (a, st') hsupp)) Bool.false_ne_true

private theorem voleithStickyMemoize_grow
    (q : LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg)
    (st : VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
    (x : VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal q ×
      VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
    (hx : x ∈ (voleithStickyMemoize expand decWit chalToIdx Rel checkRel q st).support) :
    x.2.1.1.length ≤ st.1.1.length + voleithLeafCost q ∧
      x.2.1.2.length ≤ st.1.2.length + voleithFSCost q := by
  rcases st with ⟨⟨tr₁, tr₂⟩, b⟩
  supp_cases hx [voleithStickyMemoize, OracleComp.withBadFlag] with ⟨y, hy, rfl⟩
  rcases q with ql | qf
  · cases hlook : tr₁.lookup ql <;>
      (supp_cases hy [voleithStepKernel, hlook]; simp [voleithLeafCost, voleithFSCost])
  · cases hlook : tr₂.lookup qf <;>
      (supp_cases hy [voleithStepKernel, hlook]; simp [voleithLeafCost, voleithFSCost])

private theorem toOuterMeasure_voleithStickyMemoize_step_le {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx Rel checkRel ε_rel)
    (q : LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg)
    (st : VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
    (hst : ¬ OracleComp.FlagBad st) {Q₁ Q₂ : ℕ}
    (hQ₁ : st.1.1.length ≤ Q₁) (hQ₂ : st.1.2.length ≤ Q₂) :
    (voleithStickyMemoize expand decWit chalToIdx Rel checkRel q st).toOuterMeasure
        {x | OracleComp.FlagBad x.2} ≤
      (voleithLeafCost q : ℝ≥0∞) *
          ((Q₁ : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ comLen) +
            (Q₂ : ℝ≥0∞) * ((2 ^ d : ℝ≥0∞) / 2 ^ comLen)) +
        (voleithFSCost q : ℝ≥0∞) * (ε_rel : ℝ≥0∞) := by
  rcases st with ⟨⟨tr₁, tr₂⟩, b⟩
  obtain rfl : b = false := Bool.eq_false_iff.mpr hst
  simp only [voleithStickyMemoize, OracleComp.withBadFlag_false]
  rcases q with ql | qf
  · simp only [voleithStepKernel, voleithLeafCost, voleithFSCost, Nat.cast_one, one_mul,
      Nat.cast_zero, zero_mul, add_zero]
    cases hlook : tr₁.lookup ql with
    | some out => simp [PMF.toOuterMeasure_pure_apply, OracleComp.FlagBad]
    | none =>
      rw [PMF.toOuterMeasure_map_apply, show (fun out : LeafOutput sdLen comLen =>
          (out, (((ql, out) :: tr₁, tr₂), decide (out.com ∈ seenComList (tr₁, tr₂))))) ⁻¹'
          {x | OracleComp.FlagBad x.2} =
          {out | (leafOutputEquiv sdLen comLen out).1 ∈ seenComList (tr₁, tr₂)} from
        Set.ext fun out => by simp [OracleComp.FlagBad, leafOutputEquiv],
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_fst (leafOutputEquiv sdLen comLen)]
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_mem_list_le _).trans ?_
      have hlen : ((seenComList (tr₁, tr₂)).length : ℝ≥0∞) ≤
          ((Q₁ + 2 ^ d * Q₂ : ℕ) : ℝ≥0∞) := by
        rw [seenComList_length]
        exact_mod_cast Nat.add_le_add hQ₁ (Nat.mul_le_mul_left (2 ^ d) hQ₂)
      calc ((seenComList (tr₁, tr₂)).length : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / Fintype.card (BitString comLen))
          ≤ ((Q₁ + 2 ^ d * Q₂ : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ comLen) := by
            simp only [BitString, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
              Nat.cast_pow, Nat.cast_ofNat]
            gcongr
        _ = (Q₁ : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ comLen) +
              (Q₂ : ℝ≥0∞) * ((2 ^ d : ℝ≥0∞) / 2 ^ comLen) := by
            simp only [div_eq_mul_inv]
            push_cast
            ring
  · simp only [voleithStepKernel, voleithLeafCost, voleithFSCost, Nat.cast_zero, zero_mul,
      Nat.cast_one, one_mul, zero_add]
    cases hlook : tr₂.lookup qf with
    | some delta => simp [PMF.toOuterMeasure_pure_apply, OracleComp.FlagBad]
    | none =>
      rw [PMF.toOuterMeasure_map_apply]
      let rows := extractRowsFromTrace expand tr₁ qf.iv qf.coms
      cases hrel : Rel qf.stmt (decWit (qf.dCorr + (FAEST.convertExpandedRows d rows).u)) with
      | false =>
        exact ((PMF.uniformOfFintype Chal).toOuterMeasure.mono fun delta hdelta => by
          simpa [OracleComp.FlagBad, fsLuckyBad, rows, hrel] using hdelta).trans
          (hSound qf.stmt rows qf.dCorr qf.preMsg hrel)
      | true =>
        exact (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun delta _
          hpre => by simp [OracleComp.FlagBad, fsLuckyBad, rows, hrel] at hpre).trans_le zero_le

/-- Residual-budget bad-state bound for any `VOLEITHROSpec` program starting at `(st, false)`. -/
private theorem toOuterMeasure_runWith_voleithStickyMemoize_bad_le_of_state {α : Type}
    {ε_rel : ℝ≥0} (hSound : VOLEITHSoundnessError decWit chalToIdx Rel checkRel ε_rel)
    {program : ProbOracleComp (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) α}
    {Q_leaf Q_FS Q₁ Q₂ : ℕ}
    (hleaf : IsCostBounded (Sum.elim (fun _ => 0) voleithLeafCost) program Q_leaf)
    (hfs : IsCostBounded (Sum.elim (fun _ => 0) voleithFSCost) program Q_FS)
    (st : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
    (hQ₁ : st.1.length + Q_leaf ≤ Q₁) (hQ₂ : st.2.length + Q_FS ≤ Q₂) :
    (ProbOracleComp.runWith (voleithStickyMemoize expand decWit chalToIdx Rel checkRel)
        program (st, false)).toOuterMeasure {x | OracleComp.FlagBad x.2} ≤
      (Q_leaf : ℝ≥0∞) *
          ((Q₁ : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ comLen) +
            (Q₂ : ℝ≥0∞) * ((2 ^ d : ℝ≥0∞) / 2 ^ comLen)) +
        (Q_FS : ℝ≥0∞) * (ε_rel : ℝ≥0∞) := by
  let δ₁ : ℝ≥0∞ := (Q₁ : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ comLen) +
    (Q₂ : ℝ≥0∞) * ((2 ^ d : ℝ≥0∞) / 2 ^ comLen)
  have h := ProbOracleComp.toOuterMeasure_runWith_le_of_good
    (voleithStickyMemoize expand decWit chalToIdx Rel checkRel)
    (voleithStickyMemoize expand decWit chalToIdx Rel checkRel)
    (fun s => ¬OracleComp.FlagBad s) {x | OracleComp.FlagBad x.2} ∅
    voleithLeafCost voleithFSCost (fun s => s.1.1.length) (fun s => s.1.2.length)
    Q₁ Q₂ δ₁ (ε_rel : ℝ≥0∞)
    (fun _ hgood hbad => (hgood hbad).elim) (fun _ _ _ _ _ => le_rfl)
    (fun q s hs h1 h2 => by
      simpa only [not_not] using toOuterMeasure_voleithStickyMemoize_step_le expand decWit
        chalToIdx Rel checkRel hSound q s hs (Nat.le_of_add_right_le h1)
        (Nat.le_of_add_right_le h2))
    (fun q s _ r hr _ => voleithStickyMemoize_grow expand decWit chalToIdx Rel checkRel q s r hr)
    hleaf hfs (s := (st, false)) Bool.false_ne_true hQ₁ hQ₂
  simpa only [MeasureTheory.measure_empty, zero_add] using h

private theorem runWith_sticky_preserves_goodInv {α : Type}
    {prog : ProbOracleComp (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) α}
    {s s' : VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal}
    (hs : s.2 = false → VOLEITHGoodInv expand decWit chalToIdx Rel checkRel s.1)
    {a : α}
    (hs' : (a, s') ∈
      (ProbOracleComp.runWith (voleithStickyMemoize expand decWit chalToIdx Rel checkRel)
        prog s).support)
    (hclean' : s'.2 = false) :
    VOLEITHGoodInv expand decWit chalToIdx Rel checkRel s'.1 :=
  ProbOracleComp.runWith_invariant _
    (fun u => u.2 = false → VOLEITHGoodInv expand decWit chalToIdx Rel checkRel u.1)
    (voleithStickyMemoize_preserves_goodInv expand decWit chalToIdx Rel checkRel)
    prog s hs a s' hs' hclean'

private theorem runWith_sticky_flagBad_false {α : Type}
    {prog : ProbOracleComp (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) α}
    {st_mid st' : VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal}
    {b : α}
    (hsupp : (b, st') ∈
      (ProbOracleComp.runWith (voleithStickyMemoize expand decWit chalToIdx Rel checkRel)
        prog st_mid).support)
    (hclean' : st'.2 = false) :
    st_mid.2 = false := by
  by_contra htrue
  have hbad_end : OracleComp.FlagBad st' :=
    ProbOracleComp.runWith_invariant _ OracleComp.FlagBad
      (fun q s hs a next hx => (OracleComp.isFlagMonotone_withBadFlag _).absorb q s hs (a, next) hx)
      prog st_mid (Bool.eq_true_of_not_eq_false htrue) b st' hsupp
  exact Bool.false_ne_true (hclean'.symm.trans hbad_end)

private theorem collectOpenRows_sound_of_clean
    [LawfulBEq (LeafQuery d Seed IV)]
    (iv : IV) (openKeys : Fin (2 ^ d) → Seed) (coms : Fin (2 ^ d) → BitString comLen)
    (hidden : Fin (2 ^ d)) :
    ∀ (k : ℕ) (hk : k ≤ 2 ^ d)
      (st st' : VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
      (openedRows : Fin (2 ^ d) → BitString rowLen),
      st.2 = false →
      VOLEITHGoodInv expand decWit chalToIdx Rel checkRel st.1 →
      (∃ e ∈ st.1.2, e.1.iv = iv ∧ e.1.coms = coms) →
      (some openedRows, st') ∈
        (ProbOracleComp.runWith (voleithStickyMemoize expand decWit chalToIdx Rel checkRel)
          (OracleComp.liftRight (spec₁ := unifSpec)
            (OracleComp.liftLeft (spec₂ := VOLEITHFSSpec d comLen rowLen Stmt IV PreMsg Chal)
              (collectOpenRows expand iv openKeys coms hidden k hk))) st).support →
      st'.2 = false →
      VOLEITHGoodInv expand decWit chalToIdx Rel checkRel st'.1 ∧
        st'.1.2 = st.1.2 ∧
        (∀ idx : Fin (2 ^ d),
          extractLeafFromTrace st'.1.1 iv coms idx =
            extractLeafFromTrace st.1.1 iv coms idx) ∧
        (∀ i : Fin (2 ^ d), (i : ℕ) < k →
          openedRows i =
            FAEST.verifierRows (extractRowsFromTrace expand st.1.1 iv coms) hidden i) := by
  intro k
  induction k with
  | zero =>
    intro hk st st' openedRows _ hinv _ hsupp _
    supp_cases hsupp [collectOpenRows, OracleComp.liftLeft_pure, OracleComp.liftRight_pure,
      runWith_norm]
    exact ⟨hinv, rfl, fun _ => rfl, fun i hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk st st' openedRows hclean hinv hfsMem hsupp hclean'
    by_cases hk0 : (⟨k, hk⟩ : Fin (2 ^ d)) = 0
    · obtain rfl : k = 0 := congrArg Fin.val hk0
      supp_cases hsupp [collectOpenRows, hk0, OracleComp.liftLeft_pure, OracleComp.liftRight_pure,
        OracleComp.liftLeft_bind, OracleComp.liftRight_bind, runWith_norm]
      refine ⟨hinv, rfl, fun _ => rfl, fun i hi => ?_⟩
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
      simp [FAEST.verifierRows]
    · unfold collectOpenRows at hsupp
      supp_cases hsupp [OracleComp.liftLeft_bind, OracleComp.liftRight_bind,
        ProbOracleComp.runWith_bind] with ⟨⟨rest, st_mid⟩, hrest, hstep⟩
      have hclean_mid : st_mid.2 = false :=
        runWith_sticky_flagBad_false expand decWit chalToIdx Rel checkRel hstep hclean'
      simp only [hk0, ↓reduceIte, OracleComp.liftLeft_bind, OracleComp.liftLeft_query,
        OracleComp.liftRight_bind, OracleComp.liftRight_query] at hstep
      cases rest with
      | none =>
        supp_cases hstep [runWith_norm] with ⟨⟨out, st₁⟩, _, hite⟩
        split_ifs at hite <;> simp [runWith_norm] at hite
      | some prevRows =>
        obtain ⟨hinv_mid, htr2_mid, hleaf_mid, hprev⟩ :=
          ih (Nat.le_of_lt hk) st st_mid prevRows hclean hinv hfsMem hrest hclean_mid
        supp_cases hstep [runWith_norm] with ⟨⟨out, st_after⟩, hq_supp, hite⟩
        split_ifs at hite with hcom
        · supp_cases hite [OracleComp.liftLeft_pure, OracleComp.liftRight_pure, runWith_norm]
          rcases st_mid with ⟨⟨tr₁_m, tr₂_m⟩, bm⟩
          obtain rfl : bm = false := hclean_mid
          simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_query,
            voleithStickyMemoize, OracleComp.withBadFlag_false] at hq_supp
          cases hlook_q : tr₁_m.lookup ⟨openKeys (FAEST.xorIndex ⟨k, hk⟩ hidden), iv,
              FAEST.xorIndex ⟨k, hk⟩ hidden⟩ with
          | some cached =>
            supp_cases hq_supp [voleithStepKernel, hlook_q]
            have hleaf_pIdx := extractLeafFromTrace_eq_of_mem_pairwise hinv_mid.1
              (mem_of_lookup_eq_some hlook_q) rfl rfl hcom
            refine ⟨hinv_mid, htr2_mid, hleaf_mid, fun i hi => ?_⟩
            by_cases hik : i = ⟨k, hk⟩
            · subst hik
              simp [FAEST.verifierRows, hk0, extractRowsFromTrace, ← hleaf_mid _, hleaf_pIdx]
            · simp [Function.update, hik,
                hprev i ((Nat.lt_succ_iff.mp hi).lt_of_ne (Fin.val_ne_of_ne hik))]
          | none =>
            exfalso
            supp_cases hq_supp [voleithStepKernel, hlook_q] with ⟨out₀, rfl, rfl⟩
            obtain ⟨efs, hefs, _, hcoms_fs⟩ := hfsMem
            exact (decide_eq_false_iff_not.mp hclean') (by
              change tr₂_m = st.1.2 at htr2_mid
              simp only [seenComList, List.mem_append, List.mem_flatMap, List.mem_ofFn]
              exact .inr ⟨efs, by rw [htr2_mid]; exact hefs, FAEST.xorIndex ⟨k, hk⟩ hidden,
                by rw [hcoms_fs, ← hcom]⟩)
        · simp [OracleComp.liftLeft_pure, runWith_norm] at hite

/-- Straight-line extraction soundness along a single clean execution of `voleithVerifyROM`:
if `voleithVerifyROM` accepts from trace `roSt` under `voleithStickyMemoize` without flipping
the bad flag (`st'.2 = false`), then `extractWitnessFromTrace` applied to the leaf trace `roSt.1`
**prior** to verification already satisfies `Rel stmt w* = true`. -/
private theorem voleithVerifyROM_sound_of_clean
    [LawfulBEq (LeafQuery d Seed IV)] [LawfulBEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    (stmt : Stmt) (prf : VOLEITHProof d comLen rowLen Seed IV PreMsg)
    (roSt : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
    (st' : VOLEITHStickyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
    (hinv : VOLEITHGoodInv expand decWit chalToIdx Rel checkRel roSt)
    (hsupp : (true, st') ∈
      (ProbOracleComp.runWith (voleithStickyMemoize expand decWit chalToIdx Rel checkRel)
        (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt prf)
        (roSt, false)).support)
    (hclean' : st'.2 = false) :
    Rel stmt (extractWitnessFromTrace expand decWit roSt.1 prf) = true := by
  unfold voleithVerifyROM at hsupp
  rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hsupp
  obtain ⟨⟨delta, st_mid⟩, hfs_supp, hrest⟩ := hsupp
  have hclean_mid : st_mid.2 = false :=
    runWith_sticky_flagBad_false expand decWit chalToIdx Rel checkRel hrest hclean'
  simp only [OracleComp.liftRight_query, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.run_interpret_query] at hfs_supp
  have hinv_mid : VOLEITHGoodInv expand decWit chalToIdx Rel checkRel st_mid.1 :=
    voleithStickyMemoize_preserves_goodInv expand decWit chalToIdx Rel checkRel
      (.inr _) (roSt, false) (fun _ => hinv) delta st_mid hfs_supp hclean_mid
  rcases roSt with ⟨tr₁, tr₂⟩
  have ⟨hst_mid_tr1, hfs_in_mid⟩ : st_mid.1.1 = tr₁ ∧ (prf.fsQuery stmt, delta) ∈ st_mid.1.2 := by
    simp only [voleithStickyMemoize, OracleComp.withBadFlag_false] at hfs_supp
    cases hlook : tr₂.lookup (prf.fsQuery stmt) <;>
      supp_cases hfs_supp [voleithStepKernel, hlook]
    · exact ⟨rfl, List.mem_cons_self ..⟩
    · exact ⟨rfl, mem_of_lookup_eq_some hlook⟩
  supp_cases hrest [ProbOracleComp.runWith_bind] with ⟨⟨vRows, st_open⟩, hopen_supp, hcheck⟩
  cases vRows with
  | none => simp [runWith_norm] at hcheck
  | some openedRows =>
    supp_cases hcheck [runWith_norm] with ⟨hcheck_eq, rfl⟩
    obtain ⟨hinv_end, htr2_end, hleaf_end, hrows_eq⟩ := collectOpenRows_sound_of_clean
      expand decWit chalToIdx Rel checkRel prf.iv prf.openKeys prf.coms (chalToIdx delta)
      (2 ^ d) le_rfl st_mid st' openedRows hclean_mid hinv_mid
      ⟨(prf.fsQuery stmt, delta), hfs_in_mid, rfl, rfl⟩ hopen_supp hclean'
    have hinv_fs := hinv_end.2 (prf.fsQuery stmt, delta) (htr2_end ▸ hfs_in_mid)
    have hrows_same :
        extractRowsFromTrace expand st'.1.1 prf.iv prf.coms =
          extractRowsFromTrace expand tr₁ prf.iv prf.coms :=
      funext fun idx => by simp only [extractRowsFromTrace, hleaf_end idx, hst_mid_tr1]
    have hopened_same :
        openedRows =
          FAEST.verifierRows (extractRowsFromTrace expand tr₁ prf.iv prf.coms) (chalToIdx delta) :=
      funext fun i => hst_mid_tr1 ▸ hrows_eq i i.isLt
    dsimp only [VOLEITHProof.fsQuery, extractWitnessFromTrace, extractVOLEFromTrace] at hinv_fs ⊢
    rw [hrows_same] at hinv_fs
    exact hinv_fs.resolve_right fun h => by simp [hopened_same, h] at hcheck_eq

end StickyCore

end StickySoundness

/-! ### Shared Verify-Gated Sticky ROM Bridge -/

section VerifyGatedBridge

section VerifyGatedHandler

variable {d sdLen comLen rowLen : ℕ} {Stmt Seed IV PreMsg Chal Req Log : Type}
  {Resp : OracleSpec Req}
  [BEq (LeafQuery d Seed IV)] [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
  [Fintype Chal] [Nonempty Chal]
  (expand : BitString sdLen → BitString rowLen) (chalToIdx : Chal → Fin (2 ^ d))
  (gate : Req → Log → Option (Stmt × VOLEITHProof d comLen rowLen Seed IV PreMsg))
  (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
  (onBypass : (req : Req) → Log → ProbComp (Resp req × Log))
  (onReject : (req : Req) → Resp req)

/-- Executable two-channel ROM oracle handler with dependent replies `Resp` and a state-dependent
optional verification gate `gate`: requests with `gate req log = none` bypass VOLEitH verification
via `onBypass`, while requests with `gate req log = some (stmt, prf)` run `voleithVerifyROM` and
dispatch to `onAccept` or `onReject`. -/
@[expose] noncomputable def verifyGatedHandlerProg
    (onAccept : (req : Req) → Log → ProbComp (Resp req × Log)) :
    (q : Req ⊕ (LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg)) →
      StateT (VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Log) ProbComp
        ((Resp ⊕ₒ VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) q)
  | .inl req, (roSt, log) =>
    match gate req log with
    | none => do
      let (resp, log') ← onBypass req log
      pure (resp, (roSt, log'))
    | some (stmt, prf) => do
      let (ok, roSt') ← (ProbOracleComp.runState
        (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt prf)
        voleithMemoizeProg).run roSt
      if ok then
        let (resp, log') ← onAccept req log
        pure (resp, (roSt', log'))
      else
        pure (onReject req, (roSt', log))
  | .inr qRO, (roSt, log) => do
    let (ans, roSt') ← (voleithMemoizeProg qRO).run roSt
    pure (ans, (roSt', log))

/-- `PMF` semantics of a verify-gated two-channel ROM handler with dependent replies `Resp` and
state-dependent `Option`-gated verification `gate`, passing the pre-verification `H_leaf` trace
`roSt.1` and verified `(stmt, prf)` to `onAccept`. -/
@[expose] noncomputable def verifyGatedHandler
    (onAccept : LeafTrace d sdLen comLen Seed IV → (req : Req) → Stmt →
      VOLEITHProof d comLen rowLen Seed IV PreMsg → Log → ProbComp (Resp req × Log)) :
    (q : Req ⊕ (LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg)) →
      StateT (VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Log) PMF
        ((Resp ⊕ₒ VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) q)
  | .inl req, (roSt, log) =>
    match gate req log with
    | none =>
      (ProbComp.eval (onBypass req log)).map fun (resp, log') => (resp, (roSt, log'))
    | some (stmt, prf) =>
      (ProbOracleComp.runWith voleithMemoize
        (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt prf) roSt).bind
        fun (ok, roSt') =>
          if ok then
            (ProbComp.eval (onAccept roSt.1 req stmt prf log)).map fun (resp, log') =>
              (resp, (roSt', log'))
          else
            PMF.pure (onReject req, (roSt', log))
  | .inr qRO, (roSt, log) =>
    (voleithMemoize qRO roSt).map fun (ans, roSt') => (ans, (roSt', log))

/-- Evaluating `verifyGatedHandlerProg` on any query/state reduces to `verifyGatedHandler`. -/
theorem verifyGatedHandlerProg_eval
    (onAccept : (req : Req) → Log → ProbComp (Resp req × Log))
    (q : Req ⊕ (LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg))
    (st : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Log) :
    ProbComp.eval
        (verifyGatedHandlerProg (comLen := comLen) (Seed := Seed) (IV := IV)
          expand chalToIdx gate checkRel onBypass onReject onAccept q st) =
      verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
        expand chalToIdx gate checkRel onBypass onReject (fun _ req _ _ => onAccept req) q st := by
  rcases st with ⟨roSt, log⟩
  rcases q with req | qRO
  · simp only [verifyGatedHandlerProg, verifyGatedHandler]
    rcases gate req log with _ | ⟨stmt, prf⟩
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
    · simp only [ProbComp.eval_bind, ProbOracleComp.eval_runState, eval_voleithMemoizeProg]
      congr 1 with ⟨ok, roSt'⟩ : 1
      cases ok <;> simp [ProbComp.eval_pure]
  · simp only [verifyGatedHandlerProg, verifyGatedHandler, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map]
    erw [eval_voleithMemoizeProg]
    rfl

/-- Lifting a `VOLEITHLeafSpec ⊕ₒ VOLEITHFSSpec` subprogram into `verifyGatedHandler` runs
against `voleithMemoize` on `roSt` and preserves `log` unchanged. -/
theorem runWith_verifyGatedHandler_liftRight {α : Type}
    (onAccept : LeafTrace d sdLen comLen Seed IV → (req : Req) → Stmt →
      VOLEITHProof d comLen rowLen Seed IV PreMsg → Log → ProbComp (Resp req × Log))
    (prog : OracleComp (VOLEITHLeafSpec d sdLen comLen Seed IV ⊕ₒ
      VOLEITHFSSpec d comLen rowLen Stmt IV PreMsg Chal) α)
    (roSt : VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) (log : Log) :
    ProbOracleComp.runWith
        (verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
          expand chalToIdx gate checkRel onBypass onReject onAccept)
        (OracleComp.liftRight (spec₁ := unifSpec)
          (OracleComp.liftRight (spec₁ := Resp) prog)) (roSt, log) =
      ((OracleComp.interpret
        (voleithMemoize (d := d) (sdLen := sdLen) (comLen := comLen) (rowLen := rowLen)
          (Stmt := Stmt) (Seed := Seed) (IV := IV) (PreMsg := PreMsg) (Chal := Chal))
        prog).run roSt).map fun (a, roSt') => (a, (roSt', log)) := by
  rw [ProbOracleComp.runWith_liftRight, OracleComp.liftRight, OracleComp.runWith_substitute,
    OracleComp.runWith_eq_run_interpret]
  exact (OracleComp.run_interpret_map_state voleithMemoize _ (·, log)
    (fun _ _ => by simp only [runWith_norm, verifyGatedHandler]) prog roSt).symm

end VerifyGatedHandler

section VerifyGatedSticky

variable {d sdLen comLen rowLen : ℕ} {Stmt Seed IV PreMsg Chal Wit Req Log : Type}
  {Resp : OracleSpec Req}
  [BEq (LeafQuery d Seed IV)] [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
  [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
  (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
  (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
  (gate : Req → Log → Option (Stmt × VOLEITHProof d comLen rowLen Seed IV PreMsg))
  (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
  (onBypass : (req : Req) → Log → ProbComp (Resp req × Log))
  (onReject : (req : Req) → Resp req)

private noncomputable def verifyGatedStickyHandler
    (onAccept : LeafTrace d sdLen comLen Seed IV → (req : Req) → Stmt →
      VOLEITHProof d comLen rowLen Seed IV PreMsg → Log → ProbComp (Resp req × Log)) :
    (q : Req ⊕ (LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg)) →
      StateT ((VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Log) × Bool)
        PMF ((Resp ⊕ₒ VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) q)
  | .inl req, ((roSt, log), b) =>
    match gate req log with
    | none =>
      (ProbComp.eval (onBypass req log)).map fun (resp, log') => (resp, ((roSt, log'), b))
    | some (stmt, prf) =>
      (ProbOracleComp.runWith (voleithStickyMemoize expand decWit chalToIdx Rel checkRel)
        (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt prf)
        (roSt, b)).bind fun (ok, st_res) =>
        if ok then
          (ProbComp.eval (onAccept roSt.1 req stmt prf log)).map fun (resp, log') =>
            (resp, ((st_res.1, log'), st_res.2))
        else
          PMF.pure (onReject req, ((st_res.1, log), st_res.2))
  | .inr qRO, ((roSt, log), b) =>
    (voleithStickyMemoize expand decWit chalToIdx Rel checkRel qRO (roSt, b)).map
      fun (ans, st_res) => (ans, ((st_res.1, log), st_res.2))

private theorem verifyGatedStickyHandler_map_forget
    (onAccept : LeafTrace d sdLen comLen Seed IV → (req : Req) → Stmt →
      VOLEITHProof d comLen rowLen Seed IV PreMsg → Log → ProbComp (Resp req × Log))
    (q : Req ⊕ (LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg))
    (st : (VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Log) × Bool) :
    ((verifyGatedStickyHandler (comLen := comLen) (Seed := Seed) (IV := IV)
        expand decWit chalToIdx Rel gate checkRel onBypass onReject onAccept q st).map
      (Prod.map id Prod.fst)) =
    verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
      expand chalToIdx gate checkRel onBypass onReject onAccept q st.1 := by
  rcases st with ⟨⟨roSt, log⟩, b⟩
  rcases q with req | qRO
  · simp only [verifyGatedStickyHandler, verifyGatedHandler]
    rcases gate req log with _ | ⟨stmt, prf⟩
    · simp [PMF.map_comp, Function.comp_def]
    · simp only [PMF.map_bind]
      rw [← voleithStickyMemoize_map_forget expand decWit chalToIdx Rel checkRel
        (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt prf) roSt b, PMF.bind_map]
      congr 1 with ⟨ok, s'⟩ : 1
      cases ok <;> simp [PMF.map_comp, Function.comp_def]
  · simp only [verifyGatedStickyHandler, verifyGatedHandler, voleithStickyMemoize]
    rw [← (OracleComp.withBadFlag_map_fst
        (voleithStepKernel expand decWit chalToIdx Rel checkRel) qRO roSt b).trans
      (voleithStepKernel_map_fst expand decWit chalToIdx Rel checkRel qRO roSt),
      PMF.map_comp, PMF.map_comp]
    rfl

private abbrev verifyGatedGood
    (st : (VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Log) × Bool) : Prop :=
  st.2 = false ∧ VOLEITHGoodInv expand decWit chalToIdx Rel checkRel st.1.1

/-- General invariant-guarded event transfer between two `verifyGatedHandler` instances whose
`onAccept` callbacks agree whenever straight-line trace extraction satisfies `Rel`. -/
private theorem verifyGatedHandler_transfer
    [LawfulBEq (LeafQuery d Seed IV)] [LawfulBEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    {ε_rel : ℝ≥0} (hSound : VOLEITHSoundnessError decWit chalToIdx Rel checkRel ε_rel)
    (onAccept₁ onAccept₂ : LeafTrace d sdLen comLen Seed IV → (req : Req) → Stmt →
      VOLEITHProof d comLen rowLen Seed IV PreMsg → Log → ProbComp (Resp req × Log))
    (hAgree : ∀ tr req log stmt prf,
      gate req log = some (stmt, prf) →
      Rel stmt (extractWitnessFromTrace expand decWit tr prf) = true →
      onAccept₁ tr req stmt prf log = onAccept₂ tr req stmt prf log)
    (log₀ : Log) {α : Type}
    (prog : ProbOracleComp (Resp ⊕ₒ
      VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) α)
    (reqCost : Req → ℕ)
    (hCost : ∀ req log sp, gate req log = some sp → 1 ≤ reqCost req)
    {m Q_leaf Q_FS : ℕ}
    (hm : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim reqCost (fun _ => 0))) prog m)
    (hleaf : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost))
      prog Q_leaf)
    (hfs : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost)) prog Q_FS)
    (event : Set (α × (VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Log))) :
    (ProbOracleComp.runWith
        (verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
          expand chalToIdx gate checkRel onBypass onReject onAccept₁)
        prog (([], []), log₀)).toOuterMeasure event ≤
      (ProbOracleComp.runWith
          (verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
            expand chalToIdx gate checkRel onBypass onReject onAccept₂)
          prog (([], []), log₀)).toOuterMeasure event +
        (voleithKSBound d comLen (Q_leaf + m * (2 ^ d - 1)) (Q_FS + m) ε_rel : ℝ≥0∞) := by
  let sticky := verifyGatedStickyHandler (comLen := comLen) (Seed := Seed) (IV := IV)
    expand decWit chalToIdx Rel gate checkRel onBypass onReject
  let Q₁ := Q_leaf + m * (2 ^ d - 1)
  let Q₂ := Q_FS + m
  let δ₁ : ℝ≥0∞ := (Q₁ : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ comLen) +
    (Q₂ : ℝ≥0∞) * ((2 ^ d : ℝ≥0∞) / 2 ^ comLen)
  have hlift (onAcc : _) := (congrArg (·.toOuterMeasure event) (ProbOracleComp.runWith_map_state _ _
    Prod.fst (verifyGatedStickyHandler_map_forget expand decWit chalToIdx Rel gate checkRel
      onBypass onReject onAcc) prog ((([], []), log₀), false))).symm.trans
    (PMF.toOuterMeasure_map_apply (Prod.map id Prod.fst) _ event)
  rw [hlift onAccept₁, hlift onAccept₂, voleithKSBound_coe, ← add_assoc]
  refine ProbOracleComp.toOuterMeasure_runWith_le_of_good (sticky onAccept₁) (sticky onAccept₂)
    (verifyGatedGood expand decWit chalToIdx Rel checkRel)
    (Prod.map id Prod.fst ⁻¹' event) (Prod.map id Prod.fst ⁻¹' event)
    (Sum.elim (fun req => reqCost req * (2 ^ d - 1)) voleithLeafCost)
    (Sum.elim reqCost voleithFSCost)
    (fun st => st.1.1.1.length) (fun st => st.1.1.2.length) Q₁ Q₂ δ₁ (ε_rel : ℝ≥0∞)
    (fun _ _ => id) ?_ ?_ ?_
    ((hleaf.add (IsCostBounded.mul_of_le (cost' := Sum.elim (fun _ => 0)
      (Sum.elim (fun req => reqCost req * (2 ^ d - 1)) (fun _ => 0))) hm fun q => by
        rcases q with _ | (_ | _) <;> simp)).of_le fun q => by rcases q with _ | (_ | _) <;> simp)
    ((hfs.add hm).of_le fun q => by rcases q with _ | (_ | _) <;> simp)
    ⟨rfl, List.Pairwise.nil, by simp⟩ (by simp [Q₁]) (by simp [Q₂])
  · rintro (req | qRO) ⟨⟨roSt, log⟩, _⟩ ⟨rfl, hinv⟩ ⟨a, ⟨roSt', log'⟩, _⟩ ⟨rfl, _⟩
    · simp only [sticky, verifyGatedStickyHandler]
      rcases hgate : gate req log with _ | ⟨stmt, prf⟩
      · exact le_rfl
      · have hmul {γ : Type} {p : PMF γ} {z : γ} {x y : ℝ≥0∞}
            (h : z ∈ p.support → x = y) : p z * x = p z * y := by
          by_cases hz : z ∈ p.support
          · rw [h hz]
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hz]
        refine le_of_eq (by
          simp only [PMF.bind_apply]
          refine tsum_congr fun ⟨ok, ro_end, b⟩ => ?_
          cases b
          · cases ok
            · rfl
            · refine hmul fun hmem => ?_
              rw [hAgree roSt.1 req log stmt prf hgate
                (voleithVerifyROM_sound_of_clean expand decWit chalToIdx Rel checkRel
                  stmt prf roSt (ro_end, false) hinv hmem rfl)]
          · cases ok <;> simp [PMF.map_apply])
    · exact le_rfl
  · rintro (req | qRO) ⟨⟨roSt, log⟩, _⟩ ⟨rfl, hinv⟩ h1 h2
    · simp only [sticky, verifyGatedStickyHandler, Sum.elim_inl]
      rcases hgate : gate req log with _ | ⟨stmt, prf⟩
      · exact le_of_eq_of_le (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
          fun x hx hng => by
            supp_cases hx
            exact hng ⟨rfl, hinv⟩) zero_le
      · have h1c : 1 ≤ reqCost req := hCost req log (stmt, prf) hgate
        refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {y | OracleComp.FlagBad y.2} _ 0
          fun ⟨ok, st_res⟩ hmem hnot => ?_).trans ((add_le_add
            (toOuterMeasure_runWith_voleithStickyMemoize_bad_le_of_state expand decWit chalToIdx
              Rel checkRel hSound (isCostBounded_leaf_voleithVerifyROM _ _ _ stmt prf)
              (isCostBounded_fs_voleithVerifyROM _ _ _ stmt prf) roSt
              (le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h1c) _) h1)
              (le_trans (Nat.add_le_add_left h1c _) h2))
            le_rfl).trans (by
            rw [add_zero]
            gcongr
            exact_mod_cast Nat.le_mul_of_pos_left _ h1c))
        have hc : st_res.2 = false := Bool.eq_false_iff.mpr hnot
        have hgi := runWith_sticky_preserves_goodInv expand decWit chalToIdx Rel checkRel
          (fun _ => hinv) hmem hc
        exact (Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun x hx hng => by
          cases ok <;> supp_cases hx
          all_goals exact hng ⟨hc, hgi⟩).le
    · simp only [sticky, verifyGatedStickyHandler, Sum.elim_inr, PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure_mono _ (t := {y | OracleComp.FlagBad y.2})
        fun ⟨ans, st_res⟩ ⟨hng, hmem⟩ => Bool.eq_true_of_not_eq_false fun hc =>
          hng ⟨hc, voleithStickyMemoize_preserves_goodInv expand decWit chalToIdx Rel checkRel
            qRO (roSt, false) (fun _ => hinv) ans st_res hmem hc⟩).trans ?_
      exact toOuterMeasure_voleithStickyMemoize_step_le expand decWit chalToIdx Rel checkRel hSound
        qRO (roSt, false) Bool.false_ne_true (Nat.le_of_add_right_le h1)
        (Nat.le_of_add_right_le h2)
  · rintro (req | qRO) ⟨⟨roSt, log⟩, _⟩ ⟨rfl, _⟩ r hr _
    · simp only [sticky, verifyGatedStickyHandler, Sum.elim_inl] at hr ⊢
      rcases hgate : gate req log with _ | ⟨stmt, prf⟩ <;> simp only [hgate] at hr
      · supp_cases hr
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      · supp_cases hr with ⟨⟨ok, st_res⟩, hst_mem, htail⟩
        have h1c : 1 ≤ reqCost req := hCost req log (stmt, prf) hgate
        have hro : r.2.1.1 = st_res.1 := by rcases htail with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        refine ⟨hro ▸ (ProbOracleComp.IsCostBounded.measure_runWith_le
            (isCostBounded_leaf_voleithVerifyROM _ _ _ stmt prf) _ (fun s => s.1.1.length)
            (fun q s a s' hx => (voleithStickyMemoize_grow expand decWit chalToIdx Rel checkRel
              q s _ hx).1) hst_mem).trans
            (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h1c) _),
          hro ▸ (ProbOracleComp.IsCostBounded.measure_runWith_le
            (isCostBounded_fs_voleithVerifyROM _ _ _ stmt prf) _ (fun s => s.1.2.length)
            (fun q s a s' hx => (voleithStickyMemoize_grow expand decWit chalToIdx Rel checkRel
              q s _ hx).2) hst_mem).trans
            (Nat.add_le_add_left h1c _)⟩
    · supp_cases hr [sticky, verifyGatedStickyHandler] with ⟨⟨ans, st_res⟩, hst_mem, rfl, rfl⟩
      exact voleithStickyMemoize_grow expand decWit chalToIdx Rel checkRel qRO (roSt, false)
        (ans, st_res) hst_mem

end VerifyGatedSticky

/-- **Verify-gated acceptance transfer**: running `prog` against `verifyGatedHandler` with
`onAccept₁` satisfies boolean predicate `pred` with probability at most running with `onAccept₂`
plus `voleithKSBound d comLen (Q_leaf + m * (2 ^ d - 1)) (Q_FS + m) ε_rel`, provided
`onAccept₁` and `onAccept₂` agree whenever `gate req log = some (stmt, prf)` and straight-line
trace extraction satisfies `Rel stmt`, and every gated request has verification cost `≥ 1`. -/
theorem toOuterMeasure_runWith_verifyGatedHandler_le {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal Wit Req Log α : Type} {Resp : OracleSpec Req}
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
    (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
    (gate : Req → Log → Option (Stmt × VOLEITHProof d comLen rowLen Seed IV PreMsg))
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx Rel checkRel ε_rel)
    (onBypass : (req : Req) → Log → ProbComp (Resp req × Log))
    (onReject : (req : Req) → Resp req)
    (onAccept₁ : (req : Req) → Log → ProbComp (Resp req × Log))
    (onAccept₂ : LeafTrace d sdLen comLen Seed IV → (req : Req) → Stmt →
      VOLEITHProof d comLen rowLen Seed IV PreMsg → Log → ProbComp (Resp req × Log))
    (hAgree : ∀ tr req log stmt prf,
      gate req log = some (stmt, prf) →
      Rel stmt (extractWitnessFromTrace expand decWit tr prf) = true →
      onAccept₁ req log = onAccept₂ tr req stmt prf log)
    (log₀ : Log)
    (prog : ProbOracleComp (Resp ⊕ₒ
      VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) α)
    (reqCost : Req → ℕ)
    (hCost : ∀ req log sp, gate req log = some sp → 1 ≤ reqCost req)
    {m Q_leaf Q_FS : ℕ}
    (hm : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim reqCost (fun _ => 0))) prog m)
    (hleaf : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) prog Q_leaf)
    (hfs : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) prog Q_FS)
    (pred : α × (VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Log) → Bool) :
    ((ProbOracleComp.runWith
        (verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
          expand chalToIdx gate checkRel onBypass onReject (fun _ req _ _ => onAccept₁ req))
        prog (([], []), log₀)).map pred) true ≤
      ((ProbOracleComp.runWith
          (verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV)
            expand chalToIdx gate checkRel onBypass onReject onAccept₂)
          prog (([], []), log₀)).map pred) true +
        (voleithKSBound d comLen (Q_leaf + m * (2 ^ d - 1)) (Q_FS + m) ε_rel : ℝ≥0∞) := by
  simp only [Probability.PMF.map_apply_eq_toOuterMeasure]
  exact verifyGatedHandler_transfer expand decWit chalToIdx Rel gate checkRel onBypass onReject
    hSound (fun _ req _ _ => onAccept₁ req) onAccept₂ hAgree log₀ prog reqCost hCost
    hm hleaf hfs {x | pred x = true}

/-- Oracle specification for an adaptive `m`-call `VOLEitH` verification oracle alongside
`VOLEITHROSpec`. -/
abbrev VOLEITHVerifyOracleSpec (d comLen rowLen : ℕ) (Stmt Seed IV PreMsg : Type) :
    OracleSpec (Stmt × VOLEITHProof d comLen rowLen Seed IV PreMsg) :=
  fun _ => Bool

/-- Combined oracle allowing adaptive queries to both `Verify` (`Sum.inl`) and `VOLEITHROSpec`
(`Sum.inr`). -/
abbrev VOLEITHMultiVerifySpec (d sdLen comLen rowLen : ℕ)
    (Stmt Seed IV PreMsg Chal : Type) :=
  VOLEITHVerifyOracleSpec d comLen rowLen Stmt Seed IV PreMsg ⊕ₒ
    VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal

/-- State of the multi-verify tracking oracle: `(roState, anyExtractFailure)`. -/
abbrev VOLEITHMultiVerifyState (d sdLen comLen rowLen : ℕ)
    (Stmt Seed IV PreMsg Chal : Type) :=
  VOLEITHTraceState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal × Bool

/-- Adaptive multi-verify handler running `voleithVerifyROM` on shared lazy ROM `voleithMemoize`
and recording `anyExtractFailure = true` if any verified proof fails straight-line witness
extraction against the `H_leaf` trace captured *before* verification. -/
@[expose] noncomputable def voleithMultiVerifyHandler {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal Wit : Type}
    [BEq (LeafQuery d Seed IV)] [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
    (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool) :
    (q : (Stmt × VOLEITHProof d comLen rowLen Seed IV PreMsg) ⊕
        (LeafQuery d Seed IV ⊕ FSQuery d comLen rowLen Stmt IV PreMsg)) →
      StateT (VOLEITHMultiVerifyState d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) PMF
        (VOLEITHMultiVerifySpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal q)
  | .inl (stmt, prf), (roSt, failed) =>
    (ProbOracleComp.runWith voleithMemoize
      (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt prf) roSt).map
      fun (ok, roSt') =>
        let stepFail := ok && !Rel stmt (extractWitnessFromTrace expand decWit roSt.1 prf)
        (ok, (roSt', failed || stepFail))
  | .inr qRO, (roSt, failed) =>
    (voleithMemoize qRO roSt).map fun (ans, roSt') => (ans, (roSt', failed))

/-- Bounded, conditional step toward adaptive multi-verify VOLEitH soundness (#7068, #4987), not the
cited lemma itself: conditional on `hSound : VOLEITHSoundnessError ... ε_rel` for
single-repetition flat `2 ^ d`-leaf `leaf_hash::shake` commitments (`ProbOracleComp` query bounds,
without full multi-tree BAVC or runtime certificates), if an adaptive adversary `A` with access to
`Verify` and `VOLEITHROSpec` makes at most `m` verification queries, `Q_leaf` direct `H_leaf`
queries, and `Q_FS` direct `H_FS` queries, then against `voleithMultiVerifyHandler` the probability
that *any* verified proof fails `Rel` extraction from `tr_leaf` prior to that call is at most
`voleithKSBound d comLen (Q_leaf + m * (2 ^ d - 1)) (Q_FS + m) ε_rel : ℝ≥0`. After
[BaumBMRS2023Eprint], Lemma 4, pp. 19–20, at `µ = 1`. -/
theorem voleithMultiVerifyROM_sound_bound {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal Wit α : Type}
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
    (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx Rel checkRel ε_rel)
    (A : ProbOracleComp (VOLEITHMultiVerifySpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal) α)
    {m Q_leaf Q_FS : ℕ}
    (hm : IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) A m)
    (hleaf : IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithLeafCost)) A Q_leaf)
    (hfs : IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) voleithFSCost)) A Q_FS) :
    ((ProbOracleComp.runWith (voleithMultiVerifyHandler expand decWit chalToIdx Rel checkRel)
        A (([], []), false)).map fun (_, _, bad) => bad) true ≤
      (voleithKSBound d comLen (Q_leaf + m * (2 ^ d - 1)) (Q_FS + m) ε_rel : ℝ≥0∞) := by
  let mkH := verifyGatedHandler (comLen := comLen) (Seed := Seed) (IV := IV) (Log := Bool)
    (Resp := VOLEITHVerifyOracleSpec d comLen rowLen Stmt Seed IV PreMsg)
    expand chalToIdx (fun p _ => some p) checkRel (fun _ f => pure (false, f)) (fun _ => false)
  let onReal : LeafTrace d sdLen comLen Seed IV →
      Stmt × VOLEITHProof d comLen rowLen Seed IV PreMsg → Stmt →
      VOLEITHProof d comLen rowLen Seed IV PreMsg → Bool → ProbComp (Bool × Bool) :=
    fun tr _ stmt prf failed =>
      pure (true, failed || !Rel stmt (extractWitnessFromTrace expand decWit tr prf))
  let onIdeal : LeafTrace d sdLen comLen Seed IV →
      Stmt × VOLEITHProof d comLen rowLen Seed IV PreMsg → Stmt →
      VOLEITHProof d comLen rowLen Seed IV PreMsg → Bool → ProbComp (Bool × Bool) :=
    fun _ _ _ _ failed => pure (true, failed)
  have hmv_eq :
      voleithMultiVerifyHandler (d := d) (sdLen := sdLen) (comLen := comLen) (rowLen := rowLen)
        (Stmt := Stmt) (Seed := Seed) (IV := IV) (PreMsg := PreMsg) (Chal := Chal)
        expand decWit chalToIdx Rel checkRel = mkH onReal := by
    funext q ⟨roSt, failed⟩
    rcases q with ⟨stmt, prf⟩ | qRO
    · simp only [voleithMultiVerifyHandler, mkH, verifyGatedHandler, onReal, PMF.map]
      congr 1 with ⟨ok, roSt'⟩ : 1
      cases ok <;> simp [ProbComp.eval_pure]
    · rfl
  have hclean :
      (ProbOracleComp.runWith (mkH onIdeal) A (([], []), false)).toOuterMeasure
        {x | x.2.2 = true} = 0 :=
    ProbOracleComp.toOuterMeasure_runWith_eq_zero_of_invariant _ (fun st => st.2 = false)
      (fun q ⟨roSt, failed⟩ hf a st' hmem => by
        rcases q with ⟨stmt, prf⟩ | qRO
        · supp_cases hmem [mkH, verifyGatedHandler, onIdeal] with ⟨⟨ok, roSt'⟩, _, htail⟩
          rcases htail with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact hf
        · supp_cases hmem [mkH, verifyGatedHandler]
          exact hf)
      A rfl fun _ hx hinv => Bool.noConfusion (hinv.symm.trans hx)
  rw [hmv_eq, Probability.PMF.map_apply_eq_toOuterMeasure]
  exact (verifyGatedHandler_transfer expand decWit chalToIdx Rel (fun p _ => some p) checkRel
    (fun _ f => pure (false, f)) (fun _ => false) hSound onReal onIdeal
    (fun _ _ _ _ _ _ hrel => by simp [onReal, onIdeal, hrel])
    false A (fun _ => 1) (fun _ _ _ _ => le_rfl) hm hleaf hfs {x | x.2.2 = true}).trans_eq
    (by rw [hclean, zero_add])

/-- Probability that an adaptive prover `P` followed by `voleithVerifyROM` succeeds (`ok = true`)
while `extractWitnessFromTrace` on `P`'s pre-verification trace `tr_P` fails `Rel`. -/
@[expose] noncomputable def voleithKSFailurePMF {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal Wit : Type}
    [BEq (LeafQuery d Seed IV)] [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
    (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (P : ProbOracleComp (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
      (Stmt × VOLEITHProof d comLen rowLen Seed IV PreMsg)) : PMF Bool :=
  (ProbOracleComp.runWith voleithMemoize P ([], [])).bind fun ((stmt, prf), st_mid) =>
    (ProbOracleComp.runWith voleithMemoize
      (voleithVerifyROM (Chal := Chal) expand chalToIdx checkRel stmt prf) st_mid).map
      fun (ok, _) => ok && !Rel stmt (extractWitnessFromTrace expand decWit st_mid.1 prf)

/-- Bounded, conditional step toward straight-line VOLEitH knowledge soundness (#7068, #4987), not
the cited lemma itself: conditional on `hSound : VOLEITHSoundnessError ... ε_rel` for a single
challenge repetition (`µ = 1`) over flat `2 ^ d`-leaf `leaf_hash::shake` RO commitments
(`ProbOracleComp` query bounds, not full multi-tree BAVC or runtime certificates), running prover
`P` and extracting `w* = extractWitnessFromTrace` from `tr_P` without rewinding prior to
`voleithVerifyROM` fails with probability at most
`voleithKSBound d comLen (Q_leaf + (2 ^ d - 1)) (Q_FS + 1) ε_rel : ℝ≥0`. After
[BaumBMRS2023Eprint], Lemma 4, pp. 19–20. -/
theorem voleithKnowledgeSoundness_bound {d sdLen comLen rowLen : ℕ}
    {Stmt Seed IV PreMsg Chal Wit : Type}
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen Stmt IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen) (decWit : BitString rowLen → Wit)
    (chalToIdx : Chal → Fin (2 ^ d)) (Rel : Stmt → Wit → Bool)
    (checkRel : Stmt → (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx Rel checkRel ε_rel)
    (P : ProbOracleComp (VOLEITHROSpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
      (Stmt × VOLEITHProof d comLen rowLen Seed IV PreMsg))
    {Q_leaf Q_FS : ℕ}
    (hleaf : IsCostBounded (Sum.elim (fun _ => 0) voleithLeafCost) P Q_leaf)
    (hfs : IsCostBounded (Sum.elim (fun _ => 0) voleithFSCost) P Q_FS) :
    (voleithKSFailurePMF expand decWit chalToIdx Rel checkRel P) true ≤
      (voleithKSBound d comLen (Q_leaf + (2 ^ d - 1)) (Q_FS + 1) ε_rel : ℝ≥0∞) := by
  let A : ProbOracleComp (VOLEITHMultiVerifySpec d sdLen comLen rowLen Stmt Seed IV PreMsg Chal)
      Bool := do
    let sp ← ProbOracleComp.simulate (fun q => ProbOracleComp.query (Sum.inr q)) P
    ProbOracleComp.query (Sum.inl sp)
  have hcost (c₁ : _ → ℕ) (c₂ : _ → ℕ) {n₁ n₂ : ℕ}
      (hP : IsCostBounded (Sum.elim (fun _ => 0) c₂) P n₁) (hQ : ∀ sp, c₁ sp ≤ n₂) :
      IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim c₁ c₂)) A (n₁ + n₂) :=
    (ProbOracleComp.isCostBounded_simulate (fun q =>
      ProbOracleComp.isCostBounded_query _ (Sum.inr q)) hP).bind fun sp =>
      (ProbOracleComp.isCostBounded_query _ (Sum.inl sp)).mono (hQ sp)
  have hm := hcost _ _ (IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) P)
    (fun _ => le_rfl : ∀ _, 1 ≤ 1)
  have hleafA := hcost _ _ hleaf (fun _ => le_rfl : ∀ _, 0 ≤ 0)
  have hfsA := hcost _ _ hfs (fun _ => le_rfl : ∀ _, 0 ≤ 0)
  have heq :
      ((ProbOracleComp.runWith (voleithMultiVerifyHandler expand decWit chalToIdx Rel checkRel)
          A (([], []), false)).map fun (_, _, bad) => bad) =
        voleithKSFailurePMF expand decWit chalToIdx Rel checkRel P := by
    have hP_lift :
        ProbOracleComp.runWith (voleithMultiVerifyHandler expand decWit chalToIdx Rel checkRel)
            (ProbOracleComp.simulate (fun q => ProbOracleComp.query (Sum.inr q)) P)
            (([], []), false) =
          (ProbOracleComp.runWith voleithMemoize P ([], [])).map fun (a, roSt') =>
            (a, (roSt', false)) := by
      simp only [runWith_norm]
      exact (ProbOracleComp.runWith_map_state voleithMemoize _ (·, false)
        (fun _ _ => rfl) P ([], [])).symm
    simp only [A, voleithKSFailurePMF, runWith_norm, hP_lift, pmf_norm]
    congr 1
    funext ⟨⟨stmt, prf⟩, st_mid⟩
    simp only [voleithMultiVerifyHandler, pmf_norm, Bool.false_or]
  rw [← heq]
  simpa only [add_zero, zero_add, one_mul] using voleithMultiVerifyROM_sound_bound expand decWit
    chalToIdx Rel checkRel hSound A hm hleafA hfsA

end VerifyGatedBridge

end Cslib.Crypto.Protocols.VOLE
