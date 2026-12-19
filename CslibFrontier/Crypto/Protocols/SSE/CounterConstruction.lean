/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Protocols.SSE.Core
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Forward-Private Counter-Based Dynamic SSE

This module constructs a per-keyword counter-PRF forward-private dynamic SSE scheme with `O(|W|)`
client state and `O(a_w)` search tokens—inspired by [Bost2016]'s per-keyword counter paradigm
without Sophos's `O(1)` trapdoor-permutation compression—in two models:
* `counterIdealSSE`: each update draws a fresh uniform `(tag, mask)` in `Tag × Mask`, storing
  `⟨tag, mask + codec.encode kind ind⟩` at the server; `search(w)` reveals the chronological
  `(tag, mask)` list for `w`.
* `counterPRFSSE`: stores only `(key, ctr : W → ℕ)` at the client (`O(|W|)` client storage) and
  derives `(tag, mask) = F key (w, c)` via a finite pseudorandom function `F`.

## Main definitions

* `Cslib.Crypto.Protocols.SSE.PayloadCodec`, `zmodPayloadCodec`: reversible encoding of
  `(UpdateKind, Id)` payloads into a finite additive mask group.
* `Cslib.Crypto.Protocols.SSE.CounterEntry`, `CounterToken`, `CounterServerState`,
  `CounterIdealClientState`, `CounterPRFClientState`: encrypted table and client state structures.
* `Cslib.Crypto.Protocols.SSE.counterIdealSSE`, `counterForwardLeakage`, `counterSSESimulator`:
  idealized uniform-tag/one-time-pad forward-private dynamic SSE and its explicit simulator.
* `Cslib.Crypto.Protocols.SSE.counterPRFSSE`, `counterSSEPRFReduction`, `counterPRFEvalOps`,
  `counterPRFCorrectnessAdv`: PRF-derived dynamic SSE and its explicit finite-PRF distinguishers
  for forward privacy and correctness.

## Main results

* `Cslib.Crypto.Protocols.SSE.counterIdealSSE_advantage_eq_zero`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_forwardPrivate`: exact `Game.advantage = 0`
  adaptive forward privacy in the uniform-tag/OTP model.
* `Cslib.Crypto.Protocols.SSE.counterDetEval_eq_evalResults_of_inj`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_evalOps_eq_counterDetEval`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_correctness_failure_le`,
  `Cslib.Crypto.Protocols.SSE.counterIdealSSE_correct_of_numUpdates_le_one`: deterministic
  collision-free correctness, exact birthday-bound correctness (`≤ (u.choose 2) / |Tag|`), and
  probability-`1` correctness for `≤ 1` update.
* `Cslib.Crypto.Protocols.SSE.isQueryBounded_counterSSEPRFReduction`,
  `Cslib.Crypto.Protocols.SSE.eval_prfRealExperiment_counterSSEPRFReduction`,
  `Cslib.Crypto.Protocols.SSE.eval_prfIdealExperiment_counterSSEPRFReduction`,
  `Cslib.Crypto.Protocols.SSE.counterPRFSSE_advantage_le_of_prf_queryBound`: exact two-world PRF
  law equivalence, `A.numSteps` query bound, and query-only finite-type forward-privacy transfer
  lemma (see `## Scope` and `#5293`).
* `Cslib.Crypto.Protocols.SSE.isQueryBounded_counterPRFCorrectnessAdv`,
  `Cslib.Crypto.Protocols.SSE.eval_prfRealExperiment_counterPRFCorrectnessAdv`,
  `Cslib.Crypto.Protocols.SSE.eval_prfIdealExperiment_counterPRFCorrectnessAdv`,
  `Cslib.Crypto.Protocols.SSE.counterPRFSSE_correctness_failure_le_add_prf_advantage`,
  `Cslib.Crypto.Protocols.SSE.counterPRFSSE_correctness_failure_le_of_prf_queryBound`: exact
  `numUpdates ops`-query direct reduction bound and query-only finite-type correctness-failure
  transfer lemma (`≤ (u.choose 2) / |Tag| + ε`) for `counterPRFSSE` (see `## Scope` and `#5293`).

## Scope

* Both `counterIdealSSE` and `counterPRFSSE` start from `Database.empty` (matching [Bost2016]'s
  empty-setup dynamic SSE convention).
* `counterPRFSSE` transmits all `ctr w` search tokens (`O(a_w)` search communication) derived from
  a plain finite PRF rather than [Bost2016] Sophos's `O(1)` trapdoor-permutation chain.
* `Cslib.Crypto.PRF` quantifies over computationally unbounded (time-unbounded) `q`-query adaptive
  oracle distinguishers (`PRF.Adversary`), so `counterPRFSSE_advantage_le_of_prf_queryBound` and
  `counterPRFSSE_correctness_failure_le_of_prf_queryBound` are query-only finite-type transfer
  lemmas—unsatisfiable with small `ε` for short-key PRFs once `q * log |Tag × Mask| > log |Key|`,
  not uniform PPT computational security theorems. Uniform PPT machine-time certification is
  tracked in `#5293`.

## References

* [Bost2016] Raphaël Bost, *Σoφoς: Forward Secure Searchable Encryption*, ACM CCS 2016.
-/

public section

namespace Cslib.Crypto.Protocols.SSE

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Payload Masking and Table Replay -/

/-- Encoding and decoding of `(UpdateKind, Id)` payloads into a finite additive mask group
`Mask`. -/
structure PayloadCodec (Id Mask : Type) where
  /-- Encode an update kind and document identifier into `Mask`. -/
  encode : UpdateKind → Id → Mask
  /-- Decode a mask-group element back into `(UpdateKind, Id)`. -/
  decode : Mask → UpdateKind × Id
  /-- Decoding is a left inverse to encoding. -/
  decode_encode : ∀ kind ind, decode (encode kind ind) = (kind, ind)

attribute [simp, scoped grind =] PayloadCodec.decode_encode

/-- Concrete `PayloadCodec` encoding `(UpdateKind, ZMod M)` into the additive group
`ZMod 2 × ZMod M`. -/
@[expose] def zmodPayloadCodec (M : ℕ) : PayloadCodec (ZMod M) (ZMod 2 × ZMod M) where
  encode kind ind := (match kind with | .add => 0 | .del => 1, ind)
  decode p := (if p.1 = 0 then .add else .del, p.2)
  decode_encode kind ind := by cases kind <;> simp

/-- Encrypted server-table entry `(tag, ciphertext)` stored by the counter-based SSE schemes. -/
@[ext]
structure CounterEntry (Tag Mask : Type) where
  /-- Pseudorandom or uniform slot tag addressing this update. -/
  tag : Tag
  /-- One-time-masked update payload `mask + encode(kind, ind)`. -/
  ciphertext : Mask
  deriving DecidableEq, Repr

/-- Per-update search token `(tag, mask)` revealed during `search(w)`. -/
@[ext]
structure CounterToken (Tag Mask : Type) where
  /-- Slot tag to look up in the server table. -/
  tag : Tag
  /-- Mask cancelling the one-time pad on the stored ciphertext. -/
  mask : Mask
  deriving DecidableEq, Repr

/-- Server state of the counter-based SSE schemes: append-only list of encrypted entries. -/
structure CounterServerState (Tag Mask : Type) where
  /-- Encrypted table entries stored on the server. -/
  table : List (CounterEntry Tag Mask)
  deriving DecidableEq

/-- Client state for the ideal uniform-tag/OTP counter SSE storing per-keyword token lists. -/
structure CounterIdealClientState (W Tag Mask : Type) where
  /-- Chronological list of `(tag, mask)` tokens generated for each keyword. -/
  entries : W → List (CounterToken Tag Mask)

/-- Apply one search token `tok` by looking up `tok.tag` in `table`, unmasking its ciphertext, and
updating the active document set `acc`. -/
@[expose] def applyCounterToken {Id Tag Mask : Type} [DecidableEq Id] [DecidableEq Tag]
    [AddCommGroup Mask] (codec : PayloadCodec Id Mask) (table : List (CounterEntry Tag Mask))
    (acc : Finset Id) (tok : CounterToken Tag Mask) : Finset Id :=
  match table.find? fun e => e.tag == tok.tag with
  | none => acc
  | some e =>
    match codec.decode (e.ciphertext - tok.mask) with
    | (.add, ind) => insert ind acc
    | (.del, ind) => acc.erase ind

/-- Reconstruct the matching document set for a keyword by replaying its chronological token list
against `table`. -/
@[expose] def evalCounterSearch {Id Tag Mask : Type} [DecidableEq Id] [DecidableEq Tag]
    [AddCommGroup Mask] (codec : PayloadCodec Id Mask) (table : List (CounterEntry Tag Mask))
    (tokens : List (CounterToken Tag Mask)) : Finset Id :=
  tokens.foldl (applyCounterToken codec table) ∅

/-! ### Ideal Uniform-Tag / OTP Forward-Private Counter SSE -/

/-- **Ideal uniform-tag / OTP forward-private dynamic SSE (`counterIdealSSE`)**: each update draws
a fresh uniform `(tag, mask)` in `Tag × Mask`, masks `(kind, ind)` via `mask + codec.encode kind
ind`, and appends `⟨tag, ct⟩` to the server table; `search(w)` reveals the chronological list of
`(tag, mask)` pairs for `w` ([Bost2016] idealized counter-based paradigm). -/
@[expose] noncomputable def counterIdealSSE {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) :
    DynamicSSEScheme W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask)) where
  ClientState := CounterIdealClientState W Tag Mask
  ServerState := CounterServerState Tag Mask
  setup _ := PMF.pure ⟨⟨fun _ => []⟩, ⟨[]⟩, ()⟩
  update cSt sSt kind w ind :=
    (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
      let tok : CounterToken Tag Mask := ⟨p.1, p.2⟩
      let entry : CounterEntry Tag Mask := ⟨p.1, p.2 + codec.encode kind ind⟩
      { clientState := ⟨Function.update cSt.entries w (cSt.entries w ++ [tok])⟩
        serverState := ⟨entry :: sSt.table⟩
        updateView := entry }
  search cSt sSt w :=
    let tokens := cSt.entries w
    PMF.pure
      { result := evalCounterSearch codec sSt.table tokens
        clientState := cSt
        serverState := sSt
        searchView := tokens }

/-- Forward-private leakage profile for `counterIdealSSE` and `counterPRFSSE`: setup and update
leak only `Unit`, while `search(w)` leaks the chronological list of update records on `w`. -/
@[expose] def counterForwardLeakage (W Id : Type) [DecidableEq W] :
    LeakageProfile W Id Unit (List (UpdateRecord Id)) Unit where
  lSetup _ := ()
  lSearch _ hist w := histUpdateRecords hist w
  lUpdate _ _ _ _ _ := ()

/-- `counterForwardLeakage` is strictly forward-private (update leakage is constant `()`). -/
theorem isForwardPrivate_counterForwardLeakage (W Id : Type) [DecidableEq W] :
    IsForwardPrivateLeakage (counterForwardLeakage W Id) :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Explicit stateful simulator for `counterIdealSSE` and `counterPRFSSE` using strictly
forward-private leakage `counterForwardLeakage`: samples uniform `(tag, ct)` on every update and
reconstructs `mask = ct - codec.encode kind ind` on search. -/
@[expose] noncomputable def counterSSESimulator {Id Tag Mask : Type}
    [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask) :
    SSESimulator Unit (List (UpdateRecord Id)) Unit
      Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask)) where
  SimState := List (Option (CounterEntry Tag Mask))
  simSetup _ := PMF.pure ⟨[], ()⟩
  simUpdate simSt _ :=
    (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
      let entry : CounterEntry Tag Mask := ⟨p.1, p.2⟩
      ⟨simSt ++ [some entry], entry⟩
  simSearch simSt recs :=
    let tokens := recs.filterMap fun rec =>
      (simSt[rec.timestamp]?.join).map fun e =>
        CounterToken.mk e.tag (e.ciphertext - codec.encode rec.kind rec.docId)
    PMF.pure ⟨simSt ++ [none], tokens⟩

private def CounterSimRel {W Id Tag Mask : Type} [DecidableEq W] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (cSt : CounterIdealClientState W Tag Mask)
    (simSt : List (Option (CounterEntry Tag Mask))) (hist : List (SSEOp W Id)) : Prop :=
  simSt.length = hist.length ∧
  ∀ w, cSt.entries w = (histUpdateRecords hist w).filterMap fun rec =>
    (simSt[rec.timestamp]?.join).map fun e =>
      CounterToken.mk e.tag (e.ciphertext - codec.encode rec.kind rec.docId)

private lemma filterMap_append_of_lt {Id Tag Mask : Type} [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (recs : List (UpdateRecord Id))
    (simSt extra : List (Option (CounterEntry Tag Mask)))
    (hlt : ∀ r ∈ recs, r.timestamp < simSt.length) :
    (recs.filterMap fun rec =>
      ((simSt ++ extra)[rec.timestamp]?.join).map fun e =>
        CounterToken.mk e.tag (e.ciphertext - codec.encode rec.kind rec.docId)) =
    (recs.filterMap fun rec =>
      (simSt[rec.timestamp]?.join).map fun e =>
        CounterToken.mk e.tag (e.ciphertext - codec.encode rec.kind rec.docId)) := by
  induction recs with
  | nil => rfl
  | cons r rest ih =>
    have hr := hlt r List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.timestamp < simSt.length :=
      fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    simp only [List.filterMap_cons, List.getElem?_append_left hr, ih hrest]

private lemma sseRealSteps_counterIdeal_eq_ideal {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (db₀ : Database W Id)
    (nextOp : Unit → List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (remaining : ℕ) (cSt : CounterIdealClientState W Tag Mask)
    (sSt : CounterServerState Tag Mask) (simSt : List (Option (CounterEntry Tag Mask)))
    (hist : List (SSEOp W Id))
    (views : List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask))))
    (hrel : CounterSimRel codec cSt simSt hist) :
    sseRealSteps (counterIdealSSE codec) nextOp () remaining cSt sSt views =
      sseIdealSteps (counterForwardLeakage W Id) (counterSSESimulator codec) db₀ nextOp ()
        remaining simSt hist views := by
  induction remaining generalizing cSt sSt simSt hist views with
  | zero => rfl
  | succ m ih =>
    dsimp only [sseRealSteps, sseIdealSteps]
    cases nextOp () views with
    | search w =>
      change ((counterIdealSSE codec).search cSt sSt w).bind _ =
        ((counterSSESimulator codec).simSearch simSt
          ((counterForwardLeakage W Id).lSearch db₀ hist w)).bind _
      dsimp only [counterIdealSSE, counterSSESimulator, counterForwardLeakage]
      simp only [PMF.pure_bind]
      rw [← hrel.2 w]
      refine ih cSt sSt (simSt ++ [none]) (hist ++ [.search w]) _ ⟨by simp [hrel.1], fun w' => ?_⟩
      rw [histUpdateRecords_append_search,
        filterMap_append_of_lt codec _ simSt [none] fun r hr => by
          rw [hrel.1]; exact timestamp_lt_length_of_mem_histUpdateRecords hr]
      exact hrel.2 w'
    | update kind w ind =>
      change ((counterIdealSSE codec).update cSt sSt kind w ind).bind _ =
        ((counterSSESimulator codec).simUpdate simSt
          ((counterForwardLeakage W Id).lUpdate db₀ hist kind w ind)).bind _
      dsimp only [counterIdealSSE, counterSSESimulator, counterForwardLeakage]
      simp only [PMF.bind_map]
      dsimp only [Function.comp_def]
      let e : (Tag × Mask) ≃ (Tag × Mask) :=
        Equiv.prodCongr (Equiv.refl Tag) (Equiv.addRight (codec.encode kind ind))
      relabel_uniform e with p
      have hsub : e p = (p.1, p.2 + codec.encode kind ind) := rfl
      have hmask : (e p).2 - codec.encode kind ind = p.2 := by
        simp [hsub]
      refine ih _ _ (simSt ++ [some ⟨(e p).1, (e p).2⟩]) (hist ++ [.update kind w ind]) _
        ⟨by simp [hrel.1], fun w' => ?_⟩
      rw [histUpdateRecords_append_update, List.filterMap_append,
        filterMap_append_of_lt codec _ simSt [some ⟨(e p).1, (e p).2⟩] fun r hr => by
          rw [hrel.1]; exact timestamp_lt_length_of_mem_histUpdateRecords hr]
      by_cases hw : w' = w
      · subst hw
        simp [Function.update, hrel.2 w', ← hrel.1, hsub]
      · simp [Function.update, hw, Ne.symm hw, hrel.2 w']

/-- **Exact transcript equality for `counterIdealSSE`**: for every adaptive adversary `A`, the
real-world transcript distribution of `counterIdealSSE` coincides identically with the ideal-world
transcript of `counterSSESimulator` under strictly forward-private leakage
`counterForwardLeakage`. -/
theorem sseRealTranscript_counterIdealSSE_eq_ideal {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (A : SSEAdversary W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) :
    sseRealTranscript (counterIdealSSE codec) A =
      sseIdealTranscript (counterForwardLeakage W Id) (counterSSESimulator codec) A := by
  simp only [sseRealTranscript, sseIdealTranscript, counterIdealSSE, counterSSESimulator,
    PMF.pure_bind]
  exact sseRealSteps_counterIdeal_eq_ideal codec A.initDB A.nextOp A.numSteps
    ⟨fun _ => []⟩ ⟨[]⟩ [] [] [] ⟨rfl, fun _ => rfl⟩

/-- **Exact `0`-advantage adaptive forward privacy of `counterIdealSSE`**: every adaptive adversary
has distinguishing advantage `0` between `counterIdealSSE` and `counterSSESimulator`. -/
theorem counterIdealSSE_advantage_eq_zero {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (A : SSEAdversary W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) :
    Game.advantage (sseRealGame (counterIdealSSE codec) A)
      (sseIdealGame (counterForwardLeakage W Id) (counterSSESimulator codec) A) = 0 := by
  simp [sseRealGame, sseIdealGame, sseRealTranscript_counterIdealSSE_eq_ideal]

/-- **Asymptotic forward privacy of `counterIdealSSE` families**: across any parameter families
`(W, Id, Tag, Mask, codec)` and any admissibility predicate, `counterIdealSSE` satisfies
`ForwardPrivate` with exact `0` error. -/
theorem counterIdealSSE_forwardPrivate
    {W Id Tag Mask : ℕ → Type}
    [∀ n, DecidableEq (W n)] [∀ n, DecidableEq (Id n)] [∀ n, DecidableEq (Tag n)]
    [∀ n, Fintype (Tag n)] [∀ n, Nonempty (Tag n)]
    [∀ n, AddCommGroup (Mask n)] [∀ n, Fintype (Mask n)]
    (codec : ∀ n, PayloadCodec (Id n) (Mask n))
    (Admissible : (∀ n, SSEAdversary (W n) (Id n) Unit
      (CounterEntry (Tag n) (Mask n)) (List (CounterToken (Tag n) (Mask n)))) → Prop) :
    ForwardPrivate (fun n => counterIdealSSE (W := W n) (codec n))
      (fun n => counterForwardLeakage (W n) (Id n)) Admissible :=
  ⟨fun n => isForwardPrivate_counterForwardLeakage (W n) (Id n),
    fun n => counterSSESimulator (codec n),
    fun A _ => by simp [counterIdealSSE_advantage_eq_zero]⟩

/-! ### Deterministic and Probabilistic Correctness of `counterIdealSSE` -/

/-- Deterministic replay of `ops` under pre-sampled update `(tag, mask)` vectors. -/
@[expose] def counterDetEval {W Id Tag Mask : Type} [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [AddCommGroup Mask] (codec : PayloadCodec Id Mask) :
    (ops : List (SSEOp W Id)) → (Fin (numUpdates ops) → Tag × Mask) →
      CounterIdealClientState W Tag Mask → CounterServerState Tag Mask →
      List (Option (Finset Id))
  | [], _, _, _ => []
  | .update kind w ind :: rest, draws, cSt, sSt =>
    let p := draws ⟨0, Nat.succ_pos _⟩
    let tok : CounterToken Tag Mask := ⟨p.1, p.2⟩
    let entry : CounterEntry Tag Mask := ⟨p.1, p.2 + codec.encode kind ind⟩
    none :: counterDetEval codec rest (fun i => draws i.succ)
      ⟨Function.update cSt.entries w (cSt.entries w ++ [tok])⟩ ⟨entry :: sSt.table⟩
  | .search w :: rest, draws, cSt, sSt =>
    some (evalCounterSearch codec sSt.table (cSt.entries w)) ::
      counterDetEval codec rest draws cSt sSt

private lemma evalCounterSearch_of_nodup {Id Tag Mask : Type} [DecidableEq Id] [DecidableEq Tag]
    [AddCommGroup Mask] (codec : PayloadCodec Id Mask) (table : List (CounterEntry Tag Mask))
    (tokens : List (CounterToken Tag Mask)) (acc : Finset Id)
    (e : CounterEntry Tag Mask)
    (hmem : ∀ tok ∈ tokens, tok.tag ≠ e.tag) :
    tokens.foldl (applyCounterToken codec (e :: table)) acc =
      tokens.foldl (applyCounterToken codec table) acc := by
  induction tokens generalizing acc with
  | nil => rfl
  | cons tok rest ih =>
    have hne : (e.tag == tok.tag) = false :=
      beq_false_of_ne (Ne.symm (hmem tok List.mem_cons_self))
    simp only [List.foldl_cons, applyCounterToken, List.find?_cons, hne]
    exact ih _ fun t ht => hmem t (List.mem_cons_of_mem _ ht)

/-- **Deterministic collision-free correctness**: whenever the update tags drawn for `ops` are
pairwise distinct and disjoint from all tags already in `sSt.table`, `counterDetEval` returns the
exact plaintext database results `db.evalResults ops`. -/
theorem counterDetEval_eq_evalResults_of_inj {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (ops : List (SSEOp W Id))
    (draws : Fin (numUpdates ops) → Tag × Mask)
    (db : Database W Id) (cSt : CounterIdealClientState W Tag Mask)
    (sSt : CounterServerState Tag Mask)
    (hdb : ∀ w, evalCounterSearch codec sSt.table (cSt.entries w) = db.docs w)
    (hseen : ∀ w, ∀ tok ∈ cSt.entries w, ∃ e ∈ sSt.table, e.tag = tok.tag)
    (hfresh : ∀ i : Fin (numUpdates ops), ∀ e ∈ sSt.table, e.tag ≠ (draws i).1)
    (hinj : Function.Injective (fun i => (draws i).1)) :
    counterDetEval codec ops draws cSt sSt = db.evalResults ops := by
  induction ops generalizing db cSt sSt with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | search w =>
      simp only [counterDetEval, Database.evalResults_cons_search, hdb w]
      exact congrArg _ (ih draws db cSt sSt hdb hseen hfresh hinj)
    | update kind w ind =>
      dsimp only [numUpdates] at draws hfresh hinj ⊢
      simp only [counterDetEval, Database.evalResults_cons_update]
      congr 1
      let p := draws ⟨0, Nat.succ_pos _⟩
      let tok : CounterToken Tag Mask := ⟨p.1, p.2⟩
      let entry : CounterEntry Tag Mask := ⟨p.1, p.2 + codec.encode kind ind⟩
      have hne_table : ∀ e ∈ sSt.table, e.tag ≠ entry.tag :=
        fun e he => hfresh ⟨0, Nat.succ_pos _⟩ e he
      have hne_tok : ∀ w', ∀ t ∈ cSt.entries w', t.tag ≠ entry.tag := fun w' t ht => by
        obtain ⟨e, he, hte⟩ := hseen w' t ht
        rw [← hte]
        exact hne_table e he
      refine ih (fun i => draws i.succ) (db.applyOp (.update kind w ind)) _ _ ?_ ?_ ?_ ?_
      · intro w'
        have hprev :
            evalCounterSearch codec (entry :: sSt.table) (cSt.entries w') = db.docs w' := by
          rw [evalCounterSearch, evalCounterSearch_of_nodup codec sSt.table _ ∅ entry (hne_tok w')]
          exact hdb w'
        by_cases hw : w' = w
        · subst hw
          simp only [Function.update_self, evalCounterSearch, List.foldl_append, List.foldl_cons,
            List.foldl_nil]
          change applyCounterToken codec (entry :: sSt.table)
            (evalCounterSearch codec (entry :: sSt.table) (cSt.entries w')) tok = _
          rw [hprev]
          cases kind <;> simp [applyCounterToken, entry, tok, codec.decode_encode]
        · simp only [Function.update_of_ne hw]
          change evalCounterSearch codec (entry :: sSt.table) (cSt.entries w') = _
          rw [hprev]
          cases kind <;> simp [hw]
      · intro w' t ht
        by_cases hw : w' = w
        · subst hw
          simp only [Function.update_self, List.mem_append, List.mem_singleton] at ht
          rcases ht with ht | rfl
          · obtain ⟨e, he, hte⟩ := hseen w' t ht
            exact ⟨e, List.mem_cons_of_mem _ he, hte⟩
          · exact ⟨entry, List.mem_cons_self, rfl⟩
        · simp only [Function.update_of_ne hw] at ht
          obtain ⟨e, he, hte⟩ := hseen w' t ht
          exact ⟨e, List.mem_cons_of_mem _ he, hte⟩
      · intro i e he
        rcases List.mem_cons.mp he with rfl | he
        · intro heq
          exact Fin.succ_ne_zero i (hinj heq.symm)
        · exact hfresh i.succ e he
      · intro i j hij
        exact Fin.succ_injective _ (hinj hij)

/-- `counterIdealSSE.evalOps` has the exact same output distribution as running `counterDetEval`
over `numUpdates ops` independent uniform `(Tag × Mask)` draws. -/
theorem counterIdealSSE_evalOps_eq_counterDetEval {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    (ops : List (SSEOp W Id)) (cSt : CounterIdealClientState W Tag Mask)
    (sSt : CounterServerState Tag Mask) :
    (counterIdealSSE codec).evalOps cSt sSt ops =
      (PMF.uniformOfFintype (Fin (numUpdates ops) → Tag × Mask)).map fun draws =>
        counterDetEval codec ops draws cSt sSt := by
  induction ops generalizing cSt sSt with
  | nil =>
    exact (PMF.map_const _ _).symm
  | cons op rest ih =>
    cases op with
    | search w =>
      simp only [DynamicSSEScheme.evalOps]
      have hstep : (counterIdealSSE codec).search cSt sSt w =
          PMF.pure ⟨evalCounterSearch codec sSt.table (cSt.entries w), cSt, sSt, cSt.entries w⟩ :=
        rfl
      rw [hstep, PMF.pure_bind, ih, PMF.map_comp]
      rfl
    | update kind w ind =>
      simp only [DynamicSSEScheme.evalOps]
      have hstep : (counterIdealSSE codec).update cSt sSt kind w ind =
          (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
            ⟨⟨Function.update cSt.entries w (cSt.entries w ++ [⟨p.1, p.2⟩])⟩,
              ⟨⟨p.1, p.2 + codec.encode kind ind⟩ :: sSt.table⟩,
              ⟨p.1, p.2 + codec.encode kind ind⟩⟩ := rfl
      rw [hstep, PMF.bind_map]
      have hright :
          (PMF.uniformOfFintype (Fin (numUpdates (.update kind w ind :: rest)) → Tag × Mask)).map
              (fun draws => counterDetEval codec (.update kind w ind :: rest) draws cSt sSt) =
            (PMF.uniformOfFintype (Fin (numUpdates rest + 1) → Tag × Mask)).map
              (fun draws =>
                let p := draws 0
                none :: counterDetEval codec rest (fun i => draws i.succ)
                  ⟨Function.update cSt.entries w (cSt.entries w ++ [⟨p.1, p.2⟩])⟩
                  ⟨⟨p.1, p.2 + codec.encode kind ind⟩ :: sSt.table⟩) := rfl
      rw [hright, Probability.PMF.uniformOfFintype_fin_succ, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun p => ?_)
      dsimp only [Function.comp_def]
      rw [ih, PMF.map_comp, PMF.map_comp]
      rfl

/-- **Probabilistic correctness bound for `counterIdealSSE`**: over any operation list `ops` with
`u = numUpdates ops` updates starting from `Database.empty`, the probability that any search fails
to match the exact plaintext database `Database.empty.evalResults ops` is at most
`(u.choose 2 : ℝ) / Fintype.card Tag` (the exact tag-collision birthday bound). -/
theorem counterIdealSSE_correctness_failure_le {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (ops : List (SSEOp W Id)) :
    Pr[((counterIdealSSE (Tag := Tag) codec).correctnessGame Database.empty ops).map Bool.not] ≤
      ((numUpdates ops).choose 2 : ℝ) / Fintype.card Tag := by
  have hrun : (counterIdealSSE (Tag := Tag) codec).runResults Database.empty ops =
      (PMF.uniformOfFintype (Fin (numUpdates ops) → Tag × Mask)).map fun draws =>
        counterDetEval codec ops draws ⟨fun _ => []⟩ ⟨[]⟩ := by
    have hsetup : (counterIdealSSE (W := W) (Tag := Tag) codec).setup Database.empty =
        PMF.pure ⟨⟨fun _ => []⟩, ⟨[]⟩, ()⟩ := rfl
    rw [DynamicSSEScheme.runResults, hsetup, PMF.pure_bind]
    exact counterIdealSSE_evalOps_eq_counterDetEval codec ops ⟨fun _ => []⟩ ⟨[]⟩
  have hmap :
      ((counterIdealSSE (Tag := Tag) codec).correctnessGame Database.empty ops).map Bool.not =
      (PMF.uniformOfFintype (Fin (numUpdates ops) → Tag × Mask)).map fun draws =>
        decide (counterDetEval codec ops draws ⟨fun _ => []⟩ ⟨[]⟩ ≠
          Database.empty.evalResults ops) := by
    simp only [DynamicSSEScheme.correctnessGame, hrun, PMF.map_comp]
    rfl
  rw [hmap, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hsub : (fun draws : Fin (numUpdates ops) → Tag × Mask =>
      decide (counterDetEval codec ops draws ⟨fun _ => []⟩ ⟨[]⟩ ≠
        Database.empty.evalResults ops)) ⁻¹' {true} ⊆
      (fun draws : Fin (numUpdates ops) → Tag × Mask => fun i => (draws i).1) ⁻¹'
        {f | ¬ Function.Injective f} := fun draws hdraws => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hdraws ⊢
    intro hinj
    exact hdraws (counterDetEval_eq_evalResults_of_inj codec ops draws Database.empty
      ⟨fun _ => []⟩ ⟨[]⟩ (fun w => by simp [evalCounterSearch])
      (fun _ _ h => by cases h) (fun _ _ h => by cases h) hinj)
  have hfst : (PMF.uniformOfFintype (Fin (numUpdates ops) → Tag × Mask)).map
      (fun draws i => (draws i).1) = PMF.uniformOfFintype (Fin (numUpdates ops) → Tag) := by
    let e :=
      (Equiv.arrowProdEquivProdArrow (Fin (numUpdates ops)) (fun _ => Tag) (fun _ => Mask)).symm
    have hprod : (PMF.uniformOfFintype (Fin (numUpdates ops) → Tag × Mask)) =
        (PMF.uniformOfFintype ((Fin (numUpdates ops) → Tag) × (Fin (numUpdates ops) → Mask))).map
          e := by
      relabel_uniform e
    rw [hprod, PMF.map_comp]
    exact Probability.PMF.uniformOfFintype_prod_map_fst
  have hle_enn :
      ((PMF.uniformOfFintype (Fin (numUpdates ops) → Tag × Mask)).toOuterMeasure
        ((fun draws => decide (counterDetEval codec ops draws ⟨fun _ => []⟩ ⟨[]⟩ ≠
          Database.empty.evalResults ops)) ⁻¹' {true})) ≤
      (((numUpdates ops).choose 2 : ENNReal) / Fintype.card Tag) := by
    calc _ ≤ (PMF.uniformOfFintype (Fin (numUpdates ops) → Tag × Mask)).toOuterMeasure
          ((fun draws i => (draws i).1) ⁻¹' {f | ¬ Function.Injective f}) :=
        MeasureTheory.measure_mono hsub
      _ = (PMF.uniformOfFintype (Fin (numUpdates ops) → Tag)).toOuterMeasure
          {f | ¬ Function.Injective f} := by
        rw [← PMF.toOuterMeasure_map_apply, hfst]
      _ ≤ (((numUpdates ops).choose 2 : ENNReal) / Fintype.card Tag) := by
        simpa [Fintype.card_fin] using
          Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le
            (Fin (numUpdates ops)) Tag
  have hcard : (Fintype.card Tag : ENNReal) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at hle_enn
  exact hle_enn

/-- Exact correctness of `counterIdealSSE` on any operation sequence with at most one update. -/
theorem counterIdealSSE_correct_of_numUpdates_le_one {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask)
    {ops : List (SSEOp W Id)} (hu : numUpdates ops ≤ 1) :
    Pr[(counterIdealSSE (Tag := Tag) codec).correctnessGame Database.empty ops] = 1 := by
  have hfail := counterIdealSSE_correctness_failure_le (Tag := Tag) codec ops
  have hch : (numUpdates ops).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  rw [hch, Nat.cast_zero, zero_div] at hfail
  have hfail0 :
      Pr[((counterIdealSSE (Tag := Tag) codec).correctnessGame Database.empty ops).map Bool.not] =
        0 :=
    le_antisymm hfail ENNReal.toReal_nonneg
  have hsum := congrArg (fun x : ℝ≥0 => (x : ℝ))
    (Game.succProbability_add_failProbability
      ((counterIdealSSE (Tag := Tag) codec).correctnessGame Database.empty ops))
  have hnot : (Game.failProbability
      ((counterIdealSSE (Tag := Tag) codec).correctnessGame Database.empty ops) : ℝ) = 0 := by
    rw [← Game.succProbability_not, Game.coe_succProbability]
    exact hfail0
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability] at hsum
  linarith

/-! ### PRF-Derived Counter SSE and Concrete Finite-PRF Reduction -/

/-- Client state for the PRF-based counter SSE holding only the secret PRF key and per-keyword
update counter (`O(|W|)` client storage, storing no document identifiers or past tags). -/
structure CounterPRFClientState (Key W : Type) where
  /-- Secret key for the pseudorandom function `F`. -/
  key : Key
  /-- Per-keyword update counter. -/
  ctr : W → ℕ

/-- **PRF-derived counter-based dynamic SSE (`counterPRFSSE`)**: stores only `(key, ctr)` at the
client (`O(|W|)` client storage), derives `(tag, mask) = F key (w, c)` for the `c`-th update on
keyword `w` (`c < C`), and sends all `ctr w` tokens (`O(a_w)` search tokens) on `search(w)`
(inspired by [Bost2016]'s per-keyword counter paradigm without Sophos's trapdoor-permutation
compression). -/
@[expose] noncomputable def counterPRFSSE {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) :
    DynamicSSEScheme W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask)) where
  ClientState := CounterPRFClientState Key W
  ServerState := CounterServerState Tag Mask
  setup _ :=
    (PMF.uniformOfFintype Key).map fun key => ⟨⟨key, fun _ => 0⟩, ⟨[]⟩, ()⟩
  update cSt sSt kind w ind :=
    let pair :=
      if h : cSt.ctr w < C then F cSt.key (w, ⟨cSt.ctr w, h⟩)
      else (Classical.choice inferInstance, 0)
    let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode kind ind⟩
    PMF.pure
      { clientState := ⟨cSt.key, Function.update cSt.ctr w (cSt.ctr w + 1)⟩
        serverState := ⟨entry :: sSt.table⟩
        updateView := entry }
  search cSt sSt w :=
    let tokens := (List.range (cSt.ctr w)).map fun i =>
      if h : i < C then
        let pair := F cSt.key (w, ⟨i, h⟩)
        CounterToken.mk pair.1 pair.2
      else
        CounterToken.mk (Classical.choice inferInstance) 0
    PMF.pure
      { result := evalCounterSearch codec sSt.table tokens
        clientState := cSt
        serverState := sSt
        searchView := tokens }

/-- Adaptive oracle transcript runner for the PRF reduction: queries the PRF oracle once per
update at `(w, ctr w)` and caches the resulting tokens locally so searches issue zero queries. -/
@[expose] noncomputable def counterSSEPRFSteps {W Id Tag Mask : Type}
    [DecidableEq W] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ)
    (nextOp : Unit → List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) →
      SSEOp W Id) :
    ℕ → (W → ℕ) → (W → List (CounterToken Tag Mask)) →
      List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) →
      ProbOracleComp (fun _ : W × Fin C => Tag × Mask)
        (SSETranscript Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask)))
  | 0, _, _, views => pure ⟨(), views⟩
  | remaining + 1, ctr, entries, views =>
    match nextOp () views with
    | .update kind w ind =>
      if h : ctr w < C then do
        let pair ← ProbOracleComp.query (w, ⟨ctr w, h⟩)
        let tok : CounterToken Tag Mask := ⟨pair.1, pair.2⟩
        let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode kind ind⟩
        counterSSEPRFSteps codec C nextOp remaining
          (Function.update ctr w (ctr w + 1))
          (Function.update entries w (entries w ++ [tok]))
          (views ++ [.update entry])
      else
        let pair : Tag × Mask := (Classical.choice inferInstance, 0)
        let tok : CounterToken Tag Mask := ⟨pair.1, pair.2⟩
        let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode kind ind⟩
        counterSSEPRFSteps codec C nextOp remaining
          (Function.update ctr w (ctr w + 1))
          (Function.update entries w (entries w ++ [tok]))
          (views ++ [.update entry])
    | .search w =>
      counterSSEPRFSteps codec C nextOp remaining ctr entries (views ++ [.search (entries w)])

/-- Explicit finite-PRF distinguisher built from an adaptive SSE adversary `A`. -/
@[expose] noncomputable def counterSSEPRFReduction {W Id Tag Mask : Type}
    [DecidableEq W] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ)
    (A : SSEAdversary W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) :
    ProbOracleComp (fun _ : W × Fin C => Tag × Mask) Bool :=
  counterSSEPRFSteps codec C A.nextOp A.numSteps (fun _ => 0) (fun _ => []) [] >>= fun tr =>
    ProbOracleComp.sample (A.distinguish tr)

private lemma isQueryBounded_counterSSEPRFSteps {W Id Tag Mask : Type}
    [DecidableEq W] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ)
    (nextOp : Unit → List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (remaining : ℕ) (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (views : List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask)))) :
    (counterSSEPRFSteps codec C nextOp remaining ctr entries views).IsQueryBounded remaining := by
  induction remaining generalizing ctr entries views with
  | zero => exact OracleComp.IsCostBounded.pure _ 0
  | succ m ih =>
    dsimp only [counterSSEPRFSteps]
    cases nextOp () views with
    | search w =>
      dsimp only
      exact (ih ctr entries _).mono (Nat.le_succ m)
    | update kind w ind =>
      dsimp only
      split_ifs with h
      · simpa only [Nat.add_comm 1 m] using
          (ProbOracleComp.IsQueryBounded.query (w, ⟨ctr w, h⟩)).bind fun _ => ih _ _ _
      · exact (ih _ _ _).mono (Nat.le_succ m)

/-- `counterSSEPRFReduction` makes at most `A.numSteps` PRF oracle queries on every execution path
(at most one query per SSE update and zero queries per search). -/
theorem isQueryBounded_counterSSEPRFReduction {W Id Tag Mask : Type}
    [DecidableEq W] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ)
    (A : SSEAdversary W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) :
    (counterSSEPRFReduction codec C A).IsQueryBounded A.numSteps := by
  simpa only [counterSSEPRFReduction, Nat.add_zero] using
    (isQueryBounded_counterSSEPRFSteps codec C A.nextOp A.numSteps (fun _ => 0) (fun _ => [])
      []).bind fun tr => ProbOracleComp.isCostBounded_sample (fun _ => 1) (A.distinguish tr)

private lemma counterPRFSSE_search_eq {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask) (w : W)
    (hw : entries w = (List.range (ctr w)).map fun i =>
      if h : i < C then
        let pair := F key (w, ⟨i, h⟩)
        CounterToken.mk pair.1 pair.2
      else CounterToken.mk (Classical.choice inferInstance) 0) :
    (counterPRFSSE codec C F).search ⟨key, ctr⟩ sSt w =
      PMF.pure ⟨evalCounterSearch codec sSt.table (entries w), ⟨key, ctr⟩, sSt, entries w⟩ := by
  simp only [counterPRFSSE, hw]

private lemma counterPRF_entries_inv_update {Key W Tag Mask : Type}
    [DecidableEq W] [Nonempty Tag] [AddCommGroup Mask]
    (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    {ctr : W → ℕ} {entries : W → List (CounterToken Tag Mask)}
    (hinv : ∀ w, entries w = (List.range (ctr w)).map fun i =>
      if h : i < C then
        let pair := F key (w, ⟨i, h⟩)
        CounterToken.mk pair.1 pair.2
      else CounterToken.mk (Classical.choice inferInstance) 0)
    (w : W) :
    ∀ w', Function.update entries w (entries w ++ [
        if h : ctr w < C then
          let pair := F key (w, ⟨ctr w, h⟩)
          CounterToken.mk pair.1 pair.2
        else CounterToken.mk (Classical.choice inferInstance) 0]) w' =
      (List.range (Function.update ctr w (ctr w + 1) w')).map fun i =>
        if h : i < C then
          let pair := F key (w', ⟨i, h⟩)
          CounterToken.mk pair.1 pair.2
        else CounterToken.mk (Classical.choice inferInstance) 0 := fun w' => by
  by_cases hw : w' = w
  · subst hw
    simp [Function.update, hinv w', List.range_succ]
  · simp [Function.update, hw, hinv w']

private lemma eval_run_counterSSEPRFSteps {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (nextOp : Unit → List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (remaining : ℕ) (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask)
    (views : List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask))))
    (hinv : ∀ w, entries w = (List.range (ctr w)).map fun i =>
      if h : i < C then
        let pair := F key (w, ⟨i, h⟩)
        CounterToken.mk pair.1 pair.2
      else CounterToken.mk (Classical.choice inferInstance) 0) :
    ProbComp.eval ((counterSSEPRFSteps codec C nextOp remaining ctr entries views).run
      fun x => pure (F key x)) =
      sseRealSteps (counterPRFSSE codec C F) nextOp () remaining ⟨key, ctr⟩ sSt views := by
  induction remaining generalizing ctr entries sSt views with
  | zero => simp [counterSSEPRFSteps, sseRealSteps, ProbOracleComp.run_pure, ProbComp.eval_pure]
  | succ m ih =>
    dsimp only [counterSSEPRFSteps, sseRealSteps]
    cases nextOp () views with
    | search w =>
      dsimp only
      rw [counterPRFSSE_search_eq codec C F key ctr entries sSt w (hinv w), PMF.pure_bind]
      exact ih ctr entries sSt _ hinv
    | update kind w ind =>
      dsimp only
      have hupd := counterPRF_entries_inv_update C F key hinv w
      change ProbComp.eval _ =
        ((counterPRFSSE codec C F).update ⟨key, ctr⟩ sSt kind w ind).bind fun out => _
      dsimp only [counterPRFSSE]
      split_ifs with h
      · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind]
        exact ih _ _ _ _ (by simpa [h] using hupd)
      · simp only [PMF.pure_bind]
        exact ih _ _ _ _ (by simpa [h] using hupd)

/-- **Exact real-world PRF law**: running `PRF.realExperiment F` on `counterSSEPRFReduction` has
the exact same distribution as `sseRealGame (counterPRFSSE codec C F) A`. -/
theorem eval_prfRealExperiment_counterSSEPRFReduction {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (A : SSEAdversary W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) :
    ProbComp.eval (PRF.realExperiment F (counterSSEPRFReduction codec C A)) =
      sseRealGame (counterPRFSSE codec C F) A := by
  have hsetup : (counterPRFSSE codec C F).setup A.initDB =
      (PMF.uniformOfFintype Key).map fun key => ⟨⟨key, fun _ => 0⟩, ⟨[]⟩, ()⟩ := rfl
  simp only [PRF.realExperiment, counterSSEPRFReduction, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, sseRealGame, sseRealTranscript, hsetup,
    pmf_norm]
  refine congrArg (PMF.bind _) (funext fun key => ?_)
  rw [eval_run_counterSSEPRFSteps codec C F key A.nextOp A.numSteps (fun _ => 0) (fun _ => [])
    ⟨[]⟩ [] fun _ => rfl]

private lemma cache_lookup_none_of_lt_ctr {W Val : Type} [DecidableEq W] {C : ℕ}
    {ctr : W → ℕ} {cache : List ((W × Fin C) × Val)}
    (hcache : ∀ p ∈ cache, p.1.2.val < ctr p.1.1) {w : W} (hlt : ctr w < C) :
    cache.lookup (w, ⟨ctr w, hlt⟩) = none :=
  List.lookup_eq_none_iff.mpr fun p hp => bne_iff_ne.mpr fun heq => by
    have hlt' := hcache p hp
    rw [← heq] at hlt'
    dsimp only at hlt'
    omega

private lemma ctr_cap_update {W : Type} [DecidableEq W] {C rem : ℕ} {ctr : W → ℕ}
    (hcap : ∀ w, ctr w + (rem + 1) ≤ C) (w : W) :
    ∀ w', Function.update ctr w (ctr w + 1) w' + rem ≤ C := fun w' => by
  have hcw := hcap w'
  by_cases hw : w' = w
  · subst hw
    simp only [Function.update_self]
    omega
  · simp only [Function.update_of_ne hw]
    omega

private lemma cache_inv_cons_update {W Val : Type} [DecidableEq W] {C : ℕ}
    {ctr : W → ℕ} {cache : List ((W × Fin C) × Val)}
    (hcache : ∀ p ∈ cache, p.1.2.val < ctr p.1.1) {w : W} (hlt : ctr w < C) (v : Val) :
    ∀ p ∈ (((w, ⟨ctr w, hlt⟩), v) :: cache),
      p.1.2.val < Function.update ctr w (ctr w + 1) p.1.1 := fun p hp => by
  rcases List.mem_cons.mp hp with rfl | hp
  · simp [Function.update]
  · have hlt' := hcache p hp
    by_cases hw : p.1.1 = w
    · rw [hw, Function.update_self]
      rw [hw] at hlt'
      omega
    · simp [Function.update, hw, hlt']

private lemma runWith_memoize_counterSSEPRFSteps {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (C : ℕ)
    (nextOp : Unit → List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask))) →
      SSEOp W Id)
    (remaining : ℕ) (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask)
    (views : List (StepView (CounterEntry Tag Mask) (List (CounterToken Tag Mask))))
    (cache : List ((W × Fin C) × (Tag × Mask)))
    (hcap : ∀ w, ctr w + remaining ≤ C)
    (hcache : ∀ p ∈ cache, p.1.2.val < ctr p.1.1) :
    (ProbOracleComp.runWith
        (memoize fun _ : W × Fin C => PMF.uniformOfFintype (Tag × Mask))
        (counterSSEPRFSteps codec C nextOp remaining ctr entries views) cache).map Prod.fst =
      sseRealSteps (counterIdealSSE codec) nextOp () remaining ⟨entries⟩ sSt views := by
  induction remaining generalizing ctr entries sSt views cache with
  | zero =>
    simp [counterSSEPRFSteps, sseRealSteps, runWith_norm, pmf_norm]
  | succ m ih =>
    dsimp only [counterSSEPRFSteps, sseRealSteps]
    cases nextOp () views with
    | search w =>
      dsimp only
      dsimp only [counterIdealSSE]
      simp only [PMF.pure_bind]
      exact ih ctr entries sSt _ cache (fun w' => by have := hcap w'; omega) hcache
    | update kind w ind =>
      dsimp only
      have hlt : ctr w < C := by have := hcap w; omega
      have hnone := cache_lookup_none_of_lt_ctr hcache hlt
      change _ = ((counterIdealSSE codec).update ⟨entries⟩ sSt kind w ind).bind fun out => _
      dsimp only [counterIdealSSE]
      simp only [hlt, ↓reduceDIte, runWith_norm, pmf_norm,
        Cslib.memoize_of_none _ _ _ hnone]
      refine congrArg (PMF.bind _) (funext fun pair => ?_)
      exact ih (Function.update ctr w (ctr w + 1)) _ _ _
        (((w, ⟨ctr w, hlt⟩), pair) :: cache)
        (ctr_cap_update hcap w) (cache_inv_cons_update hcache hlt pair)

/-- **Exact ideal-world PRF law**: whenever `A.numSteps ≤ C`, running `PRF.idealExperiment` on
`counterSSEPRFReduction` has the exact same distribution as `sseIdealGame counterForwardLeakage
(counterSSESimulator codec) A`. -/
theorem eval_prfIdealExperiment_counterSSEPRFReduction {W Id Tag Mask : Type}
    [Fintype W] [DecidableEq W] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (C : ℕ)
    (A : SSEAdversary W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask)))
    (hsteps : A.numSteps ≤ C) :
    ProbComp.eval (PRF.idealExperiment (counterSSEPRFReduction codec C A)) =
      sseIdealGame (counterForwardLeakage W Id) (counterSSESimulator codec) A := by
  classical
  rw [PRF.eval_idealExperiment_eq_runWith_memoize, counterSSEPRFReduction]
  simp only [runWith_norm, pmf_norm]
  change (PMF.bind _ ((fun tr => ProbComp.eval (A.distinguish tr)) ∘ Prod.fst)) = _
  rw [← PMF.bind_map,
    runWith_memoize_counterSSEPRFSteps codec C A.nextOp A.numSteps (fun _ => 0) (fun _ => [])
      ⟨[]⟩ [] [] (fun _ => by simpa using hsteps) (fun _ h => by cases h)]
  have hsetup : (counterIdealSSE (W := W) (Tag := Tag) codec).setup A.initDB =
      PMF.pure ⟨⟨fun _ => []⟩, ⟨[]⟩, ()⟩ := rfl
  have hreal : sseRealSteps (counterIdealSSE codec) A.nextOp () A.numSteps ⟨fun _ => []⟩ ⟨[]⟩ [] =
      sseRealTranscript (counterIdealSSE codec) A := by
    rw [sseRealTranscript, hsetup, PMF.pure_bind]
  rw [hreal, sseRealTranscript_counterIdealSSE_eq_ideal]
  rfl

/-- **Query-only finite-type forward-privacy transfer lemma for `counterPRFSSE`** (not a uniform
PPT computational security theorem; uniform PPT machine-time certification is tracked in `#5293`):
if every computationally unbounded (time-unbounded) `A.numSteps`-query adaptive `PRF.Adversary`
distinguisher `B` against `F` has `PRF.advantage F B ≤ ε`, then for any adaptive SSE adversary `A`
with `A.numSteps ≤ C`, the forward-private simulation advantage of `A` against
`counterPRFSSE codec C F` (relative to `counterSSESimulator codec`) is at most `ε`. The
time-unbounded premise `hprf` is unsatisfiable with small `ε` for short-key PRFs once
`A.numSteps * log |Tag × Mask| > log |Key|`. -/
theorem counterPRFSSE_advantage_le_of_prf_queryBound {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [Fintype W] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (A : SSEAdversary W Id Unit (CounterEntry Tag Mask) (List (CounterToken Tag Mask)))
    (hsteps : A.numSteps ≤ C) {ε : ℝ≥0}
    (hprf : ∀ B : PRF.Adversary (W × Fin C) (Tag × Mask),
      B.IsQueryBounded A.numSteps → PRF.advantage F B ≤ ε) :
    Game.advantage (sseRealGame (counterPRFSSE codec C F) A)
      (sseIdealGame (counterForwardLeakage W Id) (counterSSESimulator codec) A) ≤ ε := by
  rw [← eval_prfRealExperiment_counterSSEPRFReduction codec C F A,
    ← eval_prfIdealExperiment_counterSSEPRFReduction codec C A hsteps]
  exact hprf (counterSSEPRFReduction codec C A) (isQueryBounded_counterSSEPRFReduction codec C A)

/-! ### Finite-PRF Correctness Bound for `counterPRFSSE` -/

/-- Non-adaptive oracle evaluation runner for `counterPRFSSE`: executes a fixed operation list
`ops` by issuing one PRF oracle query at `(w, ctr w)` per update and zero queries per search. -/
@[expose] noncomputable def counterPRFEvalOps {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) :
    List (SSEOp W Id) → (W → ℕ) → (W → List (CounterToken Tag Mask)) →
      CounterServerState Tag Mask →
      ProbOracleComp (fun _ : W × Fin C => Tag × Mask) (List (Option (Finset Id)))
  | [], _, _, _ => pure []
  | .search w :: rest, ctr, entries, sSt => do
    let tail ← counterPRFEvalOps codec C rest ctr entries sSt
    pure (some (evalCounterSearch codec sSt.table (entries w)) :: tail)
  | .update kind w ind :: rest, ctr, entries, sSt =>
    if h : ctr w < C then do
      let pair ← ProbOracleComp.query (w, ⟨ctr w, h⟩)
      let tok : CounterToken Tag Mask := ⟨pair.1, pair.2⟩
      let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode kind ind⟩
      let tail ← counterPRFEvalOps codec C rest
        (Function.update ctr w (ctr w + 1))
        (Function.update entries w (entries w ++ [tok]))
        ⟨entry :: sSt.table⟩
      pure (none :: tail)
    else do
      let pair : Tag × Mask := (Classical.choice inferInstance, 0)
      let tok : CounterToken Tag Mask := ⟨pair.1, pair.2⟩
      let entry : CounterEntry Tag Mask := ⟨pair.1, pair.2 + codec.encode kind ind⟩
      let tail ← counterPRFEvalOps codec C rest
        (Function.update ctr w (ctr w + 1))
        (Function.update entries w (entries w ++ [tok]))
        ⟨entry :: sSt.table⟩
      pure (none :: tail)

/-- Explicit finite-PRF distinguisher testing whether executing `ops` under the oracle fails to
match the exact plaintext search results `Database.empty.evalResults ops`. -/
@[expose] noncomputable def counterPRFCorrectnessAdv {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (ops : List (SSEOp W Id)) :
    ProbOracleComp (fun _ : W × Fin C => Tag × Mask) Bool :=
  counterPRFEvalOps codec C ops (fun _ => 0) (fun _ => []) ⟨[]⟩ >>= fun res =>
    pure (decide (res ≠ Database.empty.evalResults ops))

private lemma isQueryBounded_counterPRFEvalOps {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (ops : List (SSEOp W Id))
    (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask) :
    (counterPRFEvalOps codec C ops ctr entries sSt).IsQueryBounded (numUpdates ops) := by
  induction ops generalizing ctr entries sSt with
  | nil => exact OracleComp.IsCostBounded.pure _ 0
  | cons op rest ih =>
    cases op with
    | search w =>
      simpa only [counterPRFEvalOps, numUpdates, Nat.add_zero] using
        (ih ctr entries sSt).bind fun _ => OracleComp.IsCostBounded.pure _ 0
    | update kind w ind =>
      dsimp only [counterPRFEvalOps]
      split_ifs with h
      · simpa only [numUpdates, Nat.add_zero, Nat.add_comm 1 (numUpdates rest)] using
          (ProbOracleComp.IsQueryBounded.query (w, ⟨ctr w, h⟩)).bind fun _ =>
            (ih _ _ _).bind fun _ => OracleComp.IsCostBounded.pure _ 0
      · exact ((ih _ _ _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
          (by simp [numUpdates])

/-- `counterPRFCorrectnessAdv` makes at most `numUpdates ops` PRF oracle queries. -/
theorem isQueryBounded_counterPRFCorrectnessAdv {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (ops : List (SSEOp W Id)) :
    (counterPRFCorrectnessAdv (Tag := Tag) codec C ops).IsQueryBounded (numUpdates ops) := by
  simpa only [counterPRFCorrectnessAdv, Nat.add_zero] using
    (isQueryBounded_counterPRFEvalOps (Tag := Tag) codec C ops (fun _ => 0) (fun _ => [])
      ⟨[]⟩).bind fun _ => OracleComp.IsCostBounded.pure _ 0

private lemma eval_run_counterPRFEvalOps {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask)) (key : Key)
    (ops : List (SSEOp W Id)) (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask)
    (hinv : ∀ w, entries w = (List.range (ctr w)).map fun i =>
      if h : i < C then
        let pair := F key (w, ⟨i, h⟩)
        CounterToken.mk pair.1 pair.2
      else CounterToken.mk (Classical.choice inferInstance) 0) :
    ProbComp.eval ((counterPRFEvalOps codec C ops ctr entries sSt).run fun x => pure (F key x)) =
      (counterPRFSSE codec C F).evalOps ⟨key, ctr⟩ sSt ops := by
  induction ops generalizing ctr entries sSt with
  | nil => simp [counterPRFEvalOps, DynamicSSEScheme.evalOps, ProbOracleComp.run_pure,
      ProbComp.eval_pure]
  | cons op rest ih =>
    cases op with
    | search w =>
      simp only [counterPRFEvalOps, DynamicSSEScheme.evalOps,
        counterPRFSSE_search_eq codec C F key ctr entries sSt w (hinv w), ProbOracleComp.run_bind,
        ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        ih ctr entries sSt hinv]
      rfl
    | update kind w ind =>
      have hupd := counterPRF_entries_inv_update C F key hinv w
      have hstep : (counterPRFSSE codec C F).update ⟨key, ctr⟩ sSt kind w ind =
          let pair :=
            if h : ctr w < C then F key (w, ⟨ctr w, h⟩)
            else (Classical.choice inferInstance, 0)
          PMF.pure
            ⟨⟨key, Function.update ctr w (ctr w + 1)⟩,
              ⟨⟨pair.1, pair.2 + codec.encode kind ind⟩ :: sSt.table⟩,
              ⟨pair.1, pair.2 + codec.encode kind ind⟩⟩ := rfl
      simp only [counterPRFEvalOps, DynamicSSEScheme.evalOps, hstep]
      split_ifs with h
      · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
          ih _ _ _ (by simpa [h] using hupd)]
        rfl
      · simp only [ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.pure_bind, ih _ _ _ (by simpa [h] using hupd)]
        rfl

/-- **Exact real-world PRF law for correctness failure**: running `PRF.realExperiment F` on
`counterPRFCorrectnessAdv` matches the correctness-failure event of `counterPRFSSE codec C F`. -/
theorem eval_prfRealExperiment_counterPRFCorrectnessAdv {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Nonempty Tag] [AddCommGroup Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (ops : List (SSEOp W Id)) :
    ProbComp.eval (PRF.realExperiment F (counterPRFCorrectnessAdv codec C ops)) =
      ((counterPRFSSE codec C F).correctnessGame Database.empty ops).map Bool.not := by
  have hsetup : (counterPRFSSE codec C F).setup Database.empty =
      (PMF.uniformOfFintype Key).map fun key => ⟨⟨key, fun _ => 0⟩, ⟨[]⟩, ()⟩ := rfl
  simp only [PRF.realExperiment, counterPRFCorrectnessAdv, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_pure, ProbComp.eval_pure,
    DynamicSSEScheme.correctnessGame, DynamicSSEScheme.runResults, hsetup, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun key => ?_)
  rw [eval_run_counterPRFEvalOps codec C F key ops (fun _ => 0) (fun _ => []) ⟨[]⟩ fun _ => rfl]
  change PMF.map _ _ = PMF.map _ _
  refine congrArg (fun f => PMF.map f _) (funext fun res => ?_)
  simp

private lemma runWith_memoize_counterPRFEvalOps {W Id Tag Mask : Type}
    [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (C : ℕ)
    (ops : List (SSEOp W Id)) (ctr : W → ℕ) (entries : W → List (CounterToken Tag Mask))
    (sSt : CounterServerState Tag Mask) (cache : List ((W × Fin C) × (Tag × Mask)))
    (hcap : ∀ w, ctr w + numUpdates ops ≤ C)
    (hcache : ∀ p ∈ cache, p.1.2.val < ctr p.1.1) :
    (ProbOracleComp.runWith
        (memoize fun _ : W × Fin C => PMF.uniformOfFintype (Tag × Mask))
        (counterPRFEvalOps codec C ops ctr entries sSt) cache).map Prod.fst =
      (counterIdealSSE codec).evalOps ⟨entries⟩ sSt ops := by
  induction ops generalizing ctr entries sSt cache with
  | nil => simp [counterPRFEvalOps, DynamicSSEScheme.evalOps, runWith_norm, pmf_norm]
  | cons op rest ih =>
    cases op with
    | search w =>
      have hstep : (counterIdealSSE codec).search ⟨entries⟩ sSt w =
          PMF.pure ⟨evalCounterSearch codec sSt.table (entries w), ⟨entries⟩, sSt, entries w⟩ :=
        rfl
      simp only [counterPRFEvalOps, DynamicSSEScheme.evalOps, hstep, runWith_norm, pmf_norm]
      change PMF.map ((fun tail => some (evalCounterSearch codec sSt.table (entries w)) :: tail) ∘
        Prod.fst) _ = _
      rw [← PMF.map_comp, ih ctr entries sSt cache hcap hcache]
    | update kind w ind =>
      have hlt : ctr w < C := by
        have hcw := hcap w
        simp only [numUpdates] at hcw
        omega
      have hnone := cache_lookup_none_of_lt_ctr hcache hlt
      have hstep : (counterIdealSSE codec).update ⟨entries⟩ sSt kind w ind =
          (PMF.uniformOfFintype (Tag × Mask)).map fun p =>
            ⟨⟨Function.update entries w (entries w ++ [⟨p.1, p.2⟩])⟩,
              ⟨⟨p.1, p.2 + codec.encode kind ind⟩ :: sSt.table⟩,
              ⟨p.1, p.2 + codec.encode kind ind⟩⟩ := rfl
      simp only [counterPRFEvalOps, DynamicSSEScheme.evalOps, hstep, hlt, ↓reduceDIte,
        runWith_norm, pmf_norm, Cslib.memoize_of_none _ _ _ hnone]
      refine congrArg (PMF.bind _) (funext fun pair => ?_)
      change PMF.map ((fun tail => none :: tail) ∘ Prod.fst) _ = _
      rw [← PMF.map_comp]
      exact congrArg (PMF.map _) (ih (Function.update ctr w (ctr w + 1)) _ _
        (((w, ⟨ctr w, hlt⟩), pair) :: cache)
        (ctr_cap_update (by simpa only [numUpdates] using hcap) w)
        (cache_inv_cons_update hcache hlt pair))

/-- **Exact ideal-world PRF law for correctness failure**: whenever `numUpdates ops ≤ C`, running
`PRF.idealExperiment` on `counterPRFCorrectnessAdv` matches the correctness-failure event of
`counterIdealSSE codec`. -/
theorem eval_prfIdealExperiment_counterPRFCorrectnessAdv {W Id Tag Mask : Type}
    [Fintype W] [DecidableEq W] [DecidableEq Id] [DecidableEq Tag] [Fintype Tag] [Nonempty Tag]
    [AddCommGroup Mask] [Fintype Mask] (codec : PayloadCodec Id Mask) (C : ℕ)
    (ops : List (SSEOp W Id)) (hu : numUpdates ops ≤ C) :
    ProbComp.eval (PRF.idealExperiment (counterPRFCorrectnessAdv (Tag := Tag) codec C ops)) =
      ((counterIdealSSE (Tag := Tag) codec).correctnessGame Database.empty ops).map Bool.not := by
  classical
  rw [PRF.eval_idealExperiment_eq_runWith_memoize, counterPRFCorrectnessAdv]
  simp only [runWith_norm, pmf_norm]
  change PMF.map ((fun res => decide (res ≠ Database.empty.evalResults ops)) ∘ Prod.fst) _ = _
  rw [← PMF.map_comp,
    runWith_memoize_counterPRFEvalOps codec C ops (fun _ => 0) (fun _ => []) ⟨[]⟩ []
      (fun _ => by simpa using hu) (fun _ h => by cases h)]
  have hsetup : (counterIdealSSE (W := W) (Tag := Tag) codec).setup Database.empty =
      PMF.pure ⟨⟨fun _ => []⟩, ⟨[]⟩, ()⟩ := rfl
  simp only [DynamicSSEScheme.correctnessGame, DynamicSSEScheme.runResults, hsetup, pmf_norm]
  refine congrArg (fun f => PMF.map f _) (funext fun res => ?_)
  simp

/-- **Direct finite-PRF correctness-failure reduction bound for `counterPRFSSE`**: whenever
`numUpdates ops ≤ C`, the correctness-failure probability of `counterPRFSSE codec C F` on `ops`
is at most the tag-collision birthday bound plus the exact PRF distinguishing advantage of the
explicit `numUpdates ops`-query distinguisher `counterPRFCorrectnessAdv codec C ops`. -/
theorem counterPRFSSE_correctness_failure_le_add_prf_advantage {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [Fintype W] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (ops : List (SSEOp W Id)) (hu : numUpdates ops ≤ C) :
    Pr[((counterPRFSSE codec C F).correctnessGame Database.empty ops).map Bool.not] ≤
      ((numUpdates ops).choose 2 : ℝ) / Fintype.card Tag +
        (PRF.advantage F (counterPRFCorrectnessAdv codec C ops) : ℝ) := by
  have hadvR : |(Game.succProbability
        (((counterPRFSSE codec C F).correctnessGame Database.empty ops).map Bool.not) : ℝ) -
      Game.succProbability
        (((counterIdealSSE (Tag := Tag) codec).correctnessGame Database.empty ops).map
          Bool.not)| =
      (PRF.advantage F (counterPRFCorrectnessAdv codec C ops) : ℝ) := by
    rw [PRF.advantage, eval_prfRealExperiment_counterPRFCorrectnessAdv,
      eval_prfIdealExperiment_counterPRFCorrectnessAdv codec C ops hu, Game.coe_advantage]
  have hideal := counterIdealSSE_correctness_failure_le (Tag := Tag) codec ops
  rw [← Game.coe_succProbability] at hideal ⊢
  linarith [(abs_le.mp hadvR.le).2]

/-- **Query-only finite-type correctness-failure transfer lemma for `counterPRFSSE`** (not a
uniform PPT computational security theorem; uniform PPT machine-time certification is tracked in
`#5293`): whenever `numUpdates ops ≤ C` and every computationally unbounded (time-unbounded)
`numUpdates ops`-query `PRF.Adversary` distinguisher `B` against `F` has `PRF.advantage F B ≤ ε`,
the probability that `counterPRFSSE codec C F` fails to match `Database.empty.evalResults ops` is
at most `(numUpdates ops).choose 2 / Fintype.card Tag + ε`. The time-unbounded premise `hprf` is
unsatisfiable with small `ε` for short-key PRFs once
`numUpdates ops * log |Tag × Mask| > log |Key|`. -/
theorem counterPRFSSE_correctness_failure_le_of_prf_queryBound {Key W Id Tag Mask : Type}
    [Fintype Key] [Nonempty Key] [Fintype W] [DecidableEq W] [DecidableEq Id]
    [DecidableEq Tag] [Fintype Tag] [Nonempty Tag] [AddCommGroup Mask] [Fintype Mask]
    (codec : PayloadCodec Id Mask) (C : ℕ) (F : Key → (W × Fin C) → (Tag × Mask))
    (ops : List (SSEOp W Id)) (hu : numUpdates ops ≤ C) {ε : ℝ≥0}
    (hprf : ∀ B : PRF.Adversary (W × Fin C) (Tag × Mask),
      B.IsQueryBounded (numUpdates ops) → PRF.advantage F B ≤ ε) :
    Pr[((counterPRFSSE codec C F).correctnessGame Database.empty ops).map Bool.not] ≤
      ((numUpdates ops).choose 2 : ℝ) / Fintype.card Tag + ε := by
  have hle := counterPRFSSE_correctness_failure_le_add_prf_advantage codec C F ops hu
  have hadv : (PRF.advantage F (counterPRFCorrectnessAdv codec C ops) : ℝ) ≤ ε := by
    exact_mod_cast hprf (counterPRFCorrectnessAdv codec C ops)
      (isQueryBounded_counterPRFCorrectnessAdv codec C ops)
  linarith

end Cslib.Crypto.Protocols.SSE
