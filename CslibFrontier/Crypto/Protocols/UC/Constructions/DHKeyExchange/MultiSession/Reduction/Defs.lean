/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Reduction
public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Defs
public import CslibFrontier.Crypto.Protocols.SSP.ParFinLazy

/-!
# Multi-session UC DHKE reduction: tuple containers and challenge machines

This module defines the public per-session tuple records, dynamic-session tuple oracles, challenge
machine, and real/ideal per-session triple samplers shared across the all-honest multi-session
Diffie–Hellman key exchange reduction (`MultiSession.Reduction`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DhTriple`, `Cslib.Crypto.Protocols.UC.DhTriple.share`,
  `Cslib.Crypto.Protocols.UC.DhMultiTriples`, `Cslib.Crypto.Protocols.UC.dhDefaultTriple`,
  `Cslib.Crypto.Protocols.UC.dhTripleOfBlock`: public per-session tuple and multi-tuple challenge
  containers exported for PPT certification without `import all`.
* `Cslib.Crypto.Protocols.UC.dhUnitResource`, `Cslib.Crypto.Protocols.UC.dhMultiMappedOracle`,
  `Cslib.Crypto.Protocols.UC.dhMultiTupleOracle`: dynamic-session lazy tuple oracle machinery.
* `Cslib.Crypto.Protocols.UC.dhMultiChallenge`: all-honest (`C = ∅`) executable word-model
  challenge machine backing the Multi-DDH distinguisher.
* `Cslib.Crypto.Protocols.UC.dhRealTriple`, `Cslib.Crypto.Protocols.UC.dhRandomTriple`: exact
  real-world and ideal-world per-session triple samplers.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-- One encoded Diffie–Hellman session tuple `(share0, share1, key)` for a fixed group
description. -/
structure DhTriple : Type where
  /-- Encoded initiator share `g^{x₀}`. -/
  share0 : List Bool
  /-- Encoded responder share `g^{x₁}`. -/
  share1 : List Bool
  /-- Encoded session key word. -/
  key : List Bool

/-- Project share `i` (`0` or `1`) from a `DhTriple`. -/
@[expose] def DhTriple.share (t : DhTriple)
    (i : Fin 2) : List Bool :=
  if i = 0 then t.share0 else t.share1

/-- Share `0` of a `DhTriple` is `share0`. -/
@[simp, dhke_simps]
theorem DhTriple.share_zero (t : DhTriple) : t.share 0 = t.share0 := rfl

/-- Share `1` of a `DhTriple` is `share1`. -/
@[simp, dhke_simps]
theorem DhTriple.share_one (t : DhTriple) : t.share 1 = t.share1 := rfl

/-- Multi-session challenge table passed from a `MultiDDHDistinguisher` into `dhMultiChallenge`. -/
structure DhMultiTriples (F : DecodablePrimeOrderGroupFamily) : Type where
  /-- Shared public group description `d`. -/
  desc : F.Desc
  /-- Sequence of per-slot session tuples `(share0, share1, key)`. -/
  triples : List DhTriple

/-- Fallback `DhTriple` used when an out-of-range block or slot index is queried. -/
@[expose] def dhDefaultTriple (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : DhTriple :=
  let g := F.encode d (F.generator d)
  { share0 := g, share1 := g, key := g }

/-- Convert one Multi-DDH (I) secret block `(u_j, [(v_j, w_j)])` into a `DhTriple`. -/
@[expose] def dhTripleOfBlock (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (b : F.Carrier d × List (F.Carrier d × F.Carrier d)) : DhTriple :=
  let p := b.2.headD (F.generator d, F.generator d)
  { share0 := F.encode d b.1
    share1 := F.encode d p.1
    key := F.encode d p.2 }

/-- Constant per-session resource machine returning its initial `α` sample without mutating
state. -/
@[expose, reducible] def dhUnitResource {α : Type} (draw : ProbComp α) :
    Machine OracleSpec.empty (fun _ : Unit => α) where
  State := α
  init := draw
  handle := fun () x => pure (x, x)

/-- Generic dynamic-session oracle mapping a per-session value `α` to a `DhTriple` via
`proj : α → DhTriple`, querying `(sid, ())` at most once per activation. -/
@[expose, reducible] noncomputable def dhMultiMappedOracle (F : DecodablePrimeOrderGroupFamily)
    (SID : Type) [DecidableEq SID] {α : Type} (proj : α → DhTriple) (d : F.Desc) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => α))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := List (SID × DhFlags)
  init := pure []
  handle
    | .inl (i, req) => fun st =>
        match req.input with
        | .params => pure (some (.inl d), st)
        | .key => do
          let fl := (assocGet st req.ssid).getD {}
          let fl₁ := fl.setStarted i
          let x ← ProbOracleComp.query
            (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (req.ssid, ())
          let t := proj x
          pure (if fl₁.released (1 - i) then some (.inr t.key) else none,
            assocSet st req.ssid fl₁)
    | .inr (.inl _) => fun st => pure (.inl none, st)
    | .inr (.inr (.inl ())) => fun st => pure (.inr (.inl (some d)), st)
    | .inr (.inr (.inr a)) => fun st =>
        match a with
        | .inl _ => pure (.inr (.inr (.inl none)), st)
        | .inr ⟨sid, .leak i⟩ =>
          let fl := (assocGet st sid).getD {}
          if fl.started i then do
            let x ← ProbOracleComp.query
              (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ())
            pure (.inr (.inr (.inr (some ((proj x).share i)))), st)
          else pure (.inr (.inr (.inr none)), st)
        | .inr ⟨sid, .release i⟩ =>
          let fl := (assocGet st sid).getD {}
          let st' := if fl.started i then assocSet st sid (fl.setReleased i) else st
          pure (.inr (.inr (.inr none)), st')

/-- Dynamic-session tuple oracle specialized to `DhTriple`. -/
noncomputable abbrev dhMultiTupleOracle (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (d : F.Desc) :
    Machine (SSP.dynSessionSpec SID (fun _ : Unit => DhTriple))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) :=
  dhMultiMappedOracle F SID id d

/-- All-honest (`C = ∅`) closed-resource challenge machine backed by a single
`netSpec Unit (DhMultiTriples F)` oracle supplying `(d, triples)` and maintaining first-touch
slot allocation plus `DhFlags`. It models `C = ∅` only and ignores its `Finset (Fin 2)`
corruption-set argument `_C`, which is retained solely to match the
`ℕ → Finset (Fin 2) → Machine` family signature of `Machine.IsPPTFamily` and
`Machine.IsReplyBounded`. -/
@[expose, reducible] def dhMultiChallenge (F : DecodablePrimeOrderGroupFamily) (SID : Type)
    [DecidableEq SID] (Q : ℕ → ℕ) (κ : ℕ) (_C : Finset (Fin 2)) :
    Machine (netSpec Unit (DhMultiTriples F))
      (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
        (DhMultiRealQ SID) (DhMultiRealR F)) where
  State := List SID × List (SID × DhFlags)
  init := pure ([], [])
  handle
    | .inl (i, req) => fun (seen, st) => do
        let tr ← queryNet (NetR := DhMultiTriples F) ()
        match req.input with
        | .params => pure (some (.inl tr.desc), (seen, st))
        | .key =>
          let (j, seen') := SSP.allocSlot (Q κ) seen req.ssid
          let fl := (assocGet st req.ssid).getD {}
          let fl₁ := fl.setStarted i
          let t := tr.triples.getD j.val (dhDefaultTriple F tr.desc)
          pure (if fl₁.released (1 - i) then some (.inr t.key) else none,
            (seen', assocSet st req.ssid fl₁))
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr (.inl ())) => fun s => do
        let tr ← queryNet (NetR := DhMultiTriples F) ()
        pure (.inr (.inl (some tr.desc)), s)
    | .inr (.inr (.inr a)) => fun (seen, st) =>
        match a with
        | .inl _ => pure (.inr (.inr (.inl none)), (seen, st))
        | .inr ⟨sid, .leak i⟩ =>
          let fl := (assocGet st sid).getD {}
          if fl.started i then do
            let (j, seen') := SSP.allocSlot (Q κ) seen sid
            let tr ← queryNet (NetR := DhMultiTriples F) ()
            let t := tr.triples.getD j.val (dhDefaultTriple F tr.desc)
            pure (.inr (.inr (.inr (some (t.share i)))), (seen', st))
          else pure (.inr (.inr (.inr none)), (seen, st))
        | .inr ⟨sid, .release i⟩ =>
          let fl := (assocGet st sid).getD {}
          let st' := if fl.started i then assocSet st sid (fl.setReleased i) else st
          pure (.inr (.inr (.inr none)), (seen, st'))

/-- Exact real-world per-session triple distribution for group `d`. -/
@[expose] noncomputable def dhRealTriple (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : ProbComp DhTriple := do
  let x0 ← F.sampleExp κ d
  let x1 ← F.sampleExp κ d
  return {
    share0 := shareWord F d x0
    share1 := shareWord F d x1
    key := F.encode d
      (((x0 : ZMod (F.order d)) * (x1 : ZMod (F.order d))) • F.generator d) }

/-- Exact ideal-world per-session triple distribution for group `d`. -/
@[expose] noncomputable def dhRandomTriple (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) : ProbComp DhTriple := do
  let x0 ← F.sampleExp κ d
  let x1 ← F.sampleExp κ d
  let k ← uniformKey F d
  return { share0 := shareWord F d x0, share1 := shareWord F d x1, key := k }

end Cslib.Crypto.Protocols.UC
