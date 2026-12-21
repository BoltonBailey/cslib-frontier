/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkLocalRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshLocalRecords

/-!
# Address families and transport through a single block

A shrinking record names one local operation or a record owned by an actual
preimage. Refresh has exactly one preimage. Their transfers preserve the record
key and recover its source position.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Finset PortRefresh RotationMap

/-- Physical positions at a numbered level, in base and lane order. -/
abbrev NumberedPosition (n bits : ℕ) := Fin n × BitString bits

/-- A finite local address type for each numbered position. -/
structure RecordFamily (V : Type) where
  /-- Local addresses at a position. -/
  Address : V → Type
  /-- Each position has finitely many addresses. -/
  finite : ∀ v, Finite (Address v)

namespace RecordFamily

/-- One initial label for each supplied original factor. -/
def original (V : Type) : RecordFamily V := ⟨fun _ => Unit, fun _ => inferInstance⟩

/-- Number of distinct record occurrences at this position. -/
noncomputable def card {V : Type} (records : RecordFamily V) (v : V) : ℕ :=
  Nat.card (records.Address v)

end RecordFamily

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (old : RecordFamily (NumberedPosition n (shrinkBits j r)))

/-- One packed position owns its immediate records and the addresses in each
old position transported to it. -/
def terminalRecords : RecordFamily (NumberedPosition (n * 2 ^ tagBits (2 ^ j)) r) where
  Address v := step.Records v ⊕ ((u : {u // step.place u = v}) × old.Address u.val)
  finite v := by
    let : ∀ u : {u // step.place u = v}, Finite (old.Address u.val) :=
      fun u => old.finite u.val
    infer_instance

end ShrinkVertexStep

namespace ShrinkVertexHistory

/-- Recursively gather the record addresses along the selected shrinking layouts. -/
def terminalRecords {port r n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port r js)}
    {F : Level (beforeRefresh js n) (2 ^ port) (port + r)}
    (history : ShrinkVertexHistory port r js A F) :
    RecordFamily (NumberedPosition n (laneBits port r js)) →
      RecordFamily (NumberedPosition (beforeRefresh js n) (port + r)) :=
  match history with
  | .nil _ => id
  | .cons step rest =>
    let next := terminalRecords rest
    fun old => next (step.terminalRecords old)
termination_by structural history

end ShrinkVertexHistory

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad r n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ j i, ports.neighbor j i ≠ j} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port r js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ r}
  (history : BlockVertexHistory ports hn nl slots js A F)
  (old : RecordFamily (NumberedPosition n (laneBits port r js)))

/-- A restored port owns its immediate refresh records and all addresses of its
unique preceding position. -/
def terminalRecords : RecordFamily (NumberedPosition (beforeRefresh js n * 2 ^ port) r) :=
  let middle := history.shrinking.terminalRecords old
  let place := RefreshNumbering.vertices (beforeRefresh js n) port r
  {
    Address := fun v => ports.RefreshRecord pad (finProdFinEquiv.symm v.1).2 ⊕
      middle.Address (place.symm v)
    finite := by
      intro v
      let : Fintype D := Fintype.ofInjective (fun i => slots (.inr (.inl i)))
        (fun _ _ h => Sum.inl.inj (Sum.inr.inj (slots.injective h)))
      let := middle.finite (place.symm v)
      let := Finite.of_injective _
        (ports.refreshRecordOrder (finProdFinEquiv.symm v.1).2 (nl _) slots
          (Fintype.equivFin D)).injective
      infer_instance }

end BlockVertexHistory

/-- Extend old addresses through a selected placement, and recover the old records
using a partial inverse at each terminal vertex. -/
structure RecordTransfer {V W : Type} (A : RecordFamily V) (B : RecordFamily W)
    (place : V → W) where
  /-- Embed an old record into the terminal record family at its owner. -/
  embed : (u : V) → A.Address u → B.Address (place u)
  /-- Recover a record from before this placement if the address is an old record. -/
  recover : (v : W) → B.Address v → Option ((u : {u // place u = v}) × A.Address u.val)
  /-- Every old record is recovered with its exact position and label. -/
  recover_embed : ∀ u a, recover (place u) (embed u a) = some ⟨⟨u, rfl⟩, a⟩

namespace RecordTransfer

variable {V W U : Type} {A : RecordFamily V} {B : RecordFamily W} {C : RecordFamily U}
  {first : V → W} {last : W → U}

/-- Without any stages, the same address is read at its original position. -/
def identity (A : RecordFamily V) : RecordTransfer A A id where
  embed _ a := a
  recover v a := some ⟨⟨v, rfl⟩, a⟩
  recover_embed _ _ := rfl

/-- Compose the embeddings and trace the original position through the two placement fibers. -/
def append (a : RecordTransfer A B first) (b : RecordTransfer B C last) :
    RecordTransfer A C (last ∘ first) where
  embed u e := b.embed (first u) (a.embed u e)
  recover v e := (b.recover v e).bind fun ⟨mid, m⟩ =>
    (a.recover mid.val m).map fun ⟨u, old⟩ =>
      ⟨⟨u.val, (congrArg last u.property).trans mid.property⟩, old⟩
  recover_embed u e := by
    simp [b.recover_embed, a.recover_embed]

/-- Read the old address at a given terminal vertex of its placement fiber. -/
def embedAt (a : RecordTransfer A B first) (v : W) (u : {u // first u = v})
    (e : A.Address u.val) : B.Address v :=
  u.property ▸ a.embed u.val e

/-- Recovery from a fixed terminal vertex returns the exact old position and label. -/
theorem recover_embedAt (a : RecordTransfer A B first) (v : W) (u : {u // first u = v})
    (e : A.Address u.val) :
    a.recover v (a.embedAt v u e) = some ⟨u, e⟩ := by
  obtain ⟨u, rfl⟩ := u
  exact a.recover_embed u e

end RecordTransfer

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (old : RecordFamily (NumberedPosition n (shrinkBits j r)))

/-- An old record of a packed tensor is named by the actual relocation-fiber address. -/
def recordTransfer : RecordTransfer old (step.terminalRecords old) step.place where
  embed u e := .inr ⟨⟨u, rfl⟩, e⟩
  recover _ := fun
    | .inl _ => none
    | .inr e => some e
  recover_embed _ _ := rfl

end ShrinkVertexStep

namespace ShrinkVertexHistory

/-- Follow an old record through all the selected shrinking layouts. -/
def recordTransfer {port r n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port r js)}
    {F : Level (beforeRefresh js n) (2 ^ port) (port + r)}
    (history : ShrinkVertexHistory port r js A F) :
    ∀ old, RecordTransfer old (history.terminalRecords old) history.place :=
  match history with
  | .nil _ => RecordTransfer.identity
  | .cons step rest =>
    let next := recordTransfer rest
    fun old => (step.recordTransfer old).append (next (step.terminalRecords old))
termination_by structural history

end ShrinkVertexHistory

namespace BlockVertexHistory

variable {D : Type} {port d₀ pad r n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ j i, ports.neighbor j i ≠ j} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port r js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ r}
  (history : BlockVertexHistory ports hn nl slots js A F)
  (old : RecordFamily (NumberedPosition n (laneBits port r js)))

/-- Recover pre-refresh records through the unique previous vertex at the restored port. -/
def refreshTransfer : RecordTransfer (history.shrinking.terminalRecords old)
    (history.terminalRecords old) (RefreshNumbering.vertices (beforeRefresh js n) port r) :=
  let place := RefreshNumbering.vertices (beforeRefresh js n) port r
  {
    embed := fun u e => .inr ((place.symm_apply_apply u).symm ▸ e)
    recover := fun v a => match a with
      | .inl _ => none
      | .inr e => some ⟨⟨place.symm v, place.apply_symm_apply v⟩, e⟩
    recover_embed := by
      intro u a
      apply congrArg some
      apply Sigma.ext (Subtype.ext (place.symm_apply_apply u))
      exact eqRec_heq (place.symm_apply_apply u).symm a }

/-- Preserve exact addresses through the selected shrinking layouts and the refresh. -/
def recordTransfer : RecordTransfer old (history.terminalRecords old) history.place :=
  (history.shrinking.recordTransfer old).append (history.refreshTransfer old)

end BlockVertexHistory

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
