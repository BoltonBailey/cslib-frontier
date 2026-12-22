/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses

/-!
# Refresh port definitions and a freshness interface lemma

Install the selected evaluator alongside the shrinking history. The keys
reading the original prepared words are exactly those which the block's
refresh transfer cannot decode as earlier records.

This module provides definitions and one interface lemma. The planned
coverage proof will combine the shrinking evaluator with the refresh
evaluator and use the read obligation of each port to prove that the
combined block still reads its selected prepared words. Keeping the port
interface separate lets that proof depend on the coverage construction
without making the port definitions depend on it.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PartyTensor PortRefresh RotationMap

variable {K D : Type} [CommSemiring K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

variable (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width e))

variable {V E W F : Type} [Finite V] {src dst : E → V} {src' dst' : F → W}
  {original : WidthNetwork src dst K} {terminal : WidthNetwork src' dst' K}
  {place : V → W} {Address : W → Type}
  (eval : PreparedContraction original terminal place Address) (host : W)
  (choice : eval.Hidden host) (external : (e : F) → BitString (terminal.width e))

/-- A refresh port is read from the actual lifted record keys of the same selected history. -/
structure TapePort where
  /-- The assignment of the port's records to keys in the prepared history. -/
  key : Records (ports := ports) (pad := pad) v → Address host
  /-- Each lifted key reads this port's actual prepared value. -/
  prepare : ∀ a, eval.prepare host choice external (key a) = prepareWord term v h bits a

/-- The immediate numbered refresh evaluator keeps its own record addresses. -/
def TapePort.localPort : TapePort term v h bits
    (preparedTerm (hn := hn) (nl := nl) (slots := slots) term) v h bits :=
  ⟨id, fun _ => rfl⟩

variable (port : TapePort term v h bits eval host choice external)

/-- A decodable renaming of the record family preserves the port's literal reads. -/
def TapePort.rekey {NewAddress : W → Type} (key : ∀ w, Address w → NewAddress w)
    (decode : ∀ w, NewAddress w → Option (Address w))
    (inverse : ∀ a, decode host (key host (port.key a)) = some (port.key a)) :
    TapePort term v h bits (eval.rekey key decode) host choice external where
  key := key host ∘ port.key
  prepare a := by
    change (decode host (key host (port.key a))).bind (eval.prepare host choice external) = _
    rw [inverse]
    exact port.prepare a

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockVertexHistory

open PartyTensor PortRefresh RotationMap RefreshNumbering

variable {K D : Type} [CommSemiring K] {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (history : BlockVertexHistory ports hn nl slots js A F)
  (old : RecordFamily (NumberedPosition n (laneBits port suffix js)))
  (N : history.middle.Network K) (term : (plan history.middle N).PortTerm (G := ports) (K := K))

/-- Install the exact same selected refresh evaluator under the block's fresh record tag. -/
noncomputable def refreshEvaluator :
    PreparedContraction N (termNetwork history.middle N hn nl slots term)
      (vertices (beforeRefresh js n) port suffix) (history.terminalRecords old).Address :=
  (preparedTerm (hn := hn) (nl := nl) (slots := slots) term).rekey
    (fun _ => Sum.inl) (fun _ => fun | .inl e => some e | .inr _ => none)

variable (v : NumberedPosition (beforeRefresh js n * 2 ^ port) suffix)
  (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v)
  (bits : (e : Arc (beforeRefresh js n * 2 ^ port) d₀ suffix) →
    BitString ((termNetwork history.middle N hn nl slots term).width e))

/-- Read the selected port in the actual terminal record family of the block. -/
noncomputable def refreshPort :
    TapePort term v h bits (history.refreshEvaluator old N term) v h bits :=
  TapePort.rekey (NewAddress := (history.terminalRecords old).Address) term v h bits
    (preparedTerm (hn := hn) (nl := nl) (slots := slots) term) v h bits
    (TapePort.localPort term v h bits)
    (fun _ => Sum.inl) (fun _ => fun | .inl e => some e | .inr _ => none) (fun _ => rfl)

/-- A terminal address is fresh exactly when the installed port assigns a record to it. -/
theorem refreshTransfer_recover_eq_none_iff (a : (history.terminalRecords old).Address v) :
    (history.refreshTransfer old).recover v a = none ↔
      ∃ key, (history.refreshPort old N term v h bits).key key = a := by
  constructor
  · intro fresh
    cases a with
    | inl key => exact ⟨key, rfl⟩
    | inr earlier => cases fresh
  · rintro ⟨key, rfl⟩
    rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockVertexHistory
