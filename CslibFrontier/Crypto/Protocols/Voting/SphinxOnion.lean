/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Tactic.UniformRelabel

/-!
# Algebraic Sphinx Layered Onion Routing and Idealized Uniform-Key Unlinkability

This module formalizes an algebraic and exact-`PMF` model of fixed-length `L`-slot Sphinx layered
onion routing motivated by [DanezisGoldberg2009] and [CamenischLysyanskaya2005]:

* **Fixed-shape headers with embedded next-hop MACs**: each `SphinxHeader` carries a blinded group
  element `groupElem`, an `L`-slot routing vector `routingInfo : Fin L → SphinxSlot Slot Tag` where
  each entry pairs a routing instruction `node : Slot` with the next hop's header tag
  `nextMac : Tag`, and a per-hop header MAC `mac : Tag`.
* **Header-authenticating `verifyHopMac` and Sphinx filler**: `sphinxWrapHop` computes the header
  tag `macFn key.macKey α' maskedRoute` over the full masked header `(groupElem, routingInfo)` and
  embeds the inner packet's `header.mac` inside slot `0`. `wrapOnion` pre-propagates the per-hop
  padding filler across the `k`-hop route (`k ≤ L`) so that peeling hop `i` reproduces the exact
  full `SphinxPacket` expected by hop `i + 1` (including trailing padding slots and next-hop MAC).
  Multi-hop wrapping and peeling recover the payload (`peelRoute_wrapOnion_payload`), group element
  (`peelRoute_wrapOnion_groupElem`), final MAC (`peelRoute_wrapOnion_mac`), ordered routing
  instructions (`peelRoute_wrapOnion_routing`), and per-hop MAC verification along the entire route
  (`peelRoute_wrapOnion_verifyMacs`).
* **Idealized uniform-key hop unlinkability**: `idealSphinxHopDist` draws fresh independent uniform
  `SphinxHopKey` values per packet in a prime-order group, one-time-padding every output field
  independently of the input packet so `idealSphinxHopDist_eq` holds pointwise for each fixed
  permutation `π` (even without the shuffle) and yields `Game.advantage = 0`
  (`idealSphinx_onionUnlinkability_advantage_zero`,
  `idealSphinx_onionUnlinkability_indistinguishableWithin`).

## Model and scope

All theorems in this module are **algebraic or idealized uniform-key steps**, not the computational
DDH/PRF/MAC security endpoints of [DanezisGoldberg2009] or [CamenischLysyanskaya2005]:

* Per-hop blinding scalars, stream masks, and MAC keys in `idealSphinxHopDist` are sampled as fresh
  independent uniform values rather than derived from Diffie–Hellman shared secrets via a PRF or
  random oracle. Computational DDH/PRF key derivation and EUF-CMA / universal-hash unforgeability
  of `macFn` are out of scope.
* Boundary checks: `brokenOnion_unlinkability_advantage_one` gives an exact `Game.advantage = 1`
  witness for an identity hop (`PMF.pure`), and inline `private example` checks over `ZMod 5`
  verify non-vacuity (`Game.advantage < 1`) and concrete multi-hop `verifyHopMac` acceptance and
  tamper rejection.

## Main definitions

* `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxSlot`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxHeader`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxPacket`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxRoute`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.SphinxHopKey`: Sphinx onion domain structures.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxWrapHop`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.sphinxPeelHop`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.verifyHopMac`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.wrapOnion`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteSlots`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRouteVerifyMacs`: algebraic Sphinx wrapping,
  filler propagation, peeling, and header MAC verification.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.idealSphinxHopDist`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.onionUnlinkabilityGame`: idealized uniform-key Sphinx
  hop distribution and unlinkability experiment.

## Main results

* `Cslib.Crypto.Protocols.Voting.SphinxOnion.verifyHopMac_wrapHop`: algebraic single-hop header
  MAC completeness.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_payload`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_groupElem`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_mac`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_routing`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.peelRoute_wrapOnion_verifyMacs`: algebraic multi-hop
  Sphinx payload, group-element, MAC, routing-slot, and per-hop MAC verification correctness steps.
* `Cslib.Crypto.Protocols.Voting.SphinxOnion.idealSphinxHopDist_eq`,
  `Cslib.Crypto.Protocols.Voting.SphinxOnion.idealSphinx_onionUnlinkability_advantage_zero`,
  `idealSphinx_onionUnlinkability_indistinguishableWithin`:
  idealized uniform-key `0`-advantage Sphinx hop unlinkability steps.

## References

* [J. Camenisch, A. Lysyanskaya, *A Formal Treatment of Onion Routing*,
  CRYPTO 2005][CamenischLysyanskaya2005].
* [G. Danezis, I. Goldberg, *Sphinx: A Compact and Provably Secure Mix Format*,
  IEEE S&P 2009][DanezisGoldberg2009].
-/

public section

namespace Cslib.Crypto.Protocols.Voting.SphinxOnion

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Sphinx onion routing domain structures -/

/-- A single fixed-width Sphinx routing-vector slot pairing a hop routing instruction `node` with
the next hop's header authentication tag `nextMac`. -/
@[ext]
structure SphinxSlot (Slot Tag : Type*) where
  /-- Routing instruction / next-hop identifier at this slot. -/
  node : Slot
  /-- Header authentication tag carried inside the masked routing vector for the next hop. -/
  nextMac : Tag

namespace SphinxSlot

/-- Equivalence unpacking `SphinxSlot` into a pair `(node, nextMac)`. -/
@[expose] def equivProd {Slot Tag : Type*} : SphinxSlot Slot Tag ≃ Slot × Tag where
  toFun s := (s.node, s.nextMac)
  invFun
    | (n, t) => ⟨n, t⟩
  left_inv _ := rfl
  right_inv
    | (_, _) => rfl

/-- Finitely many `SphinxSlot` entries when `Slot` and `Tag` are finite. -/
instance instFintype {Slot Tag : Type*} [Fintype Slot] [Fintype Tag] :
    Fintype (SphinxSlot Slot Tag) :=
  Fintype.ofEquiv _ equivProd.symm

/-- Nonemptiness of `SphinxSlot` when `Slot` and `Tag` are nonempty. -/
instance instNonempty {Slot Tag : Type*} [Nonempty Slot] [Nonempty Tag] :
    Nonempty (SphinxSlot Slot Tag) :=
  ⟨⟨Classical.arbitrary Slot, Classical.arbitrary Tag⟩⟩

/-- Componentwise addition on `SphinxSlot` for stream masking. -/
instance instAdd {Slot Tag : Type*} [Add Slot] [Add Tag] : Add (SphinxSlot Slot Tag) :=
  ⟨fun a b => ⟨a.node + b.node, a.nextMac + b.nextMac⟩⟩

/-- Zero `SphinxSlot`. -/
instance instZero {Slot Tag : Type*} [Zero Slot] [Zero Tag] : Zero (SphinxSlot Slot Tag) :=
  ⟨⟨0, 0⟩⟩

/-- Componentwise negation on `SphinxSlot`. -/
instance instNeg {Slot Tag : Type*} [Neg Slot] [Neg Tag] : Neg (SphinxSlot Slot Tag) :=
  ⟨fun a => ⟨-a.node, -a.nextMac⟩⟩

/-- Componentwise subtraction on `SphinxSlot` for stream unmasking. -/
instance instSub {Slot Tag : Type*} [Sub Slot] [Sub Tag] : Sub (SphinxSlot Slot Tag) :=
  ⟨fun a b => ⟨a.node - b.node, a.nextMac - b.nextMac⟩⟩

/-- Componentwise `AddCommGroup` structure on `SphinxSlot`. -/
instance instAddCommGroup {Slot Tag : Type*} [AddCommGroup Slot] [AddCommGroup Tag] :
    AddCommGroup (SphinxSlot Slot Tag) where
  add_assoc a b c := SphinxSlot.ext (add_assoc a.node b.node c.node)
    (add_assoc a.nextMac b.nextMac c.nextMac)
  zero_add a := SphinxSlot.ext (zero_add a.node) (zero_add a.nextMac)
  add_zero a := SphinxSlot.ext (add_zero a.node) (add_zero a.nextMac)
  add_comm a b := SphinxSlot.ext (add_comm a.node b.node) (add_comm a.nextMac b.nextMac)
  neg_add_cancel a := SphinxSlot.ext (neg_add_cancel a.node) (neg_add_cancel a.nextMac)
  sub_eq_add_neg a b := SphinxSlot.ext (sub_eq_add_neg a.node b.node)
    (sub_eq_add_neg a.nextMac b.nextMac)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `node` projection of `SphinxSlot` addition. -/
@[simp, scoped grind =]
theorem add_node {Slot Tag : Type*} [Add Slot] [Add Tag] (a b : SphinxSlot Slot Tag) :
    (a + b).node = a.node + b.node := rfl

/-- `nextMac` projection of `SphinxSlot` addition. -/
@[simp, scoped grind =]
theorem add_nextMac {Slot Tag : Type*} [Add Slot] [Add Tag] (a b : SphinxSlot Slot Tag) :
    (a + b).nextMac = a.nextMac + b.nextMac := rfl

/-- `node` projection of `SphinxSlot` subtraction. -/
@[simp, scoped grind =]
theorem sub_node {Slot Tag : Type*} [Sub Slot] [Sub Tag] (a b : SphinxSlot Slot Tag) :
    (a - b).node = a.node - b.node := rfl

/-- `nextMac` projection of `SphinxSlot` subtraction. -/
@[simp, scoped grind =]
theorem sub_nextMac {Slot Tag : Type*} [Sub Slot] [Sub Tag] (a b : SphinxSlot Slot Tag) :
    (a - b).nextMac = a.nextMac - b.nextMac := rfl

end SphinxSlot

/-- Fixed-shape `L`-slot Sphinx packet header (after [DanezisGoldberg2009]): carries a blinded
group element `groupElem`, an `L`-slot routing vector `routingInfo` whose length `L` stays constant
across hops, and a per-hop MAC `mac`. -/
@[ext]
structure SphinxHeader (GroupElem RoutingSlot Tag : Type*) (L : ℕ) where
  /-- Blinded ephemeral group element `α_i`, updated at each hop by scalar blinding. -/
  groupElem : GroupElem
  /-- Fixed-length `L`-slot routing vector shifted left and re-padded at every hop. -/
  routingInfo : Fin L → RoutingSlot
  /-- Per-hop authentication tag verifying `(groupElem, routingInfo)`. -/
  mac : Tag

/-- A complete Sphinx onion packet pairing a constant-shape header with a layered-masked payload. -/
@[ext]
structure SphinxPacket (GroupElem RoutingSlot Tag Payload : Type*) (L : ℕ) where
  /-- Constant-length Sphinx routing header. -/
  header : SphinxHeader GroupElem RoutingSlot Tag L
  /-- Layered-encrypted payload body. -/
  payload : Payload

/-- A `k`-hop Sphinx route specifying the ordered sequence of mix nodes and per-hop shared keys. -/
@[ext]
structure SphinxRoute (NodeId Key : Type*) (k : ℕ) where
  /-- Ordered sequence of `k` routing instructions / mix node identifiers along the path. -/
  hops : Fin k → NodeId
  /-- Per-hop blinding, stream-masking, and MAC keys shared between sender and hop `i`. -/
  sharedKeys : Fin k → Key

/-- Per-hop Sphinx key bundle for an additive `ZMod q`-module header group, `L`-slot routing
vector (`SphinxSlot Slot Tag`), MAC key type `MacKey`, and additive payload group `Payload`. -/
@[ext]
structure SphinxHopKey (q L : ℕ) (MacKey Slot Tag Payload : Type*) where
  /-- Invertible group blinding factor `b ∈ (ZMod q)ˣ` applied as `b • α` when peeling. -/
  blinding : (ZMod q)ˣ
  /-- Per-hop stream mask added to all `L` routing entries when wrapping and subtracted on peel. -/
  routeMask : Fin L → SphinxSlot Slot Tag
  /-- Fresh padding entry appended at position `L - 1` after shifting left on peel. -/
  padSlot : SphinxSlot Slot Tag
  /-- Per-hop MAC key used to authenticate `(groupElem, routingInfo)`. -/
  macKey : MacKey
  /-- Per-hop additive payload mask added when wrapping and subtracted on peel. -/
  payloadMask : Payload

/-- Equivalence unpacking `SphinxHopKey` into a nested product of its five components. -/
@[expose] def SphinxHopKey.equivProd {q L : ℕ} {MacKey Slot Tag Payload : Type*} :
    SphinxHopKey q L MacKey Slot Tag Payload ≃
      (ZMod q)ˣ × (Fin L → SphinxSlot Slot Tag) × SphinxSlot Slot Tag × MacKey × Payload where
  toFun k := (k.blinding, k.routeMask, k.padSlot, k.macKey, k.payloadMask)
  invFun
    | (b, rm, pad, mkey, pm) => ⟨b, rm, pad, mkey, pm⟩
  left_inv _ := rfl
  right_inv
    | (_, _, _, _, _) => rfl

/-- Finitely many Sphinx hop keys when the modulus is nonzero and component types are finite. -/
instance SphinxHopKey.instFintype {q L : ℕ} {MacKey Slot Tag Payload : Type*} [NeZero q]
    [Fintype MacKey] [Fintype Slot] [Fintype Tag] [Fintype Payload] :
    Fintype (SphinxHopKey q L MacKey Slot Tag Payload) :=
  Fintype.ofEquiv _ SphinxHopKey.equivProd.symm

/-- Nonemptiness of `SphinxHopKey` whenever component types are nonempty. -/
instance SphinxHopKey.instNonempty {q L : ℕ} {MacKey Slot Tag Payload : Type*}
    [Nonempty MacKey] [Nonempty Slot] [Nonempty Tag] [Nonempty Payload] :
    Nonempty (SphinxHopKey q L MacKey Slot Tag Payload) :=
  ⟨⟨1, fun _ => Classical.arbitrary _, Classical.arbitrary _,
    Classical.arbitrary MacKey, Classical.arbitrary Payload⟩⟩

/-! ### Fixed-length routing slot shifts and multi-hop Sphinx correctness -/

/-- Insert `head` at slot `0` and shift existing routing slots right by one, keeping fixed length
`L` (discarding slot `L - 1`). -/
@[expose] def shiftRight {α : Type*} {L : ℕ} (head : α) (r : Fin L → α) : Fin L → α :=
  fun j => if h : j.val = 0 then head else r ⟨j.val - 1, by omega⟩

/-- Shift routing slots left by one (dropping slot `0`) and append `pad` at slot `L - 1`,
preserving fixed length `L`. -/
@[expose] def shiftLeftPad {α : Type*} {L : ℕ} (pad : α) (r : Fin L → α) : Fin L → α :=
  fun j => if h : j.val + 1 < L then r ⟨j.val + 1, h⟩ else pad

/-- Reading slot `0` of `shiftRight head r` returns `head`. -/
@[simp, scoped grind =]
theorem shiftRight_zero {α : Type*} {L : ℕ} (hL : 0 < L) (head : α) (r : Fin L → α) :
    shiftRight head r ⟨0, hL⟩ = head := rfl

/-- Reading slot `i + 1` of `shiftRight head r` returns `r i`. -/
@[scoped grind =]
theorem shiftRight_succ {α : Type*} {L : ℕ} (head : α) (r : Fin L → α) {i : ℕ} (hi : i + 1 < L) :
    shiftRight head r ⟨i + 1, hi⟩ = r ⟨i, by omega⟩ := by
  simp only [shiftRight, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]

/-- Reading slot `i` (`i + 1 < L`) of `shiftLeftPad pad r` returns `r (i + 1)`. -/
@[scoped grind =]
theorem shiftLeftPad_lt {α : Type*} {L : ℕ} (pad : α) (r : Fin L → α) {i : ℕ} (hi : i + 1 < L) :
    shiftLeftPad pad r ⟨i, by omega⟩ = r ⟨i + 1, hi⟩ := by
  simp only [shiftLeftPad, hi, ↓reduceDIte]

/-- Reading the final slot `L - 1` of `shiftLeftPad pad r` returns `pad`. -/
@[scoped grind =]
theorem shiftLeftPad_last {α : Type*} {L : ℕ} (hL : 0 < L) (pad : α) (r : Fin L → α) :
    shiftLeftPad pad r ⟨L - 1, by omega⟩ = pad := by
  have hnot : ¬ (L - 1 + 1 < L) := by omega
  simp only [shiftLeftPad, hnot, ↓reduceDIte]

/-- Shifting right and then shifting left recovers every slot `j` strictly before the end
(`j.val + 1 < L`). -/
@[scoped grind =]
theorem shiftLeftPad_shiftRight {α : Type*} {L : ℕ} (pad head : α) (r : Fin L → α) (j : Fin L)
    (hj : j.val + 1 < L) :
    shiftLeftPad pad (shiftRight head r) j = r j := by
  simp only [shiftLeftPad, hj, ↓reduceDIte, shiftRight, Nat.succ_ne_zero, Nat.add_sub_cancel,
    Fin.eta]

section SphinxAlgebra

variable {q L : ℕ} {G MacKey Slot Tag Payload : Type*}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Slot] [AddCommGroup Tag] [AddCommGroup Payload]

/-- Single-hop routing-vector peel: unmask all `L` entries with `key.routeMask`, shift left by one,
and append `key.padSlot` at index `L - 1`. -/
@[expose] def peelRouting (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (r : Fin L → SphinxSlot Slot Tag) : Fin L → SphinxSlot Slot Tag :=
  shiftLeftPad key.padSlot (fun j => r j - key.routeMask j)

/-- Single-hop Sphinx packet peel: blinds `groupElem` by `key.blinding`, peels `routingInfo` via
`peelRouting`, extracts the next hop's MAC from unmasked slot `0`, and unmasks `payload`. -/
@[expose] def sphinxPeelHop (hL : 0 < L) (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
  ⟨⟨key.blinding • pkt.header.groupElem,
    peelRouting key pkt.header.routingInfo,
    (pkt.header.routingInfo ⟨0, hL⟩ - key.routeMask ⟨0, hL⟩).nextMac⟩,
    pkt.payload - key.payloadMask⟩

/-- Single-hop Sphinx packet wrap (algebraic step after [DanezisGoldberg2009]): applies inverse
blinding `b⁻¹ • α`, inserts `⟨slot, pkt.header.mac⟩` at index `0` via `shiftRight`, masks all `L`
entries with `key.routeMask`, authenticates the resulting masked header `(α', maskedRoute)` via
`macFn key.macKey`, and masks `payload` by adding `key.payloadMask`. -/
@[expose] def sphinxWrapHop (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
  let α' := key.blinding⁻¹ • pkt.header.groupElem
  let maskedRoute : Fin L → SphinxSlot Slot Tag :=
    fun j => shiftRight ⟨slot, pkt.header.mac⟩ pkt.header.routingInfo j + key.routeMask j
  ⟨⟨α', maskedRoute, macFn key.macKey α' maskedRoute⟩, pkt.payload + key.payloadMask⟩

/-- Extract the active hop routing instruction at slot `0` by unmasking `routingInfo 0`. -/
@[expose] def extractHopSlot (hL : 0 < L) (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) : Slot :=
  (pkt.header.routingInfo ⟨0, hL⟩ - key.routeMask ⟨0, hL⟩).node

/-- Verify the per-hop header MAC `pkt.header.mac` over the full incoming masked header
`(pkt.header.groupElem, pkt.header.routingInfo)` using `macFn key.macKey`. -/
@[expose] def verifyHopMac [DecidableEq Tag]
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) : Bool :=
  decide (pkt.header.mac = macFn key.macKey pkt.header.groupElem pkt.header.routingInfo)

/-- Algebraic single-hop MAC completeness step: wrapping a packet under `macFn` installs the exact
header authentication tag checked by `verifyHopMac`. -/
@[simp, scoped grind =]
theorem verifyHopMac_wrapHop [DecidableEq Tag]
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    verifyHopMac macFn key (sphinxWrapHop macFn key slot pkt) = true := by
  simp only [verifyHopMac, sphinxWrapHop, decide_true]

/-- Single-hop round-trip on the group element: `sphinxPeelHop` cancels `sphinxWrapHop`'s inverse
blinding. -/
@[simp, scoped grind =]
theorem peelHop_wrapHop_groupElem (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    (sphinxPeelHop hL key (sphinxWrapHop macFn key slot pkt)).header.groupElem =
      pkt.header.groupElem := by
  simp only [sphinxWrapHop, sphinxPeelHop, Units.smul_def, smul_smul, Units.mul_inv, one_smul]

/-- Single-hop round-trip on the payload: `sphinxPeelHop` cancels `sphinxWrapHop`'s payload
mask. -/
@[simp, scoped grind =]
theorem peelHop_wrapHop_payload (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    (sphinxPeelHop hL key (sphinxWrapHop macFn key slot pkt)).payload = pkt.payload := by
  simp only [sphinxWrapHop, sphinxPeelHop, add_sub_cancel_right]

/-- Single-hop round-trip on the next-hop MAC: `sphinxPeelHop` recovers `pkt.header.mac` from
unmasked slot `0`. -/
@[simp, scoped grind =]
theorem peelHop_wrapHop_mac (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    (sphinxPeelHop hL key (sphinxWrapHop macFn key slot pkt)).header.mac = pkt.header.mac := by
  simp only [sphinxWrapHop, sphinxPeelHop, shiftRight_zero, add_sub_cancel_right]

/-- Single-hop routing instruction recovery: unmasking slot `0` after `sphinxWrapHop` returns
`slot`. -/
@[simp, scoped grind =]
theorem extractHopSlot_wrapHop (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    extractHopSlot hL key (sphinxWrapHop macFn key slot pkt) = slot := by
  simp only [extractHopSlot, sphinxWrapHop, shiftRight_zero, add_sub_cancel_right]

/-- Single-hop routing tail recovery: for every slot `j` with `j.val + 1 < L`, peeling a wrapped
packet restores `pkt.header.routingInfo j`. -/
@[scoped grind =]
theorem peelHop_wrapHop_routingInfo (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (key : SphinxHopKey q L MacKey Slot Tag Payload) (slot : Slot)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) (j : Fin L) (hj : j.val + 1 < L) :
    (sphinxPeelHop hL key (sphinxWrapHop macFn key slot pkt)).header.routingInfo j =
      pkt.header.routingInfo j := by
  simp only [sphinxWrapHop, sphinxPeelHop, peelRouting, add_sub_cancel_right]
  exact shiftLeftPad_shiftRight key.padSlot ⟨slot, pkt.header.mac⟩ pkt.header.routingInfo j hj

/-- Drop the first hop of a `(k + 1)`-hop `SphinxRoute`. -/
@[expose] def routeTail {NodeId Key : Type*} {k : ℕ} (route : SphinxRoute NodeId Key (k + 1)) :
    SphinxRoute NodeId Key k :=
  ⟨Fin.tail route.hops, Fin.tail route.sharedKeys⟩

/-- Multi-hop Sphinx onion wrapping along a `k`-hop `SphinxRoute` (propagating the trailing Sphinx
padding filler from `pkt.header.routingInfo` via `peelRouting` so every intermediate hop's MAC
verifies over the full `L`-slot header). -/
@[expose] def wrapOnion (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L
  | 0, _, pkt => pkt
  | _ + 1, route, pkt =>
    let nextPkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
      ⟨⟨pkt.header.groupElem, peelRouting (route.sharedKeys 0) pkt.header.routingInfo,
        pkt.header.mac⟩, pkt.payload⟩
    sphinxWrapHop macFn (route.sharedKeys 0) (route.hops 0)
      (wrapOnion macFn (routeTail route) nextPkt)

/-- Multi-hop hop-by-hop onion peeling along a `k`-hop `SphinxRoute` in order `0, 1, …, k - 1`. -/
@[expose] def peelRoute (hL : 0 < L) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L
  | 0, _, pkt => pkt
  | _ + 1, route, pkt =>
    peelRoute hL (routeTail route) (sphinxPeelHop hL (route.sharedKeys 0) pkt)

/-- Record the routing instruction exposed at slot `0` at each hop `0, 1, …, k - 1` during
hop-by-hop peeling. -/
@[expose] def peelRouteSlots (hL : 0 < L) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    Fin k → Slot
  | 0, _, _ => Fin.elim0
  | _ + 1, route, pkt =>
    Fin.cons (extractHopSlot hL (route.sharedKeys 0) pkt)
      (peelRouteSlots hL (routeTail route) (sphinxPeelHop hL (route.sharedKeys 0) pkt))

/-- Record the `verifyHopMac` outcome at each hop `0, 1, …, k - 1` during hop-by-hop peeling. -/
@[expose] def peelRouteVerifyMacs [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ},
    SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k →
    SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L →
    Fin k → Bool
  | 0, _, _ => Fin.elim0
  | _ + 1, route, pkt =>
    Fin.cons (verifyHopMac macFn (route.sharedKeys 0) pkt)
      (peelRouteVerifyMacs hL macFn (routeTail route) (sphinxPeelHop hL (route.sharedKeys 0) pkt))

/-- `wrapOnion` at `0` hops is the identity. -/
@[simp, scoped grind =]
theorem wrapOnion_zero (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) 0)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    wrapOnion macFn route pkt = pkt := rfl

/-- `wrapOnion` unfolds at `k + 1` hops by propagating one `peelRouting` filler step before
wrapping hop `0`. -/
@[simp, scoped grind =]
theorem wrapOnion_succ (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) (k + 1))
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    wrapOnion macFn route pkt =
      sphinxWrapHop macFn (route.sharedKeys 0) (route.hops 0)
        (wrapOnion macFn (routeTail route)
          ⟨⟨pkt.header.groupElem, peelRouting (route.sharedKeys 0) pkt.header.routingInfo,
            pkt.header.mac⟩, pkt.payload⟩) := rfl

/-- `peelRoute` at `0` hops is the identity. -/
@[simp, scoped grind =]
theorem peelRoute_zero (hL : 0 < L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) 0)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    peelRoute hL route pkt = pkt := rfl

/-- Sphinx filler invariant: `wrapOnion` preserves `pkt.header.routingInfo` on every trailing slot
`j ≥ k`. -/
private theorem wrapOnion_routingInfo_agree
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) :
    ∀ {k : ℕ} (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
      (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L)
      (j : Fin L), k ≤ j.val →
      (wrapOnion macFn route pkt).header.routingInfo j = pkt.header.routingInfo j
  | 0, _, _, _, _ => rfl
  | k + 1, route, pkt, j, hj => by
    have hne : j.val ≠ 0 := by omega
    have hprev : k ≤ j.val - 1 := by omega
    have hj1 : j.val - 1 + 1 < L := by omega
    have hIH := wrapOnion_routingInfo_agree macFn (routeTail route)
      ⟨⟨pkt.header.groupElem, peelRouting (route.sharedKeys 0) pkt.header.routingInfo,
        pkt.header.mac⟩, pkt.payload⟩ ⟨j.val - 1, by omega⟩ hprev
    simp only [wrapOnion_succ, sphinxWrapHop, shiftRight, hne, ↓reduceDIte]
    rw [hIH]
    dsimp only
    rw [peelRouting, shiftLeftPad_lt (hi := hj1)]
    have hfin : (⟨j.val - 1 + 1, hj1⟩ : Fin L) = j := Fin.ext (by dsimp only; omega)
    rw [hfin, sub_add_cancel]

/-- Exact single-hop peel step on `wrapOnion`: when `k + 1 ≤ L`, peeling hop `0` reproduces the
exact full inner `SphinxPacket` (including trailing padding slots and next-hop MAC). -/
private theorem peelHop_wrapOnion_succ (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) {k : ℕ} (hk : k + 1 ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) (k + 1))
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    sphinxPeelHop hL (route.sharedKeys 0) (wrapOnion macFn route pkt) =
      wrapOnion macFn (routeTail route)
        ⟨⟨pkt.header.groupElem, peelRouting (route.sharedKeys 0) pkt.header.routingInfo,
          pkt.header.mac⟩, pkt.payload⟩ := by
  let nextPkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L :=
    ⟨⟨pkt.header.groupElem, peelRouting (route.sharedKeys 0) pkt.header.routingInfo,
      pkt.header.mac⟩, pkt.payload⟩
  let inner := wrapOnion macFn (routeTail route) nextPkt
  refine SphinxPacket.ext (SphinxHeader.ext ?_ (funext fun j => ?_) ?_) ?_
  · exact peelHop_wrapHop_groupElem hL macFn (route.sharedKeys 0) (route.hops 0) inner
  · by_cases hj : j.val + 1 < L
    · exact peelHop_wrapHop_routingInfo hL macFn (route.sharedKeys 0) (route.hops 0) inner j hj
    · have hjlast : j = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hjlast]
      have hlast : inner.header.routingInfo ⟨L - 1, by omega⟩ = (route.sharedKeys 0).padSlot := by
        rw [wrapOnion_routingInfo_agree macFn (routeTail route) nextPkt ⟨L - 1, by omega⟩
          (by dsimp only; omega)]
        dsimp only [nextPkt, peelRouting]
        exact shiftLeftPad_last hL _ _
      rw [hlast]
      simp only [sphinxPeelHop, peelRouting]
      exact shiftLeftPad_last hL _ _
  · exact peelHop_wrapHop_mac hL macFn (route.sharedKeys 0) (route.hops 0) inner
  · exact peelHop_wrapHop_payload hL macFn (route.sharedKeys 0) (route.hops 0) inner

/-- Shared congruence helper: any packet projection whose single-hop peel depends only on that
projection is preserved across multi-hop `peelRoute` executions. -/
private theorem peelRoute_proj_congr (hL : 0 < L) {α : Type*}
    (proj : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L → α)
    (hstep : ∀ (key : SphinxHopKey q L MacKey Slot Tag Payload) {p₁ p₂},
      proj p₁ = proj p₂ → proj (sphinxPeelHop hL key p₁) = proj (sphinxPeelHop hL key p₂)) :
    ∀ {m : ℕ} (r : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) m)
      {p₁ p₂ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L},
      proj p₁ = proj p₂ → proj (peelRoute hL r p₁) = proj (peelRoute hL r p₂)
  | 0, _, _, _, h => h
  | _ + 1, r, _, _, h => peelRoute_proj_congr hL proj hstep (routeTail r) (hstep (r.sharedKeys 0) h)

/-- Algebraic multi-hop Sphinx payload correctness step (after [DanezisGoldberg2009];
[CamenischLysyanskaya2005], not the full computational Sphinx protocol): peeling a `k`-hop wrapped
onion recovers the exact original payload. -/
theorem peelRoute_wrapOnion_payload (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    (peelRoute hL route (wrapOnion macFn route pkt)).payload = pkt.payload
  | 0, _, _ => rfl
  | _ + 1, route, pkt =>
    (peelRoute_proj_congr hL SphinxPacket.payload (fun _ _ _ hp => by simp only [sphinxPeelHop, hp])
      (routeTail route) (peelHop_wrapHop_payload hL macFn _ _ _)).trans
      (peelRoute_wrapOnion_payload hL macFn (routeTail route) _)

/-- Algebraic multi-hop Sphinx group-element correctness step (after [DanezisGoldberg2009]):
peeling a `k`-hop wrapped onion recovers the exact initial group element `pkt.header.groupElem`. -/
theorem peelRoute_wrapOnion_groupElem (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ}
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    (peelRoute hL route (wrapOnion macFn route pkt)).header.groupElem =
      pkt.header.groupElem
  | 0, _, _ => rfl
  | _ + 1, route, pkt =>
    (peelRoute_proj_congr hL (fun p => p.header.groupElem)
      (fun _ _ _ hg => by simp only [sphinxPeelHop, hg])
      (routeTail route) (peelHop_wrapHop_groupElem hL macFn _ _ _)).trans
      (peelRoute_wrapOnion_groupElem hL macFn (routeTail route) _)

/-- Algebraic multi-hop Sphinx final-MAC recovery step (after [DanezisGoldberg2009]): whenever
`k ≤ L`, peeling `wrapOnion macFn route pkt` recovers the exact destination header tag
`pkt.header.mac`. -/
theorem peelRoute_wrapOnion_mac (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ} (_hk : k ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    (peelRoute hL route (wrapOnion macFn route pkt)).header.mac = pkt.header.mac
  | 0, _, _, _ => rfl
  | _ + 1, hk, route, pkt => by
    rw [peelRoute, peelHop_wrapOnion_succ hL macFn hk route pkt]
    exact peelRoute_wrapOnion_mac hL macFn (Nat.le_of_succ_le hk) (routeTail route) _

/-- Algebraic multi-hop Sphinx routing correctness step (after [DanezisGoldberg2009], not the full
computational Sphinx protocol): whenever the route length fits within the fixed header slot budget
(`k ≤ L`, `0 < L`), peeling `wrapOnion macFn route pkt` exposes the exact routing instruction
`route.hops i` at every hop `i : Fin k`. -/
theorem peelRoute_wrapOnion_routing (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ} (_hk : k ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L),
    peelRouteSlots hL route (wrapOnion macFn route pkt) = route.hops
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | _ + 1, hk, route, pkt => by
    rw [peelRouteSlots, peelHop_wrapOnion_succ hL macFn hk route pkt,
      peelRoute_wrapOnion_routing hL macFn (Nat.le_of_succ_le hk) (routeTail route) _]
    simp only [wrapOnion_succ, extractHopSlot_wrapHop]
    exact Fin.cons_self_tail route.hops

/-- Algebraic multi-hop Sphinx MAC-chain correctness step (after [DanezisGoldberg2009]): whenever
`k ≤ L`, the Sphinx filler ensures that every intermediate hop `i : Fin k` along `peelRoute`
accepts its incoming header `(groupElem, routingInfo, mac)` under `verifyHopMac`. -/
theorem peelRoute_wrapOnion_verifyMacs [DecidableEq Tag] (hL : 0 < L)
    (macFn : MacKey → G → (Fin L → SphinxSlot Slot Tag) → Tag) : ∀ {k : ℕ} (_hk : k ≤ L)
    (route : SphinxRoute Slot (SphinxHopKey q L MacKey Slot Tag Payload) k)
    (pkt : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) (i : Fin k),
    peelRouteVerifyMacs hL macFn route (wrapOnion macFn route pkt) i = true
  | 0, _, _, _, i => Fin.elim0 i
  | _ + 1, hk, route, pkt, i => by
    rw [peelRouteVerifyMacs, peelHop_wrapOnion_succ hL macFn hk route pkt]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact verifyHopMac_wrapHop macFn (route.sharedKeys 0) (route.hops 0) _
    · exact peelRoute_wrapOnion_verifyMacs hL macFn (Nat.le_of_succ_le hk) (routeTail route) _ j

end SphinxAlgebra

/-! ### Idealized uniform-key Sphinx unlinkability step (`Game.advantage = 0`) -/

section SphinxUnlinkability

variable {q L n : ℕ} {G MacKey Slot Tag Payload : Type*}
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Slot] [AddCommGroup Tag] [AddCommGroup Payload]

variable (q) in
/-- Idealized uniform-key Sphinx mix hop processing a batch of `n` packets: samples a uniform
permutation `π : Equiv.Perm (Fin n)` and fresh independent uniform per-packet `SphinxHopKey` values
`keys`, then outputs the shuffled peeled packets. Because each packet receives an independent
uniform key, every output field is one-time-padded independently of the input packet even for a
fixed `π`. -/
@[expose] noncomputable def idealSphinxHopDist [NeZero q] (hL : 0 < L)
    [Fintype MacKey] [Nonempty MacKey] [Fintype Slot] [Nonempty Slot]
    [Fintype Tag] [Nonempty Tag] [Fintype Payload] [Nonempty Payload]
    (pkts : Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    PMF (Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
    (PMF.uniformOfFintype (Fin n → SphinxHopKey q L MacKey Slot Tag Payload)).map fun keys i =>
      sphinxPeelHop hL (keys i) (pkts (π i))

/-- Canonical `Game`-based Sphinx onion unlinkability experiment: compares two input packet
batches `(pkts₀, pkts₁)` processed by a hop distribution `hopDist` and observed by
`distinguisher`. -/
@[expose] noncomputable def onionUnlinkabilityGame
    (hopDist : (Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) →
      PMF (Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L))
    (pkts₀ pkts₁ : Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L)
    (distinguisher : (Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) → Game)
    (bit : Bool) : Game :=
  (hopDist (if bit then pkts₁ else pkts₀)).bind distinguisher

/-- Re-keying bijection on `SphinxHopKey` transforming the peel of `pkt₁` into the peel of `pkt₀`
given a unit scalar `u` with `pkt₁.header.groupElem = u • pkt₀.header.groupElem`. -/
private def rekeyHopEquiv (u : (ZMod q)ˣ)
    (pkt₀ pkt₁ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) :
    SphinxHopKey q L MacKey Slot Tag Payload ≃ SphinxHopKey q L MacKey Slot Tag Payload where
  toFun k :=
    { blinding := k.blinding * u⁻¹
      routeMask := fun j => k.routeMask j + (pkt₁.header.routingInfo j - pkt₀.header.routingInfo j)
      padSlot := k.padSlot
      macKey := k.macKey
      payloadMask := k.payloadMask + (pkt₁.payload - pkt₀.payload) }
  invFun k :=
    { blinding := k.blinding * u
      routeMask := fun j => k.routeMask j - (pkt₁.header.routingInfo j - pkt₀.header.routingInfo j)
      padSlot := k.padSlot
      macKey := k.macKey
      payloadMask := k.payloadMask - (pkt₁.payload - pkt₀.payload) }
  left_inv k := by
    ext : 1
    · exact inv_mul_cancel_right k.blinding u
    · funext j; exact add_sub_cancel_right _ _
    · rfl
    · rfl
    · exact add_sub_cancel_right _ _
  right_inv k := by
    ext : 1
    · exact mul_inv_cancel_right k.blinding u
    · funext j; exact sub_add_cancel _ _
    · rfl
    · rfl
    · exact sub_add_cancel _ _

/-- Applying `rekeyHopEquiv` aligns `sphinxPeelHop` on `pkt₁` with `sphinxPeelHop` on `pkt₀`
(including the next-hop MAC extracted from unmasked slot `0`). -/
private theorem peelHop_rekeyHopEquiv (hL : 0 < L) {u : (ZMod q)ˣ}
    {pkt₀ pkt₁ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L}
    (hu : pkt₁.header.groupElem = u • pkt₀.header.groupElem)
    (k : SphinxHopKey q L MacKey Slot Tag Payload) :
    sphinxPeelHop hL (rekeyHopEquiv u pkt₀ pkt₁ k) pkt₁ = sphinxPeelHop hL k pkt₀ := by
  have hroute (j : Fin L) :
      pkt₁.header.routingInfo j - (rekeyHopEquiv u pkt₀ pkt₁ k).routeMask j =
        pkt₀.header.routingInfo j - k.routeMask j := by
    simp only [rekeyHopEquiv, Equiv.coe_fn_mk]
    abel
  refine SphinxPacket.ext (SphinxHeader.ext ?_ ?_ ?_) ?_
  · simp only [sphinxPeelHop, rekeyHopEquiv, Equiv.coe_fn_mk, hu, Units.smul_def, smul_smul,
      Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  · simp only [sphinxPeelHop, peelRouting, rekeyHopEquiv, Equiv.coe_fn_mk]
    congr 1
    funext j
    abel
  · simp only [sphinxPeelHop, hroute ⟨0, hL⟩]
  · simp only [sphinxPeelHop, rekeyHopEquiv, Equiv.coe_fn_mk]
    abel

/-- Idealized uniform-key Sphinx hop output invariance step (not the computational DDH/PRF
unlinkability theorem of [DanezisGoldberg2009]): in a prime-order group `G` (`Fintype.card G = q`),
sampling fresh independent uniform `SphinxHopKey` values per packet makes `idealSphinxHopDist`
identical on any two nonzero-header batches `pkts₀, pkts₁` — holding pointwise per packet for every
fixed permutation `π`, even without the shuffle. -/
theorem idealSphinxHopDist_eq [Fact q.Prime] [Fintype G] (hL : 0 < L)
    [Fintype MacKey] [Nonempty MacKey] [Fintype Slot] [Nonempty Slot]
    [Fintype Tag] [Nonempty Tag] [Fintype Payload] [Nonempty Payload]
    (hcard : Fintype.card G = q)
    {pkts₀ pkts₁ : Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L}
    (h₀ : ∀ i, (pkts₀ i).header.groupElem ≠ 0)
    (h₁ : ∀ i, (pkts₁ i).header.groupElem ≠ 0) :
    idealSphinxHopDist q (MacKey := MacKey) hL pkts₀ =
      idealSphinxHopDist q (MacKey := MacKey) hL pkts₁ := by
  have hex : ∀ i : Fin n, ∃ u : (ZMod q)ˣ,
      (pkts₁ i).header.groupElem = u • (pkts₀ i).header.groupElem := fun i => by
    obtain ⟨u, hu⟩ := (ZMod.exists_units_smul_eq_iff_ne_zero hcard (h₀ i)).mpr (h₁ i)
    exact ⟨u, hu.symm⟩
  choose u hu using hex
  simp only [idealSphinxHopDist]
  congr 1
  funext π
  let e : (Fin n → SphinxHopKey q L MacKey Slot Tag Payload) ≃
      (Fin n → SphinxHopKey q L MacKey Slot Tag Payload) :=
    Equiv.piCongrRight fun i => rekeyHopEquiv (u (π i)) (pkts₀ (π i)) (pkts₁ (π i))
  relabel_uniform e with keys
  funext i
  exact (peelHop_rekeyHopEquiv hL (hu (π i)) (keys i)).symm

/-- Idealized uniform-key Sphinx hop unlinkability step (`Game.advantage = 0`, not the
computational DDH/PRF endpoint of [DanezisGoldberg2009]): under fresh independent uniform per-hop
keys in a prime-order group, any two nonzero-header packet batches have distinguishing advantage
`0` (holding per packet even without the shuffle `π`). -/
theorem idealSphinx_onionUnlinkability_advantage_zero [Fact q.Prime] [Fintype G] (hL : 0 < L)
    [Fintype MacKey] [Nonempty MacKey] [Fintype Slot] [Nonempty Slot]
    [Fintype Tag] [Nonempty Tag] [Fintype Payload] [Nonempty Payload]
    (hcard : Fintype.card G = q)
    {pkts₀ pkts₁ : Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L}
    (h₀ : ∀ i, (pkts₀ i).header.groupElem ≠ 0)
    (h₁ : ∀ i, (pkts₁ i).header.groupElem ≠ 0)
    (D : (Fin n → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) → Game) :
    Game.advantage
      (onionUnlinkabilityGame (idealSphinxHopDist q (MacKey := MacKey) hL) pkts₀ pkts₁ D false)
      (onionUnlinkabilityGame (idealSphinxHopDist q (MacKey := MacKey) hL) pkts₀ pkts₁ D true) =
      0 := by
  simp only [onionUnlinkabilityGame, Bool.false_eq_true, ↓reduceIte]
  rw [idealSphinxHopDist_eq hL hcard h₀ h₁, Game.advantage_self]

/-- Idealized uniform-key `Game.IndistinguishableWithin` Sphinx unlinkability step (`ε = 0`, not
the computational endpoint of [DanezisGoldberg2009]) over any security-parameter-indexed family of
prime-order groups and nonzero-header packet batches. -/
theorem idealSphinx_onionUnlinkability_indistinguishableWithin (qF LF nF : ℕ → ℕ)
    (GF MacKeyF SlotF TagF PayloadF : ℕ → Type*)
    [∀ m, Fact (qF m).Prime] [∀ m, Fintype (GF m)]
    [∀ m, AddCommGroup (GF m)] [∀ m, Module (ZMod (qF m)) (GF m)]
    [∀ m, Fintype (MacKeyF m)] [∀ m, Nonempty (MacKeyF m)]
    [∀ m, AddCommGroup (SlotF m)] [∀ m, Fintype (SlotF m)] [∀ m, Nonempty (SlotF m)]
    [∀ m, AddCommGroup (TagF m)] [∀ m, Fintype (TagF m)] [∀ m, Nonempty (TagF m)]
    [∀ m, AddCommGroup (PayloadF m)] [∀ m, Fintype (PayloadF m)] [∀ m, Nonempty (PayloadF m)]
    (hLF : ∀ m, 0 < LF m)
    (hcard : ∀ m, Fintype.card (GF m) = qF m)
    (pkts₀ pkts₁ : ∀ m, Fin (nF m) →
      SphinxPacket (GF m) (SphinxSlot (SlotF m) (TagF m)) (TagF m) (PayloadF m) (LF m))
    (h₀ : ∀ m i, (pkts₀ m i).header.groupElem ≠ 0)
    (h₁ : ∀ m i, (pkts₁ m i).header.groupElem ≠ 0)
    {Adversary Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (D : Adversary → ∀ m,
      (Fin (nF m) →
        SphinxPacket (GF m) (SphinxSlot (SlotF m) (TagF m)) (TagF m) (PayloadF m) (LF m)) → Game) :
    Game.IndistinguishableWithin
      (fun A m => onionUnlinkabilityGame (idealSphinxHopDist (qF m) (MacKey := MacKeyF m) (hLF m))
        (pkts₀ m) (pkts₁ m) (D A m) false)
      (fun A m => onionUnlinkabilityGame (idealSphinxHopDist (qF m) (MacKey := MacKeyF m) (hLF m))
        (pkts₀ m) (pkts₁ m) (D A m) true)
      Within (fun _ _ => 0) := by
  intro m _ A _
  rw [idealSphinx_onionUnlinkability_advantage_zero (hLF m) (hcard m) (h₀ m) (h₁ m) (D A m)]

end SphinxUnlinkability

/-! ### Boundary attack witness and inline `ZMod 5` non-vacuity checks -/

section Witnesses

/-- Boundary attack witness for an identity onion hop (`PMF.pure`, `Game.advantage = 1`): omitting
blinding, masking, and permutation allows distinguishing two swapped packet batches with distinct
header group elements `α₀ ≠ α₁` with exact advantage `1`. -/
theorem brokenOnion_unlinkability_advantage_one {L : ℕ} {G Slot Tag Payload : Type*}
    [DecidableEq G] {α₀ α₁ : G} (hne : α₀ ≠ α₁)
    (r : Fin L → SphinxSlot Slot Tag) (t : Tag) (m : Payload) :
    let p₀ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L := ⟨⟨α₀, r, t⟩, m⟩
    let p₁ : SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L := ⟨⟨α₁, r, t⟩, m⟩
    let D : (Fin 2 → SphinxPacket G (SphinxSlot Slot Tag) Tag Payload L) → Game :=
      fun out => PMF.pure (decide ((out 0).header.groupElem = α₀))
    Game.advantage
      (onionUnlinkabilityGame PMF.pure ![p₀, p₁] ![p₁, p₀] D false)
      (onionUnlinkabilityGame PMF.pure ![p₀, p₁] ![p₁, p₀] D true) = 1 := by
  intro p₀ p₁ D
  have hL : onionUnlinkabilityGame PMF.pure ![p₀, p₁] ![p₁, p₀] D false = PMF.pure true := by
    simp [onionUnlinkabilityGame, D, p₀]
  have hR : onionUnlinkabilityGame PMF.pure ![p₀, p₁] ![p₁, p₀] D true = PMF.pure false := by
    simp [onionUnlinkabilityGame, D, p₁, hne.symm]
  rw [hL, hR]
  exact Game.advantage_pure_of_ne Bool.false_ne_true.symm

-- Concrete `ZMod 5` non-vacuity check for `idealSphinx_onionUnlinkability_advantage_zero`:
-- distinct nonzero headers `(1, 2)` vs `(2, 1)` achieve `Game.advantage = 0 < 1`.
private example
    (D : (Fin 2 → SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5)) (ZMod 5) (ZMod 5) 3) →
      Game) :
    let p₀ : SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5)) (ZMod 5) (ZMod 5) 3 :=
      ⟨⟨1, fun _ => 0, 0⟩, 0⟩
    let p₁ : SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5)) (ZMod 5) (ZMod 5) 3 :=
      ⟨⟨2, fun _ => ⟨1, 1⟩, 1⟩, 1⟩
    Game.advantage
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (MacKey := Unit) (by decide))
        ![p₀, p₁] ![p₁, p₀] D false)
      (onionUnlinkabilityGame (idealSphinxHopDist 5 (MacKey := Unit) (by decide))
        ![p₀, p₁] ![p₁, p₀] D true) < 1 := by
  intro p₀ p₁
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h₀ : ∀ i : Fin 2, ((![p₀, p₁] : Fin 2 → _) i).header.groupElem ≠ 0 := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
  have h₁ : ∀ i : Fin 2, ((![p₁, p₀] : Fin 2 → _) i).header.groupElem ≠ 0 := by
    intro i
    fin_cases i
    · exact h2
    · exact h1
  rw [idealSphinx_onionUnlinkability_advantage_zero (by decide) (ZMod.card 5) h₀ h₁ D]
  exact zero_lt_one

-- Concrete 2-hop `ZMod 5` check exercising multi-hop `verifyHopMac` acceptance and rejection under
-- both group-element and routing-slot tampering on a simple additive header tag.
private example :
    let hL : 0 < 2 := by decide
    let macFn : Unit → ZMod 5 → (Fin 2 → SphinxSlot (ZMod 5) (ZMod 5)) → ZMod 5 :=
      fun _ α r => α + (r 0).node + (r 1).node
    let k₀ : SphinxHopKey 5 2 Unit (ZMod 5) (ZMod 5) (ZMod 5) :=
      ⟨1, fun _ => ⟨1, 2⟩, ⟨3, 4⟩, (), 2⟩
    let k₁ : SphinxHopKey 5 2 Unit (ZMod 5) (ZMod 5) (ZMod 5) :=
      ⟨1, fun _ => ⟨2, 1⟩, ⟨4, 3⟩, (), 3⟩
    let route : SphinxRoute (ZMod 5) (SphinxHopKey 5 2 Unit (ZMod 5) (ZMod 5) (ZMod 5)) 2 :=
      ⟨![2, 4], ![k₀, k₁]⟩
    let pkt : SphinxPacket (ZMod 5) (SphinxSlot (ZMod 5) (ZMod 5)) (ZMod 5) (ZMod 5) 2 :=
      ⟨⟨1, fun _ => 0, 1⟩, 4⟩
    let wrapped := wrapOnion macFn route pkt
    let tamperedRoute : Fin 2 → SphinxSlot (ZMod 5) (ZMod 5) :=
      Function.update wrapped.header.routingInfo 0
        ⟨(wrapped.header.routingInfo 0).node + 1, (wrapped.header.routingInfo 0).nextMac⟩
    (∀ i : Fin 2, peelRouteVerifyMacs hL macFn route wrapped i = true) ∧
      verifyHopMac macFn k₀
        ⟨⟨wrapped.header.groupElem + 1, wrapped.header.routingInfo, wrapped.header.mac⟩,
          wrapped.payload⟩ = false ∧
      verifyHopMac macFn k₀
        ⟨⟨wrapped.header.groupElem, tamperedRoute, wrapped.header.mac⟩,
          wrapped.payload⟩ = false := by
  intro hL macFn k₀ k₁ route pkt wrapped tamperedRoute
  have hMac : wrapped.header.mac = macFn k₀.macKey wrapped.header.groupElem
      wrapped.header.routingInfo := rfl
  have hShiftNe (x : ZMod 5) : x ≠ x + 1 := by
    intro hEq
    have h01 : (0 : ZMod 5) = 1 := by
      have hsub := congrArg (· - x) hEq
      simpa only [sub_self, add_sub_cancel_left] using hsub
    exact absurd h01 (by decide)
  refine ⟨fun i => peelRoute_wrapOnion_verifyMacs hL macFn (le_refl 2) route pkt i, ?_, ?_⟩
  · rw [verifyHopMac, hMac, decide_eq_false_iff_not]
    dsimp only [macFn]
    have hEq' : wrapped.header.groupElem + 1 + (wrapped.header.routingInfo 0).node +
        (wrapped.header.routingInfo 1).node =
        wrapped.header.groupElem + (wrapped.header.routingInfo 0).node +
          (wrapped.header.routingInfo 1).node + 1 := by ring
    rw [hEq']
    exact hShiftNe _
  · rw [verifyHopMac, hMac, decide_eq_false_iff_not]
    dsimp only [macFn, tamperedRoute]
    have h0 : (Function.update wrapped.header.routingInfo 0
        ⟨(wrapped.header.routingInfo 0).node + 1, (wrapped.header.routingInfo 0).nextMac⟩ 0).node =
        (wrapped.header.routingInfo 0).node + 1 := by simp only [Function.update_self]
    have h1 : (Function.update wrapped.header.routingInfo 0
        ⟨(wrapped.header.routingInfo 0).node + 1, (wrapped.header.routingInfo 0).nextMac⟩ 1).node =
        (wrapped.header.routingInfo 1).node := by
      simp only [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    rw [h0, h1]
    have hEq' : wrapped.header.groupElem + ((wrapped.header.routingInfo 0).node + 1) +
        (wrapped.header.routingInfo 1).node =
        wrapped.header.groupElem + (wrapped.header.routingInfo 0).node +
          (wrapped.header.routingInfo 1).node + 1 := by ring
    rw [hEq']
    exact hShiftNe _

end Witnesses

end Cslib.Crypto.Protocols.Voting.SphinxOnion
