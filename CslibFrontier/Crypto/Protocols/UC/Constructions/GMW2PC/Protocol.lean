/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
public import CslibFrontier.Crypto.Protocols.UC.SFE

/-!
# Two-Party GMW Hybrid Protocol for Boolean Circuits in the `fot`-Hybrid Model

This module defines the two-party XOR-additive secret-shared Boolean circuit evaluation protocol
(`gmwHybrid`) in the multi-session 1-out-of-2 bit-OT (`fot Bool`) hybrid model over arbitrary
De Morgan Boolean circuits `C_circ : Circuit Boolean.signature (2 * n) (2 * k)`, together with its
composition `gmwFotProtocol` under `UC.composeMulti`.

## Literature, deviations, and relation to `MPC` modules

* **Circuit evaluation structure:** follows the textbook presentation of Goldreich–Micali–Wigderson
  circuit evaluation in [Goldreich2004] (§7.3.4, Construction 7.3.9, Proposition 7.3.10,
  Theorem 7.3.11, pp. 645–649; §7.5.2.3, Construction 7.5.10, p. 706; §7.5.2.4, Theorem 7.5.12,
  p. 707; locator not verified), using the locators recorded in
  `CslibFrontier/Crypto/Protocols/MPC/CircuitEval.lean` and
  `CslibFrontier/Crypto/Protocols/MPC/PolyTime.lean` and citing the textbook presentation rather
  than the 1987 proceedings directly. This module proves only the local wire-sharing algebraic
  identities (`xor_inputShare`, `xor_mulShare_and`, `xor_mulShare_or`); it proves no correctness or
  security theorem about a full protocol run (Proposition 7.3.10 and Theorems 7.3.11 and 7.5.12 are
  cited for orientation and are not formalized here).
* **Disclosed deviations from [Goldreich2004]:**
  1. **De Morgan circuit basis:** as recorded in
     `CslibFrontier/Crypto/Protocols/MPC/CircuitEval.lean`, circuits use the De Morgan basis
     `{.const, .not, .and, .or}` (`Boolean.signature`) rather than `{XOR, AND}`, handling `.or` via
     `a ∨ b = a ⊕ b ⊕ (a ∧ b)` over GF(2).
  2. **2-OT multiplication gadget and role assignment:** Construction 7.3.7 of [Goldreich2004]
     (§7.3.3, pp. 643–644; locator not verified) evaluates each two-party AND gate using one
     1-out-of-4 OT, formalized in `CslibFrontier/Crypto/Protocols/MPC/SharedMul.lean`
     (`twoPartyMulProtocol`). To run directly
     against `UC.fot Bool`, each `.and` and `.or` gate here uses **two** 1-out-of-2 bit-OT calls on
     the cross terms `a₀ ∧ b₁` and `a₁ ∧ b₀`, following [BonehShoup2023] (v0.6, Exercises 23.4–23.5,
     pp. 1093–1094). The `.and` branch of `mulShare0` / `mulShare1` is the `q = 2` case of
     `MPC.shareMulFromOTOut` in `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication.lean`, while
     the `.or` branch adds the linear `a ⊕ b` terms (`a ∨ b = a ⊕ b ⊕ (a ∧ b)`). Unlike
     `MPC.shareMulFromOTProtocol`, whose two transfers have opposite roles `(0, 1)` and `(1, 0)`,
     party `0` is the sender in both transfers here because `UC.fot` fixes party `0` as the sender;
     so the statements about `MPC.shareMulFromOTProtocol` do not apply literally.
* **Coexistence with standalone `MPC` developments:**
  `CslibFrontier/Crypto/Protocols/MPC/CircuitEval.lean` (`gmwCircuitProtocol`,
  `perfectSemiHonestPrivate_gmwCircuit`) evaluates `m`-party De Morgan circuits over `Bool` in the
  standalone fixed-schedule model of `MPC`, with `sharedMulSpec m` as its hybrid resource;
  `CslibFrontier/Crypto/Protocols/MPC/SharedMul.lean` (`twoPartyMulProtocol`) obtains two-party
  `Bool` multiplication from one 1-out-of-4 OT (`ot14Spec`); and
  `CslibFrontier/Crypto/Protocols/MPC/OTMultiplication.lean` (`shareMulFromOTProtocol`) obtains it
  over `ZMod q` from two batched 1-out-of-2 OTs (`batchOTSpec`). This development is not an
  instance of those: the protocol here is a pull-based UC machine whose steps are scheduled by the
  adversary, with explicit abort and corruption-dependent ports, and its hybrid resource is
  `UC.fot Bool` (`CslibFrontier/Crypto/Protocols/UC/SFE.lean`,
  `CslibFrontier/Crypto/Protocols/UC/ObliviousTransfer.lean`,
  `CslibFrontier/Crypto/Protocols/UC/MultiSession.lean`, following [Canetti2020] §4 and §6.1,
  Theorem 22, JACM p. 28:58 / ePrint p. 61, and the explicit-abort convention tracked under issue
  #1212; see also [BonehShoup2023] §23.5.3 pp. 1043–1044 and §23.5.7 p. 1056).

## Protocol overview

Both parties maintain XOR-additive wire shares `(a₀, a₁)` with `a₀ ⊕ a₁ = a`:

1. **Input sharing (`GMWNetQ.shareInput i`):** once party `i` submits `x_i : BitString n`, a
   uniform mask `m_i : BitString n` is sampled; party `i` keeps `x_i ⊕ m_i` and sends `m_i` to the
   peer.
2. **Local gates (`GMWNetQ.evalLocalGate`):** `.const b` assigns shares `(b, false)`; `.not` on wire
   `w` flips party `0`'s share `(!a₀, a₁)`.
3. **Nonlinear gates (`GMWNetQ.prepMulGate`, `GMWNetQ.finishMulGate`):** for each `.and` / `.or`
   gate `g` on wires `(w₀, w₁)` with shares `(a₀, b₀)` and `(a₁, b₁)`, party `0` samples uniform
   mask bits `(r, sc)` and acts as OT sender on `slot g false` with `⟨r, r ⊕ a₀⟩` and on
   `slot g true` with `⟨sc, sc ⊕ b₀⟩`, while party `1` acts as OT receiver with choices `b₁` and
   `a₁`. From the received bits `(t₀, t₁)`, party `0` sets `c₀ = (a₀ ∧ b₀) ⊕ r ⊕ sc` (plus `⊕ a₀
   ⊕ b₀` for `.or`) and party `1` sets `c₁ = (a₁ ∧ b₁) ⊕ t₀ ⊕ t₁` (plus `⊕ a₁ ⊕ b₁` for `.or`).
4. **Output delivery (`GMWNetQ.deliverOutput i`):** after all `C_circ.size` gates complete,
   party `i` reconstructs each output bit `j` as `wireShare0 ⊕ wireShare1`.
5. **View inspection (`GMWNetQ.readView i`):** returns `some (s.extractView C_circ i)` when
   `i ∈ C` and `none` otherwise.

## Scope of `gmwFotProtocol`

`gmwFotProtocol C_circ := composeMulti (gmwHybrid C_circ) (fot Bool).toProtocol` composes
`gmwHybrid` with `fot Bool` under `UC.composeMulti`. Note three concrete model limits:

1. **Only the `fot` subroutine ports are actively adversarial:** a corrupted party's input-sharing
   mask, local gate code, and output-share exchange remain honest inside the monolithic `gmwHybrid`
   machine. This still gives a valid negative result in `ActiveSeparation.lean`, since an adversary
   restricted to corrupting the `fot` inputs already achieves distinguishing advantage `1`.
2. **Degeneracy at `1 ∈ C`:** `handleFinishMulGate` polls `queryOT _ 1 .query` on party `1`'s port.
   When `1 ∈ C`, `sessionRouter C` drops honest-side calls for party `1` and returns `none`, so no
   `.and`/`.or` gate can ever complete.
3. **View misreporting under active deviation:** at `C = {0}`, `s.gateOTSent` records the honest
   tables computed by `handlePrepMulGate`, even though `sessionRouter {0}` drops party `0`'s
   `queryOT _ 0 .send` calls in favor of adversary-injected `MultiNetQ.sub` sender messages.

## Main definitions

* `Cslib.Crypto.Protocols.UC.GMW2PC.slot`: Boolean-indexed `fot` session addressing (`2` sessions
  per circuit gate).
* `Cslib.Crypto.Protocols.UC.GMW2PC.BinaryGate`, `mulShare0`, `mulShare1`: nonlinear gate tag
  (`.and` / `.or`) and local GF(2) multiplication share formulas.
* `Cslib.Crypto.Protocols.UC.GMW2PC.GMWControl`, `GMWState`, `GMWPartyView`, `Party0View`,
  `Party1View`: protocol control state, full hybrid state, and per-party passive views.
* `Cslib.Crypto.Protocols.UC.GMW2PC.stepLocalGate`, `stepPrepMulGate`, `stepFinishMulGate`,
  `gmwHybrid`, `gmwFotProtocol`: pure gate transitions, multi-session `fot`-hybrid protocol, and
  `UC.composeMulti` composition.

## Main results

* `Cslib.Crypto.Protocols.UC.GMW2PC.xor_inputShare`: exact additive reconstruction of both parties'
  input-wire shares.
* `Cslib.Crypto.Protocols.UC.GMW2PC.xor_mulShare_and`, `xor_mulShare_or`: exact algebraic
  correctness of the 2-OT GF(2) multiplication gadget for `.and` and `.or` gates.
-/

public meta section

/-- Domain `simp` set for `GMWControl.inputsShared` and `GMWState` / `GMWPassiveSimState`
wire-share and view projections in `Cslib.Crypto.Protocols.UC.GMW2PC`. -/
register_simp_attr gmw_simps

end

namespace Cslib.Crypto.Protocols.UC.GMW2PC

open Cslib Cslib.Circuits Cslib.Probability
open Cslib.Crypto.Protocols.UC

public section

/-! ### OT session slot indexing (`2` bit-OT sessions per circuit gate) -/

/-- `fot` session index for gate `g` and cross-term selector `b`:
`b = false` evaluates `a₀ ∧ b₁` (`2 * g`) and `b = true` evaluates `a₁ ∧ b₀` (`2 * g + 1`). -/
@[expose] def slot {gCount : ℕ} (g : Fin gCount) (b : Bool) : Fin (2 * gCount) :=
  ⟨2 * g.val + b.toNat, by cases b <;> dsimp [Bool.toNat] <;> omega⟩

/-- Numeric value of `slot g b` as `2 * g.val + b.toNat`. -/
@[scoped grind =]
theorem slot_val {gCount : ℕ} (g : Fin gCount) (b : Bool) :
    (slot g b).val = 2 * g.val + b.toNat := rfl

/-- Injectivity of `slot g b` into `(g, b)`. -/
@[simp, scoped grind =]
theorem slot_eq_iff {gCount : ℕ} (g₁ g₂ : Fin gCount) (b₁ b₂ : Bool) :
    slot g₁ b₁ = slot g₂ b₂ ↔ g₁ = g₂ ∧ b₁ = b₂ :=
  ⟨fun h => by cases b₁ <;> cases b₂ <;> grind [Fin.ext_iff], fun ⟨h₁, h₂⟩ => h₁ ▸ h₂ ▸ rfl⟩

/-! ### Pair records and 2-OT GF(2) multiplication share formulas -/

/-- A pair of Boolean values (used for gate mask coins, OT choice bits, and OT output bits). -/
structure BitPair : Type where
  /-- First Boolean component (`slot g false`). -/
  fstBit : Bool
  /-- Second Boolean component (`slot g true`). -/
  sndBit : Bool
  deriving DecidableEq, Repr

/-- A pair of `fot Bool` sender tables submitted by party `0` for one nonlinear gate. -/
structure OTPair : Type where
  /-- Sender message pair for `slot g false` (`⟨r, r ⊕ a₀⟩`). -/
  first : OTMessages Bool
  /-- Sender message pair for `slot g true` (`⟨sc, sc ⊕ b₀⟩`). -/
  second : OTMessages Bool
  deriving DecidableEq, Repr

/-- Nonlinear (binary) gate kind handled by the 2-OT multiplication gadget: `.and` or `.or`.
Constants and `.not` gates use the local share rules in `stepLocalGate` instead. -/
inductive BinaryGate : Type
  | and
  | or
  deriving DecidableEq, Repr

/-- Party `0`'s local output share for a nonlinear gate (`BinaryGate.and` or `BinaryGate.or`) given
its input wire shares `(a₀, b₀)` and mask bits `(r, sc)`. The `.and` branch is the `q = 2` case of
`MPC.shareMulFromOTOut` (with party `0` acting as OT sender in both transfers), while `.or` adds
the linear term `a₀ ⊕ b₀` (`a ∨ b = a ⊕ b ⊕ (a ∧ b)`). -/
@[expose] def mulShare0 (op : BinaryGate) (a₀ b₀ r sc : Bool) : Bool :=
  match op with
  | .and => xor (xor (a₀ && b₀) r) sc
  | .or => xor (xor (xor (xor a₀ b₀) (a₀ && b₀)) r) sc

/-- Party `1`'s local output share for a nonlinear gate (`BinaryGate.and` or `BinaryGate.or`) given
its input wire shares `(a₁, b₁)` and received OT bits `(t₀, t₁)`. The `.and` branch is the `q = 2`
case of `MPC.shareMulFromOTOut` (with party `1` acting as OT receiver in both transfers), while
`.or` adds the linear term `a₁ ⊕ b₁` (`a ∨ b = a ⊕ b ⊕ (a ∧ b)`). -/
@[expose] def mulShare1 (op : BinaryGate) (a₁ b₁ t₀ t₁ : Bool) : Bool :=
  match op with
  | .and => xor (xor (a₁ && b₁) t₀) t₁
  | .or => xor (xor (xor (xor a₁ b₁) (a₁ && b₁)) t₀) t₁

/-- Algebraic correctness of the 2-OT GF(2) multiplication gadget for `.and` gates. -/
theorem xor_mulShare_and (a₀ b₀ a₁ b₁ r sc : Bool) :
    xor (mulShare0 .and a₀ b₀ r sc)
      (mulShare1 .and a₁ b₁ (xor r (a₀ && b₁)) (xor sc (a₁ && b₀))) =
      ((xor a₀ a₁) && (xor b₀ b₁)) := by
  cases a₀ <;> cases b₀ <;> cases a₁ <;> cases b₁ <;> cases r <;> cases sc <;> rfl

/-- Algebraic correctness of the 2-OT GF(2) multiplication gadget for `.or` gates
(`a ∨ b = a ⊕ b ⊕ (a ∧ b)` over GF(2)). -/
theorem xor_mulShare_or (a₀ b₀ a₁ b₁ r sc : Bool) :
    xor (mulShare0 .or a₀ b₀ r sc)
      (mulShare1 .or a₁ b₁ (xor r (a₀ && b₁)) (xor sc (a₁ && b₀))) =
      ((xor a₀ a₁) || (xor b₀ b₁)) := by
  cases a₀ <;> cases b₀ <;> cases a₁ <;> cases b₁ <;> cases r <;> cases sc <;> rfl

/-! ### Wire-share helpers -/

/-- Party `0`'s additive share of an input wire `idx : Fin (2 * n)` from party `0`'s own input
`x₀` and both input-sharing masks `(m₀, m₁)`:
for party `0`'s own bit `j`, `(x₀ j) ⊕ (m₀ j)`; for party `1`'s bit `j`, `m₁ j`. -/
@[expose] def inputShare0 {n : ℕ} (x₀ m₀ m₁ : Option (BitString n)) (idx : Fin (2 * n)) : Bool :=
  let p := finProdFinEquiv.symm idx
  if p.1 = 0 then
    xor ((x₀.map fun x => x p.2).getD false) ((m₀.map fun m => m p.2).getD false)
  else
    (m₁.map fun m => m p.2).getD false

/-- Party `1`'s additive share of an input wire `idx : Fin (2 * n)` from party `1`'s own input
`x₁` and both input-sharing masks `(m₀, m₁)`:
for party `0`'s bit `j`, `m₀ j`; for party `1`'s bit `j`, `(x₁ j) ⊕ (m₁ j)`. -/
@[expose] def inputShare1 {n : ℕ} (x₁ m₀ m₁ : Option (BitString n)) (idx : Fin (2 * n)) : Bool :=
  let p := finProdFinEquiv.symm idx
  if p.1 = 0 then
    (m₀.map fun m => m p.2).getD false
  else
    xor ((x₁.map fun x => x p.2).getD false) ((m₁.map fun m => m p.2).getD false)

/-- Party `0`'s input-wire share on party `0`'s bit `j`. -/
@[simp↓, scoped grind =]
theorem inputShare0_pair0 {n : ℕ} (x₀ m₀ m₁ : Option (BitString n)) (j : Fin n) :
    inputShare0 x₀ m₀ m₁ (finProdFinEquiv (0, j)) =
      xor ((x₀.map fun x => x j).getD false) ((m₀.map fun m => m j).getD false) := by
  simp [inputShare0]

/-- Party `0`'s input-wire share on party `1`'s bit `j`. -/
@[simp↓, scoped grind =]
theorem inputShare0_pair1 {n : ℕ} (x₀ m₀ m₁ : Option (BitString n)) (j : Fin n) :
    inputShare0 x₀ m₀ m₁ (finProdFinEquiv (1, j)) =
      (m₁.map fun m => m j).getD false := by
  simp [inputShare0]

/-- Party `1`'s input-wire share on party `0`'s bit `j`. -/
@[simp↓, scoped grind =]
theorem inputShare1_pair0 {n : ℕ} (x₁ m₀ m₁ : Option (BitString n)) (j : Fin n) :
    inputShare1 x₁ m₀ m₁ (finProdFinEquiv (0, j)) =
      (m₀.map fun m => m j).getD false := by
  simp [inputShare1]

/-- Party `1`'s input-wire share on party `1`'s bit `j`. -/
@[simp↓, scoped grind =]
theorem inputShare1_pair1 {n : ℕ} (x₁ m₀ m₁ : Option (BitString n)) (j : Fin n) :
    inputShare1 x₁ m₀ m₁ (finProdFinEquiv (1, j)) =
      xor ((x₁.map fun x => x j).getD false) ((m₁.map fun m => m j).getD false) := by
  simp [inputShare1]

/-- Reconstructing party `0` and party `1`'s input-wire shares via `xor` recovers the combined
input `BitString.blocksEquiv.symm x` on every wire index `idx`. -/
theorem xor_inputShare {n : ℕ} (x : Fin 2 → BitString n) (m₀ m₁ : BitString n)
    (idx : Fin (2 * n)) :
    xor (inputShare0 (some (x 0)) (some m₀) (some m₁) idx)
      (inputShare1 (some (x 1)) (some m₀) (some m₁) idx) =
      BitString.blocksEquiv.symm x idx := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
  fin_cases i <;> simp [BitString.blocksEquiv_symm_apply, Bool.xor_comm]

/-- Evaluate a party's share of any circuit wire `w : Wire (2 * n) gCount`. -/
@[expose] def wireShare {n gCount : ℕ} (inS : Fin (2 * n) → Bool)
    (gateS : Fin gCount → Option Bool) : Wire (2 * n) gCount → Bool
  | .input idx => inS idx
  | .gate g => (gateS g).getD false

/-! ### Control state, protocol state, and per-party views -/

/-- Control-plane state of `GMWState`: masks, gate cursor, delivery and abort flags. -/
structure GMWControl (n : ℕ) : Type where
  /-- Input-sharing masks sampled in `shareInput i`. -/
  inMask : Fin 2 → Option (BitString n) := fun _ => none
  /-- Number of gates completed so far (`0 ≤ gateDone ≤ C_circ.size`). -/
  gateDone : ℕ := 0
  /-- Whether `prepMulGate` has submitted OT inputs for gate `gateDone` and awaits finish. -/
  curPrep : Bool := false
  /-- Per-party output delivery flags. -/
  delivered : Fin 2 → Bool := fun _ => false
  /-- Global abort flag. -/
  aborted : Bool := false

/-- Both parties' input-sharing masks have been sampled. -/
@[expose] def GMWControl.inputsShared {n : ℕ} (c : GMWControl n) : Bool :=
  (c.inMask 0).isSome && (c.inMask 1).isSome

/-- Guard for evaluating a local gate or preparing the next nonlinear gate. -/
@[expose] def GMWControl.canStepGate {n : ℕ} (c : GMWControl n) : Bool :=
  !c.aborted && c.inputsShared && !c.curPrep

/-- Guard for finishing an in-progress nonlinear gate. -/
@[expose] def GMWControl.canFinishMul {n : ℕ} (c : GMWControl n) : Bool :=
  !c.aborted && c.inputsShared && c.curPrep

/-- Guard for delivering output to a party after all `gCount` gates have finished. -/
@[expose] def GMWControl.canDeliver {n : ℕ} (c : GMWControl n) (gCount : ℕ) : Bool :=
  !c.aborted && c.inputsShared && decide (c.gateDone = gCount)

/-- `c.inputsShared = true` iff both parties' input masks are present. -/
@[scoped grind =]
theorem inputsShared_eq_true {n : ℕ} (c : GMWControl n) :
    c.inputsShared = true ↔ (c.inMask 0).isSome = true ∧ (c.inMask 1).isSome = true := by
  simp [GMWControl.inputsShared]

/-- `c.canStepGate = true` iff not aborted, inputs are shared, and `curPrep = false`. -/
@[scoped grind =]
theorem canStepGate_eq_true {n : ℕ} (c : GMWControl n) :
    c.canStepGate = true ↔ c.aborted = false ∧ c.inputsShared = true ∧ c.curPrep = false := by
  simp [GMWControl.canStepGate, and_assoc]

/-- `c.canFinishMul = true` iff not aborted, inputs are shared, and `curPrep = true`. -/
@[scoped grind =]
theorem canFinishMul_eq_true {n : ℕ} (c : GMWControl n) :
    c.canFinishMul = true ↔ c.aborted = false ∧ c.inputsShared = true ∧ c.curPrep = true := by
  simp [GMWControl.canFinishMul, and_assoc]

/-- `c.canDeliver gCount = true` iff not aborted, inputs are shared, and `gateDone = gCount`. -/
@[scoped grind =]
theorem canDeliver_eq_true {n : ℕ} (c : GMWControl n) (gCount : ℕ) :
    c.canDeliver gCount = true ↔
      c.aborted = false ∧ c.inputsShared = true ∧ c.gateDone = gCount := by
  simp [GMWControl.canDeliver, and_assoc]

/-- Internal state of the two-party GMW multi-session `fot`-hybrid protocol. -/
structure GMWState (n gCount : ℕ) : Type where
  /-- Shared control plane (masks, gate cursor, delivery and abort flags). -/
  ctrl : GMWControl n := {}
  /-- Write-once private inputs submitted by each party. -/
  inputs : Fin 2 → Option (BitString n) := fun _ => none
  /-- Party `0`'s additive share of each completed gate output wire. -/
  gateShare0 : Fin gCount → Option Bool := fun _ => none
  /-- Party `1`'s additive share of each completed gate output wire. -/
  gateShare1 : Fin gCount → Option Bool := fun _ => none
  /-- Party `0`'s random mask bits `(r, sc)` sampled for each nonlinear gate. -/
  gateMasks : Fin gCount → Option BitPair := fun _ => none
  /-- Party `0`'s OT sender message tables prepared for each nonlinear gate. -/
  gateOTSent : Fin gCount → Option OTPair := fun _ => none
  /-- Party `1`'s OT receiver choice bits `(b₁, a₁)` submitted for each nonlinear gate. -/
  gateOTChoices : Fin gCount → Option BitPair := fun _ => none
  /-- Party `1`'s OT receiver outputs `(t₀, t₁)` received for each nonlinear gate. -/
  gateOTOut : Fin gCount → Option BitPair := fun _ => none

/-- Party `0`'s additive share of wire `w` in state `s`. -/
@[expose] def GMWState.wireShare0 {n gCount : ℕ} (s : GMWState n gCount) :
    Wire (2 * n) gCount → Bool :=
  wireShare (inputShare0 (s.inputs 0) (s.ctrl.inMask 0) (s.ctrl.inMask 1)) s.gateShare0

/-- Party `1`'s additive share of wire `w` in state `s`. -/
@[expose] def GMWState.wireShare1 {n gCount : ℕ} (s : GMWState n gCount) :
    Wire (2 * n) gCount → Bool :=
  wireShare (inputShare1 (s.inputs 1) (s.ctrl.inMask 0) (s.ctrl.inMask 1)) s.gateShare1

/-- Party `0`'s wire share on an input wire. -/
@[simp, scoped grind =]
theorem wireShare0_input {n gCount : ℕ} (s : GMWState n gCount) (idx : Fin (2 * n)) :
    s.wireShare0 (.input idx) =
      inputShare0 (s.inputs 0) (s.ctrl.inMask 0) (s.ctrl.inMask 1) idx := rfl

/-- Party `0`'s wire share on a gate wire. -/
@[simp, scoped grind =]
theorem wireShare0_gate {n gCount : ℕ} (s : GMWState n gCount) (g : Fin gCount) :
    s.wireShare0 (.gate g) = (s.gateShare0 g).getD false := rfl

/-- Party `1`'s wire share on an input wire. -/
@[simp, scoped grind =]
theorem wireShare1_input {n gCount : ℕ} (s : GMWState n gCount) (idx : Fin (2 * n)) :
    s.wireShare1 (.input idx) =
      inputShare1 (s.inputs 1) (s.ctrl.inMask 0) (s.ctrl.inMask 1) idx := rfl

/-- Party `1`'s wire share on a gate wire. -/
@[simp, scoped grind =]
theorem wireShare1_gate {n gCount : ℕ} (s : GMWState n gCount) (g : Fin gCount) :
    s.wireShare1 (.gate g) = (s.gateShare1 g).getD false := rfl

/-- Reconstruct party `i`'s `k`-bit circuit output by XORing both parties' shares of each of
party `i`'s output wires. -/
@[expose] def GMWState.reconstructOutput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size) (i : Fin 2) : BitString k :=
  fun j =>
    let w := C_circ.outputs (finProdFinEquiv (i, j))
    xor (s.wireShare0 w) (s.wireShare1 w)

/-- Output returned to party `i` on `SFEInput.query`, matching `SFEState.partyOutput`:
delivery takes precedence over later aborts. -/
@[expose] def GMWState.partyOutput {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size) (i : Fin 2) : Option (SFEOutput (BitString k)) :=
  if s.ctrl.delivered i then
    some (.output (s.reconstructOutput C_circ i))
  else if s.ctrl.aborted then
    some .aborted
  else
    none

/-- Once party `i`'s output is delivered, `partyOutput` returns its reconstructed output. -/
theorem partyOutput_of_delivered {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size) {i : Fin 2} (h : s.ctrl.delivered i = true) :
    s.partyOutput C_circ i = some (.output (s.reconstructOutput C_circ i)) := by
  simp [GMWState.partyOutput, h]

/-- Before party `i`'s output is delivered, `partyOutput` returns `some .aborted` iff aborted. -/
theorem partyOutput_of_not_delivered {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size) {i : Fin 2} (h : s.ctrl.delivered i = false) :
    s.partyOutput C_circ i = if s.ctrl.aborted then some .aborted else none := by
  simp [GMWState.partyOutput, h]

/-- Complete passive view of party `0` (OT sender): own input, own mask, peer's input share,
all per-gate mask coins, gate wire shares, prepared OT sender tables, and (once output is delivered
to party `0`) party `1`'s shares of party `0`'s designated output wires. -/
structure Party0View (n k gCount : ℕ) : Type where
  /-- Party `0`'s submitted input (if any). -/
  input : Option (BitString n)
  /-- Party `0`'s random input-sharing mask `m₀`. -/
  ownMask : Option (BitString n)
  /-- Peer's input share `m₁` received from party `1`. -/
  peerInShare : Option (BitString n)
  /-- Party `0`'s random mask coins `(r, sc)` for each nonlinear gate. -/
  gateMasks : Fin gCount → Option BitPair
  /-- Party `0`'s additive share of every completed gate output wire. -/
  wireShares : Fin gCount → Option Bool
  /-- Party `0`'s OT sender tables prepared for each nonlinear gate. -/
  otSent : Fin gCount → Option OTPair
  /-- Party `1`'s shares of party `0`'s designated output wires
  (`C_circ.outputs (finProdFinEquiv (0, j))`), revealed to party `0` when output is delivered to
  party `0` (`ctrl.delivered 0 = true`). -/
  peerOutShare : Option (BitString k)

/-- Complete passive view of party `1` (OT receiver): own input, own mask, peer's input share,
gate wire shares, OT choice bits, received OT output bits, and (once output is delivered to
party `1`) party `0`'s shares of party `1`'s designated output wires. -/
structure Party1View (n k gCount : ℕ) : Type where
  /-- Party `1`'s submitted input (if any). -/
  input : Option (BitString n)
  /-- Party `1`'s random input-sharing mask `m₁`. -/
  ownMask : Option (BitString n)
  /-- Peer's input share `m₀` received from party `0`. -/
  peerInShare : Option (BitString n)
  /-- Party `1`'s additive share of every completed gate output wire. -/
  wireShares : Fin gCount → Option Bool
  /-- Party `1`'s OT receiver choice bits `(b₁, a₁)` for each nonlinear gate. -/
  otChoices : Fin gCount → Option BitPair
  /-- Party `1`'s received OT output bits `(t₀, t₁)` for each nonlinear gate. -/
  otReceived : Fin gCount → Option BitPair
  /-- Party `0`'s shares of party `1`'s designated output wires
  (`C_circ.outputs (finProdFinEquiv (1, j))`), revealed to party `1` when output is delivered to
  party `1` (`ctrl.delivered 1 = true`). -/
  peerOutShare : Option (BitString k)

/-- Sum of party `0`'s and party `1`'s complete passive views (named `GMWPartyView` to avoid
shadowing `MPC.PartyView`). -/
inductive GMWPartyView (n k gCount : ℕ) : Type
  | party0 (v : Party0View n k gCount)
  | party1 (v : Party1View n k gCount)

/-- Extract party `i`'s complete passive view from a GMW protocol state. Once output is delivered
to party `i` (`s.ctrl.delivered i = true`), `peerOutShare` exposes the peer's additive shares of
party `i`'s designated output wires `C_circ.outputs (finProdFinEquiv (i, j))`. -/
@[expose] def GMWState.extractView {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size) (i : Fin 2) : GMWPartyView n k C_circ.size :=
  if i = 0 then
    .party0 {
      input := s.inputs 0
      ownMask := s.ctrl.inMask 0
      peerInShare := s.ctrl.inMask 1
      gateMasks := s.gateMasks
      wireShares := s.gateShare0
      otSent := s.gateOTSent
      peerOutShare := if s.ctrl.delivered 0 then
          some fun j => s.wireShare1 (C_circ.outputs (finProdFinEquiv (0, j)))
        else none }
  else
    .party1 {
      input := s.inputs 1
      ownMask := s.ctrl.inMask 1
      peerInShare := s.ctrl.inMask 0
      wireShares := s.gateShare1
      otChoices := s.gateOTChoices
      otReceived := s.gateOTOut
      peerOutShare := if s.ctrl.delivered 1 then
          some fun j => s.wireShare0 (C_circ.outputs (finProdFinEquiv (1, j)))
        else none }

/-! ### Network ports, pure gate transitions, and `gmwHybrid` -/

/-- Outer network queries of `gmwHybrid`: round scheduling, explicit abort, and passive corrupted
party view inspection. -/
inductive GMWNetQ : Type
  | shareInput (party : Fin 2)
  | evalLocalGate
  | prepMulGate
  | finishMulGate
  | deliverOutput (party : Fin 2)
  | abort
  | readView (party : Fin 2)
  deriving DecidableEq, Repr

/-- Outer network replies of `gmwHybrid`. -/
inductive GMWNetR (n k gCount : ℕ) : Type
  | ack
  | view (v : Option (GMWPartyView n k gCount))

/-- Subroutine call helper targeting `fot` session `j` and party `party`. -/
@[expose] def queryOT {m : ℕ} (j : Fin m) (party : Fin 2) (x : OTInput Bool) :
    ProbOracleComp (multiPartySpec m 2 (OTInput Bool) (OTOutput Bool)) (Option (OTOutput Bool)) :=
  ProbOracleComp.query (spec := multiPartySpec m 2 (OTInput Bool) (OTOutput Bool))
    ⟨j, party, x⟩

/-- Pure local-gate transition for `.const` and `.not` gates at `ctrl.gateDone = g.val`. -/
@[expose] def stepLocalGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size) (h : s.ctrl.gateDone < C_circ.size) : GMWState n C_circ.size :=
  let g : Fin C_circ.size := ⟨s.ctrl.gateDone, h⟩
  match C_circ.program.lines g with
  | ⟨.const b, _⟩ =>
    { s with
      ctrl := { s.ctrl with gateDone := s.ctrl.gateDone + 1, curPrep := false }
      gateShare0 := Function.update s.gateShare0 g (some b)
      gateShare1 := Function.update s.gateShare1 g (some false) }
  | ⟨.not, ws⟩ =>
    let w := ws 0
    { s with
      ctrl := { s.ctrl with gateDone := s.ctrl.gateDone + 1, curPrep := false }
      gateShare0 := Function.update s.gateShare0 g (some (!s.wireShare0 w))
      gateShare1 := Function.update s.gateShare1 g (some (s.wireShare1 w)) }
  | ⟨.and, _⟩ | ⟨.or, _⟩ => s

/-- Extract the nonlinear gate kind and two input wires `(op, w₀, w₁)` of a binary gate
(`BinaryGate.and` or `BinaryGate.or`), returning `none` on constants and `.not` gates. -/
@[expose] def binaryWires {n gCount : ℕ}
    (line : Line Boolean.signature (2 * n) gCount) :
    Option (BinaryGate × Wire (2 * n) gCount × Wire (2 * n) gCount) :=
  match line with
  | ⟨.and, ws⟩ => some (.and, ws 0, ws 1)
  | ⟨.or, ws⟩ => some (.or, ws 0, ws 1)
  | ⟨.const _, _⟩ | ⟨.not, _⟩ => none

/-- `binaryWires` returns `none` on constant gates. -/
@[simp, scoped grind =]
theorem binaryWires_const {n gCount : ℕ} (b : Bool) (ws : Fin 0 → Wire (2 * n) gCount) :
    binaryWires ⟨.const b, ws⟩ = none := rfl

/-- `binaryWires` returns `none` on `.not` gates. -/
@[simp, scoped grind =]
theorem binaryWires_not {n gCount : ℕ} (ws : Fin 1 → Wire (2 * n) gCount) :
    binaryWires ⟨.not, ws⟩ = none := rfl

/-- `binaryWires` extracts `.and` and its two input wires. -/
@[simp, scoped grind =]
theorem binaryWires_and {n gCount : ℕ} (ws : Fin 2 → Wire (2 * n) gCount) :
    binaryWires ⟨.and, ws⟩ = some (.and, ws 0, ws 1) := rfl

/-- `binaryWires` extracts `.or` and its two input wires. -/
@[simp, scoped grind =]
theorem binaryWires_or {n gCount : ℕ} (ws : Fin 2 → Wire (2 * n) gCount) :
    binaryWires ⟨.or, ws⟩ = some (.or, ws 0, ws 1) := rfl

/-- Pure state transition for `GMWNetQ.prepMulGate` once party `0`'s two mask bits `(r, sc)` have
been chosen for binary gate `g` on input wires `(w₀, w₁)`. -/
@[expose] def stepPrepMulGate {n gCount : ℕ}
    (s : GMWState n gCount) (g : Fin gCount) (w₀ w₁ : Wire (2 * n) gCount) (r sc : Bool) :
    GMWState n gCount :=
  let a₀ := s.wireShare0 w₀
  let b₀ := s.wireShare0 w₁
  let a₁ := s.wireShare1 w₀
  let b₁ := s.wireShare1 w₁
  let msg0 : OTMessages Bool := ⟨r, xor r a₀⟩
  let msg1 : OTMessages Bool := ⟨sc, xor sc b₀⟩
  { s with
    ctrl := { s.ctrl with curPrep := true }
    gateMasks := Function.update s.gateMasks g (some ⟨r, sc⟩)
    gateOTSent := Function.update s.gateOTSent g (some ⟨msg0, msg1⟩)
    gateOTChoices := Function.update s.gateOTChoices g (some ⟨b₁, a₁⟩) }

/-- `stepPrepMulGate` does not change party `0`'s wire shares. -/
@[simp, scoped grind =]
theorem wireShare0_stepPrepMulGate {n gCount : ℕ} (s : GMWState n gCount)
    (g : Fin gCount) (w₀ w₁ : Wire (2 * n) gCount) (r sc : Bool) :
    (stepPrepMulGate s g w₀ w₁ r sc).wireShare0 = s.wireShare0 := rfl

/-- `stepPrepMulGate` does not change party `1`'s wire shares. -/
@[simp, scoped grind =]
theorem wireShare1_stepPrepMulGate {n gCount : ℕ} (s : GMWState n gCount)
    (g : Fin gCount) (w₀ w₁ : Wire (2 * n) gCount) (r sc : Bool) :
    (stepPrepMulGate s g w₀ w₁ r sc).wireShare1 = s.wireShare1 := rfl

/-- Handler for `GMWNetQ.prepMulGate`: for a nonlinear gate (`and` or `or`), party `0` samples two
fresh uniform mask bits and submits the two OT tables to `slot g false` and `slot g true`, while
party `1` submits its choice bits `(b₁, a₁)`. -/
@[expose] noncomputable def handlePrepMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size) :
    ProbOracleComp (multiPartySpec (2 * C_circ.size) 2 (OTInput Bool) (OTOutput Bool))
      (GMWNetR n k C_circ.size × GMWState n C_circ.size) :=
  if s.ctrl.canStepGate then
    if hlt : s.ctrl.gateDone < C_circ.size then
      let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
      match binaryWires (C_circ.program.lines g) with
      | some (_, w₀, w₁) => do
        let r ← ProbOracleComp.sample ($ᵗ Bool)
        let sc ← ProbOracleComp.sample ($ᵗ Bool)
        let msg0 : OTMessages Bool := ⟨r, xor r (s.wireShare0 w₀)⟩
        let msg1 : OTMessages Bool := ⟨sc, xor sc (s.wireShare0 w₁)⟩
        let _ ← queryOT (slot g false) 0 (.send msg0)
        let _ ← queryOT (slot g true) 0 (.send msg1)
        let _ ← queryOT (slot g false) 1 (.choose (s.wireShare1 w₁))
        let _ ← queryOT (slot g true) 1 (.choose (s.wireShare1 w₀))
        return (.ack, stepPrepMulGate s g w₀ w₁ r sc)
      | none => pure (.ack, s)
    else pure (.ack, s)
  else pure (.ack, s)

/-- Pure state transition for `GMWNetQ.finishMulGate` given the two `fot` query outputs `(o₀, o₁)`
for nonlinear gate `g` of kind `op : BinaryGate` with input wires `(w₀, w₁)`. -/
@[expose] def stepFinishMulGate {n gCount : ℕ}
    (s : GMWState n gCount) (g : Fin gCount) (op : BinaryGate)
    (w₀ w₁ : Wire (2 * n) gCount) (o₀ o₁ : Option (OTOutput Bool)) : GMWState n gCount :=
  match o₀, o₁ with
  | some .aborted, _ | _, some .aborted =>
    { s with ctrl := { s.ctrl with aborted := true } }
  | some (.delivered t₀), some (.delivered t₁) =>
    let masks := (s.gateMasks g).getD ⟨false, false⟩
    let c₀ := mulShare0 op (s.wireShare0 w₀) (s.wireShare0 w₁) masks.fstBit masks.sndBit
    let c₁ := mulShare1 op (s.wireShare1 w₀) (s.wireShare1 w₁) t₀ t₁
    { s with
      ctrl := { s.ctrl with gateDone := s.ctrl.gateDone + 1, curPrep := false }
      gateShare0 := Function.update s.gateShare0 g (some c₀)
      gateShare1 := Function.update s.gateShare1 g (some c₁)
      gateOTOut := Function.update s.gateOTOut g (some ⟨t₀, t₁⟩) }
  | _, _ => s

/-- Handler for `GMWNetQ.finishMulGate`: party `1` polls both `fot` sessions for the current
nonlinear gate; on delivery both parties record their new gate shares, while an OT abort aborts
the GMW execution. -/
@[expose] def handleFinishMulGate {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k))
    (s : GMWState n C_circ.size) :
    ProbOracleComp (multiPartySpec (2 * C_circ.size) 2 (OTInput Bool) (OTOutput Bool))
      (GMWNetR n k C_circ.size × GMWState n C_circ.size) :=
  if s.ctrl.canFinishMul then
    if hlt : s.ctrl.gateDone < C_circ.size then
      let g : Fin C_circ.size := ⟨s.ctrl.gateDone, hlt⟩
      match binaryWires (C_circ.program.lines g) with
      | some (op, w₀, w₁) => do
        let o₀ ← queryOT (slot g false) 1 .query
        let o₁ ← queryOT (slot g true) 1 .query
        return (.ack, stepFinishMulGate s g op w₀ w₁ o₀ o₁)
      | none => pure (.ack, s)
    else pure (.ack, s)
  else pure (.ack, s)

/-- The two-party GMW multi-session hybrid protocol for an arbitrary De Morgan Boolean circuit
`C_circ : Circuit Boolean.signature (2 * n) (2 * k)`, using `2 * C_circ.size` sessions of
1-out-of-2 bit-OT (`fot Bool`). -/
@[expose] noncomputable def gmwHybrid {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    MultiHybridProtocol (2 * C_circ.size) 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      GMWNetQ (GMWNetR n k C_circ.size) (OTInput Bool) (OTOutput Bool) :=
  fun _ C => {
    State := GMWState n C_circ.size
    init := pure {}
    handle := fun q s =>
      match q with
      | .inl (i, .input x) =>
        if (s.inputs i).isNone then
          pure (none, { s with inputs := Function.update s.inputs i (some x) })
        else
          pure (none, s)
      | .inl (i, .query) =>
        pure (s.partyOutput C_circ i, s)
      | .inr (.shareInput i) =>
        if (s.inputs i).isSome && (s.ctrl.inMask i).isNone && !s.ctrl.aborted then do
          let mask ← ProbOracleComp.sample ($ᵗ BitString n)
          return (.ack, { s with
            ctrl := { s.ctrl with inMask := Function.update s.ctrl.inMask i (some mask) } })
        else
          pure (.ack, s)
      | .inr .evalLocalGate =>
        if s.ctrl.canStepGate then
          if hlt : s.ctrl.gateDone < C_circ.size then
            pure (.ack, stepLocalGate C_circ s hlt)
          else pure (.ack, s)
        else pure (.ack, s)
      | .inr .prepMulGate =>
        handlePrepMulGate C_circ s
      | .inr .finishMulGate =>
        handleFinishMulGate C_circ s
      | .inr (.deliverOutput i) =>
        if s.ctrl.canDeliver C_circ.size then
          pure (.ack, { s with
            ctrl := { s.ctrl with delivered := Function.update s.ctrl.delivered i true } })
        else pure (.ack, s)
      | .inr .abort =>
        pure (.ack, { s with ctrl := { s.ctrl with aborted := true } })
      | .inr (.readView i) =>
        if i ∈ C then
          pure (.view (some (s.extractView C_circ i)), s)
        else
          pure (.view none, s)
  }

/-- Composition of `gmwHybrid C_circ` with `fot Bool` under `UC.composeMulti`.
See module docs for scope limitations: only the `fot` ports are actively adversarial, `1 ∈ C`
deadlocks nonlinear gates, and `C = {0}` breaks integrity on `andCircuit` (`ActiveSeparation`). -/
@[expose] noncomputable def gmwFotProtocol {n k : ℕ}
    (C_circ : Circuit Boolean.signature (2 * n) (2 * k)) :
    Protocol 2 (SFEInput (BitString n)) (SFEOutput (BitString k))
      (MultiNetQ (2 * C_circ.size) GMWNetQ (RoutedNetQ 2 (OTInput Bool) OTBackdoor))
      (GMWNetR n k C_circ.size ⊕ RoutedNetR (OTOutput Bool) OTBackdoorReply) :=
  composeMulti (gmwHybrid C_circ) (fot Bool).toProtocol

end

end Cslib.Crypto.Protocols.UC.GMW2PC
