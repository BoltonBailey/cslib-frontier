/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.SuppCases

/-!
# Both-Honest Kernel State and Invariant for `authGMW2Protocol`

Internal coupling kernel, slot-decoding helpers, ideal-state invariant, and frame-preservation
lemmas supporting the both-honest (`0 ∉ C ∧ 1 ∉ C`) simulation of `authGMW2Protocol` in this
library's call-bounded, static-corruption, pull-based UC port model (adapting [Canetti2020],
Section 4). The full both-honest execution equality, single-corrupt regimes (`C = {0}`, `{1}`),
full `Realizes`, and honest-run completeness are not proved in the library yet and are tracked by
#1212.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMW2BH.Coins`, `mkReal`, `kernel`: uniform coin space
  `Fin (6 * c + 1) → Bool` and deterministic reconstruction map from ideal states and coins to real
  states.
* `Cslib.Crypto.Protocols.UC.AuthGMW2BH.Inv`, `StepOK`: both-honest ideal-state invariant (with
  unified slot-occupancy and multiplication-request tables plus an acyclic topological depth witness
  bounded by `readyCard`) and single-step kernel-intertwining predicate.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMW2BH.Inv.init`, `Inv.mkReal_update_unused`,
  `Inv.mkHM_congr_party`, `Inv.of_setMul`, `Inv.of_same_wire`, `Inv.of_upd_wire`: initialization,
  unused-coin independence, and reusable invariant-frame lemmas.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.AuthGMW2BH

open Cslib.Probability
open scoped AuthGMW2API

/-! ### Coin space, unified slot/session decoding, and kernel map -/

/-- Uniform hidden-coin table indexing one share/pad bit per `fHComMul` multiplication session. -/
abbrev Coins (c : ℕ) : Type := Fin (6 * c + 1) → Bool

/-- Read coin `mId` from `ω`, defaulting to `false` out of range. -/
def coinAt {c : ℕ} (ω : Coins c) (mId : ℕ) : Bool :=
  if h : mId < 6 * c + 1 then ω ⟨mId, h⟩ else false

@[simp]
theorem coinAt_update_self {c mId : ℕ} (ω : Coins c) (hm : mId < 6 * c + 1) (u : Bool) :
    coinAt (Function.update ω ⟨mId, hm⟩ u) mId = u := by
  simp [coinAt, hm]

theorem coinAt_update_ne {c mId m : ℕ} (ω : Coins c) (hm : mId < 6 * c + 1) (u : Bool)
    (hne : m ≠ mId) : coinAt (Function.update ω ⟨mId, hm⟩ u) m = coinAt ω m := by
  dsimp only [coinAt]
  split_ifs with h
  · exact Function.update_of_ne (fun e => hne (Fin.mk.inj e)) u ω
  · rfl

/-- Commitment slot receiving both parties' output shares for multiplication session `mId`. -/
def mulOutSlot (mId : ℕ) : ℕ := 6 * (mId / 4) + 3 + mId % 4

attribute [scoped grind =] mulOutSlot coinAt_update_ne

theorem mulOutSlot_ab (w : ℕ) : mulOutSlot (agmwMulAB w) = agmwSlotMulAB w := by grind

theorem mulOutSlot_ba (w : ℕ) : mulOutSlot (agmwMulBA w) = agmwSlotMulBA w := by grind

theorem mulOutSlot_pad (w : ℕ) (r : Fin 2) : mulOutSlot (agmwMulPad w r) = agmwSlotPad w r := by
  grind

@[simp]
theorem mulOutSlot_inj {m₁ m₂ : ℕ} : mulOutSlot m₁ = mulOutSlot m₂ ↔ m₁ = m₂ := by grind

@[simp]
theorem mulOutSlot_ne_zero (m : ℕ) : mulOutSlot m ≠ agmwSlotZero := by grind

@[simp]
theorem mulOutSlot_ne_share (m w : ℕ) : mulOutSlot m ≠ agmwSlotShare w := by grind

@[simp]
theorem mulOutSlot_ne_locAnd (m w : ℕ) : mulOutSlot m ≠ agmwSlotLocAnd w := by grind

theorem slot_cases (id : ℕ) :
    id = agmwSlotZero ∨ (∃ w, id = agmwSlotShare w) ∨ (∃ w, id = agmwSlotLocAnd w) ∨
      (∃ m, id = mulOutSlot m) := by
  by_cases h0 : id = 0
  · exact Or.inl h0
  · by_cases h1 : (id - 1) % 6 = 0
    · exact Or.inr (Or.inl ⟨(id - 1) / 6, by grind⟩)
    · by_cases h2 : (id - 1) % 6 = 1
      · exact Or.inr (Or.inr (Or.inl ⟨(id - 1) / 6, by grind⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨4 * ((id - 1) / 6) + ((id - 1) % 6 - 2), by grind⟩))

theorem mul_cases (mId : ℕ) :
    (∃ w, mId = agmwMulAB w) ∨ (∃ w, mId = agmwMulBA w) ∨ (∃ w r, mId = agmwMulPad w r) := by
  have h : mId % 4 = 0 ∨ mId % 4 = 1 ∨ mId % 4 = 2 ∨ mId % 4 = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl ⟨mId / 4, by grind⟩
  · exact Or.inr (Or.inl ⟨mId / 4, by grind⟩)
  · exact Or.inr (Or.inr ⟨mId / 4, 0, by grind⟩)
  · exact Or.inr (Or.inr ⟨mId / 4, 1, by grind⟩)

/-- Whether party state `p` has started an AND gate on wire `w`. -/
def isStartedAnd (p : AGMWPartyState) (w : ℕ) : Bool :=
  p.started w && ((p.wireCmd w).bind agmwAsAnd).isSome

/-- Expected commitment-slot occupancy of bank `i` in a both-honest shadow state. -/
def slotOcc (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) (id : ℕ) : Bool :=
  if id = 0 then (pt i).zeroCommitted
  else
    let w := (id - 1) / 6
    match (id - 1) % 6 with
    | 0 => (pt i).shareCommitted w
    | 1 => isStartedAnd (pt i) w
    | t => (hm.mulSlots (4 * w + (t - 2))).outCommitted i

/-- Expected `fHComMul` request of honest party state `p` at session `mId`. -/
def mulReq (p : AGMWPartyState) (mId : ℕ) : Option MulSpec :=
  let w := mId / 4
  match mId % 4 with
  | 0 => if p.started w then ((p.wireCmd w).bind agmwAsAnd).map fun q => agmwSpecAB w q.1 q.2
         else none
  | 1 => if p.started w then ((p.wireCmd w).bind agmwAsAnd).map fun q => agmwSpecBA w q.1 q.2
         else none
  | 2 => if p.openStarted w 0 then some (agmwSpecPad w 0) else none
  | _ => if p.openStarted w 1 then some (agmwSpecPad w 1) else none

/-- One-gate additive share reconstruction for party `i` from input values, coins, and ready-wire
shares `acc`. -/
def evalShareI (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) (acc : ℕ → Bool × Bool)
    (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) : Bool :=
  match agmwAsAnd op with
  | none => agmwLocalShare i (fun u => iv u i) (fun u => agmwPickShare i (acc u)) w op
  | some (w₁, w₂) =>
    let a := acc w₁; let b := acc w₂
    let u1 := f (agmwMulAB w); let u2 := f (agmwMulBA w)
    if i = 0 then (a.1 && b.1) ^^ u1 ^^ u2
    else (a.2 && b.2) ^^ (u1 ^^ (a.1 && b.2)) ^^ (u2 ^^ (b.1 && a.2))

/-- Wire operation assigned to wire `w` once ready (read from party `0`'s shadow state). -/
def readyOp (pt : Fin 2 → AGMWPartyState) (w : ℕ) : Option (AuthGMWWireOp 2) :=
  if (pt 0).ready w then (pt 0).wireCmd w else none

/-- Fuel-bounded DAG evaluation of both parties' additive shares on ready wires. -/
def readySharesFuel (iv : ℕ → Fin 2 → Option Bool) (rOp : ℕ → Option (AuthGMWWireOp 2))
    (f : ℕ → Bool) : ℕ → ℕ → Bool × Bool
  | 0, _ => (false, false)
  | k + 1, w =>
    match rOp w with
    | none => (false, false)
    | some op =>
      let a := readySharesFuel iv rOp f k
      (evalShareI iv f a 0 w op, evalShareI iv f a 1 w op)

/-- Reconstructed additive-share pair table for all ready wires at fuel `c`. -/
def bhAcc (c : ℕ) (pt : Fin 2 → AGMWPartyState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) : ℕ → Bool × Bool :=
  readySharesFuel iv (readyOp pt) f c

/-- Reconstructed local additive share of party `i` on wire `w`. -/
def bhShare (c : ℕ) (pt : Fin 2 → AGMWPartyState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (w : ℕ) : Bool :=
  if (pt i).shareCommitted w then
    match (pt i).wireCmd w with
    | some op => evalShareI iv f (bhAcc c pt iv f) i w op
    | none => false
  else false

/-- Reconstructed `0 × 0` opening pad for `(w, r)`: fixed to `share_s(w) ^^ d` once `sendOpen` has
published `d`, and otherwise equal to the fresh coin `f (agmwMulPad w r)`. -/
def bhPad (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (w : ℕ) (r : Fin 2) : Bool :=
  let s : Fin 2 := 1 - r
  if (sS.party s).openSent w r then
    bhShare c sS.party iv f s w ^^ ((agmwBank sS.hm s).opened (agmwLinOpen w r)).getD false
  else f (agmwMulPad w r)

/-- Reconstructed `fHComMul` share pair for multiplication session `mId`. -/
def bhMulShares (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (mId : ℕ) : Bool × Bool :=
  let w := mId / 4
  let a := bhAcc c sS.party iv f
  match mId % 4 with
  | 0 | 1 =>
    let u := f mId
    match (sS.hm.mulSlots mId).req 0 with
    | some sp => (u, u ^^ ((a ((sp.idA - 1) / 6)).1 && (a ((sp.idB - 1) / 6)).2))
    | none => (u, u)
  | 2 => let p := bhPad c sS iv f w 0; (p, p)
  | _ => let p := bhPad c sS iv f w 1; (p, p)

/-- Reconstructed committed bit of party `i` at slot `id`. -/
def bhSlotBit (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (i : Fin 2) (id : ℕ) : Bool :=
  if id = 0 then false
  else
    let w := (id - 1) / 6
    match (id - 1) % 6 with
    | 0 => bhShare c sS.party iv f i w
    | 1 =>
      match (sS.party i).wireCmd w with
      | some (.gate (.and w₁ w₂)) =>
        agmwPickShare i (bhAcc c sS.party iv f w₁) && agmwPickShare i (bhAcc c sS.party iv f w₂)
      | _ => false
    | t => agmwPickShare i (bhMulShares c sS iv f (4 * w + (t - 2)))

/-- Reconstructed per-party real state from shadow party state `pt`, ideal state `sF`, and coins. -/
def mkParty (c : ℕ) (pt : Fin 2 → AGMWPartyState) (sF : AuthGMWState 2) (f : ℕ → Bool) :
    Fin 2 → AGMWPartyState := fun i =>
  { pt i with
    wireCmd := fun w => sF.wireCmd w i
    inputVal := fun w => sF.inputVal w i
    openVote := fun w r => sF.openVote w r i
    share := bhShare c pt sF.inputVal f i
    opened := fun w => if sF.opened w i then sF.wires w else none }

/-- Reconstructed real `HComMulState` from `sS`, ideal input values `iv`, and coins `f`. -/
def mkHM (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) :
    HComMulState :=
  { corrupt := sS.hm.corrupt
    hcomAnd :=
      { hcom := { bank := fun i =>
          { agmwBank sS.hm i with
            bits := fun id => if ((agmwBank sS.hm i).bits id).isSome then
              some (bhSlotBit c sS iv f i id) else none } }
        andSlots := sS.hm.hcomAnd.andSlots }
    mulSlots := fun mId =>
      { sS.hm.mulSlots mId with
        shares := if (sS.hm.mulSlots mId).shares.isSome then
          some (bhMulShares c sS iv f mId) else none } }

/-- Reconstructed full real state for ideal state `sI` and coin table `ω`. -/
def mkReal (c : ℕ) (sI : AGMWIdealState) (ω : Coins c) : AGMWRealState :=
  (mkParty c sI.1.party sI.2 (coinAt ω), mkHM c sI.1 sI.2.inputVal (coinAt ω))

/-- Both-honest coupling kernel mapping an ideal state to the pushforward of uniform coins. -/
noncomputable def kernel (c : ℕ) (sI : AGMWIdealState) : PMF AGMWRealState :=
  (PMF.uniformOfFintype (Coins c)).map (mkReal c sI)

/-- Number of ready wires in `Fin c` (read from party `0`'s shadow state). -/
def readyCard (c : ℕ) (pt : Fin 2 → AGMWPartyState) : ℕ :=
  (Finset.univ.filter fun u : Fin c => (pt 0).ready u.val).card

/-! ### Decoding and `mkHM` projection lemmas -/

@[simp]
theorem slotOcc_zero (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) :
    slotOcc pt hm i agmwSlotZero = (pt i).zeroCommitted := rfl

@[simp]
theorem slotOcc_share (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) (w : ℕ) :
    slotOcc pt hm i (agmwSlotShare w) = (pt i).shareCommitted w := by grind [slotOcc]

@[simp]
theorem slotOcc_locAnd (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) (w : ℕ) :
    slotOcc pt hm i (agmwSlotLocAnd w) = isStartedAnd (pt i) w := by grind [slotOcc]

@[simp]
theorem slotOcc_mulOut (pt : Fin 2 → AGMWPartyState) (hm : HComMulState) (i : Fin 2) (m : ℕ) :
    slotOcc pt hm i (mulOutSlot m) = (hm.mulSlots m).outCommitted i := by grind [slotOcc]

theorem mulReq_ab (p : AGMWPartyState) (w : ℕ) :
    mulReq p (agmwMulAB w) =
      if p.started w then ((p.wireCmd w).bind agmwAsAnd).map fun q => agmwSpecAB w q.1 q.2
      else none := by grind [mulReq]

theorem mulReq_ba (p : AGMWPartyState) (w : ℕ) :
    mulReq p (agmwMulBA w) =
      if p.started w then ((p.wireCmd w).bind agmwAsAnd).map fun q => agmwSpecBA w q.1 q.2
      else none := by grind [mulReq]

theorem mulReq_pad (p : AGMWPartyState) (w : ℕ) (r : Fin 2) :
    mulReq p (agmwMulPad w r) =
      if p.openStarted w r then some (agmwSpecPad w r) else none := by
  fin_cases r <;> grind [mulReq]

theorem mulReq_outSlot {p : AGMWPartyState} {m : ℕ} {sp : MulSpec} (h : mulReq p m = some sp) :
    sp.idU = mulOutSlot m ∧ sp.idV = mulOutSlot m := by
  rcases mul_cases m with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩ <;>
    grind [mulReq_ab, mulReq_ba, mulReq_pad, Option.map_eq_some_iff]

@[simp]
theorem bhSlotBit_zero (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) : bhSlotBit c sS iv f i agmwSlotZero = false := rfl

@[simp]
theorem bhSlotBit_share (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (w : ℕ) :
    bhSlotBit c sS iv f i (agmwSlotShare w) = bhShare c sS.party iv f i w := by grind [bhSlotBit]

@[simp]
theorem bhSlotBit_locAnd (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (w : ℕ) :
    bhSlotBit c sS iv f i (agmwSlotLocAnd w) =
      match (sS.party i).wireCmd w with
      | some (.gate (.and w₁ w₂)) =>
        agmwPickShare i (bhAcc c sS.party iv f w₁) && agmwPickShare i (bhAcc c sS.party iv f w₂)
      | _ => false := by grind [bhSlotBit]

@[simp]
theorem bhSlotBit_mulOut (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (m : ℕ) :
    bhSlotBit c sS iv f i (mulOutSlot m) = agmwPickShare i (bhMulShares c sS iv f m) := by
  grind [bhSlotBit]

theorem bhMulShares_cross (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) {m a b : ℕ} {sp : MulSpec} (hm : m % 4 = 0 ∨ m % 4 = 1)
    (hr : (sS.hm.mulSlots m).req 0 = some sp)
    (ha : sp.idA = agmwSlotShare a) (hb : sp.idB = agmwSlotShare b) :
    bhMulShares c sS iv f m =
      (f m, f m ^^ ((bhAcc c sS.party iv f a).1 && (bhAcc c sS.party iv f b).2)) := by
  rcases hm with hm | hm <;> grind [bhMulShares]

@[simp]
theorem bhMulShares_pad (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (w : ℕ) (r : Fin 2) :
    bhMulShares c sS iv f (agmwMulPad w r) = (bhPad c sS iv f w r, bhPad c sS iv f w r) := by
  fin_cases r <;> grind [bhMulShares]

@[simp]
theorem mkHM_cap (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) :
    (mkHM c sS iv f).cap = sS.hm.cap := rfl

@[simp]
theorem mkHM_corrupt (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) :
    (mkHM c sS iv f).corrupt = sS.hm.corrupt := rfl

theorem mkHM_bits (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (i : Fin 2) (id : ℕ) :
    (agmwBank (mkHM c sS iv f) i).bits id =
      if ((agmwBank sS.hm i).bits id).isSome then some (bhSlotBit c sS iv f i id) else none := rfl

@[simp]
theorem mkHM_bits_raw (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (i : Fin 2) (id : ℕ) :
    ((mkHM c sS iv f).hcomAnd.hcom.bank i).bits id =
      if ((agmwBank sS.hm i).bits id).isSome then some (bhSlotBit c sS iv f i id) else none := rfl

@[simp]
theorem mkHM_req (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).req = (sS.hm.mulSlots m).req := rfl

@[simp]
theorem mkHM_shares (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).shares =
      if (sS.hm.mulSlots m).shares.isSome then some (bhMulShares c sS iv f m) else none := rfl

@[simp]
theorem mkHM_out (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted := rfl

@[simp]
theorem mkHM_deliv (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).delivered = (sS.hm.mulSlots m).delivered := rfl

@[simp]
theorem mkHM_abort (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool)
    (m : ℕ) : ((mkHM c sS iv f).mulSlots m).aborted = (sS.hm.mulSlots m).aborted := rfl

/-- `mkHM` preserves the `andSlots` table verbatim. -/
@[simp]
theorem mkHM_andSlots (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) :
    (mkHM c sS iv f).hcomAnd.andSlots = sS.hm.hcomAnd.andSlots := rfl

/-- `mkHM` preserves bank `aborted` flags verbatim. -/
@[simp]
theorem mkHM_bank_aborted (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) :
    ((mkHM c sS iv f).hcomAnd.hcom.bank i).aborted = (sS.hm.hcomAnd.hcom.bank i).aborted := rfl

theorem mkHM_pubEq (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool) (f : ℕ → Bool) :
    AGMWMulPubEq (mkHM c sS iv f) sS.hm :=
  ⟨rfl, fun i => ⟨rfl, fun id => by dsimp only [mkHM, agmwBank]; split_ifs with h <;> simp [h],
    rfl, rfl, rfl, rfl⟩,
   rfl, fun _ => rfl, fun m => by dsimp only [mkHM]; split_ifs with h <;> simp [h],
   fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem mkHM_extractMulShare_none {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    (f : ℕ → Bool) {i : Fin 2} {m : ℕ}
    (h : agmwExtractMulShare (sS.hm.stepInput i (.queryMul m)).1 = none) :
    agmwExtractMulShare ((mkHM c sS iv f).stepInput i (.queryMul m)).1 = none :=
  Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp
    (((mkHM_pubEq c sS iv f).extractMulShare_isSome i m).trans (by
      rw [h]
      rfl)))

theorem mkHM_extractMulShare_some {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    (f : ℕ → Bool) {i : Fin 2} {m : ℕ} (hlt : m < sS.hm.cap)
    (hd : (sS.hm.mulSlots m).delivered i = true) (hs : (sS.hm.mulSlots m).shares.isSome = true) :
    agmwExtractMulShare ((mkHM c sS iv f).stepInput i (.queryMul m)).1 =
      some (agmwPickShare i (bhMulShares c sS iv f m)) := by
  simp [HComMulState.stepInput, hlt, hd, hs, agmwExtractMulShare, agmwPickShare]

theorem hm_ext {h₁ h₂ : HComMulState} (hc : h₁.corrupt = h₂.corrupt)
    (hb : ∀ i, agmwBank h₁ i = agmwBank h₂ i)
    (ha : h₁.hcomAnd.andSlots = h₂.hcomAnd.andSlots)
    (hm : ∀ m, h₁.mulSlots m = h₂.mulSlots m) : h₁ = h₂ := by
  rcases h₁ with ⟨_, ⟨⟨_⟩, _⟩, _⟩
  rcases h₂ with ⟨_, ⟨⟨_⟩, _⟩, _⟩
  congr
  · exact funext hb
  · exact funext hm

private theorem mkHM_congr_bits_mul {c : ℕ} {sS₁ sS₂ : AGMWSimState}
    {iv₁ iv₂ : ℕ → Fin 2 → Option Bool} {f₁ f₂ : ℕ → Bool} (hhm : sS₁.hm = sS₂.hm)
    (hbit : ∀ i id, ((agmwBank sS₁.hm i).bits id).isSome = true →
      bhSlotBit c sS₁ iv₁ f₁ i id = bhSlotBit c sS₂ iv₂ f₂ i id)
    (hmul : ∀ m, (sS₁.hm.mulSlots m).shares.isSome = true →
      bhMulShares c sS₁ iv₁ f₁ m = bhMulShares c sS₂ iv₂ f₂ m) :
    mkHM c sS₁ iv₁ f₁ = mkHM c sS₂ iv₂ f₂ := by
  rcases sS₁ with ⟨p₁, hm₁⟩
  rcases sS₂ with ⟨p₂, hm₂⟩
  cases hhm
  exact hm_ext rfl (fun i => HComState.ext rfl (funext fun id => by grind [mkHM_bits])
    rfl rfl rfl rfl) rfl fun m =>
    congrArg (fun x => { hm₁.mulSlots m with shares := x }) (by grind)

/-! ### `readySharesFuel` congruence and stability -/

theorem evalShareI_congr {iv₁ iv₂ : ℕ → Fin 2 → Option Bool} {f₁ f₂ : ℕ → Bool}
    {a₁ a₂ : ℕ → Bool × Bool} {i : Fin 2} {w : ℕ} {op : AuthGMWWireOp 2}
    (hiv : iv₁ w i = iv₂ w i) (ha : ∀ u ∈ op.deps, a₁ u = a₂ u)
    (hf : (agmwAsAnd op).isSome = true →
      f₁ (agmwMulAB w) = f₂ (agmwMulAB w) ∧ f₁ (agmwMulBA w) = f₂ (agmwMulBA w)) :
    evalShareI iv₁ f₁ a₁ i w op = evalShareI iv₂ f₂ a₂ i w op := by
  rcases op with _ | (_ | _ | _ | _)
  · dsimp only [evalShareI, agmwAsAnd, agmwLocalShare]
    rw [hiv]
  · rfl
  · dsimp only [evalShareI, agmwAsAnd, agmwLocalShare]
    rw [ha _ (List.mem_cons_self ..)]
  · dsimp only [evalShareI, agmwAsAnd, agmwLocalShare]
    rw [ha _ (List.mem_cons_self ..), ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))]
  · dsimp only [evalShareI, agmwAsAnd]
    obtain ⟨hab, hba⟩ := hf rfl
    rw [ha _ (List.mem_cons_self ..), ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
      hab, hba]

theorem readySharesFuel_congr {iv₁ iv₂ : ℕ → Fin 2 → Option Bool}
    {rOp₁ rOp₂ : ℕ → Option (AuthGMWWireOp 2)} {f₁ f₂ : ℕ → Bool} (hr : rOp₁ = rOp₂)
    (hiv : ∀ w i, (rOp₁ w).isSome = true → iv₁ w i = iv₂ w i)
    (hf : ∀ w op, rOp₁ w = some op → (agmwAsAnd op).isSome = true →
      f₁ (agmwMulAB w) = f₂ (agmwMulAB w) ∧ f₁ (agmwMulBA w) = f₂ (agmwMulBA w)) :
    ∀ k w, readySharesFuel iv₁ rOp₁ f₁ k w = readySharesFuel iv₂ rOp₂ f₂ k w := by
  subst hr
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro w
    dsimp only [readySharesFuel]
    cases hw : rOp₁ w with
    | none => rfl
    | some op =>
      exact Prod.ext (evalShareI_congr (hiv w 0 (by simp [hw])) (fun u _ => ih u) (hf w op hw))
        (evalShareI_congr (hiv w 1 (by simp [hw])) (fun u _ => ih u) (hf w op hw))

private theorem readySharesFuel_stable {iv : ℕ → Fin 2 → Option Bool}
    {rOp : ℕ → Option (AuthGMWWireOp 2)} {f : ℕ → Bool} {depth : ℕ → ℕ}
    (hd : ∀ w op, rOp w = some op → ∀ u ∈ op.deps, depth u < depth w) :
    ∀ k₁ k₂ w, depth w < k₁ → depth w < k₂ →
      readySharesFuel iv rOp f k₁ w = readySharesFuel iv rOp f k₂ w := by
  intro k₁
  induction k₁ with
  | zero => intros; omega
  | succ k₁ ih =>
    rintro (_ | k₂) w h1 h2
    · omega
    · dsimp only [readySharesFuel]
      cases hw : rOp w with
      | none => rfl
      | some op =>
        have hstep u (hu : u ∈ op.deps) := ih k₂ u (by have := hd w op hw u hu; omega)
          (by have := hd w op hw u hu; omega)
        exact Prod.ext (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)
          (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)

theorem readySharesFuel_update_of_isSome {iv : ℕ → Fin 2 → Option Bool}
    {rOp : ℕ → Option (AuthGMWWireOp 2)} {f : ℕ → Bool} {w₀ : ℕ} {op₀ : AuthGMWWireOp 2}
    (hnone : rOp w₀ = none)
    (hclosed : ∀ w op, rOp w = some op → ∀ u ∈ op.deps, (rOp u).isSome = true) :
    ∀ k w, (rOp w).isSome = true →
      readySharesFuel iv (Function.update rOp w₀ (some op₀)) f k w =
        readySharesFuel iv rOp f k w := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro w hw
    dsimp only [readySharesFuel]
    rw [Function.update_of_ne fun e => by simp [e, hnone] at hw]
    cases hop : rOp w with
    | none => rfl
    | some op =>
      have hstep u (hu : u ∈ op.deps) := ih u (hclosed w op hop u hu)
      exact Prod.ext (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)
        (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)

theorem bhAcc_update_pad {c : ℕ} (pt : Fin 2 → AGMWPartyState) (iv : ℕ → Fin 2 → Option Bool)
    (ω : Coins c) {w : ℕ} (r : Fin 2) (hm : agmwMulPad w r < 6 * c + 1) (u : Bool) :
    bhAcc c pt iv (coinAt (Function.update ω ⟨agmwMulPad w r, hm⟩ u)) =
      bhAcc c pt iv (coinAt ω) :=
  funext fun w' => readySharesFuel_congr rfl (fun _ _ _ => rfl)
    (fun _ _ _ _ => ⟨by grind, by grind⟩) c w'

theorem bhShare_update_pad {c : ℕ} (pt : Fin 2 → AGMWPartyState) (iv : ℕ → Fin 2 → Option Bool)
    (ω : Coins c) {w : ℕ} (r : Fin 2) (hm : agmwMulPad w r < 6 * c + 1) (u : Bool)
    (i : Fin 2) (w' : ℕ) :
    bhShare c pt iv (coinAt (Function.update ω ⟨agmwMulPad w r, hm⟩ u)) i w' =
      bhShare c pt iv (coinAt ω) i w' := by
  dsimp only [bhShare]
  rw [bhAcc_update_pad]
  split_ifs <;> try rfl
  cases (pt i).wireCmd w' with
  | none => rfl
  | some op => exact evalShareI_congr rfl (fun _ _ => rfl) fun _ => ⟨by grind, by grind⟩

/-! ### `mkHM` update commutativity and `HComMulState` bank helpers -/

theorem bhMul_slot_congr_hm {c : ℕ} {sS : AGMWSimState} {hm' : HComMulState}
    {iv : ℕ → Fin 2 → Option Bool} {f : ℕ → Bool}
    (hop : ∀ s w r, (agmwBank hm' s).opened (agmwLinOpen w r) =
      (agmwBank sS.hm s).opened (agmwLinOpen w r))
    (hreq : ∀ m, (hm'.mulSlots m).req 0 = (sS.hm.mulSlots m).req 0) :
    (∀ m, bhMulShares c { sS with hm := hm' } iv f m = bhMulShares c sS iv f m) ∧
      (∀ k id, bhSlotBit c { sS with hm := hm' } iv f k id = bhSlotBit c sS iv f k id) := by
  have hmul m : bhMulShares c { sS with hm := hm' } iv f m = bhMulShares c sS iv f m := by
    simp only [bhMulShares, bhPad, hop, hreq]
  exact ⟨hmul, fun k id => by simp only [bhSlotBit, hmul]⟩

theorem bank_bits_false_set {hm : HComMulState}
    (h : ∀ k id b, (agmwBank hm k).bits id = some b → b = false) (i : Fin 2) (id₀ : ℕ) :
    ∀ k id b, (agmwBank (hm.setBankBit i id₀ false) k).bits id = some b → b = false := by
  intro k id b hb
  by_cases hk : k = i
  · subst hk
    by_cases he : id = id₀
    · simpa [agmwBank_setBankBit, he] using hb
    · exact h k id b (by simpa [agmwBank_setBankBit, he] using hb)
  · exact h k id b (by simpa [agmwBank_setBankBit, hk] using hb)

@[simp]
theorem bank_cap_set {hm : HComMulState} (i k : Fin 2) (id : ℕ) (b : Bool) :
    (agmwBank (hm.setBankBit i id b) k).cap = (agmwBank hm k).cap := by
  by_cases hk : k = i <;> simp [agmwBank_setBankBit, hk]

@[simp]
theorem bank_bits_set_isSome (hm : HComMulState) (i k : Fin 2) (id₀ id : ℕ) (b : Bool) :
    ((agmwBank (hm.setBankBit i id₀ b) k).bits id).isSome =
      if k = i ∧ id = id₀ then true else ((agmwBank hm k).bits id).isSome := by
  by_cases hk : k = i <;> by_cases he : id = id₀ <;> simp [agmwBank_setBankBit, hk, he]

@[simp]
theorem bank_opened_set (hm : HComMulState) (i k : Fin 2) (id₀ : ℕ) (b : Bool) :
    (agmwBank (hm.setBankBit i id₀ b) k).opened = (agmwBank hm k).opened := by
  by_cases hk : k = i <;> simp [agmwBank_setBankBit, hk]

@[simp]
theorem bank_setOpened_bits (hm : HComMulState) (i k : Fin 2) (ids : List ℕ) (v : Bool) :
    (agmwBank (agmwSetBankOpened hm i ids v) k).bits = (agmwBank hm k).bits := by
  by_cases hk : k = i <;> simp [agmwBank_setBankOpened, hk]

@[simp]
theorem bank_setOpened_cap (hm : HComMulState) (i k : Fin 2) (ids : List ℕ) (v : Bool) :
    (agmwBank (agmwSetBankOpened hm i ids v) k).cap = (agmwBank hm k).cap := by
  by_cases hk : k = i <;> simp [agmwBank_setBankOpened, hk]

theorem bank_setOpened_ne (hm : HComMulState) (i k : Fin 2) {ids ids' : List ℕ} (v : Bool)
    (hne : ids' ≠ ids) :
    (agmwBank (agmwSetBankOpened hm i ids v) k).opened ids' = (agmwBank hm k).opened ids' := by
  by_cases hk : k = i <;> simp [agmwBank_setBankOpened, hk, hne]

private theorem mkHM_bank (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (k : Fin 2) :
    agmwBank (mkHM c sS iv f) k =
      { agmwBank sS.hm k with
        bits := fun id =>
          if ((agmwBank sS.hm k).bits id).isSome then some (bhSlotBit c sS iv f k id) else none } :=
  rfl

theorem mkHM_setBankBit {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    {f : ℕ → Bool} {i : Fin 2} {id : ℕ} {b : Bool} (hbit : bhSlotBit c sS iv f i id = b) :
    (mkHM c sS iv f).setBankBit i id b =
      mkHM c { sS with hm := sS.hm.setBankBit i id false } iv f := by
  obtain ⟨hmul, hsb⟩ := bhMul_slot_congr_hm (c := c) (sS := sS) (iv := iv) (f := f)
    (hm' := sS.hm.setBankBit i id false) (fun _ _ _ => by simp) (fun _ => rfl)
  refine hm_ext rfl (fun k => ?_) rfl (fun m => by simp only [mkHM, agmwMulSlots_setBankBit, hmul])
  by_cases hk : k = i
  · subst hk
    simp only [agmwBank_setBankBit, ↓reduceIte, mkHM_bank, hsb]
    exact HComState.ext rfl (funext fun id' => by by_cases he : id' = id <;> simp [he, hbit])
      rfl rfl rfl rfl
  · simp only [agmwBank_setBankBit, hk, ↓reduceIte, mkHM_bank, hsb]

theorem mkHM_setOpened_ne {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool}
    {f : ℕ → Bool} {i : Fin 2} {ids : List ℕ} {v : Bool} (hne : ∀ w r, ids ≠ agmwLinOpen w r) :
    agmwSetBankOpened (mkHM c sS iv f) i ids v =
      mkHM c { sS with hm := agmwSetBankOpened sS.hm i ids v } iv f := by
  obtain ⟨hmul, hsb⟩ := bhMul_slot_congr_hm (c := c) (sS := sS) (iv := iv) (f := f)
    (hm' := agmwSetBankOpened sS.hm i ids v)
    (fun s w r => bank_setOpened_ne sS.hm i s v (hne w r).symm) (fun _ => rfl)
  exact hm_ext rfl (fun k => by by_cases hk : k = i <;>
      simp only [agmwBank_setBankOpened, hk, ↓reduceIte, mkHM_bank, hsb])
    rfl (fun m => by simp only [mkHM, agmwMulSlots_setBankOpened, hmul])

theorem mkHM_simProveAnd (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (i : Fin 2) (a b d : ℕ) :
    agmwSimProveAnd i a b d (mkHM c sS iv f) =
      mkHM c { sS with hm := agmwSimProveAnd i a b d sS.hm } iv f := by
  dsimp only [agmwSimProveAnd]
  change (if sS.hm.hcomAnd.andSlots i d = .idle then _ else _) = _
  split_ifs <;> rfl

theorem mkHM_setMul_same_req (c : ℕ) (sS : AGMWSimState) (iv : ℕ → Fin 2 → Option Bool)
    (f : ℕ → Bool) (mId : ℕ) (sl : MulSlot) (hreq : sl.req 0 = (sS.hm.mulSlots mId).req 0) :
    (mkHM c sS iv f).setMul mId
        { sl with shares := if sl.shares.isSome then some (bhMulShares c sS iv f mId) else none } =
      mkHM c { sS with hm := sS.hm.setMul mId sl } iv f := by
  obtain ⟨hmul, hsb⟩ := bhMul_slot_congr_hm (c := c) (sS := sS) (iv := iv) (f := f)
    (hm' := sS.hm.setMul mId sl) (fun _ _ _ => rfl) (fun m => by
      by_cases hm : m = mId <;> simp [hm, hreq])
  exact hm_ext rfl (fun k => by simp only [agmwBank_setMul, mkHM_bank, hsb]) rfl fun m => by
    by_cases hm : m = mId <;> simp [mkHM, hm, hmul]

theorem mkHM_reqMul {c : ℕ} {sS : AGMWSimState} {iv : ℕ → Fin 2 → Option Bool} {f : ℕ → Bool}
    {i : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hsh_none : (sS.hm.mulSlots mId).shares = none)
    (hout_none : ∀ k, (agmwBank sS.hm k).bits (mulOutSlot mId) = none) :
    ((mkHM c sS iv f).stepInput i (.reqMul mId sp)).2 =
      mkHM c { sS with hm := (sS.hm.stepInput i (.reqMul mId sp)).2 } iv f := by
  dsimp only [HComMulState.stepInput]
  rw [mkHM_cap, mkHM_req]
  split_ifs <;> try rfl
  set sl := { sS.hm.mulSlots mId with req := Function.update (sS.hm.mulSlots mId).req i (some sp) }
  have hmul_ne m (hne : m ≠ mId) :
      bhMulShares c { sS with hm := sS.hm.setMul mId sl } iv f m = bhMulShares c sS iv f m := by
    simp only [bhMulShares, agmwMulSlots_setMul, Function.update_of_ne hne]
    rfl
  refine hm_ext rfl (fun k => HComState.ext rfl (funext fun id => by
      rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩ <;>
        first | rfl
              | by_cases hm : m = mId <;> simp [mkHM_bits, hm, hout_none k, hmul_ne]
              | simp [mkHM_bits]) rfl rfl rfl rfl) rfl fun m => by
    by_cases hm : m = mId
    · simp [mkHM, hm, sl, hsh_none]
    · simp only [mkHM, agmwMulSlots_setMul, Function.update_of_ne hm, hmul_ne m hm]

theorem mkHM_congr_same_wire {c : ℕ} {pt₁ pt₂ : Fin 2 → AGMWPartyState} {hm : HComMulState}
    {iv : ℕ → Fin 2 → Option Bool} {f : ℕ → Bool}
    (hcmd : ∀ k, (pt₁ k).wireCmd = (pt₂ k).wireCmd)
    (hsc : ∀ k, (pt₁ k).shareCommitted = (pt₂ k).shareCommitted)
    (hrd : (pt₁ 0).ready = (pt₂ 0).ready)
    (hos : ∀ k, (pt₁ k).openSent = (pt₂ k).openSent) :
    (∀ k, bhShare c pt₁ iv f k = bhShare c pt₂ iv f k) ∧
      mkHM c ⟨pt₁, hm⟩ iv f = mkHM c ⟨pt₂, hm⟩ iv f := by
  have hacc : bhAcc c pt₁ iv f = bhAcc c pt₂ iv f := by
    simp only [bhAcc, show readyOp pt₁ = readyOp pt₂ from funext fun w => by
      simp [readyOp, hrd, hcmd 0]]
  have hsh k : bhShare c pt₁ iv f k = bhShare c pt₂ iv f k :=
    funext fun w => by simp [bhShare, hsc k, hcmd k, hacc]
  have hmul m : bhMulShares c ⟨pt₁, hm⟩ iv f m = bhMulShares c ⟨pt₂, hm⟩ iv f m := by
    simp only [bhMulShares, bhPad, hacc, hos, hsh]
  exact ⟨hsh, mkHM_congr_bits_mul rfl
    (fun k id _ => by simp only [bhSlotBit, hsh, hcmd, hacc, hmul]) (fun m _ => hmul m)⟩

/-! ### Both-honest ideal-state invariant `Inv` -/

/-- Both-honest invariant on ideal execution states `(sS, sF)`. -/
structure Inv (c : ℕ) (C : Finset (Fin 2)) (sI : AGMWIdealState) : Prop where
  /-- Shadow `fHComMul` corruption set equals `C`. -/
  hm_corrupt : sI.1.hm.corrupt = C
  /-- Both shadow banks have capacity `6 * c + 1`. -/
  hm_cap : ∀ i, (agmwBank sI.1.hm i).cap = 6 * c + 1
  /-- Every committed bit in the shadow `fHComMul` is dummy `false`. -/
  hm_bits_false : ∀ i id b, (agmwBank sI.1.hm i).bits id = some b → b = false
  /-- Every computed share pair in the shadow `fHComMul` is dummy `(false, false)`. -/
  hm_shares_false : ∀ m uv, (sI.1.hm.mulSlots m).shares = some uv → uv = (false, false)
  /-- Ideal `fAuthGMW` capacity equals `c`. -/
  f_cap : sI.2.cap = c
  /-- Every owner-submitted input command has a stored input bit. -/
  f_inVal_some : ∀ i w, sI.2.wireCmd w i = some (.input i) → (sI.2.inputVal w i).isSome = true
  /-- Shadow readiness matches ideal `wires` occupancy for both parties. -/
  f_ready : ∀ i w, (sI.1.party i).ready w = (sI.2.wires w).isSome
  /-- Shadow `opened` occupancy matches ideal `opened` flags. -/
  f_opened : ∀ i w, ((sI.1.party i).opened w).isSome = sI.2.opened w i
  /-- Every ideally opened wire has been delivered. -/
  f_opened_wire : ∀ i w, sI.2.opened w i = true → (sI.2.wires w).isSome = true
  /-- Shadow abort flag matches ideal abort flag. -/
  f_aborted : ∀ i, (sI.1.party i).aborted = sI.2.aborted
  /-- Every ready wire has matching shadow commands and evaluates to its stored ideal bit. -/
  f_ready_eval : ∀ w, (sI.1.party 0).ready w = true →
    ∃ op v, (sI.1.party 0).wireCmd w = some op ∧ (sI.1.party 1).wireCmd w = some op ∧
      sI.2.wires w = some v ∧ sI.2.evalWireOp w op = some v
  /-- Ready wires are in bounds and have committed shares. -/
  p_ready_lt : ∀ i w, (sI.1.party i).ready w = true →
    w < c ∧ (sI.1.party i).shareCommitted w = true
  /-- Share-committed wires have been started. -/
  p_shCom_started : ∀ i w, (sI.1.party i).shareCommitted w = true → (sI.1.party i).started w = true
  /-- Started wires record the ideal wire command and have ready dependencies. -/
  p_started_cmd : ∀ i w, (sI.1.party i).started w = true →
    ∃ op, (sI.1.party i).wireCmd w = some op ∧ sI.2.wireCmd w i = some op ∧
      ∀ u ∈ op.deps, (sI.1.party 0).ready u = true
  /-- Share-committed AND wires have both cross-term shares delivered to party `i`. -/
  p_shCom_and : ∀ i w, (sI.1.party i).shareCommitted w = true →
    ((sI.1.party i).wireCmd w |>.bind agmwAsAnd).isSome = true →
    (sI.1.hm.mulSlots (agmwMulAB w)).delivered i = true ∧
      (sI.1.hm.mulSlots (agmwMulBA w)).delivered i = true
  /-- Started openings come from ready wires with an ideal open vote and committed zero slot. -/
  p_openStarted : ∀ i w r, (sI.1.party i).openStarted w r = true →
    (sI.1.party i).ready w = true ∧ sI.2.openVote w r i = true ∧
      (sI.1.party i).zeroCommitted = true
  /-- Sent openings are by sender `1 - r`, started, and follow delivery of the pad share. -/
  p_openSent : ∀ i w r, (sI.1.party i).openSent w r = true →
    i = 1 - r ∧ (sI.1.party i).openStarted w r = true ∧
      (sI.1.hm.mulSlots (agmwMulPad w r)).delivered i = true
  /-- Padded-share linear opening occupancy equals `openSent`. -/
  p_openLin : ∀ i w r, ((agmwBank sI.1.hm i).opened (agmwLinOpen w r)).isSome =
    (sI.1.party i).openSent w r
  /-- Unified commitment-slot occupancy table. -/
  b_occ : ∀ i id, ((agmwBank sI.1.hm i).bits id).isSome = slotOcc sI.1.party sI.1.hm i id
  /-- Unified multiplication-request table. -/
  m_req : ∀ i m, (sI.1.hm.mulSlots m).req i = mulReq (sI.1.party i) m
  /-- Computed multiplication slots have matching requests from both parties. -/
  m_shares_req : ∀ m, (sI.1.hm.mulSlots m).shares.isSome = true →
    ∃ sp, (sI.1.hm.mulSlots m).req 0 = some sp ∧ (sI.1.hm.mulSlots m).req 1 = some sp
  /-- Committed multiplication outputs imply computed shares. -/
  m_out_shares : ∀ m i, (sI.1.hm.mulSlots m).outCommitted i = true →
    (sI.1.hm.mulSlots m).shares.isSome = true
  /-- Delivered multiplication shares imply both parties' outputs are committed. -/
  m_deliv_out : ∀ m i, (sI.1.hm.mulSlots m).delivered i = true →
    (sI.1.hm.mulSlots m).outCommitted 0 = true ∧ (sI.1.hm.mulSlots m).outCommitted 1 = true
  /-- Acyclic topological depth witness bounded by `readyCard c sI.1.party`. -/
  dag : ∃ depth : ℕ → ℕ,
    (∀ w, (sI.1.party 0).ready w = true → depth w < readyCard c sI.1.party) ∧
    (∀ w op, readyOp sI.1.party w = some op → ∀ u ∈ op.deps, depth u < depth w)

theorem Inv.init (c : ℕ) (C : Finset (Fin 2)) :
    Inv c C (AGMWSimState.init c C, { cap := c }) := by
  refine ⟨rfl, fun _ => rfl, ?_, ?_, rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, fun _ => rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl, fun i id => ?_, fun i m => ?_, ?_, ?_, ?_,
    ⟨fun _ => 0, by simp [AGMWSimState.init], by simp [readyOp, AGMWSimState.init]⟩⟩
  all_goals solve
    | simp [AGMWSimState.init, HComMulState.init, HComAndState.init, HCom2State.init, agmwBank]
    | (rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩ <;>
        simp [AGMWSimState.init, HComMulState.init, HComAndState.init, HCom2State.init, agmwBank,
          isStartedAnd])
    | (rcases mul_cases m with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩ <;>
        simp [AGMWSimState.init, HComMulState.init, mulReq_ab, mulReq_ba, mulReq_pad])

/-! ### Derived properties of `Inv` -/

section Derived

variable {c : ℕ} {C : Finset (Fin 2)} {sI : AGMWIdealState}

theorem Inv.b_zero (hI : Inv c C sI) (i : Fin 2) :
    ((agmwBank sI.1.hm i).bits agmwSlotZero).isSome = (sI.1.party i).zeroCommitted :=
  hI.b_occ i agmwSlotZero

theorem Inv.b_share (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    ((agmwBank sI.1.hm i).bits (agmwSlotShare w)).isSome = (sI.1.party i).shareCommitted w :=
  (hI.b_occ i _).trans (slotOcc_share ..)

theorem Inv.b_locAnd (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    ((agmwBank sI.1.hm i).bits (agmwSlotLocAnd w)).isSome = isStartedAnd (sI.1.party i) w :=
  (hI.b_occ i _).trans (slotOcc_locAnd ..)

theorem Inv.b_mulOut (hI : Inv c C sI) (i : Fin 2) (m : ℕ) :
    ((agmwBank sI.1.hm i).bits (mulOutSlot m)).isSome = (sI.1.hm.mulSlots m).outCommitted i :=
  (hI.b_occ i _).trans (slotOcc_mulOut ..)

theorem Inv.m_req_ab (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    (sI.1.hm.mulSlots (agmwMulAB w)).req i =
      if (sI.1.party i).started w then
        ((sI.1.party i).wireCmd w |>.bind agmwAsAnd).map fun q => agmwSpecAB w q.1 q.2
      else none :=
  (hI.m_req i _).trans (mulReq_ab ..)

theorem Inv.m_req_ba (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    (sI.1.hm.mulSlots (agmwMulBA w)).req i =
      if (sI.1.party i).started w then
        ((sI.1.party i).wireCmd w |>.bind agmwAsAnd).map fun q => agmwSpecBA w q.1 q.2
      else none :=
  (hI.m_req i _).trans (mulReq_ba ..)

theorem Inv.m_req_pad (hI : Inv c C sI) (i : Fin 2) (w : ℕ) (r : Fin 2) :
    (sI.1.hm.mulSlots (agmwMulPad w r)).req i =
      if (sI.1.party i).openStarted w r then some (agmwSpecPad w r) else none :=
  (hI.m_req i _).trans (mulReq_pad ..)

theorem Inv.shares_none_of_req_none (hI : Inv c C sI) {i : Fin 2} {m : ℕ}
    (hr : (sI.1.hm.mulSlots m).req i = none) : (sI.1.hm.mulSlots m).shares = none := by
  cases hs : (sI.1.hm.mulSlots m).shares with
  | none => rfl
  | some uv =>
    obtain ⟨sp, h0, h1⟩ := hI.m_shares_req m (by simp [hs])
    fin_cases i <;> simp_all

theorem Inv.out_none_of_shares_none (hI : Inv c C sI) {m : ℕ}
    (hs : (sI.1.hm.mulSlots m).shares = none) (k : Fin 2) :
    (agmwBank sI.1.hm k).bits (mulOutSlot m) = none := by
  have := hI.b_mulOut k m
  have := hI.m_out_shares m k
  cases hb : (agmwBank sI.1.hm k).bits (mulOutSlot m) <;> grind

theorem Inv.req0_cross_deps (hI : Inv c C sI) {m : ℕ} {sp : MulSpec}
    (hm : m % 4 = 0 ∨ m % 4 = 1) (hr0 : (sI.1.hm.mulSlots m).req 0 = some sp) :
    ∃ a b, sp.idA = agmwSlotShare a ∧ sp.idB = agmwSlotShare b ∧
      (sI.1.party 0).ready a = true ∧ (sI.1.party 0).ready b = true := by
  have h0 := (hI.m_req 0 m).symm.trans hr0
  dsimp only [mulReq] at h0
  rcases hm with hm | hm <;> simp only [hm] at h0 <;>
    (split_ifs at h0 with hst
     obtain ⟨op, hc, _, hd⟩ := hI.p_started_cmd 0 (m / 4) hst
     rw [hc, Option.bind_some, Option.map_eq_some_iff] at h0
     obtain ⟨⟨w₁, w₂⟩, ha, rfl⟩ := h0
     rcases agmwAsAnd_eq_some_iff.mp ha with rfl)
  · exact ⟨w₁, w₂, rfl, rfl, hd w₁ (by simp [AuthGMWWireOp.deps]),
      hd w₂ (by simp [AuthGMWWireOp.deps])⟩
  · exact ⟨w₂, w₁, rfl, rfl, hd w₂ (by simp [AuthGMWWireOp.deps]),
      hd w₁ (by simp [AuthGMWWireOp.deps])⟩

theorem Inv.ready_eq (hI : Inv c C sI) (i : Fin 2) (w : ℕ) :
    (sI.1.party i).ready w = (sI.1.party 0).ready w :=
  (hI.f_ready i w).trans (hI.f_ready 0 w).symm

theorem Inv.not_shCom_of_not_started (hI : Inv c C sI) {i : Fin 2} {w : ℕ}
    (hns : (sI.1.party i).started w = false) : (sI.1.party i).shareCommitted w = false := by
  have := hI.p_shCom_started i w
  grind

theorem Inv.not_ready0_of_not_shCom (hI : Inv c C sI) {i : Fin 2} {w : ℕ}
    (hnsc : (sI.1.party i).shareCommitted w = false) : (sI.1.party 0).ready w = false := by
  have := hI.p_ready_lt i w
  have := hI.ready_eq i w
  grind

theorem Inv.readyOp_isSome (hI : Inv c C sI) (w : ℕ) :
    (readyOp sI.1.party w).isSome = (sI.1.party 0).ready w := by
  have := hI.f_ready_eval w
  grind [readyOp]

theorem Inv.readyOp_closed (hI : Inv c C sI) {w : ℕ} {op : AuthGMWWireOp 2}
    (h : readyOp sI.1.party w = some op) :
    ∀ u ∈ op.deps, (readyOp sI.1.party u).isSome = true := by
  dsimp only [readyOp] at h
  split_ifs at h with hr
  obtain ⟨_, _, _, _⟩ := hI.p_started_cmd 0 w (hI.p_shCom_started 0 w (hI.p_ready_lt 0 w hr).2)
  grind [hI.readyOp_isSome]

private theorem Inv.acc_eq_eval (hI : Inv c C sI) (f : ℕ → Bool) {w : ℕ} {op : AuthGMWWireOp 2}
    (hr : (sI.1.party 0).ready w = true) (hc0 : (sI.1.party 0).wireCmd w = some op) :
    bhAcc c sI.1.party sI.2.inputVal f w =
      (evalShareI sI.2.inputVal f (bhAcc c sI.1.party sI.2.inputVal f) 0 w op,
       evalShareI sI.2.inputVal f (bhAcc c sI.1.party sI.2.inputVal f) 1 w op) := by
  obtain ⟨depth, hlt, hd⟩ := hI.dag
  have hdw : depth w < c := (hlt w hr).trans_le ((Finset.card_filter_le _ _).trans (by simp))
  cases c with
  | zero => omega
  | succ k =>
    have hro : readyOp sI.1.party w = some op := by simp [readyOp, hr, hc0]
    have hstep u (hu : u ∈ op.deps) :=
      readySharesFuel_stable (iv := sI.2.inputVal) (f := f) hd k (k + 1) u
        (by grind [hd w op hro u hu]) (by grind [hd w op hro u hu])
    dsimp only [bhAcc, readySharesFuel]
    rw [hro]
    exact Prod.ext (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)
      (evalShareI_congr rfl hstep fun _ => ⟨rfl, rfl⟩)

theorem Inv.share_of_ready (hI : Inv c C sI) (f : ℕ → Bool) (i : Fin 2) {w : ℕ}
    (hr : (sI.1.party 0).ready w = true) :
    bhShare c sI.1.party sI.2.inputVal f i w =
      agmwPickShare i (bhAcc c sI.1.party sI.2.inputVal f w) := by
  obtain ⟨op, _, hc0, hc1, _⟩ := hI.f_ready_eval w hr
  have hsc := (hI.p_ready_lt i w ((hI.ready_eq i w).trans hr)).2
  simp only [bhShare, hsc, ↓reduceIte, hI.acc_eq_eval f hr hc0]
  fin_cases i <;> simp [hc0, hc1, agmwPickShare]

theorem Inv.mkReal_update_unused (hI : Inv c C sI) (ω : Coins c) {mId : ℕ}
    (hm : mId < 6 * c + 1) (u : Bool) (hnone : (sI.1.hm.mulSlots mId).shares = none) :
    mkReal c sI (Function.update ω ⟨mId, hm⟩ u) = mkReal c sI ω := by
  dsimp only [mkReal]
  set f' := coinAt (Function.update ω ⟨mId, hm⟩ u)
  set f := coinAt ω
  have hf_ne m (hs : (sI.1.hm.mulSlots m).shares.isSome = true) : f' m = f m :=
    coinAt_update_ne ω hm u (by grind)
  have hne_and i w op (hsc : (sI.1.party i).shareCommitted w = true)
      (hc : (sI.1.party i).wireCmd w = some op) (ha : (agmwAsAnd op).isSome = true) :
      f' (agmwMulAB w) = f (agmwMulAB w) ∧ f' (agmwMulBA w) = f (agmwMulBA w) :=
    let ⟨d1, d2⟩ := hI.p_shCom_and i w hsc (by simp [hc, ha])
    ⟨hf_ne _ (hI.m_out_shares _ 0 (hI.m_deliv_out _ i d1).1),
     hf_ne _ (hI.m_out_shares _ 0 (hI.m_deliv_out _ i d2).1)⟩
  have hacc : bhAcc c sI.1.party sI.2.inputVal f' = bhAcc c sI.1.party sI.2.inputVal f :=
    funext fun w => readySharesFuel_congr rfl (fun _ _ _ => rfl) (fun w' op hro ha => by
      dsimp only [readyOp] at hro
      split_ifs at hro with hr
      exact hne_and 0 w' op (hI.p_ready_lt 0 w' hr).2 hro ha) c w
  have hsh i w : bhShare c sI.1.party sI.2.inputVal f' i w =
      bhShare c sI.1.party sI.2.inputVal f i w := by
    dsimp only [bhShare]
    rw [hacc]
    split_ifs with hsc
    · cases hc : (sI.1.party i).wireCmd w with
      | none => rfl
      | some op => exact evalShareI_congr rfl (fun _ _ => rfl) (hne_and i w op hsc hc)
    · rfl
  have hmul m (hs : (sI.1.hm.mulSlots m).shares.isSome = true) :
      bhMulShares c sI.1 sI.2.inputVal f' m = bhMulShares c sI.1 sI.2.inputVal f m := by
    have hfm := hf_ne m hs
    rcases mul_cases m with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩
    · simp only [bhMulShares, show agmwMulAB w % 4 = 0 by grind, hacc, hfm]
    · simp only [bhMulShares, show agmwMulBA w % 4 = 1 by grind, hacc, hfm]
    · simp only [bhMulShares_pad, bhPad, hsh, hfm]
  refine Prod.ext (funext fun i => by simp only [mkParty, funext (hsh i)])
    (mkHM_congr_bits_mul rfl (fun i id hb => by
      rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩
      · rfl
      · simp [hsh]
      · simp [hacc]
      · simp [hmul m (hI.m_out_shares m i (hI.b_mulOut i m ▸ hb))]) hmul)

theorem Inv.mkHM_congr_party {sS sS' : AGMWSimState} {sF : AuthGMWState 2}
    {iv' : ℕ → Fin 2 → Option Bool} (hI : Inv c C (sS, sF)) (f : ℕ → Bool)
    (hhm : sS'.hm = sS.hm)
    (hacc : ∀ u, (sS.party 0).ready u = true →
      bhAcc c sS'.party iv' f u = bhAcc c sS.party sF.inputVal f u)
    (hsh : ∀ i w, (sS.party i).shareCommitted w = true →
      bhShare c sS'.party iv' f i w = bhShare c sS.party sF.inputVal f i w)
    (hcmd : ∀ i w, (sS.party i).started w = true → (sS'.party i).wireCmd w = (sS.party i).wireCmd w)
    (hos : ∀ i w r, (sS'.party i).openSent w r = (sS.party i).openSent w r) :
    mkHM c sS' iv' f = mkHM c sS sF.inputVal f := by
  have hpad w r : bhPad c sS' iv' f w r = bhPad c sS sF.inputVal f w r := by
    dsimp only [bhPad]
    rw [hos, hhm]
    split_ifs with ho <;> try rfl
    exact congrArg (· ^^ _) (hsh _ w
      (hI.p_ready_lt _ w (hI.p_openStarted (1 - r) w r (hI.p_openSent _ w r ho).2.1).1).2)
  have hmul m (hs : (sS.hm.mulSlots m).shares.isSome = true) :
      bhMulShares c sS' iv' f m = bhMulShares c sS sF.inputVal f m := by
    obtain ⟨sp, hr0, _⟩ := hI.m_shares_req m hs
    by_cases hcr : m % 4 = 0 ∨ m % 4 = 1
    · obtain ⟨a, b, ha, hb, hra, hrb⟩ := hI.req0_cross_deps hcr hr0
      rw [bhMulShares_cross c sS' iv' f hcr (hhm ▸ hr0) ha hb,
        bhMulShares_cross c sS sF.inputVal f hcr hr0 ha hb, hacc a hra, hacc b hrb]
    · rcases mul_cases m with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, r, rfl⟩ <;> first | grind | simp [hpad]
  refine (mkHM_congr_bits_mul hhm.symm (fun i id hb => by
    symm
    rcases slot_cases id with rfl | ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨m, rfl⟩
    · rfl
    · simp [hsh i w (hI.b_share i w ▸ hb)]
    · have hst : (sS.party i).started w = true := by grind [isStartedAnd, hI.b_locAnd i w ▸ hb]
      obtain ⟨op, hc, _, hd⟩ := hI.p_started_cmd i w hst
      simp only [bhSlotBit_locAnd, hcmd i w hst]
      rw [hc]
      rcases op with _ | (_ | _ | _ | ⟨w₁, w₂⟩) <;> try rfl
      simp [hacc w₁ (hd w₁ (by simp [AuthGMWWireOp.deps])),
        hacc w₂ (hd w₂ (by simp [AuthGMWWireOp.deps]))]
    · simp [hmul m (hI.m_out_shares m i (hI.b_mulOut i m ▸ hb))])
    (fun m hs => (hmul m hs).symm)).symm

/-! ### Reusable `Inv` frame-preservation builders -/

private theorem Inv.dag_congr (hI : Inv c C sI) {pt' : Fin 2 → AGMWPartyState}
    (hrd : (pt' 0).ready = (sI.1.party 0).ready) (hro : readyOp pt' = readyOp sI.1.party) :
    ∃ depth : ℕ → ℕ,
      (∀ w, (pt' 0).ready w = true → depth w < readyCard c pt') ∧
      (∀ w op, readyOp pt' w = some op → ∀ u ∈ op.deps, depth u < depth w) :=
  let ⟨d, h1, h2⟩ := hI.dag
  ⟨d, fun w hr => (show readyCard c pt' = readyCard c sI.1.party by simp only [readyCard, hrd]) ▸
    h1 w (hrd ▸ hr), fun w op h => h2 w op (hro ▸ h)⟩

theorem Inv.of_setMul {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    (mId : ℕ) (sl : MulSlot)
    (hreq : sl.req = (sS.hm.mulSlots mId).req)
    (hout : sl.outCommitted = (sS.hm.mulSlots mId).outCommitted)
    (hdel_mono : ∀ k, (sS.hm.mulSlots mId).delivered k = true → sl.delivered k = true)
    (hsh_false : ∀ uv, sl.shares = some uv → uv = (false, false))
    (hsh_req : sl.shares.isSome = true → ∃ sp, sl.req 0 = some sp ∧ sl.req 1 = some sp)
    (hout_sh : ∀ k, sl.outCommitted k = true → sl.shares.isSome = true)
    (hdel_out : ∀ k, sl.delivered k = true → sl.outCommitted 0 = true ∧ sl.outCommitted 1 = true) :
    Inv c C ({ sS with hm := sS.hm.setMul mId sl }, sF) :=
  have hd m k (h : (sS.hm.mulSlots m).delivered k = true) :
      ((sS.hm.setMul mId sl).mulSlots m).delivered k = true :=
    if hm : m = mId then hm ▸ by simpa using hdel_mono k (hm ▸ h) else by simpa [hm] using h
  { hI with
    hm_shares_false := fun m uv hs =>
      if hm : m = mId then hsh_false uv (by simpa [hm] using hs)
      else hI.hm_shares_false m uv (by simpa [hm] using hs)
    p_shCom_and := fun k w hs ha =>
      ⟨hd _ k (hI.p_shCom_and k w hs ha).1, hd _ k (hI.p_shCom_and k w hs ha).2⟩
    p_openSent := fun k w r ho =>
      let ⟨a, b, d⟩ := hI.p_openSent k w r ho
      ⟨a, b, hd _ k d⟩
    b_occ := fun k id => by
      have ho m : ((sS.hm.setMul mId sl).mulSlots m).outCommitted =
          (sS.hm.mulSlots m).outCommitted := by by_cases hm : m = mId <;> simp [hm, hout]
      simpa only [agmwBank_setMul, slotOcc, ho] using hI.b_occ k id
    m_req := fun k m => by by_cases hm : m = mId <;> simpa [hm, hreq] using hI.m_req k m
    m_shares_req := fun m hs =>
      if hm : m = mId then hm ▸ by simpa using hsh_req (by simpa [hm] using hs)
      else by simpa [hm] using hI.m_shares_req m (by simpa [hm] using hs)
    m_out_shares := fun m k ho =>
      if hm : m = mId then hm ▸ by simpa using hout_sh k (by simpa [hm] using ho)
      else by simpa [hm] using hI.m_out_shares m k (by simpa [hm] using ho)
    m_deliv_out := fun m k hd' =>
      if hm : m = mId then hm ▸ by simpa using hdel_out k (by simpa [hm] using hd')
      else by simpa [hm] using hI.m_deliv_out m k (by simpa [hm] using hd') }

theorem Inv.of_same_wire {sS sS' : AGMWSimState} {sF sF' : AuthGMWState 2}
    (hI : Inv c C (sS, sF))
    (hcor : sS'.hm.corrupt = sS.hm.corrupt)
    (hcap : ∀ k, (agmwBank sS'.hm k).cap = 6 * c + 1)
    (hbf : ∀ k id b, (agmwBank sS'.hm k).bits id = some b → b = false)
    (hf_cap : sF'.cap = sF.cap) (hf_cmd : sF'.wireCmd = sF.wireCmd)
    (hf_iv : sF'.inputVal = sF.inputVal) (hf_w : sF'.wires = sF.wires)
    (hf_ov : sF'.openVote = sF.openVote)
    (hcmd : ∀ k, (sS'.party k).wireCmd = (sS.party k).wireCmd)
    (hst : ∀ k, (sS'.party k).started = (sS.party k).started)
    (hsc : ∀ k, (sS'.party k).shareCommitted = (sS.party k).shareCommitted)
    (hrd : ∀ k, (sS'.party k).ready = (sS.party k).ready)
    (hms : ∀ m, (sS'.hm.mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
      (sS'.hm.mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted ∧
      (sS'.hm.mulSlots m).delivered = (sS.hm.mulSlots m).delivered)
    (hf_op : ∀ k w, ((sS'.party k).opened w).isSome = sF'.opened w k)
    (hf_opw : ∀ k w, sF'.opened w k = true → (sF'.wires w).isSome = true)
    (hf_ab : ∀ k, (sS'.party k).aborted = sF'.aborted)
    (hp_os : ∀ k w r, (sS'.party k).openStarted w r = true →
      (sS.party k).ready w = true ∧ sF.openVote w r k = true ∧
        (sS'.party k).zeroCommitted = true)
    (hp_sent : ∀ k w r, (sS'.party k).openSent w r = true →
      k = 1 - r ∧ (sS'.party k).openStarted w r = true ∧
        (sS.hm.mulSlots (agmwMulPad w r)).delivered k = true)
    (hp_ol : ∀ k w r, ((agmwBank sS'.hm k).opened (agmwLinOpen w r)).isSome =
      (sS'.party k).openSent w r)
    (hb_occ : ∀ k id, ((agmwBank sS'.hm k).bits id).isSome = slotOcc sS'.party sS'.hm k id)
    (hm_req : ∀ k m, (sS'.hm.mulSlots m).req k = mulReq (sS'.party k) m)
    (hm_sr : ∀ m, (sS.hm.mulSlots m).shares.isSome = true →
      ∃ sp, (sS'.hm.mulSlots m).req 0 = some sp ∧ (sS'.hm.mulSlots m).req 1 = some sp) :
    Inv c C (sS', sF') :=
  { hm_corrupt := hcor.trans hI.hm_corrupt, hm_cap := hcap, hm_bits_false := hbf
    hm_shares_false := fun m uv hs => hI.hm_shares_false m uv ((hms m).1 ▸ hs)
    f_cap := hf_cap.trans hI.f_cap
    f_inVal_some := fun k w h => hf_iv.symm ▸ hI.f_inVal_some k w (hf_cmd ▸ h)
    f_ready := fun k w => by
      rw [hrd k, hf_w]
      exact hI.f_ready k w
    f_opened := hf_op, f_opened_wire := hf_opw, f_aborted := hf_ab
    f_ready_eval := fun w hr =>
      let ⟨op, v, c0, c1, hv, hev⟩ := hI.f_ready_eval w (hrd 0 ▸ hr)
      ⟨op, v, (hcmd 0).symm ▸ c0, (hcmd 1).symm ▸ c1, hf_w.symm ▸ hv,
        by rcases op with _ | (_ | _ | _ | _) <;>
          simpa [AuthGMWState.evalWireOp, hf_iv, hf_w] using hev⟩
    p_ready_lt := fun k w hr => hsc k ▸ hI.p_ready_lt k w (hrd k ▸ hr)
    p_shCom_started := fun k w hs => hst k ▸ hI.p_shCom_started k w (hsc k ▸ hs)
    p_started_cmd := fun k w hs =>
      (hcmd k).symm ▸ hf_cmd.symm ▸ (hrd 0).symm ▸ hI.p_started_cmd k w (hst k ▸ hs)
    p_shCom_and := fun k w hs ha =>
      (hms _).2.2.symm ▸ (hms _).2.2.symm ▸ hI.p_shCom_and k w (hsc k ▸ hs) (hcmd k ▸ ha)
    p_openStarted := fun k w r ho => (hrd k).symm ▸ hf_ov.symm ▸ hp_os k w r ho
    p_openSent := fun k w r ho => (hms _).2.2.symm ▸ hp_sent k w r ho
    p_openLin := hp_ol, b_occ := hb_occ, m_req := hm_req
    m_shares_req := fun m hs => hm_sr m ((hms m).1 ▸ hs)
    m_out_shares := fun m k ho => (hms m).1.symm ▸ hI.m_out_shares m k ((hms m).2.1 ▸ ho)
    m_deliv_out := fun m k hd => (hms m).2.1.symm ▸ hI.m_deliv_out m k ((hms m).2.2 ▸ hd)
    dag := hI.dag_congr (hrd 0) (funext fun w => by simp [readyOp, hrd 0, hcmd 0]) }

theorem Inv.of_upd_wire {sS : AGMWSimState} {sF : AuthGMWState 2} (hI : Inv c C (sS, sF))
    {i : Fin 2} {p' : AGMWPartyState} {hm' : HComMulState} {w : ℕ}
    (hnr0 : (sS.party 0).ready w = false)
    (hcor : hm'.corrupt = sS.hm.corrupt)
    (hcap : ∀ k, (agmwBank hm' k).cap = 6 * c + 1)
    (hbf : ∀ k id b, (agmwBank hm' k).bits id = some b → b = false)
    (hol : ∀ k w' r, (agmwBank hm' k).opened (agmwLinOpen w' r) =
      (agmwBank sS.hm k).opened (agmwLinOpen w' r))
    (hms : ∀ m, (hm'.mulSlots m).shares = (sS.hm.mulSlots m).shares ∧
      (hm'.mulSlots m).outCommitted = (sS.hm.mulSlots m).outCommitted ∧
      (hm'.mulSlots m).delivered = (sS.hm.mulSlots m).delivered)
    (hrd : p'.ready = (sS.party i).ready) (hop : p'.opened = (sS.party i).opened)
    (hab : p'.aborted = (sS.party i).aborted) (hz : p'.zeroCommitted = (sS.party i).zeroCommitted)
    (hos : p'.openStarted = (sS.party i).openStarted)
    (hsent : p'.openSent = (sS.party i).openSent)
    (hcmd_ne : ∀ w', w' ≠ w → p'.wireCmd w' = (sS.party i).wireCmd w')
    (hst_ne : ∀ w', w' ≠ w → p'.started w' = (sS.party i).started w')
    (hsc_ne : ∀ w', w' ≠ w → p'.shareCommitted w' = (sS.party i).shareCommitted w')
    (hw_sc_st : p'.shareCommitted w = true → p'.started w = true)
    (hw_st_cmd : p'.started w = true → ∃ op, p'.wireCmd w = some op ∧
      sF.wireCmd w i = some op ∧ ∀ u ∈ op.deps, (sS.party 0).ready u = true)
    (hw_sc_and : p'.shareCommitted w = true → ((p'.wireCmd w).bind agmwAsAnd).isSome = true →
      (sS.hm.mulSlots (agmwMulAB w)).delivered i = true ∧
        (sS.hm.mulSlots (agmwMulBA w)).delivered i = true)
    (hb_occ : ∀ k id, ((agmwBank hm' k).bits id).isSome =
      slotOcc (Function.update sS.party i p') hm' k id)
    (hm_req : ∀ k m, (hm'.mulSlots m).req k = mulReq (Function.update sS.party i p' k) m)
    (hm_sr : ∀ m, (sS.hm.mulSlots m).shares.isSome = true →
      ∃ sp, (hm'.mulSlots m).req 0 = some sp ∧ (hm'.mulSlots m).req 1 = some sp) :
    Inv c C (⟨Function.update sS.party i p', hm'⟩, sF) := by
  let pt' := Function.update sS.party i p'
  have u_rd k : (pt' k).ready = (sS.party k).ready := by grind [Function.update_apply]
  have u_cmd_ne k w' (h : w' ≠ w) : (pt' k).wireCmd w' = (sS.party k).wireCmd w' := by
    grind [Function.update_apply]
  have hro : readyOp pt' = readyOp sS.party := funext fun w' => by
    by_cases hw' : w' = w <;> simp [readyOp, u_rd 0, hw', hnr0, u_cmd_ne 0]
  refine
    { hm_corrupt := hcor.trans hI.hm_corrupt, hm_cap := hcap, hm_bits_false := hbf
      hm_shares_false := fun m uv hs => hI.hm_shares_false m uv ((hms m).1 ▸ hs)
      f_cap := hI.f_cap, f_inVal_some := hI.f_inVal_some
      f_ready := fun k w' => u_rd k ▸ hI.f_ready k w'
      f_opened := fun k w' => by grind [Function.update_apply, hI.f_opened k w']
      f_opened_wire := hI.f_opened_wire
      f_aborted := fun k => by grind [Function.update_apply, hI.f_aborted k]
      f_ready_eval := fun w' hr => by
        have hw' : w' ≠ w := by grind [u_rd 0 ▸ hr]
        change ∃ op v, (pt' 0).wireCmd w' = some op ∧ (pt' 1).wireCmd w' = some op ∧ _ ∧ _
        simpa only [u_cmd_ne 0 w' hw', u_cmd_ne 1 w' hw'] using hI.f_ready_eval w' (u_rd 0 ▸ hr)
      p_ready_lt := fun k w' hr => by
        have := hI.p_ready_lt k w'
        have := hI.ready_eq k w'
        grind [Function.update_apply]
      p_shCom_started := fun k w' hs => by
        have := hI.p_shCom_started k w'
        grind [Function.update_apply]
      p_started_cmd := fun k w' hs => by
        change ∃ op, (pt' k).wireCmd w' = some op ∧ sF.wireCmd w' k = some op ∧
          ∀ u ∈ op.deps, (pt' 0).ready u = true
        rw [u_rd 0]
        by_cases h : k = i ∧ w' = w
        · rcases h with ⟨rfl, rfl⟩
          simpa [pt'] using hw_st_cmd (by simpa [pt'] using hs)
        · obtain ⟨op, hc, hfc, hd⟩ := hI.p_started_cmd k w' (by grind [Function.update_apply])
          exact ⟨op, by grind [Function.update_apply], hfc, hd⟩
      p_shCom_and := fun k w' hs ha => by
        have := hI.p_shCom_and k w'
        have := (hms (agmwMulAB w')).2.2
        have := (hms (agmwMulBA w')).2.2
        grind [Function.update_apply]
      p_openStarted := fun k w' r ho => by
        have := hI.p_openStarted k w' r
        grind [Function.update_apply]
      p_openSent := fun k w' r ho => by
        have := hI.p_openSent k w' r
        have := (hms (agmwMulPad w' r)).2.2
        grind [Function.update_apply]
      p_openLin := fun k w' r => by grind [Function.update_apply, hI.p_openLin k w' r]
      b_occ := hb_occ, m_req := hm_req
      m_shares_req := fun m hs => hm_sr m ((hms m).1 ▸ hs)
      m_out_shares := fun m k ho => (hms m).1.symm ▸ hI.m_out_shares m k ((hms m).2.1 ▸ ho)
      m_deliv_out := fun m k hd => (hms m).2.1.symm ▸ hI.m_deliv_out m k ((hms m).2.2 ▸ hd)
      dag := hI.dag_congr (u_rd 0) hro }

end Derived

/-! ### Single-step kernel-intertwining predicate and deterministic constructors -/

/-- Single-step kernel-intertwining and invariant-preservation obligation at query `q` and ideal
state `sI`. -/
def StepOK (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × AuthGMWInput 2) ⊕ AGMWRealQ) (sI : AGMWIdealState) : Prop :=
  ((kernel (cap κ) sI).bind (fun t => Machine.closeEval
      (((corruptRouter C (authGMW2Protocol cap κ C)).handle q).run t)) =
    (Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle q).run sI)).bind
      fun y => (kernel (cap κ) y.2).map (y.1, ·)) ∧
  (∀ y ∈ (Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle q).run sI)).support,
    Inv (cap κ) C y.2)

theorem stepOK_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × AuthGMWInput 2) ⊕ AGMWRealQ} {sI sI' : AGMWIdealState}
    {r : execSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR q}
    (hId : Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle q).run sI) =
      PMF.pure (r, sI'))
    (hR : ∀ ω : Coins (cap κ), Machine.closeEval
      (((corruptRouter C (authGMW2Protocol cap κ C)).handle q).run (mkReal (cap κ) sI ω)) =
      PMF.pure (r, mkReal (cap κ) sI' ω))
    (hInv' : Inv (cap κ) C sI') : StepOK cap κ C q sI :=
  ⟨((PMF.bind_map (PMF.uniformOfFintype _) (mkReal (cap κ) sI)
      (fun t =>
        Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle q).run t))).trans
      (congrArg (PMF.bind _) (funext hR))).trans
      (((congrFun (congrArg PMF.bind hId) (fun y => (kernel (cap κ) y.2).map (y.1, ·))).trans
        (PMF.pure_bind _ _)).trans (PMF.map_comp _ _ _)).symm,
   fun _ hy => by
     rw [hId] at hy
     supp_cases hy
     exact hInv'⟩

theorem stepOK_net_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : AGMWNetQ} {sS sS' : AGMWSimState} {sF sF' : AuthGMWState 2}
    (hrun : agmwSimRun cap C (agmwSimNet (cap κ) C q sS) sF = PMF.pure (sS', sF'))
    (hR : ∀ ω : Coins (cap κ),
      agmwRealNetStep (cap κ) C q (mkParty (cap κ) sS.party sF (coinAt ω))
        (mkHM (cap κ) sS sF.inputVal (coinAt ω)) = mkReal (cap κ) (sS', sF') ω)
    (hInv' : Inv (cap κ) C (sS', sF')) :
    StepOK cap κ C (.inr (.inr (.inl q))) (sS, sF) :=
  stepOK_det (r := .inr (.inl .ack))
    ((closeEval_authGMW2Ideal_net cap κ C q sS sF).trans (by rw [hrun, PMF.pure_map]))
    (fun ω => (closeEval_authGMW2Real_net cap κ C q _ _).trans (by rw [hR ω]))
    hInv'

theorem stepOK_back_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {bq : HComMulBackdoor} {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hR : ∀ ω : Coins (cap κ), (mkHM (cap κ) sS sF.inputVal (coinAt ω)).stepBackdoor bq =
      pure ((agmwSimStepBackdoor bq sS.hm).1,
        mkHM (cap κ) { sS with hm := (agmwSimStepBackdoor bq sS.hm).2 } sF.inputVal (coinAt ω)))
    (hInv' : Inv (cap κ) C ({ sS with hm := (agmwSimStepBackdoor bq sS.hm).2 }, sF)) :
    StepOK cap κ C (.inr (.inr (.inr (.inr bq)))) (sS, sF) :=
  stepOK_det (r := .inr (.inr (.inr (agmwSimStepBackdoor bq sS.hm).1)))
    ((closeEval_authGMW2Ideal_subNet cap κ C (.inr bq) sS sF).trans rfl)
    (fun ω => (closeEval_authGMW2Real_subNet_inr cap κ C bq _ _).trans (by
      rw [hR ω]
      simp only [pmf_norm]
      rfl))
    hInv'

theorem stepOK_back_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {bq : HComMulBackdoor} {sS : AGMWSimState} {sF : AuthGMWState 2}
    (hI : Inv (cap κ) C (sS, sF))
    (hS : agmwSimStepBackdoor bq sS.hm = (.ack, sS.hm))
    (hR : ∀ ω : Coins (cap κ), (mkHM (cap κ) sS sF.inputVal (coinAt ω)).stepBackdoor bq =
      pure (.ack, mkHM (cap κ) sS sF.inputVal (coinAt ω))) :
    StepOK cap κ C (.inr (.inr (.inr (.inr bq)))) (sS, sF) :=
  stepOK_back_det (fun ω => hS ▸ hR ω) (hS ▸ hI)

/-- `StepOK` constructor when the ideal step is deterministic `(r, sI')` and the real step samples
one uniform coin into slot `idx` of `ω`. -/
theorem stepOK_coin_sample {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × AuthGMWInput 2) ⊕ AGMWRealQ} {sI sI' : AGMWIdealState}
    {r : execSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR q}
    (idx : Fin (6 * cap κ + 1))
    (hId : Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle q).run sI) =
      PMF.pure (r, sI'))
    (hR : ∀ ω : Coins (cap κ), Machine.closeEval
      (((corruptRouter C (authGMW2Protocol cap κ C)).handle q).run (mkReal (cap κ) sI ω)) =
      (PMF.uniformOfFintype Bool).bind fun u =>
        PMF.pure (r, mkReal (cap κ) sI' (Function.update ω idx u)))
    (hInv' : Inv (cap κ) C sI') : StepOK cap κ C q sI :=
  ⟨((PMF.bind_map (PMF.uniformOfFintype _) (mkReal (cap κ) sI)
      (fun t =>
        Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle q).run t))).trans
      (congrArg (PMF.bind _) (funext hR))).trans
      (((congrFun (congrArg PMF.bind hId) (fun y => (kernel (cap κ) y.2).map (y.1, ·))).trans
        (PMF.pure_bind _ _)).trans <|
        (PMF.map_comp _ _ _).trans <|
          (Cslib.Probability.PMF.bind_uniformOfFintype_update (ι := Fin (6 * cap κ + 1))
            (γ := Bool) idx fun ω => PMF.pure (r, mkReal (cap κ) sI' ω)).trans
            (PMF.bind_comm _ _ _)).symm,
   fun _ hy => by
     rw [hId] at hy
     supp_cases hy
     exact hInv'⟩

end Cslib.Crypto.Protocols.UC.AuthGMW2BH
