/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpSwarBTree
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.StorageNode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg

/-!
# Bitstream-Backed SWAR Inner Storage Tables on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.2 and 5.6,
`arXiv:2310.20536v1`). Compiles the inner-node `StorageTable` (`2 ≤ ℓ < depth`, metadata-payload
separation) into parameter-free `Memory.Prog` subroutines (`innerLocateGenProg`,
`innerQueryGenProg`, `innerOverwriteGenProg`, `innerReplaceGenProg`, `innerClearMetaGenProg`,
`innerWriteSlotGenProg`) backed by `InnerStorageWait.swarFindEqGenProg`, `SuccinctWhpSwarProg`, and
`Bitstream`, with `Memory.FramedTriple` (`cost ≤ 16`) and `Realizes .exact` certificates.

## Main definitions

* `InnerTableEnv`, `encInnerTableEnv`, `innerMetaBits`, `innerSlotBits`, `innerPayloadBits`:
  `8`-word environment and bitstream slice dimensions for inner storage tables.
* `InnerTableMetaRep`, `InnerTableRep`: pure bitstream representation invariants for
  `StorageTableMeta` and `StorageTable`.
* `InnerWriteSlotArgs`, `encInnerWriteSlotArgs`, `InnerReplaceArgs`, `encInnerReplaceArgs`:
  `4`-word argument records for slot-write and key-replacement subroutines.
* `innerLocateGenProg`, `innerQueryGenProg`, `innerOverwriteGenProg`, `innerReplaceGenProg`,
  `innerClearMetaGenProg`, `innerWriteSlotGenProg`: parameter-free `O(1)` inner-table operations.
* `InnerLocatePre`, `InnerQueryPre`, `InnerWriteSlotPre`, `InnerReplacePre`,
  `InnerClearMetaPre`: Word-RAM realization safety preconditions (`InnerQueryPre` is shared by
  `innerQueryGenProg` and `innerOverwriteGenProg`).

## Main results

* `InnerTableMetaRep.congr`, `InnerTableRep.congr`: bitstream slice congruences.
* `InnerTableMetaRep.swarFindEqPre`, `swarFindEq_inner_eq_some`, `swarFindEq_inner_iff_mem_dom`,
  `swarFindEq_inner_eq_zero_iff`: `O(1)` SWAR lane-lookup bridge over `InnerTableMetaRep`
  matching `StorageTableMeta.locateSlot` and `k ∈ tm.dom`.
* `innerLocate_framedTriple`, `innerQuery_framedTriple`, `innerOverwrite_framedTriple`,
  `innerReplace_framedTriple`, `innerClearMeta_framedTriple`, `innerWriteSlot_framedTriple`:
  `Memory.FramedTriple` correctness, frontier preservation, and disjoint-bitstream framing.
* `realizes_innerLocateGen`, `realizes_innerQueryGen`, `realizes_innerOverwriteGen`,
  `realizes_innerReplaceGen`, `realizes_innerClearMetaGen`, `realizes_innerWriteSlotGen`:
  uniform parameter-free `Realizes .exact` certificates.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait

/-! ## Section 1: Environment, offsets, and representation invariants -/

/-- Runtime environment for an inner node's separated `StorageTableMeta` word and `(quot, val)`
payload slots (`2 ≤ ℓ < depth`, Section 5.6). -/
structure InnerTableEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Bit offset of the single-word SWAR `metaWord` (`cap * (idBits + 4)` bits). -/
  metaBitOff : ℕ
  /-- Bit offset of the `cap`-slot `(quot, val)` payload array. -/
  payloadBitOff : ℕ
  /-- Slot capacity `m = P.tableCap ℓ`. -/
  cap : ℕ
  /-- Active-ID bit width `I = P.idBits ℓ`. -/
  idBits : ℕ
  /-- Quotient bit width `Nat.clog 2 (P.quotUniv ℓ)`. -/
  quotBits : ℕ
  /-- Value bit width `Nat.clog 2 P.valBound` (`0` when `V = 1`). -/
  valBits : ℕ
  deriving DecidableEq

/-- Faithful `8`-word encoding of `InnerTableEnv`. -/
word_enc_structure encInnerTableEnv : InnerTableEnv where
  w : wordWords, streamBase : wordWords, metaBitOff : wordWords, payloadBitOff : wordWords,
  cap : wordWords, idBits : wordWords, quotBits : wordWords, valBits : wordWords

instance : WordEncoding InnerTableEnv := ⟨8, encInnerTableEnv⟩

/-- Bit width `cap * (idBits + 4)` of the SWAR `metaWord`. -/
@[expose] def innerMetaBits (e : InnerTableEnv) : ℕ :=
  e.cap * (e.idBits + 4)

/-- Bit width `quotBits + valBits` of one payload slot. -/
@[expose] def innerSlotBits (e : InnerTableEnv) : ℕ :=
  e.quotBits + e.valBits

/-- Total bit width `cap * (quotBits + valBits)` of the payload array. -/
@[expose] def innerPayloadBits (e : InnerTableEnv) : ℕ :=
  e.cap * innerSlotBits e

/-- Pure representation invariant for `StorageTableMeta` stored as a single SWAR word `metaWord`
at `e.metaBitOff` (`0` for `none`, `k.val + 1` for `some k`). -/
structure InnerTableMetaRep (e : InnerTableEnv)
    (tm : StorageTableMeta e.idBits e.cap) (mem : ℕ → ℕ) : Prop where
  /-- Table capacity fits inside `2 ^ (idBits + 4)` SWAR lane indices. -/
  cap_le_pow : e.cap ≤ 2 ^ (e.idBits + 4)
  /-- Single-lane bit width `idBits + 4` fits in one machine word. -/
  id_le_w : e.idBits + 4 ≤ e.w
  /-- Double `metaWord` capacity fits in one machine word (`2 * cap * (idBits + 4) ≤ w`). -/
  two_cap_le_w : 2 * e.cap * (e.idBits + 4) ≤ e.w
  /-- Each lane `i` encodes `tm.slots i` as `0` (`none`) or `k.val + 1` (`some k`). -/
  lane_eq : ∀ i : Fin e.cap,
    laneGet (e.idBits + 4)
      (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem) i.val =
      (tm.slots i).elim 0 (fun k => k.val + 1)

/-- Pure representation invariant for a complete inner `StorageTable` (`metaWord` at `e.metaBitOff`
plus `(quot, val)` slots at `e.payloadBitOff`). -/
structure InnerTableRep (e : InnerTableEnv) (Q V : ℕ)
    (tbl : StorageTable e.idBits e.cap Q V) (mem : ℕ → ℕ) : Prop where
  /-- Representation of the separated slot-metadata word. -/
  metaRep : InnerTableMetaRep e tbl.tableMeta mem
  /-- Quotient bound fits in `quotBits`. -/
  quot_lt_pow : Q ≤ 2 ^ e.quotBits
  /-- Value bound fits in `valBits`. -/
  val_lt_pow : V ≤ 2 ^ e.valBits
  /-- Quotient field fits in one machine word. -/
  quotBits_le_w : e.quotBits ≤ e.w
  /-- Value field fits in one machine word. -/
  valBits_le_w : e.valBits ≤ e.w
  /-- Metadata and payload bit slices are disjoint. -/
  disjoint_meta_payload :
    e.metaBitOff + innerMetaBits e ≤ e.payloadBitOff ∨
      e.payloadBitOff + innerPayloadBits e ≤ e.metaBitOff
  /-- Active slot `i` stores `(tbl.payload i).1` in its `quotBits` slice. -/
  quot_eq : ∀ i : Fin e.cap, (tbl.tableMeta.slots i).isSome →
    readBitsAt e.streamBase (e.payloadBitOff + i.val * innerSlotBits e) e.quotBits e.w mem =
      (tbl.payload i).1.val
  /-- Active slot `i` stores `(tbl.payload i).2` in its `valBits` slice. -/
  val_eq : ∀ i : Fin e.cap, (tbl.tableMeta.slots i).isSome →
    readBitsAt e.streamBase (e.payloadBitOff + i.val * innerSlotBits e + e.quotBits)
      e.valBits e.w mem = (tbl.payload i).2.val

/-- Bitstream slice congruence for `InnerTableMetaRep`, transferring representation across any
environments `e₀`, `e₁` with `e₀.w ≤ e₁.w` and equal `idBits` and `cap` whose `innerMetaBits`
slices agree. -/
theorem InnerTableMetaRep.congr {e₀ e₁ : InnerTableEnv}
    {tm : StorageTableMeta e₀.idBits e₀.cap} {mem₀ mem₁ : ℕ → ℕ}
    (hw : e₀.w ≤ e₁.w) (hid : e₁.idBits = e₀.idBits) (hcap : e₁.cap = e₀.cap)
    (h : InnerTableMetaRep e₀ tm mem₀)
    (hm : readBitsAt e₁.streamBase e₁.metaBitOff (innerMetaBits e₁) e₁.w mem₁ =
      readBitsAt e₀.streamBase e₀.metaBitOff (innerMetaBits e₀) e₀.w mem₀) :
    InnerTableMetaRep e₁ (hcap ▸ hid ▸ tm) mem₁ := by
  rcases e₀, e₁ with ⟨⟨_, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _⟩⟩
  cases hid
  cases hcap
  exact ⟨h.cap_le_pow, h.id_le_w.trans hw, h.two_cap_le_w.trans hw, fun i => hm ▸ h.lane_eq i⟩

private theorem inner_slot_pay_le {e : InnerTableEnv} {i : ℕ} (hi : i < e.cap) :
    e.payloadBitOff + i * (e.quotBits + e.valBits) + e.quotBits + e.valBits ≤
      e.payloadBitOff + innerPayloadBits e := by
  simpa only [Nat.add_assoc, innerSlotBits, innerPayloadBits, ← Nat.succ_mul] using
    Nat.add_le_add_left (Nat.mul_le_mul_right (innerSlotBits e) hi) e.payloadBitOff

/-- Bitstream slice congruence for `InnerTableRep`. -/
theorem InnerTableRep.congr {e : InnerTableEnv} {Q V : ℕ}
    {tbl : StorageTable e.idBits e.cap Q V} {mem mem' : ℕ → ℕ}
    (h : InnerTableRep e Q V tbl mem)
    (hm : readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem' =
      readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem)
    (hp : ∀ off width, e.payloadBitOff ≤ off → off + width ≤ e.payloadBitOff + innerPayloadBits e →
      readBitsAt e.streamBase off width e.w mem' =
        readBitsAt e.streamBase off width e.w mem) :
    InnerTableRep e Q V tbl mem' :=
  { h with
    metaRep := h.metaRep.congr le_rfl rfl rfl hm
    quot_eq := fun i hi => (hp _ _ (Nat.le_add_right _ _)
      ((Nat.le_add_right _ _).trans (inner_slot_pay_le i.isLt))).trans (h.quot_eq i hi)
    val_eq := fun i hi => (hp _ _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (inner_slot_pay_le i.isLt)).trans (h.val_eq i hi) }

private theorem InnerTableMetaRep.w_pos {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ} (hm : InnerTableMetaRep e tm mem) :
    0 < e.w :=
  lt_of_lt_of_le (Nat.add_pos_right _ (by decide)) hm.id_le_w

private theorem InnerTableMetaRep.metaBits_lt_w {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ} (hm : InnerTableMetaRep e tm mem) :
    e.cap * (e.idBits + 4) < e.w := by
  have h2 : 2 * (e.cap * (e.idBits + 4)) ≤ e.w := Nat.mul_assoc 2 _ _ ▸ hm.two_cap_le_w
  have := hm.id_le_w
  omega

private theorem succ_lt_pow_add {k n d : ℕ} (hk : k < 2 ^ n) (hd : 1 ≤ d) :
    k + 1 < 2 ^ (n + d) := by
  have := Nat.pow_add 2 n d ▸ Nat.mul_le_mul_left (2 ^ n) (Nat.pow_le_pow_right Nat.two_pos hd)
  omega

private theorem inner_meta_lanes_lt {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) :
    ∀ j < e.cap,
      laneGet (e.idBits + 4)
        (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem) j <
        2 ^ (e.idBits + 2) := fun j hj => by
  rw [hm.lane_eq ⟨j, hj⟩]
  rcases tm.slots ⟨j, hj⟩ with _ | k
  · exact Nat.two_pow_pos _
  · exact succ_lt_pow_add k.isLt (Nat.le_succ 1)

private theorem inner_meta_slot_of_lane_eq {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) {k : Fin (2 ^ e.idBits)} {j : Fin e.cap}
    (hl : laneGet (e.idBits + 4)
      (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem) j.val = k.val + 1) :
    tm.slots j = some k := by
  rw [hm.lane_eq j] at hl
  generalize tm.slots j = o at hl ⊢
  rcases o with _ | kj
  · exact absurd hl (Nat.succ_ne_zero _).symm
  · exact congrArg some (Fin.ext (Nat.succ.inj hl))

/-- Derive `SwarFindEqPre` directly from `InnerTableMetaRep` for `O(1)` (`cost = 0`) inner
membership lookup via `swarFindEqGenProg`. -/
theorem InnerTableMetaRep.swarFindEqPre {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {s : Memory.State} (hm : InnerTableMetaRep e tm s.mem)
    (k : Fin (2 ^ e.idBits)) :
    SwarFindEqPre e.w
      ⟨e.idBits + 2, e.cap, k.val + 1,
        readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w s.mem⟩ s :=
  ⟨hm.two_cap_le_w, succ_lt_pow_add k.isLt (Nat.le_succ 1),
    readBitsAt_lt _ _ _ _ _, inner_meta_lanes_lt hm⟩

/-- Exact correspondence between `swarFindEq` over `InnerTableMetaRep` and
`StorageTableMeta.locateSlot`. -/
theorem swarFindEq_inner_eq_some {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) (k : Fin (2 ^ e.idBits)) :
    swarFindEq (e.idBits + 2) e.cap (k.val + 1)
        (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem) =
      match tm.locateSlot k with
      | none => (0, 0)
      | some i => (1, i.val) := by
  have hfe := swarFindEq_spec (Nat.add_assoc e.idBits 2 2 ▸ hm.cap_le_pow)
    (succ_lt_pow_add k.isLt (Nat.le_succ 1)) (readBitsAt_lt _ _ _ _ _) (inner_meta_lanes_lt hm)
    fun i hi j hj hli hlj => congrArg Fin.val (tm.inj_slots ⟨i, hi⟩ ⟨j, hj⟩ k
      (inner_meta_slot_of_lane_eq hm hli) (inner_meta_slot_of_lane_eq hm hlj))
  cases hloc : tm.locateSlot k with
  | none =>
    exact hfe.2 fun j hj hlane =>
      nomatch hloc.symm.trans ((tm.locateSlot_eq_some_iff k ⟨j, hj⟩).mpr
        (inner_meta_slot_of_lane_eq hm hlane))
  | some i₀ =>
    exact hfe.1 i₀.val i₀.isLt ((hm.lane_eq i₀).trans
      (congrArg (Option.elim · 0 (·.val + 1)) ((tm.locateSlot_eq_some_iff k i₀).mp hloc)))

/-- Exact SWAR membership iff: `(swarFindEq ...).1 = 1 ↔ k ∈ tm.dom`. -/
theorem swarFindEq_inner_iff_mem_dom {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) (k : Fin (2 ^ e.idBits)) :
    (swarFindEq (e.idBits + 2) e.cap (k.val + 1)
      (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem)).1 = 1 ↔
      k ∈ tm.dom := by
  rw [swarFindEq_inner_eq_some hm k, ← tm.isSome_locateSlot_iff k]
  cases tm.locateSlot k <;> simp only [Option.isSome_none, Option.isSome_some, zero_ne_one,
    Bool.false_eq_true]

/-- Exact SWAR non-membership iff: `(swarFindEq ...).1 = 0 ↔ k ∉ tm.dom`. -/
theorem swarFindEq_inner_eq_zero_iff {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {mem : ℕ → ℕ}
    (hm : InnerTableMetaRep e tm mem) (k : Fin (2 ^ e.idBits)) :
    (swarFindEq (e.idBits + 2) e.cap (k.val + 1)
      (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) e.w mem)).1 = 0 ↔
      k ∉ tm.dom := by
  rw [swarFindEq_inner_eq_some hm k, ← tm.isSome_locateSlot_iff k]
  cases tm.locateSlot k <;> simp only [Option.isSome_none, Option.isSome_some, one_ne_zero,
    Bool.false_eq_true, not_false_eq_true, not_true_eq_false]

/-! ## Section 2: Inner `StorageTable` programs and `FramedTriple` / `Realizes` certificates -/

/-- Parameter-free `Memory.Prog` metadata-only slot locator `(e, k) ↦ (found, slotIdx)`
(`StorageTableMeta.locateSlot`). -/
def innerLocateGenProg : (InnerTableEnv × ℕ) → Memory.Prog (ℕ × ℕ)
  | (e, k) => do
    let metaWord ← readBitsAtGenProg ⟨e.streamBase, e.metaBitOff, e.cap * (e.idBits + 4), e.w⟩
    swarFindEqGenProg ⟨e.idBits + 2, e.cap, k + 1, metaWord⟩

/-- Safety precondition for `innerLocateGenProg`. -/
@[expose] def InnerLocatePre (w : ℕ) : (InnerTableEnv × ℕ) → Memory.State → Prop
  | (e, k), s =>
    ∃ (totalBits : ℕ) (tm : StorageTableMeta e.idBits e.cap),
      e.w = w ∧ k < 2 ^ e.idBits ∧ InnerTableMetaRep e tm s.mem ∧
      e.metaBitOff < totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `innerLocateGenProg`, proving cost `≤ 2`, read-only
frame (`∅`), and exact agreement with `StorageTableMeta.locateSlot`. -/
theorem innerLocate_framedTriple {w totalBits : ℕ} {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {s : Memory.State}
    (hew : e.w = w) (hm : InnerTableMetaRep e tm s.mem)
    (hmbd : e.metaBitOff < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (k : Fin (2 ^ e.idBits)) :
    Memory.FramedTriple w s (innerLocateGenProg (e, k.val)) 2 ∅ fun out t =>
      t = s ∧ match tm.locateSlot k with | none => out = (0, 0) | some i => out = (1, i.val) := by
  subst hew
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) hm.w_pos e.streamBase e.metaBitOff
    (innerMetaBits e) hmbd hfr ?_
  rw [swarFindEqGenProg_eq_pure]
  refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
  rw [swarFindEq_inner_eq_some hm k]
  cases tm.locateSlot k <;> rfl

/-- Uniform parameter-free `Realizes .exact` certificate for `innerLocateGenProg`. -/
theorem realizes_innerLocateGen :
    Realizes .exact innerLocateGenProg
      (WordEncoding.encode (α := InnerTableEnv × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ)) InnerLocatePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_swarFindEqGen.toRealizes] cases ⟨e, k⟩
  all_goals
    obtain ⟨totalBits, tm, rfl, hk, hm, hmbd, hfr⟩ := h
    have hib2 : e.idBits + 2 < e.w := lt_of_lt_of_le (by omega) hm.id_le_w
    first
    | exact hm.metaBits_lt_w.trans Nat.lt_two_pow_self
    | exact hm.id_le_w.trans_lt Nat.lt_two_pow_self
    | exact ⟨totalBits, rfl, hm.w_pos, hm.metaBits_lt_w.le, hmbd, hfr⟩
    | exact hib2.trans Nat.lt_two_pow_self
    | exact (succ_lt_pow_add hk (Nat.le_succ 1)).trans_le (Nat.pow_le_pow_right Nat.two_pos hib2.le)
    | exact clientResult_readBitsAtGenProg _ _ ▸ hm.swarFindEqPre ⟨k, hk⟩

/-- Parameter-free `Memory.Prog` key-lookup `(e, k) ↦ (found, (q, v))` (`StorageTable.query`). -/
def innerQueryGenProg : (InnerTableEnv × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (e, k) => do
    let res ← innerLocateGenProg (e, k)
    if res.1 = 0 then pure (0, (0, 0))
    else
      let slotOff := e.payloadBitOff + res.2 * (e.quotBits + e.valBits)
      let q ← readBitsAtGenProg ⟨e.streamBase, slotOff, e.quotBits, e.w⟩
      let v ← readBitsAtGenProg ⟨e.streamBase, slotOff + e.quotBits, e.valBits, e.w⟩
      pure (1, (q, v))

/-- Safety precondition for `innerQueryGenProg`. -/
@[expose] def InnerQueryPre (w : ℕ) : (InnerTableEnv × ℕ) → Memory.State → Prop
  | (e, k), s =>
    ∃ (totalBits : ℕ) (tm : StorageTableMeta e.idBits e.cap),
      e.w = w ∧ k < 2 ^ e.idBits ∧ InnerTableMetaRep e tm s.mem ∧
      e.quotBits ≤ w ∧ e.valBits ≤ w ∧
      e.metaBitOff < totalBits ∧
      e.payloadBitOff + innerPayloadBits e < totalBits ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem clientState_innerLocateGenProg (d : InnerTableEnv × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (innerLocateGenProg d) = s := by
  rcases d with ⟨e, k⟩
  rw [innerLocateGenProg, (Memory.spec 0).clientState_bind, clientState_readBitsAtGenProg,
    clientState_swarFindEqGenProg]

private theorem inner_locate_snd_lt {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {s : Memory.State}
    (hm : InnerTableMetaRep e tm s.mem) {k : ℕ} (hk : k < 2 ^ e.idBits)
    (hc : ¬((Memory.spec 0).clientResult s (innerLocateGenProg (e, k))).1 = 0) :
    ((Memory.spec 0).clientResult s (innerLocateGenProg (e, k))).2 < e.cap := by
  simp only [innerLocateGenProg, StateTransitionSpec.clientResult_bind,
    clientResult_readBitsAtGenProg, clientResult_swarFindEqGenProg] at hc ⊢
  rw [← innerMetaBits, swarFindEq_inner_eq_some hm ⟨k, hk⟩] at hc ⊢
  generalize tm.locateSlot ⟨k, hk⟩ = o at hc ⊢
  rcases o with _ | i₀
  · exact absurd rfl hc
  · exact i₀.isLt

private theorem inner_slot_bounds {w totalBits slotIdx : ℕ} {e : InnerTableEnv}
    (hs_lt : slotIdx < e.cap) (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfit : Fits w totalBits) :
    let off := e.payloadBitOff + slotIdx * (e.quotBits + e.valBits)
    off < totalBits ∧ off + e.quotBits < totalBits ∧
    Fits w off ∧ Fits w (off + e.quotBits) ∧ Fits w (e.quotBits + e.valBits) := by
  have hle := inner_slot_pay_le hs_lt
  exact ⟨by omega, by omega, lt_trans (by omega) hfit, lt_trans (by omega) hfit,
    lt_trans (by omega) hfit⟩

private theorem innerLocate_framedTriple_bind {w totalBits c₂ : ℕ} {e : InnerTableEnv}
    {tm : StorageTableMeta e.idBits e.cap} {s : Memory.State} {S : Set ℕ} {α : Type}
    {p : (ℕ × ℕ) → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hew : e.w = w) (hm : InnerTableMetaRep e tm s.mem) (hmbd : e.metaBitOff < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (k : Fin (2 ^ e.idBits))
    (hk : Memory.FramedTriple w s
      (p (match tm.locateSlot k with | none => (0, 0) | some i => (1, i.val))) c₂ S Q) :
    Memory.FramedTriple w s (innerLocateGenProg (e, k.val) >>= p) (2 + c₂) S Q := by
  refine ((innerLocate_framedTriple hew hm hmbd hfr k).mono le_rfl
    fun out t ⟨ht, hout⟩ => ?_).bind.frame_mono (Set.empty_union S).subset
  subst ht
  cases hloc : tm.locateSlot k <;> rw [hloc] at hout hk <;> exact hout ▸ hk

/-- `Memory.FramedTriple` specification for `innerQueryGenProg`, proving cost `≤ 6`, read-only
frame (`∅`), and exact agreement with `StorageTable.query`. -/
theorem innerQuery_framedTriple {w totalBits Q V : ℕ} {e : InnerTableEnv}
    {tbl : StorageTable e.idBits e.cap Q V} {s : Memory.State}
    (hew : e.w = w) (hrep : InnerTableRep e Q V tbl s.mem)
    (hmbd : e.metaBitOff < totalBits)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (k : Fin (2 ^ e.idBits)) :
    Memory.FramedTriple w s (innerQueryGenProg (e, k.val)) 6 ∅ fun out t =>
      t = s ∧ match tbl.query k with
        | none => out = (0, (0, 0))
        | some (q, v) => out = (1, (q.val, v.val)) := by
  subst hew
  refine innerLocate_framedTriple_bind (c₂ := 4) rfl hrep.metaRep hmbd hfr k ?_
  cases hloc : tbl.tableMeta.locateSlot k with
  | none =>
    exact Memory.FramedTriple.pure ⟨rfl, by
      simp only [StorageTable.query_eq_map_payload, hloc, Option.map_none]⟩
  | some i₀ =>
    simp only [ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    have hle := inner_slot_pay_le i₀.isLt
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 2) hrep.metaRep.w_pos e.streamBase _
      e.quotBits (by omega) hfr ?_
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) hrep.metaRep.w_pos e.streamBase _
      e.valBits (by omega) hfr ?_
    have his := Option.isSome_iff_exists.mpr
      ⟨k, (tbl.tableMeta.locateSlot_eq_some_iff k i₀).mp hloc⟩
    refine Memory.FramedTriple.pure ⟨rfl, ?_⟩
    simp only [StorageTable.query_eq_map_payload, hloc, Option.map_some]
    rw [← innerSlotBits, hrep.quot_eq i₀ his, hrep.val_eq i₀ his]

/-- Uniform parameter-free `Realizes .exact` certificate for `innerQueryGenProg`. -/
theorem realizes_innerQueryGen :
    Realizes .exact innerQueryGenProg
      (WordEncoding.encode (α := InnerTableEnv × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) InnerQueryPre (fun _ _ => 0) := by
  realize [realizes_innerLocateGen, realizes_readBitsAtGen] cases ⟨e, k⟩
  · obtain ⟨tb, tm, hw, hk, hm, _, _, hmbd, _, _, hfr⟩ := h
    exact ⟨tb, tm, hw, hk, hm, hmbd, hfr⟩
  all_goals
    obtain ⟨tb, tm, rfl, hk, hm, hq_w, hv_w, _, hpbd, hfit, hfr⟩ := h
    obtain ⟨h1, h2, hf1, hf2, hf3⟩ := inner_slot_bounds (inner_locate_snd_lt hm hk hc) hpbd hfit
    first
    | exact hf1 | exact hf2 | exact hf3 | exact Nat.one_lt_two_pow hm.w_pos.ne'
    | (rw [clientState_innerLocateGenProg]
       try rw [clientState_readBitsAtGenProg]
       first | exact ⟨tb, rfl, hm.w_pos, hq_w, h1, hfr⟩ | exact ⟨tb, rfl, hm.w_pos, hv_w, h2, hfr⟩)

/-- Parameter-free `Memory.Prog` in-place payload overwrite `(e, (k, (q, v))) ↦ ()`
(`StorageTable.overwrite`). -/
def innerOverwriteGenProg : (InnerTableEnv × (ℕ × (ℕ × ℕ))) → Memory.Prog Unit
  | (e, (k, (q, v))) => do
    let res ← innerLocateGenProg (e, k)
    if res.1 = 0 then pure ()
    else
      let slotOff := e.payloadBitOff + res.2 * (e.quotBits + e.valBits)
      writeBitsAtGenProg (⟨e.streamBase, slotOff, e.quotBits, e.w⟩, q)
      writeBitsAtGenProg (⟨e.streamBase, slotOff + e.quotBits, e.valBits, e.w⟩, v)

private theorem inner_tableRep_payload_update {e : InnerTableEnv} {Q V : ℕ}
    {tbl tbl' : StorageTable e.idBits e.cap Q V} {mem mem' : ℕ → ℕ}
    (hrep : InnerTableRep e Q V tbl mem) (hm' : InnerTableMetaRep e tbl'.tableMeta mem')
    (i₀ : Fin e.cap) (q : Fin Q) (v : Fin V)
    (htbl_pay : tbl'.payload = Function.update tbl.payload i₀ (q, v))
    (hsame : ∀ j : Fin e.cap, j ≠ i₀ → (tbl'.tableMeta.slots j).isSome →
      (tbl.tableMeta.slots j).isSome)
    (hq : readBitsAt e.streamBase (e.payloadBitOff + i₀.val * innerSlotBits e) e.quotBits e.w
      mem' = q.val)
    (hv : readBitsAt e.streamBase (e.payloadBitOff + i₀.val * innerSlotBits e + e.quotBits)
      e.valBits e.w mem' = v.val)
    (hother : ∀ off width, e.payloadBitOff ≤ off →
      off + width ≤ e.payloadBitOff + innerPayloadBits e →
      (off + width ≤ e.payloadBitOff + i₀.val * innerSlotBits e ∨
        e.payloadBitOff + (i₀.val + 1) * innerSlotBits e ≤ off) →
      readBitsAt e.streamBase off width e.w mem' = readBitsAt e.streamBase off width e.w mem) :
    InnerTableRep e Q V tbl' mem' := by
  have hslot : ∀ (j : Fin e.cap) (r width : ℕ), j ≠ i₀ → r + width ≤ innerSlotBits e →
      readBitsAt e.streamBase (e.payloadBitOff + j.val * innerSlotBits e + r) width e.w mem' =
        readBitsAt e.streamBase (e.payloadBitOff + j.val * innerSlotBits e + r) width e.w mem :=
    fun j r width hji hrw => by
      have hsucc : e.payloadBitOff + j.val * innerSlotBits e + r + width ≤
          e.payloadBitOff + (j.val + 1) * innerSlotBits e := by
        rw [Nat.succ_mul]
        omega
      exact hother _ _ (by omega)
        (hsucc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ j.isLt) _))
        ((Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hji)).elim
          (fun h => Or.inl (hsucc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)))
          (fun h => Or.inr ((Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _).trans (by omega))))
  refine { hrep with metaRep := hm', quot_eq := fun j hj => ?_, val_eq := fun j hj => ?_ }
  · rcases eq_or_ne j i₀ with rfl | hji
    · rw [htbl_pay, Function.update_self]
      exact hq
    · rw [htbl_pay, Function.update_of_ne hji]
      exact (hslot j 0 e.quotBits hji (Nat.zero_add _ ▸ Nat.le_add_right _ _)).trans
        (hrep.quot_eq j (hsame j hji hj))
  · rcases eq_or_ne j i₀ with rfl | hji
    · rw [htbl_pay, Function.update_self]
      exact hv
    · rw [htbl_pay, Function.update_of_ne hji]
      exact (hslot j e.quotBits e.valBits hji le_rfl).trans (hrep.val_eq j (hsame j hji hj))

private theorem writeSlotPayload_framedTriple {w totalBits slotIdx q v : ℕ} {e : InnerTableEnv}
    {s : Memory.State} (hew : e.w = w) (hw_pos : 0 < w) (hwf : Memory.WellFormed w s)
    (hs_lt : slotIdx < e.cap) (hq : q < 2 ^ e.quotBits) (hv : v < 2 ^ e.valBits)
    (hq_w : e.quotBits ≤ w) (hv_w : e.valBits ≤ w)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (do
        let slotOff := e.payloadBitOff + slotIdx * (e.quotBits + e.valBits)
        writeBitsAtGenProg (⟨e.streamBase, slotOff, e.quotBits, e.w⟩, q)
        writeBitsAtGenProg (⟨e.streamBase, slotOff + e.quotBits, e.valBits, e.w⟩, v)) 8
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readBitsAt e.streamBase (e.payloadBitOff + slotIdx * innerSlotBits e) e.quotBits w t.mem = q ∧
      readBitsAt e.streamBase (e.payloadBitOff + slotIdx * innerSlotBits e + e.quotBits)
        e.valBits w t.mem = v ∧
      (∀ off width,
        (off + width ≤ e.payloadBitOff + slotIdx * innerSlotBits e ∨
          e.payloadBitOff + (slotIdx + 1) * innerSlotBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem =
          readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hle := inner_slot_pay_le hs_lt
  change Memory.FramedTriple e.w s _ (4 + 4) _ _
  refine ((writeBitsAtGenProg_framedTriple_unit hq_w (by omega) hwf hfr).mono le_rfl
    fun _ t₁ ⟨_, ht₁⟩ => ?_).bind_same
  subst ht₁
  refine (writeBitsAtGenProg_framedTriple_unit hv_w (by omega) (hwf.writeBitsAt hq_w q) hfr).mono
    le_rfl fun _ t ⟨_, ht⟩ => ?_
  subst ht
  refine ⟨rfl, ?_, readBitsAt_writeBitsAt_self _ _ _ _ _ hv, fun off width hdis => ?_⟩
  · dsimp only [innerSlotBits]
    rw [readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr le_rfl),
      readBitsAt_writeBitsAt_self _ _ _ _ _ hq]
  · simp only [Nat.succ_mul, innerSlotBits] at hdis
    rw [readBitsAt_writeBitsAt_of_disjoint hw_pos
        (hdis.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))),
      readBitsAt_writeBitsAt_of_disjoint hw_pos (hdis.elim Or.inr (fun h => Or.inl (by omega)))]

/-- `Memory.FramedTriple` specification for `innerOverwriteGenProg`, proving cost `≤ 10`,
frontier preservation, payload update `StorageTable.overwrite`, and preservation of all bitstream
slices disjoint from the payload array. -/
theorem innerOverwrite_framedTriple {w totalBits Q V : ℕ} {e : InnerTableEnv}
    {tbl : StorageTable e.idBits e.cap Q V} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s) (hrep : InnerTableRep e Q V tbl s.mem)
    (hmbd : e.metaBitOff < totalBits)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (k : Fin (2 ^ e.idBits)) (q : Fin Q) (v : Fin V) (hk : k ∈ tbl.tableMeta.dom) :
    Memory.FramedTriple w s (innerOverwriteGenProg (e, (k.val, (q.val, v.val)))) 10
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      InnerTableRep e Q V (tbl.overwrite k (q, v) hk) t.mem ∧
      (∀ off width,
        (off + width ≤ e.payloadBitOff ∨ e.payloadBitOff + innerPayloadBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  let i₀ := (tbl.tableMeta.locateSlot k).get ((tbl.tableMeta.isSome_locateSlot_iff k).mpr hk)
  have hloc : tbl.tableMeta.locateSlot k = some i₀ := (Option.some_get _).symm
  refine innerLocate_framedTriple_bind (c₂ := 8) rfl hrep.metaRep hmbd hfr k ?_
  rw [hloc, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
  refine (writeSlotPayload_framedTriple rfl hrep.metaRep.w_pos hwf i₀.isLt
    (q.isLt.trans_le hrep.quot_lt_pow) (v.isLt.trans_le hrep.val_lt_pow) hrep.quotBits_le_w
    hrep.valBits_le_w hpbd hfr).mono le_rfl fun _ t ⟨hfr_t, hq_rd, hv_rd, hout_fn⟩ => ?_
  have hout_pay : ∀ off width,
      (off + width ≤ e.payloadBitOff ∨ e.payloadBitOff + innerPayloadBits e ≤ off) →
      readBitsAt e.streamBase off width e.w t.mem = readBitsAt e.streamBase off width e.w s.mem :=
    fun off width hdis => hout_fn off width (hdis.elim (fun h => Or.inl (by omega))
      (fun h => Or.inr ((Nat.add_le_add_left (Nat.mul_le_mul_right _ i₀.isLt) _).trans h)))
  exact ⟨hfr_t, inner_tableRep_payload_update hrep
    ((StorageTable.tableMeta_overwrite tbl k (q, v) hk).symm ▸ hrep.metaRep.congr le_rfl rfl rfl
      (hout_pay e.metaBitOff (innerMetaBits e) hrep.disjoint_meta_payload))
    i₀ q v (StorageTable.payload_overwrite tbl k (q, v) hk)
    (fun _ _ h => StorageTable.tableMeta_overwrite tbl k (q, v) hk ▸ h)
    hq_rd hv_rd (fun _ _ _ _ h => hout_fn _ _ h), hout_pay⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `innerOverwriteGenProg`. -/
theorem realizes_innerOverwriteGen :
    Realizes .exact innerOverwriteGenProg
      (WordEncoding.encode (α := InnerTableEnv × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (e, (k, _)) s => InnerQueryPre w (e, k) s) (fun _ _ => 0) := by
  realize [realizes_innerLocateGen, realizes_writeBitsAtGen] cases ⟨e, k, q, v⟩
  · obtain ⟨tb, tm, hw, hk, hm, _, _, hmbd, _, _, hfr⟩ := h
    exact ⟨tb, tm, hw, hk, hm, hmbd, hfr⟩
  all_goals
    obtain ⟨tb, tm, rfl, hk, hm, hq_w, hv_w, _, hpbd, hfit, hfr⟩ := h
    obtain ⟨h1, h2, hf1, hf2, hf3⟩ := inner_slot_bounds (inner_locate_snd_lt hm hk hc) hpbd hfit
    first
    | exact hf1 | exact hf2 | exact hf3
    | (rw [clientState_innerLocateGenProg]
       try rw [clientState_writeBitsAtGenProg]
       first | exact ⟨tb, rfl, hm.w_pos, hq_w, h1, hfr⟩ | exact ⟨tb, rfl, hm.w_pos, hv_w, h2, hfr⟩)

/-- Argument record `(slotIdx, k, q, v)` for `innerWriteSlotGenProg`. -/
structure InnerWriteSlotArgs where
  /-- Destination slot index (`slotIdx < e.cap`). -/
  slotIdx : ℕ
  /-- Active key (`k < 2 ^ e.idBits`). -/
  k : ℕ
  /-- Quotient payload (`q < 2 ^ e.quotBits`). -/
  q : ℕ
  /-- Value payload (`v < 2 ^ e.valBits`). -/
  v : ℕ
  deriving DecidableEq

/-- Faithful `4`-word encoding of `InnerWriteSlotArgs`. -/
word_enc_structure encInnerWriteSlotArgs : InnerWriteSlotArgs where
  slotIdx : wordWords, k : wordWords, q : wordWords, v : wordWords

instance : WordEncoding InnerWriteSlotArgs := ⟨4, encInnerWriteSlotArgs⟩

/-- Parameter-free `Memory.Prog` slot population `(e, a) ↦ ()`, updating
SWAR lane `a.slotIdx` in `metaWord` and writing `(a.q, a.v)` to payload slot `a.slotIdx`. -/
def innerWriteSlotGenProg : (InnerTableEnv × InnerWriteSlotArgs) → Memory.Prog Unit
  | (e, a) => do
    let metaWord ← readBitsAtGenProg ⟨e.streamBase, e.metaBitOff, e.cap * (e.idBits + 4), e.w⟩
    let metaWord' ← wordUpdateAtGenProg (((e.idBits + 4, a.slotIdx), a.k + 1), metaWord)
    writeBitsAtGenProg (⟨e.streamBase, e.metaBitOff, e.cap * (e.idBits + 4), e.w⟩, metaWord')
    let slotOff := e.payloadBitOff + a.slotIdx * (e.quotBits + e.valBits)
    writeBitsAtGenProg (⟨e.streamBase, slotOff, e.quotBits, e.w⟩, a.q)
    writeBitsAtGenProg (⟨e.streamBase, slotOff + e.quotBits, e.valBits, e.w⟩, a.v)

/-- Safety precondition for `innerWriteSlotGenProg`. -/
@[expose] def InnerWriteSlotPre (w : ℕ) :
    (InnerTableEnv × InnerWriteSlotArgs) → Memory.State → Prop
  | (e, a), s =>
    ∃ totalBits,
      e.w = w ∧ a.slotIdx < e.cap ∧ a.k < 2 ^ e.idBits ∧
      e.cap * (e.idBits + 4) < w ∧ e.quotBits ≤ w ∧ e.valBits ≤ w ∧
      e.metaBitOff < totalBits ∧
      e.payloadBitOff + innerPayloadBits e < totalBits ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `innerWriteSlotGenProg`, proving cost `≤ 14`,
frontier preservation, exact `metaWord`/slot updates, and preservation of every bitstream slice
disjoint from `metaWord` and payload slot `slotIdx`. -/
theorem innerWriteSlot_framedTriple {w totalBits : ℕ} {e : InnerTableEnv} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s)
    (slotIdx : ℕ) (hs_lt : slotIdx < e.cap) (k : Fin (2 ^ e.idBits))
    (q v : ℕ) (hq : q < 2 ^ e.quotBits) (hv : v < 2 ^ e.valBits)
    (hm_le : innerMetaBits e ≤ w) (hq_w : e.quotBits ≤ w) (hv_w : e.valBits ≤ w)
    (hdisj : e.metaBitOff + innerMetaBits e ≤ e.payloadBitOff ∨
      e.payloadBitOff + innerPayloadBits e ≤ e.metaBitOff)
    (hmbd : e.metaBitOff < totalBits)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (innerWriteSlotGenProg (e, ⟨slotIdx, k.val, q, v⟩)) 14
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) w t.mem =
        wordUpdateAt (e.idBits + 4) slotIdx (k.val + 1)
          (readBitsAt e.streamBase e.metaBitOff (innerMetaBits e) w s.mem) ∧
      readBitsAt e.streamBase (e.payloadBitOff + slotIdx * innerSlotBits e) e.quotBits w t.mem = q ∧
      readBitsAt e.streamBase (e.payloadBitOff + slotIdx * innerSlotBits e + e.quotBits)
        e.valBits w t.mem = v ∧
      (∀ off width,
        (off + width ≤ e.metaBitOff ∨ e.metaBitOff + innerMetaBits e ≤ off) →
        (off + width ≤ e.payloadBitOff + slotIdx * innerSlotBits e ∨
          e.payloadBitOff + (slotIdx + 1) * innerSlotBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hw_pos : 0 < e.w := pos_of_packedWords_le hwf hfr
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 12) hw_pos e.streamBase e.metaBitOff
    (innerMetaBits e) hmbd hfr ?_
  rw [wordUpdateAtGenProg_eq_pure, pure_bind]
  change Memory.FramedTriple e.w s _ (4 + 8) _ _
  refine ((writeBitsAtGenProg_framedTriple_unit hm_le hmbd hwf hfr).mono le_rfl
    fun _ t₁ ⟨_, ht₁⟩ => ?_).bind_same
  subst ht₁
  refine (writeSlotPayload_framedTriple rfl hw_pos (hwf.writeBitsAt hm_le _) hs_lt hq hv
    hq_w hv_w hpbd hfr).mono le_rfl fun _ t ⟨hfr_t, hq_rd, hv_rd, hout⟩ => ?_
  have hle := Nat.add_le_add_left (Nat.mul_le_mul_right (innerSlotBits e) hs_lt) e.payloadBitOff
  refine ⟨hfr_t, ?_, hq_rd, hv_rd, fun off width hdm hds => ?_⟩
  · rw [hout _ _ (hdisj.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (hle.trans h)))]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _
      (wordUpdateAt_lt hs_lt (succ_lt_pow_add k.isLt (by decide)) (readBitsAt_lt _ _ _ _ _))
  · rw [hout off width hds]
    exact readBitsAt_writeBitsAt_of_disjoint hw_pos (hdm.elim Or.inr Or.inl) s.mem _

/-- Uniform parameter-free `Realizes .exact` certificate for `innerWriteSlotGenProg`. -/
theorem realizes_innerWriteSlotGen :
    Realizes .exact innerWriteSlotGenProg
      (WordEncoding.encode (α := InnerTableEnv × InnerWriteSlotArgs))
      (WordEncoding.encode (α := Unit)) InnerWriteSlotPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_wordUpdateAtGen.toRealizes,
    realizes_writeBitsAtGen] cases ⟨e, a⟩
  all_goals
    obtain ⟨tb, rfl, hs_lt, hk_lt, hm_lt, hq_w, hv_w, hmbd, hpbd, hfit, hfr⟩ := h
    have hw_pos : 0 < e.w := lt_of_le_of_lt (Nat.zero_le _) hm_lt
    have hib4_w : e.idBits + 4 ≤ e.w := (Nat.le_mul_of_pos_left _ (by omega)).trans hm_lt.le
    have hk1_lt := succ_lt_pow_add hk_lt (by decide : 1 ≤ 4)
    obtain ⟨h1, h2, hf1, hf2, hf3⟩ := inner_slot_bounds hs_lt hpbd hfit
    first
    | exact hm_lt.trans Nat.lt_two_pow_self | exact hib4_w.trans_lt Nat.lt_two_pow_self
    | exact hk1_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hib4_w)
    | exact hf1 | exact hf2 | exact hf3
    | exact ⟨tb, rfl, hw_pos, hm_lt.le, hmbd, hfr⟩
    | (simp only [clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg,
         clientState_wordUpdateAtGenProg, clientState_writeBitsAtGenProg]
       first
       | exact ⟨e.cap, Nat.succ_pos _, hs_lt, hm_lt, hk1_lt, readBitsAt_lt _ _ _ _ _⟩
       | exact ⟨tb, rfl, hw_pos, hm_lt.le, hmbd, hfr⟩
       | exact ⟨tb, rfl, hw_pos, hq_w, h1, hfr⟩ | exact ⟨tb, rfl, hw_pos, hv_w, h2, hfr⟩)

/-- Argument record `(kOld, kNew, qNew, vNew)` for `innerReplaceGenProg`. -/
structure InnerReplaceArgs where
  /-- Existing key to replace (`kOld < 2 ^ e.idBits`). -/
  kOld : ℕ
  /-- Replacement key (`kNew < 2 ^ e.idBits`). -/
  kNew : ℕ
  /-- Replacement quotient payload (`qNew < 2 ^ e.quotBits`). -/
  qNew : ℕ
  /-- Replacement value payload (`vNew < 2 ^ e.valBits`). -/
  vNew : ℕ
  deriving DecidableEq

/-- Faithful `4`-word encoding of `InnerReplaceArgs`. -/
word_enc_structure encInnerReplaceArgs : InnerReplaceArgs where
  kOld : wordWords, kNew : wordWords, qNew : wordWords, vNew : wordWords

instance : WordEncoding InnerReplaceArgs := ⟨4, encInnerReplaceArgs⟩

/-- Parameter-free `Memory.Prog` slot replacement `(e, a) ↦ ()`
(`StorageTable.replace`). -/
def innerReplaceGenProg : (InnerTableEnv × InnerReplaceArgs) → Memory.Prog Unit
  | (e, a) => do
    let res ← innerLocateGenProg (e, a.kOld)
    if res.1 = 0 then pure ()
    else innerWriteSlotGenProg (e, ⟨res.2, a.kNew, a.qNew, a.vNew⟩)

/-- Safety precondition for `innerReplaceGenProg`. -/
@[expose] def InnerReplacePre (w : ℕ) :
    (InnerTableEnv × InnerReplaceArgs) → Memory.State → Prop
  | (e, a), s =>
    ∃ (totalBits : ℕ) (tm : StorageTableMeta e.idBits e.cap),
      e.w = w ∧ a.kOld < 2 ^ e.idBits ∧ a.kNew < 2 ^ e.idBits ∧ InnerTableMetaRep e tm s.mem ∧
      e.quotBits ≤ w ∧ e.valBits ≤ w ∧
      e.metaBitOff < totalBits ∧
      e.payloadBitOff + innerPayloadBits e < totalBits ∧
      Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `innerReplaceGenProg`, proving cost `≤ 16`, frontier
preservation, `InnerTableRep` update along `StorageTable.replace`, and preservation of all
bitstream slices disjoint from both `metaWord` and the payload array. -/
theorem innerReplace_framedTriple {w totalBits Q V : ℕ} {e : InnerTableEnv}
    {tbl : StorageTable e.idBits e.cap Q V} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s) (hrep : InnerTableRep e Q V tbl s.mem)
    (hmbd : e.metaBitOff < totalBits)
    (hpbd : e.payloadBitOff + innerPayloadBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (kOld kNew : Fin (2 ^ e.idBits)) (qNew : Fin Q) (vNew : Fin V)
    (hold : kOld ∈ tbl.tableMeta.dom) (hnew : kNew ∉ tbl.tableMeta.dom.erase kOld) :
    Memory.FramedTriple w s
      (innerReplaceGenProg (e, ⟨kOld.val, kNew.val, qNew.val, vNew.val⟩)) 16
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      InnerTableRep e Q V (tbl.replace kOld kNew (qNew, vNew) hold hnew) t.mem ∧
      (∀ off width,
        (off + width ≤ e.metaBitOff ∨ e.metaBitOff + innerMetaBits e ≤ off) →
        (off + width ≤ e.payloadBitOff ∨ e.payloadBitOff + innerPayloadBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  let i₀ := (tbl.tableMeta.locateSlot kOld).get
    ((tbl.tableMeta.isSome_locateSlot_iff kOld).mpr hold)
  have hloc : tbl.tableMeta.locateSlot kOld = some i₀ := (Option.some_get _).symm
  refine innerLocate_framedTriple_bind (c₂ := 14) rfl hrep.metaRep hmbd hfr kOld ?_
  rw [hloc, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
  refine (innerWriteSlot_framedTriple rfl hwf i₀.val i₀.isLt kNew qNew.val vNew.val
    (qNew.isLt.trans_le hrep.quot_lt_pow) (vNew.isLt.trans_le hrep.val_lt_pow)
    hrep.metaRep.metaBits_lt_w.le hrep.quotBits_le_w hrep.valBits_le_w hrep.disjoint_meta_payload
    hmbd hpbd hfr).mono le_rfl fun _ t ⟨hfr_t, hmeta_rd, hq_rd, hv_rd, hout_rd⟩ => ?_
  refine ⟨hfr_t, inner_tableRep_payload_update hrep
    { hrep.metaRep with
      lane_eq := fun j => by
        rw [hmeta_rd, laneGet_wordUpdateAt (succ_lt_pow_add kNew.isLt (by decide)),
          StorageTable.slots_replace]
        rcases eq_or_ne j i₀ with rfl | hji
        · rw [ite_eq_left rfl, Function.update_self]
          rfl
        · rw [ite_eq_right (Fin.val_ne_of_ne hji), Function.update_of_ne hji]
          exact hrep.metaRep.lane_eq j }
    i₀ qNew vNew (StorageTable.payload_replace tbl kOld kNew (qNew, vNew) hold hnew)
    (fun _ hji h => by rwa [StorageTable.slots_replace, Function.update_of_ne hji] at h)
    hq_rd hv_rd (fun off width hpl hpr hdp => hout_rd off width
      (hrep.disjoint_meta_payload.elim (fun h => Or.inr (by omega))
        (fun h => Or.inl (by omega))) hdp),
    fun off width hdm hdp => hout_rd off width hdm (hdp.elim (fun h => Or.inl (by omega))
      (fun h => Or.inr ((Nat.add_le_add_left (Nat.mul_le_mul_right _ i₀.isLt) _).trans h)))⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `innerReplaceGenProg`. -/
theorem realizes_innerReplaceGen :
    Realizes .exact innerReplaceGenProg
      (WordEncoding.encode (α := InnerTableEnv × InnerReplaceArgs))
      (WordEncoding.encode (α := Unit)) InnerReplacePre (fun _ _ => 0) := by
  realize [realizes_innerLocateGen, realizes_innerWriteSlotGen] cases ⟨e, a⟩
  · obtain ⟨tb, tm, hw, hkOld, _, hm, _, _, hmbd, _, _, hfr⟩ := h
    exact ⟨tb, tm, hw, hkOld, hm, hmbd, hfr⟩
  · obtain ⟨tb, tm, rfl, hkOld, hkNew, hm, hq_w, hv_w, hmbd, hpbd, hfit, hfr⟩ := h
    rw [clientState_innerLocateGenProg]
    exact ⟨tb, rfl, inner_locate_snd_lt hm hkOld hc, hkNew, hm.metaBits_lt_w, hq_w, hv_w,
      hmbd, hpbd, hfit, hfr⟩

/-- Parameter-free `Memory.Prog` metadata clear `e ↦ ()` (`StorageTableMeta.empty`). -/
def innerClearMetaGenProg : InnerTableEnv → Memory.Prog Unit
  | e => writeBitsAtGenProg (⟨e.streamBase, e.metaBitOff, e.cap * (e.idBits + 4), e.w⟩, 0)

/-- Safety precondition for `innerClearMetaGenProg`. -/
@[expose] def InnerClearMetaPre (w : ℕ) : InnerTableEnv → Memory.State → Prop
  | e, s =>
    ∃ totalBits,
      e.w = w ∧ innerMetaBits e ≤ w ∧ e.idBits + 4 ≤ w ∧
      e.metaBitOff < totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `innerClearMetaGenProg`, proving cost `≤ 4`, frontier
preservation, `InnerTableMetaRep` initialization to `StorageTableMeta.empty`, and preservation of
all bitstream slices disjoint from `metaWord`. -/
theorem innerClearMeta_framedTriple {w totalBits : ℕ} {e : InnerTableEnv} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s) (hcap_le : e.cap ≤ 2 ^ (e.idBits + 4))
    (hid_w : e.idBits + 4 ≤ w) (hm2_w : 2 * e.cap * (e.idBits + 4) ≤ w)
    (hmbd : e.metaBitOff < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (innerClearMetaGenProg e) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      InnerTableMetaRep e (StorageTableMeta.empty e.idBits e.cap) t.mem ∧
      (∀ off width,
        (off + width ≤ e.metaBitOff ∨ e.metaBitOff + innerMetaBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hw_pos : 0 < e.w := lt_of_lt_of_le (Nat.add_pos_right _ (by decide)) hid_w
  have hm_w : e.cap * (e.idBits + 4) ≤ e.w := by
    have : 2 * (e.cap * (e.idBits + 4)) ≤ e.w := Nat.mul_assoc 2 _ _ ▸ hm2_w
    omega
  refine (writeBitsAtGenProg_framedTriple_unit hm_w hmbd hwf hfr).mono le_rfl fun _ t ⟨_, ht⟩ => ?_
  subst ht
  refine ⟨rfl, ⟨hcap_le, hid_w, hm2_w, fun i => ?_⟩, fun off width hdis =>
    readBitsAt_writeBitsAt_of_disjoint hw_pos (hdis.elim Or.inr Or.inl) s.mem 0⟩
  dsimp only [innerMetaBits]
  rw [readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _), laneGet_eq_div_mod,
    Nat.zero_div, Nat.zero_mod, StorageTableMeta.slots_empty i]
  rfl

/-- Uniform parameter-free `Realizes .exact` certificate for `innerClearMetaGenProg`. -/
theorem realizes_innerClearMetaGen :
    Realizes .exact innerClearMetaGenProg
      (WordEncoding.encode (α := InnerTableEnv))
      (WordEncoding.encode (α := Unit)) InnerClearMetaPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    obtain ⟨totalBits, rfl, hm_w, hib4_w, hmbd, hfr⟩ := h
    first
    | exact hm_w.trans_lt Nat.lt_two_pow_self
    | exact hib4_w.trans_lt Nat.lt_two_pow_self
    | exact ⟨totalBits, rfl, lt_of_lt_of_le (Nat.add_pos_right _ (by decide)) hib4_w,
        hm_w, hmbd, hfr⟩

/-! ## Section 3: Non-vacuity witnesses -/

private def sampleTableEnv : InnerTableEnv :=
  { w := 64, streamBase := 0, metaBitOff := 0, payloadBitOff := 12,
    cap := 2, idBits := 2, quotBits := 2, valBits := 2 }

private theorem sample_readBits_zero :
    readBitsAt 0 12 2 64 (fun a => if a = 3 then 77 else 0) = 0 := by
  change ((0 >>> 12 &&& 3) ^^^ ((0 >>> 0 &&& 0) <<< 2)) = 0
  decide

private example :
    ∃ (e : InnerTableEnv) (s0 : Memory.State),
      InnerWriteSlotPre 64 (e, ⟨0, 1, 2, 3⟩) s0 ∧ Memory.WellFormed 64 s0 ∧
        ((Memory.spec 64).clientState s0
          (innerWriteSlotGenProg (e, ⟨0, 1, 2, 3⟩))).mem ≠ s0.mem ∧
        ((Memory.spec 64).clientState s0
          (innerWriteSlotGenProg (e, ⟨0, 1, 2, 3⟩))).mem 3 = 77 := by
  let s0 : Memory.State := { mem := fun a => if a = 3 then 77 else 0, frontier := 4 }
  have hwf0 : Memory.WellFormed 64 s0 :=
    ⟨by decide, fun a => by
      dsimp only [s0]
      split_ifs <;> decide⟩
  have hfr0 : sampleTableEnv.streamBase + packedWords 32 1 64 ≤ s0.frontier := Nat.le_succ 3
  have hm_lt : innerMetaBits sampleTableEnv < 64 := by decide
  have hpbd : sampleTableEnv.payloadBitOff + innerPayloadBits sampleTableEnv < 32 := by decide
  have h2_le : 2 ≤ 64 := by decide
  have hws := innerWriteSlot_framedTriple (w := 64) (totalBits := 32) (e := sampleTableEnv)
    (s := s0) rfl hwf0 0 Nat.zero_lt_two 1 2 3 (by decide) (by decide) hm_lt.le h2_le h2_le
    (Or.inl le_rfl) (Nat.zero_lt_succ 31) hpbd hfr0
  have ⟨hfr, _, hq, _, _⟩ := Memory.FramedTriple.post hws
  refine ⟨sampleTableEnv, s0, ⟨32, rfl, Nat.zero_lt_two, by decide, hm_lt, h2_le, h2_le,
    Nat.zero_lt_succ 31, hpbd, by decide, hfr0⟩, hwf0, fun hm => ?_,
    (Memory.FramedTriple.mem_eq_of_frontier_eq hws hfr 3
      (fun h => Nat.lt_irrefl 3 h.2)).trans rfl⟩
  have hq' : readBitsAt 0 12 2 64 ((Memory.spec 64).clientState s0
      (innerWriteSlotGenProg (sampleTableEnv, ⟨0, 1, 2, 3⟩))).mem = 2 := hq
  rw [hm] at hq'
  exact absurd (hq'.symm.trans sample_readBits_zero) (by decide)

private example :
    ∃ (e : InnerTableEnv) (s1 : Memory.State),
      InnerLocatePre 64 (e, 2) s1 ∧ InnerLocatePre 64 (e, 1) s1 ∧
      (Memory.spec 64).clientResult s1 (innerLocateGenProg (e, 2)) = (1, 1) ∧
      (Memory.spec 64).clientResult s1 (innerLocateGenProg (e, 1)) = (0, 0) ∧
      (swarFindEq 4 2 3 (readBitsAt 0 0 (innerMetaBits e) 64 s1.mem)).1 = 1 ∧
      (swarFindEq 4 2 2 (readBitsAt 0 0 (innerMetaBits e) 64 s1.mem)).1 = 0 := by
  let s1 : Memory.State := { mem := fun a => if a = 0 then 3 <<< 6 else 0, frontier := 4 }
  let k2 : Fin (2 ^ sampleTableEnv.idBits) := ⟨2, by decide⟩
  let k1 : Fin (2 ^ sampleTableEnv.idBits) := ⟨1, by decide⟩
  let tm1 : StorageTableMeta sampleTableEnv.idBits sampleTableEnv.cap :=
    { slots := fun i => if i.val = 1 then some k2 else none
      inj_slots := fun ⟨i, hi⟩ ⟨j, hj⟩ _ hsi hsj => Fin.ext (by
        rcases i with _ | _ | _
        · cases hsi
        · rcases j with _ | _ | _
          · cases hsj
          · rfl
          · exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
        · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 2 _))) }
  have hrb : readBitsAt 0 0 12 64 s1.mem = 192 := by
    change (((3 <<< 6) >>> 0 &&& 4095) ^^^ ((0 >>> 0 &&& 0) <<< 12)) = 192
    decide
  have hm1 : InnerTableMetaRep sampleTableEnv tm1 s1.mem :=
    ⟨by decide, by decide, by decide, fun i => by
      change laneGet 6 (readBitsAt 0 0 12 64 s1.mem) i.val = _
      rw [hrb]
      rcases i with ⟨_ | _ | _, hi⟩
      · exact (by decide : laneGet 6 192 0 = 0)
      · exact (by decide : laneGet 6 192 1 = 3)
      · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 2 _))⟩
  have hfr1 : sampleTableEnv.streamBase + packedWords 32 1 64 ≤ s1.frontier := Nat.le_succ 3
  have hhit := (Memory.FramedTriple.post (innerLocate_framedTriple (w := 64) (totalBits := 32)
    (e := sampleTableEnv) (tm := tm1) (s := s1) rfl hm1 (Nat.zero_lt_succ 31) hfr1 k2)).2
  have hmiss := (Memory.FramedTriple.post (innerLocate_framedTriple (w := 64) (totalBits := 32)
    (e := sampleTableEnv) (tm := tm1) (s := s1) rfl hm1 (Nat.zero_lt_succ 31) hfr1 k1)).2
  have hloc_hit : tm1.locateSlot k2 = some ⟨1, Nat.one_lt_two⟩ :=
    (tm1.locateSlot_eq_some_iff k2 ⟨1, Nat.one_lt_two⟩).mpr rfl
  have hnot : k1 ∉ tm1.dom := fun h => by
    obtain ⟨⟨_ | _ | _, hi⟩, hsi⟩ := (tm1.mem_dom_iff k1).mp h
    · cases hsi
    · exact absurd (congrArg Fin.val (Option.some.inj hsi)) (by decide)
    · exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  have hloc_miss : tm1.locateSlot k1 = none :=
    Option.not_isSome_iff_eq_none.mp (mt (tm1.isSome_locateSlot_iff k1).mp hnot)
  rw [hloc_hit] at hhit
  rw [hloc_miss] at hmiss
  exact ⟨sampleTableEnv, s1, ⟨32, tm1, rfl, k2.isLt, hm1, Nat.zero_lt_succ 31, hfr1⟩,
    ⟨32, tm1, rfl, k1.isLt, hm1, Nat.zero_lt_succ 31, hfr1⟩, hhit, hmiss,
    (swarFindEq_inner_iff_mem_dom hm1 k2).mpr ((tm1.mem_dom_iff k2).mpr ⟨⟨1, Nat.one_lt_two⟩, rfl⟩),
    (swarFindEq_inner_eq_zero_iff hm1 k1).mpr hnot⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable

end
