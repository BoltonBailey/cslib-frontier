/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Loop
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.LoopCongr
import CslibFrontier.Foundations.Data.Nat.Fields
import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Leaf Minimap Relocation Loop and Atomic Key Replacement on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024]; [Patrascu2008]). Over
`LeafMinimap`, `LeafSpillover`, and `Bitstream`, this module adds the transition/relocation
sub-table layout (`MinimapReplaceLayout`, `MinimapTransRep`, `MinimapReplaceCtx`), the bounded
slot-relocation loop (`minimapRelocStepProg`, `minimapRelocLoopProg`), and atomic fixed-capacity
leaf key replacement (`minimapReplaceGenProg`, realizing `Minimap.replace`) as parameter-free
(`¬ReadsWidth`) `Memory.Prog` subroutines certified via `Memory.FramedTriple` and `Realizes .exact`.
The full dynamic dictionary tree combining routing layers with leaf minimaps, together with table
initialization for `MinimapTransRep` from a sampled `DynamicMatching.Scheme`, remains open under
`#5349`.

The transition-table layout, digit-splicing arithmetic, relocation micro-instruction loop, register
records, and Word-RAM realizations are original formalization infrastructure over `Minimap` and
`LeafMinimap`.

## Main definitions

* `evalRelocStep`, `encodeRelocOp`, `decodeRelocOp`, `evalRelocOps`: pure relocation
  micro-instruction encoding, decoding, and interpreter.
* `MinimapReplaceLayout`, `MinimapReplaceLayout.Valid`, `MinimapTablesCtx`, `encMinimapTablesCtx`,
  `MinimapTablesCtx.Valid`, `mmTransMetaOff`, `mmRelocOff`, `mmTablesEndOff`, `MinimapTransRep`,
  `MinimapReplaceCtx`: transition/relocation table layout, validity predicates, shared table
  context, offsets, invariant, and bundled leaf-replacement context.
* `RelocArgs`, `RelocState`, `RelocValid`: register records and validity bundle for the
  slot-relocation loop.
* `minimapRelocStepProg`, `MinimapRelocStepPre`, `minimapRelocLoopProg`: bounded `iterate`
  relocation loop and step safety domain.
* `minimapReplaceGenProg`, `MinimapReplacePre`: parameter-free `Memory.Prog` realizing
  `Minimap.replace` and its visible safety domain.

## Main results

* `decode_encodeRelocOp`, `encodeRelocOp_lt`, `evalRelocOps_congr_code`,
  `evalRelocOps_succ_right`, `evalRelocOps_add`, `evalRelocOps_snoc`: relocation bytecode
  roundtrip, range bound, and `evalRelocOps` composition laws.
* `MinimapTransRep.congr`: frame congruence for shared transition and relocation tables.
* `realizes_minimapRelocLoop`, `minimapRelocLoop_framedTriple` (`≤ 14 * numOps`),
  `iterationSafe_minimapRelocLoop`: relocation loop safety, framing, and uniform `Realizes .exact`
  certificates.
* `minimapReplace_framedTriple` (`≤ 112 * rounds + 204`),
  `minimapReplace_framedTriple_of_notMem` (`≤ 8`), `realizes_minimapReplaceGen`: framed
  specifications (including `LeafMinimapRep` refinement, disjoint-bit preservation, and external
  memory framing) and uniform `Realizes .exact` certificate for atomic leaf key replacement.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. Pătrașcu, *Succincter*][Patrascu2008]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Finset

/-! ### Relocation interpreter and transition-table layout -/

/-- Pure micro-instruction step on `(slots, reg)`: `op = 0` copies `src → dst`, `op = 1` loads
`reg := slots src`, `op = 2` stores `slots dst := reg`. -/
@[expose] def evalRelocStep {α : Type*} (op src dst : ℕ) (st : (ℕ → α) × α) : (ℕ → α) × α :=
  if op = 0 then (Function.update st.1 dst (st.1 src), st.2)
  else if op = 1 then (st.1, st.1 src) else (Function.update st.1 dst st.2, st.2)

/-- Encoded relocation micro-instruction `op + 4 * (src + n' * dst)`. -/
@[expose] def encodeRelocOp (n' op src dst : ℕ) : ℕ := op + 4 * (src + n' * dst)

/-- Decodes a relocation micro-instruction `raw` into `(op, src, dst)`. -/
@[expose] def decodeRelocOp (n' raw : ℕ) : ℕ × ℕ × ℕ :=
  (raw % 4, (raw / 4) % n', (raw / 4) / n')

/-- `decodeRelocOp` is a left inverse of `encodeRelocOp` for valid `op < 4` and `src < n'`. -/
theorem decode_encodeRelocOp {n' op src dst : ℕ} (hop : op < 4) (hsrc : src < n') :
    decodeRelocOp n' (encodeRelocOp n' op src dst) = (op, src, dst) := by
  have h2 : encodeRelocOp n' op src dst / 4 = src + n' * dst := by unfold encodeRelocOp; omega
  dsimp only [decodeRelocOp]
  refine Prod.ext (by unfold encodeRelocOp; omega) (Prod.ext ?_ ?_) <;> (rw [h2]; stride_omega)

/-- Range bound for `encodeRelocOp` when `op < 4`, `src < n'`, and `dst < n'`. -/
theorem encodeRelocOp_lt {n' op src dst : ℕ} (hop : op < 4)
    (hsrc : src < n') (hdst : dst < n') :
    encodeRelocOp n' op src dst < 4 * n' * n' := by
  rw [encodeRelocOp, Nat.mul_assoc]
  stride_omega

/-- Pure interpreter running `fuel` encoded micro-instructions `op + 4 * (src + n' * dst)`. -/
@[expose] def evalRelocOps {α : Type*} (n' : ℕ) (code : ℕ → ℕ) :
    ℕ → ℕ → (ℕ → α) × α → (ℕ → α) × α
  | 0, _, st => st
  | fuel + 1, idx, st =>
    let (op, src, dst) := decodeRelocOp n' (code idx)
    evalRelocOps n' code fuel (idx + 1) (evalRelocStep op src dst st)

/-- Bit-width and offset parameters for the shared transition and relocation sub-tables extending
`MinimapEnv`. -/
structure MinimapReplaceLayout where
  /-- Subset index bit width `subBits` (`1 ≤ subBits ≤ w`). -/
  subBits : ℕ
  /-- Slot index bit width `slotBits` (`3 * slotBits ≤ w`). -/
  slotBits : ℕ
  /-- Precomputed bit offset of `transSubTab`. -/
  transSubOff : ℕ
  /-- Precomputed bit offset of `transMetaTab`. -/
  transMetaOff : ℕ
  /-- Precomputed bit offset of `relocTab`. -/
  relocOff : ℕ
  deriving DecidableEq

/-- Faithful 5-word encoding of `MinimapReplaceLayout`. -/
word_enc_structure encMinimapReplaceLayout : MinimapReplaceLayout where
  subBits : wordWords, slotBits : wordWords, transSubOff : wordWords, transMetaOff : wordWords,
  relocOff : wordWords

instance : WordEncoding MinimapReplaceLayout := ⟨5, encMinimapReplaceLayout⟩

/-- Starting bit offset of the `transMeta` sub-table. -/
@[expose] def mmTransMetaOff (e : MinimapEnv) (l : MinimapReplaceLayout) : ℕ :=
  mmLookupEndOff e + e.uLeaf.choose e.nLeaf * e.nLeaf * e.uLeaf * l.subBits

/-- Starting bit offset of the `relocTab` sub-table. -/
@[expose] def mmRelocOff (e : MinimapEnv) (l : MinimapReplaceLayout) : ℕ :=
  mmTransMetaOff e l + e.uLeaf.choose e.nLeaf * e.nLeaf * e.uLeaf * (3 * l.slotBits)

/-- End bit offset of the contiguous shared `Minimap` lookup, transition, and relocation block. -/
@[expose] def mmTablesEndOff (e : MinimapEnv) (l : MinimapReplaceLayout) : ℕ :=
  mmRelocOff e l + e.uLeaf.choose e.nLeaf * e.nLeaf * e.uLeaf * (2 * e.nLeaf) * (2 + 2 * l.slotBits)

attribute [local wram_arith] mmSubTabOff mmLookupEndOff mmTransMetaOff mmRelocOff mmTablesEndOff

/-- Bit-width and layout-offset validity predicate for `MinimapReplaceLayout`. -/
structure MinimapReplaceLayout.Valid (e : MinimapEnv) (l : MinimapReplaceLayout) : Prop where
  /-- Metadata radix `2 * n' + 1` fits strictly in `l.slotBits` bits. -/
  two_nLeaf_lt_slotBits : 2 * e.nLeaf + 1 < 2 ^ l.slotBits
  /-- Subset index bit width fits in a machine word. -/
  subBits_le_w : l.subBits ≤ e.w
  /-- Packed triple metadata width `3 * slotBits` fits in a machine word. -/
  three_slotBits_le_w : 3 * l.slotBits ≤ e.w
  /-- Cached `transSubOff` matches `mmLookupEndOff e`. -/
  transSubOff_eq : l.transSubOff = mmLookupEndOff e
  /-- Cached `transMetaOff` matches `mmTransMetaOff e l`. -/
  transMetaOff_eq : l.transMetaOff = mmTransMetaOff e l
  /-- Cached `relocOff` matches `mmRelocOff e l`. -/
  relocOff_eq : l.relocOff = mmRelocOff e l

/-- Slot index width `l.slotBits` is at least `2` when `1 ≤ e.nLeaf`. -/
theorem MinimapReplaceLayout.Valid.two_le_slotBits {e : MinimapEnv} {l : MinimapReplaceLayout}
    (hv : MinimapReplaceLayout.Valid e l) (hn : 1 ≤ e.nLeaf) : 2 ≤ l.slotBits := by
  by_contra hlt
  have hle1 : l.slotBits ≤ 1 := by omega
  have hpow := Nat.pow_le_pow_right two_pos hle1
  have := hv.two_nLeaf_lt_slotBits
  omega

/-- Combined lookup, transition, and relocation table context bundling `MinimapEnv` and
`MinimapReplaceLayout`. -/
structure MinimapTablesCtx where
  /-- Base lookup-table descriptor (`9` words). -/
  env : MinimapEnv
  /-- Transition/relocation layout descriptor (`5` words). -/
  layout : MinimapReplaceLayout
  deriving DecidableEq

/-- Faithful 14-word encoding of `MinimapTablesCtx`. -/
word_enc_structure encMinimapTablesCtx : MinimapTablesCtx where
  env : encMinimapEnv, layout : encMinimapReplaceLayout

instance : WordEncoding MinimapTablesCtx := ⟨14, encMinimapTablesCtx⟩

/-- Combined parameter, bit-width, and layout-offset validity predicate for `MinimapTablesCtx`. -/
structure MinimapTablesCtx.Valid (ctx : MinimapTablesCtx) (X : ℕ) : Prop extends
    toEnvValid : MinimapEnv.Valid ctx.env X,
    toReplaceValid : MinimapReplaceLayout.Valid ctx.env ctx.layout

/-- Pure representation invariant certifying that `transSub`, `transMeta`, and `relocTab` encode
post-replacement subset indices, new ranks/slots, bounded instruction counts `≤ 8 * rounds + 12`,
and valid in-place slot-relocation schedules for `scheme`. -/
structure MinimapTransRep (e : MinimapEnv) (l : MinimapReplaceLayout)
    (scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf) (mem : ℕ → ℕ) extends
    MinimapReplaceLayout.Valid e l where
  /-- Subset index bit width is positive. -/
  subBits_pos : 1 ≤ l.subBits
  /-- `transSub`, `transMeta`, and `relocTab` encode exact post-replacement transitions and valid
  in-place slot-relocation schedules. -/
  trans_eq : ∀ (subIdx : Fin (e.uLeaf.choose e.nLeaf)) (rOld : Fin e.nLeaf) (xNew : Fin e.uLeaf),
    let S := (Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf).symm subIdx
    let xOld := S.val.orderEmbOfFin S.property rOld
    ∀ (hxNew : xNew ∉ S.val.erase xOld),
      let S' : Finset (Fin e.uLeaf) := insert xNew (S.val.erase xOld)
      have hS' : S'.card = e.nLeaf := by
        rw [card_insert_of_notMem hxNew,
          card_erase_of_mem (S.val.orderEmbOfFin_mem S.property rOld), S.property]
        exact Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) rOld.isLt)
      let row := (subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val
      let metaVal := readBitsAt e.streamBase (l.transMetaOff + row * (3 * l.slotBits))
        (3 * l.slotBits) e.w mem
      let M := 2 * e.nLeaf + 1
      let numOps := metaVal / (M * M)
      let code (t : ℕ) := readBitsAt e.streamBase
        (l.relocOff + (row * (2 * e.nLeaf) + t) * (2 + 2 * l.slotBits)) (2 + 2 * l.slotBits) e.w mem
      readBitsAt e.streamBase (l.transSubOff + row * l.subBits) l.subBits e.w mem =
          (Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf ⟨S', hS'⟩).val ∧
        metaVal % M = ((S'.orderIsoOfFin hS').symm ⟨xNew, mem_insert_self _ _⟩).val ∧
        (metaVal / M) % M =
          (DynamicMatching.matching scheme S' hS'.le ⟨xNew, mem_insert_self _ _⟩).val ∧
        numOps ≤ 2 * e.nLeaf ∧ numOps ≤ 8 * DynamicMatching.rounds scheme S.val + 12 ∧
        (∀ t < numOps, (code t / 4) / e.nLeaf < e.nLeaf) ∧
        (∀ (slots₀ : ℕ → ℕ) (reg₀ : ℕ) (a : Fin e.uLeaf) (ha_er : a ∈ S.val.erase xOld),
          (evalRelocOps e.nLeaf code numOps 0 (slots₀, reg₀)).1
            (DynamicMatching.matching scheme S' hS'.le ⟨a, mem_insert_of_mem ha_er⟩).val =
            slots₀ (DynamicMatching.matching scheme S.val S.property.le
              ⟨a, mem_of_mem_erase ha_er⟩).val)

/-- Two relocation code arrays that agree on `[idx, idx + k)` evaluate identically under
`evalRelocOps`. -/
theorem evalRelocOps_congr_code {α : Type*} {n' : ℕ} {c₁ c₂ : ℕ → ℕ} :
    ∀ (k idx : ℕ) (st : (ℕ → α) × α), (∀ t < k, c₁ (idx + t) = c₂ (idx + t)) →
      evalRelocOps n' c₁ k idx st = evalRelocOps n' c₂ k idx st
  | 0, _, _, _ => rfl
  | k + 1, idx, st, h => by
    dsimp only [evalRelocOps]
    rw [show c₁ idx = c₂ idx from by simpa using h 0 (Nat.zero_lt_succ k)]
    exact evalRelocOps_congr_code k (idx + 1) _ fun t ht => by
      simpa only [show idx + (t + 1) = (idx + 1) + t by omega] using h (t + 1) (Nat.succ_lt_succ ht)

/-- Running `k₁ + k₂` relocation instructions splits sequentially at `k₁`. -/
theorem evalRelocOps_add {α : Type*} (n' : ℕ) (code : ℕ → ℕ) :
    ∀ (k₁ k₂ idx : ℕ) (st : (ℕ → α) × α),
      evalRelocOps n' code (k₁ + k₂) idx st =
        evalRelocOps n' code k₂ (idx + k₁) (evalRelocOps n' code k₁ idx st)
  | 0, k₂, idx, st => by simp [evalRelocOps]
  | k₁ + 1, k₂, idx, st => by
    rw [Nat.add_right_comm k₁ 1 k₂]
    dsimp only [evalRelocOps, decodeRelocOp]
    rw [evalRelocOps_add n' code k₁ k₂ (idx + 1), Nat.add_right_comm idx 1 k₁, Nat.add_assoc]

/-- Running `k + 1` instructions steps `evalRelocStep` after the first `k` instructions. -/
theorem evalRelocOps_succ_right {α : Type*} (n' : ℕ) (code : ℕ → ℕ) (k idx : ℕ)
    (st : (ℕ → α) × α) :
    evalRelocOps n' code (k + 1) idx st =
      let (op, src, dst) := decodeRelocOp n' (code (idx + k))
      evalRelocStep op src dst (evalRelocOps n' code k idx st) := by
  rw [evalRelocOps_add]
  rfl

/-- Appending an encoded micro-instruction at index `numOps` applies one `evalRelocStep`. -/
theorem evalRelocOps_snoc {α : Type*} {n' numOps op src dst : ℕ}
    (hop : op < 4) (hsrc : src < n') (code : ℕ → ℕ) (st₀ : (ℕ → α) × α) :
    let code' := Function.update code numOps (encodeRelocOp n' op src dst)
    evalRelocOps n' code' (numOps + 1) 0 st₀ =
      evalRelocStep op src dst (evalRelocOps n' code numOps 0 st₀) := by
  intro code'
  rw [evalRelocOps_succ_right, zero_add,
    evalRelocOps_congr_code numOps 0 st₀ (fun t ht => Function.update_of_ne (by omega) _ _)]
  dsimp only [code']
  rw [Function.update_self, decode_encodeRelocOp hop hsrc]

/-- `MinimapTransRep` depends only on bits inside `[mmLookupEndOff e, mmTablesEndOff e l)`. -/
theorem MinimapTransRep.congr {e : MinimapEnv} {l : MinimapReplaceLayout}
    {scheme : DynamicMatching.Scheme e.uLeaf e.nLeaf} {mem mem' : ℕ → ℕ}
    (h : MinimapTransRep e l scheme mem)
    (heq : ∀ off width, mmLookupEndOff e ≤ off → off + width ≤ mmTablesEndOff e l →
      readBitsAt e.streamBase off width e.w mem' = readBitsAt e.streamBase off width e.w mem) :
    MinimapTransRep e l scheme mem' := by
  have htab : mmLookupEndOff e + e.uLeaf.choose e.nLeaf * e.nLeaf * e.uLeaf * l.subBits =
        mmTransMetaOff e l ∧
      mmTransMetaOff e l + e.uLeaf.choose e.nLeaf * e.nLeaf * e.uLeaf * (3 * l.slotBits) =
        mmRelocOff e l ∧
      mmRelocOff e l +
          e.uLeaf.choose e.nLeaf * e.nLeaf * e.uLeaf * (2 * e.nLeaf) * (2 + 2 * l.slotBits) =
        mmTablesEndOff e l := ⟨rfl, rfl, rfl⟩
  have hrd {off₀ idx count width : ℕ} (h1 : mmLookupEndOff e ≤ off₀) (h2 : idx < count)
      (h3 : off₀ + count * width ≤ mmTablesEndOff e l) :
      readBitsAt e.streamBase (off₀ + idx * width) width e.w mem' =
        readBitsAt e.streamBase (off₀ + idx * width) width e.w mem := by
    have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := width) h2
    exact heq _ _ (by omega) (by omega)
  refine { h with trans_eq := fun subIdx rOld xNew hxNew => ?_ }
  have hrow : (subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val <
      e.uLeaf.choose e.nLeaf * e.nLeaf * e.uLeaf := by
    have hsr : subIdx.val * e.nLeaf + rOld.val < e.uLeaf.choose e.nLeaf * e.nLeaf := by
      rw [Nat.mul_comm subIdx.val]
      exact Nat.mul_add_lt_mul_of_lt_of_lt subIdx.isLt rOld.isLt
    rw [Nat.mul_comm (subIdx.val * e.nLeaf + rOld.val)]
    exact Nat.mul_add_lt_mul_of_lt_of_lt hsr xNew.isLt
  have hts : readBitsAt e.streamBase (l.transSubOff + _ * l.subBits) l.subBits e.w mem' =
      readBitsAt e.streamBase (l.transSubOff + _ * l.subBits) l.subBits e.w mem :=
    hrd (by rw [h.transSubOff_eq]) hrow (by
      rw [h.transSubOff_eq]
      omega)
  have htm : readBitsAt e.streamBase (l.transMetaOff + _ * (3 * l.slotBits))
        (3 * l.slotBits) e.w mem' =
      readBitsAt e.streamBase (l.transMetaOff + _ * (3 * l.slotBits))
        (3 * l.slotBits) e.w mem :=
    hrd (by
        rw [h.transMetaOff_eq]
        omega)
      hrow (by
        rw [h.transMetaOff_eq]
        omega)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.trans_eq subIdx rOld xNew hxNew
  have hcode (t : ℕ) (ht : t < 2 * e.nLeaf) :
      readBitsAt e.streamBase (l.relocOff + (((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf +
          xNew.val) * (2 * e.nLeaf) + t) * (2 + 2 * l.slotBits)) (2 + 2 * l.slotBits) e.w mem' =
        readBitsAt e.streamBase (l.relocOff + (((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf +
          xNew.val) * (2 * e.nLeaf) + t) * (2 + 2 * l.slotBits)) (2 + 2 * l.slotBits) e.w mem :=
    hrd (by
        rw [h.relocOff_eq]
        omega)
      (by
        rw [Nat.mul_comm _ (2 * e.nLeaf)]
        exact Nat.mul_add_lt_mul_of_lt_of_lt hrow ht)
      (by
        rw [h.relocOff_eq]
        omega)
  dsimp only at h1 h2 h3 h4 h5 h6 h7 ⊢
  rw [hts, htm]
  refine ⟨h1, h2, h3, h4, h5, fun t ht => (hcode t (ht.trans_le h4)).symm ▸ h6 t ht,
    fun slots₀ reg₀ a ha_er => ?_⟩
  rw [evalRelocOps_congr_code _ 0 (slots₀, reg₀) fun t ht => by
    simpa only [zero_add] using hcode t (ht.trans_le h4)]
  exact h7 slots₀ reg₀ a ha_er

/-- Bundled runtime context `(leaf, layout)` for atomic leaf key replacement. -/
structure MinimapReplaceCtx where
  /-- Base leaf minimap context `(env, spill, loc)`. -/
  leaf : MinimapLeafCtx
  /-- Shared transition and relocation sub-table layout. -/
  layout : MinimapReplaceLayout
  deriving DecidableEq

/-- Faithful 21-word encoding of `MinimapReplaceCtx`. -/
word_enc_structure encMinimapReplaceCtx : MinimapReplaceCtx where
  leaf : encMinimapLeafCtx, layout : encMinimapReplaceLayout

instance : WordEncoding MinimapReplaceCtx := ⟨21, encMinimapReplaceCtx⟩

/-! ### Pure base-`K` digit splice and sorted-set rank shift -/

private theorem slot_off_bd {slotsBitOff idx n' mSp totalBits : ℕ} (hi : idx < n')
    (hbd : slotsBitOff + n' * mSp ≤ totalBits) :
    slotsBitOff + idx * mSp + mSp ≤ totalBits := by
  have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := mSp) hi
  omega

private theorem pack2_digit {K a r A B : ℕ} (hK : 0 < K) (hA : A < K ^ a) :
    ((A + K ^ a * B) / K ^ r) % K =
      if r < a then (A / K ^ r) % K else (B / K ^ (r - a)) % K := by
  by_cases hra : r < a
  · rw [ite_eq_left hra]
    have hsplit : K ^ a = K ^ r * (K * K ^ (a - r - 1)) := by
      rw [← pow_succ', ← Nat.pow_add]
      congr 1
      omega
    have hmul : A + K ^ a * B = A + (K * (K ^ (a - r - 1) * B)) * K ^ r := by
      rw [hsplit]
      ring
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.pow_pos hK), Nat.add_mul_mod_self_left]
  · rw [ite_eq_right hra]
    have hsplit : K ^ r = K ^ a * K ^ (r - a) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.mul_comm (K ^ a) B,
      Nat.add_mul_div_right _ _ (Nat.pow_pos hK), Nat.div_eq_zero_iff.mpr (.inr hA), zero_add]

private theorem mod_pow_digit {K a r x : ℕ} (hK : 0 < K) (hra : r < a) :
    ((x % K ^ a) / K ^ r) % K = (x / K ^ r) % K := by
  have hdm : x = x % K ^ a + K ^ a * (x / K ^ a) := (Nat.mod_add_div x (K ^ a)).symm
  conv_rhs => rw [hdm, pack2_digit hK (Nat.mod_lt x (Nat.pow_pos hK)), ite_eq_left hra]

private theorem div_pow_digit {K a b x : ℕ} : (x / K ^ a) / K ^ b = x / K ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]

private theorem eq_finFunctionFinEquiv_of_digits {K n x : ℕ} (hx : x < K ^ n)
    (sv : Fin n → Fin K) (h : ∀ r : Fin n, (x / K ^ r.val) % K = (sv r).val) :
    x = (finFunctionFinEquiv sv).val := by
  have hsym : finFunctionFinEquiv.symm (⟨x, hx⟩ : Fin (K ^ n)) = sv :=
    funext fun r => Fin.ext ((finFunctionFinEquiv_symm_apply_val ⟨x, hx⟩ r).trans (h r))
  exact congrArg Fin.val ((Equiv.symm_apply_eq finFunctionFinEquiv).mp hsym)

private def spliceBaseK (K rOld rNew kNew spillIdx pOld pOld1 pNew pNew1 pDiff : ℕ) : ℕ :=
  if rOld ≤ rNew then
    let lo := spillIdx % pOld
    let mid := (spillIdx / pOld1) % pDiff
    let hi := spillIdx / pNew1
    lo + pOld * (mid + pDiff * (kNew + K * hi))
  else
    let lo := spillIdx % pNew
    let mid := (spillIdx / pNew) % pDiff
    let hi := spillIdx / pOld1
    lo + pNew * (kNew + K * (mid + pDiff * hi))

private def oldRankOf (rOld rNew r : ℕ) : ℕ :=
  let j := if r < rNew then r else r - 1
  if j < rOld then j else j + 1

private theorem spliceBaseK_bounds_le {K n' rOld rNew kNew spillIdx : ℕ}
    (hrNew : rNew < n') (hkNew : kNew < K) (hsp : spillIdx < K ^ n') (hle : rOld ≤ rNew) :
    let out := spliceBaseK K rOld rNew kNew spillIdx
      (K ^ rOld) (K ^ (rOld + 1)) (K ^ rNew) (K ^ (rNew + 1)) (K ^ (rNew - rOld))
    out < K ^ n' ∧
    ∀ r < n', (out / K ^ r) % K =
      if r = rNew then kNew else (spillIdx / K ^ oldRankOf rOld rNew r) % K := by
  intro out
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) hkNew
  have hout_eq : out = spillIdx % K ^ rOld + K ^ rOld *
      ((spillIdx / K ^ (rOld + 1)) % K ^ (rNew - rOld) + K ^ (rNew - rOld) *
        (kNew + K ^ 1 * (spillIdx / K ^ (rNew + 1)))) := by
    dsimp only [out, spliceBaseK]
    rw [ite_eq_left hle, pow_one]
  have hlo : spillIdx % K ^ rOld < K ^ rOld := Nat.mod_lt _ (Nat.pow_pos hK)
  have hmid : (spillIdx / K ^ (rOld + 1)) % K ^ (rNew - rOld) < K ^ (rNew - rOld) :=
    Nat.mod_lt _ (Nat.pow_pos hK)
  have hhi : spillIdx / K ^ (rNew + 1) < K ^ (n' - rNew - 1) :=
    Nat.div_lt_of_lt_mul (by
      rwa [← Nat.pow_add, show rNew + 1 + (n' - rNew - 1) = n' by omega])
  have h3 := Cslib.ForMathlib.Nat.add_pow_mul_lt hlo
    (Cslib.ForMathlib.Nat.add_pow_mul_lt hmid
      (Cslib.ForMathlib.Nat.add_pow_mul_lt ((pow_one K).symm ▸ hkNew) hhi))
  rw [show rOld + (rNew - rOld + (1 + (n' - rNew - 1))) = n' by omega] at h3
  refine ⟨hout_eq ▸ h3, fun r hr => ?_⟩
  rw [hout_eq, pack2_digit hK hlo]
  by_cases h1r : r < rOld
  · rw [ite_eq_left h1r, ite_eq_right (by omega : r ≠ rNew),
      show oldRankOf rOld rNew r = r by
        dsimp only [oldRankOf]
        split_ifs <;> omega]
    exact mod_pow_digit hK h1r
  · rw [ite_eq_right h1r, pack2_digit hK hmid]
    by_cases h2r : r < rNew
    · rw [ite_eq_left (by omega : r - rOld < rNew - rOld), ite_eq_right (by omega : r ≠ rNew),
        show oldRankOf rOld rNew r = r + 1 by
          dsimp only [oldRankOf]
          rw [ite_eq_left h2r, ite_eq_right h1r],
        mod_pow_digit hK (by omega : r - rOld < rNew - rOld), div_pow_digit,
        show rOld + 1 + (r - rOld) = r + 1 by omega]
    · rw [ite_eq_right (by omega : ¬r - rOld < rNew - rOld),
        pack2_digit hK ((pow_one K).symm ▸ hkNew)]
      by_cases h3r : r = rNew
      · subst h3r
        rw [ite_eq_left (by omega : r - rOld - (r - rOld) < 1), ite_eq_left rfl, Nat.sub_self,
          pow_zero, Nat.div_one, Nat.mod_eq_of_lt hkNew]
      · rw [ite_eq_right (by omega : ¬r - rOld - (rNew - rOld) < 1), ite_eq_right h3r,
          show oldRankOf rOld rNew r = r by
            dsimp only [oldRankOf]
            split_ifs <;> omega,
          div_pow_digit, show rNew + 1 + (r - rOld - (rNew - rOld) - 1) = r by omega]

private theorem spliceBaseK_bounds_gt {K n' rOld rNew kNew spillIdx : ℕ}
    (hrOld : rOld < n') (hkNew : kNew < K) (hsp : spillIdx < K ^ n') (hgt : ¬rOld ≤ rNew) :
    let out := spliceBaseK K rOld rNew kNew spillIdx
      (K ^ rOld) (K ^ (rOld + 1)) (K ^ rNew) (K ^ (rNew + 1)) (K ^ (rOld - rNew))
    out < K ^ n' ∧
    ∀ r < n', (out / K ^ r) % K =
      if r = rNew then kNew else (spillIdx / K ^ oldRankOf rOld rNew r) % K := by
  intro out
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) hkNew
  have hout_eq : out = spillIdx % K ^ rNew + K ^ rNew *
      (kNew + K ^ 1 * ((spillIdx / K ^ rNew) % K ^ (rOld - rNew) + K ^ (rOld - rNew) *
        (spillIdx / K ^ (rOld + 1)))) := by
    dsimp only [out, spliceBaseK]
    rw [ite_eq_right hgt, pow_one]
  have hlo : spillIdx % K ^ rNew < K ^ rNew := Nat.mod_lt _ (Nat.pow_pos hK)
  have hmid : (spillIdx / K ^ rNew) % K ^ (rOld - rNew) < K ^ (rOld - rNew) :=
    Nat.mod_lt _ (Nat.pow_pos hK)
  have hhi : spillIdx / K ^ (rOld + 1) < K ^ (n' - rOld - 1) :=
    Nat.div_lt_of_lt_mul (by
      rwa [← Nat.pow_add, show rOld + 1 + (n' - rOld - 1) = n' by omega])
  have h3 := Cslib.ForMathlib.Nat.add_pow_mul_lt hlo
    (Cslib.ForMathlib.Nat.add_pow_mul_lt ((pow_one K).symm ▸ hkNew)
      (Cslib.ForMathlib.Nat.add_pow_mul_lt hmid hhi))
  rw [show rNew + (1 + (rOld - rNew + (n' - rOld - 1))) = n' by omega] at h3
  refine ⟨hout_eq ▸ h3, fun r hr => ?_⟩
  rw [hout_eq, pack2_digit hK hlo]
  by_cases h1r : r < rNew
  · rw [ite_eq_left h1r, ite_eq_right (by omega : r ≠ rNew),
      show oldRankOf rOld rNew r = r by
        dsimp only [oldRankOf]
        split_ifs <;> omega]
    exact mod_pow_digit hK h1r
  · rw [ite_eq_right h1r, pack2_digit hK ((pow_one K).symm ▸ hkNew)]
    by_cases h2r : r = rNew
    · subst h2r
      rw [ite_eq_left (by omega : r - r < 1), ite_eq_left rfl, Nat.sub_self, pow_zero,
        Nat.div_one, Nat.mod_eq_of_lt hkNew]
    · rw [ite_eq_right (by omega : ¬r - rNew < 1), ite_eq_right h2r, pack2_digit hK hmid]
      by_cases h3r : r ≤ rOld
      · rw [ite_eq_left (by omega : r - rNew - 1 < rOld - rNew),
          show oldRankOf rOld rNew r = r - 1 by
            dsimp only [oldRankOf]
            split_ifs <;> omega,
          mod_pow_digit hK (by omega : r - rNew - 1 < rOld - rNew), div_pow_digit,
          show rNew + (r - rNew - 1) = r - 1 by omega]
      · rw [ite_eq_right (by omega : ¬r - rNew - 1 < rOld - rNew),
          show oldRankOf rOld rNew r = r by
            dsimp only [oldRankOf]
            split_ifs <;> omega,
          div_pow_digit, show rOld + 1 + (r - rNew - 1 - (rOld - rNew)) = r by omega]

private theorem spliceBaseK_bounds {K n' rOld rNew kNew spillIdx : ℕ}
    (hrOld : rOld < n') (hrNew : rNew < n') (hkNew : kNew < K) (hsp : spillIdx < K ^ n') :
    let d := if rOld ≤ rNew then rNew - rOld else rOld - rNew
    let out := spliceBaseK K rOld rNew kNew spillIdx
      (K ^ rOld) (K ^ (rOld + 1)) (K ^ rNew) (K ^ (rNew + 1)) (K ^ d)
    out < K ^ n' ∧
    ∀ r < n', (out / K ^ r) % K =
      if r = rNew then kNew else (spillIdx / K ^ oldRankOf rOld rNew r) % K := by
  by_cases hle : rOld ≤ rNew
  · simpa only [ite_eq_left hle] using spliceBaseK_bounds_le hrNew hkNew hsp hle
  · simpa only [ite_eq_right hle] using spliceBaseK_bounds_gt hrOld hkNew hsp hle

private theorem orderEmbOfFin_erase_eq {α : Type*} [LinearOrder α] {n' : ℕ}
    (S : Finset α) (hS : S.card = n') (r₀ : Fin n')
    (hSe : (S.erase (S.orderEmbOfFin hS r₀)).card = n' - 1) :
    ∀ j : Fin (n' - 1),
      (S.erase (S.orderEmbOfFin hS r₀)).orderEmbOfFin hSe j =
        S.orderEmbOfFin hS
          ⟨if j.val < r₀.val then j.val else j.val + 1, by
            have hj := j.isLt
            have hr := r₀.isLt
            split_ifs <;> omega⟩ := by
  let f : Fin (n' - 1) → α := fun j =>
    S.orderEmbOfFin hS
      ⟨if j.val < r₀.val then j.val else j.val + 1, by
        have hj := j.isLt
        have hr := r₀.isLt
        split_ifs <;> omega⟩
  have hf_mem : ∀ j, f j ∈ S.erase (S.orderEmbOfFin hS r₀) := fun j => by
    refine mem_erase.mpr ⟨fun heq => ?_, S.orderEmbOfFin_mem hS _⟩
    have hval := congrArg Fin.val ((S.orderEmbOfFin hS).injective heq)
    dsimp only at hval
    split_ifs at hval <;> omega
  have hf_mono : StrictMono f := fun j₁ j₂ hlt => by
    apply (S.orderEmbOfFin hS).strictMono
    rw [Fin.lt_def] at hlt ⊢
    dsimp only
    split_ifs <;> omega
  exact fun j => (congrFun (Finset.orderEmbOfFin_unique hSe hf_mem hf_mono) j).symm

private theorem orderEmbOfFin_congr_set {α : Type*} [LinearOrder α]
    {A B : Finset α} {m : ℕ} (hA : A.card = m) (hB : B.card = m) (hAB : A = B) (j : Fin m) :
    A.orderEmbOfFin hA j = B.orderEmbOfFin hB j := by
  subst hAB
  rfl

private theorem orderEmbOfFin_replace_eq {α : Type*} [LinearOrder α] {n' : ℕ}
    (S : Finset α) (hS : S.card = n') (rOld rNew : Fin n') {xNew : α}
    (hS' : (insert xNew (S.erase (S.orderEmbOfFin hS rOld))).card = n')
    (hrNew : (insert xNew (S.erase (S.orderEmbOfFin hS rOld))).orderEmbOfFin hS' rNew = xNew)
    (r : Fin n') (hr_ne : r ≠ rNew) :
    have hold_lt : oldRankOf rOld.val rNew.val r.val < n' := by
      dsimp only [oldRankOf]
      have := rOld.isLt
      have := rNew.isLt
      have := r.isLt
      split_ifs <;> omega
    (insert xNew (S.erase (S.orderEmbOfFin hS rOld))).orderEmbOfFin hS' r =
      S.orderEmbOfFin hS ⟨oldRankOf rOld.val rNew.val r.val, hold_lt⟩ := by
  intro hold_lt
  set xOld := S.orderEmbOfFin hS rOld
  have hSe : (S.erase xOld).card = n' - 1 := by
    rw [card_erase_of_mem (S.orderEmbOfFin_mem hS rOld), hS]
  have hxNew : xNew ∉ S.erase xOld := by
    intro hmem
    have hcard : (insert xNew (S.erase xOld)).card = n' - 1 := by
      rw [insert_eq_of_mem hmem, hSe]
    have := rOld.isLt
    omega
  have herase :
      (insert xNew (S.erase xOld)).erase
        ((insert xNew (S.erase xOld)).orderEmbOfFin hS' rNew) = S.erase xOld := by
    rw [hrNew]
    exact erase_insert hxNew
  have hS'e :
      ((insert xNew (S.erase xOld)).erase
        ((insert xNew (S.erase xOld)).orderEmbOfFin hS' rNew)).card = n' - 1 := by
    rw [herase]
    exact hSe
  have hr_ne_val : r.val ≠ rNew.val := Fin.val_ne_of_ne hr_ne
  let j : Fin (n' - 1) :=
    ⟨if r.val < rNew.val then r.val else r.val - 1, by
      have := r.isLt
      have := rNew.isLt
      split_ifs <;> omega⟩
  have hj_rNew : (⟨if j.val < rNew.val then j.val else j.val + 1, by
      have := j.isLt
      have := rNew.isLt
      split_ifs <;> omega⟩ : Fin n') = r := by
    apply Fin.ext
    dsimp only [j]
    split_ifs <;> omega
  have h1 := orderEmbOfFin_erase_eq (insert xNew (S.erase xOld)) hS' rNew hS'e j
  rw [hj_rNew] at h1
  rw [← h1, orderEmbOfFin_congr_set hS'e hSe herase j, orderEmbOfFin_erase_eq S hS rOld hSe j]
  rfl

/-! ### Relocation micro-instruction loop -/

/-- Runtime arguments `(w, streamBase, nLeaf, slotBits, relocOff, memBits, slotsBitOff, row)` for
`minimapRelocStepProg` and `minimapRelocLoopProg`. -/
structure RelocArgs where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Leaf slot capacity `n'`. -/
  nLeaf : ℕ
  /-- Slot index bit width `slotBits`. -/
  slotBits : ℕ
  /-- Starting bit offset of `relocTab` in `streamBase`. -/
  relocOff : ℕ
  /-- Bit width of each payload slot (`memBits ≤ 2 * w`). -/
  memBits : ℕ
  /-- Starting bit offset of the leaf's `nLeaf` payload slots in `streamBase`. -/
  slotsBitOff : ℕ
  /-- Precomputed transition row index `(subIdx * nLeaf + rOld) * uLeaf + xNew`. -/
  row : ℕ
  deriving DecidableEq

/-- Faithful 8-word encoding of `RelocArgs`. -/
word_enc_structure encRelocArgs : RelocArgs where
  w : wordWords, streamBase : wordWords, nLeaf : wordWords, slotBits : wordWords,
  relocOff : wordWords, memBits : wordWords, slotsBitOff : wordWords, row : wordWords

instance : WordEncoding RelocArgs := ⟨8, encRelocArgs⟩

/-- Loop register state `(idx, regLo, regHi)` of `minimapRelocStepProg`. -/
structure RelocState where
  /-- Current relocation micro-instruction index (`0 ≤ idx ≤ numOps`). -/
  idx : ℕ
  /-- Low `w`-bit word of the temporary two-word slot register. -/
  regLo : ℕ
  /-- High `w`-bit word of the temporary two-word slot register. -/
  regHi : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `RelocState`. -/
word_enc_structure encRelocState : RelocState where
  idx : wordWords, regLo : wordWords, regHi : wordWords

instance : WordEncoding RelocState := ⟨3, encRelocState⟩

/-- Bundled validity hypotheses for running `minimapRelocLoopProg` for `numOps` steps on `a`
starting at state `s₀`. -/
structure RelocValid (w totalBits numOps : ℕ) (a : RelocArgs) (s₀ : Memory.State) : Prop where
  /-- Word width equals `w`. -/
  env_w : a.w = w
  /-- Slot index bit width is positive. -/
  slotBits_pos : 1 ≤ a.slotBits
  /-- Micro-instruction entry width `2 + 2 * slotBits` fits in a machine word. -/
  relocEntry_le_w : 2 + 2 * a.slotBits ≤ w
  /-- Payload slot bit width fits in two machine words (`≤ 2 * w`). -/
  memBits_le : a.memBits ≤ 2 * w
  /-- Micro-instruction count does not exceed the row capacity `2 * nLeaf`. -/
  numOps_le : numOps ≤ 2 * a.nLeaf
  /-- Packed payload slots lie inside `[0, totalBits)`. -/
  slots_bd : a.slotsBitOff + a.nLeaf * a.memBits ≤ totalBits
  /-- Row `a.row` of `relocTab` lies inside `[0, totalBits)`. -/
  reloc_bd : a.relocOff + (a.row * (2 * a.nLeaf) + 2 * a.nLeaf) * (2 + 2 * a.slotBits) ≤ totalBits
  /-- Payload slots are disjoint from row `a.row` of `relocTab`. -/
  disj_reloc : a.slotsBitOff + a.nLeaf * a.memBits ≤
      a.relocOff + a.row * (2 * a.nLeaf) * (2 + 2 * a.slotBits) ∨
    a.relocOff + (a.row * (2 * a.nLeaf) + 2 * a.nLeaf) * (2 + 2 * a.slotBits) ≤ a.slotsBitOff
  /-- Initial memory state is word-bounded. -/
  wf : Memory.WellFormed w s₀
  /-- Unified bitstream is allocated below `s₀.frontier`. -/
  frontier_le : a.streamBase + packedWords totalBits 1 w ≤ s₀.frontier
  /-- Every micro-instruction in `[0, numOps)` decodes a valid destination slot `dst < nLeaf`. -/
  code_bds : ∀ t < numOps,
    (readBitsAt a.streamBase
      (a.relocOff + (a.row * (2 * a.nLeaf) + t) * (2 + 2 * a.slotBits))
      (2 + 2 * a.slotBits) w s₀.mem / 4) / a.nLeaf < a.nLeaf

/-- Single relocation micro-instruction step executing `op ∈ {0, 1, 2}` from `relocTab` using
two registers `(regLo, regHi)` and zero scratch memory. -/
@[expose] def minimapRelocStepProg : RelocArgs × RelocState → Memory.Prog RelocState
  | (a, st) => do
    let entryBits ← pure (2 + 2 * a.slotBits)
    let relocBit ← pure (a.relocOff + (a.row * (2 * a.nLeaf) + st.idx) * entryBits)
    let raw ← readBitsAtGenProg ⟨a.streamBase, relocBit, entryBits, a.w⟩
    let op ← pure (raw % 4)
    let rest ← pure (raw / 4)
    let src ← pure (rest % a.nLeaf)
    let dst ← pure (rest / a.nLeaf)
    let srcOff ← pure (a.slotsBitOff + src * a.memBits)
    let dstOff ← pure (a.slotsBitOff + dst * a.memBits)
    if op = 0 then
      let (lo, hi) ← readLeafSlotGenProg ⟨a.streamBase, srcOff, a.memBits, a.w⟩
      writeLeafSlotGenProg (⟨a.streamBase, dstOff, a.memBits, a.w⟩, (lo, hi))
      pure ⟨st.idx + 1, st.regLo, st.regHi⟩
    else if op = 1 then
      let (lo, hi) ← readLeafSlotGenProg ⟨a.streamBase, srcOff, a.memBits, a.w⟩
      pure ⟨st.idx + 1, lo, hi⟩
    else
      writeLeafSlotGenProg (⟨a.streamBase, dstOff, a.memBits, a.w⟩, (st.regLo, st.regHi))
      pure ⟨st.idx + 1, st.regLo, st.regHi⟩

/-- Visible safety domain for `minimapRelocStepProg`. -/
@[expose] def MinimapRelocStepPre (w : ℕ) : RelocArgs × RelocState → Memory.State → Prop
  | (a, st), s =>
    ∃ totalBits,
      a.w = w ∧ 1 ≤ a.slotBits ∧ 2 + 2 * a.slotBits ≤ w ∧ a.memBits ≤ 2 * w ∧
      st.idx < 2 * a.nLeaf ∧ a.slotsBitOff + a.nLeaf * a.memBits ≤ totalBits ∧
      a.relocOff + (a.row * (2 * a.nLeaf) + 2 * a.nLeaf) * (2 + 2 * a.slotBits) ≤ totalBits ∧
      Fits w totalBits ∧ a.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      (readBitsAt a.streamBase
        (a.relocOff + (a.row * (2 * a.nLeaf) + st.idx) * (2 + 2 * a.slotBits))
        (2 + 2 * a.slotBits) w s.mem / 4) / a.nLeaf < a.nLeaf

private theorem reloc_entry_bd {a : RelocArgs} {idx totalBits : ℕ} (hidx : idx < 2 * a.nLeaf)
    (hbd : a.relocOff + (a.row * (2 * a.nLeaf) + 2 * a.nLeaf) * (2 + 2 * a.slotBits) ≤ totalBits) :
    a.relocOff + (a.row * (2 * a.nLeaf) + idx) * (2 + 2 * a.slotBits) + (2 + 2 * a.slotBits) ≤
      totalBits := by
  have h2 := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := 2 + 2 * a.slotBits)
    (show a.row * (2 * a.nLeaf) + idx < a.row * (2 * a.nLeaf) + 2 * a.nLeaf by omega)
  omega

private theorem reloc_disj_slots {a : RelocArgs} {idx : ℕ} (hidx : idx < 2 * a.nLeaf)
    (hdisj : a.slotsBitOff + a.nLeaf * a.memBits ≤
        a.relocOff + a.row * (2 * a.nLeaf) * (2 + 2 * a.slotBits) ∨
      a.relocOff + (a.row * (2 * a.nLeaf) + 2 * a.nLeaf) * (2 + 2 * a.slotBits) ≤ a.slotsBitOff) :
    a.relocOff + (a.row * (2 * a.nLeaf) + idx) * (2 + 2 * a.slotBits) + (2 + 2 * a.slotBits) ≤
        a.slotsBitOff ∨
      a.slotsBitOff + a.nLeaf * a.memBits ≤
        a.relocOff + (a.row * (2 * a.nLeaf) + idx) * (2 + 2 * a.slotBits) := by
  have hhi := reloc_entry_bd hidx le_rfl
  have hlo : a.row * (2 * a.nLeaf) * (2 + 2 * a.slotBits) ≤
      (a.row * (2 * a.nLeaf) + idx) * (2 + 2 * a.slotBits) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  rcases hdisj with hd1 | hd2
  · right
    omega
  · left
    omega

theorem realizes_minimapRelocStep :
    Realizes .exact minimapRelocStepProg WordEncoding.encode WordEncoding.encode
      MinimapRelocStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_readLeafSlotGen, realizes_writeLeafSlotGen]
  all_goals
    clear hwords
    rcases d with ⟨a, st⟩
    obtain ⟨totalBits, rfl, hslb1, hreb_w, hmSp, hidx_lt, hsl_bd, hrel_bd, hfit_tb, hfr, hdst_lt⟩ :=
      h
    have hw_pos : 0 < a.w := by omega
    have hn1 : 0 < a.nLeaf := by omega
    have h4_lt : 4 < 2 ^ a.w :=
      (by decide : 4 < 2 ^ 4).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hrel_end := reloc_entry_bd hidx_lt hrel_bd
    have hreb_lt : 2 + 2 * a.slotBits < 2 ^ a.w := hreb_w.trans_lt Nat.lt_two_pow_self
    have h2n_le : a.row * (2 * a.nLeaf) + 2 * a.nLeaf ≤ totalBits :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 + 2 * a.slotBits)).trans
        ((Nat.le_add_left _ _).trans hrel_bd)
    have hcell_le : a.row * (2 * a.nLeaf) + st.idx ≤
        (a.row * (2 * a.nLeaf) + st.idx) * (2 + 2 * a.slotBits) :=
      Nat.le_mul_of_pos_right _ (by omega)
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, LeafSlotPre, Fits] at *
    set raw := readBitsAt a.streamBase
      (a.relocOff + (a.row * (2 * a.nLeaf) + st.idx) * (2 + 2 * a.slotBits))
      (2 + 2 * a.slotBits) a.w s.mem
    have hraw_lt : raw < 2 ^ a.w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hreb_w)
    have hsrc_lt : (raw / 4) % a.nLeaf < a.nLeaf := Nat.mod_lt _ hn1
    have hsrc_bd : a.slotsBitOff + (raw / 4 % a.nLeaf) * a.memBits + a.memBits ≤ totalBits :=
      slot_off_bd hsrc_lt hsl_bd
    have hdst_bd : a.slotsBitOff + (raw / 4 / a.nLeaf) * a.memBits + a.memBits ≤ totalBits :=
      slot_off_bd hdst_lt hsl_bd
    have hdiv1 : raw / 4 ≤ raw := Nat.div_le_self _ _
    have hmod1 : raw % 4 ≤ raw := Nat.mod_le _ _
    have hdiv2 : raw / 4 / a.nLeaf ≤ raw / 4 := Nat.div_le_self _ _
    have hmod2 : raw / 4 % a.nLeaf ≤ raw / 4 := Nat.mod_le _ _
    try rw [clientState_readLeafSlotGenProg]
  all_goals first
    | omega
    | exact ⟨totalBits, rfl, hw_pos, hreb_w, by omega, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hmSp, hsrc_bd, fun _ => by omega, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hmSp, hdst_bd, fun _ => by omega, hfr⟩

/-- Bounded `iterate` loop executing `numOps` relocation micro-instructions. -/
def minimapRelocLoopProg : (RelocArgs × RelocState) × ℕ → Memory.Prog RelocState
  | ((args, st), numOps) => iterate minimapRelocStepProg args numOps st

/-- Uniform parameter-free `Realizes .exact` certificate for `minimapRelocLoopProg`. -/
theorem realizes_minimapRelocLoop :
    Realizes .exact minimapRelocLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((args, st), numOps) s =>
        iterationSafe minimapRelocStepProg MinimapRelocStepPre w args numOps st s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := RelocArgs)) (WordEncoding.encode (α := RelocState))
    realizes_minimapRelocStep fun ⟨a, st⟩ s => by
      dsimp only [minimapRelocStepProg]
      simp only [pure_bind, memoryCost_bind', memoryCost_readBitsAtGenProg]
      omega

private theorem relocSlot_write_update {base slotsBitOff mSp w n' dst mLo mHi : ℕ}
    {mem : ℕ → ℕ} (hw : 0 < w) (hdst : dst < n')
    (hlo : mLo < 2 ^ min mSp w) (hhi : mHi < 2 ^ (mSp - w)) :
    let mem' := writeLeafSlot base (slotsBitOff + dst * mSp) mSp w mem mLo mHi
    (∀ off width, (off + width ≤ slotsBitOff ∨ slotsBitOff + n' * mSp ≤ off) →
      readBitsAt base off width w mem' = readBitsAt base off width w mem) ∧
    (∀ b < n', readLeafSlotVal base (slotsBitOff + b * mSp) mSp w mem' =
      Function.update (fun i => readLeafSlotVal base (slotsBitOff + i * mSp) mSp w mem)
        dst (mLo + mHi * 2 ^ w) b) := by
  intro mem'
  have hdst_end := slot_off_bd (slotsBitOff := slotsBitOff) (mSp := mSp) hdst le_rfl
  refine ⟨fun off width hdisj => readBitsAt_writeLeafSlot_of_disjoint hw (by omega) mem,
    fun b hb => ?_⟩
  by_cases hbd : b = dst
  · subst hbd
    rw [Function.update_self]
    dsimp only [mem', readLeafSlotVal]
    rw [readLeafSlot_writeLeafSlot_self hw hlo hhi]
  · rw [Function.update_of_ne hbd]
    have hdisj : slotsBitOff + dst * mSp + mSp ≤ slotsBitOff + b * mSp ∨
        slotsBitOff + b * mSp + mSp ≤ slotsBitOff + dst * mSp := by
      rcases lt_or_gt_of_ne hbd with hlt | hgt
      · right
        have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := mSp) hlt
        omega
      · left
        have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := mSp) hgt
        omega
    dsimp only [mem', readLeafSlotVal]
    rw [readLeafSlot_writeLeafSlot_of_disjoint hw hdisj]

theorem minimapRelocStep_framedTriple {w totalBits numOps : ℕ} {a : RelocArgs}
    {st : RelocState} {s₀ t : Memory.State} (hr : RelocValid w totalBits numOps a s₀)
    (hidx_num : st.idx < numOps) (hfr_t : t.frontier = s₀.frontier) (hwf_t : Memory.WellFormed w t)
    (hlo_lt : st.regLo < 2 ^ min a.memBits w) (hhi_lt : st.regHi < 2 ^ (a.memBits - w))
    (hbits : ∀ off width,
      (off + width ≤ a.slotsBitOff ∨ a.slotsBitOff + a.nLeaf * a.memBits ≤ off) →
      readBitsAt a.streamBase off width w t.mem = readBitsAt a.streamBase off width w s₀.mem) :
    let raw := readBitsAt a.streamBase
      (a.relocOff + (a.row * (2 * a.nLeaf) + st.idx) * (2 + 2 * a.slotBits))
      (2 + 2 * a.slotBits) w s₀.mem
    let res := evalRelocStep (raw % 4) ((raw / 4) % a.nLeaf) ((raw / 4) / a.nLeaf)
      (fun i => readLeafSlotVal a.streamBase (a.slotsBitOff + i * a.memBits) a.memBits w t.mem,
        st.regLo + st.regHi * 2 ^ w)
    Memory.FramedTriple w t (minimapRelocStepProg (a, st)) 14
      (Set.Ico a.streamBase (a.streamBase + packedWords totalBits 1 w)) fun st' t' =>
        st'.idx = st.idx + 1 ∧ st'.regLo < 2 ^ min a.memBits w ∧
        st'.regHi < 2 ^ (a.memBits - w) ∧ t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        (∀ off width,
          (off + width ≤ a.slotsBitOff ∨ a.slotsBitOff + a.nLeaf * a.memBits ≤ off) →
          readBitsAt a.streamBase off width w t'.mem = readBitsAt a.streamBase off width w s₀.mem) ∧
        (∀ b < a.nLeaf,
          readLeafSlotVal a.streamBase (a.slotsBitOff + b * a.memBits) a.memBits w t'.mem =
            res.1 b) ∧
        st'.regLo + st'.regHi * 2 ^ w = res.2 := by
  intro raw res
  have hw : 0 < w := by
    have := hr.relocEntry_le_w
    omega
  have hidx_2n : st.idx < 2 * a.nLeaf := hidx_num.trans_le hr.numOps_le
  have hsrc_lt : (raw / 4) % a.nLeaf < a.nLeaf := Nat.mod_lt _ (by omega)
  have hdst_lt : (raw / 4) / a.nLeaf < a.nLeaf := hr.code_bds st.idx hidx_num
  have hrel_end := reloc_entry_bd hidx_2n hr.reloc_bd
  have hraw_t := hbits _ _ (reloc_disj_slots hidx_2n hr.disj_reloc)
  set srcOff := a.slotsBitOff + (raw / 4 % a.nLeaf) * a.memBits
  set dstOff := a.slotsBitOff + (raw / 4 / a.nLeaf) * a.memBits
  have hfr_t' : a.streamBase + packedWords totalBits 1 w ≤ t.frontier := hfr_t.symm ▸ hr.frontier_le
  have hsb := readLeafSlot_bounds a.streamBase srcOff a.memBits w t.mem
  have hread := readLeafSlotGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨a.streamBase, srcOff, a.memBits, a.w⟩) (s := t) hr.env_w hw
    (slot_off_bd hsrc_lt hr.slots_bd) hfr_t'
  have hwrite (mLo mHi : ℕ) := writeLeafSlotGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨a.streamBase, dstOff, a.memBits, a.w⟩) (mLo := mLo) (mHi := mHi) (s := t) hr.env_w
    hr.memBits_le (slot_off_bd hdst_lt hr.slots_bd) hwf_t hfr_t'
  dsimp only [minimapRelocStepProg]
  simp only [pure_bind]
  refine (readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨a.streamBase, a.relocOff + (a.row * (2 * a.nLeaf) + st.idx) * (2 + 2 * a.slotBits),
      2 + 2 * a.slotBits, a.w⟩) (s := t) hr.env_w hw (by
        dsimp only
        omega) hfr_t').call_eq (c₂ := 12)
    (Set.empty_subset _) ?_
  rw [hraw_t]
  dsimp only [res, evalRelocStep]
  by_cases h0 : raw % 4 = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    refine hread.call_eq (c₂ := 8) (Set.empty_subset _) ?_
    refine (hwrite _ _).call (c₂ := 0) subset_rfl fun _ t' ht' _ => ?_
    rw [ht']
    obtain ⟨hbu, hsu⟩ := relocSlot_write_update hw hdst_lt hsb.1 hsb.2.1 (mem := t.mem)
    exact Memory.FramedTriple.pure ⟨rfl, hlo_lt, hhi_lt, hfr_t,
      ⟨hwf_t.frontier_fits, writeLeafSlot_lt_two_pow hr.memBits_le hwf_t.mem_fits⟩,
      fun off width hd => (hbu off width hd).trans (hbits off width hd), hsu, rfl⟩
  · rw [ite_eq_right h0, ite_eq_right h0]
    by_cases h1 : raw % 4 = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      refine hread.call_eq (c₂ := 8) (Set.empty_subset _) ?_
      exact (Memory.FramedTriple.pure ⟨rfl, hsb.1, hsb.2.1, hfr_t, hwf_t, hbits,
        fun _ _ => rfl, rfl⟩).mono (Nat.zero_le _) fun _ _ h => h
    · rw [ite_eq_right h1, ite_eq_right h1]
      refine (hwrite st.regLo st.regHi).call (c₂ := 4) subset_rfl fun _ t' ht' _ => ?_
      rw [ht']
      obtain ⟨hbu, hsu⟩ := relocSlot_write_update hw hdst_lt hlo_lt hhi_lt (mem := t.mem)
      exact (Memory.FramedTriple.pure ⟨rfl, hlo_lt, hhi_lt, hfr_t,
        ⟨hwf_t.frontier_fits, writeLeafSlot_lt_two_pow hr.memBits_le hwf_t.mem_fits⟩,
        fun off width hd => (hbu off width hd).trans (hbits off width hd), hsu, rfl⟩).mono
        (Nat.zero_le _) fun _ _ h => h

private theorem minimapRelocLoop_core {w totalBits numOps : ℕ} {a : RelocArgs} {s₀ : Memory.State}
    (hr : RelocValid w totalBits numOps a s₀) :
    let code₀ (t : ℕ) := readBitsAt a.streamBase
      (a.relocOff + (a.row * (2 * a.nLeaf) + t) * (2 + 2 * a.slotBits))
      (2 + 2 * a.slotBits) w s₀.mem
    iterationSafe minimapRelocStepProg (fun w x t => Fits w totalBits → MinimapRelocStepPre w x t)
      w a numOps ⟨0, 0, 0⟩ s₀ ∧
    Memory.FramedTriple w s₀ (minimapRelocLoopProg ((a, ⟨0, 0, 0⟩), numOps)) (14 * numOps)
      (Set.Ico a.streamBase (a.streamBase + packedWords totalBits 1 w)) fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (∀ off width,
          (off + width ≤ a.slotsBitOff ∨ a.slotsBitOff + a.nLeaf * a.memBits ≤ off) →
          readBitsAt a.streamBase off width w t.mem =
            readBitsAt a.streamBase off width w s₀.mem) ∧
        (∀ b < a.nLeaf,
          readLeafSlotVal a.streamBase (a.slotsBitOff + b * a.memBits) a.memBits w t.mem =
            (evalRelocOps a.nLeaf code₀ numOps 0
              (fun i => readLeafSlotVal a.streamBase (a.slotsBitOff + i * a.memBits)
                a.memBits w s₀.mem, 0)).1 b) := by
  intro code₀
  let slots₀ : ℕ → ℕ := fun i =>
    readLeafSlotVal a.streamBase (a.slotsBitOff + i * a.memBits) a.memBits w s₀.mem
  refine Memory.FramedTriple.iterate
    (fun k st t =>
      st.idx = k ∧ st.regLo < 2 ^ min a.memBits w ∧ st.regHi < 2 ^ (a.memBits - w) ∧
      t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ off width,
        (off + width ≤ a.slotsBitOff ∨ a.slotsBitOff + a.nLeaf * a.memBits ≤ off) →
        readBitsAt a.streamBase off width w t.mem =
          readBitsAt a.streamBase off width w s₀.mem) ∧
      (∀ b < a.nLeaf,
        readLeafSlotVal a.streamBase (a.slotsBitOff + b * a.memBits) a.memBits w t.mem =
          (evalRelocOps a.nLeaf code₀ k 0 (slots₀, 0)).1 b) ∧
      st.regLo + st.regHi * 2 ^ w = (evalRelocOps a.nLeaf code₀ k 0 (slots₀, 0)).2)
    ⟨rfl, Nat.two_pow_pos _, Nat.two_pow_pos _, rfl, hr.wf, fun _ _ _ => rfl, fun _ _ => rfl,
      by simp [evalRelocOps]⟩
    (fun k hk st t ⟨hidx, hlo, hhi, hfr_t, hwf_t, hbits, hsl, hreg⟩ _ => by
      have hk2n : k < 2 * a.nLeaf := hk.trans_le hr.numOps_le
      have hsrc : (code₀ k / 4) % a.nLeaf < a.nLeaf := Nat.mod_lt _ (by omega)
      have hdst : (code₀ k / 4) / a.nLeaf < a.nLeaf := hr.code_bds k hk
      have hraw_t : readBitsAt a.streamBase
          (a.relocOff + (a.row * (2 * a.nLeaf) + st.idx) * (2 + 2 * a.slotBits))
          (2 + 2 * a.slotBits) w t.mem = code₀ k := by
        rw [hidx]
        exact hbits _ _ (reloc_disj_slots hk2n hr.disj_reloc)
      refine ⟨fun hfit_tb => ⟨totalBits, hr.env_w, hr.slotBits_pos, hr.relocEntry_le_w,
        hr.memBits_le, hidx ▸ hk2n, hr.slots_bd, hr.reloc_bd, hfit_tb,
        hfr_t.symm ▸ hr.frontier_le, hraw_t.symm ▸ hdst⟩, ?_⟩
      refine (minimapRelocStep_framedTriple hr (hidx ▸ hk) hfr_t hwf_t hlo hhi hbits).mono
        le_rfl fun st' t' ⟨hi', hlo', hhi', hfr', hwf', hbits', hsl', hreg'⟩ => ?_
      refine ⟨hidx ▸ hi', hlo', hhi', hfr', hwf', hbits', fun b hb => ?_, ?_⟩
      · rw [hsl' b hb, evalRelocOps_succ_right, zero_add, hidx]
        dsimp only [decodeRelocOp, evalRelocStep]
        split_ifs <;> dsimp only
        · by_cases hbd : b = (code₀ k / 4) / a.nLeaf
          · subst hbd
            rw [Function.update_self, Function.update_self, hsl _ hsrc]
          · rw [Function.update_of_ne hbd, Function.update_of_ne hbd, hsl b hb]
        · exact hsl b hb
        · by_cases hbd : b = (code₀ k / 4) / a.nLeaf
          · subst hbd
            rw [Function.update_self, Function.update_self, hreg]
          · rw [Function.update_of_ne hbd, Function.update_of_ne hbd, hsl b hb]
      · rw [hreg', evalRelocOps_succ_right, zero_add, hidx]
        dsimp only [decodeRelocOp, evalRelocStep]
        split_ifs <;> dsimp only
        · exact hreg
        · exact hsl _ hsrc
        · exact hreg)
    fun _ _ ⟨_, _, _, hfr', hwf', hbits', hsl', _⟩ _ => ⟨hfr', hwf', hbits', hsl'⟩

/-- `Memory.FramedTriple` specification for `minimapRelocLoopProg`, proving cost `≤ 14 * numOps`,
bitstream-confined frame, disjoint-bit preservation, and exact agreement with `evalRelocOps`. -/
theorem minimapRelocLoop_framedTriple {w totalBits numOps : ℕ} {a : RelocArgs} {s₀ : Memory.State}
    (hr : RelocValid w totalBits numOps a s₀) :
    let code₀ (t : ℕ) := readBitsAt a.streamBase
      (a.relocOff + (a.row * (2 * a.nLeaf) + t) * (2 + 2 * a.slotBits))
      (2 + 2 * a.slotBits) w s₀.mem
    Memory.FramedTriple w s₀ (minimapRelocLoopProg ((a, ⟨0, 0, 0⟩), numOps)) (14 * numOps)
      (Set.Ico a.streamBase (a.streamBase + packedWords totalBits 1 w)) fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (∀ off width,
          (off + width ≤ a.slotsBitOff ∨ a.slotsBitOff + a.nLeaf * a.memBits ≤ off) →
          readBitsAt a.streamBase off width w t.mem =
            readBitsAt a.streamBase off width w s₀.mem) ∧
        (∀ b < a.nLeaf,
          readLeafSlotVal a.streamBase (a.slotsBitOff + b * a.memBits) a.memBits w t.mem =
            (evalRelocOps a.nLeaf code₀ numOps 0
              (fun i => readLeafSlotVal a.streamBase (a.slotsBitOff + i * a.memBits)
                a.memBits w s₀.mem, 0)).1 b) :=
  (minimapRelocLoop_core hr).2

/-- Iteration safety certificate for `minimapRelocLoopProg` under `Fits w totalBits`. -/
theorem iterationSafe_minimapRelocLoop {w totalBits numOps : ℕ} {a : RelocArgs} {s₀ : Memory.State}
    (hr : RelocValid w totalBits numOps a s₀) (hfit_tb : Fits w totalBits) :
    iterationSafe minimapRelocStepProg MinimapRelocStepPre w a numOps ⟨0, 0, 0⟩ s₀ :=
  iterationSafe_imp (minimapRelocLoop_core hr).1 (fun _ => rfl) fun _ _ h => h hfit_tb

/-! ### Internal transition-table lookup and base-`K` spillover splice subroutines -/

private structure SpliceArgs where
  radix : ℕ
  rOld : ℕ
  rNew : ℕ
  kNew : ℕ
  spillIdx : ℕ
  pOld : ℕ
  pOld1 : ℕ
  pNew : ℕ
  pNew1 : ℕ
  pDiff : ℕ
  deriving DecidableEq

private word_enc_structure encSpliceArgs : SpliceArgs where
  radix : wordWords, rOld : wordWords, rNew : wordWords, kNew : wordWords, spillIdx : wordWords,
  pOld : wordWords, pOld1 : wordWords, pNew : wordWords, pNew1 : wordWords, pDiff : wordWords

private instance : WordEncoding SpliceArgs := ⟨10, encSpliceArgs⟩

private def spliceBaseKGenProg (a : SpliceArgs) : Memory.Prog ℕ := do
  if a.rOld ≤ a.rNew then
    let lo ← pure (a.spillIdx % a.pOld)
    let q1 ← pure (a.spillIdx / a.pOld1)
    let mid ← pure (q1 % a.pDiff)
    let hi ← pure (a.spillIdx / a.pNew1)
    let t1 ← pure (a.kNew + a.radix * hi)
    let t2 ← pure (mid + a.pDiff * t1)
    pure (lo + a.pOld * t2)
  else
    let lo ← pure (a.spillIdx % a.pNew)
    let q1 ← pure (a.spillIdx / a.pNew)
    let mid ← pure (q1 % a.pDiff)
    let hi ← pure (a.spillIdx / a.pOld1)
    let t1 ← pure (mid + a.pDiff * hi)
    let t2 ← pure (a.kNew + a.radix * t1)
    pure (lo + a.pNew * t2)

private def SpliceBaseKPre (w : ℕ) (a : SpliceArgs) (_s : Memory.State) : Prop :=
  a.radix < 2 ^ w ∧ a.kNew < a.radix ∧
  1 ≤ a.pOld ∧ 1 ≤ a.pOld1 ∧ 1 ≤ a.pNew ∧ 1 ≤ a.pNew1 ∧ 1 ≤ a.pDiff ∧
  a.spillIdx < 2 ^ w ∧
  spliceBaseK a.radix a.rOld a.rNew a.kNew a.spillIdx
    a.pOld a.pOld1 a.pNew a.pNew1 a.pDiff < 2 ^ w

private theorem spliceBaseK_framedTriple {w : ℕ} (a : SpliceArgs) (s : Memory.State) :
    Memory.FramedTriple w s (spliceBaseKGenProg a) 0 ∅ fun r t =>
      r = spliceBaseK a.radix a.rOld a.rNew a.kNew a.spillIdx
        a.pOld a.pOld1 a.pNew a.pNew1 a.pDiff ∧ t = s := by
  dsimp only [spliceBaseKGenProg, spliceBaseK]
  split_ifs <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem add_mul_parts_lt {u p v b : ℕ} (hp : 1 ≤ p) (h : u + p * v < b) :
    p * v < b ∧ v < b :=
  let h1 : p * v < b := (Nat.le_add_left _ _).trans_lt h
  ⟨h1, (Nat.le_mul_of_pos_left v hp).trans_lt h1⟩

private theorem realizes_spliceBaseKGen :
    Realizes .exact spliceBaseKGenProg WordEncoding.encode WordEncoding.encode
      SpliceBaseKPre (fun _ _ => 0) := by
  realize
  all_goals
    clear hwords
    obtain ⟨hKw, hkNew, hpO, hpO1, hpN, hpN1, hpD, hsp_w, hout_w⟩ := h
    have hK1 : 1 ≤ d.radix := by omega
    have hdiv_lt : ∀ a b, a < 2 ^ w → a / b < 2 ^ w :=
      fun a b ha => (Nat.div_le_self a b).trans_lt ha
    have hmod_lt : ∀ a b, a < 2 ^ w → a % b < 2 ^ w :=
      fun a b ha => (Nat.mod_le a b).trans_lt ha
    have hqO1 := hdiv_lt d.spillIdx d.pOld1 hsp_w
    have hqN := hdiv_lt d.spillIdx d.pNew hsp_w
    have hqN1 := hdiv_lt d.spillIdx d.pNew1 hsp_w
    have hmO := hmod_lt d.spillIdx d.pOld hsp_w
    have hmN := hmod_lt d.spillIdx d.pNew hsp_w
    have hm1 := hmod_lt (d.spillIdx / d.pOld1) d.pDiff hqO1
    have hm2 := hmod_lt (d.spillIdx / d.pNew) d.pDiff hqN
    try dsimp only [Fits] at *
  all_goals first
    | omega
    | (have hle : d.rOld ≤ d.rNew := by omega
       dsimp only [spliceBaseK] at hout_w
       rw [ite_eq_left hle] at hout_w
       obtain ⟨hpOt2, ht2⟩ := add_mul_parts_lt hpO hout_w
       obtain ⟨hpDt1, ht1⟩ := add_mul_parts_lt hpD ht2
       obtain ⟨hKhi, _⟩ := add_mul_parts_lt hK1 ht1
       omega)
    | (have hnle : ¬d.rOld ≤ d.rNew := by omega
       dsimp only [spliceBaseK] at hout_w
       rw [ite_eq_right hnle] at hout_w
       obtain ⟨hpNt2, ht2⟩ := add_mul_parts_lt hpN hout_w
       obtain ⟨hKt1, ht1⟩ := add_mul_parts_lt hK1 ht2
       obtain ⟨hpDhi, _⟩ := add_mul_parts_lt hpD ht1
       omega)

private structure TransQuery where
  ctx : MinimapTablesCtx
  subIdx : ℕ
  rOld : ℕ
  xNew : ℕ
  deriving DecidableEq

private word_enc_structure encTransQuery : TransQuery where
  ctx : encMinimapTablesCtx, subIdx : wordWords, rOld : wordWords, xNew : wordWords

private instance : WordEncoding TransQuery := ⟨17, encTransQuery⟩

private structure TransResult where
  row : ℕ
  subIdx' : ℕ
  rNew : ℕ
  bNew : ℕ
  numOps : ℕ
  deriving DecidableEq

private word_enc_structure encTransResult : TransResult where
  row : wordWords, subIdx' : wordWords, rNew : wordWords, bNew : wordWords, numOps : wordWords

private instance : WordEncoding TransResult := ⟨5, encTransResult⟩

private def minimapReadTransGenProg (q : TransQuery) : Memory.Prog TransResult := do
  let e := q.ctx.env
  let l := q.ctx.layout
  let row ← pure ((q.subIdx * e.nLeaf + q.rOld) * e.uLeaf + q.xNew)
  let subIdx' ← readBitsAtGenProg ⟨e.streamBase, l.transSubOff + row * l.subBits, l.subBits, e.w⟩
  let metaBits ← pure (3 * l.slotBits)
  let metaVal ← readBitsAtGenProg ⟨e.streamBase, l.transMetaOff + row * metaBits, metaBits, e.w⟩
  let mRad ← pure (2 * e.nLeaf + 1)
  let rNew ← pure (metaVal % mRad)
  let qMeta ← pure (metaVal / mRad)
  let bNew ← pure (qMeta % mRad)
  let numOps ← pure (qMeta / mRad)
  pure ⟨row, subIdx', rNew, bNew, numOps⟩

private def MinimapReadTransPre (w : ℕ) (q : TransQuery) (s : Memory.State) : Prop :=
  let e := q.ctx.env
  let l := q.ctx.layout
  ∃ totalBits,
    e.w = w ∧ 1 ≤ l.subBits ∧ l.subBits ≤ w ∧
    1 ≤ l.slotBits ∧ 3 * l.slotBits ≤ w ∧ 2 * e.nLeaf + 1 < 2 ^ w ∧
    q.subIdx < e.uLeaf.choose e.nLeaf ∧ q.rOld < e.nLeaf ∧ q.xNew < e.uLeaf ∧
    l.transSubOff = mmLookupEndOff e ∧
    l.transMetaOff = mmTransMetaOff e l ∧
    mmTablesEndOff e l ≤ totalBits ∧ Fits w totalBits ∧
    e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem trans_row_offs_lt {totalBits subIdx rOld xNew : ℕ} {e : MinimapEnv}
    {l : MinimapReplaceLayout} (hsub : subIdx < e.uLeaf.choose e.nLeaf) (hrOld : rOld < e.nLeaf)
    (hxNew : xNew < e.uLeaf) (hsb1 : 1 ≤ l.subBits) (hslb1 : 1 ≤ l.slotBits)
    (htso : l.transSubOff = mmLookupEndOff e) (htmo : l.transMetaOff = mmTransMetaOff e l)
    (htab_bd : mmTablesEndOff e l ≤ totalBits) :
    let row := (subIdx * e.nLeaf + rOld) * e.uLeaf + xNew
    row < e.uLeaf.choose e.nLeaf * e.nLeaf * e.uLeaf ∧
    l.transSubOff + row * l.subBits < totalBits ∧
    l.transMetaOff + row * (3 * l.slotBits) < totalBits := by
  intro row
  have hsr : subIdx * e.nLeaf + rOld < e.uLeaf.choose e.nLeaf * e.nLeaf := by stride_omega
  have hrow : row < e.uLeaf.choose e.nLeaf * e.nLeaf * e.uLeaf := by dsimp only [row]; stride_omega
  unfold mmTablesEndOff mmRelocOff at htab_bd
  rw [htso, htmo]
  clear * - hrow hsb1 hslb1 htab_bd
  generalize row = r at hrow ⊢
  exact ⟨by stride_omega, by stride_omega⟩

private theorem minimapReadTrans_framedTriple {w totalBits : ℕ} {q : TransQuery} {s : Memory.State}
    (hew : q.ctx.env.w = w) (hsb1 : 1 ≤ q.ctx.layout.subBits)
    (hsub_w : q.ctx.layout.subBits ≤ w) (hslb1 : 1 ≤ q.ctx.layout.slotBits)
    (hsub_lt : q.subIdx < q.ctx.env.uLeaf.choose q.ctx.env.nLeaf)
    (hrOld_lt : q.rOld < q.ctx.env.nLeaf) (hxNew_lt : q.xNew < q.ctx.env.uLeaf)
    (htso : q.ctx.layout.transSubOff = mmLookupEndOff q.ctx.env)
    (htmo : q.ctx.layout.transMetaOff = mmTransMetaOff q.ctx.env q.ctx.layout)
    (htab_bd : mmTablesEndOff q.ctx.env q.ctx.layout ≤ totalBits)
    (hfr : q.ctx.env.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    let e := q.ctx.env
    let l := q.ctx.layout
    let row := (q.subIdx * e.nLeaf + q.rOld) * e.uLeaf + q.xNew
    let subIdx' := readBitsAt e.streamBase (l.transSubOff + row * l.subBits) l.subBits w s.mem
    let metaVal := readBitsAt e.streamBase (l.transMetaOff + row * (3 * l.slotBits))
      (3 * l.slotBits) w s.mem
    let mRad := 2 * e.nLeaf + 1
    Memory.FramedTriple w s (minimapReadTransGenProg q) 4 ∅ fun out t =>
      out = ⟨row, subIdx', metaVal % mRad, (metaVal / mRad) % mRad,
        (metaVal / mRad) / mRad⟩ ∧ t = s := by
  have hw : 0 < w := by omega
  obtain ⟨_, hts_lt, htm_lt⟩ :=
    trans_row_offs_lt hsub_lt hrOld_lt hxNew_lt hsb1 hslb1 htso htmo htab_bd
  dsimp only [minimapReadTransGenProg]
  simp only [pure_bind]
  refine (readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨q.ctx.env.streamBase, q.ctx.layout.transSubOff + _ * q.ctx.layout.subBits,
      q.ctx.layout.subBits, q.ctx.env.w⟩) (s := s) hew hw hts_lt hfr).call_eq (c₂ := 2)
    subset_rfl ?_
  refine (readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨q.ctx.env.streamBase, q.ctx.layout.transMetaOff + _ * (3 * q.ctx.layout.slotBits),
      3 * q.ctx.layout.slotBits, q.ctx.env.w⟩) (s := s) hew hw htm_lt hfr).call_eq (c₂ := 0)
    subset_rfl ?_
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem realizes_minimapReadTransGen :
    Realizes .exact minimapReadTransGenProg WordEncoding.encode WordEncoding.encode
      MinimapReadTransPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    obtain ⟨totalBits, rfl, hsb1, hsub_w, hslb1, hmeta_w, h2n1,
      hsub_lt, hrOld_lt, hxNew_lt, htso_eq, htmo_eq, htab_bd, hfit_tb, hfr⟩ := h
    have hw_pos : 0 < d.ctx.env.w := by omega
    obtain ⟨hrow_lt, htso_lt, htmo_lt⟩ :=
      trans_row_offs_lt hsub_lt hrOld_lt hxNew_lt hsb1 hslb1 htso_eq htmo_eq htab_bd
    set row := (d.subIdx * d.ctx.env.nLeaf + d.rOld) * d.ctx.env.uLeaf + d.xNew
    have hrow_le_sub : row ≤ row * d.ctx.layout.subBits := Nat.le_mul_of_pos_right _ hsb1
    have hsr_le_row : d.subIdx * d.ctx.env.nLeaf + d.rOld ≤
        (d.subIdx * d.ctx.env.nLeaf + d.rOld) * d.ctx.env.uLeaf :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hsub_le_sr : d.subIdx ≤ d.subIdx * d.ctx.env.nLeaf :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hmeta_lt_pow : 3 * d.ctx.layout.slotBits < 2 ^ d.ctx.env.w :=
      hmeta_w.trans_lt Nat.lt_two_pow_self
    set metaVal := readBitsAt d.ctx.env.streamBase
      (d.ctx.layout.transMetaOff + row * (3 * d.ctx.layout.slotBits))
      (3 * d.ctx.layout.slotBits) d.ctx.env.w s.mem
    have hmeta_lt_w : metaVal < 2 ^ d.ctx.env.w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hmeta_w)
    have hm_div : metaVal / (2 * d.ctx.env.nLeaf + 1) ≤ metaVal := Nat.div_le_self _ _
    have hm_mod : metaVal % (2 * d.ctx.env.nLeaf + 1) ≤ metaVal := Nat.mod_le _ _
    have hm_div2 : metaVal / (2 * d.ctx.env.nLeaf + 1) / (2 * d.ctx.env.nLeaf + 1) ≤
        metaVal / (2 * d.ctx.env.nLeaf + 1) := Nat.div_le_self _ _
    have hm_mod2 : metaVal / (2 * d.ctx.env.nLeaf + 1) % (2 * d.ctx.env.nLeaf + 1) ≤
        metaVal / (2 * d.ctx.env.nLeaf + 1) := Nat.mod_le _ _
    repeat rw [clientState_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits] at *
  all_goals first
    | omega
    | exact ⟨totalBits, rfl, hw_pos, hsub_w, htso_lt, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hmeta_w, htmo_lt, hfr⟩

private structure SpillUpdateArgs where
  env : MinimapEnv
  rOld : ℕ
  rNew : ℕ
  kNew : ℕ
  spillIdx : ℕ
  deriving DecidableEq

private word_enc_structure encSpillUpdateArgs : SpillUpdateArgs where
  env : encMinimapEnv, rOld : wordWords, rNew : wordWords, kNew : wordWords, spillIdx : wordWords

private instance : WordEncoding SpillUpdateArgs := ⟨13, encSpillUpdateArgs⟩

private def minimapUpdateSpillGenProg (u : SpillUpdateArgs) : Memory.Prog ℕ := do
  let dDiff ← if u.rOld ≤ u.rNew then pure (u.rNew - u.rOld) else pure (u.rOld - u.rNew)
  let pOld ← readBitsAtGenProg
    ⟨u.env.streamBase, u.env.mmTabBitOff + u.rOld * u.env.hdrBits, u.env.hdrBits, u.env.w⟩
  let pOld1 ← readBitsAtGenProg
    ⟨u.env.streamBase, u.env.mmTabBitOff + (u.rOld + 1) * u.env.hdrBits, u.env.hdrBits, u.env.w⟩
  let pNew ← readBitsAtGenProg
    ⟨u.env.streamBase, u.env.mmTabBitOff + u.rNew * u.env.hdrBits, u.env.hdrBits, u.env.w⟩
  let pNew1 ← readBitsAtGenProg
    ⟨u.env.streamBase, u.env.mmTabBitOff + (u.rNew + 1) * u.env.hdrBits, u.env.hdrBits, u.env.w⟩
  let pDiff ← readBitsAtGenProg
    ⟨u.env.streamBase, u.env.mmTabBitOff + dDiff * u.env.hdrBits, u.env.hdrBits, u.env.w⟩
  spliceBaseKGenProg ⟨u.env.spillRadix, u.rOld, u.rNew, u.kNew, u.spillIdx,
    pOld, pOld1, pNew, pNew1, pDiff⟩

private def MinimapUpdateSpillPre (w : ℕ) (u : SpillUpdateArgs) (s : Memory.State) : Prop :=
  ∃ totalBits,
    u.env.w = w ∧ u.env.spillRadix < 2 ^ w ∧
    0 < u.env.hdrBits ∧ u.env.hdrBits ≤ w ∧ u.env.spillRadix ^ u.env.nLeaf ≤ 2 ^ w ∧
    u.rOld < u.env.nLeaf ∧ u.rNew < u.env.nLeaf ∧ u.kNew < u.env.spillRadix ∧
    u.spillIdx < u.env.spillRadix ^ u.env.nLeaf ∧
    (∀ r ≤ u.env.nLeaf,
      readBitsAt u.env.streamBase (u.env.mmTabBitOff + r * u.env.hdrBits) u.env.hdrBits w s.mem =
        u.env.spillRadix ^ r) ∧
    mmLookupEndOff u.env ≤ totalBits ∧ Fits w totalBits ∧
    u.env.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem minimapUpdateSpill_framedTriple {w totalBits : ℕ} {u : SpillUpdateArgs}
    {s : Memory.State} (hew : u.env.w = w) (hhdr_pos : 0 < u.env.hdrBits)
    (hhdr_w : u.env.hdrBits ≤ w) (hrOld : u.rOld < u.env.nLeaf) (hrNew : u.rNew < u.env.nLeaf)
    (htab_bd : mmLookupEndOff u.env ≤ totalBits)
    (hfr : u.env.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    let dDiff := if u.rOld ≤ u.rNew then u.rNew - u.rOld else u.rOld - u.rNew
    let rd (r : ℕ) := readBitsAt u.env.streamBase (u.env.mmTabBitOff + r * u.env.hdrBits)
      u.env.hdrBits w s.mem
    Memory.FramedTriple w s (minimapUpdateSpillGenProg u) 10 ∅ fun out t =>
      out = spliceBaseK u.env.spillRadix u.rOld u.rNew u.kNew u.spillIdx
        (rd u.rOld) (rd (u.rOld + 1)) (rd u.rNew) (rd (u.rNew + 1)) (rd dDiff) ∧ t = s := by
  have hw : 0 < w := hhdr_pos.trans_le hhdr_w
  have hrt (r : ℕ) (hr : r ≤ u.env.nLeaf) :=
    readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
      (a := ⟨u.env.streamBase, u.env.mmTabBitOff + r * u.env.hdrBits, u.env.hdrBits, u.env.w⟩)
      (s := s) hew hw (minimap_powK_off_lt hhdr_pos hr htab_bd) hfr
  have hstep (dDiff : ℕ) (hd_le : dDiff ≤ u.env.nLeaf) :
      Memory.FramedTriple w s (do
        let pOld ← readBitsAtGenProg
          ⟨u.env.streamBase, u.env.mmTabBitOff + u.rOld * u.env.hdrBits, u.env.hdrBits, u.env.w⟩
        let pOld1 ← readBitsAtGenProg
          ⟨u.env.streamBase, u.env.mmTabBitOff + (u.rOld + 1) * u.env.hdrBits, u.env.hdrBits,
            u.env.w⟩
        let pNew ← readBitsAtGenProg
          ⟨u.env.streamBase, u.env.mmTabBitOff + u.rNew * u.env.hdrBits, u.env.hdrBits, u.env.w⟩
        let pNew1 ← readBitsAtGenProg
          ⟨u.env.streamBase, u.env.mmTabBitOff + (u.rNew + 1) * u.env.hdrBits, u.env.hdrBits,
            u.env.w⟩
        let pDiff ← readBitsAtGenProg
          ⟨u.env.streamBase, u.env.mmTabBitOff + dDiff * u.env.hdrBits, u.env.hdrBits, u.env.w⟩
        spliceBaseKGenProg ⟨u.env.spillRadix, u.rOld, u.rNew, u.kNew, u.spillIdx,
          pOld, pOld1, pNew, pNew1, pDiff⟩) 10 ∅ fun out t =>
        out = spliceBaseK u.env.spillRadix u.rOld u.rNew u.kNew u.spillIdx
          (readBitsAt u.env.streamBase (u.env.mmTabBitOff + u.rOld * u.env.hdrBits)
            u.env.hdrBits w s.mem)
          (readBitsAt u.env.streamBase (u.env.mmTabBitOff + (u.rOld + 1) * u.env.hdrBits)
            u.env.hdrBits w s.mem)
          (readBitsAt u.env.streamBase (u.env.mmTabBitOff + u.rNew * u.env.hdrBits)
            u.env.hdrBits w s.mem)
          (readBitsAt u.env.streamBase (u.env.mmTabBitOff + (u.rNew + 1) * u.env.hdrBits)
            u.env.hdrBits w s.mem)
          (readBitsAt u.env.streamBase (u.env.mmTabBitOff + dDiff * u.env.hdrBits)
            u.env.hdrBits w s.mem) ∧ t = s := by
    refine (hrt _ hrOld.le).call_eq (c₂ := 8) subset_rfl ?_
    refine (hrt _ (Nat.succ_le_of_lt hrOld)).call_eq (c₂ := 6) subset_rfl ?_
    refine (hrt _ hrNew.le).call_eq (c₂ := 4) subset_rfl ?_
    refine (hrt _ (Nat.succ_le_of_lt hrNew)).call_eq (c₂ := 2) subset_rfl ?_
    refine (hrt _ hd_le).call_eq (c₂ := 0) subset_rfl ?_
    exact spliceBaseK_framedTriple _ s
  dsimp only [minimapUpdateSpillGenProg]
  by_cases hle : u.rOld ≤ u.rNew
  · rw [ite_eq_left hle, ite_eq_left hle, pure_bind]
    exact hstep (u.rNew - u.rOld) (by omega)
  · rw [ite_eq_right hle, ite_eq_right hle, pure_bind]
    exact hstep (u.rOld - u.rNew) (by omega)

private theorem realizes_minimapUpdateSpillGen :
    Realizes .exact minimapUpdateSpillGenProg WordEncoding.encode WordEncoding.encode
      MinimapUpdateSpillPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_spliceBaseKGen]
  all_goals
    clear hwords
    obtain ⟨totalBits, rfl, hKw, hhdr_pos, hhdr_w, hKn_w,
      hrOld_lt, hrNew_lt, hkNew_lt, hsp_lt, hpow_eq, htab_bd, hfit_tb, hfr⟩ := h
    have hw_pos : 0 < d.env.w := hhdr_pos.trans_le hhdr_w
    have hK_pos : 0 < d.env.spillRadix := Nat.lt_of_le_of_lt (Nat.zero_le _) hkNew_lt
    have hpow_off (r : ℕ) (hr : r ≤ d.env.nLeaf) :=
      minimap_powK_off_lt hhdr_pos hr htab_bd
    have hsp_bd := spliceBaseK_bounds hrOld_lt hrNew_lt hkNew_lt hsp_lt
    have hn1_le : d.env.nLeaf + 1 ≤ (d.env.nLeaf + 1) * d.env.hdrBits :=
      Nat.le_mul_of_pos_right _ hhdr_pos
    have hpow_bd : d.env.mmTabBitOff + (d.env.nLeaf + 1) * d.env.hdrBits ≤ totalBits := by
      stride_omega
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, SpliceBaseKPre, Fits] at *
  all_goals first
    | omega
    | exact (hpow_off _ (by omega)).trans hfit_tb
    | exact ⟨totalBits, rfl, hw_pos, hhdr_w, hpow_off _ (by omega), hfr⟩
    | (rw [hpow_eq _ hrOld_lt.le, hpow_eq _ (by omega : d.rOld + 1 ≤ d.env.nLeaf),
         hpow_eq _ hrNew_lt.le, hpow_eq _ (by omega : d.rNew + 1 ≤ d.env.nLeaf),
         hpow_eq _ (by omega : d.rNew - d.rOld ≤ d.env.nLeaf)]
       rw [ite_eq_left (by omega : d.rOld ≤ d.rNew)] at hsp_bd
       exact ⟨hKw, hkNew_lt, Nat.pow_pos hK_pos, Nat.pow_pos hK_pos, Nat.pow_pos hK_pos,
         Nat.pow_pos hK_pos, Nat.pow_pos hK_pos, hsp_lt.trans_le hKn_w, hsp_bd.1.trans_le hKn_w⟩)
    | (rw [hpow_eq _ hrOld_lt.le, hpow_eq _ (by omega : d.rOld + 1 ≤ d.env.nLeaf),
         hpow_eq _ hrNew_lt.le, hpow_eq _ (by omega : d.rNew + 1 ≤ d.env.nLeaf),
         hpow_eq _ (by omega : d.rOld - d.rNew ≤ d.env.nLeaf)]
       rw [ite_eq_right (by omega : ¬d.rOld ≤ d.rNew)] at hsp_bd
       exact ⟨hKw, hkNew_lt, Nat.pow_pos hK_pos, Nat.pow_pos hK_pos, Nat.pow_pos hK_pos,
         Nat.pow_pos hK_pos, Nat.pow_pos hK_pos, hsp_lt.trans_le hKn_w, hsp_bd.1.trans_le hKn_w⟩)

/-! ### Atomic fixed-capacity leaf key replacement (`Minimap.replace`) -/

/-- Parameter-free `Memory.Prog` realizing atomic fixed-capacity leaf replacement
(`Minimap.replace`) on `(ctx, (xOld, newEntry))`. -/
def minimapReplaceGenProg : MinimapReplaceCtx × (ℕ × LeafEntry) → Memory.Prog Unit
  | (ctx, (xOld, newEntry)) => do
    let e := ctx.leaf.env
    let l := ctx.layout
    let hdr ← readBitsAtGenProg ⟨e.streamBase, ctx.leaf.loc.hdrBitOff, e.hdrBits, e.w⟩
    let lkp ← minimapLookupHeaderGenProg (e, (hdr, xOld))
    if lkp.found = 0 then pure ()
    else
      let kPowN ← readBitsAtGenProg
        ⟨e.streamBase, e.mmTabBitOff + e.nLeaf * e.hdrBits, e.hdrBits, e.w⟩
      let tr ← minimapReadTransGenProg ⟨⟨e, l⟩, hdr / kPowN, lkp.rank, newEntry.key⟩
      let sw ← packLeafSpilloverGenProg (ctx.leaf.spill, (newEntry.quot, newEntry.val))
      let spillIdx' ← minimapUpdateSpillGenProg
        ⟨e, lkp.rank, tr.rNew, sw.spill, hdr % kPowN⟩
      let hdr' ← pure (spillIdx' + kPowN * tr.subIdx')
      let _ ← minimapRelocLoopProg
        ((⟨e.w, e.streamBase, e.nLeaf, l.slotBits, l.relocOff, ctx.leaf.spill.memBits,
            ctx.leaf.loc.slotsBitOff, tr.row⟩, ⟨0, 0, 0⟩), tr.numOps)
      writeLeafSlotGenProg
        (⟨e.streamBase, ctx.leaf.loc.slotsBitOff + tr.bNew * ctx.leaf.spill.memBits,
          ctx.leaf.spill.memBits, e.w⟩, (sw.mLo, sw.mHi))
      writeBitsAtGenProg (⟨e.streamBase, ctx.leaf.loc.hdrBitOff, e.hdrBits, e.w⟩, hdr')

/-- Visible safety domain for `minimapReplaceGenProg`. -/
@[expose] def MinimapReplacePre (w : ℕ) : MinimapReplaceCtx × (ℕ × LeafEntry) → Memory.State → Prop
  | (ctx, (xOld, newEntry)), s =>
    ∃ totalBits Q scheme enc,
      LeafCtxValid w totalBits Q ctx.leaf.spill.valBound ctx.leaf scheme enc s ∧
      MinimapTransRep ctx.leaf.env ctx.layout scheme s.mem ∧
      mmTablesEndOff ctx.leaf.env ctx.layout ≤ totalBits ∧
      (ctx.leaf.loc.slotsBitOff + ctx.leaf.env.nLeaf * ctx.leaf.spill.memBits ≤
          ctx.layout.relocOff ∨
        mmTablesEndOff ctx.leaf.env ctx.layout ≤ ctx.leaf.loc.slotsBitOff) ∧
      newEntry.quot < Q ∧ newEntry.val < ctx.leaf.spill.valBound ∧
      xOld < ctx.leaf.env.uLeaf ∧ newEntry.key < ctx.leaf.env.uLeaf ∧
      Fits w totalBits ∧
      (∀ (hxOld : xOld < ctx.leaf.env.uLeaf) (hxNew : newEntry.key < ctx.leaf.env.uLeaf),
        ⟨xOld, hxOld⟩ ∈ Minimap.activeSet enc →
        ⟨newEntry.key, hxNew⟩ ∉ (Minimap.activeSet enc).erase ⟨xOld, hxOld⟩)

section
variable {w totalBits Q V : ℕ} {ctx : MinimapReplaceCtx}
  {scheme : DynamicMatching.Scheme ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf}
  {enc : Minimap.FixedEncoded ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf (Q * V)} {s : Memory.State}

private theorem spillRadix_bounds {e : MinimapEnv} {X : ℕ}
    {sch : DynamicMatching.Scheme e.uLeaf e.nLeaf} {mem : ℕ → ℕ}
    (htab : MinimapTablesRep e X sch mem) :
    e.spillRadix < 2 ^ e.w ∧ e.spillRadix ^ e.nLeaf < 2 ^ e.w := by
  have h2w : 2 ^ e.hdrBits ≤ 2 ^ e.w := Nat.pow_le_pow_right two_pos htab.hdrBits_le_w
  have h1 := htab.powK_eq 1 htab.nLeaf_pos
  rw [pow_one] at h1
  have hn := htab.powK_eq e.nLeaf le_rfl
  exact ⟨(h1 ▸ readBitsAt_lt _ _ _ _ _).trans_le h2w,
    (hn ▸ readBitsAt_lt _ _ _ _ _).trans_le h2w⟩

private theorem matching_congr_set {U' n' : ℕ} (sch : DynamicMatching.Scheme U' n')
    {A B : Finset (Fin U')} (hA : A.card ≤ n') (hB : B.card ≤ n') (hAB : A = B)
    {a : Fin U'} (haA : a ∈ A) (haB : a ∈ B) :
    DynamicMatching.matching sch A hA ⟨a, haA⟩ = DynamicMatching.matching sch B hB ⟨a, haB⟩ := by
  subst hAB
  rfl

private abbrev repNumOps (e : MinimapEnv) (l : MinimapReplaceLayout) (w row : ℕ)
    (mem : ℕ → ℕ) : ℕ :=
  let metaVal := readBitsAt e.streamBase (l.transMetaOff + row * (3 * l.slotBits))
    (3 * l.slotBits) w mem
  (metaVal / (2 * e.nLeaf + 1)) / (2 * e.nLeaf + 1)

private structure TransEqSpec (e : MinimapEnv) (l : MinimapReplaceLayout)
    (sch : DynamicMatching.Scheme e.uLeaf e.nLeaf) (mem : ℕ → ℕ)
    (subIdx : Fin (e.uLeaf.choose e.nLeaf)) (rOld : Fin e.nLeaf)
    (S : { S : Finset (Fin e.uLeaf) // S.card = e.nLeaf }) {xOld xNew : Fin e.uLeaf}
    (hxOld : xOld ∈ S.val) (hxNew : xNew ∉ S.val.erase xOld)
    (hS' : (insert xNew (S.val.erase xOld)).card = e.nLeaf) : Prop where
  sub_eq : readBitsAt e.streamBase
      (l.transSubOff + ((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) * l.subBits)
      l.subBits e.w mem =
    (Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf ⟨insert xNew (S.val.erase xOld), hS'⟩).val
  rNew_eq : readBitsAt e.streamBase
      (l.transMetaOff + ((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) *
        (3 * l.slotBits)) (3 * l.slotBits) e.w mem % (2 * e.nLeaf + 1) =
    (((insert xNew (S.val.erase xOld)).orderIsoOfFin hS').symm ⟨xNew, mem_insert_self _ _⟩).val
  bNew_eq : readBitsAt e.streamBase
      (l.transMetaOff + ((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) *
        (3 * l.slotBits)) (3 * l.slotBits) e.w mem / (2 * e.nLeaf + 1) % (2 * e.nLeaf + 1) =
    (DynamicMatching.matching sch (insert xNew (S.val.erase xOld)) hS'.le
      ⟨xNew, mem_insert_self _ _⟩).val
  numOps_le : repNumOps e l e.w ((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) mem ≤
    2 * e.nLeaf
  numOps_rounds : repNumOps e l e.w ((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) mem ≤
    8 * DynamicMatching.rounds sch S.val + 12
  code_bds : ∀ t < repNumOps e l e.w ((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) mem,
    (readBitsAt e.streamBase
      (l.relocOff + (((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) *
        (2 * e.nLeaf) + t) * (2 + 2 * l.slotBits)) (2 + 2 * l.slotBits) e.w mem / 4) / e.nLeaf <
      e.nLeaf
  rel_eq : ∀ (slots₀ : ℕ → ℕ) (reg₀ : ℕ) (a : Fin e.uLeaf) (ha_er : a ∈ S.val.erase xOld),
    (evalRelocOps e.nLeaf (fun t => readBitsAt e.streamBase
        (l.relocOff + (((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) *
          (2 * e.nLeaf) + t) * (2 + 2 * l.slotBits)) (2 + 2 * l.slotBits) e.w mem)
      (repNumOps e l e.w ((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) mem)
      0 (slots₀, reg₀)).1
      (DynamicMatching.matching sch (insert xNew (S.val.erase xOld)) hS'.le
        ⟨a, mem_insert_of_mem ha_er⟩).val =
      slots₀ (DynamicMatching.matching sch S.val S.property.le ⟨a, mem_of_mem_erase ha_er⟩).val

private theorem trans_eq_of_eq {e : MinimapEnv} {l : MinimapReplaceLayout}
    {sch : DynamicMatching.Scheme e.uLeaf e.nLeaf} {mem : ℕ → ℕ}
    (htr : MinimapTransRep e l sch mem)
    (subIdx : Fin (e.uLeaf.choose e.nLeaf)) (rOld : Fin e.nLeaf)
    (S : { S : Finset (Fin e.uLeaf) // S.card = e.nLeaf })
    (hS : (Cslib.BitString.subsetEquiv e.uLeaf e.nLeaf).symm subIdx = S)
    {xOld xNew : Fin e.uLeaf}
    (hxOld_emb : S.val.orderEmbOfFin S.property rOld = xOld)
    (hxOld : xOld ∈ S.val) (hxNew : xNew ∉ S.val.erase xOld)
    (hS' : (insert xNew (S.val.erase xOld)).card = e.nLeaf) :
    TransEqSpec e l sch mem subIdx rOld S hxOld hxNew hS' := by
  subst hS
  subst hxOld_emb
  have hdiv : readBitsAt e.streamBase (l.transMetaOff +
        ((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) * (3 * l.slotBits))
        (3 * l.slotBits) e.w mem / ((2 * e.nLeaf + 1) * (2 * e.nLeaf + 1)) =
      readBitsAt e.streamBase (l.transMetaOff +
        ((subIdx.val * e.nLeaf + rOld.val) * e.uLeaf + xNew.val) * (3 * l.slotBits))
        (3 * l.slotBits) e.w mem / (2 * e.nLeaf + 1) / (2 * e.nLeaf + 1) :=
    (Nat.div_div_eq_div_mul _ _ _).symm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := htr.trans_eq subIdx rOld xNew hxNew
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  rw [hdiv] at h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private abbrev repDec {U' n' X : ℕ} (enc : Minimap.FixedEncoded U' n' X) :=
  (Minimap.headerEquiv U' n' (Spillover.spillUniv X n')).symm enc.header

private abbrev repROld {U' n' X : ℕ} {enc : Minimap.FixedEncoded U' n' X} {xOld : Fin U'}
    (hxOld : xOld ∈ Minimap.activeSet enc) : Fin n' :=
  ((repDec enc).1.val.orderIsoOfFin (repDec enc).1.property).symm
    ⟨xOld, Minimap.activeSet_eq_headerEquiv_symm enc ▸ hxOld⟩

private abbrev repSubIdx {U' n' X : ℕ} (enc : Minimap.FixedEncoded U' n' X) :
    Fin (U'.choose n') :=
  Cslib.BitString.subsetEquiv U' n' (repDec enc).1

private abbrev repSpillIdx {U' n' X : ℕ} (enc : Minimap.FixedEncoded U' n' X) :
    Fin ((Spillover.spillUniv X n') ^ n') :=
  finFunctionFinEquiv (repDec enc).2

private abbrev repS' {U' n' X : ℕ} (enc : Minimap.FixedEncoded U' n' X)
    (xOld xNew : Fin U') : Finset (Fin U') :=
  insert xNew ((Minimap.activeSet enc).erase xOld)

private theorem repS'_card {U' n' X : ℕ} {enc : Minimap.FixedEncoded U' n' X}
    {xOld xNew : Fin U'} (hxOld : xOld ∈ Minimap.activeSet enc)
    (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld) :
    (repS' enc xOld xNew).card = n' := by
  have hpos : 1 ≤ n' := by
    have := Finset.card_pos.mpr ⟨xOld, hxOld⟩
    rwa [Minimap.card_activeSet] at this
  rw [repS', card_insert_of_notMem hxNew, card_erase_of_mem hxOld, Minimap.card_activeSet]
  exact Nat.sub_add_cancel hpos

private abbrev repRNew {U' n' X : ℕ} {enc : Minimap.FixedEncoded U' n' X} {xOld xNew : Fin U'}
    (hxOld : xOld ∈ Minimap.activeSet enc)
    (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld) : Fin n' :=
  ((repS' enc xOld xNew).orderIsoOfFin (repS'_card hxOld hxNew)).symm
    ⟨xNew, mem_insert_self _ _⟩

private abbrev repBNew {U' n' X : ℕ} (sch : DynamicMatching.Scheme U' n')
    {enc : Minimap.FixedEncoded U' n' X} {xOld xNew : Fin U'}
    (hxOld : xOld ∈ Minimap.activeSet enc)
    (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld) : Fin n' :=
  DynamicMatching.matching sch (repS' enc xOld xNew) (repS'_card hxOld hxNew).le
    ⟨xNew, mem_insert_self _ _⟩

private abbrev repRow {U' n' X : ℕ} {enc : Minimap.FixedEncoded U' n' X} {xOld xNew : Fin U'}
    (hxOld : xOld ∈ Minimap.activeSet enc) : ℕ :=
  ((repSubIdx enc).val * n' + (repROld hxOld).val) * U' + xNew.val

private abbrev repSpliceIdx {U' n' X : ℕ} {enc : Minimap.FixedEncoded U' n' X} {xOld xNew : Fin U'}
    (hxOld : xOld ∈ Minimap.activeSet enc) (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld)
    (kNew : ℕ) : ℕ :=
  let K := Spillover.spillUniv X n'
  let rOld := (repROld hxOld).val
  let rNew := (repRNew hxOld hxNew).val
  let dDiff := if rOld ≤ rNew then rNew - rOld else rOld - rNew
  spliceBaseK K rOld rNew kNew (repSpillIdx enc).val
    (K ^ rOld) (K ^ (rOld + 1)) (K ^ rNew) (K ^ (rNew + 1)) (K ^ dDiff)

private theorem oldRank_lt_of_ne {n' : ℕ} {rOld rNew r : Fin n'} (hr : r ≠ rNew) :
    oldRankOf rOld.val rNew.val r.val < n' := by
  have := Fin.val_ne_of_ne hr
  have := rOld.isLt
  have := rNew.isLt
  have := r.isLt
  dsimp only [oldRankOf]
  split_ifs <;> omega

private theorem minimapReplace_query_surv
    (hc : LeafCtxValid w totalBits Q V ctx.leaf scheme enc s)
    {xOld xNew : Fin ctx.leaf.env.uLeaf} (hxOld : xOld ∈ Minimap.activeSet enc)
    (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld) {mLoop : ℕ → ℕ} {mNewLo mNewHi : ℕ}
    (hrel : ∀ (a : Fin ctx.leaf.env.uLeaf) (ha_er : a ∈ (Minimap.activeSet enc).erase xOld),
      readLeafSlotVal ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
        (DynamicMatching.matching scheme (repS' enc xOld xNew) (repS'_card hxOld hxNew).le
          ⟨a, mem_insert_of_mem ha_er⟩).val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w
          mLoop =
        (enc.slots (DynamicMatching.matching scheme (Minimap.activeSet enc)
          (Minimap.card_activeSet enc).le ⟨a, mem_of_mem_erase ha_er⟩)).val)
    {a : Fin ctx.leaf.env.uLeaf} (ha_er : a ∈ (Minimap.activeSet enc).erase xOld) :
    let S' := repS' enc xOld xNew
    let hS' := repS'_card hxOld hxNew
    let rA := (S'.orderIsoOfFin hS').symm ⟨a, mem_insert_of_mem ha_er⟩
    let bA := DynamicMatching.matching scheme S' hS'.le ⟨a, mem_insert_of_mem ha_er⟩
    let mSlot := writeLeafSlot ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
      (repBNew scheme hxOld hxNew).val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w mLoop
      mNewLo mNewHi
    have hr_ne : rA ≠ repRNew hxOld hxNew := fun h => by
      have hax : a = xNew := congrArg Subtype.val ((S'.orderIsoOfFin hS').symm.injective h)
      exact hxNew (hax ▸ ha_er)
    (⟨oldRankOf (repROld hxOld).val (repRNew hxOld hxNew).val rA.val,
        oldRank_lt_of_ne hr_ne⟩ : Fin ctx.leaf.env.nLeaf) =
        ((repDec enc).1.val.orderIsoOfFin (repDec enc).1.property).symm
          ⟨a, Minimap.activeSet_eq_headerEquiv_symm enc ▸ mem_of_mem_erase ha_er⟩ ∧
      readLeafSlotVal ctx.leaf.env.streamBase
          (ctx.leaf.loc.slotsBitOff + bA.val * ctx.leaf.spill.memBits)
          ctx.leaf.spill.memBits w mSlot =
        (enc.slots (DynamicMatching.matching scheme (repDec enc).1.val (repDec enc).1.property.le
          ⟨a, Minimap.activeSet_eq_headerEquiv_symm enc ▸ mem_of_mem_erase ha_er⟩)).val := by
  intro S' hS' rA bA mSlot hr_ne
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  have hxOld_emb :
      (repDec enc).1.val.orderEmbOfFin (repDec enc).1.property (repROld hxOld) = xOld :=
    congrArg Subtype.val
      (((repDec enc).1.val.orderIsoOfFin (repDec enc).1.property).apply_symm_apply _)
  have hxNew_emb : S'.orderEmbOfFin hS' (repRNew hxOld hxNew) = xNew :=
    congrArg Subtype.val ((S'.orderIsoOfFin hS').apply_symm_apply _)
  have hrA_emb : S'.orderEmbOfFin hS' rA = a :=
    congrArg Subtype.val ((S'.orderIsoOfFin hS').apply_symm_apply _)
  have ha_emb : (repDec enc).1.val.orderEmbOfFin (repDec enc).1.property
      (((repDec enc).1.val.orderIsoOfFin (repDec enc).1.property).symm
        ⟨a, Minimap.activeSet_eq_headerEquiv_symm enc ▸ mem_of_mem_erase ha_er⟩) = a :=
    congrArg Subtype.val
      (((repDec enc).1.val.orderIsoOfFin (repDec enc).1.property).apply_symm_apply _)
  have hS'_eq : S' = insert xNew ((repDec enc).1.val.erase
      ((repDec enc).1.val.orderEmbOfFin (repDec enc).1.property (repROld hxOld))) := by
    rw [hxOld_emb, ← Minimap.activeSet_eq_headerEquiv_symm enc]
  have hrep_ord : S'.orderEmbOfFin hS' rA =
      (repDec enc).1.val.orderEmbOfFin (repDec enc).1.property
        ⟨oldRankOf (repROld hxOld).val (repRNew hxOld hxNew).val rA.val,
          oldRank_lt_of_ne hr_ne⟩ := by
    have hrep := orderEmbOfFin_replace_eq (repDec enc).1.val (repDec enc).1.property
      (repROld hxOld) (repRNew hxOld hxNew) (hS'_eq ▸ hS')
      ((orderEmbOfFin_congr_set hS' (hS'_eq ▸ hS') hS'_eq (repRNew hxOld hxNew)).symm.trans
        hxNew_emb) rA hr_ne
    exact (orderEmbOfFin_congr_set hS' (hS'_eq ▸ hS') hS'_eq rA).trans hrep
  refine ⟨((repDec enc).1.val.orderEmbOfFin (repDec enc).1.property).injective
      (hrep_ord.symm.trans (hrA_emb.trans ha_emb.symm)), ?_⟩
  have hb_ne : bA ≠ repBNew scheme hxOld hxNew := fun h => by
    have hax : a = xNew := congrArg Subtype.val
      ((DynamicMatching.matching scheme S' hS'.le).injective h)
    exact hxNew (hax ▸ ha_er)
  have hdisj_ab :
      ctx.leaf.loc.slotsBitOff + (repBNew scheme hxOld hxNew).val * ctx.leaf.spill.memBits +
        ctx.leaf.spill.memBits ≤ ctx.leaf.loc.slotsBitOff + bA.val * ctx.leaf.spill.memBits ∨
      ctx.leaf.loc.slotsBitOff + bA.val * ctx.leaf.spill.memBits + ctx.leaf.spill.memBits ≤
        ctx.leaf.loc.slotsBitOff + (repBNew scheme hxOld hxNew).val * ctx.leaf.spill.memBits := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hb_ne) with hlt | hgt
    · right
      have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := ctx.leaf.spill.memBits) hlt
      omega
    · left
      have := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := ctx.leaf.spill.memBits) hgt
      omega
  dsimp only [mSlot, readLeafSlotVal]
  rw [readLeafSlot_writeLeafSlot_of_disjoint hw_pos hdisj_ab,
    ← matching_congr_set scheme (Minimap.card_activeSet enc).le (repDec enc).1.property.le
      (Minimap.activeSet_eq_headerEquiv_symm enc) (mem_of_mem_erase ha_er) _]
  exact hrel a ha_er

private theorem minimapReplace_sv'_eq {K n' : ℕ} (sv : Fin n' → Fin K)
    (rOld rNew : Fin n') (kNew : Fin K) :
    let dDiff := if rOld.val ≤ rNew.val then rNew.val - rOld.val else rOld.val - rNew.val
    let sv' : Fin n' → Fin K := fun r =>
      if hr : r = rNew then kNew
      else sv ⟨oldRankOf rOld.val rNew.val r.val, oldRank_lt_of_ne hr⟩
    spliceBaseK K rOld.val rNew.val kNew.val (finFunctionFinEquiv sv).val
      (K ^ rOld.val) (K ^ (rOld.val + 1)) (K ^ rNew.val) (K ^ (rNew.val + 1)) (K ^ dDiff) =
      (finFunctionFinEquiv sv').val := by
  intro dDiff sv'
  have hsp_bd := spliceBaseK_bounds rOld.isLt rNew.isLt kNew.isLt (finFunctionFinEquiv sv).isLt
  refine eq_finFunctionFinEquiv_of_digits hsp_bd.1 sv' fun r => ?_
  rw [hsp_bd.2 r.val r.isLt]
  by_cases hreq : r = rNew
  · subst hreq
    rw [ite_eq_left rfl]
    dsimp only [sv']
    rw [dite_eq_left rfl]
  · rw [ite_eq_right (Fin.val_ne_of_ne hreq)]
    dsimp only [sv']
    rw [dite_eq_right hreq, ← Cslib.Radix.digit_eq_div_pow_mod]
    exact Cslib.Radix.digit_finFunctionFinEquiv sv
      ⟨oldRankOf rOld.val rNew.val r.val, oldRank_lt_of_ne hreq⟩

private theorem minimap_lookupHeader_of_eq {U' n' X : ℕ} (h : DynamicMatching.Scheme U' n')
    (hdr : Fin (Minimap.headerUniv U' n' X n'))
    (S : { S : Finset (Fin U') // S.card = n' })
    (sv : Fin n' → Fin (Spillover.spillUniv X n'))
    (hdec : (Minimap.headerEquiv U' n' (Spillover.spillUniv X n')).symm hdr = (S, sv))
    {u : Fin U'} (hu : u ∈ S.val) :
    Minimap.lookupHeader h hdr u =
      some (sv ((S.val.orderIsoOfFin S.property).symm ⟨u, hu⟩),
        DynamicMatching.matching h S.val S.property.le ⟨u, hu⟩) := by
  have aux : ∀ (p : { S : Finset (Fin U') // S.card = n' } ×
      (Fin n' → Fin (Spillover.spillUniv X n')))
      (hp : (Minimap.headerEquiv U' n' (Spillover.spillUniv X n')).symm hdr = p)
      (hu' : u ∈ p.1.val),
      Minimap.lookupHeader h hdr u =
        some (p.2 ((p.1.val.orderIsoOfFin p.1.property).symm ⟨u, hu'⟩),
          DynamicMatching.matching h p.1.val p.1.property.le ⟨u, hu'⟩) := by
    rintro p rfl hu'
    exact Minimap.lookupHeader_of_mem le_rfl h hdr hu'
  exact aux (S, sv) hdec hu

private theorem minimapReplace_query_eq
    (hc : LeafCtxValid w totalBits Q V ctx.leaf scheme enc s)
    {xOld xNew : Fin ctx.leaf.env.uLeaf} (hxOld : xOld ∈ Minimap.activeSet enc)
    (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld)
    {q : Fin Q} {v : Fin V} (hv : q.val * V + v.val < Q * V)
    {mLoop mem' : ℕ → ℕ} {sw : LeafSpillWord}
    (hm_eq : sw.mLo + sw.mHi * 2 ^ w =
      (Spillover.encode ctx.leaf.env.nLeaf ⟨q.val * V + v.val, hv⟩).2.val)
    (hmlo : sw.mLo < 2 ^ min ctx.leaf.spill.memBits w)
    (hmhi : sw.mHi < 2 ^ (ctx.leaf.spill.memBits - w))
    (hslot_disj : ∀ b : Fin ctx.leaf.env.nLeaf,
      readLeafSlotVal ctx.leaf.env.streamBase
        (ctx.leaf.loc.slotsBitOff + b.val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w mem' =
      readLeafSlotVal ctx.leaf.env.streamBase
        (ctx.leaf.loc.slotsBitOff + b.val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w
        (writeLeafSlot ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
          (repBNew scheme hxOld hxNew).val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w mLoop
          sw.mLo sw.mHi))
    (hrel : ∀ (a : Fin ctx.leaf.env.uLeaf) (ha_er : a ∈ (Minimap.activeSet enc).erase xOld),
      readLeafSlotVal ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
        (DynamicMatching.matching scheme (repS' enc xOld xNew) (repS'_card hxOld hxNew).le
          ⟨a, mem_insert_of_mem ha_er⟩).val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w
          mLoop =
        (enc.slots (DynamicMatching.matching scheme (Minimap.activeSet enc)
          (Minimap.card_activeSet enc).le ⟨a, mem_of_mem_erase ha_er⟩)).val) :
    let K := Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf
    let sv' : Fin ctx.leaf.env.nLeaf → Fin K := fun r =>
      if hr : r = repRNew hxOld hxNew then
        (Spillover.encode ctx.leaf.env.nLeaf ⟨q.val * V + v.val, hv⟩).1
      else (repDec enc).2
        ⟨oldRankOf (repROld hxOld).val (repRNew hxOld hxNew).val r.val, oldRank_lt_of_ne hr⟩
    let cand : Minimap.FixedEncoded ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf (Q * V) :=
      ⟨Minimap.headerEquiv ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf K
          (⟨repS' enc xOld xNew, repS'_card hxOld hxNew⟩, sv'),
        fun b => ⟨readLeafSlotVal ctx.leaf.env.streamBase
          (ctx.leaf.loc.slotsBitOff + b.val * ctx.leaf.spill.memBits)
          ctx.leaf.spill.memBits w mem',
          hc.memBits_eq ▸ (readLeafSlot_bounds _ _ _ _ mem').2.2⟩⟩
    Minimap.query scheme cand =
      Minimap.query scheme (Minimap.replace scheme enc xOld xNew (q.val * V + v.val) hv
        hxOld hxNew) := by
  intro K sv' cand
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  funext a
  rw [Minimap.query_replace]
  by_cases ha : a ∈ repS' enc xOld xNew
  · have hlkp_c := minimap_lookupHeader_of_eq scheme cand.header
      ⟨repS' enc xOld xNew, repS'_card hxOld hxNew⟩ sv' (Equiv.symm_apply_apply _ _) ha
    dsimp only [Minimap.query, Minimap.queryFin, cand]
    rw [hlkp_c]
    by_cases han : a = xNew
    · subst han
      rw [Function.update_self]
      dsimp only [sv']
      have hself : readLeafSlotVal ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
          (repBNew scheme hxOld hxNew).val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w mem' =
          (Spillover.encode ctx.leaf.env.nLeaf ⟨q.val * V + v.val, hv⟩).2.val := by
        rw [hslot_disj (repBNew scheme hxOld hxNew)]
        exact (congrArg (fun p => p.1 + p.2 * 2 ^ w)
          (readLeafSlot_writeLeafSlot_self hw_pos hmlo hmhi mLoop)).trans hm_eq
      rw [dite_eq_left rfl, show (⟨readLeafSlotVal ctx.leaf.env.streamBase
            (ctx.leaf.loc.slotsBitOff + (repBNew scheme hxOld hxNew).val * ctx.leaf.spill.memBits)
            ctx.leaf.spill.memBits w mem', _⟩ :
            Fin (2 ^ Spillover.memBits (Q * V) ctx.leaf.env.nLeaf)) =
          (Spillover.encode ctx.leaf.env.nLeaf ⟨q.val * V + v.val, hv⟩).2 from Fin.ext hself,
        Spillover.decode?_encode]
      rfl
    · have ha_er : a ∈ (Minimap.activeSet enc).erase xOld := (mem_insert.mp ha).resolve_left han
      rw [Function.update_of_ne han, Function.update_of_ne (ne_of_mem_erase ha_er)]
      obtain ⟨hrOld_a, hslot_a⟩ := minimapReplace_query_surv hc hxOld hxNew hrel ha_er
      have hr_ne : ((repS' enc xOld xNew).orderIsoOfFin (repS'_card hxOld hxNew)).symm ⟨a, ha⟩ ≠
          repRNew hxOld hxNew := fun h =>
        han (congrArg Subtype.val (((repS' enc xOld xNew).orderIsoOfFin _).symm.injective h))
      dsimp only [Minimap.query, Minimap.queryFin, sv']
      rw [dite_eq_right hr_ne, hrOld_a, show (⟨readLeafSlotVal ctx.leaf.env.streamBase
            (ctx.leaf.loc.slotsBitOff + (DynamicMatching.matching scheme (repS' enc xOld xNew)
              (repS'_card hxOld hxNew).le ⟨a, ha⟩).val * ctx.leaf.spill.memBits)
            ctx.leaf.spill.memBits w mem', _⟩ :
            Fin (2 ^ Spillover.memBits (Q * V) ctx.leaf.env.nLeaf)) =
          enc.slots (DynamicMatching.matching scheme (repDec enc).1.val (repDec enc).1.property.le
            ⟨a, Minimap.activeSet_eq_headerEquiv_symm enc ▸ mem_of_mem_erase ha_er⟩) from
          Fin.ext ((hslot_disj _).trans hslot_a),
        Minimap.lookupHeader_of_mem le_rfl scheme enc.header
          (Minimap.activeSet_eq_headerEquiv_symm enc ▸ mem_of_mem_erase ha_er)]
  · rw [Function.update_of_ne (fun h => ha (by
      rw [h]
      exact mem_insert_self _ _))]
    have hna : a ∉ Minimap.activeSet cand := by
      rw [Minimap.activeSet_eq_headerEquiv_symm]
      dsimp only [cand]
      rwa [Equiv.symm_apply_apply]
    dsimp only [Minimap.query]
    rw [Minimap.queryFin_of_notMem scheme cand hna]
    by_cases hao : a = xOld
    · subst hao
      rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne hao]
      dsimp only [Minimap.query]
      rw [Minimap.queryFin_of_notMem scheme enc
        (fun h => ha (mem_insert_of_mem (mem_erase.mpr ⟨hao, h⟩)))]

private theorem minimapReplace_leafRep
    (hc : LeafCtxValid w totalBits Q V ctx.leaf scheme enc s)
    (hdisj_hdr : ctx.leaf.loc.hdrBitOff + ctx.leaf.env.hdrBits ≤ ctx.leaf.loc.slotsBitOff ∨
      ctx.leaf.loc.slotsBitOff + ctx.leaf.env.nLeaf * ctx.leaf.spill.memBits ≤
        ctx.leaf.loc.hdrBitOff)
    {xOld xNew : Fin ctx.leaf.env.uLeaf} (hxOld : xOld ∈ Minimap.activeSet enc)
    (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld)
    {q : Fin Q} {v : Fin V} (hv : q.val * V + v.val < Q * V)
    {mLoop : ℕ → ℕ} {sw : LeafSpillWord}
    (hsp_eq : sw.spill = (Spillover.encode ctx.leaf.env.nLeaf ⟨q.val * V + v.val, hv⟩).1.val)
    (hm_eq : sw.mLo + sw.mHi * 2 ^ w =
      (Spillover.encode ctx.leaf.env.nLeaf ⟨q.val * V + v.val, hv⟩).2.val)
    (hmlo : sw.mLo < 2 ^ min ctx.leaf.spill.memBits w)
    (hmhi : sw.mHi < 2 ^ (ctx.leaf.spill.memBits - w))
    (hrel : ∀ (a : Fin ctx.leaf.env.uLeaf) (ha_er : a ∈ (Minimap.activeSet enc).erase xOld),
      readLeafSlotVal ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
        (DynamicMatching.matching scheme (repS' enc xOld xNew) (repS'_card hxOld hxNew).le
          ⟨a, mem_insert_of_mem ha_er⟩).val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w
          mLoop =
        (enc.slots (DynamicMatching.matching scheme (Minimap.activeSet enc)
          (Minimap.card_activeSet enc).le ⟨a, mem_of_mem_erase ha_er⟩)).val) :
    let hdr' := repSpliceIdx hxOld hxNew sw.spill +
      (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) ^ ctx.leaf.env.nLeaf *
        (Cslib.BitString.subsetEquiv ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf
          ⟨repS' enc xOld xNew, repS'_card hxOld hxNew⟩).val
    let mem' := writeBitsAt ctx.leaf.env.streamBase ctx.leaf.loc.hdrBitOff ctx.leaf.env.hdrBits w
      (writeLeafSlot ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
        (repBNew scheme hxOld hxNew).val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w mLoop
        sw.mLo sw.mHi) hdr'
    LeafMinimapRep ctx.leaf.env ctx.leaf.spill.memBits (Q * V) scheme ctx.leaf.loc
      (Minimap.replace scheme enc xOld xNew (q.val * V + v.val) hv hxOld hxNew) mem' := by
  intro hdr' mem'
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  let sv' : Fin ctx.leaf.env.nLeaf → Fin (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) :=
    fun r =>
      if hr : r = repRNew hxOld hxNew then
        (Spillover.encode ctx.leaf.env.nLeaf ⟨q.val * V + v.val, hv⟩).1
      else (repDec enc).2
        ⟨oldRankOf (repROld hxOld).val (repRNew hxOld hxNew).val r.val, oldRank_lt_of_ne hr⟩
  have hsp'_sv' : repSpliceIdx hxOld hxNew sw.spill = (finFunctionFinEquiv sv').val := by
    dsimp only [repSpliceIdx]
    rw [hsp_eq]
    exact minimapReplace_sv'_eq (repDec enc).2 (repROld hxOld) (repRNew hxOld hxNew)
      (Spillover.encode ctx.leaf.env.nLeaf ⟨q.val * V + v.val, hv⟩).1
  set targetEnc := Minimap.replace scheme enc xOld xNew (q.val * V + v.val) hv hxOld hxNew
  let cand : Minimap.FixedEncoded ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf (Q * V) :=
    ⟨Minimap.headerEquiv ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf
        (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf)
        (⟨repS' enc xOld xNew, repS'_card hxOld hxNew⟩, sv'),
      fun b => ⟨readLeafSlotVal ctx.leaf.env.streamBase
        (ctx.leaf.loc.slotsBitOff + b.val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w mem',
        hc.memBits_eq ▸ (readLeafSlot_bounds _ _ _ _ mem').2.2⟩⟩
  have hcand_hdr : cand.header.val = hdr' := by
    dsimp only [cand, hdr']
    rw [Minimap.val_headerEquiv, hsp'_sv']
  have hslot_disj (b : Fin ctx.leaf.env.nLeaf) :
      readLeafSlotVal ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
          b.val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w mem' =
      readLeafSlotVal ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
          b.val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w
        (writeLeafSlot ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff +
          (repBNew scheme hxOld hxNew).val * ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w mLoop
          sw.mLo sw.mHi) := by
    have := slot_off_bd b.isLt le_rfl (slotsBitOff := ctx.leaf.loc.slotsBitOff)
      (mSp := ctx.leaf.spill.memBits)
    dsimp only [mem', readLeafSlotVal]
    rw [readLeafSlot_writeBitsAt_of_disjoint hw_pos
      (hdisj_hdr.imp (fun _ => by omega) (fun _ => by omega))]
  have hq_eq := minimapReplace_query_eq hc hxOld hxNew hv hm_eq hmlo hmhi hslot_disj hrel
  have hwf_target := Minimap.wellFormed_replace scheme hc.leaf_rep.wf xOld xNew _ hv hxOld hxNew
  have hwf_cand : Minimap.WellFormed le_rfl scheme cand := by
    rw [Minimap.wellFormed_iff_query_isSome]
    intro a ha
    rw [hq_eq]
    have hact : Minimap.activeSet cand = Minimap.activeSet targetEnc := by
      rw [Minimap.activeSet_replace, Minimap.activeSet_eq_headerEquiv_symm]
      dsimp only [cand]
      rw [Equiv.symm_apply_apply]
    exact (Minimap.wellFormed_iff_query_isSome le_rfl scheme targetEnc).mp hwf_target a (hact ▸ ha)
  have hce : cand = targetEnc := Minimap.eq_of_query_eq_fixed scheme hwf_cand hwf_target hq_eq
  refine ⟨hwf_target, ?_, fun b => by rw [← hce, hc.env_w]⟩
  rw [← hce, hcand_hdr, hc.env_w]
  exact readBitsAt_writeBitsAt_self _ _ _ _ _ (header_add_mul_lt_pow hc.tables_rep.hdrUniv_le_pow
    (hsp'_sv'.symm ▸ (finFunctionFinEquiv sv').isLt)
    (Cslib.BitString.subsetEquiv _ _ ⟨repS' enc xOld xNew, repS'_card hxOld hxNew⟩).isLt)

private abbrev repRelocArgs (ctx : MinimapReplaceCtx) (row : ℕ) : RelocArgs :=
  ⟨ctx.leaf.env.w, ctx.leaf.env.streamBase, ctx.leaf.env.nLeaf, ctx.layout.slotBits,
    ctx.layout.relocOff, ctx.leaf.spill.memBits, ctx.leaf.loc.slotsBitOff, row⟩

private structure ReplaceAux (w totalBits Q V : ℕ) (ctx : MinimapReplaceCtx)
    (scheme : DynamicMatching.Scheme ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf)
    (enc : Minimap.FixedEncoded ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf (Q * V)) (s : Memory.State)
    (xOld xNew : Fin ctx.leaf.env.uLeaf) (hxOld : xOld ∈ Minimap.activeSet enc)
    (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld) : Prop where
  powK : ∀ r ≤ ctx.leaf.env.nLeaf,
    readBitsAt ctx.leaf.env.streamBase (ctx.leaf.env.mmTabBitOff + r * ctx.leaf.env.hdrBits)
      ctx.leaf.env.hdrBits w s.mem = (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) ^ r
  div_hdr : enc.header.val / (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) ^ ctx.leaf.env.nLeaf =
    (repSubIdx enc).val
  mod_hdr : enc.header.val % (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) ^ ctx.leaf.env.nLeaf =
    (repSpillIdx enc).val
  tr_ft : Memory.FramedTriple w s
    (minimapReadTransGenProg ⟨⟨ctx.leaf.env, ctx.layout⟩, (repSubIdx enc).val,
      (repROld hxOld).val, xNew.val⟩)
    4 ∅ fun out t =>
      out = ⟨repRow (xNew := xNew) hxOld,
        (Cslib.BitString.subsetEquiv ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf
          ⟨repS' enc xOld xNew, repS'_card hxOld hxNew⟩).val,
        (repRNew hxOld hxNew).val, (repBNew scheme hxOld hxNew).val,
        repNumOps ctx.leaf.env ctx.layout w (repRow (xNew := xNew) hxOld) s.mem⟩ ∧ t = s
  us_ft : ∀ kNew, Memory.FramedTriple w s
    (minimapUpdateSpillGenProg ⟨ctx.leaf.env, (repROld hxOld).val, (repRNew hxOld hxNew).val,
      kNew, (repSpillIdx enc).val⟩) 10 ∅ fun out t =>
      out = repSpliceIdx hxOld hxNew kNew ∧ t = s
  reloc_valid : RelocValid w totalBits
    (repNumOps ctx.leaf.env ctx.layout w (repRow (xNew := xNew) hxOld) s.mem)
    (repRelocArgs ctx (repRow (xNew := xNew) hxOld)) s
  numOps_rounds : repNumOps ctx.leaf.env ctx.layout w (repRow (xNew := xNew) hxOld) s.mem ≤
    8 * DynamicMatching.rounds scheme (Minimap.activeSet enc) + 12
  rel_eq :
    let code (t : ℕ) := readBitsAt ctx.leaf.env.streamBase
      (ctx.layout.relocOff + (repRow (xNew := xNew) hxOld * (2 * ctx.leaf.env.nLeaf) + t) *
        (2 + 2 * ctx.layout.slotBits)) (2 + 2 * ctx.layout.slotBits) w s.mem
    ∀ (slots₀ : ℕ → ℕ) (a : Fin ctx.leaf.env.uLeaf)
      (ha_er : a ∈ (Minimap.activeSet enc).erase xOld),
      (evalRelocOps ctx.leaf.env.nLeaf code
          (repNumOps ctx.leaf.env ctx.layout w (repRow (xNew := xNew) hxOld) s.mem) 0
          (slots₀, 0)).1
        (DynamicMatching.matching scheme (repS' enc xOld xNew) (repS'_card hxOld hxNew).le
          ⟨a, mem_insert_of_mem ha_er⟩).val =
        slots₀ (DynamicMatching.matching scheme (Minimap.activeSet enc)
          (Minimap.card_activeSet enc).le ⟨a, mem_of_mem_erase ha_er⟩).val

private theorem minimapReadTrans_of_eq {w totalBits : ℕ} {e : MinimapEnv}
    {l : MinimapReplaceLayout} {s : Memory.State} (hew : e.w = w) (hsb1 : 1 ≤ l.subBits)
    (hsub_w : l.subBits ≤ w) (hslb1 : 1 ≤ l.slotBits) (htso : l.transSubOff = mmLookupEndOff e)
    (htmo : l.transMetaOff = mmTransMetaOff e l) (htab_bd : mmTablesEndOff e l ≤ totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    {sI rO xN sub' rN bN : ℕ} (hsI : sI < e.uLeaf.choose e.nLeaf) (hrO : rO < e.nLeaf)
    (hxN : xN < e.uLeaf)
    (hsub : readBitsAt e.streamBase
      (l.transSubOff + ((sI * e.nLeaf + rO) * e.uLeaf + xN) * l.subBits) l.subBits w s.mem = sub')
    (hrN : readBitsAt e.streamBase
      (l.transMetaOff + ((sI * e.nLeaf + rO) * e.uLeaf + xN) * (3 * l.slotBits))
      (3 * l.slotBits) w s.mem % (2 * e.nLeaf + 1) = rN)
    (hbN : readBitsAt e.streamBase
      (l.transMetaOff + ((sI * e.nLeaf + rO) * e.uLeaf + xN) * (3 * l.slotBits))
      (3 * l.slotBits) w s.mem / (2 * e.nLeaf + 1) % (2 * e.nLeaf + 1) = bN) :
    let row := (sI * e.nLeaf + rO) * e.uLeaf + xN
    Memory.FramedTriple w s (minimapReadTransGenProg ⟨⟨e, l⟩, sI, rO, xN⟩) 4 ∅ fun out t =>
      out = ⟨row, sub', rN, bN, repNumOps e l w row s.mem⟩ ∧ t = s := by
  refine (minimapReadTrans_framedTriple (q := ⟨⟨e, l⟩, sI, rO, xN⟩) hew hsb1 hsub_w hslb1
    hsI hrO hxN htso htmo htab_bd hfr).mono le_rfl fun out t ⟨ho, ht⟩ => ?_
  dsimp only at ho
  rw [hsub, hrN, hbN] at ho
  exact ⟨ho, ht⟩

private theorem minimapUpdateSpill_of_powK {w totalBits K : ℕ} {e : MinimapEnv} {s : Memory.State}
    (hew : e.w = w) (hhb1 : 0 < e.hdrBits) (hhb_w : e.hdrBits ≤ w)
    (hK_eq : e.spillRadix = K) (htab_bd : mmLookupEndOff e ≤ totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hpowK : ∀ r ≤ e.nLeaf,
      readBitsAt e.streamBase (e.mmTabBitOff + r * e.hdrBits) e.hdrBits w s.mem = K ^ r)
    {rO rN kNew spI : ℕ} (hrO : rO < e.nLeaf) (hrN : rN < e.nLeaf) :
    let dDiff := if rO ≤ rN then rN - rO else rO - rN
    Memory.FramedTriple w s (minimapUpdateSpillGenProg ⟨e, rO, rN, kNew, spI⟩) 10 ∅ fun out t =>
      out = spliceBaseK K rO rN kNew spI
        (K ^ rO) (K ^ (rO + 1)) (K ^ rN) (K ^ (rN + 1)) (K ^ dDiff) ∧ t = s := by
  refine (minimapUpdateSpill_framedTriple (u := ⟨e, rO, rN, kNew, spI⟩) hew hhb1 hhb_w hrO hrN
    htab_bd hfr).mono le_rfl fun out t ⟨ho, ht⟩ => ?_
  have hd_le : (if rO ≤ rN then rN - rO else rO - rN) ≤ e.nLeaf := by split_ifs <;> omega
  dsimp only at ho
  rw [hpowK _ hrO.le, hpowK _ (by omega : rO + 1 ≤ e.nLeaf), hpowK _ hrN.le,
    hpowK _ (by omega : rN + 1 ≤ e.nLeaf), hpowK _ hd_le, hK_eq] at ho
  exact ⟨ho, ht⟩

private theorem orderEmbOfFin_activeSet_eq {U' n' X : ℕ} {enc : Minimap.FixedEncoded U' n' X}
    {xOld : Fin U'} (hxOld : xOld ∈ Minimap.activeSet enc) :
    (Minimap.activeSet enc).orderEmbOfFin (Minimap.card_activeSet enc) (repROld hxOld) = xOld := by
  rw [orderEmbOfFin_congr_set (Minimap.card_activeSet enc) (repDec enc).1.property
    (Minimap.activeSet_eq_headerEquiv_symm enc)]
  exact congrArg Subtype.val
    (((repDec enc).1.val.orderIsoOfFin (repDec enc).1.property).apply_symm_apply _)

private theorem replaceAux_of_valid (hc : LeafCtxValid w totalBits Q V ctx.leaf scheme enc s)
    (htr_rep : MinimapTransRep ctx.leaf.env ctx.layout scheme s.mem)
    (htab_end : mmTablesEndOff ctx.leaf.env ctx.layout ≤ totalBits)
    (hdisj_rel : ctx.leaf.loc.slotsBitOff + ctx.leaf.env.nLeaf * ctx.leaf.spill.memBits ≤
        ctx.layout.relocOff ∨
      mmTablesEndOff ctx.leaf.env ctx.layout ≤ ctx.leaf.loc.slotsBitOff)
    (hwf_s : Memory.WellFormed w s) (xOld xNew : Fin ctx.leaf.env.uLeaf)
    (hxOld : xOld ∈ Minimap.activeSet enc) (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld) :
    ReplaceAux w totalBits Q V ctx scheme enc s xOld xNew hxOld hxNew := by
  have hew : ctx.leaf.env.w = w := hc.env_w
  subst hew
  have hslb2 := htr_rep.toValid.two_le_slotBits hc.tables_rep.nLeaf_pos
  have hreb_w : 2 + 2 * ctx.layout.slotBits ≤ ctx.leaf.env.w := by
    have := htr_rep.three_slotBits_le_w
    omega
  have hK_pos : 0 < Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf :=
    hc.tables_rep.spillRadix_eq ▸ hc.tables_rep.spillRadix_pos
  have hpowK (r : ℕ) (hr : r ≤ ctx.leaf.env.nLeaf) :
      readBitsAt ctx.leaf.env.streamBase (ctx.leaf.env.mmTabBitOff + r * ctx.leaf.env.hdrBits)
        ctx.leaf.env.hdrBits ctx.leaf.env.w s.mem =
        Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf ^ r := by
    rw [hc.tables_rep.powK_eq r hr, hc.tables_rep.spillRadix_eq]
  have htr := trans_eq_of_eq htr_rep (repSubIdx enc) (repROld hxOld)
    ⟨Minimap.activeSet enc, Minimap.card_activeSet enc⟩
    ((Equiv.symm_apply_apply _ _).trans (Subtype.ext
      (Minimap.activeSet_eq_headerEquiv_symm enc).symm))
    (orderEmbOfFin_activeSet_eq hxOld) hxOld hxNew (repS'_card hxOld hxNew)
  have hsr : (repSubIdx enc).val * ctx.leaf.env.nLeaf + (repROld hxOld).val <
      ctx.leaf.env.uLeaf.choose ctx.leaf.env.nLeaf * ctx.leaf.env.nLeaf := by
    stride_omega [(repSubIdx enc).isLt, (repROld hxOld).isLt]
  have hrow_lt : repRow (xNew := xNew) hxOld <
      ctx.leaf.env.uLeaf.choose ctx.leaf.env.nLeaf * ctx.leaf.env.nLeaf * ctx.leaf.env.uLeaf := by
    dsimp only [repRow]; stride_omega [xNew.isLt]
  have hrow_end : ctx.layout.relocOff + (repRow (xNew := xNew) hxOld * (2 * ctx.leaf.env.nLeaf) +
        2 * ctx.leaf.env.nLeaf) * (2 + 2 * ctx.layout.slotBits) ≤
      mmTablesEndOff ctx.leaf.env ctx.layout := by
    have h1 := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := 2 * ctx.leaf.env.nLeaf) hrow_lt
    have h2 := Nat.mul_le_mul_right (2 + 2 * ctx.layout.slotBits) h1
    rw [htr_rep.relocOff_eq]
    stride_omega
  refine ⟨hpowK, ?_, ?_,
    minimapReadTrans_of_eq rfl htr_rep.subBits_pos htr_rep.subBits_le_w
      (Nat.le_of_succ_le hslb2) htr_rep.transSubOff_eq htr_rep.transMetaOff_eq htab_end
      hc.frontier_le (repSubIdx enc).isLt (repROld hxOld).isLt xNew.isLt
      htr.sub_eq htr.rNew_eq htr.bNew_eq,
    fun kNew => minimapUpdateSpill_of_powK rfl hc.tables_rep.hdrBits_pos
      hc.tables_rep.hdrBits_le_w hc.tables_rep.spillRadix_eq hc.tables_bd hc.frontier_le hpowK
      (repROld hxOld).isLt (repRNew hxOld hxNew).isLt,
    ⟨rfl, Nat.le_of_succ_le hslb2, hreb_w, hc.memBits_lt.le, htr.numOps_le, hc.slots_bd,
      hrow_end.trans htab_end, hdisj_rel.imp (fun h => h.trans (Nat.le_add_right _ _))
        (fun h => hrow_end.trans h), hwf_s, hc.frontier_le, htr.code_bds⟩,
    htr.numOps_rounds, fun slots₀ a ha_er => htr.rel_eq slots₀ 0 a ha_er⟩
  all_goals
    have hlt := (repSpillIdx enc).isLt
    dsimp only [repSubIdx, repSpillIdx, repDec] at hlt ⊢
    rw [Minimap.val_eq_headerEquiv_symm enc.header]
    stride_omega

/-- `Memory.FramedTriple` specification for `minimapReplaceGenProg` on an active key `xOld`, proving
cost `≤ 112 * rounds + 204`, bitstream-confined frame, `Memory.WellFormed` preservation, exact
`Minimap.replace` refinement, and disjoint-bit preservation. -/
theorem minimapReplace_framedTriple (hc : LeafCtxValid w totalBits Q V ctx.leaf scheme enc s)
    (htr_rep : MinimapTransRep ctx.leaf.env ctx.layout scheme s.mem)
    (htab_end : mmTablesEndOff ctx.leaf.env ctx.layout ≤ totalBits)
    (hdisj_hdr : ctx.leaf.loc.hdrBitOff + ctx.leaf.env.hdrBits ≤ ctx.leaf.loc.slotsBitOff ∨
      ctx.leaf.loc.slotsBitOff + ctx.leaf.env.nLeaf * ctx.leaf.spill.memBits ≤
        ctx.leaf.loc.hdrBitOff)
    (hdisj_rel : ctx.leaf.loc.slotsBitOff + ctx.leaf.env.nLeaf * ctx.leaf.spill.memBits ≤
        ctx.layout.relocOff ∨
      mmTablesEndOff ctx.leaf.env ctx.layout ≤ ctx.leaf.loc.slotsBitOff)
    (hwf_s : Memory.WellFormed w s) (xOld xNew : Fin ctx.leaf.env.uLeaf)
    (hxOld : xOld ∈ Minimap.activeSet enc)
    (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld) (q : Fin Q) (v : Fin V) :
    Memory.FramedTriple w s
      (minimapReplaceGenProg (ctx, (xOld.val, ⟨xNew.val, q.val, v.val⟩)))
      (112 * DynamicMatching.rounds scheme (Minimap.activeSet enc) + 204)
      (Set.Ico ctx.leaf.env.streamBase (ctx.leaf.env.streamBase + packedWords totalBits 1 w))
      fun _ t =>
        t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        LeafMinimapRep ctx.leaf.env ctx.leaf.spill.memBits (Q * V) scheme ctx.leaf.loc
          (Minimap.replace scheme enc xOld xNew (q.val * V + v.val)
            (Nat.mul_comm q.val V ▸ Nat.mul_add_lt_mul_of_lt_of_lt q.isLt v.isLt) hxOld hxNew)
          t.mem ∧
        (∀ off width,
          (off + width ≤ ctx.leaf.loc.hdrBitOff ∨
            ctx.leaf.loc.hdrBitOff + ctx.leaf.env.hdrBits ≤ off) →
          (off + width ≤ ctx.leaf.loc.slotsBitOff ∨
            ctx.leaf.loc.slotsBitOff + ctx.leaf.env.nLeaf * ctx.leaf.spill.memBits ≤ off) →
          readBitsAt ctx.leaf.env.streamBase off width w t.mem =
            readBitsAt ctx.leaf.env.streamBase off width w s.mem) := by
  have hv := Nat.mul_comm q.val V ▸ Nat.mul_add_lt_mul_of_lt_of_lt q.isLt v.isLt
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  have hhdr_lt : ctx.leaf.loc.hdrBitOff < totalBits :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hc.tables_rep.hdrBits_pos) hc.hdr_bd
  have hrt (off : ℕ) (hlt : off < totalBits) := readBitsAtGenProg_framedTriple (w := w)
    (totalBits := totalBits) (a := ⟨ctx.leaf.env.streamBase, off, ctx.leaf.env.hdrBits,
      ctx.leaf.env.w⟩) (s := s) hc.env_w hw_pos hlt hc.frontier_le
  have haux := replaceAux_of_valid hc htr_rep htab_end hdisj_rel hwf_s xOld xNew hxOld hxNew
  obtain ⟨_, hpck⟩ := packLeafSpillover_framedTriple (sp := ctx.leaf.spill) (s := s) hc.spill_w
    hc.w_ge hc.valBound_eq hc.valBound_lt hc.memBits_eq hc.quot_le q.isLt v.isLt hc.spillUniv_le
  set bNew := repBNew scheme hxOld hxNew
  set numOps := repNumOps ctx.leaf.env ctx.layout w (repRow (xNew := xNew) hxOld) s.mem
  have hcost : 2 + (6 + (2 + (4 + (0 + (10 + (14 * numOps + 12)))))) ≤
      112 * DynamicMatching.rounds scheme (Minimap.activeSet enc) + 204 := by
    have := haux.numOps_rounds
    omega
  dsimp only [minimapReplaceGenProg]
  refine ((hrt _ hhdr_lt).call_eq (c₂ := 6 + (2 + (4 + (0 + (10 + (14 * numOps + 12))))))
    (Set.empty_subset _) ?_).mono hcost fun _ _ h => h
  rw [show readBitsAt ctx.leaf.env.streamBase ctx.leaf.loc.hdrBitOff ctx.leaf.env.hdrBits w s.mem =
    enc.header.val from hc.env_w ▸ hc.leaf_rep.hdr_eq]
  refine (minimapLookupHeader_framedTriple hc.env_w hc.tables_bd hc.frontier_le hc.tables_rep
    enc.header xOld).call (c₂ := 2 + (4 + (0 + (10 + (14 * numOps + 12))))) (Set.empty_subset _)
    fun lkp t₂ ⟨ht₂, hlkp₂⟩ _ => ?_
  rw [Minimap.lookupHeader_of_mem le_rfl scheme enc.header
    (Minimap.activeSet_eq_headerEquiv_symm enc ▸ hxOld)] at hlkp₂
  rw [ht₂, hlkp₂.2, ite_eq_right Nat.one_ne_zero]
  refine (hrt _ (minimap_powK_off_lt hc.tables_rep.hdrBits_pos le_rfl hc.tables_bd)).call_eq
    (c₂ := 4 + (0 + (10 + (14 * numOps + 12)))) (Set.empty_subset _) ?_
  rw [haux.powK ctx.leaf.env.nLeaf le_rfl, haux.div_hdr, haux.mod_hdr]
  refine haux.tr_ft.call_eq (c₂ := 0 + (10 + (14 * numOps + 12))) (Set.empty_subset _) ?_
  refine hpck.call (c₂ := 10 + (14 * numOps + 12)) (Set.empty_subset _)
    fun sw t₃ ⟨ht₃, hsp_eq, hm_eq, hmlo, hmhi⟩ _ => ?_
  rw [ht₃]
  refine (haux.us_ft sw.spill).call_eq (c₂ := 14 * numOps + 12) (Set.empty_subset _) ?_
  simp only [pure_bind]
  refine (minimapRelocLoop_framedTriple haux.reloc_valid).call (c₂ := 12) subset_rfl
    fun _ t₄ ⟨hfr₄, hwf₄, hbits₄, hsl₄⟩ _ => ?_
  refine (writeLeafSlotGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨ctx.leaf.env.streamBase, ctx.leaf.loc.slotsBitOff + bNew.val * ctx.leaf.spill.memBits,
      ctx.leaf.spill.memBits, ctx.leaf.env.w⟩) (mLo := sw.mLo) (mHi := sw.mHi) (s := t₄)
    hc.env_w hc.memBits_lt.le (hc.slot_bd bNew) hwf₄ (hfr₄.symm ▸ hc.frontier_le)).call (c₂ := 4)
    subset_rfl fun _ t₅ ht₅ _ => ?_
  subst ht₅
  let hwf₅ : Memory.WellFormed w
      ⟨writeLeafSlot ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff + bNew.val *
        ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w t₄.mem sw.mLo sw.mHi, t₄.frontier⟩ :=
    ⟨hwf₄.frontier_fits, writeLeafSlot_lt_two_pow hc.memBits_lt.le hwf₄.mem_fits⟩
  refine (writeBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨ctx.leaf.env.streamBase, ctx.leaf.loc.hdrBitOff, ctx.leaf.env.hdrBits, ctx.leaf.env.w⟩)
    (s := ⟨writeLeafSlot ctx.leaf.env.streamBase (ctx.leaf.loc.slotsBitOff + bNew.val *
      ctx.leaf.spill.memBits) ctx.leaf.spill.memBits w t₄.mem sw.mLo sw.mHi, t₄.frontier⟩)
    hc.env_w (hc.env_w ▸ hc.tables_rep.hdrBits_le_w) hhdr_lt
    hwf₅
    (hfr₄.symm ▸ hc.frontier_le)).mono le_rfl fun _ t₆ ht₆ => ht₆ ▸ ⟨hfr₄,
      Memory.WellFormed.writeBitsAt hwf₅ (hc.env_w ▸ hc.tables_rep.hdrBits_le_w) _,
      minimapReplace_leafRep hc hdisj_hdr hxOld hxNew hv hsp_eq hm_eq hmlo hmhi (fun a ha_er =>
        (hsl₄ _ (DynamicMatching.matching scheme _ _ _).isLt).trans
          ((haux.rel_eq _ a ha_er).trans (hc.env_w ▸ hc.leaf_rep.slots_eq _))),
      fun off width hdh hds => ?_⟩
  have := slot_off_bd bNew.isLt le_rfl (slotsBitOff := ctx.leaf.loc.slotsBitOff)
    (mSp := ctx.leaf.spill.memBits)
  rw [readBitsAt_writeBitsAt_of_disjoint hw_pos hdh.symm,
    readBitsAt_writeLeafSlot_of_disjoint hw_pos (by omega)]
  exact hbits₄ off width hds

end

/-- Absent-key `Memory.FramedTriple` specification for `minimapReplaceGenProg` (`xOld` outside the
decoded active set of `hdr`), proving cost `≤ 8`, empty modifies-set, and exact state preservation
(`t = s`). -/
theorem minimapReplace_framedTriple_of_notMem {w totalBits X : ℕ} {ctx : MinimapReplaceCtx}
    {scheme : DynamicMatching.Scheme ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf} {s : Memory.State}
    (hew : ctx.leaf.env.w = w) (hhdr_bd : ctx.leaf.loc.hdrBitOff + ctx.leaf.env.hdrBits ≤ totalBits)
    (htab_bd : mmLookupEndOff ctx.leaf.env ≤ totalBits)
    (hfr : ctx.leaf.env.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (htab : MinimapTablesRep ctx.leaf.env X scheme s.mem)
    (hdr : Fin (Minimap.headerUniv ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf X ctx.leaf.env.nLeaf))
    (hhdr : readBitsAt ctx.leaf.env.streamBase ctx.leaf.loc.hdrBitOff ctx.leaf.env.hdrBits w s.mem =
      hdr.val)
    (xOld : Fin ctx.leaf.env.uLeaf)
    (hxOld : xOld ∉ ((Minimap.headerEquiv ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf
      (Spillover.spillUniv X ctx.leaf.env.nLeaf)).symm hdr).1.val) (newEntry : LeafEntry) :
    Memory.FramedTriple w s (minimapReplaceGenProg (ctx, (xOld.val, newEntry))) 8 ∅ fun _ t =>
      t = s :=
  minimapGuard_framedTriple_of_notMem hew hhdr_bd htab_bd hfr htab hdr hhdr xOld hxOld _

private theorem replace_sub_pres {w totalBits Q V : ℕ} {ctx : MinimapReplaceCtx}
    {scheme : DynamicMatching.Scheme ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf}
    {enc : Minimap.FixedEncoded ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf (Q * V)} {s : Memory.State}
    (hc : LeafCtxValid w totalBits Q V ctx.leaf scheme enc s)
    (htr_rep : MinimapTransRep ctx.leaf.env ctx.layout scheme s.mem)
    (htab_end : mmTablesEndOff ctx.leaf.env ctx.layout ≤ totalBits)
    (hdisj_rel : ctx.leaf.loc.slotsBitOff + ctx.leaf.env.nLeaf * ctx.leaf.spill.memBits ≤
        ctx.layout.relocOff ∨
      mmTablesEndOff ctx.leaf.env ctx.layout ≤ ctx.leaf.loc.slotsBitOff)
    (hfit_tb : Fits w totalBits) (hwf_s : Memory.WellFormed w s)
    {xOld xNew : Fin ctx.leaf.env.uLeaf} (hxOld : xOld ∈ Minimap.activeSet enc)
    (hxNew : xNew ∉ (Minimap.activeSet enc).erase xOld) {q v : ℕ} (hq : q < Q) (hv : v < V) :
    let sw := (Memory.spec 0).clientResult s (packLeafSpilloverGenProg (ctx.leaf.spill, (q, v)))
    ReplaceAux w totalBits Q V ctx scheme enc s xOld xNew hxOld hxNew ∧
    BitAccessPre w ⟨ctx.leaf.env.streamBase,
      ctx.leaf.env.mmTabBitOff + ctx.leaf.env.nLeaf * ctx.leaf.env.hdrBits,
      ctx.leaf.env.hdrBits, ctx.leaf.env.w⟩ s ∧
    MinimapReadTransPre w ⟨⟨ctx.leaf.env, ctx.layout⟩, (repSubIdx enc).val,
      (repROld hxOld).val, xNew.val⟩ s ∧
    PackLeafSpilloverPre w (ctx.leaf.spill, (q, v)) s ∧
    (Memory.spec 0).clientState s (packLeafSpilloverGenProg (ctx.leaf.spill, (q, v))) = s ∧
    MinimapUpdateSpillPre w ⟨ctx.leaf.env, (repROld hxOld).val, (repRNew hxOld hxNew).val,
      sw.spill, (repSpillIdx enc).val⟩ s ∧
    repSpliceIdx hxOld hxNew sw.spill +
      (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) ^ ctx.leaf.env.nLeaf *
        (Cslib.BitString.subsetEquiv ctx.leaf.env.uLeaf ctx.leaf.env.nLeaf
          ⟨repS' enc xOld xNew, repS'_card hxOld hxNew⟩).val < 2 ^ w ∧
    iterationSafe minimapRelocStepProg MinimapRelocStepPre w
      ⟨ctx.leaf.env.w, ctx.leaf.env.streamBase, ctx.leaf.env.nLeaf, ctx.layout.slotBits,
        ctx.layout.relocOff, ctx.leaf.spill.memBits, ctx.leaf.loc.slotsBitOff,
        repRow (xNew := xNew) hxOld⟩
      (repNumOps ctx.leaf.env ctx.layout w (repRow (xNew := xNew) hxOld) s.mem) ⟨0, 0, 0⟩ s ∧
    ((Memory.spec 0).clientState s (minimapRelocLoopProg
      ((⟨ctx.leaf.env.w, ctx.leaf.env.streamBase, ctx.leaf.env.nLeaf, ctx.layout.slotBits,
          ctx.layout.relocOff, ctx.leaf.spill.memBits, ctx.leaf.loc.slotsBitOff,
          repRow (xNew := xNew) hxOld⟩, ⟨0, 0, 0⟩),
        repNumOps ctx.leaf.env ctx.layout w (repRow (xNew := xNew) hxOld) s.mem))).frontier =
      s.frontier ∧
    LeafSlotPre w ⟨ctx.leaf.env.streamBase, ctx.leaf.loc.slotsBitOff +
      (repBNew scheme hxOld hxNew).val * ctx.leaf.spill.memBits,
      ctx.leaf.spill.memBits, ctx.leaf.env.w⟩ s ∧
    (enc.header.val < 2 ^ w ∧
      enc.header.val / (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) ^ ctx.leaf.env.nLeaf ≤
        enc.header.val ∧
      enc.header.val % (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) ^ ctx.leaf.env.nLeaf ≤
        enc.header.val ∧
      0 < (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) ^ ctx.leaf.env.nLeaf) := by
  intro sw
  have haux := replaceAux_of_valid hc htr_rep htab_end hdisj_rel hwf_s xOld xNew hxOld hxNew
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hc.w_ge
  have hhdr_w : ctx.leaf.env.hdrBits ≤ w := hc.env_w ▸ hc.tables_rep.hdrBits_le_w
  have hpowN_lt := minimap_powK_off_lt hc.tables_rep.hdrBits_pos le_rfl hc.tables_bd
  have hslb2 := htr_rep.toValid.two_le_slotBits hc.tables_rep.nLeaf_pos
  have h2n1_w : 2 * ctx.leaf.env.nLeaf + 1 < 2 ^ ctx.leaf.env.w := by
    have := htr_rep.three_slotBits_le_w
    exact htr_rep.two_nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  obtain ⟨hK_w, hKn_w⟩ := spillRadix_bounds hc.tables_rep
  obtain ⟨hpck_pre, hpck_ft⟩ := packLeafSpillover_framedTriple (sp := ctx.leaf.spill) (s := s)
    hc.spill_w hc.w_ge hc.valBound_eq hc.valBound_lt hc.memBits_eq hc.quot_le hq hv hc.spillUniv_le
  have hkNew_lt : sw.spill < Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf :=
    (framedTriple_iff_realization.mp hpck_ft).2.2.2.2.1 ▸ (Spillover.encode _ _).1.isLt
  have hsp_lt : repSpliceIdx hxOld hxNew sw.spill <
      (Spillover.spillUniv (Q * V) ctx.leaf.env.nLeaf) ^ ctx.leaf.env.nLeaf :=
    (spliceBaseK_bounds (repROld hxOld).isLt (repRNew hxOld hxNew).isLt hkNew_lt
      (repSpillIdx enc).isLt).1
  have hbNew_bd := hc.slot_bd (repBNew scheme hxOld hxNew)
  refine ⟨haux, ⟨totalBits, hc.env_w, hw_pos, hhdr_w, hpowN_lt, hc.frontier_le⟩,
    ⟨totalBits, hc.env_w, htr_rep.subBits_pos, hc.env_w ▸ htr_rep.subBits_le_w,
      Nat.le_of_succ_le hslb2, hc.env_w ▸ htr_rep.three_slotBits_le_w, hc.env_w ▸ h2n1_w,
      (repSubIdx enc).isLt, (repROld hxOld).isLt, xNew.isLt,
      htr_rep.transSubOff_eq, htr_rep.transMetaOff_eq, htab_end, hfit_tb, hc.frontier_le⟩,
    hpck_pre, (framedTriple_iff_realization.mp hpck_ft).2.2.2.1,
    ⟨totalBits, hc.env_w, hc.env_w ▸ hK_w, hc.tables_rep.hdrBits_pos, hhdr_w,
      (hc.env_w ▸ hKn_w).le, (repROld hxOld).isLt, (repRNew hxOld hxNew).isLt,
      hc.tables_rep.spillRadix_eq.symm ▸ hkNew_lt,
      hc.tables_rep.spillRadix_eq.symm ▸ (repSpillIdx enc).isLt,
      fun r hr => hc.tables_rep.spillRadix_eq.symm ▸ haux.powK r hr,
      hc.tables_bd, hfit_tb, hc.frontier_le⟩,
    (header_add_mul_lt_pow hc.tables_rep.hdrUniv_le_pow hsp_lt
      (Cslib.BitString.subsetEquiv _ _ ⟨repS' enc xOld xNew, repS'_card hxOld hxNew⟩).isLt).trans_le
      (Nat.pow_le_pow_right two_pos hhdr_w),
    iterationSafe_minimapRelocLoop haux.reloc_valid hfit_tb,
    (framedTriple_iff_realization.mp (minimapRelocLoop_framedTriple haux.reloc_valid)).2.2.2.1,
    ⟨totalBits, hc.env_w, hw_pos, hc.memBits_lt.le, hbNew_bd,
      fun h => by
        dsimp only [Fits] at hfit_tb h ⊢
        omega,
      hc.frontier_le⟩,
    (hc.leaf_rep.hdr_eq ▸ readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hhdr_w),
    Nat.div_le_self _ _, Nat.mod_le _ _,
    Nat.pow_pos (hc.tables_rep.spillRadix_eq ▸ hc.tables_rep.spillRadix_pos)⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `minimapReplaceGenProg`. -/
theorem realizes_minimapReplaceGen :
    Realizes .exact minimapReplaceGenProg WordEncoding.encode WordEncoding.encode
      MinimapReplacePre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_minimapLookupHeaderGen, realizes_minimapReadTransGen,
    realizes_packLeafSpilloverGen, realizes_minimapUpdateSpillGen, realizes_minimapRelocLoop,
    realizes_writeLeafSlotGen, realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨ctx, ⟨xOld, newEntry⟩⟩
    obtain ⟨totalBits, Q, scheme, enc, hctx, htr_rep, htab_end, hdisj_rel, hq_lt, hv_lt,
      hxOld_lt, hxNew_lt, hfit_tb, hxNew_not⟩ := h
    rcases hctx.env_w with rfl
    obtain ⟨hhdr_pre, hlkp_pre⟩ := minimap_leaf_setup hctx hxOld_lt hfit_tb
    obtain ⟨hlkp_st, hlkp_res⟩ := (framedTriple_iff_realization.mp
      (minimapLookupHeader_framedTriple rfl hctx.tables_bd hctx.frontier_le hctx.tables_rep
        enc.header ⟨xOld, hxOld_lt⟩)).2.2.2
    repeat rw [clientState_readBitsAtGenProg] at *
    simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [Fits] at *
  all_goals first
    | exact hhdr_pre
    | (rw [hctx.leaf_rep.hdr_eq]
       exact hlkp_pre)
    | omega
    | (simp only [hctx.leaf_rep.hdr_eq, hlkp_st] at *
       rcases hopt : Minimap.lookupHeader scheme enc.header ⟨xOld, hxOld_lt⟩ with _ | ⟨kOld, bOld⟩
       · rw [hopt] at hlkp_res
         exact absurd (congrArg MinimapLookupResult.found hlkp_res) hc
       · rw [hopt] at hlkp_res
         obtain ⟨hxOld_dec, hres⟩ := hlkp_res
         rw [hres] at *
         have hxOld_act := (Minimap.activeSet_eq_headerEquiv_symm enc).symm ▸ hxOld_dec
         have hxNew_act := hxNew_not hxOld_lt hxNew_lt hxOld_act
         obtain ⟨haux, hpowN_pre, htr_pre, hpck_pre, hpck_st, hus_pre, hhdr'_lt_w, hloop_safe,
             hloop_fr, hsl_pre, hhdr_lt_w, hhdr_div, hhdr_mod, hKn_pos⟩ :=
           replace_sub_pres hctx htr_rep htab_end hdisj_rel hfit_tb hmem hxOld_act hxNew_act
             hq_lt hv_lt
         obtain ⟨htr_res, htr_st⟩ := (framedTriple_iff_realization.mp haux.tr_ft).2.2.2
         obtain ⟨hus_res, hus_st⟩ := (framedTriple_iff_realization.mp (haux.us_ft
           ((Memory.spec 0).clientResult s (packLeafSpilloverGenProg
             (ctx.leaf.spill, (newEntry.quot, newEntry.val)))).spill)).2.2.2
         have hbNew_bd := hctx.slot_bd (repBNew scheme hxOld_act hxNew_act)
         have hpowN_lt := minimap_powK_off_lt hctx.tables_rep.hdrBits_pos le_rfl hctx.tables_bd
         simp only [haux.powK ctx.leaf.env.nLeaf le_rfl, haux.div_hdr, haux.mod_hdr,
           htr_st, htr_res, hpck_st, hus_st, hus_res] at hhdr_div hhdr_mod ⊢
         first
           | exact hpowN_pre
           | exact htr_pre
           | exact hpck_pre
           | exact hus_pre
           | exact hloop_safe
           | (dsimp only [LeafSlotPre] at hsl_pre ⊢
              rw [hloop_fr]
              exact hsl_pre)
           | (dsimp only [BitAccessPre] at hhdr_pre ⊢
              rw [clientState_writeLeafSlotGenProg]
              dsimp only
              rw [hloop_fr]
              exact hhdr_pre)
           | omega)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace

end
