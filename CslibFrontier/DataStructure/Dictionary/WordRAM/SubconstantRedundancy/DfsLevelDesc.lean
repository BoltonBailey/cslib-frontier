/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Per-Level Runtime Descriptors (`LevelDesc`) and `sub3` Bitstream Layout

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.1, 5.3,
and 5.6, `arXiv:2310.20536v1`). Builds the `24`-field runtime level descriptor (`LevelDesc`),
bitstream descriptor-table I/O (`readLevelDescGenProg`, `writeLevelDescGenProg`), parameterless
`StepCoordParams` synthesis (`buildStepCoordGenProg`), and level-3 subtree slice geometry
(`sub3NodeBits`, `sub3RelOff`, `sub3TotalBits`, `LayoutOffsets`, `mkCanonicalLevelDesc`,
`LevelDescTableRep`). Full level-3 DFS table initialization and `O(1)` subtree probing stay deferred
to follow-up modules under `#5349`.

`LevelDesc`, `LevelDescLoc`, `LevelDescAccessPre`, `SharedEvalScalars`, `StepParentDesc`,
`StepChildDesc`, `BuildStepCoordArgs`, `LayoutOffsets`, `LevelDescTableRep`, and the canonical
`WordEncoding` / `Memory.FramedTriple` / `Realizes .exact` infrastructure are original
formalization infrastructure over `DfsCoordSpec` and `Bitstream`.

## Main definitions

* `LevelDesc`, `encLevelDesc`, `LevelDesc.FieldsLt`: `24`-field `V`-independent runtime level
  descriptor, its faithful register encoding, and per-field bit-width predicate.
* `LevelDescLoc`, `encLevelDescLoc`, `LevelDescAccessPre`: `5`-word bitstream table locator and
  safety domain shared by `readLevelDescGenProg` and `writeLevelDescGenProg`.
* `readLevelDescPure`, `readLevelDescGenProg`, `writeLevelDescGenProg`: pure descriptor extractor
  and parameter-free (`¬ReadsWidth`) bitstream read/write routines (`cost ≤ 48` / `96`).
* `SharedEvalScalars`, `encSharedEvalScalars`, `StepParentDesc`, `encStepParentDesc`,
  `LevelDesc.toStepParent`, `StepChildDesc`, `encStepChildDesc`, `LevelDesc.toStepChild`,
  `BuildStepCoordArgs`, `encBuildStepCoordArgs`: register records for runtime `StepCoordParams`
  assembly.
* `buildStepCoordGenProg`, `BuildStepCoordPre`: zero-cost parameterless builder assembling
  `StepCoordParams` from `SharedEvalScalars`, `StepParentDesc`, `StepChildDesc`, and edge offsets.
* `sub3NodeBits`, `sub3RelOff`, `sub3TotalBits`: bit widths and relative offsets for level-3
  subtree slices `M_{u₃}` across levels `3 ≤ j ≤ depth`.
* `LayoutOffsets`, `mkCanonicalScalars`, `mkCanonicalLevelDesc`, `LevelDescTableRep`: layout
  schedule, canonical builders, and representation invariant for level descriptor tables.

## Main results

* `encLevelDesc_readLevelDescPure`, `readLevelDescPure_eq_of_enc`: coordinate extractor and
  pointwise encoding characterization for `readLevelDescPure`.
* `readLevelDesc_state_and_cost`, `readLevelDesc_framedTriple`, `realizes_readLevelDescGen`:
  exact state, cost, `Memory.FramedTriple`, and `Realizes .exact` specs for `readLevelDescGenProg`.
* `writeLevelDesc_framedTriple`, `realizes_writeLevelDescGen`: `Memory.FramedTriple` (including
  read-back, frontier preservation, and disjoint-slice preservation) and `Realizes .exact` specs
  for `writeLevelDescGenProg`.
* `realizes_buildStepCoordGen`: uniform `Realizes .exact` certificate for `buildStepCoordGenProg`.
* `sub3RelOff_add_level_le_total`, `sub3RelOff_add_node_le_total`, `sub3TotalBits_pos`: `sub3`
  level and node slice containment and positivity.
* `LevelDescTableRep.congr`, `LevelDescTableRep.fieldBits_pos`, `buildStepCoord_canonical_eq`:
  bitstream slice congruence and field-width positivity for `LevelDescTableRep`, plus canonical
  agreement between `buildStepCoordGenProg` and `mkStepCoordParams`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.Probability Finset

/-! ## Section 1: Runtime `LevelDesc` records and bitstream table I/O -/

/-- Per-level `V`-independent runtime descriptor (`24` fields) stored in `streamBase` at
`descBaseOff + ℓ * (24 * fb)` for `0 ≤ ℓ ≤ depth`. -/
structure LevelDesc where
  /-- Cumulative branching bits up to level `ℓ`. -/
  cumBranchBits : ℕ
  /-- Branching bits at level `ℓ` (`0` at leaves). -/
  branchBits : ℕ
  /-- Lower size parameter `nLow ℓ`. -/
  nLow : ℕ
  /-- Upper size parameter `nHigh ℓ`. -/
  nHigh : ℕ
  /-- Active ID width `idBits ℓ` (`0` at top router level `0`). -/
  idBits : ℕ
  /-- Quotient remainder bits `remBits ℓ`. -/
  remBits : ℕ
  /-- Cumulative remainder bits from level `3` to `ℓ`. -/
  cumRemFrom3 : ℕ
  /-- Quotient field width `Nat.clog 2 (quotUniv ℓ)`. -/
  quotBits : ℕ
  /-- Node hash seed width `nodeHashSeedBits ℓ`. -/
  nodeHashSeedBits : ℕ
  /-- ID compressor seed width `idCompressorSeedBits`. -/
  idSeedBits : ℕ
  /-- Indicator `1` if level `ℓ` uses double-tabulation routing, else `0`. -/
  usesDoubleTab : ℕ
  /-- Character bit width for double-tabulation routing (`0` if trinomial). -/
  dtCharBits : ℕ
  /-- Effective trinomial chunk width for level-`ℓ` router. -/
  triRouterCeff : ℕ
  /-- Effective trinomial half-limb count for level-`ℓ` router. -/
  triRouterHalfLimbs : ℕ
  /-- Trinomial degree for level-`ℓ` router. -/
  triRouterKdeg : ℕ
  /-- Effective trinomial chunk width for level-`ℓ` ID compressor. -/
  triIdCeff : ℕ
  /-- Effective trinomial half-limb count for level-`ℓ` ID compressor. -/
  triIdHalfLimbs : ℕ
  /-- Level seed-array base bit offset. -/
  seedBaseOff : ℕ
  /-- Level waiting-list base bit offset. -/
  waitBaseOff : ℕ
  /-- Inner storage table slot capacity (`0` at top router level `0`). -/
  tableCap : ℕ
  /-- Inner metadata base bit offset. -/
  metaBaseOff : ℕ
  /-- Cumulative payload quotient bit width. -/
  cumPayloadQuotBits : ℕ
  /-- Cumulative payload slot count. -/
  cumPayloadSlots : ℕ
  /-- Level-`ℓ` relative bit offset inside a level-3 `sub3` subtree slice. -/
  sub3RelOff : ℕ
  deriving DecidableEq

/-- Faithful `24`-word register encoding of `LevelDesc`. -/
word_enc_structure encLevelDesc : LevelDesc where
  cumBranchBits : wordWords, branchBits : wordWords, nLow : wordWords, nHigh : wordWords,
  idBits : wordWords, remBits : wordWords, cumRemFrom3 : wordWords, quotBits : wordWords,
  nodeHashSeedBits : wordWords, idSeedBits : wordWords, usesDoubleTab : wordWords,
  dtCharBits : wordWords, triRouterCeff : wordWords, triRouterHalfLimbs : wordWords,
  triRouterKdeg : wordWords, triIdCeff : wordWords, triIdHalfLimbs : wordWords,
  seedBaseOff : wordWords, waitBaseOff : wordWords, tableCap : wordWords,
  metaBaseOff : wordWords, cumPayloadQuotBits : wordWords, cumPayloadSlots : wordWords,
  sub3RelOff : wordWords

instance : WordEncoding LevelDesc := ⟨24, encLevelDesc⟩

/-- All `24` fields of `d : LevelDesc` fit strictly below `2 ^ fb`. -/
@[expose] def LevelDesc.FieldsLt (fb : ℕ) (d : LevelDesc) : Prop :=
  d.cumBranchBits < 2 ^ fb ∧ d.branchBits < 2 ^ fb ∧ d.nLow < 2 ^ fb ∧ d.nHigh < 2 ^ fb ∧
  d.idBits < 2 ^ fb ∧ d.remBits < 2 ^ fb ∧ d.cumRemFrom3 < 2 ^ fb ∧ d.quotBits < 2 ^ fb ∧
  d.nodeHashSeedBits < 2 ^ fb ∧ d.idSeedBits < 2 ^ fb ∧ d.usesDoubleTab < 2 ^ fb ∧
  d.dtCharBits < 2 ^ fb ∧ d.triRouterCeff < 2 ^ fb ∧ d.triRouterHalfLimbs < 2 ^ fb ∧
  d.triRouterKdeg < 2 ^ fb ∧ d.triIdCeff < 2 ^ fb ∧ d.triIdHalfLimbs < 2 ^ fb ∧
  d.seedBaseOff < 2 ^ fb ∧ d.waitBaseOff < 2 ^ fb ∧ d.tableCap < 2 ^ fb ∧
  d.metaBaseOff < 2 ^ fb ∧ d.cumPayloadQuotBits < 2 ^ fb ∧ d.cumPayloadSlots < 2 ^ fb ∧
  d.sub3RelOff < 2 ^ fb

/-- Register locator record `(streamBase, descBaseOff, fieldBits, wordBits, level)` for
`readLevelDescGenProg` and `writeLevelDescGenProg`. -/
structure LevelDescLoc where
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the level-descriptor table in `streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width `fb` allocated to each descriptor field. -/
  fieldBits : ℕ
  /-- Machine word width `w`. -/
  wordBits : ℕ
  /-- Table entry level index `ℓ`. -/
  level : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `LevelDescLoc`. -/
word_enc_structure encLevelDescLoc : LevelDescLoc where
  streamBase : wordWords, descBaseOff : wordWords, fieldBits : wordWords,
  wordBits : wordWords, level : wordWords

instance : WordEncoding LevelDescLoc := ⟨5, encLevelDescLoc⟩

private structure FieldOctet where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  f6 : ℕ
  f7 : ℕ
  deriving DecidableEq

private word_enc_structure encFieldOctet : FieldOctet where
  f0 : wordWords, f1 : wordWords, f2 : wordWords, f3 : wordWords,
  f4 : wordWords, f5 : wordWords, f6 : wordWords, f7 : wordWords

private instance : WordEncoding FieldOctet := ⟨8, encFieldOctet⟩

private def FieldOctet.FieldsLt (fb : ℕ) (o : FieldOctet) : Prop :=
  o.f0 < 2 ^ fb ∧ o.f1 < 2 ^ fb ∧ o.f2 < 2 ^ fb ∧ o.f3 < 2 ^ fb ∧
  o.f4 < 2 ^ fb ∧ o.f5 < 2 ^ fb ∧ o.f6 < 2 ^ fb ∧ o.f7 < 2 ^ fb

private abbrev LevelDesc.toOctet0 (d : LevelDesc) : FieldOctet :=
  ⟨d.cumBranchBits, d.branchBits, d.nLow, d.nHigh, d.idBits, d.remBits, d.cumRemFrom3, d.quotBits⟩

private abbrev LevelDesc.toOctet1 (d : LevelDesc) : FieldOctet :=
  ⟨d.nodeHashSeedBits, d.idSeedBits, d.usesDoubleTab, d.dtCharBits, d.triRouterCeff,
   d.triRouterHalfLimbs, d.triRouterKdeg, d.triIdCeff⟩

private abbrev LevelDesc.toOctet2 (d : LevelDesc) : FieldOctet :=
  ⟨d.triIdHalfLimbs, d.seedBaseOff, d.waitBaseOff, d.tableCap, d.metaBaseOff,
   d.cumPayloadQuotBits, d.cumPayloadSlots, d.sub3RelOff⟩

private abbrev LevelDesc.ofOctets (g0 g1 g2 : FieldOctet) : LevelDesc :=
  { cumBranchBits := g0.f0, branchBits := g0.f1, nLow := g0.f2, nHigh := g0.f3,
    idBits := g0.f4, remBits := g0.f5, cumRemFrom3 := g0.f6, quotBits := g0.f7,
    nodeHashSeedBits := g1.f0, idSeedBits := g1.f1, usesDoubleTab := g1.f2,
    dtCharBits := g1.f3, triRouterCeff := g1.f4, triRouterHalfLimbs := g1.f5,
    triRouterKdeg := g1.f6, triIdCeff := g1.f7, triIdHalfLimbs := g2.f0,
    seedBaseOff := g2.f1, waitBaseOff := g2.f2, tableCap := g2.f3,
    metaBaseOff := g2.f4, cumPayloadQuotBits := g2.f5, cumPayloadSlots := g2.f6,
    sub3RelOff := g2.f7 }

private theorem LevelDesc.ofOctets_toOctets (d : LevelDesc) :
    LevelDesc.ofOctets d.toOctet0 d.toOctet1 d.toOctet2 = d :=
  rfl

private theorem LevelDesc.fieldsLt_iff_octets {fb : ℕ} {d : LevelDesc} :
    d.FieldsLt fb ↔ d.toOctet0.FieldsLt fb ∧ d.toOctet1.FieldsLt fb ∧ d.toOctet2.FieldsLt fb := by
  simp only [LevelDesc.FieldsLt, FieldOctet.FieldsLt, and_assoc]

private def readFieldOctetPure (base bitPos width w : ℕ) (mem : ℕ → ℕ) : FieldOctet :=
  let r k := readBitsAt base (bitPos + k * width) width w mem
  ⟨r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7⟩

private theorem readFieldOctetPure_congr {base off width w : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (heq : ∀ k < 8,
      readBitsAt base (off + k * width) width w mem₁ =
        readBitsAt base (off + k * width) width w mem₂) :
    readFieldOctetPure base off width w mem₁ = readFieldOctetPure base off width w mem₂ := by
  dsimp only [readFieldOctetPure]
  congr 1 <;> exact heq _ (by decide)

private def readFieldOctetGenProg (a : BitAccess) : Memory.Prog FieldOctet := do
  let f0 ← readBitsAtGenProg a
  let f1 ← readBitsAtGenProg { a with bitPos := a.bitPos + a.width }
  let f2 ← readBitsAtGenProg { a with bitPos := a.bitPos + 2 * a.width }
  let f3 ← readBitsAtGenProg { a with bitPos := a.bitPos + 3 * a.width }
  let f4 ← readBitsAtGenProg { a with bitPos := a.bitPos + 4 * a.width }
  let f5 ← readBitsAtGenProg { a with bitPos := a.bitPos + 5 * a.width }
  let f6 ← readBitsAtGenProg { a with bitPos := a.bitPos + 6 * a.width }
  let f7 ← readBitsAtGenProg { a with bitPos := a.bitPos + 7 * a.width }
  pure ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩

private def writeFieldOctetGenProg : BitAccess × FieldOctet → Memory.Prog Unit
  | (a, o) => do
    writeBitsAtGenProg (a, o.f0)
    writeBitsAtGenProg ({ a with bitPos := a.bitPos + a.width }, o.f1)
    writeBitsAtGenProg ({ a with bitPos := a.bitPos + 2 * a.width }, o.f2)
    writeBitsAtGenProg ({ a with bitPos := a.bitPos + 3 * a.width }, o.f3)
    writeBitsAtGenProg ({ a with bitPos := a.bitPos + 4 * a.width }, o.f4)
    writeBitsAtGenProg ({ a with bitPos := a.bitPos + 5 * a.width }, o.f5)
    writeBitsAtGenProg ({ a with bitPos := a.bitPos + 6 * a.width }, o.f6)
    writeBitsAtGenProg ({ a with bitPos := a.bitPos + 7 * a.width }, o.f7)

private def OctetAccessPre (w : ℕ) (a : BitAccess) (s : Memory.State) : Prop :=
  ∃ totalBits,
    a.wordBits = w ∧ 0 < a.width ∧ a.width ≤ w ∧ a.bitPos + 8 * a.width ≤ totalBits ∧
    Fits w (a.bitPos + 7 * a.width) ∧ a.base + packedWords totalBits 1 w ≤ s.frontier

private theorem readFieldOctet_spec (a : BitAccess) (s : Memory.State) :
    (Memory.spec 0).clientState s (readFieldOctetGenProg a) = s ∧
    memoryCost (readFieldOctetGenProg a) s = 16 ∧
    (Memory.spec 0).clientResult s (readFieldOctetGenProg a) =
      readFieldOctetPure a.base a.bitPos a.width a.wordBits s.mem := by
  simp [-bind_pure_comp, readFieldOctetGenProg, readFieldOctetPure,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure,
    clientState_readBitsAtGenProg, memoryCost_bind', memoryCost_pure]

private theorem realizes_readFieldOctetGen :
    Realizes .exact readFieldOctetGenProg WordEncoding.encode WordEncoding.encode
      OctetAccessPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    obtain ⟨totalBits, rfl, hfb_pos, hfb_w, hbd, hfit_tb, hfr⟩ := h
    repeat rw [clientState_readBitsAtGenProg] at *
    try dsimp only [BitAccessPre] at *
    first | exact ⟨totalBits, rfl, hfb_pos.trans_le hfb_w, hfb_w, by omega, hfr⟩ | wram_omega

private theorem realizes_writeFieldOctetGen :
    Realizes .exact writeFieldOctetGenProg WordEncoding.encode WordEncoding.encode
      (fun w (a, o) s => OctetAccessPre w a s ∧ o.FieldsLt a.width) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen] cases ⟨a, o⟩
  all_goals
    obtain ⟨⟨totalBits, rfl, hfb_pos, hfb_w, hbd, hfit_tb, hfr⟩, _⟩ := h
    repeat rw [clientState_writeBitsAtGenProg] at *
    dsimp only [BitAccessPre] at *
    first | exact ⟨totalBits, rfl, hfb_pos.trans_le hfb_w, hfb_w, by omega, hfr⟩ | wram_omega

private theorem readFieldOctet_framedTriple {w totalBits : ℕ} {a : BitAccess} {s : Memory.State}
    (hw_eq : a.wordBits = w) (hfb_pos : 0 < a.width) (hbd : a.bitPos + 8 * a.width ≤ totalBits)
    (hw_pos : 0 < w) (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readFieldOctetGenProg a) 16 ∅ fun o t =>
      o = readFieldOctetPure a.base a.bitPos a.width w s.mem ∧ t = s := by
  rcases a with ⟨base, bitPos, width, wordBits⟩
  subst hw_eq
  dsimp only [readFieldOctetGenProg, readFieldOctetPure] at *
  change Memory.FramedTriple wordBits s _ (2 + (2 + (2 + (2 + (2 + (2 + (2 + (2 + 0)))))))) ∅ _
  iterate 8 (refine readBitsAtGenProg_framedTriple_bind hw_pos _ _ _ (by omega) hfr ?_)
  exact Memory.FramedTriple.pure ⟨by simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul], rfl⟩

private def FieldSlicePost (w streamBase off len : ℕ)
    (P : (ℕ → ℕ) → Prop) (s₀ : Memory.State) (_ : Unit) (t : Memory.State) : Prop :=
  t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧ P t.mem ∧
  (∀ off' width, (off' + width ≤ off ∨ off + len ≤ off') →
    readBitsAt streamBase off' width w t.mem = readBitsAt streamBase off' width w s₀.mem)

private theorem writeField_ft {w totalBits streamBase off pos fb v : ℕ} {s₀ : Memory.State}
    (hoff : pos = off) (hfb_w : fb ≤ w) (hpos : pos < totalBits) (hv : v < 2 ^ fb)
    (hwf : Memory.WellFormed w s₀) (hfr : streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    Memory.FramedTriple w s₀ (writeBitsAtGenProg (⟨streamBase, pos, fb, w⟩, v)) 4
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
      (FieldSlicePost w streamBase off fb (fun m => readBitsAt streamBase pos fb w m = v) s₀) := by
  subst hoff
  exact (writeBitsAtGenProg_framedTriple_unit hfb_w hpos hwf hfr).mono le_rfl fun _ _ ⟨_, ht⟩ =>
    ht.symm ▸ ⟨rfl, hwf.writeBitsAt hfb_w v, readBitsAt_writeBitsAt_self _ _ _ _ _ hv,
      fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint (pos_of_packedWords_le hwf hfr) hd.symm _ _⟩

private theorem writeFieldSlice_bind {w totalBits streamBase off₁ len₁ len₂ c₁ c₂ : ℕ}
    {P₁ P₂ : (ℕ → ℕ) → Prop} {p₁ p₂ : Memory.Prog Unit} {s₀ : Memory.State}
    (hp1 : Memory.FramedTriple w s₀ p₁ c₁
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
      (FieldSlicePost w streamBase off₁ len₁ P₁ s₀))
    (hp2 : ∀ s₁ : Memory.State, FieldSlicePost w streamBase off₁ len₁ P₁ s₀ () s₁ →
      Memory.FramedTriple w s₁ p₂ c₂
        (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
        (FieldSlicePost w streamBase (off₁ + len₁) len₂ P₂ s₁))
    (hpres : ∀ m₀ m₁,
      (∀ off' width, off₁ ≤ off' → off' + width ≤ off₁ + len₁ →
        readBitsAt streamBase off' width w m₁ = readBitsAt streamBase off' width w m₀) →
      P₁ m₀ → P₁ m₁) :
    Memory.FramedTriple w s₀ (p₁ >>= fun _ => p₂) (c₁ + c₂)
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
      (FieldSlicePost w streamBase off₁ (len₁ + len₂) (fun m => P₁ m ∧ P₂ m) s₀) :=
  FramedTriple.bind_same (hp1.mono le_rfl fun _ t₁ ht1 =>
    (hp2 t₁ ht1).mono le_rfl fun _ t₂ ⟨hfr2, hwf2, hp2_2, hdisj2⟩ =>
      ⟨hfr2.trans ht1.1, hwf2,
        ⟨hpres _ _ (fun _ _ _ hle => hdisj2 _ _ (Or.inl hle)) ht1.2.2.1, hp2_2⟩,
        fun off' width hdisj => hdisj.elim
          (fun hle => (hdisj2 _ _ (Or.inl (by omega))).trans (ht1.2.2.2 _ _ (Or.inl hle)))
          (fun hge => (hdisj2 _ _ (Or.inr (by omega))).trans (ht1.2.2.2 _ _ (Or.inr (by omega))))⟩)

private theorem writeFieldOctet_ft {w totalBits streamBase off pos fb : ℕ} {o : FieldOctet}
    {s₀ : Memory.State} (hoff : pos = off) (hfb_pos : 0 < fb) (hfb_w : fb ≤ w)
    (hbd : pos + 8 * fb ≤ totalBits) (hwf : Memory.WellFormed w s₀)
    (hfr : streamBase + packedWords totalBits 1 w ≤ s₀.frontier) (ho : o.FieldsLt fb) :
    Memory.FramedTriple w s₀ (writeFieldOctetGenProg (⟨streamBase, pos, fb, w⟩, o)) 32
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
      (FieldSlicePost w streamBase off (8 * fb)
        (fun m => readFieldOctetPure streamBase pos fb w m = o) s₀) := by
  subst hoff
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ho
  let r p m := readBitsAt streamBase p fb w m
  dsimp only [writeFieldOctetGenProg]
  refine (?_ : Memory.FramedTriple w s₀ _ (4 + (4 + (4 + (4 + (4 + (4 + (4 + 4))))))) _
    (FieldSlicePost w streamBase pos (fb + (fb + (fb + (fb + (fb + (fb + (fb + fb)))))))
      (fun m => r pos m = o.f0 ∧ r (pos + fb) m = o.f1 ∧ r (pos + 2 * fb) m = o.f2 ∧
        r (pos + 3 * fb) m = o.f3 ∧ r (pos + 4 * fb) m = o.f4 ∧ r (pos + 5 * fb) m = o.f5 ∧
        r (pos + 6 * fb) m = o.f6 ∧ r (pos + 7 * fb) m = o.f7) s₀)).mono le_rfl
    fun _ _ ⟨hfr', hwf', ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩, hd⟩ =>
      ⟨hfr', hwf', by simp [readFieldOctetPure, r, e0, e1, e2, e3, e4, e5, e6, e7],
        fun _ _ hor => hd _ _ (by omega)⟩
  iterate 7
    refine writeFieldSlice_bind
      (writeField_ft (totalBits := totalBits) (by omega) hfb_w (by omega) (by assumption)
        (by assumption) (by omega))
      (fun _ ⟨_, _, _⟩ => ?_) (fun _ _ hc hr => hr ▸ hc _ _ (by omega) (by omega))
  exact writeField_ft (totalBits := totalBits) (by omega) hfb_w (by omega) h7 (by assumption)
    (by omega)

/-- Shared safety domain for `readLevelDescGenProg` and `writeLevelDescGenProg`. -/
@[expose] def LevelDescAccessPre (w : ℕ) (loc : LevelDescLoc) (s : Memory.State) : Prop :=
  ∃ totalBits,
    loc.wordBits = w ∧ 0 < loc.fieldBits ∧ loc.fieldBits ≤ w ∧
    loc.descBaseOff + (loc.level + 1) * (24 * loc.fieldBits) ≤ totalBits ∧
    Fits w (loc.descBaseOff + (loc.level + 1) * (24 * loc.fieldBits)) ∧
    loc.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Pure `LevelDesc` extractor matching `readLevelDescGenProg loc` on memory `mem`. -/
@[expose] def readLevelDescPure (loc : LevelDescLoc) (mem : ℕ → ℕ) : LevelDesc :=
  let off0 := loc.descBaseOff + loc.level * (24 * loc.fieldBits)
  let r := fun k => readBitsAt loc.streamBase (off0 + k * loc.fieldBits) loc.fieldBits
    loc.wordBits mem
  ⟨r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10, r 11,
   r 12, r 13, r 14, r 15, r 16, r 17, r 18, r 19, r 20, r 21, r 22, r 23⟩

/-- Coordinate `k : Fin 24` of `encLevelDesc (readLevelDescPure loc mem)` equals the `k`-th
`loc.fieldBits`-wide slice at
`loc.descBaseOff + loc.level * (24 * loc.fieldBits) + k.val * loc.fieldBits`. -/
theorem encLevelDesc_readLevelDescPure (loc : LevelDescLoc) (mem : ℕ → ℕ) (k : Fin 24) :
    encLevelDesc (readLevelDescPure loc mem) k =
      readBitsAt loc.streamBase
        (loc.descBaseOff + loc.level * (24 * loc.fieldBits) + k.val * loc.fieldBits)
        loc.fieldBits loc.wordBits mem :=
  match k with
  | ⟨0, _⟩ => encLevelDesc_coord_0 _ | ⟨1, _⟩ => encLevelDesc_coord_1 _
  | ⟨2, _⟩ => encLevelDesc_coord_2 _ | ⟨3, _⟩ => encLevelDesc_coord_3 _
  | ⟨4, _⟩ => encLevelDesc_coord_4 _ | ⟨5, _⟩ => encLevelDesc_coord_5 _
  | ⟨6, _⟩ => encLevelDesc_coord_6 _ | ⟨7, _⟩ => encLevelDesc_coord_7 _
  | ⟨8, _⟩ => encLevelDesc_coord_8 _ | ⟨9, _⟩ => encLevelDesc_coord_9 _
  | ⟨10, _⟩ => encLevelDesc_coord_10 _ | ⟨11, _⟩ => encLevelDesc_coord_11 _
  | ⟨12, _⟩ => encLevelDesc_coord_12 _ | ⟨13, _⟩ => encLevelDesc_coord_13 _
  | ⟨14, _⟩ => encLevelDesc_coord_14 _ | ⟨15, _⟩ => encLevelDesc_coord_15 _
  | ⟨16, _⟩ => encLevelDesc_coord_16 _ | ⟨17, _⟩ => encLevelDesc_coord_17 _
  | ⟨18, _⟩ => encLevelDesc_coord_18 _ | ⟨19, _⟩ => encLevelDesc_coord_19 _
  | ⟨20, _⟩ => encLevelDesc_coord_20 _ | ⟨21, _⟩ => encLevelDesc_coord_21 _
  | ⟨22, _⟩ => encLevelDesc_coord_22 _ | ⟨23, _⟩ => encLevelDesc_coord_23 _
  | ⟨n + 24, hk⟩ => absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 24 n))

/-- Pointwise encoding characterization of `readLevelDescPure`: if all `24` packed slices match
`encLevelDesc d k`, then `readLevelDescPure loc mem = d`. -/
theorem readLevelDescPure_eq_of_enc {loc : LevelDescLoc} {mem : ℕ → ℕ} {d : LevelDesc}
    (h : ∀ k : Fin 24,
      readBitsAt loc.streamBase
        (loc.descBaseOff + loc.level * (24 * loc.fieldBits) + k.val * loc.fieldBits)
        loc.fieldBits loc.wordBits mem = encLevelDesc d k) :
    readLevelDescPure loc mem = d :=
  encLevelDesc.injective (funext fun k => (encLevelDesc_readLevelDescPure loc mem k).trans (h k))

private theorem readLevelDescPure_eq_octets (loc : LevelDescLoc) (mem : ℕ → ℕ) :
    readLevelDescPure loc mem =
      let off0 := loc.descBaseOff + loc.level * (24 * loc.fieldBits)
      LevelDesc.ofOctets
        (readFieldOctetPure loc.streamBase off0 loc.fieldBits loc.wordBits mem)
        (readFieldOctetPure loc.streamBase (off0 + 8 * loc.fieldBits) loc.fieldBits
          loc.wordBits mem)
        (readFieldOctetPure loc.streamBase (off0 + 16 * loc.fieldBits) loc.fieldBits
          loc.wordBits mem) := by
  simp only [readLevelDescPure, readFieldOctetPure, LevelDesc.ofOctets, Nat.add_assoc,
    ← Nat.add_mul]

/-- Parameter-free `Memory.Prog` reading the `LevelDesc` record at `loc`. -/
def readLevelDescGenProg (loc : LevelDescLoc) : Memory.Prog LevelDesc := do
  let off0 := loc.descBaseOff + loc.level * (24 * loc.fieldBits)
  let g0 ← readFieldOctetGenProg ⟨loc.streamBase, off0, loc.fieldBits, loc.wordBits⟩
  let g1 ← readFieldOctetGenProg ⟨loc.streamBase, off0 + 8 * loc.fieldBits, loc.fieldBits,
    loc.wordBits⟩
  let g2 ← readFieldOctetGenProg ⟨loc.streamBase, off0 + 16 * loc.fieldBits, loc.fieldBits,
    loc.wordBits⟩
  pure (LevelDesc.ofOctets g0 g1 g2)

/-- Parameter-free `Memory.Prog` writing `desc` into the descriptor slot at `loc`. -/
def writeLevelDescGenProg : LevelDescLoc × LevelDesc → Memory.Prog Unit
  | (loc, desc) => do
    let off0 := loc.descBaseOff + loc.level * (24 * loc.fieldBits)
    writeFieldOctetGenProg (⟨loc.streamBase, off0, loc.fieldBits, loc.wordBits⟩, desc.toOctet0)
    writeFieldOctetGenProg (⟨loc.streamBase, off0 + 8 * loc.fieldBits, loc.fieldBits,
      loc.wordBits⟩, desc.toOctet1)
    writeFieldOctetGenProg (⟨loc.streamBase, off0 + 16 * loc.fieldBits, loc.fieldBits,
      loc.wordBits⟩, desc.toOctet2)

/-- Exact state, cost (`48`), and result equations for `readLevelDescGenProg`. -/
theorem readLevelDesc_state_and_cost (loc : LevelDescLoc) (s : Memory.State) :
    (Memory.spec 0).clientState s (readLevelDescGenProg loc) = s ∧
    memoryCost (readLevelDescGenProg loc) s = 48 ∧
    (Memory.spec 0).clientResult s (readLevelDescGenProg loc) =
      readLevelDescPure loc s.mem := by
  simp [-bind_pure_comp, readLevelDescGenProg, readLevelDescPure_eq_octets,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure,
    memoryCost_bind', memoryCost_pure, fun a s => (readFieldOctet_spec a s).1,
    fun a s => (readFieldOctet_spec a s).2.1, fun a s => (readFieldOctet_spec a s).2.2]

/-- `Memory.FramedTriple` specification for `readLevelDescGenProg` (`cost ≤ 48`, read-only `∅`). -/
theorem readLevelDesc_framedTriple {w totalBits : ℕ} {loc : LevelDescLoc} {s : Memory.State}
    (hw_eq : loc.wordBits = w) (hfb_pos : 0 < loc.fieldBits)
    (hbd : loc.descBaseOff + (loc.level + 1) * (24 * loc.fieldBits) ≤ totalBits)
    (hw_pos : 0 < w) (hfr : loc.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readLevelDescGenProg loc) 48 ∅ fun d t =>
      d = readLevelDescPure loc s.mem ∧ t = s := by
  subst hw_eq
  rw [Nat.succ_mul] at hbd
  dsimp only [readLevelDescGenProg]
  rw [readLevelDescPure_eq_octets]
  change Memory.FramedTriple _ s _ (16 + (16 + (16 + 0))) ∅ _
  iterate 3
    refine FramedTriple.call_eq
      (readFieldOctet_framedTriple rfl hfb_pos (by wram_omega) hw_pos hfr) subset_rfl ?_
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

private theorem writeFieldOctet_frontier (x : BitAccess × FieldOctet) (s : Memory.State) :
    ((Memory.spec 0).clientState s (writeFieldOctetGenProg x)).frontier = s.frontier := by
  simp [writeFieldOctetGenProg, StateTransitionSpec.clientState_bind,
    clientState_writeBitsAtGenProg]

/-- Uniform parameter-free `Realizes .exact` certificate for `readLevelDescGenProg`. -/
theorem realizes_readLevelDescGen :
    Realizes .exact readLevelDescGenProg WordEncoding.encode WordEncoding.encode
      LevelDescAccessPre (fun _ _ => 0) := by
  realize [realizes_readFieldOctetGen]
  all_goals
    obtain ⟨totalBits, rfl, hfb_pos, hfb_w, hbd, hfit_bd, hfr⟩ := h
    rw [Nat.succ_mul] at hbd hfit_bd
    repeat rw [(readFieldOctet_spec _ _).1] at *
    try dsimp only [OctetAccessPre] at *
    first
    | exact ⟨totalBits, rfl, hfb_pos, hfb_w, by omega, by wram_omega, hfr⟩
    | wram_omega [Nat.le_mul_of_pos_right 24 hfb_pos]

/-- Uniform parameter-free `Realizes .exact` certificate for `writeLevelDescGenProg`. -/
theorem realizes_writeLevelDescGen :
    Realizes .exact writeLevelDescGenProg WordEncoding.encode WordEncoding.encode
      (fun w (loc, desc) s => LevelDescAccessPre w loc s ∧ desc.FieldsLt loc.fieldBits)
      (fun _ _ => 0) := by
  realize [realizes_writeFieldOctetGen] cases ⟨loc, desc⟩
  all_goals
    obtain ⟨⟨totalBits, rfl, hfb_pos, hfb_w, hbd, hfit_bd, hfr⟩, hdesc⟩ := h
    obtain ⟨ho0, ho1, ho2⟩ := LevelDesc.fieldsLt_iff_octets.mp hdesc
    rw [Nat.succ_mul] at hbd hfit_bd
    dsimp only [OctetAccessPre] at *
    repeat rw [writeFieldOctet_frontier] at *
    first
    | exact ⟨totalBits, rfl, hfb_pos, hfb_w, by omega, by wram_omega, hfr⟩
    | assumption
    | wram_omega [Nat.le_mul_of_pos_right 24 hfb_pos]

/-- `Memory.FramedTriple` specification for `writeLevelDescGenProg` (`cost ≤ 96`), establishing
frontier preservation, well-formedness, `readLevelDescPure` read-back, and preservation of every
disjoint bitstream slice in `loc.streamBase`. -/
theorem writeLevelDesc_framedTriple {w totalBits : ℕ} {loc : LevelDescLoc} {desc : LevelDesc}
    {s₀ : Memory.State} (hw_eq : loc.wordBits = w) (hfb_pos : 0 < loc.fieldBits)
    (hfb_w : loc.fieldBits ≤ w) (hdesc : desc.FieldsLt loc.fieldBits)
    (hbd : loc.descBaseOff + (loc.level + 1) * (24 * loc.fieldBits) ≤ totalBits)
    (hwf : Memory.WellFormed w s₀)
    (hfr : loc.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    Memory.FramedTriple w s₀ (writeLevelDescGenProg (loc, desc)) 96
      (Set.Ico loc.streamBase (loc.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      readLevelDescPure loc t.mem = desc ∧
      (∀ off width,
        (off + width ≤ loc.descBaseOff + loc.level * (24 * loc.fieldBits) ∨
          loc.descBaseOff + (loc.level + 1) * (24 * loc.fieldBits) ≤ off) →
        readBitsAt loc.streamBase off width w t.mem =
          readBitsAt loc.streamBase off width w s₀.mem) := by
  subst hw_eq
  obtain ⟨ho0, ho1, ho2⟩ := LevelDesc.fieldsLt_iff_octets.mp hdesc
  rw [Nat.succ_mul] at hbd
  set off0 := loc.descBaseOff + loc.level * (24 * loc.fieldBits)
  dsimp only [writeLevelDescGenProg]
  have hcg {a o m₀ m₁}
      (hc : ∀ off' width, a ≤ off' → off' + width ≤ a + 8 * loc.fieldBits →
        readBitsAt loc.streamBase off' width loc.wordBits m₁ =
          readBitsAt loc.streamBase off' width loc.wordBits m₀)
      (he : readFieldOctetPure loc.streamBase a loc.fieldBits loc.wordBits m₀ = o) :
      readFieldOctetPure loc.streamBase a loc.fieldBits loc.wordBits m₁ = o :=
    he ▸ readFieldOctetPure_congr fun k hk => hc _ _ (by omega) (by stride_omega)
  refine (writeFieldSlice_bind
    (writeFieldOctet_ft rfl hfb_pos hfb_w (by omega) hwf hfr ho0)
    (fun _ ⟨hfr1, hwf1, _⟩ => writeFieldSlice_bind
      (writeFieldOctet_ft rfl hfb_pos hfb_w (by omega) hwf1 (hfr1.symm ▸ hfr) ho1)
      (fun _ ⟨hfr2, hwf2, _⟩ => writeFieldOctet_ft (by omega) hfb_pos hfb_w (by omega) hwf2
        (hfr2.symm ▸ hfr1.symm ▸ hfr) ho2)
      fun _ _ => hcg)
    fun _ _ => hcg).mono le_rfl ?_
  rintro _ _ ⟨hfr', hwf', ⟨e0, e1, e2⟩, hdisj⟩
  exact ⟨hfr', hwf',
    by simp only [readLevelDescPure_eq_octets, e0, e1, e2, LevelDesc.ofOctets_toOctets],
    fun _ _ hor => hdisj _ _ (hor.imp id fun hge => by stride_omega)⟩

/-! ## Section 2: `SharedEvalScalars` and runtime `buildStepCoordGenProg` -/

/-- Level-independent scalar bundle for constructing `StepCoordParams` from `LevelDesc` records at
runtime. `dtChars` and `dtRep` are zeroed whenever no level uses double tabulation. -/
structure SharedEvalScalars where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Base word address of the Four-Russians `clmul` lookup table. -/
  clmulBase : ℕ
  /-- Base word address of trinomial evaluation scratch memory. -/
  scratchBase : ℕ
  /-- Four-Russians chunk bit width `clmulChunkBits n_clmul`. -/
  bTri : ℕ
  /-- Number of characters in the double-tabulation router (`0` if unused). -/
  dtChars : ℕ
  /-- Double-tabulation repetition parameter (`0` if unused). -/
  dtRep : ℕ
  deriving DecidableEq

/-- Faithful `7`-word register encoding of `SharedEvalScalars`. -/
word_enc_structure encSharedEvalScalars : SharedEvalScalars where
  w : wordWords, streamBase : wordWords, clmulBase : wordWords, scratchBase : wordWords,
  bTri : wordWords, dtChars : wordWords, dtRep : wordWords

instance : WordEncoding SharedEvalScalars := ⟨7, encSharedEvalScalars⟩

/-- `8`-word parent descriptor slice passed to `buildStepCoordGenProg`. -/
structure StepParentDesc where
  /-- Parent branching bits `branchBits m`. -/
  branchBits : ℕ
  /-- Parent quotient remainder bits `remBits m`. -/
  remBits : ℕ
  /-- Parent ID compressor seed width. -/
  idSeedBits : ℕ
  /-- Indicator `1` for double-tabulation routing, `0` for trinomial routing. -/
  usesDoubleTab : ℕ
  /-- Double-tabulation character bit width. -/
  dtCharBits : ℕ
  /-- Effective trinomial chunk width for parent router. -/
  triRouterCeff : ℕ
  /-- Effective trinomial half-limb count for parent router. -/
  triRouterHalfLimbs : ℕ
  /-- Trinomial degree for parent router. -/
  triRouterKdeg : ℕ
  deriving DecidableEq

/-- Faithful `8`-word register encoding of `StepParentDesc`. -/
word_enc_structure encStepParentDesc : StepParentDesc where
  branchBits : wordWords, remBits : wordWords, idSeedBits : wordWords,
  usesDoubleTab : wordWords, dtCharBits : wordWords, triRouterCeff : wordWords,
  triRouterHalfLimbs : wordWords, triRouterKdeg : wordWords

instance : WordEncoding StepParentDesc := ⟨8, encStepParentDesc⟩

/-- Project the parent-level fields required by `buildStepCoordGenProg` from a `LevelDesc`. -/
@[expose] def LevelDesc.toStepParent (d : LevelDesc) : StepParentDesc :=
  { branchBits := d.branchBits, remBits := d.remBits, idSeedBits := d.idSeedBits,
    usesDoubleTab := d.usesDoubleTab, dtCharBits := d.dtCharBits,
    triRouterCeff := d.triRouterCeff, triRouterHalfLimbs := d.triRouterHalfLimbs,
    triRouterKdeg := d.triRouterKdeg }

/-- `3`-word child descriptor slice passed to `buildStepCoordGenProg`. -/
structure StepChildDesc where
  /-- Child ID bit width `idBits (m + 1)`. -/
  idBits : ℕ
  /-- Effective trinomial chunk width for child ID compressor. -/
  triIdCeff : ℕ
  /-- Effective trinomial half-limb count for child ID compressor. -/
  triIdHalfLimbs : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `StepChildDesc`. -/
word_enc_structure encStepChildDesc : StepChildDesc where
  idBits : wordWords, triIdCeff : wordWords, triIdHalfLimbs : wordWords

instance : WordEncoding StepChildDesc := ⟨3, encStepChildDesc⟩

/-- Project the child-level fields required by `buildStepCoordGenProg` from a `LevelDesc`. -/
@[expose] def LevelDesc.toStepChild (d : LevelDesc) : StepChildDesc :=
  { idBits := d.idBits, triIdCeff := d.triIdCeff, triIdHalfLimbs := d.triIdHalfLimbs }

/-- Register bundle passed to `buildStepCoordGenProg` to construct `StepCoordParams`. -/
structure BuildStepCoordArgs where
  /-- Level-independent evaluation scalars. -/
  sc : SharedEvalScalars
  /-- Parent-level descriptor slice. -/
  parent : StepParentDesc
  /-- Child-level descriptor slice. -/
  child : StepChildDesc
  /-- Parent slice base bit offset. -/
  parentBaseOff : ℕ
  /-- Parent per-node bit stride. -/
  parentStride : ℕ
  /-- Child slice base bit offset. -/
  childBaseOff : ℕ
  /-- Child per-node bit stride. -/
  childStride : ℕ
  deriving DecidableEq

/-- Faithful `22`-word register encoding of `BuildStepCoordArgs`. -/
word_enc_structure encBuildStepCoordArgs : BuildStepCoordArgs where
  sc : encSharedEvalScalars, parent : encStepParentDesc, child : encStepChildDesc,
  parentBaseOff : wordWords, parentStride : wordWords,
  childBaseOff : wordWords, childStride : wordWords

instance : WordEncoding BuildStepCoordArgs := ⟨22, encBuildStepCoordArgs⟩

/-- Pure parameter-free `Memory.Prog` assembling `StepCoordParams` from `BuildStepCoordArgs`. -/
def buildStepCoordGenProg (a : BuildStepCoordArgs) : Memory.Prog StepCoordParams :=
  if a.parent.usesDoubleTab = 1 then
    pure
      { branchBitsM := a.parent.branchBits
        remBitsM := a.parent.remBits
        parentBaseBitOff := a.parentBaseOff
        parentNodeSeedBits := a.parentStride
        parentIdSeedBits := a.parent.idSeedBits
        childBaseBitOff := a.childBaseOff
        childNodeSeedBits := a.childStride
        routerTemplate :=
          { usesDoubleTab := 1
            dt :=
              { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := 0,
                c := a.sc.dtChars, d := 2 * a.sc.dtRep * a.sc.dtChars,
                b := a.parent.dtCharBits, outBits := a.parent.branchBits }
            tri :=
              { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := 0,
                clmulBase := a.sc.clmulBase, bTri := a.sc.bTri,
                scratchBase := a.sc.scratchBase, cEff := a.parent.triRouterCeff,
                halfLimbs := a.parent.triRouterHalfLimbs, kDeg := a.parent.triRouterKdeg,
                sOut := a.parent.branchBits } }
        childIdTemplate :=
          { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := 0,
            clmulBase := a.sc.clmulBase, bTri := a.sc.bTri,
            scratchBase := a.sc.scratchBase, cEff := a.child.triIdCeff,
            halfLimbs := a.child.triIdHalfLimbs, kDeg := 2, sOut := a.child.idBits } }
  else
    pure
      { branchBitsM := a.parent.branchBits
        remBitsM := a.parent.remBits
        parentBaseBitOff := a.parentBaseOff
        parentNodeSeedBits := a.parentStride
        parentIdSeedBits := a.parent.idSeedBits
        childBaseBitOff := a.childBaseOff
        childNodeSeedBits := a.childStride
        routerTemplate :=
          { usesDoubleTab := 0
            dt :=
              { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := 0,
                c := 0, d := 0, b := 0, outBits := a.parent.branchBits }
            tri :=
              { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := 0,
                clmulBase := a.sc.clmulBase, bTri := a.sc.bTri,
                scratchBase := a.sc.scratchBase, cEff := a.parent.triRouterCeff,
                halfLimbs := a.parent.triRouterHalfLimbs, kDeg := a.parent.triRouterKdeg,
                sOut := a.parent.branchBits } }
        childIdTemplate :=
          { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := 0,
            clmulBase := a.sc.clmulBase, bTri := a.sc.bTri,
            scratchBase := a.sc.scratchBase, cEff := a.child.triIdCeff,
            halfLimbs := a.child.triIdHalfLimbs, kDeg := 2, sOut := a.child.idBits } }

/-- Safety precondition for `buildStepCoordGenProg`: requires `1 < w` and word-fit for `dt` when
double-tabulation is enabled. -/
@[expose] def BuildStepCoordPre (w : ℕ) (a : BuildStepCoordArgs) (_ : Memory.State) : Prop :=
  1 < w ∧
    (a.parent.usesDoubleTab = 1 → Fits w (2 * a.sc.dtRep) ∧ Fits w (2 * a.sc.dtRep * a.sc.dtChars))

/-- Uniform parameter-free `Realizes .exact` certificate for `buildStepCoordGenProg`. -/
theorem realizes_buildStepCoordGen :
    Realizes .exact buildStepCoordGenProg WordEncoding.encode WordEncoding.encode
      BuildStepCoordPre (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hw1, _⟩ := h
    wram_omega [lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw1)]

/-- Pure result equation for `buildStepCoordGenProg`. -/
@[simp] theorem clientResult_buildStepCoordGenProg (a : BuildStepCoordArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (buildStepCoordGenProg a) =
      { branchBitsM := a.parent.branchBits
        remBitsM := a.parent.remBits
        parentBaseBitOff := a.parentBaseOff
        parentNodeSeedBits := a.parentStride
        parentIdSeedBits := a.parent.idSeedBits
        childBaseBitOff := a.childBaseOff
        childNodeSeedBits := a.childStride
        routerTemplate :=
          { usesDoubleTab := if a.parent.usesDoubleTab = 1 then 1 else 0
            dt :=
              { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := 0,
                c := if a.parent.usesDoubleTab = 1 then a.sc.dtChars else 0,
                d := if a.parent.usesDoubleTab = 1 then 2 * a.sc.dtRep * a.sc.dtChars else 0,
                b := if a.parent.usesDoubleTab = 1 then a.parent.dtCharBits else 0,
                outBits := a.parent.branchBits }
            tri :=
              { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := 0,
                clmulBase := a.sc.clmulBase, bTri := a.sc.bTri,
                scratchBase := a.sc.scratchBase, cEff := a.parent.triRouterCeff,
                halfLimbs := a.parent.triRouterHalfLimbs, kDeg := a.parent.triRouterKdeg,
                sOut := a.parent.branchBits } }
        childIdTemplate :=
          { w := a.sc.w, streamBase := a.sc.streamBase, seedBitOff := 0,
            clmulBase := a.sc.clmulBase, bTri := a.sc.bTri,
            scratchBase := a.sc.scratchBase, cEff := a.child.triIdCeff,
            halfLimbs := a.child.triIdHalfLimbs, kDeg := 2, sOut := a.child.idBits } } := by
  dsimp only [buildStepCoordGenProg]
  split_ifs with h <;> simp only [StateTransitionSpec.clientResult_pure]

/-- `buildStepCoordGenProg` leaves the memory state unchanged. -/
theorem clientState_buildStepCoordGenProg (a : BuildStepCoordArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (buildStepCoordGenProg a) = s := by
  dsimp only [buildStepCoordGenProg]
  split_ifs <;> rfl

/-- `buildStepCoordGenProg` issues `0` memory operations. -/
@[simp] theorem memoryCost_buildStepCoordGenProg (a : BuildStepCoordArgs) (s : Memory.State) :
    memoryCost (buildStepCoordGenProg a) s = 0 := by
  dsimp only [buildStepCoordGenProg]
  split_ifs <;> rfl

/-- `Memory.FramedTriple` specification for `buildStepCoordGenProg` (`cost = 0`, read-only `∅`).
-/
theorem buildStepCoord_framedTriple (w : ℕ) (a : BuildStepCoordArgs) (s : Memory.State) :
    Memory.FramedTriple w s (buildStepCoordGenProg a) 0 ∅ fun r t =>
      r = (Memory.spec 0).clientResult s (buildStepCoordGenProg a) ∧ t = s := by
  dsimp only [buildStepCoordGenProg]
  split_ifs with h <;> refine Memory.FramedTriple.pure ⟨?_, rfl⟩ <;>
    simp only [StateTransitionSpec.clientResult_pure]

/-! ## Section 3: `sub3` layout geometry, canonical `LevelDesc` tables, and non-vacuity -/

/-- Per-node `sub3` slice bit width at level `3 ≤ j ≤ depth`: `nodeHashSeedBits j` plus either the
inner SWAR metadata word (`tableCap j * (idBits j + 4)` bits) or `leafSubBits`. -/
@[expose] def sub3NodeBits (P : TreeSchedule) (leafSubBits j : ℕ) : ℕ :=
  P.nodeHashSeedBits j +
    if j < P.depth then P.tableCap j * (P.idBits j + 4) else leafSubBits

/-- Relative starting bit offset of level `j` (`3 ≤ j ≤ depth`) inside a level-3 subtree slice
`M_{u₃}`. -/
@[expose] def sub3RelOff (P : TreeSchedule) (leafSubBits j : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico 3 j, (P.numNodes m / P.numNodes 3) * sub3NodeBits P leafSubBits m

/-- Total bit width `sub3TotalBits` of a single level-3 subtree slice `M_{u₃}` (`3 ≤ depth`). -/
@[expose] def sub3TotalBits (P : TreeSchedule) (leafSubBits : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 3 P.depth, (P.numNodes m / P.numNodes 3) * sub3NodeBits P leafSubBits m

/-- Level-`j` subtree slice lies inside `[0, sub3TotalBits P leafSubBits)` for `3 ≤ j ≤ depth`. -/
theorem sub3RelOff_add_level_le_total (P : TreeSchedule) (leafSubBits : ℕ) {j : ℕ}
    (h3j : 3 ≤ j) (hjd : j ≤ P.depth) :
    sub3RelOff P leafSubBits j +
      (P.numNodes j / P.numNodes 3) * sub3NodeBits P leafSubBits j ≤
      sub3TotalBits P leafSubBits := by
  rw [sub3RelOff, add_comm, ← Finset.sum_insert
    (f := fun m => (P.numNodes m / P.numNodes 3) * sub3NodeBits P leafSubBits m) (by simp)]
  exact Finset.sum_le_sum_of_subset fun m hm => by
    simp only [mem_insert, mem_Ico, mem_Icc] at hm ⊢
    omega

/-- Node entry `(j, v_rel)` (`3 ≤ j ≤ depth`, `v_rel < 2 ^ cumBranchFrom P 3 j`) ends inside
`[0, sub3TotalBits P leafSubBits)`. -/
theorem sub3RelOff_add_node_le_total (P : TreeSchedule) (leafSubBits : ℕ) {j v_rel : ℕ}
    (h3j : 3 ≤ j) (hjd : j ≤ P.depth) (hv_rel : v_rel < 2 ^ cumBranchFrom P 3 j) :
    sub3RelOff P leafSubBits j + v_rel * sub3NodeBits P leafSubBits j +
      sub3NodeBits P leafSubBits j ≤ sub3TotalBits P leafSubBits := by
  stride_omega [sub3RelOff_add_level_le_total P leafSubBits h3j hjd,
    numNodes_div_eq_two_pow_cumBranchFrom P h3j ▸ hv_rel]

/-- Every schedule with `3 ≤ P.depth` has strictly positive `sub3TotalBits`. -/
theorem sub3TotalBits_pos (P : TreeSchedule) (leafSubBits : ℕ) (h3 : 3 ≤ P.depth) :
    0 < sub3TotalBits P leafSubBits := by
  have h1 := Finset.single_le_sum
    (f := fun m => (P.numNodes m / P.numNodes 3) * sub3NodeBits P leafSubBits m)
    (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, h3⟩)
  change _ ≤ sub3TotalBits P leafSubBits at h1
  simp only [Nat.div_self (P.numNodes_pos 3), one_mul, sub3NodeBits, TreeSchedule.nodeHashSeedBits,
    ite_eq_right (by decide : (3 : ℕ) ≠ 0), FeistelPerm.idCompressorSeedBits_eq, trinomialDeg] at h1
  have h2 : 0 < 3 ^ trinomialStep (P.idCompRightUniv 3) (P.idBits 3) := Nat.pow_pos (by decide)
  omega

/-- Layout bit-offset schedule passed to `mkCanonicalLevelDesc`. -/
structure LayoutOffsets where
  /-- Level seed-array base bit offset. -/
  seedBaseOff : ℕ → ℕ
  /-- Level waiting-list base bit offset. -/
  waitBaseOff : ℕ → ℕ
  /-- Level metadata base bit offset. -/
  metaBaseOff : ℕ → ℕ
  /-- Cumulative payload quotient bit width. -/
  cumPayloadQuotBits : ℕ → ℕ
  /-- Cumulative payload slot count. -/
  cumPayloadSlots : ℕ → ℕ
  /-- Leaf `sub3` summary bit width. -/
  leafSubBits : ℕ

/-- Canonical `SharedEvalScalars` for schedule `P`. -/
@[expose] def mkCanonicalScalars (P : TreeSchedule)
    (w streamBase clmulBase scratchBase n_clmul : ℕ) : SharedEvalScalars :=
  let anyDt := ((Finset.range P.depth).filter fun ℓ => P.usesDoubleTabRouter ℓ).Nonempty
  { w := w
    streamBase := streamBase
    clmulBase := clmulBase
    scratchBase := scratchBase
    bTri := clmulChunkBits n_clmul
    dtChars := if anyDt then FeistelPerm.childRouterChars P.epsInv else 0
    dtRep := if anyDt then FeistelPerm.childRouterRep P.epsInv P.alphaInv else 0 }

/-- Canonical `LevelDesc` for level `ℓ` (`0 ≤ ℓ ≤ depth`) of schedule `P`. -/
@[expose] def mkCanonicalLevelDesc (P : TreeSchedule) (lo : LayoutOffsets)
    (n_clmul ℓ : ℕ) : LevelDesc :=
  let c := FeistelPerm.childRouterChars P.epsInv
  let useDt := decide (ℓ < P.depth ∧ P.usesDoubleTabRouter ℓ)
  let tRt := trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)
  let tId := trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)
  { cumBranchBits := P.cumBranchBits ℓ
    branchBits := if ℓ < P.depth then P.branchBits ℓ else 0
    nLow := P.nLow ℓ
    nHigh := P.nHigh ℓ
    idBits := if 1 ≤ ℓ then P.idBits ℓ else 0
    remBits := if 1 ≤ ℓ ∧ ℓ < P.depth then P.remBits ℓ else 0
    cumRemFrom3 := if 3 ≤ ℓ then cumRemFrom P 3 ℓ else 0
    quotBits := if 1 ≤ ℓ then Nat.clog 2 (P.quotUniv ℓ) else 0
    nodeHashSeedBits := P.nodeHashSeedBits ℓ
    idSeedBits :=
      if 1 ≤ ℓ then FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) else 0
    usesDoubleTab := if useDt then 1 else 0
    dtCharBits := if useDt then FeistelPerm.childRouterCharBits c (P.routerRightUniv ℓ) else 0
    triRouterCeff := if ℓ < P.depth then effChunkBits n_clmul tRt else 0
    triRouterHalfLimbs := if ℓ < P.depth then effHalfLimbs n_clmul tRt else 0
    triRouterKdeg :=
      if ℓ < P.depth then 2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ) else 0
    triIdCeff := if 1 ≤ ℓ then effChunkBits n_clmul tId else 0
    triIdHalfLimbs := if 1 ≤ ℓ then effHalfLimbs n_clmul tId else 0
    seedBaseOff := lo.seedBaseOff ℓ
    waitBaseOff := lo.waitBaseOff ℓ
    tableCap := if 1 ≤ ℓ then P.tableCap ℓ else 0
    metaBaseOff := lo.metaBaseOff ℓ
    cumPayloadQuotBits := lo.cumPayloadQuotBits ℓ
    cumPayloadSlots := lo.cumPayloadSlots ℓ
    sub3RelOff := if 3 ≤ ℓ then sub3RelOff P lo.leafSubBits ℓ else 0 }

/-- Representation invariant asserting that `[descBaseOff, descBaseOff + (depth + 1) * (24 * fb))`
stores `mkCanonicalLevelDesc P lo n_clmul ℓ` for every `0 ≤ ℓ ≤ depth`. -/
@[expose] def LevelDescTableRep (P : TreeSchedule) (lo : LayoutOffsets)
    (streamBase descBaseOff fb w n_clmul : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ ℓ ≤ P.depth,
    readLevelDescPure ⟨streamBase, descBaseOff, fb, w, ℓ⟩ mem =
      mkCanonicalLevelDesc P lo n_clmul ℓ

/-- Bitstream slice congruence for `LevelDescTableRep`. -/
theorem LevelDescTableRep.congr {P : TreeSchedule} {lo : LayoutOffsets}
    {streamBase descBaseOff fb w n_clmul : ℕ} {mem mem' : ℕ → ℕ}
    (h : LevelDescTableRep P lo streamBase descBaseOff fb w n_clmul mem)
    (heq : ∀ off, descBaseOff ≤ off → off + fb ≤ descBaseOff + (P.depth + 1) * (24 * fb) →
      readBitsAt streamBase off fb w mem' = readBitsAt streamBase off fb w mem) :
    LevelDescTableRep P lo streamBase descBaseOff fb w n_clmul mem' := fun ℓ hℓ =>
  readLevelDescPure_eq_of_enc fun k => by
    have := k.isLt
    rw [← h ℓ hℓ, encLevelDesc_readLevelDescPure]
    dsimp only
    exact heq _ (by omega) (by stride_omega)

/-- Every `LevelDescTableRep` table has positive descriptor field bit width (`0 < fb`). -/
theorem LevelDescTableRep.fieldBits_pos {P : TreeSchedule} {lo : LayoutOffsets}
    {streamBase descBaseOff fb w n_clmul : ℕ} {mem : ℕ → ℕ}
    (h : LevelDescTableRep P lo streamBase descBaseOff fb w n_clmul mem) : 0 < fb := by
  have hn := congrArg LevelDesc.nHigh (h 0 (Nat.zero_le P.depth))
  dsimp only [readLevelDescPure, mkCanonicalLevelDesc, TreeSchedule.nHigh] at hn
  rw [ite_eq_left rfl] at hn
  exact Nat.pos_of_ne_zero fun h0 =>
    absurd (h0 ▸ P.two_le_cap.trans_lt (hn ▸ readBitsAt_lt _ _ _ _ _)) (by decide)

/-- `buildStepCoordGenProg` on canonical `(sc, dm, dsucc)` satisfies `BuildStepCoordPre` and agrees
identically with `mkStepCoordParams`. -/
theorem buildStepCoord_canonical_eq (P : TreeSchedule) (lo : LayoutOffsets)
    {w streamBase clmulBase scratchBase n_clmul m pBase pStride cBase cStride : ℕ}
    {s : Memory.State} (hw : 1 < w) (h1 : 1 ≤ m) (hm : m < P.depth)
    (hdt_fit : P.usesDoubleTabRouter m →
      Fits w (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
        FeistelPerm.childRouterChars P.epsInv)) :
    let sc := mkCanonicalScalars P w streamBase clmulBase scratchBase n_clmul
    let dm := mkCanonicalLevelDesc P lo n_clmul m
    let dsucc := mkCanonicalLevelDesc P lo n_clmul (m + 1)
    let arg : BuildStepCoordArgs :=
      ⟨sc, dm.toStepParent, dsucc.toStepChild, pBase, pStride, cBase, cStride⟩
    BuildStepCoordPre w arg s ∧
    (Memory.spec 0).clientResult s (buildStepCoordGenProg arg) =
      mkStepCoordParams P m w streamBase pBase pStride cBase cStride
        clmulBase scratchBase n_clmul := by
  intro sc dm dsucc arg
  rw [clientResult_buildStepCoordGenProg]
  unfold BuildStepCoordPre mkStepCoordParams mkRouterTemplate mkRouterEvalParams mkIdTriParams
  dsimp only [arg, sc, dm, dsucc, mkCanonicalScalars, mkCanonicalLevelDesc,
    LevelDesc.toStepParent, LevelDesc.toStepChild]
  by_cases hdt : P.usesDoubleTabRouter m
  · have hany : ((Finset.range P.depth).filter fun ℓ => P.usesDoubleTabRouter ℓ).Nonempty :=
      ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hdt⟩⟩
    have hc_pos : 0 < FeistelPerm.childRouterChars P.epsInv := by
      rw [FeistelPerm.childRouterChars_eq]
      omega
    refine ⟨⟨hw, fun _ => ?_⟩, ?_⟩
    · simp only [hany, ↓reduceIte]
      exact ⟨(hdt_fit hdt).of_le (Nat.le_mul_of_pos_right _ hc_pos), hdt_fit hdt⟩
    · simp only [hm, h1, show 1 ≤ m + 1 by omega, and_self, hany, hdt, ↓reduceIte, decide_true]
  · simp only [hm, h1, show 1 ≤ m + 1 by omega, and_self, hdt, and_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, zero_ne_one, false_implies, hw]

/-! ### Non-vacuity witness -/

private def sampleDesc : LevelDesc :=
  ⟨1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 0, 11, 12, 13, 14, 15, 16, 17, 4, 18, 19, 20, 21⟩

private def sampleSched : TreeSchedule :=
  { univ := 16, valBound := 2, cap := 16, depth := 3, branchBits := fun _ => 1,
    nFloor := fun | 0 => 16 | 1 => 8 | 2 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | 2 => 3 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl,
    inner_cap_le := fun ℓ _ _ => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun ℓ hℓ => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    delta_lt_nFloor := fun ℓ hℓ _ => by rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide,
    nFloor_step_le := fun ℓ hℓ => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    idBits_step_le := fun ℓ h1 hℓ => by rcases ℓ with _ | _ | _ | _ <;> first | omega | decide,
    nHigh_le_two_pow_idBits := fun ℓ h1 hℓ => by
      rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | decide }

private example :
    0 < sub3TotalBits sampleSched 8 ∧
    LevelDescAccessPre 64 ⟨0, 0, 16, 64, 0⟩ ⟨fun _ => 0, 32⟩ ∧
    BuildStepCoordPre 64
      ⟨⟨64, 0, 0, 0, 1, 0, 0⟩, sampleDesc.toStepParent, sampleDesc.toStepChild, 0, 0, 0, 0⟩
      ⟨fun _ => 0, 32⟩ ∧
    (∃ (t : Memory.State),
      readLevelDescPure ⟨0, 0, 16, 64, 0⟩ t.mem = sampleDesc ∧
      t.frontier = 32 ∧ Memory.WellFormed 64 t) := by
  have hwf0 : Memory.WellFormed 64 ⟨fun _ => 0, 32⟩ := ⟨by decide, fun _ => Nat.two_pow_pos 64⟩
  have hlt : sampleDesc.FieldsLt 16 := by
    dsimp only [LevelDesc.FieldsLt, sampleDesc]
    decide
  obtain ⟨hfr, hwf1, hrd, _⟩ := (writeLevelDesc_framedTriple (w := 64) (totalBits := 384)
    (loc := ⟨0, 0, 16, 64, 0⟩) (desc := sampleDesc) rfl (by decide) (by decide) hlt (by decide)
    hwf0 (by decide)).post
  exact ⟨sub3TotalBits_pos sampleSched 8 le_rfl,
    ⟨384, rfl, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, fun h => absurd h (by decide)⟩, _, hrd, hfr, hwf1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
end
