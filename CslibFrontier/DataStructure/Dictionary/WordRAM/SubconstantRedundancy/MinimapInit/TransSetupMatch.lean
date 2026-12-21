/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables.Env
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.Foundations.Data.Finset.OrderGlue
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Shared `Minimap` Transition Setup, Ranking, and Round Matching on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, §3.4, Lemma 3.7](https://arxiv.org/html/2310.20536v1#S3.SS4)), compiling and
verifying Word-RAM transition primitives over `MinimapBaseSubEnv`:
zeroing scratch round buffers (`transClearBufProg`, used by the subsequent row-emission builder
before building the relocation target buffer `buildTargetLoopProg`), reading post-replacement subset
elements (`readTransElemProg`), setting and ranking the replacement subset
`S' = (S \ {xOld}) ∪ {xNew}` into active-bitmask position and rank indices (`setupSPrimeActProg`),
and running single-round post-replacement ball matching into `buf` (`transMatchLoopProg`). Remaining
transition/relocation stages (`MinimapInit.TransEmit` and full dynamic dictionary integration) and
[LiLiangYuZhou2024] Lemma 3.7 remain open under `#5349`. The `WordEncoding` structures and Word-RAM
realizations here are original intermediate formalization infrastructure.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TransReplaceArgs`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TransMatchArgs`: register-encoded
  replacement and round-matching parameter structures.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transClearBufProg`,
  `TransClearBufPre`: `forRangeProg`-based scratch buffer zeroing program and precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.readTransElemProg`,
  `ReadTransElemPre`: post-replacement subset element lookup program and precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.setupSPrimeActProg`,
  `SetupSPrimeActPre`, `sPrimeElemEquiv`: active-bitmask setup/ranking program for
  `S' = (S \ {xOld}) ∪ {xNew}`, precondition, and bijection (`Equiv`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.transMatchStepProg`,
  `TransMatchStepPre`, `transMatchLoopProg`: single-round post-replacement matching step,
  precondition, and loop.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_transClearBuf`,
  `transClearBufProg_ft`: `Realizes .exact` and `Memory.FramedTriple` for zeroing `buf`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_readTransElem`,
  `readTransElemProg_ft`, `clientState_readTransElem`, `clientResult_readTransElem_lt`:
  realization, framed triple, state-preservation, and universe bound for `readTransElemProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_setupSPrimeAct`,
  `setupSPrimeActProg_ft`: realization and framed triple for active setup and ranking of `S'`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.realizes_transMatchLoop`,
  `transMatchLoopProg_ft`, `frontier_transMatchStep`, `memoryCost_transMatchStep_pos`,
  `clientResult_transMatchStep`: realization, framed triple, frontier/cost/return specs for
  `transMatchLoopProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.Tactic
open Finset

/-! ### 1. Argument structures, act/buffer clearing, and transition element lookup -/

/-- Replacement arguments `(subIdx, rOld, xNew)` identifying subset index `subIdx`, evicted slot
rank `rOld`, and incoming ball identifier `xNew`. -/
structure TransReplaceArgs where
  /-- Active subset table index `subIdx < chooseUn`. -/
  subIdx : ℕ
  /-- Replaced slot rank `rOld < nLeaf` within subset `subIdx`. -/
  rOld : ℕ
  /-- Incoming replacement ball identifier `xNew < uLeaf`. -/
  xNew : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `TransReplaceArgs`. -/
word_enc_structure encTransReplaceArgs : TransReplaceArgs where
  subIdx : wordWords, rOld : wordWords, xNew : wordWords

instance : WordEncoding TransReplaceArgs := ⟨3, encTransReplaceArgs⟩

/-- Round-matching arguments bundling replacement parameters `replace` and scheme round index
`roundIdx`. -/
structure TransMatchArgs where
  /-- Post-replacement parameters `(subIdx, rOld, xNew)`. -/
  replace : TransReplaceArgs
  /-- Current dynamic-matching round index `roundIdx < uLeaf`. -/
  roundIdx : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `TransMatchArgs`. -/
word_enc_structure encTransMatchArgs : TransMatchArgs where
  replace : encTransReplaceArgs, roundIdx : wordWords

instance : WordEncoding TransMatchArgs := ⟨4, encTransMatchArgs⟩

private theorem encBase_mm (e : MinimapBaseSubEnv) (k : Fin 9) :
    WordEncoding.encode e (Fin.castAdd 12 k) = encMinimapEnv e.mm k :=
  (encMinimapBaseSubEnv_scan e _).trans ((encMinimapScanEnv_elem e.scan _).trans
    ((encMinimapElemEnv_base e.scan.elem _).trans ((encMinimapInitEnv_ctx e.scan.elem.base _).trans
      (encMinimapTablesCtx_env e.scan.elem.base.ctx k))))

private theorem encBase_rep (e : MinimapBaseSubEnv) (k : Fin 5) :
    WordEncoding.encode e (Fin.castAdd 7 (Fin.natAdd 9 k)) = encMinimapReplaceLayout e.rep k :=
  (encMinimapBaseSubEnv_scan e _).trans ((encMinimapScanEnv_elem e.scan _).trans
    ((encMinimapElemEnv_base e.scan.elem _).trans ((encMinimapInitEnv_ctx e.scan.elem.base _).trans
      (encMinimapTablesCtx_layout e.scan.elem.base.ctx k))))

private abbrev mmW (k : Fin 9) {f : MinimapEnv → ℕ} (h : ∀ e, encMinimapEnv e k = f e) :
    Wire (fun e : MinimapBaseSubEnv => f e.mm) :=
  ⟨fun _ => Fin.castAdd 12 k, fun e _ => ((encBase_mm e k).trans (h e.mm)).symm⟩

private abbrev repW (k : Fin 5) {f : MinimapReplaceLayout → ℕ}
    (h : ∀ e, encMinimapReplaceLayout e k = wordWords (f e) 0) :
    Wire (fun e : MinimapBaseSubEnv => f e.rep) :=
  ⟨fun _ => Fin.castAdd 7 (Fin.natAdd 9 k), fun e _ => ((encBase_rep e k).trans (h e.rep)).symm⟩

private abbrev wW : Wire (fun e : MinimapBaseSubEnv => e.mm.w) := mmW 0 encMinimapEnv_coord_0
private abbrev wB : Wire (fun e : MinimapBaseSubEnv => e.mm.streamBase) :=
  mmW 1 encMinimapEnv_coord_1
private abbrev wU : Wire (fun e : MinimapBaseSubEnv => e.mm.uLeaf) := mmW 2 encMinimapEnv_coord_2
private abbrev wN : Wire (fun e : MinimapBaseSubEnv => e.mm.nLeaf) := mmW 3 encMinimapEnv_coord_3
private abbrev wSubBits : Wire (fun e : MinimapBaseSubEnv => e.rep.subBits) :=
  repW 0 encMinimapReplaceLayout_coord_0
private abbrev wSlot : Wire (fun e : MinimapBaseSubEnv => e.rep.slotBits) :=
  repW 1 encMinimapReplaceLayout_coord_1
private abbrev wIdB : Wire (fun e : MinimapBaseSubEnv => e.idBits) :=
  ⟨_, fun e _ => ((encMinimapBaseSubEnv_scan e _).trans
    ((encMinimapScanEnv_elem e.scan _).trans (encMinimapElemEnv_idBits e.scan.elem 0))).symm⟩
private abbrev wElemOff : Wire (fun e : MinimapBaseSubEnv => e.elemOff) :=
  ⟨_, fun e _ => ((encMinimapBaseSubEnv_scan e _).trans
    ((encMinimapScanEnv_elem e.scan _).trans (encMinimapElemEnv_elemOff e.scan.elem 0))).symm⟩
private abbrev wChooseOff : Wire (fun e : MinimapBaseSubEnv => e.scan.elem.base.chooseOff) :=
  ⟨_, fun e _ => ((encMinimapBaseSubEnv_scan e _).trans
    ((encMinimapScanEnv_elem e.scan _).trans ((encMinimapElemEnv_base e.scan.elem _).trans
      (encMinimapInitEnv_chooseOff e.scan.elem.base 0)))).symm⟩
private abbrev wSchemeOff : Wire (fun e : MinimapBaseSubEnv => e.schemeOff) :=
  ⟨_, fun e _ => ((encMinimapBaseSubEnv_scan e _).trans
    (encMinimapScanEnv_schemeOff e.scan 0)).symm⟩
private abbrev wActOff : Wire (fun e : MinimapBaseSubEnv => e.actOff) :=
  ⟨_, fun e _ => ((encMinimapBaseSubEnv_scan e _).trans (encMinimapScanEnv_actOff e.scan 0)).symm⟩
private abbrev wBufOff : Wire (fun e : MinimapBaseSubEnv => e.bufOff) :=
  ⟨_, fun e _ => (encMinimapBaseSubEnv_bufOff e 0).symm⟩
private abbrev wBaseScan : Wire MinimapBaseSubEnv.scan :=
  ⟨_, fun e i => (encMinimapBaseSubEnv_scan e i).symm⟩
private abbrev wReplace : Wire TransMatchArgs.replace :=
  ⟨_, fun e i => (encTransMatchArgs_replace e i).symm⟩
private abbrev wRnd : Wire TransMatchArgs.roundIdx :=
  ⟨_, fun e _ => (encTransMatchArgs_coord_3 e).symm⟩

private def wBit {ε : Type} [WordEncoding ε] {base pos width wb : ε → ℕ}
    (wB : Wire base) (wP : Wire pos) (wK : Wire width) (wW : Wire wb) :
    Wire (fun e => BitAccess.mk (base e) (pos e) (width e) (wb e)) where
  ix | ⟨0, _⟩ => wB.ix 0 | ⟨1, _⟩ => wP.ix 0 | ⟨2, _⟩ => wK.ix 0 | ⟨3, _⟩ => wW.ix 0
  encode_eq e | ⟨0, _⟩ => wB.encode_eq e 0 | ⟨1, _⟩ => wP.encode_eq e 0
              | ⟨2, _⟩ => wK.encode_eq e 0 | ⟨3, _⟩ => wW.encode_eq e 0

private theorem ite_of {P Q R : Prop} [Decidable P] (ht : P → Q) (hf : ¬P → R) :
    if P then Q else R :=
  if h : P then (ite_eq_left h).symm ▸ ht h else (ite_eq_right h).symm ▸ hf h

private theorem bindRO {ε β α : Type} [WordEncoding ε] [WordEncoding β] [WordEncoding α]
    {p : ε → Memory.Prog β} {sp : ℕ → ε → Memory.State → Prop}
    (hp : Realizes .exact p WordEncoding.encode WordEncoding.encode sp (fun _ _ => 0))
    {q : ε × β → Memory.Prog α} {sq : ℕ → ε × β → Memory.State → Prop}
    (hq : Realizes .exact q WordEncoding.encode WordEncoding.encode sq (fun _ _ => 0))
    {res : ε → Memory.State → β}
    (hres : ∀ e s, (Memory.spec 0).clientResult s (p e) = res e s)
    (hst : ∀ e s, (Memory.spec 0).clientState s (p e) = s) :
    Realizes .exact (fun e => p e >>= fun x => q (e, x)) WordEncoding.encode WordEncoding.encode
      (fun w e s => sp w e s ∧ sq w (e, res e s) s) (fun _ _ => 0) :=
  hp.bind₀_of_run hq res (fun _ s => s) hres hst

private theorem bindRd {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {a : ε → BitAccess} {sp : ℕ → ε → Memory.State → Prop}
    (hp : Realizes .exact (fun e => readBitsAtGenProg (a e)) WordEncoding.encode
      WordEncoding.encode sp (fun _ _ => 0))
    {q : ε × ℕ → Memory.Prog α} {sq : ℕ → ε × ℕ → Memory.State → Prop}
    (hq : Realizes .exact q WordEncoding.encode WordEncoding.encode sq (fun _ _ => 0)) :
    Realizes .exact (fun e => readBitsAtGenProg (a e) >>= fun x => q (e, x))
      WordEncoding.encode WordEncoding.encode
      (fun w e s => sp w e s ∧ sq w (e, readBitsAt (a e).base (a e).bitPos (a e).width
        (a e).wordBits s.mem) s) (fun _ _ => 0) :=
  bindRO hp hq (fun _ _ => clientResult_readBitsAtGenProg ..)
    (fun _ _ => clientState_readBitsAtGenProg ..)

private theorem seqUnit {ε α : Type} [WordEncoding ε] [WordEncoding α]
    {p : ε → Memory.Prog Unit} {q : ε → Memory.Prog α}
    {sp sq : ℕ → ε → Memory.State → Prop}
    (hp : Realizes .exact p WordEncoding.encode WordEncoding.encode sp (fun _ _ => 0))
    (hq : Realizes .exact q WordEncoding.encode WordEncoding.encode sq (fun _ _ => 0)) :
    Realizes .exact (fun e => p e >>= fun _ => q e) WordEncoding.encode WordEncoding.encode
      (fun w e s => sp w e s ∧ sq w e ((Memory.spec 0).clientState s (p e))) (fun _ _ => 0) :=
  (hp.bind₀ (Wire.fst.realizes hq)).congr fun _ => rfl

private theorem realizes_strided1Write {ε : Type} [WordEncoding ε]
    {base off idx width wb val : ε → ℕ} (wB : Wire base) (wO : Wire off) (wI : Wire idx)
    (wK : Wire width) (wW : Wire wb) (wV : Wire val) :
    Realizes .exact (fun e => writeBitsAtGenProg
      (⟨base e, off e + idx e * width e, width e, wb e⟩, val e))
      WordEncoding.encode WordEncoding.encode
      (fun w e s => Fits w (idx e) ∧ Fits w (width e) ∧ Fits w (off e + idx e * width e) ∧
        BitAccessPre w ⟨base e, off e + idx e * width e, width e, wb e⟩ s) (fun _ _ => 0) :=
  (((Wire.pureMulAdd wI wK wO).bind₀
    (((wBit wB.liftFst Wire.snd wK.liftFst wW.liftFst).prod wV.liftFst).realizes
      realizes_writeBitsAtGen)).congr
    (p' := fun e => writeBitsAtGenProg (⟨base e, off e + idx e * width e, width e, wb e⟩, val e))
    fun _ => congrArg writeBitsAtGenProg
      (Prod.ext (congrArg (BitAccess.mk _ · _ _) (Nat.add_comm _ _)) rfl)).consequence_valid
    fun _ e _ _ _ _ ⟨h1, h2, h3, h4⟩ =>
      ⟨⟨h1, h2, Nat.add_comm (off e) _ ▸ h3⟩, Nat.add_comm (off e) _ ▸ h4⟩

private theorem MinimapBaseSubEnv.Valid.bit1Access_ok {env : MinimapBaseSubEnv} {X off idx : ℕ}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hpos : off + idx < env.endBit) :
    Fits env.mm.w (off + idx) ∧ Fits env.mm.w 1 ∧
    BitAccessPre env.mm.w ⟨env.mm.streamBase, off + idx, 1, env.mm.w⟩ s :=
  ⟨hpos.trans hv.baseEndBit_fits, Nat.one_lt_two_pow (Nat.ne_of_gt hv.w_pos),
    hv.bitAccessPre hv.w_pos hpos⟩

private theorem MinimapBaseSubEnv.Valid.stridedAccess_ok {env : MinimapBaseSubEnv}
    {X off i stride j width : ℕ} {s : Memory.State} (hv : env.Valid X s.frontier)
    (hi : Fits env.mm.w i) (hs : Fits env.mm.w stride) (hw_pos : 0 < width)
    (hkw : width ≤ env.mm.w) (hpos : off + (i * stride + j) * width < env.endBit) :
    (Fits env.mm.w i ∧ Fits env.mm.w stride ∧ Fits env.mm.w (i * stride + j)) ∧
    (Fits env.mm.w (i * stride + j) ∧ Fits env.mm.w width ∧
      Fits env.mm.w ((i * stride + j) * width + off)) ∧
    BitAccessPre env.mm.w
      ⟨env.mm.streamBase, (i * stride + j) * width + off, width, env.mm.w⟩ s :=
  have hlt := hpos.trans hv.baseEndBit_fits
  have hmid := (Nat.le_mul_of_pos_right _ hw_pos).trans_lt ((Nat.le_add_left _ off).trans_lt hlt)
  ⟨⟨hi, hs, hmid⟩, ⟨hmid, hkw.trans_lt Nat.lt_two_pow_self, Nat.add_comm off _ ▸ hlt⟩,
    Nat.add_comm off _ ▸ hv.bitAccessPre hkw hpos⟩

private theorem ft_post {α : Type} {w c : ℕ} {S : Set ℕ} {p : Memory.Prog α}
    {Q : α → Memory.State → Prop} {s : Memory.State} (h : Memory.FramedTriple w s p c S Q) :
    Q ((Memory.spec 0).clientResult s p) ((Memory.spec 0).clientState s p) :=
  (framedTriple_iff_realization.mp h).2.2.2

private theorem base_choose_entry_lt {env : MinimapBaseSubEnv} {X fr u remK : ℕ}
    (hv : env.Valid X fr) (hu : u < env.mm.uLeaf + 1) (hrem : remK < env.mm.nLeaf + 1) :
    env.scan.elem.base.chooseOff + (u * (env.mm.nLeaf + 1) + remK) * env.rep.subBits <
      env.endBit :=
  strided_entry_lt hu hrem hv.toInitValid.subBits_pos
    (((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))).trans env.writeEndBit_le_endBit)

private theorem writeBitsAt_base_region_ft {X lo hi bitPos width val : ℕ}
    {env : MinimapBaseSubEnv} {s : Memory.State} (hv : env.Valid X s.frontier)
    (hwf : Memory.WellFormed env.mm.w s) (hkw : width ≤ env.mm.w) (hlo : lo ≤ bitPos)
    (hhi : bitPos + width ≤ hi) (hpos : bitPos < env.writeEndBit) (hval : val < 2 ^ width) :
    Memory.FramedTriple env.mm.w s
      (writeBitsAtGenProg (⟨env.mm.streamBase, bitPos, width, env.mm.w⟩, val))
      4 env.writeRegion fun _ t =>
      Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      readBitsAt env.mm.streamBase bitPos width env.mm.w t.mem = val ∧
      (∀ bp len, (bp + len ≤ bitPos ∨ bitPos + width ≤ bp) →
        readBitsAt env.mm.streamBase bp len env.mm.w t.mem =
          readBitsAt env.mm.streamBase bp len env.mm.w s.mem) ∧
      (∀ bp len, (bp + len ≤ lo ∨ hi ≤ bp) →
        readBitsAt env.mm.streamBase bp len env.mm.w t.mem =
          readBitsAt env.mm.streamBase bp len env.mm.w s.mem) :=
  (writeBitsAt_base_ft hv hwf hkw hpos).mono le_rfl fun _ _ ⟨_, ht⟩ =>
    have hr := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf hkw hlo hhi
      (val := val)
    ht ▸ ⟨hr.1, rfl, hr.2.2.1 hval, hr.2.2.2.1, hr.2.2.2.2⟩

private theorem zeroSliceLoop_ft {X lo n width : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    {body : MinimapBaseSubEnv × ℕ → Memory.Prog Unit}
    {bodySafe : ℕ → MinimapBaseSubEnv × ℕ → Memory.State → Prop}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hw_pos : 0 < width) (hkw : width ≤ env.mm.w) (hhi : lo + n * width ≤ env.writeEndBit)
    (hbody : ∀ k, body (env, k) =
      writeBitsAtGenProg (⟨env.mm.streamBase, lo + k * width, width, env.mm.w⟩, 0))
    (hsafe : ∀ k < n, ∀ t, t.frontier = s.frontier → bodySafe env.mm.w (env, k) t) :
    forRangeSafe body bodySafe env.mm.w env n s ∧
    Memory.FramedTriple env.mm.w s (forRangeProg body env n) (4 * n) env.writeRegion fun () s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ k < n, readBitsAt env.mm.streamBase (lo + k * width) width env.mm.w s'.mem = 0) ∧
      (∀ off w', (off + w' ≤ lo ∨ lo + n * width ≤ off) →
        readBitsAt env.mm.streamBase off w' env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off w' env.mm.w s.mem) :=
  forRangeProg_framed (c := 4) (S := env.writeRegion)
    (fun k t => Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ j < k, readBitsAt env.mm.streamBase (lo + j * width) width env.mm.w t.mem = 0) ∧
      (∀ o w', (o + w' ≤ lo ∨ lo + n * width ≤ o) →
        readBitsAt env.mm.streamBase o w' env.mm.w t.mem =
          readBitsAt env.mm.streamBase o w' env.mm.w s.mem))
    ⟨hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t ⟨hwft, hfrt, hj, hd⟩ _ =>
      have hs := Nat.add_assoc lo (k * width) width ▸
        Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt hk) lo
      ⟨hsafe k hk t hfrt, hbody k ▸ (writeBitsAt_base_region_ft (hfrt.symm ▸ hv) hwft hkw
        (Nat.le_add_right _ _) hs ((Nat.lt_add_of_pos_right hw_pos).trans_le (hs.trans hhi))
        (Nat.pow_pos two_pos)).mono le_rfl fun _ _ ⟨hwf', hfr', hv', hbp, hreg⟩ =>
        ⟨hwf', hfr'.trans hfrt, fun j hjk => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk)).elim
          (· ▸ hv') fun hlt => (hbp _ _ (.inl (Nat.add_assoc _ _ _ ▸
            Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt hlt) _))).trans (hj j hlt),
          fun o w' d => (hreg o w' d).trans (hd o w' d)⟩⟩) fun _ h _ => h

private def clearActOnlyBodyProg : MinimapBaseSubEnv × ℕ → Memory.Prog Unit
  | (env, u) => writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + u, 1, env.mm.w⟩, 0)

private def ClearActOnlyStepPre (w : ℕ) : MinimapBaseSubEnv × ℕ → Memory.State → Prop
  | (env, u), s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ u < env.mm.uLeaf

private theorem realizes_clearActOnlyBody :
    Realizes .exact clearActOnlyBodyProg WordEncoding.encode WordEncoding.encode
      ClearActOnlyStepPre (fun _ _ => 0) :=
  (((Wire.pureAdd (wActOff.comp Wire.fst) Wire.snd).bind₀ (Wire.bindConst 1
    ((wBit (wB.comp Wire.fst).liftFst.liftFst Wire.fst.projSnd Wire.snd
      (wW.comp Wire.fst).liftFst.liftFst).realizes
      (Wire.appConst Wire.id 0 realizes_writeBitsAtGen)))).congr
    fun ⟨_, _⟩ => rfl).consequence_valid fun _ ⟨env, _⟩ _ _ _ _ ⟨_, hew, hv, hu⟩ =>
      have ⟨h1, h2, h3⟩ := hv.bit1Access_ok (env.act_entry_lt (hu.trans_le (Nat.le_add_right _ _)))
      hew ▸ ⟨h1, h2, fits_zero _, h3⟩

private def clearActOnlyProg (env : MinimapBaseSubEnv) : Memory.Prog Unit :=
  forRangeProg clearActOnlyBodyProg env env.mm.uLeaf

private theorem clearActOnlyLoop_ft {X : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s) :
    forRangeSafe clearActOnlyBodyProg ClearActOnlyStepPre env.mm.w env env.mm.uLeaf s ∧
    Memory.FramedTriple env.mm.w s (clearActOnlyProg env)
      (4 * env.mm.uLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u < env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w s'.mem = 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.mm.uLeaf ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  simpa only [clearActOnlyProg, Nat.mul_one] using zeroSliceLoop_ft hv hwf Nat.one_pos hv.w_pos
    ((Nat.mul_one env.mm.uLeaf).symm ▸
      (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans env.actEndBit_le_writeEnd)
    (fun k => by rw [clearActOnlyBodyProg, Nat.mul_one])
    fun _ hk _ hfr => ⟨X, rfl, hfr.symm ▸ hv, hk⟩

private theorem realizes_clearActOnly :
    Realizes .exact clearActOnlyProg WordEncoding.encode WordEncoding.encode
      (fun w env s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier) (fun _ _ => 0) :=
  ((Wire.id.prod wU).realizes (realizes_forRangeProg realizes_clearActOnlyBody fun ⟨_, _⟩ _ =>
      (memoryCost_writeBitsAtGenProg _ _ _).symm ▸ (by decide : 1 ≤ 4))).consequence_valid
    fun _ _ _ _ hwf _ ⟨_, hew, hv⟩ => hew ▸ (clearActOnlyLoop_ft hv (hew ▸ hwf)).1

private def transClearBufBodyProg : MinimapBaseSubEnv × ℕ → Memory.Prog Unit
  | (env, r) =>
    writeBitsAtGenProg
      (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits, env.rep.slotBits, env.mm.w⟩, 0)

private def TransClearBufBodyPre (w : ℕ) : MinimapBaseSubEnv × ℕ → Memory.State → Prop
  | (env, r), s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ r < env.mm.nLeaf

private theorem realizes_transClearBufBody :
    Realizes .exact transClearBufBodyProg WordEncoding.encode WordEncoding.encode
      TransClearBufBodyPre (fun _ _ => 0) :=
  ((Wire.bindConst 0 (realizes_strided1Write wB.liftFst.liftFst wBufOff.liftFst.liftFst
    Wire.fst.projSnd wSlot.liftFst.liftFst wW.liftFst.liftFst Wire.snd)).congr
    fun ⟨_, _⟩ => rfl).consequence_valid fun _ ⟨env, _⟩ _ _ _ _ ⟨_, hew, hv, hr⟩ =>
    have hpos := (hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit
    hew ▸ ⟨fits_zero _,
      hr.trans (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow),
      hv.slotBits_le_w.trans_lt Nat.lt_two_pow_self, hpos.trans hv.baseEndBit_fits,
      hv.bitAccessPre hv.slotBits_le_w hpos⟩

/-- Word-RAM program zeroing all `nLeaf` entries of scratch matching buffer `buf`
(`forRangeProg`). -/
def transClearBufProg (env : MinimapBaseSubEnv) : Memory.Prog Unit :=
  forRangeProg transClearBufBodyProg env env.mm.nLeaf

/-- Safety precondition for `transClearBufProg` at machine word width `w` (independent of
`Memory.WellFormed`). -/
@[expose] def TransClearBufPre (w : ℕ) (env : MinimapBaseSubEnv) (s : Memory.State) : Prop :=
  ∃ X, env.mm.w = w ∧ env.Valid X s.frontier

/-- Uniform `Realizes .exact` certificate for `transClearBufProg`. -/
theorem realizes_transClearBuf :
    Realizes .exact transClearBufProg WordEncoding.encode WordEncoding.encode
      TransClearBufPre (fun _ _ => 0) :=
  ((Wire.id.prod wN).realizes (realizes_forRangeProg realizes_transClearBufBody fun ⟨_, _⟩ _ =>
      (memoryCost_writeBitsAtGenProg _ _ _).symm ▸ (by decide : 1 ≤ 4))).consequence_valid fun
    | _, env, _, _, hwf, _, ⟨X, rfl, hv⟩ =>
      (zeroSliceLoop_ft hv hwf
        (Nat.lt_of_lt_of_le Nat.zero_lt_two (hv.two_le_slotBits hv.nLeaf_pos))
        hv.slotBits_le_w env.bufEndBit_le_writeEnd (fun _ => rfl)
        fun _ hk _ hfr => ⟨X, rfl, hfr.symm ▸ hv, hk⟩).1

/-- `Memory.FramedTriple` specification for `transClearBufProg`, zeroing `buf[0..nLeaf)` in cost
`4 * nLeaf` within `env.writeRegion`. -/
theorem transClearBufProg_ft {X : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s) :
    Memory.FramedTriple env.mm.w s (transClearBufProg env) (4 * env.mm.nLeaf) env.writeRegion
      fun () s' => Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r < env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
          env.rep.slotBits env.mm.w s'.mem = 0) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) :=
  (zeroSliceLoop_ft (bodySafe := TransClearBufBodyPre) hv hwf
    (Nat.lt_of_lt_of_le Nat.zero_lt_two (hv.two_le_slotBits hv.nLeaf_pos))
    hv.slotBits_le_w env.bufEndBit_le_writeEnd (fun _ => rfl)
    fun _ hk _ hfr => ⟨X, rfl, hfr.symm ▸ hv, hk⟩).2

/-- Word-RAM helper returning position `r` of post-replacement subset `S' = (S \ {xOld}) ∪ {xNew}`
(`xNew` when `r = args.rOld`, otherwise `elemTab[args.subIdx * nLeaf + r]`). -/
def readTransElemProg : (MinimapBaseSubEnv × TransReplaceArgs) × ℕ → Memory.Prog ℕ
  | ((env, args), r) =>
    if r = args.rOld then pure args.xNew
    else readBitsAtGenProg ⟨env.mm.streamBase,
      env.elemOff + (args.subIdx * env.mm.nLeaf + r) * env.idBits, env.idBits, env.mm.w⟩

/-- Safety precondition for `readTransElemProg` at machine word width `w`. -/
@[expose] def ReadTransElemPre (w : ℕ) :
    (MinimapBaseSubEnv × TransReplaceArgs) × ℕ → Memory.State → Prop
  | ((env, args), r), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ args.subIdx < env.chooseUn ∧
      r < env.mm.nLeaf ∧ args.xNew < env.mm.uLeaf

/-- Uniform `Realizes .exact` certificate for `readTransElemProg`. -/
theorem realizes_readTransElem :
    Realizes .exact readTransElemProg WordEncoding.encode WordEncoding.encode
      ReadTransElemPre (fun _ _ => 0) :=
  let wE : Wire (fun x : (MinimapBaseSubEnv × TransReplaceArgs) × ℕ => x.1.1) := Wire.fst.projFst
  let wA : Wire (fun x : (MinimapBaseSubEnv × TransReplaceArgs) × ℕ => x.1.2) := Wire.fst.projSnd
  ((Wire.branchEq Wire.snd
      (Wire.comp ⟨fun _ => 1, fun e _ => (encTransReplaceArgs_coord_1 e).symm⟩ wA)
      (Wire.comp ⟨fun _ => 2, fun e _ => (encTransReplaceArgs_coord_2 e).symm⟩ wA).pureWire
    ((Wire.pureMulAdd
        (Wire.comp ⟨fun _ => 0, fun e _ => (encTransReplaceArgs_coord_0 e).symm⟩ wA)
        (wN.comp wE) Wire.snd).bind₀
      ((Wire.pureMulAdd Wire.snd (wIdB.comp wE).liftFst (wElemOff.comp wE).liftFst).bind₀
        ((wBit (wB.comp wE).liftFst.liftFst Wire.snd (wIdB.comp wE).liftFst.liftFst
          (wW.comp wE).liftFst.liftFst).realizes realizes_readBitsAtGen)))).congr
    fun ⟨⟨_, _⟩, _⟩ => by
      dsimp only [readTransElemProg]
      split_ifs
      · rfl
      · exact congrArg readBitsAtGenProg (congrArg (BitAccess.mk _ · _ _) (Nat.add_comm _ _)))
    |>.consequence_valid fun _ ⟨⟨_, _⟩, _⟩ _ _ _ _ ⟨_, hew, hv, hsub, hr, _⟩ =>
      hew ▸ ite_of (fun _ => trivial) fun _ => hv.stridedAccess_ok (hsub.trans hv.chooseUn_lt_pow_w)
        (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hv.uLeaf_add_nLeaf_lt_pow)
        hv.idBits_pos hv.idBits_le_w (hv.elem_entry_lt hsub hr)

/-- `readTransElemProg` leaves memory state unchanged. -/
theorem clientState_readTransElem (d : (MinimapBaseSubEnv × TransReplaceArgs) × ℕ)
    (s : Memory.State) : (Memory.spec 0).clientState s (readTransElemProg d) = s := by
  rcases d with ⟨⟨_, _⟩, _⟩
  dsimp only [readTransElemProg]
  split_ifs <;> first | rfl | exact clientState_readBitsAtGenProg ..

/-- The element identifier returned by `readTransElemProg` lies strictly below `env.mm.uLeaf`. -/
theorem clientResult_readTransElem_lt {X r : ℕ} {env : MinimapBaseSubEnv} {args : TransReplaceArgs}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hx : args.xNew < env.mm.uLeaf) :
    (Memory.spec 0).clientResult s (readTransElemProg ((env, args), r)) < env.mm.uLeaf := by
  dsimp only [readTransElemProg]
  split_ifs
  · exact hx
  · simpa only [clientResult_readBitsAtGenProg] using hv.uLeaf_eq ▸ readBitsAt_lt _ _ _ _ _

/-- `Memory.FramedTriple` specification for `readTransElemProg`, returning `args.xNew` when
`r = args.rOld` and `(S.orderEmbOfFin _ ⟨r, hr⟩).val` otherwise in cost `2` with footprint `∅`. -/
theorem readTransElemProg_ft {X r : ℕ} {env : MinimapBaseSubEnv} {args : TransReplaceArgs}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hsub : args.subIdx < env.chooseUn)
    (hr : r < env.mm.nLeaf) (helem : ElemTabRep env.scan.elem s.mem) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨args.subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let out := if r = args.rOld then args.xNew else (S.val.orderEmbOfFin S.property ⟨r, hr⟩).val
    Memory.FramedTriple env.mm.w s (readTransElemProg ((env, args), r))
      2 ∅ fun res s' => res = out ∧ s' = s := by
  intro si _ out
  dsimp only [readTransElemProg, out]
  split_ifs
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · exact readBitsAt_base_ft_val hv (hv.elem_entry_lt hsub hr) (helem si ⟨r, hr⟩)

/-! ### 2. Active-subset ranking (`rankActLoopProg`) and replacement setup (`setupSPrimeActProg`) -/

private abbrev RankActState := ℕ × ℕ × ℕ × ℕ
private abbrev RankActState.rankAcc (st : RankActState) : ℕ := st.2.2.1
private abbrev RankActState.rankX (st : RankActState) : ℕ := st.2.2.2

private def rankActStepProg : (MinimapBaseSubEnv × ℕ) × RankActState → Memory.Prog RankActState
  | ((env, xNew), (u, remK, rankAcc, rankX)) => do
    let b ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff + u, 1, env.mm.w⟩
    if b = 1 then do
      let ch ← readBitsAtGenProg ⟨env.mm.streamBase,
        env.scan.elem.base.chooseOff +
          ((env.mm.uLeaf - (u + 1)) * (env.mm.nLeaf + 1) + remK) * env.rep.subBits,
        env.rep.subBits, env.mm.w⟩
      pure (u + 1, remK - 1, rankAcc + ch, if u = xNew then env.mm.nLeaf - remK else rankX)
    else
      pure (u + 1, remK, rankAcc, rankX)

private theorem rankCombination_drop_split {bs : List Bool} {u : ℕ} (hu : u < bs.length) :
    (bs.drop u).count true = (if bs[u] then 1 else 0) + (bs.drop (u + 1)).count true ∧
    Cslib.BitString.rankCombination (bs.drop u) =
      (if bs[u] then (bs.length - (u + 1)).choose ((bs.drop u).count true) else 0) +
        Cslib.BitString.rankCombination (bs.drop (u + 1)) := by
  rw [← List.getElem_cons_drop hu]
  cases bs[u] <;> simp only [Cslib.BitString.rankCombination, List.count_cons, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero, Nat.add_comm 1, List.length_drop,
    beq_iff_eq, and_self]

private def RankActStepPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × RankActState → Memory.State → Prop
  | ((env, _), (u, remK, rankAcc, _)), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ u < env.mm.uLeaf ∧ remK ≤ env.mm.nLeaf ∧
      (readBitsAt env.mm.streamBase (env.actOff + u) 1 w s.mem = 1 →
        1 ≤ remK ∧
        rankAcc + readBitsAt env.mm.streamBase
          (env.scan.elem.base.chooseOff +
            ((env.mm.uLeaf - (u + 1)) * (env.mm.nLeaf + 1) + remK) * env.rep.subBits)
          env.rep.subBits w s.mem < env.chooseUn)

private theorem realizes_rankActStep :
    Realizes .exact rankActStepProg WordEncoding.encode WordEncoding.encode
      RankActStepPre (fun _ _ => 0) := by
  let T := ((MinimapBaseSubEnv × ℕ) × RankActState) × ℕ
  let wE : Wire (fun x : T => x.1.1.1) := Wire.fst.projFst.projFst
  let wIdx : Wire (fun x : T => x.1.2.1) := Wire.fst.projSnd.projFst
  let wRK : Wire (fun x : T => x.1.2.2.1) := Wire.fst.projSnd.projSnd.projFst
  let wRA : Wire (fun x : T => x.1.2.2.2.1) := Wire.fst.projSnd.projSnd.projSnd.projFst
  let wRX : Wire (fun x : T => x.1.2.2.2.2) := Wire.fst.projSnd.projSnd.projSnd.projSnd
  have hReadCh := (Wire.pureSub (wU.comp wE) Wire.snd).bind₀
    ((Wire.addConst (wN.comp wE).liftFst 1).bind₀
      (((Wire.pureMulAdd Wire.fst.projSnd Wire.snd wRK.liftFst.liftFst).bind₀
        ((Wire.pureMulAdd Wire.snd (wSubBits.comp wE).liftFst.liftFst.liftFst
            (wChooseOff.comp wE).liftFst.liftFst.liftFst).bind₀
          ((wBit (wB.comp wE).liftFst.liftFst.liftFst.liftFst Wire.snd
            (wSubBits.comp wE).liftFst.liftFst.liftFst.liftFst
            (wW.comp wE).liftFst.liftFst.liftFst.liftFst).realizes realizes_readBitsAtGen))).congr
        fun _ => congrArg readBitsAtGenProg (congrArg (BitAccess.mk _ · _ _) (Nat.add_comm _ _))))
  let w0 : Wire (fun x : (((T × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1) :=
    Wire.fst.liftFst.liftFst.liftFst
  have hAfterCh := (Wire.pureAdd wRA.liftFst Wire.snd).bind₀
    (Wire.bindConst 1 ((Wire.pureSub wRK.liftFst.liftFst.liftFst Wire.snd).bind₀
      (((Wire.branchEq (wIdx.comp w0) (Wire.fst.projFst.projSnd.comp w0)
          (Wire.pureSub ((wN.comp wE).comp w0) (wRK.comp w0)) (wRX.comp w0).pureWire).congr
        fun _ => (apply_ite pure ..).symm).bind₀
        ((Wire.snd.comp w0).liftFst.prod (Wire.fst.projSnd.prod
          (Wire.fst.liftFst.liftFst.projSnd.prod Wire.snd))).pureWire)))
  exact (((Wire.addConst (Wire.snd.projFst :
      Wire (fun x : (MinimapBaseSubEnv × ℕ) × RankActState => x.2.1)) 1).bind₀
    (bindRd ((Wire.pureAdd (wActOff.comp wE) wIdx).bind₀ (Wire.bindConst 1
        ((wBit (wB.comp wE).liftFst.liftFst Wire.fst.projSnd Wire.snd
          (wW.comp wE).liftFst.liftFst).realizes realizes_readBitsAtGen)))
      (Wire.branchEqConst Wire.snd 1
        (Wire.fst.realizes (bindRd hReadCh hAfterCh))
        (Wire.fst.realizes (Wire.snd.prod (wRK.prod (wRA.prod wRX))).pureWire)))).congr
    fun ⟨⟨_, _⟩, _, _, _, _⟩ => rfl).consequence_valid
    fun
    | _, ⟨⟨env, _⟩, u, remK, _, _⟩, _, _, _, _, ⟨_, rfl, hv, hu, hrk, h1⟩ =>
      have hun := hv.uLeaf_add_nLeaf_lt_pow
      have huf := (Nat.le_add_right _ _).trans_lt hun
      have hnf := (Nat.le_add_left _ _).trans_lt hun
      have hn1 := (Nat.add_le_add_left (Nat.zero_lt_of_lt hu) _).trans_lt (Nat.add_comm _ _ ▸ hun)
      have h1f := Nat.one_lt_two_pow (Nat.ne_of_gt hv.w_pos)
      ⟨(Nat.succ_le_of_lt hu).trans_lt huf, hv.bit1Access_ok
        (env.act_entry_lt (hu.trans_le (Nat.le_add_right _ _))), h1f, ite_of (fun hb =>
          ⟨⟨⟨hu, huf⟩, hn1, hv.stridedAccess_ok ((Nat.sub_le ..).trans_lt huf) hn1
              hv.toInitValid.subBits_pos hv.subBits_le_w (base_choose_entry_lt hv
                (Nat.lt_succ_of_le (Nat.sub_le ..)) (Nat.lt_succ_of_le hrk))⟩,
            (h1 hb).2.trans hv.chooseUn_lt_pow_w, h1f, ⟨(h1 hb).1, hrk.trans_lt hnf⟩,
            ite_of (fun _ => ⟨hrk, hnf⟩) fun _ => trivial, trivial⟩) fun _ => trivial⟩

private def rankActLoopProg :
    ((MinimapBaseSubEnv × ℕ) × RankActState) × ℕ → Memory.Prog RankActState
  | ((en, st₀), fuel) => iterate rankActStepProg en fuel st₀

private theorem realizes_rankActLoop :
    Realizes .exact rankActLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((en, st₀), fuel) s =>
        iterationSafe rankActStepProg RankActStepPre w en fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_rankActStep
    fun ⟨⟨_, _⟩, _, _, _, _⟩ _ => by
      rw [rankActStepProg, memoryCost_bind', memoryCost_readBitsAtGenProg]
      omega

private theorem rankActLoopProg_ft {X : ℕ} {env : MinimapBaseSubEnv}
    {S' : { S : Finset (Fin env.mm.uLeaf) // S.card = env.mm.nLeaf }}
    {xNew : Fin env.mm.uLeaf} {hxNew : xNew ∈ S'.val} {s : Memory.State}
    (hv : env.Valid X s.frontier)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (hact : ∀ i : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + i.val) 1 env.mm.w s.mem =
        if i ∈ S'.val then 1 else 0) :
    iterationSafe rankActStepProg RankActStepPre env.mm.w (env, xNew.val)
      env.mm.uLeaf ⟨0, env.mm.nLeaf, 0, 0⟩ s ∧
    Memory.FramedTriple env.mm.w s
      (rankActLoopProg (((env, xNew.val), ⟨0, env.mm.nLeaf, 0, 0⟩), env.mm.uLeaf))
      (4 * env.mm.uLeaf) ∅ fun res s' =>
      s' = s ∧ res.rankAcc = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf S').val ∧
      res.rankX = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩).val := by
  set bs := List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)
  let e := S'.val.orderIsoOfFin S'.property
  have hlen : bs.length = env.mm.uLeaf := List.length_ofFn
  have hcnt : bs.count true = env.mm.nLeaf :=
    Cslib.BitString.count_true_ofFn_decide_mem S'.property
  have hrb_lt : Cslib.BitString.rankCombination bs < env.chooseUn := by
    simpa only [hlen, hcnt, ← hv.chooseUn_eq] using Cslib.BitString.rankCombination_lt_choose bs
  refine Memory.FramedTriple.iterate (c := 4) (S := ∅)
    (fun k st t => t = s ∧ st.1 = k ∧ st.2.1 = (bs.drop k).count true ∧
      st.2.2.1 + Cslib.BitString.rankCombination (bs.drop k) =
        Cslib.BitString.rankCombination bs ∧
      (xNew.val < k → st.2.2.2 = (e.symm ⟨xNew, hxNew⟩).val))
    ⟨rfl, rfl, hcnt.symm, Nat.zero_add _, fun h => absurd h (Nat.not_lt_zero _)⟩
    (fun _ hk ⟨u, remK, rankAcc, rankX⟩ _ ⟨rfl, rfl, hrk, hra, hrx⟩ _ => by
      dsimp only at hk hrk hra hrx
      have hrem_le : remK ≤ env.mm.nLeaf := hrk ▸ hcnt ▸ (List.drop_sublist u bs).count_le true
      have ⟨hdc, hdrop⟩ := rankCombination_drop_split (bs := bs) (u := u) (hlen ▸ hk)
      have hbsu : bs[u]'(hlen ▸ hk) = decide ((⟨u, hk⟩ : Fin env.mm.uLeaf) ∈ S'.val) :=
        List.getElem_ofFn ..
      have hch_eq := hch.choose_eq (env.mm.uLeaf - (u + 1)) (Nat.sub_le ..) remK hrem_le
      have hact_bd := env.act_entry_lt (hk.trans_le (Nat.le_add_right _ _))
      by_cases huS : (⟨u, hk⟩ : Fin env.mm.uLeaf) ∈ S'.val
      · simp only [hbsu, decide_eq_true huS, ↓reduceIte, hlen, ← hrk] at hdc hdrop
        refine ⟨⟨X, rfl, hv, hk, hrem_le, fun _ => ⟨by omega, hch_eq.symm ▸ by omega⟩⟩,
          readBitsAtGenProg_framedTriple_bind (c₂ := 2) hv.w_pos _ _ 1 hact_bd
            hv.baseFrontier_le ?_⟩
        rw [hact ⟨u, hk⟩, ite_eq_left huS, ite_eq_left rfl]
        refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) hv.w_pos _ _ _
          (base_choose_entry_lt hv (Nat.lt_succ_of_le (Nat.sub_le ..))
            (Nat.lt_succ_of_le hrem_le)) hv.baseFrontier_le ?_
        rw [hch_eq]
        refine Memory.FramedTriple.pure ⟨rfl, rfl, Nat.sub_eq_of_eq_add' hdc,
          (Nat.add_assoc ..).trans (hdrop.symm ▸ hra), fun hxu =>
          (eq_or_lt_of_le (Nat.lt_succ_iff.mp hxu)).elim (fun heq => by
            have hsp := congrArg (List.count true) (List.take_append_drop u bs)
            rw [List.count_append, hcnt, ← hrk, Cslib.BitString.count_true_take_of_iff S'.val bs
              hlen (fun i => by simp only [bs, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
                i.isLt, ↓reduceDIte, Option.getD_some, decide_eq_true_eq]) hk.le] at hsp
            have hcard := Cslib.ForMathlib.Finset.card_filter_lt_orderEmbOfFin S'.val S'.property
              (e.symm ⟨xNew, hxNew⟩)
            simp only [show S'.val.orderEmbOfFin S'.property (e.symm ⟨xNew, hxNew⟩) = xNew from
              congrArg Subtype.val (e.apply_symm_apply _), Fin.lt_def, heq] at hcard
            exact (ite_eq_left heq.symm).trans (Nat.sub_eq_of_eq_add (hcard ▸ hsp.symm)))
          fun hlt => (ite_eq_right hlt.ne').trans (hrx hlt)⟩
      · simp only [hbsu, decide_eq_false huS, Bool.false_eq_true, ↓reduceIte, zero_add] at hdc hdrop
        refine ⟨⟨X, rfl, hv, hk, hrem_le, fun h1 =>
          absurd (((hact ⟨u, hk⟩).trans (ite_eq_right huS)).symm.trans h1) (by decide)⟩,
          readBitsAtGenProg_framedTriple_bind (c₂ := 2) hv.w_pos _ _ 1 hact_bd
            hv.baseFrontier_le ?_⟩
        rw [hact ⟨u, hk⟩, ite_eq_right huS, ite_eq_right (by decide)]
        exact (Memory.FramedTriple.pure ⟨rfl, rfl, hrk.trans hdc, hdrop ▸ hra, fun hxu =>
          hrx (lt_of_le_of_ne (Nat.lt_succ_iff.mp hxu)
            fun heq => huS ((Fin.ext heq : xNew = ⟨u, hk⟩) ▸ hxNew))⟩).mono
          (Nat.zero_le _) fun _ _ h => h)
    fun _ _ ⟨rfl, _, _, hra, hrx⟩ _ =>
      ⟨rfl, (Nat.add_zero _).symm.trans ((List.drop_of_length_le hlen.le ▸ hra).trans
        (Cslib.BitString.val_subsetEquiv S').symm), hrx xNew.isLt⟩

/-- Replacing one element `orderEmbOfFin hS rOld` by an outside element `xNew` preserves `S.card`.
-/
theorem sPrime_card_eq {U' n' : ℕ} {S : Finset (Fin U')} (hS : S.card = n')
    (rOld : Fin n') {xNew : Fin U'}
    (hx : xNew ∉ S.erase (S.orderEmbOfFin hS rOld)) :
    (insert xNew (S.erase (S.orderEmbOfFin hS rOld))).card = n' := by
  rw [card_insert_of_notMem hx, card_erase_of_mem (S.orderEmbOfFin_mem hS rOld), hS]
  exact Nat.sub_add_cancel (Nat.zero_lt_of_lt rOld.isLt)

/-- Parameter-free Word-RAM program populating active-item bitmask `act` for `S' = (S \ {xOld}) ∪
{xNew}` and returning `(rank(S'), rank_{S'}(xNew))`. -/
def setupSPrimeActProg : (MinimapBaseSubEnv × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((env, subIdx), (xOld, xNew)) => do
    clearActOnlyProg env
    setActBinsProg env.scan
    setActBallsProg (env.scan, subIdx)
    writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld, 1, env.mm.w⟩, 0)
    writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew, 1, env.mm.w⟩, 1)
    let rk ← rankActLoopProg (((env, xNew), ⟨0, env.mm.nLeaf, 0, 0⟩), env.mm.uLeaf)
    pure (rk.rankAcc, rk.rankX)

/-- Safety precondition for `setupSPrimeActProg` at machine word width `w`. -/
@[expose] def SetupSPrimeActPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((env, subIdx), (xOld, xNew)), s =>
    ∃ (X rOld : ℕ) (hsub : subIdx < env.chooseUn) (hro : rOld < env.mm.nLeaf)
      (hx : xNew < env.mm.uLeaf) (hv : env.Valid X s.frontier),
      env.mm.w = w ∧ Memory.WellFormed w s ∧
      ElemTabRep env.scan.elem s.mem ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem ∧
      let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xOld = (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩).val ∧
      (⟨xNew, hx⟩ : Fin env.mm.uLeaf) ∉ S.val.erase (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩)

private theorem setupSPrimeAct_act_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem) :
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let xOld := S.val.orderEmbOfFin S.property rOld
    let s1 := (Memory.spec 0).clientState s (clearActOnlyProg env)
    let s2 := (Memory.spec 0).clientState s1 (setActBinsProg env.scan)
    let s3 := (Memory.spec 0).clientState s2 (setActBallsProg (env.scan, subIdx))
    let s4 := (Memory.spec 0).clientState s3
      (writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld.val, 1, env.mm.w⟩, 0))
    let s5 := (Memory.spec 0).clientState s4
      (writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew.val, 1, env.mm.w⟩, 1))
    (SetActBinsPre env.mm.w env.scan s1 ∧ SetActBallsPre env.mm.w (env.scan, subIdx) s2 ∧
      s3.frontier = s.frontier) ∧
    (Memory.WellFormed env.mm.w s5 ∧ s5.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf, readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s5.mem =
        if u ∈ insert xNew (S.val.erase xOld) then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s5.mem = 1) ∧
      (∀ off w', (off + w' ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off w' env.mm.w s5.mem =
          readBitsAt env.mm.streamBase off w' env.mm.w s.mem)) ∧
    (∀ {α : Type} {c : ℕ} {k : Memory.Prog α} {Q : α → Memory.State → Prop},
      Memory.FramedTriple env.mm.w s5 k c env.writeRegion Q →
      Memory.FramedTriple env.mm.w s (do
          clearActOnlyProg env
          setActBinsProg env.scan
          setActBallsProg (env.scan, subIdx)
          writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld.val, 1, env.mm.w⟩, 0)
          writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew.val, 1, env.mm.w⟩, 1)
          k)
        (4 * env.mm.uLeaf + 10 * env.mm.nLeaf + 8 + c) env.writeRegion Q) := by
  intro S xOld s1 s2 s3 s4 s5
  have hscan_reg : env.scan.writeRegion ⊆ env.writeRegion := Set.Ico_subset_Ico_right
    (Nat.add_le_add_left (BitPackedArray.packedWords_mono (le_max_left _ _) le_rfl) _)
  let du {o w'} (d : o + w' ≤ env.actOff ∨ env.scan.actEndBit ≤ o) :=
    d.imp id fun h => (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans h
  have hactW {t} (hfr : t.frontier = s.frontier) (hwft : Memory.WellFormed env.mm.w t)
      (x : Fin env.mm.uLeaf) (v : ℕ) (hv2 : v < 2 ^ 1) :=
    writeBitsAt_base_region_ft (hfr.symm ▸ hv) hwft (width := 1) hv.w_pos (Nat.le_add_right _ _)
      (hi := env.actOff + env.mm.uLeaf) (Nat.add_le_add_left x.isLt _)
      ((Nat.add_lt_add_left (x.isLt.trans_le (Nat.le_add_right _ _)) _).trans_le
        env.actEndBit_le_writeEnd) hv2 (val := v)
  have h1 := (clearActOnlyLoop_ft hv hwf).2
  obtain ⟨hwf1, hfr1, hu1, hd1⟩ := ft_post h1
  have h2 := setActBinsProg_ft (hfr1.symm ▸ hv.toScanValid) hwf1
  obtain ⟨hwf2, hfr2, hb2, hd2⟩ := ft_post h2
  have hd12 o w' d := (hd2 o w' (d.imp (·.trans (Nat.le_add_right _ _)) id)).trans (hd1 o w' (du d))
  have helem2 := preserve_elem_of_disj hv helem fun _ _ h1 h2 =>
    hd12 _ _ (hv.elem_act_disjoint.imp h2.trans (·.trans h1))
  have hu2 u hu := (hd2 (env.actOff + u) 1 (.inl (Nat.add_le_add_left hu _))).trans (hu1 u hu)
  have h3 := setActBallsProg_ft ((hfr2.trans hfr1).symm ▸ hv.toScanValid) hwf2 hsub helem2 hu2
  obtain ⟨hwf3, hfr3, ha3, hd3⟩ := ft_post h3
  have hfr3s := hfr3.trans (hfr2.trans hfr1)
  have h4 := hactW hfr3s hwf3 xOld 0 (by decide)
  obtain ⟨hwf4, hfr4, hv4, hs4, hr4⟩ := ft_post h4
  have h5 := hactW (hfr4.trans hfr3s) hwf4 xNew 1 (by decide)
  obtain ⟨hwf5, hfr5, hv5, hs5, hr5⟩ := ft_post h5
  refine ⟨⟨⟨X, rfl, hfr1.symm ▸ hv.toScanValid, hwf1⟩,
    ⟨X, rfl, (hfr2.trans hfr1).symm ▸ hv.toScanValid, hwf2, hsub, helem2, hu2⟩, hfr3s⟩,
    ⟨hwf5, hfr5.trans (hfr4.trans hfr3s), fun u => by
      by_cases hxn : u = xNew
      · rw [hxn, ite_eq_left (mem_insert_self _ _)]
        exact hv5
      · rw [hs5 _ _ (Nat.lt_or_gt_of_ne fun h => hxn (Fin.ext (Nat.add_left_cancel h)))]
        by_cases hxo : u = xOld
        · exact hxo.symm ▸ hv4.trans (ite_eq_right (t := 1) fun (h : xOld ∈ insert xNew _) =>
            (mem_insert.mp h).elim (hxo ▸ hxn) fun h => (mem_erase.mp h).1 rfl).symm
        · simpa only [S, mem_insert, mem_erase, hxn, hxo, false_or, ne_eq, not_false_eq_true,
            true_and] using (hs4 _ _ (Nat.lt_or_gt_of_ne fun h =>
            hxo (Fin.ext (Nat.add_left_cancel h)))).trans (ha3 u),
    fun b => (hr5 _ _ (.inr (Nat.le_add_right _ _))).trans
      ((hr4 _ _ (.inr (Nat.le_add_right _ _))).trans
        ((hd3 _ _ (.inr (Nat.le_add_right _ _))).trans (hb2 b.val b.isLt))),
    fun o w' d => (hr5 o w' (du d)).trans ((hr4 o w' (du d)).trans
      ((hd3 o w' (du d)).trans (hd12 o w' d)))⟩, fun hk =>
    (Memory.FramedTriple.seq h1 Set.Subset.rfl <| Memory.FramedTriple.seq h2 hscan_reg <|
      Memory.FramedTriple.seq h3 hscan_reg <| Memory.FramedTriple.seq h4 Set.Subset.rfl <|
      Memory.FramedTriple.seq h5 Set.Subset.rfl hk).mono (by
      dsimp only [MinimapBaseSubEnv.mm]
      omega) fun _ _ h => h⟩

/-- `Memory.FramedTriple` specification for `setupSPrimeActProg`, populating `act` for `S'`,
preserving slices outside `act`, and returning `(rank(S'), rank_{S'}(xNew))` within
`8 * uLeaf + 10 * nLeaf + 8` cost and `env.writeRegion`. -/
theorem setupSPrimeActProg_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
    let xOld := S.val.orderEmbOfFin S.property rOld
    let S' : { T : Finset (Fin env.mm.uLeaf) // T.card = env.mm.nLeaf } :=
      ⟨insert xNew (S.val.erase xOld), sPrime_card_eq S.property rOld hxNew⟩
    Memory.FramedTriple env.mm.w s (setupSPrimeActProg ((env, subIdx), (xOld.val, xNew.val)))
      (8 * env.mm.uLeaf + 10 * env.mm.nLeaf + 8) env.writeRegion fun res s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      res.1 = (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf S').val ∧
      res.2 = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, mem_insert_self _ _⟩).val ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ S'.val then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem = 1) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro S xOld S'
  obtain ⟨_, ⟨hwf5, hfr5s, ha5, hb5, hd5⟩, hseq⟩ := setupSPrimeAct_act_ft hv hwf hsub helem
  have hrk := (rankActLoopProg_ft (S' := S') (hxNew := mem_insert_self _ _) (hfr5s.symm ▸ hv)
    (hch.congr fun _ _ h1 h2 => hd5 _ _ (hv.choose_act_disjoint.imp h2.trans (·.trans h1))) ha5).2
  exact (hseq (Memory.FramedTriple.call (c₂ := 0) hrk (Set.empty_subset _)
    fun _ _ ⟨ht, hr1, hr2⟩ _ => ht ▸ Memory.FramedTriple.pure
      ⟨hwf5, hfr5s, hr1, hr2, ha5, hb5, hd5⟩)).mono (by omega) fun _ _ h => h

/-- Uniform `Realizes .exact` certificate for `setupSPrimeActProg`. -/
theorem realizes_setupSPrimeAct :
    Realizes .exact setupSPrimeActProg WordEncoding.encode WordEncoding.encode
      SetupSPrimeActPre (fun _ _ => 0) :=
  let wE : Wire (fun x : (MinimapBaseSubEnv × ℕ) × (ℕ × ℕ) => x.1.1) := Wire.fst.projFst
  let actW {f} (wI : Wire f) (v : ℕ) := (Wire.pureAdd (wActOff.comp wE) wI).bind₀ (Wire.bindConst 1
    ((wBit (wB.comp wE).liftFst.liftFst Wire.fst.projSnd Wire.snd
      (wW.comp wE).liftFst.liftFst).realizes (Wire.appConst Wire.id v realizes_writeBitsAtGen)))
  ((seqUnit (wE.realizes realizes_clearActOnly)
    (seqUnit ((wBaseScan.comp wE).realizes realizes_setActBins)
      (seqUnit (((wBaseScan.comp wE).prod Wire.fst.projSnd).realizes realizes_setActBalls)
        (seqUnit (actW Wire.snd.projFst 0) (seqUnit (actW Wire.snd.projSnd 1)
          (Wire.bindConst 0
            (((((wE.liftFst.prod Wire.fst.projSnd.projSnd).prod (Wire.snd.prod
              ((wN.comp wE).liftFst.prod (Wire.snd.prod Wire.snd)))).prod
              (wU.comp wE).liftFst).realizes realizes_rankActLoop).bind₀
              (Wire.snd.projSnd.projSnd.projFst.prod
                Wire.snd.projSnd.projSnd.projSnd).pureWire))))))).congr
    fun ⟨⟨_, _⟩, _, _⟩ => rfl).consequence_valid fun
    | _, ⟨⟨env, subIdx⟩, _, xNew⟩, _, _, _, _,
      ⟨X, rOld, hsub, hro, hx, hv, rfl, hwf, helem, hch, rfl, hxNew⟩ =>
      have ⟨⟨hb, hba, hfr3⟩, ⟨_, hfr5s, ha5, _, hd5⟩, _⟩ :=
        setupSPrimeAct_act_ft (rOld := ⟨rOld, hro⟩) (xNew := ⟨xNew, hx⟩) hv hwf hsub helem
      have hrk := (rankActLoopProg_ft
        (S' := ⟨insert ⟨xNew, hx⟩ _, sPrime_card_eq _ ⟨rOld, hro⟩ hxNew⟩)
        (hxNew := mem_insert_self _ _) (hfr5s.symm ▸ hv)
        (hch.congr fun _ _ h1 h2 => hd5 _ _
          (hv.choose_act_disjoint.imp h2.trans (·.trans h1))) ha5).1
      have ⟨ho1, ho2, ho3⟩ := (hfr3.symm ▸ hv).bit1Access_ok
        (env.act_entry_lt (((hv.subsetOf hsub).val.orderEmbOfFin _ ⟨rOld, hro⟩).isLt.trans_le
          (Nat.le_add_right _ _)))
      have ⟨hn1, hn2, hn3⟩ := (((congrArg Memory.State.frontier
        (clientState_writeBitsAtGenProg ..)).trans hfr3).symm ▸ hv).bit1Access_ok
        (env.act_entry_lt (hx.trans_le (Nat.le_add_right _ _)))
      ⟨⟨X, rfl, hv⟩, hb, hba, ⟨ho1, ho2, fits_zero _, ho3⟩, ⟨hn1, hn2, hn2, hn3⟩,
        fits_zero _, hrk, trivial⟩

/-- Bijection (`Equiv`) from `Fin n'` onto `S' = (S \ {xOld}) ∪ {xNew}` placing `xNew` at index
`rOld`. -/
noncomputable def sPrimeElemEquiv {U' n' : ℕ}
    (S : { T : Finset (Fin U') // T.card = n' }) (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    Fin n' ≃ ↥(insert xNew (S.val.erase (S.val.orderEmbOfFin S.property rOld))) :=
  let xOld := S.val.orderEmbOfFin S.property rOld
  let S' := insert xNew (S.val.erase xOld)
  let f : Fin n' → ↥S' := fun r =>
    if h : r = rOld then ⟨xNew, mem_insert_self _ _⟩
    else ⟨S.val.orderEmbOfFin S.property r, mem_insert_of_mem (mem_erase.mpr
      ⟨fun heq => h ((S.val.orderEmbOfFin S.property).injective heq),
        S.val.orderEmbOfFin_mem S.property r⟩)⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fun r₁ r₂ heq => by
    have hval : (f r₁).val = (f r₂).val := congrArg Subtype.val heq
    by_cases h1 : r₁ = rOld <;> by_cases h2 : r₂ = rOld
    · exact h1.trans h2.symm
    · exfalso
      simp only [f, h1, ↓reduceDIte, h2] at hval
      exact hxNew (hval ▸ mem_erase.mpr
        ⟨fun h => h2 ((S.val.orderEmbOfFin S.property).injective h),
          S.val.orderEmbOfFin_mem S.property r₂⟩)
    · exfalso
      simp only [f, h1, ↓reduceDIte, h2] at hval
      exact hxNew (hval.symm ▸ mem_erase.mpr
        ⟨fun h => h1 ((S.val.orderEmbOfFin S.property).injective h),
          S.val.orderEmbOfFin_mem S.property r₁⟩)
    · simp only [f, h1, ↓reduceDIte, h2] at hval
      exact (S.val.orderEmbOfFin S.property).injective hval,
    (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact (sPrime_card_eq S.property rOld hxNew).symm)⟩)

/-- Evaluates `(sPrimeElemEquiv S rOld hxNew r).val` as `xNew` at `r = rOld` and
`S.val.orderEmbOfFin S.property r` otherwise. -/
theorem sPrimeElemEquiv_apply_val {U' n' : ℕ}
    (S : { T : Finset (Fin U') // T.card = n' }) (rOld : Fin n') {xNew : Fin U'}
    (hxNew : xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) (r : Fin n') :
    (sPrimeElemEquiv S rOld hxNew r).val =
      if r = rOld then xNew else S.val.orderEmbOfFin S.property r := by
  dsimp only [sPrimeElemEquiv, Equiv.ofBijective_apply]
  split_ifs <;> rfl

/-! ### 3. Post-replacement single-round matching (`transMatchLoopProg`) -/

/-- Word-RAM step matching ball `r` of post-replacement subset `S'` in round `args.roundIdx`,
writing `1 + b` (or `0` if unmatched) into scratch buffer `buf[r]`. -/
def transMatchStepProg : (MinimapBaseSubEnv × TransMatchArgs) × ℕ → Memory.Prog ℕ
  | ((env, args), r) => do
    let a ← readTransElemProg ((env, args.replace), r)
    let actA ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff + a, 1, env.mm.w⟩
    let val ← if actA = 1 then do
        let pa ← readBitsAtGenProg ⟨env.mm.streamBase,
          env.schemeOff + (args.roundIdx * (env.mm.uLeaf + env.mm.nLeaf) + a) *
            (env.idBits + 1),
          env.idBits + 1, env.mm.w⟩
        if pa < env.mm.uLeaf + env.mm.nLeaf then do
          let nextZ ← scanCircleNextProg (env.scan, args.roundIdx, pa)
          pure (if env.mm.uLeaf ≤ nextZ ∧ nextZ < env.mm.uLeaf + env.mm.nLeaf then
            1 + (nextZ - env.mm.uLeaf) else 0)
        else pure 0
      else pure 0
    writeBitsAtGenProg (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits,
      env.rep.slotBits, env.mm.w⟩, val)
    pure (r + 1)

/-- Safety precondition for `transMatchStepProg` at machine word width `w` (independent of
`Memory.WellFormed`). -/
@[expose] def TransMatchStepPre (w : ℕ) :
    (MinimapBaseSubEnv × TransMatchArgs) × ℕ → Memory.State → Prop
  | ((env, args), r), s =>
    ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ args.replace.subIdx < env.chooseUn ∧
      args.replace.xNew < env.mm.uLeaf ∧ args.roundIdx < env.mm.uLeaf ∧ r < env.mm.nLeaf

open StateTransitionSpec in
private theorem realizes_transMatchStep :
    Realizes .exact transMatchStepProg WordEncoding.encode WordEncoding.encode
      TransMatchStepPre (fun _ _ => 0) := by
  let T := (MinimapBaseSubEnv × TransMatchArgs) × ℕ
  let wE : Wire (fun x : T => x.1.1) := Wire.fst.projFst
  let wE3 : Wire (fun x : ((T × ℕ) × ℕ) × ℕ => x.1.1.1.1.1) := wE.liftFst.liftFst.liftFst
  let wR3 : Wire (fun x : ((T × ℕ) × ℕ) × ℕ => x.1.1.1.2) := Wire.fst.liftFst.liftFst.projSnd
  have hReadPa := ((Wire.addConst (wIdB.comp wE.liftFst).liftFst 1).bind₀
    ((Wire.pureMulAdd (wRnd.comp Wire.fst.projSnd.liftFst).liftFst.liftFst Wire.fst.projSnd
        Wire.fst.liftFst.projSnd).bind₀
      ((Wire.pureMulAdd Wire.snd Wire.fst.projSnd (wSchemeOff.comp wE3).liftFst).bind₀
        ((wBit (wB.comp wE3).liftFst.liftFst Wire.snd Wire.fst.liftFst.projSnd
          (wW.comp wE3).liftFst.liftFst).realizes realizes_readBitsAtGen)))).congr
    fun _ => congrArg readBitsAtGenProg (congrArg (BitAccess.mk _ · _ _) (Nat.add_comm _ _))
  have hAct1 := ((Wire.pureAdd (wU.comp wE.liftFst) (wN.comp wE.liftFst)).bind₀
    (bindRd hReadPa (Wire.branchLt Wire.snd Wire.fst.projSnd
      (bindRO (((wBaseScan.comp wE3).prod ((wRnd.comp Wire.fst.projSnd.liftFst.liftFst.liftFst).prod
          Wire.snd)).realizes realizes_scanCircleNext)
        ((Wire.branchLe (wU.comp wE3.liftFst) Wire.snd
          (Wire.branchLt Wire.snd Wire.fst.liftFst.projSnd
            ((Wire.pureSub Wire.snd (wU.comp wE3.liftFst)).bind₀ (Wire.addConst Wire.snd 1))
            (Wire.pureConst 0)) (Wire.pureConst 0)).congr
          (p' := fun x => pure (if x.1.1.1.1.1.1.mm.uLeaf ≤ x.2 ∧ x.2 < x.1.1.2 then
            1 + (x.2 - x.1.1.1.1.1.1.mm.uLeaf) else 0)) fun _ => by
          simp only [apply_ite pure, ite_and, Nat.add_comm 1,
            show ∀ v f, PFunctor.FreeM.bind (pure v) f = (f v : Memory.Prog ℕ) from fun _ _ => rfl])
        (fun _ _ => rfl) (fun _ _ => clientState_scanCircleNextProg))
      (Wire.pureConst 0)))).congr fun _ => pure_bind (m := Memory.Prog) _ _
  have hVal := bindRO (Wire.branchEqConst Wire.snd 1 (Wire.fst.realizes hAct1) (Wire.pureConst 0))
    (seqUnit (realizes_strided1Write (wB.comp wE3) (wBufOff.comp wE3) wR3
      (wSlot.comp wE3) (wW.comp wE3) Wire.snd) (Wire.addConst wR3 1)) (fun _ _ => rfl) fun _ _ => by
    split <;> first | rfl | rw [clientState_bind, clientState_readBitsAtGenProg]
    split <;> first | rfl | exact (clientState_bind ..).trans clientState_scanCircleNextProg
  have hite {α β} (c : Prop) [Decidable c] (a b : Memory.Prog α) (k : α → Memory.Prog β) :
      ((if c then a else b) >>= k) = if c then a >>= k else b >>= k := apply_ite (· >>= k) c a b
  exact ((bindRO (((wE.prod (wReplace.comp Wire.fst.projSnd)).prod Wire.snd).realizes
      realizes_readTransElem)
    (bindRd ((Wire.pureAdd (wActOff.comp wE.liftFst) Wire.snd).bind₀ (Wire.bindConst 1
      ((wBit (wB.comp wE3) Wire.fst.projSnd Wire.snd (wW.comp wE3)).realizes
        realizes_readBitsAtGen))) hVal)
    (fun _ _ => rfl) (fun _ _ => clientState_readTransElem ..)).congr fun ⟨⟨_, _⟩, _⟩ => by
      simp only [transMatchStepProg, hite, bind_assoc]).consequence_valid fun
    | _, ⟨⟨env, args⟩, r⟩, _, _, _, _, ⟨X, rfl, hv, hsub, hx, hrnd, hr⟩ =>
      have ha_un := (clientResult_readTransElem_lt (r := r) hv hx).trans_le (Nat.le_add_right _ _)
      have hun := hv.uLeaf_add_nLeaf_lt_pow
      have hnf := (Nat.le_add_left _ _).trans_lt hun
      have hbuf := (hv.buf_entry_lt hr).trans_le env.writeEndBit_le_endBit
      ⟨⟨X, rfl, hv, hsub, hr, hx⟩, hv.bit1Access_ok (env.act_entry_lt ha_un),
        ⟨Nat.one_lt_two_pow (Nat.ne_of_gt hv.w_pos), ite_of (fun _ =>
          ⟨hun, ⟨hv.idBits_succ_le_w.trans_lt Nat.lt_two_pow_self,
            hv.stridedAccess_ok (hrnd.trans ((Nat.le_add_right _ _).trans_lt hun)) hun
              (Nat.succ_pos _) hv.idBits_succ_le_w (env.scheme_entry_lt hrnd ha_un)⟩,
            ite_of (fun hpa => ⟨⟨X, rfl, hv.toScanValid, hrnd, hpa⟩, ite_of (fun hle => ite_of
              (fun hlt => ⟨⟨hle, hlt.trans hun⟩, (Nat.succ_le_of_lt
                (Nat.sub_lt_left_of_lt_add hle hlt)).trans_lt hnf⟩) fun _ => fits_zero _)
              fun _ => fits_zero _⟩) fun _ => fits_zero _⟩) fun _ => fits_zero _⟩,
        ⟨hr.trans hnf, hv.slotBits_le_w.trans_lt Nat.lt_two_pow_self, hbuf.trans hv.baseEndBit_fits,
          hv.bitAccessPre hv.slotBits_le_w hbuf⟩, (Nat.succ_le_of_lt hr).trans_lt hnf⟩

/-- Bounded loop executing `fuel` steps of `transMatchStepProg` from index `r₀`. -/
@[expose] def transMatchLoopProg :
    ((MinimapBaseSubEnv × TransMatchArgs) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate transMatchStepProg d fuel r₀

/-- `transMatchStepProg` executes at least one memory step. -/
theorem memoryCost_transMatchStep_pos (d : MinimapBaseSubEnv × TransMatchArgs)
    (r : ℕ) (s : Memory.State) : 1 ≤ memoryCost (transMatchStepProg (d, r)) s := by
  rcases d with ⟨_, _⟩
  dsimp only [transMatchStepProg, readTransElemProg]
  split_ifs <;>
    simp only [memoryCost_bind', memoryCost_pure, memoryCost_readBitsAtGenProg] <;> omega

/-- Uniform `Realizes .exact` certificate for `transMatchLoopProg`. -/
theorem realizes_transMatchLoop :
    Realizes .exact transMatchLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((d, r₀), fuel) s =>
        iterationSafe transMatchStepProg TransMatchStepPre w d fuel r₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_transMatchStep
    fun _ _ => memoryCost_transMatchStep_pos _ _ _

/-- `transMatchStepProg` preserves the memory frontier. -/
theorem frontier_transMatchStep {d a t} :
    ((Memory.spec 0).clientState t (transMatchStepProg (d, a))).frontier = t.frontier := by
  rcases d with ⟨_, _⟩
  simp only [transMatchStepProg, StateTransitionSpec.clientState_bind, clientState_readTransElem,
    clientState_readBitsAtGenProg]
  split <;> simp only [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
    clientState_writeBitsAtGenProg, StateTransitionSpec.clientState_pure]
  split <;> simp only [StateTransitionSpec.clientState_bind, clientState_scanCircleNextProg,
    clientState_writeBitsAtGenProg, StateTransitionSpec.clientState_pure]

/-- `transMatchStepProg` always returns `k + 1`. -/
theorem clientResult_transMatchStep (d : MinimapBaseSubEnv × TransMatchArgs)
    (k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (transMatchStepProg (d, k)) = k + 1 := by
  rcases d with ⟨_, _⟩
  dsimp only [transMatchStepProg]
  repeat
    (first | rw [StateTransitionSpec.clientResult_bind] |
      rw [StateTransitionSpec.clientResult_pure] | split_ifs)

/-- `Memory.FramedTriple` specification for `transMatchLoopProg`, recording round matches for all
balls of `S'` into `buf[0..nLeaf)` in cost `(4 * (uLeaf + nLeaf) + 16) * nLeaf` within
`env.writeRegion`. -/
theorem transMatchLoopProg_ft {X subIdx roundIdx : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ (i : Fin env.mm.uLeaf), IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld))
    (A : Finset (Fin env.mm.uLeaf)) (B : Finset (Fin env.mm.nLeaf))
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let f := sPrimeElemEquiv S rOld hxNew
    let π := scheme ⟨roundIdx, hrnd⟩
    let args : TransMatchArgs := ⟨⟨subIdx, rOld.val, xNew.val⟩, roundIdx⟩
    iterationSafe transMatchStepProg TransMatchStepPre env.mm.w (env, args) env.mm.nLeaf 0 s ∧
    Memory.FramedTriple env.mm.w s (transMatchLoopProg (((env, args), 0), env.mm.nLeaf))
      ((4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.bufOff + r.val * env.rep.slotBits)
          env.rep.slotBits env.mm.w s'.mem =
          match DynamicMatching.roundMatchOpt π A B (f r).val with
          | none => 0
          | some b => 1 + b.val) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S f π args
  let expVal a := match DynamicMatching.roundMatchOpt π A B a with | none => 0 | some b => 1 + b.val
  let Inv k r (t : Memory.State) := k = r ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
    (∀ j : Fin env.mm.nLeaf, j.val < k → readBitsAt env.mm.streamBase
      (env.bufOff + j.val * env.rep.slotBits) env.rep.slotBits env.mm.w t.mem = expVal (f j).val) ∧
    (∀ o w', (o + w' ≤ env.bufOff ∨ env.bufEndBit ≤ o) →
      readBitsAt env.mm.streamBase o w' env.mm.w t.mem =
        readBitsAt env.mm.streamBase o w' env.mm.w s.mem)
  have hbuf_le {j m} (h : j < m) := Nat.add_assoc env.bufOff (j * env.rep.slotBits) _ ▸
    Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt h) env.bufOff
  refine FramedTriple.iterate (c := 4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) (S := env.writeRegion)
    Inv ⟨rfl, hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk _ t ⟨rfl, hwft, hfrt, hj, hdt⟩ _ => by
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      let a := (f ⟨k, hk⟩).val
      have ha_un : a.val < env.mm.uLeaf + env.mm.nLeaf := a.isLt.trans_le le_self_add
      have hval : expVal a < 2 ^ env.rep.slotBits := by
        rcases hrm : DynamicMatching.roundMatchOpt π A B a with _ | b <;> simp only [expVal, hrm]
        · exact Nat.pow_pos two_pos
        · exact (by omega : 1 + b.val ≤ 2 * env.mm.nLeaf + 1).trans_lt hv.two_nLeaf_lt_slotBits
      have hdisj {lo hi} (hd : DisjointIntervals lo hi env.bufOff env.bufEndBit) o w'
          (h1 : lo ≤ o) (h2 : o + w' ≤ hi) := hdt o w' (hd.imp h2.trans (·.trans h1))
      have hA_t (u : Fin env.mm.uLeaf) := (hdisj hv.act_buf_disjoint (env.actOff + u.val) 1
        le_self_add (Nat.add_le_add_left (u.isLt.trans_le le_self_add) _)).trans (hA u)
      have hB_t (b : Fin env.mm.nLeaf) := (Nat.add_assoc _ _ _ ▸ hdisj hv.act_buf_disjoint
        _ 1 le_self_add (Nat.add_le_add_left (Nat.add_lt_add_left b.isLt _) _)).trans (hB b)
      have hwb := (writeBitsAt_base_region_ft hvt hwft hv.slotBits_le_w le_self_add
        (hi := env.bufEndBit) (hbuf_le hk) (hv.buf_entry_lt hk) hval).call (c₂ := 0)
        (k := fun _ => pure (k + 1)) Set.Subset.rfl (Q := Inv (k + 1)) fun _ _ ⟨w, q, v, b, r⟩ _ =>
        FramedTriple.pure ⟨rfl, w, q.trans hfrt, fun j hjk =>
          (eq_or_lt_of_le (Nat.le_of_lt_succ hjk)).elim (fun e => (Fin.ext e : j = ⟨k, hk⟩) ▸ v)
            fun hlt => (b _ _ (.inl (hbuf_le hlt))).trans (hj j hlt),
          fun o w' d => (r o w' d).trans (hdt o w' d)⟩
      refine ⟨⟨X, rfl, hvt, hsub, xNew.isLt, hrnd, hk⟩,
        (Memory.FramedTriple.call_eq (c₂ := 2 + (2 + (4 * (env.mm.uLeaf + env.mm.nLeaf) + 4)))
          ((readTransElemProg_ft (args := args.replace) hvt hsub hk
            (preserve_elem_of_disj hv helem (hdisj hv.elem_buf_disjoint))).mono le_rfl fun _ _ h =>
            ⟨h.1.trans (by simpa only [apply_ite Fin.val, Fin.ext_iff] using
              (congrArg Fin.val (sPrimeElemEquiv_apply_val S rOld hxNew ⟨k, hk⟩)).symm), h.2⟩)
          (Set.empty_subset _) <| readBitsAtGenProg_framedTriple_bind
            (c₂ := 2 + (4 * (env.mm.uLeaf + env.mm.nLeaf) + 4)) hv.w_pos _ _ 1
            (env.act_entry_lt ha_un) hvt.baseFrontier_le ?_).mono (by omega) fun _ _ h => h⟩
      rw [hA_t a]
      by_cases haA : a ∈ A
      · obtain ⟨hpa_eq, hpa_lt, _, hspec⟩ := scanCircle_at_round hrnd
          (env.preserve_scheme_of_disj hsch (hdisj hv.scheme_buf_disjoint)) hA_t hB_t haA
        rw [ite_eq_left haA, ite_eq_left rfl]
        refine readBitsAtGenProg_framedTriple_bind (c₂ := 4 * (env.mm.uLeaf + env.mm.nLeaf) + 4)
          hv.w_pos _ _ _ (env.scheme_entry_lt hrnd ha_un) hvt.baseFrontier_le ?_
        rw [show readBitsAt _ _ _ _ _ = _ from Fin.val_castAdd .. ▸ hpa_eq, ite_eq_left hpa_lt]
        refine Memory.FramedTriple.call_eq (c₂ := 4)
          (scanCircleNextProg_ft hvt.toScanValid hrnd hpa_lt) (Set.empty_subset _) ?_
        simp only [pure_bind, expVal, π, ← hspec] at hwb ⊢
        split_ifs at hwb ⊢ <;> exact hwb
      · rw [ite_eq_right haA, ite_eq_right (by decide), pure_bind]
        simp only [expVal, DynamicMatching.roundMatchOpt_eq_none_of_not_mem π A B haA] at hwb
        exact hwb.mono (by omega) fun _ _ h => h)
    fun _ _ ⟨_, hwft, hfrt, hj, hdt⟩ _ => ⟨hwft, hfrt, fun r => hj r r.isLt, hdt⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
