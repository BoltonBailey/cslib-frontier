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
import CslibFrontier.Computability.WordRAM.Realization.Structure
import CslibFrontier.Foundations.Data.Finset.OrderGlue
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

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

attribute [local wram_arith] MinimapBaseSubEnv.bufEndBit MinimapBaseSubEnv.writeEndBit
  MinimapBaseSubEnv.endBit MinimapScanEnv.schemeEndBit MinimapScanEnv.actEndBit
  MinimapScanEnv.writeEndBit MinimapScanEnv.endBit MinimapElemEnv.writeEndBit
  MinimapElemEnv.elemEndBit MinimapInitEnv.chooseEndBit MinimapInitEnv.writeEndBit
  mmTablesEndOff mmRelocOff mmTransMetaOff mmLookupEndOff mmSubTabOff DisjointIntervals
  MinimapBaseSubEnv.chooseUn MinimapBaseSubEnv.idBits MinimapBaseSubEnv.elemOff
  MinimapBaseSubEnv.actOff MinimapBaseSubEnv.schemeOff MinimapBaseSubEnv.bufOff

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

private theorem base_choose_entry_lt {env : MinimapBaseSubEnv} {X fr u remK : ℕ}
    (hv : env.Valid X fr) (hu : u < env.mm.uLeaf + 1) (hrem : remK < env.mm.nLeaf + 1) :
    env.scan.elem.base.chooseOff + (u * (env.mm.nLeaf + 1) + remK) * env.rep.subBits <
      env.endBit :=
  strided_entry_lt hu hrem hv.toInitValid.subBits_pos
    (((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans
      (le_max_left _ _)))).trans env.writeEndBit_le_endBit)

private theorem writeSliceSlot_ft {X lo hi k width val : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hw_pos : 0 < width) (hkw : width ≤ env.mm.w) (hle : lo ≤ lo + k * width)
    (hhi : lo + k * width + width ≤ hi) (hwe : hi ≤ env.writeEndBit) (hval : val < 2 ^ width) :
    Memory.FramedTriple env.mm.w s
      (writeBitsAtGenProg (⟨env.mm.streamBase, lo + k * width, width, env.mm.w⟩, val))
      4 env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.mm.streamBase (lo + k * width) width env.mm.w s'.mem = val ∧
      (∀ off w', (off + w' ≤ lo + k * width ∨ lo + (k + 1) * width ≤ off) →
        readBitsAt env.mm.streamBase off w' env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off w' env.mm.w s.mem) ∧
      (∀ off w', (off + w' ≤ lo ∨ hi ≤ off) →
        readBitsAt env.mm.streamBase off w' env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off w' env.mm.w s.mem) := by
  have hst := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf hkw hle hhi
    (val := val)
  have hwr := writeBitsAt_base_ft hv hwf hkw (lt_of_lt_of_le (by omega) hwe)
    (bitPos := lo + k * width) (width := width) (val := val)
  framed_triple [hwr]
  exact ⟨hst.1, rfl, hst.2.2.1 hval, fun off w' d => hst.2.2.2.1 off w' (by
    simp only [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at d ⊢
    exact d), hst.2.2.2.2⟩

private def clearActOnlyBodyProg : MinimapBaseSubEnv × ℕ → Memory.Prog Unit
  | (env, u) => writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + u, 1, env.mm.w⟩, 0)

private def ClearActOnlyStepPre (w : ℕ) : MinimapBaseSubEnv × ℕ → Memory.State → Prop
  | (env, u), s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ u < env.mm.uLeaf

private theorem realizes_clearActOnlyBody :
    Realizes .exact clearActOnlyBodyProg WordEncoding.encode WordEncoding.encode
      ClearActOnlyStepPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, u⟩
    obtain ⟨X, hew, hv, hu⟩ := h
    subst hew
    obtain ⟨hw1, _, _, _, _, _, _, _, _, _, hbf, _, _, hnp, _, _⟩ := hv.roundFacts
    have hfr := hv.frontier_writeEnd
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hv.uLeaf_add_nLeaf_lt_pow
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, by omega, by wram_omega, hfr⟩
      | wram_omega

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
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) :=
  forRangeProg_framed (w := env.mm.w) (s := s) (body := clearActOnlyBodyProg)
    (bodySafe := ClearActOnlyStepPre) (env := env) (n := env.mm.uLeaf) (c := 4)
    (S := env.writeRegion)
    (fun k t => Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ u < k, readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w t.mem = 0) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.actOff + env.mm.uLeaf ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w t.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem))
    ⟨hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t ⟨hwft, hfrt, hu, hd⟩ _ => by
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      have h1w : 1 ≤ env.mm.w := Nat.le_trans (by decide) hv.six_le_w
      have hws := writeSliceSlot_ft hvt hwft Nat.one_pos h1w
        (lo := env.actOff) (hi := env.actOff + env.mm.uLeaf) (k := k) (width := 1) (val := 0)
        (Nat.le_add_right _ _) (by omega)
        ((Nat.add_le_add_left (Nat.le_add_right _ _) env.actOff).trans env.actEndBit_le_writeEnd)
        (Nat.pow_pos two_pos)
      refine ⟨⟨X, rfl, hvt, hk⟩, (Nat.mul_one k ▸ hws).mono le_rfl
        fun _ _ ⟨hwft', hfrt', hval', hslot, hregion⟩ =>
          ⟨hwft', hfrt'.trans hfrt, fun u huk => ?_, fun o w d =>
            (hregion o w d).trans (hd o w d)⟩⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp huk) with heq | hlt
      · simpa only [heq, Nat.mul_one] using hval'
      · rw [hslot _ _ (Or.inl (by omega))]
        exact hu u hlt)
    (fun _ h _ => h)

private theorem realizes_clearActOnly :
    Realizes .exact clearActOnlyProg WordEncoding.encode WordEncoding.encode
      (fun w env s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier) (fun _ _ => 0) := by
  have hloop := realizes_forRangeProg realizes_clearActOnlyBody fun _ _ => by
    prog_cost [clearActOnlyBodyProg, memoryCost_writeBitsAtGenProg]
  have h0 : Realizes .exact clearActOnlyProg WordEncoding.encode WordEncoding.encode
      (fun w env s => (∃ X, env.mm.w = w ∧ env.Valid X s.frontier) ∧ Memory.WellFormed w s)
      (fun _ _ => 0) := by
    unfold clearActOnlyProg
    realize [hloop]
    clear hwords
    obtain ⟨⟨X, hew, hv⟩, hwf⟩ := h
    subst hew
    exact (clearActOnlyLoop_ft hv hwf).1
  exact h0.consequence_valid fun _ _ _ _ hwf _ hpre => ⟨hpre, hwf⟩

private def transClearBufBodyProg : MinimapBaseSubEnv × ℕ → Memory.Prog Unit
  | (env, r) =>
    writeBitsAtGenProg
      (⟨env.mm.streamBase, env.bufOff + r * env.rep.slotBits, env.rep.slotBits, env.mm.w⟩, 0)

private def TransClearBufBodyPre (w : ℕ) : MinimapBaseSubEnv × ℕ → Memory.State → Prop
  | (env, r), s => ∃ X, env.mm.w = w ∧ env.Valid X s.frontier ∧ r < env.mm.nLeaf

private theorem realizes_transClearBufBody :
    Realizes .exact transClearBufBodyProg WordEncoding.encode WordEncoding.encode
      TransClearBufBodyPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨env, r⟩
    obtain ⟨X, hew, hv, hr⟩ := h
    subst hew
    obtain ⟨_, _, _, hnl_w, _, _, _, _, _, hsb, hbf, _, _, _, _, _⟩ := hv.roundFacts
    have hbd := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hr
    have := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    first
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hsb, by wram_omega, hv.frontier_writeEnd⟩
      | wram_omega

/-- Word-RAM program zeroing all `nLeaf` entries of scratch matching buffer `buf`
(`forRangeProg`). -/
def transClearBufProg (env : MinimapBaseSubEnv) : Memory.Prog Unit :=
  forRangeProg transClearBufBodyProg env env.mm.nLeaf

/-- Safety precondition for `transClearBufProg` at machine word width `w` (independent of
`Memory.WellFormed`). -/
@[expose] def TransClearBufPre (w : ℕ) (env : MinimapBaseSubEnv) (s : Memory.State) : Prop :=
  ∃ X, env.mm.w = w ∧ env.Valid X s.frontier

private theorem transClearBufLoop_ft {X : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s) :
    forRangeSafe transClearBufBodyProg TransClearBufBodyPre env.mm.w env env.mm.nLeaf s ∧
    Memory.FramedTriple env.mm.w s (transClearBufProg env) (4 * env.mm.nLeaf) env.writeRegion
      fun () s' => Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ r < env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits)
          env.rep.slotBits env.mm.w s'.mem = 0) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) :=
  forRangeProg_framed (w := env.mm.w) (s := s) (body := transClearBufBodyProg)
    (bodySafe := TransClearBufBodyPre) (env := env) (n := env.mm.nLeaf) (c := 4)
    (S := env.writeRegion)
    (fun k t => Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ i < k, readBitsAt env.mm.streamBase (env.bufOff + i * env.rep.slotBits)
        env.rep.slotBits env.mm.w t.mem = 0) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w t.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem))
    ⟨hwf, rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk t ⟨hwft, hfrt, hi, hd⟩ _ => by
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      have hmul := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hk
      have h2l := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
      have hws := writeSliceSlot_ft hvt hwft (Nat.lt_of_lt_of_le Nat.zero_lt_two h2l)
        hv.slotBits_le_w (lo := env.bufOff) (hi := env.bufEndBit) (k := k)
        (width := env.rep.slotBits) (val := 0) (Nat.le_add_right _ _) (by
          dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.bufEndBit]
            at hmul ⊢
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left hmul _)
        env.bufEndBit_le_writeEnd (Nat.pow_pos two_pos)
      refine ⟨⟨X, rfl, hvt, hk⟩, hws.mono le_rfl
        fun _ _ ⟨hwft', hfrt', hval', hslot, hregion⟩ =>
          ⟨hwft', hfrt'.trans hfrt, fun i hik => ?_, fun o w d =>
            (hregion o w d).trans (hd o w d)⟩⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hik) with heq | hlt
      · subst heq
        exact hval'
      · have hdis := StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hlt
        rw [hslot _ _ (by
          dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hdis ⊢
          rw [Nat.add_assoc]
          exact Or.inl (Nat.add_le_add_left hdis _))]
        exact hi i hlt)
    (fun _ h _ => h)

/-- Uniform `Realizes .exact` certificate for `transClearBufProg`. -/
theorem realizes_transClearBuf :
    Realizes .exact transClearBufProg WordEncoding.encode WordEncoding.encode
      TransClearBufPre (fun _ _ => 0) := by
  have hloop := realizes_forRangeProg realizes_transClearBufBody fun _ _ => by
    prog_cost [transClearBufBodyProg, memoryCost_writeBitsAtGenProg]
  have h0 : Realizes .exact transClearBufProg WordEncoding.encode WordEncoding.encode
      (fun w env s => TransClearBufPre w env s ∧ Memory.WellFormed w s) (fun _ _ => 0) := by
    unfold transClearBufProg
    realize [hloop]
    clear hwords
    obtain ⟨⟨X, hew, hv⟩, hwf⟩ := h
    subst hew
    exact (transClearBufLoop_ft hv hwf).1
  exact h0.consequence_valid fun _ _ _ _ hwf _ hpre => ⟨hpre, hwf⟩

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
  (transClearBufLoop_ft hv hwf).2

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
      ReadTransElemPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, args⟩, r⟩
    obtain ⟨X, hew, hv, hsub, hr, hx⟩ := h
    subst hew
    have hel_end := hv.elem_entry_lt hsub hr
    have hel_fits := hel_end.trans hv.baseEndBit_fits
    have := Nat.le_mul_of_pos_right (args.subIdx * env.mm.nLeaf + r) hv.toElemValid.idBits_pos
    obtain ⟨_, _, hul_w, _, _, _, hid_pos, _, _, _, _, hw_pow, _, _, hid1, _⟩ := hv.roundFacts
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.elemOff] at *
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, by omega, hel_end, hv.baseFrontier_le⟩
      | exact hel_fits
      | omega

/-- `readTransElemProg` leaves memory state unchanged. -/
theorem clientState_readTransElem (d : (MinimapBaseSubEnv × TransReplaceArgs) × ℕ)
    (s : Memory.State) : (Memory.spec 0).clientState s (readTransElemProg d) = s := by
  rcases d with ⟨⟨env, args⟩, r⟩
  dsimp only [readTransElemProg]
  split_ifs
  · rfl
  · rw [clientState_readBitsAtGenProg]

/-- The element identifier returned by `readTransElemProg` lies strictly below `env.mm.uLeaf`. -/
theorem clientResult_readTransElem_lt {X r : ℕ} {env : MinimapBaseSubEnv} {args : TransReplaceArgs}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hx : args.xNew < env.mm.uLeaf) :
    (Memory.spec 0).clientResult s (readTransElemProg ((env, args), r)) < env.mm.uLeaf := by
  dsimp only [readTransElemProg]
  split_ifs
  · rw [StateTransitionSpec.clientResult_pure]
    exact hx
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
  intro si S out
  dsimp only [readTransElemProg, out]
  by_cases heq : r = args.rOld
  · simp only [heq, ↓reduceIte]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · simp only [heq, ↓reduceIte]
    exact (readBitsAt_base_ft hv (hv.elem_entry_lt hsub hr)).mono le_rfl fun _ _ h =>
      ⟨h.1.trans (helem si ⟨r, hr⟩), h.2⟩

/-! ### 2. Active-subset ranking (`rankActLoopProg`) and replacement setup (`setupSPrimeActProg`) -/

/-- Loop register state for scanning `act[0..uLeaf)` and ranking `S'`. -/
private structure RankActState where
  /-- Current active-mask position `0 ≤ u ≤ uLeaf`. -/
  u : ℕ
  /-- Remaining active items in `act[u..uLeaf)`. -/
  remK : ℕ
  /-- Accumulated combinatorial rank of `S'`. -/
  rankAcc : ℕ
  /-- Zero-based rank of `xNew` once `xNew < u`. -/
  rankX : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `RankActState`. -/
private word_enc_structure encRankActState : RankActState where
  u : wordWords, remK : wordWords, rankAcc : wordWords, rankX : wordWords

private instance : WordEncoding RankActState := ⟨4, encRankActState⟩

private def rankActStepProg : (MinimapBaseSubEnv × ℕ) × RankActState → Memory.Prog RankActState
  | ((env, xNew), st) => do
    let b ← readBitsAtGenProg ⟨env.mm.streamBase, env.actOff + st.u, 1, env.mm.w⟩
    if b = 1 then do
      let ch ← readBitsAtGenProg ⟨env.mm.streamBase,
        env.scan.elem.base.chooseOff +
          ((env.mm.uLeaf - 1 - st.u) * (env.mm.nLeaf + 1) + st.remK) * env.rep.subBits,
        env.rep.subBits, env.mm.w⟩
      let rankX' ← pure (if st.u = xNew then env.mm.nLeaf - st.remK else st.rankX)
      pure ⟨st.u + 1, st.remK - 1, st.rankAcc + ch, rankX'⟩
    else
      pure ⟨st.u + 1, st.remK, st.rankAcc, st.rankX⟩

private theorem rankCombination_drop_split {bs : List Bool} {u : ℕ} (hu : u < bs.length) :
    (bs.drop u).count true = (if bs[u] then 1 else 0) + (bs.drop (u + 1)).count true ∧
    Cslib.BitString.rankCombination (bs.drop u) =
      (if bs[u] then (bs.length - 1 - u).choose ((bs.drop u).count true) else 0) +
        Cslib.BitString.rankCombination (bs.drop (u + 1)) := by
  rw [← List.getElem_cons_drop hu]
  cases hbu : bs[u]
  · simp [Cslib.BitString.rankCombination]
  · have hlen : (bs.drop (u + 1)).length = bs.length - 1 - u := by
      simp
      omega
    simp [Cslib.BitString.rankCombination, hlen]
    omega

private theorem rankCombination_drop_le (u : ℕ) (bs : List Bool) :
    Cslib.BitString.rankCombination (bs.drop u) ≤ Cslib.BitString.rankCombination bs := by
  induction u generalizing bs with
  | zero => simp
  | succ k ih =>
    cases bs with
    | nil => simp
    | cons b xs =>
      have hk := ih xs
      cases b <;> simp [Cslib.BitString.rankCombination] at * <;> omega

private def RankActStepPre (w : ℕ) : (MinimapBaseSubEnv × ℕ) × RankActState → Memory.State → Prop
  | ((env, xNew), st), s =>
    ∃ (X : ℕ) (S' : { S : Finset (Fin env.mm.uLeaf) // S.card = env.mm.nLeaf }),
      let bs := List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)
      env.mm.w = w ∧ env.Valid X s.frontier ∧
      ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem ∧
      (∀ i : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + i.val) 1 env.mm.w s.mem =
          if i ∈ S'.val then 1 else 0) ∧
      xNew < env.mm.uLeaf ∧ st.u < env.mm.uLeaf ∧
      st.remK = (bs.drop st.u).count true ∧
      st.rankAcc + Cslib.BitString.rankCombination (bs.drop st.u) < env.chooseUn ∧
      st.rankX < env.mm.nLeaf

private theorem realizes_rankActStep :
    Realizes .exact rankActStepProg WordEncoding.encode WordEncoding.encode
      RankActStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, xNew⟩, ⟨u, remK, rankAcc, rankX⟩⟩
    obtain ⟨X, S', hew, hv, hch, hact, hx, hu, hrk, hrc, hrx⟩ := h
    subst hew
    dsimp only at hu hrk hrc hrx
    set bs := List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)
    have hlen : bs.length = env.mm.uLeaf := List.length_ofFn
    have hcnt : bs.count true = env.mm.nLeaf := by
      simpa [bs] using Cslib.BitString.count_true_ofFn_decide_mem S'.property
    have hremK_le : remK ≤ env.mm.nLeaf := by
      have hsp := congrArg (List.count true) (List.take_append_drop u bs)
      rw [List.count_append, hcnt, ← (hrk : remK = (bs.drop u).count true)] at hsp
      omega
    have hact_end := env.act_entry_lt (hu.trans_le (Nat.le_add_right _ _))
    have hch_end := base_choose_entry_lt hv (by omega : env.mm.uLeaf - 1 - u < env.mm.uLeaf + 1)
      (by omega : remK < env.mm.nLeaf + 1)
    have hmul_sub := Nat.le_mul_of_pos_right
      ((env.mm.uLeaf - 1 - u) * (env.mm.nLeaf + 1) + remK) hv.toInitValid.subBits_pos
    have hmul_n := Nat.le_mul_of_pos_right (env.mm.uLeaf - 1 - u) (Nat.zero_lt_succ env.mm.nLeaf)
    have ⟨hdc, hdrop⟩ := rankCombination_drop_split (bs := bs) (u := u) (by omega)
    obtain ⟨_, _, hul_w, hnl_w, _, hcu_w, _, _, _, _, hbf, hw_pow, h2n_u, hnp, _, _⟩ :=
      hv.roundFacts
    have := hv.toInitValid.subBits_pos
    have := hv.subBits_le_w
    try rw [clientState_readBitsAtGenProg] at *
    try simp only [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.actOff] at *
    have hu' : u < env.scan.elem.base.ctx.env.uLeaf := hu
    have hc_val := hch.choose_eq (env.scan.elem.base.ctx.env.uLeaf - 1 - u) (by omega) remK hremK_le
    have hrc_mono := rankCombination_drop_le u bs
    first
      | exact ⟨env.endBit, rfl, hv.w_pos, by omega, hact_end, hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.subBits_le_w, hch_end, hv.baseFrontier_le⟩
      | exact hact_end.trans hv.baseEndBit_fits
      | exact hch_end.trans hv.baseEndBit_fits
      | omega
      | (cases hbu : bs[u]'(by omega)
         · have hnm : (⟨u, hu⟩ : Fin env.mm.uLeaf) ∉ S'.val := by simpa [bs] using hbu
           exact absurd (hc.symm.trans ((hact ⟨u, hu⟩).trans (ite_eq_right hnm))) (by decide)
         · simp only [hbu, ↓reduceIte, hlen] at hdrop hdc
           rw [← hrk] at hdrop hdc
           rw [hdrop] at hrc
           have hm' : (⟨u, hu⟩ : Fin env.scan.elem.base.ctx.env.uLeaf) ∈ S'.val := by
             simpa [bs] using hbu
           rw [(hact ⟨u, hu⟩).trans (ite_eq_left hm')] at *
           rw [hc_val] at *
           omega)

private def rankActLoopProg :
    ((MinimapBaseSubEnv × ℕ) × RankActState) × ℕ → Memory.Prog RankActState
  | ((en, st₀), fuel) => iterate rankActStepProg en fuel st₀

private theorem realizes_rankActLoop :
    Realizes .exact rankActLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((en, st₀), fuel) s =>
        iterationSafe rankActStepProg RankActStepPre w en fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_rankActStep
    fun _ _ => by prog_cost [rankActStepProg, memoryCost_readBitsAtGenProg]

private theorem rankActStepProg_ft {X : ℕ} {st : RankActState} {env : MinimapBaseSubEnv}
    {S' : { S : Finset (Fin env.mm.uLeaf) // S.card = env.mm.nLeaf }}
    {xNew : Fin env.mm.uLeaf} {hxNew : xNew ∈ S'.val} {s : Memory.State}
    (hv : env.Valid X s.frontier)
    (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (hact : ∀ i : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + i.val) 1 env.mm.w s.mem =
        if i ∈ S'.val then 1 else 0)
    (hu : st.u < env.mm.uLeaf)
    (hrk : st.remK = ((List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)).drop
      st.u).count true)
    (hra : st.rankAcc = Cslib.BitString.rankCombination
        (List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)) -
      Cslib.BitString.rankCombination
        ((List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)).drop st.u))
    (hrx : xNew.val < st.u →
      st.rankX = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩).val)
    (hrx_lt : st.rankX < env.mm.nLeaf) :
    let bs := List.ofFn fun i : Fin env.mm.uLeaf => decide (i ∈ S'.val)
    Memory.FramedTriple env.mm.w s (rankActStepProg ((env, xNew.val), st)) 4 ∅ fun res s' =>
      s' = s ∧ res.u = st.u + 1 ∧ res.remK = (bs.drop (st.u + 1)).count true ∧
      res.rankAcc = Cslib.BitString.rankCombination bs -
        Cslib.BitString.rankCombination (bs.drop (st.u + 1)) ∧
      (xNew.val < st.u + 1 →
        res.rankX = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩).val) ∧
      res.rankX < env.mm.nLeaf := by
  intro bs
  change st.remK = (bs.drop st.u).count true at hrk
  change st.rankAcc = Cslib.BitString.rankCombination bs -
    Cslib.BitString.rankCombination (bs.drop st.u) at hra
  have hlen : bs.length = env.mm.uLeaf := List.length_ofFn
  have hcnt : bs.count true = env.mm.nLeaf := by
    simpa [bs] using Cslib.BitString.count_true_ofFn_decide_mem S'.property
  have htd : (bs.take st.u).count true + st.remK = env.mm.nLeaf := by
    have hsp := congrArg (List.count true) (List.take_append_drop st.u bs)
    rwa [List.count_append, hcnt, ← (hrk : st.remK = (bs.drop st.u).count true)] at hsp
  have hremK_le : st.remK ≤ env.mm.nLeaf := by omega
  have ⟨hdc, hdrop⟩ := rankCombination_drop_split (bs := bs) (u := st.u) (by omega)
  have hrc := (readBitsAt_base_ft hv (base_choose_entry_lt hv (by omega) (by omega))
    (width := env.rep.subBits)).mono le_rfl fun _ _ h =>
    And.intro (h.1.trans (hch.choose_eq (env.mm.uLeaf - 1 - st.u) (by omega) st.remK hremK_le))
      h.2
  have hact_bd := env.act_entry_lt (hu.trans_le (Nat.le_add_right _ _))
  have hrc_mono := rankCombination_drop_le st.u bs
  have hrc_mono' := rankCombination_drop_le (st.u + 1) bs
  unfold rankActStepProg
  by_cases huS : (⟨st.u, hu⟩ : Fin env.mm.uLeaf) ∈ S'.val
  · have hbu : bs[st.u]'(by omega) = true := by simp [bs, huS]
    simp only [hbu, ↓reduceIte] at hdc hdrop
    rw [hlen, ← (hrk : st.remK = (bs.drop st.u).count true)] at hdrop
    rw [← (hrk : st.remK = (bs.drop st.u).count true)] at hdc
    have hrb1 := (readBitsAt_base_ft hv hact_bd (width := 1)).mono le_rfl fun _ _ h =>
      And.intro (h.1.trans ((hact ⟨st.u, hu⟩).trans (ite_eq_left huS))) h.2
    framed_triple [hrb1, hrc]
    dsimp only
    have htake_cnt : env.mm.nLeaf - st.remK = (S'.val.filter fun i => i.val < st.u).card := by
      rw [Cslib.BitString.count_true_take_of_iff S'.val bs hlen
        (fun i => by simp [bs, List.getD_eq_getElem?_getD]) (by omega)] at htd
      omega
    refine ⟨rfl, rfl, by omega, by omega, fun hxu => ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hxu) with heq | hlt
      · have hxEq : S'.val.orderEmbOfFin S'.property
            ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩) = xNew :=
          congrArg Subtype.val ((S'.val.orderIsoOfFin S'.property).apply_symm_apply ⟨xNew, hxNew⟩)
        have hcard := Cslib.ForMathlib.Finset.card_filter_lt_orderEmbOfFin S'.val S'.property
          ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩)
        rw [hxEq] at hcard
        simp_rw [Fin.lt_def, heq] at hcard
        rw [ite_eq_left heq.symm, htake_cnt, hcard]
      · rw [ite_eq_right (by omega)]
        exact hrx hlt
    · by_cases hx : xNew.val = st.u
      · rw [ite_eq_left hx.symm, htake_cnt]
        exact lt_of_lt_of_eq (Finset.card_lt_card ⟨Finset.filter_subset _ _,
          fun h => (Finset.mem_filter.mp (h huS)).2.false⟩) S'.property
      · rw [ite_eq_right (Ne.symm hx)]
        exact hrx_lt
  · have hbu : bs[st.u]'(by omega) = false := by simp [bs, huS]
    simp only [hbu, Bool.false_eq_true, ↓reduceIte, zero_add] at hdrop hdc
    rw [← (hrk : st.remK = (bs.drop st.u).count true)] at hdc
    have hrb0 := (readBitsAt_base_ft hv hact_bd (width := 1)).mono le_rfl fun _ _ h =>
      And.intro (h.1.trans ((hact ⟨st.u, hu⟩).trans (ite_eq_right huS))) h.2
    framed_triple [hrb0]
    dsimp only
    exact ⟨rfl, rfl, by omega, by omega, fun hxu => hrx (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hxu)
      fun heq => huS ((Fin.ext heq : xNew = ⟨st.u, hu⟩) ▸ hxNew)), hrx_lt⟩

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
  have hlen : bs.length = env.mm.uLeaf := List.length_ofFn
  have hcnt : bs.count true = env.mm.nLeaf := by
    simpa [bs] using Cslib.BitString.count_true_ofFn_decide_mem S'.property
  have hrb_lt : Cslib.BitString.rankCombination bs < env.chooseUn := by
    have h1 := Cslib.BitString.rankCombination_lt_choose bs
    rw [hlen, hcnt, ← hv.chooseUn_eq] at h1
    exact h1
  dsimp only [rankActLoopProg]
  refine Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := rankActStepProg)
    (safe := RankActStepPre) (d := (env, xNew.val)) (n := env.mm.uLeaf)
    (a₀ := ⟨0, env.mm.nLeaf, 0, 0⟩) (c := 4) (S := ∅)
    (fun k st t => t = s ∧ st.u = k ∧ st.remK = (bs.drop k).count true ∧
      st.rankAcc = Cslib.BitString.rankCombination bs -
        Cslib.BitString.rankCombination (bs.drop k) ∧
      (xNew.val < k → st.rankX = ((S'.val.orderIsoOfFin S'.property).symm ⟨xNew, hxNew⟩).val) ∧
      st.rankX < env.mm.nLeaf)
    ⟨rfl, rfl, by simp [hcnt], by simp, fun h => absurd h (Nat.not_lt_zero _), hv.nLeaf_pos⟩
    (fun k hk st t ⟨ht, hu, hrk, hra, hrx, hrxl⟩ _ => by
      subst ht
      rw [← hu] at hk hrk hra hrx
      have hmono := rankCombination_drop_le st.u bs
      have hra_lt : st.rankAcc + Cslib.BitString.rankCombination (bs.drop st.u) < env.chooseUn := by
        dsimp only [bs] at *
        omega
      have hu' : st.u + 1 = k + 1 := congrArg (· + 1) hu
      refine ⟨⟨X, S', rfl, hv, hch, hact, xNew.isLt, hk, hrk, hra_lt, hrxl⟩,
        (rankActStepProg_ft hv hch hact hk hrk hra hrx hrxl).mono le_rfl fun res s' h =>
          ⟨h.1, by omega, hu' ▸ h.2.2.1, hu' ▸ h.2.2.2.1,
            fun hlt => h.2.2.2.2.1 (hu' ▸ hlt), h.2.2.2.2.2⟩⟩)
    (fun st t ⟨ht, _, _, hra, hrx, _⟩ _ => by
      subst ht
      have hdrop : bs.drop env.mm.uLeaf = [] := List.drop_of_length_le (by omega)
      rw [hdrop, Cslib.BitString.rankCombination, Nat.sub_zero] at hra
      exact ⟨rfl, hra.trans (Cslib.BitString.val_subsetEquiv S').symm, hrx xNew.isLt⟩)

/-- Replacing one element `orderEmbOfFin hS rOld` by an outside element `xNew` preserves `S.card`.
-/
theorem sPrime_card_eq {U' n' : ℕ} {S : Finset (Fin U')} (hS : S.card = n')
    (rOld : Fin n') {xNew : Fin U'}
    (hx : xNew ∉ S.erase (S.orderEmbOfFin hS rOld)) :
    (insert xNew (S.erase (S.orderEmbOfFin hS rOld))).card = n' := by
  have hxOld := S.orderEmbOfFin_mem hS rOld
  rw [card_insert_of_notMem hx, card_erase_of_mem hxOld, hS]
  have := rOld.isLt
  omega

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

private theorem setupSPrime_bins_ft {X : ℕ} {env : MinimapBaseSubEnv} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (helem : ElemTabRep env.scan.elem s.mem) :
    Memory.FramedTriple env.mm.w s (do
        clearActOnlyProg env
        setActBinsProg env.scan)
      (4 * env.mm.uLeaf + 4 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      ElemTabRep env.scan.elem s'.mem ∧
      (∀ u < env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u) 1 env.mm.w s'.mem = 0) ∧
      (∀ b < env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b) 1 env.mm.w s'.mem = 1) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  have hscan_reg : env.scan.writeRegion ⊆ env.writeRegion := Set.Ico_subset_Ico_right
    (Nat.add_le_add_left (BitPackedArray.packedWords_mono
      (le_max_left env.scan.writeEndBit env.bufEndBit) le_rfl) _)
  obtain ⟨_, t1, _, _, hft1, _, hwf1, hfr1, hu1, hd1⟩ :=
    (clearActOnlyLoop_ft hv hwf).2.exists_eq
  have hv1 : env.Valid X t1.frontier := hfr1.symm ▸ hv
  obtain ⟨_, t2, _, _, hft2, _, hwf2, hfr2, hb2, hd2⟩ :=
    ((setActBinsProg_ft hv1.toScanValid hwf1).weaken hscan_reg fun _ _ h _ => h).exists_eq
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hft1 hft2 ⊢
  framed_walk
  refine ⟨hwf2, hfr2.trans hfr1, preserve_elem_of_disj hv helem fun o w _ _ => by
      have hea := hv.elem_act_disjoint
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapScanEnv.actEndBit] at *
      exact (hd2 o w (by wram_omega)).trans (hd1 o w (by wram_omega)),
    fun u hu => by
      dsimp only [MinimapBaseSubEnv.mm] at *
      exact (hd2 _ _ (Or.inl (by wram_omega))).trans (hu1 u hu),
    hb2, fun o w hd => by
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      exact (hd2 o w (by wram_omega)).trans (hd1 o w (by wram_omega))⟩

private theorem setupSPrime_baseAct_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {s : Memory.State} (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem) :
    let prog := do
      clearActOnlyProg env
      setActBinsProg env.scan
      setActBallsProg (env.scan, subIdx)
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    Memory.FramedTriple env.mm.w s prog
      (4 * env.mm.uLeaf + 4 * env.mm.nLeaf + 6 * env.mm.nLeaf) env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ S.val then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem = 1) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro prog si S
  have hscan_reg : env.scan.writeRegion ⊆ env.writeRegion := Set.Ico_subset_Ico_right
    (Nat.add_le_add_left (BitPackedArray.packedWords_mono
      (le_max_left env.scan.writeEndBit env.bufEndBit) le_rfl) _)
  obtain ⟨_, t2, _, _, hft2, _, hwf2, hfr2, helem2, hu2, hb2, hd2⟩ :=
    (setupSPrime_bins_ft hv hwf helem).exists_eq
  have hv2 : env.Valid X t2.frontier := hfr2.symm ▸ hv
  obtain ⟨_, t3, _, _, hft3, _, hwf3, hfr3, ha3, hd3⟩ :=
    ((setActBallsProg_ft hv2.toScanValid hwf2 hsub helem2 hu2).weaken
      hscan_reg fun _ _ h _ => h).exists_eq
  have hprog_eq : prog = (do
      let _ ← (do
        clearActOnlyProg env
        setActBinsProg env.scan)
      setActBallsProg (env.scan, subIdx)) := by
    simp only [prog, bind_assoc]
  rw [hprog_eq]
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hft2 hft3 ⊢
  framed_walk
  refine ⟨hwf3, hfr3.trans hfr2, ha3, fun b => by
      dsimp only [MinimapBaseSubEnv.mm] at *
      exact (hd3 _ _ (Or.inr (by wram_omega))).trans (hb2 b.val b.isLt),
    fun o w hdw => by
      dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
      exact (hd3 o w (by wram_omega)).trans (hd2 o w hdw)⟩

private theorem setupSPrime_writeAct_ft {X subIdx : ℕ} {env : MinimapBaseSubEnv}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (helem : ElemTabRep env.scan.elem s.mem)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
      ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
    let xOld := S.val.orderEmbOfFin S.property rOld
    let S' : { T : Finset (Fin env.mm.uLeaf) // T.card = env.mm.nLeaf } :=
      ⟨insert xNew (S.val.erase xOld), sPrime_card_eq S.property rOld hxNew⟩
    let prog := do
      clearActOnlyProg env
      setActBinsProg env.scan
      setActBallsProg (env.scan, subIdx)
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld.val, 1, env.mm.w⟩, 0)
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew.val, 1, env.mm.w⟩, 1)
    Memory.FramedTriple env.mm.w s prog (4 * env.mm.uLeaf + 10 * env.mm.nLeaf + 8)
      env.writeRegion fun _ s' =>
      Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      (∀ u : Fin env.mm.uLeaf,
        readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s'.mem =
          if u ∈ S'.val then 1 else 0) ∧
      (∀ b : Fin env.mm.nLeaf,
        readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s'.mem = 1) ∧
      (∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro S xOld S' prog
  obtain ⟨_, t3, _, _, hft3, _, hwf3, hfr3, ha3, hb3, hd3⟩ :=
    (setupSPrime_baseAct_ft hv hwf hsub helem).exists_eq
  have hv3 : env.Valid X t3.frontier := hfr3.symm ▸ hv
  have h1w : 1 ≤ env.mm.w := Nat.le_trans (by decide) hv.six_le_w
  have hs4 := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hwf3 h1w
    (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.succ_le_of_lt xOld.isLt) env.actOff)
    (val := 0)
  have hwr4 := writeBitsAt_base_ft hv3 hwf3 h1w
    ((Nat.add_lt_add_left (xOld.isLt.trans_le (Nat.le_add_right _ _)) env.actOff).trans_le
      env.actEndBit_le_writeEnd)
    (bitPos := env.actOff + xOld.val) (width := 1) (val := 0)
  let t4 : Memory.State :=
    { mem := writeBitsAt env.mm.streamBase (env.actOff + xOld.val) 1 env.mm.w t3.mem 0,
      frontier := t3.frontier }
  have hs5 := writeBitsAt_region_step env.mm.streamBase env.mm.w hv.w_pos hs4.1 h1w
    (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.succ_le_of_lt xNew.isLt) env.actOff)
    (val := 1) (s := t4)
  have hwr5 := writeBitsAt_base_ft hv3 hs4.1 h1w
    ((Nat.add_lt_add_left (xNew.isLt.trans_le (Nat.le_add_right _ _)) env.actOff).trans_le
      env.actEndBit_le_writeEnd)
    (s := t4) (bitPos := env.actOff + xNew.val) (width := 1) (val := 1)
  have hprog_eq : prog = (do
      let _ ← (do
        clearActOnlyProg env
        setActBinsProg env.scan
        setActBallsProg (env.scan, subIdx))
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld.val, 1, env.mm.w⟩, 0)
      writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew.val, 1, env.mm.w⟩, 1)) := by
    simp only [prog, bind_assoc]
  rw [hprog_eq]
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hft3 hwr4 hwr5 ⊢
  framed_walk
  refine ⟨hs5.1, hfr3, fun u => ?_, fun b => by
      dsimp only [t4] at hs5 ⊢
      exact (hs5.2.2.2.2 _ _ (Or.inr (Nat.le_add_right _ _))).trans
        ((hs4.2.2.2.2 _ _ (Or.inr (Nat.le_add_right _ _))).trans (hb3 b)),
    fun off wid hd => by
      have ha_d : off + wid ≤ env.actOff ∨ env.actOff + env.mm.uLeaf ≤ off := hd.imp id fun h => by
        dsimp only [MinimapBaseSubEnv.mm] at h ⊢
        wram_omega
      exact (hs5.2.2.2.2 _ _ ha_d).trans ((hs4.2.2.2.2 _ _ ha_d).trans (hd3 _ _ hd))⟩
  dsimp only [t4] at hs5 ⊢
  by_cases hxn : u = xNew
  · subst hxn
    rw [ite_eq_left (mem_insert_self _ _)]
    exact hs5.2.2.1 (by decide)
  · rw [hs5.2.2.2.1 _ _ (Nat.lt_or_gt_of_ne fun h => hxn (Fin.ext (Nat.add_left_cancel h)))]
    by_cases hxo : u = xOld
    · subst hxo
      rw [ite_eq_right (by simp [S', hxn])]
      exact hs4.2.2.1 (by decide)
    · rw [hs4.2.2.2.1 _ _ (Nat.lt_or_gt_of_ne fun h => hxo (Fin.ext (Nat.add_left_cancel h))),
        ha3 u]
      have heq : u ∈ S'.val ↔ u ∈ S.val := by
        simp only [S', mem_insert, mem_erase, hxn, hxo, false_or, ne_eq,
          not_false_eq_true, true_and]
      dsimp only [S] at heq ⊢
      simp only [heq]

private theorem chooseTabRep_congr_act {X fr : ℕ} {env : MinimapBaseSubEnv} {s t : Memory.State}
    (hv : env.Valid X fr) (hch : ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff s.mem)
    (hd : ∀ off width, (off + width ≤ env.actOff ∨ env.scan.actEndBit ≤ off) →
      readBitsAt env.mm.streamBase off width env.mm.w t.mem =
        readBitsAt env.mm.streamBase off width env.mm.w s.mem) :
    ChooseTabRep env.mm env.rep env.scan.elem.base.chooseOff t.mem :=
  ⟨fun m hm j hj => by
    have h1 := StrideOmega.mul_add_le_of_lt (s := env.mm.nLeaf + 1)
      (by omega : m < env.mm.uLeaf + 1)
    have hmul := StrideOmega.mul_add_le_of_lt (s := env.rep.subBits)
      (by omega : m * (env.mm.nLeaf + 1) + j < (env.mm.uLeaf + 1) * (env.mm.nLeaf + 1))
    have := hv.choose_act_disjoint
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at *
    exact (hd _ _ (by wram_omega)).trans (hch.choose_eq m hm j hj)⟩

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
  obtain ⟨_, t5, _, _, hft5, _, hwf5, hfr5, ha5, hb5, hd5⟩ :=
    (setupSPrime_writeAct_ft hv hwf hsub helem hxNew).exists_eq
  have hv5 : env.Valid X t5.frontier := hfr5.symm ▸ hv
  have hch5 := chooseTabRep_congr_act hv5 hch hd5
  obtain ⟨rk, t6, _, _, hft6, _, ht6, hr1, hr2⟩ :=
    (rankActLoopProg_ft (hxNew := mem_insert_self _ _) hv5 hch5 ha5).2.exists_eq
  have hprog_eq : setupSPrimeActProg ((env, subIdx), (xOld.val, xNew.val)) = (do
      let _ ← (do
        clearActOnlyProg env
        setActBinsProg env.scan
        setActBallsProg (env.scan, subIdx)
        writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xOld.val, 1, env.mm.w⟩, 0)
        writeBitsAtGenProg (⟨env.mm.streamBase, env.actOff + xNew.val, 1, env.mm.w⟩, 1))
      let rk ← rankActLoopProg (((env, xNew.val), ⟨0, env.mm.nLeaf, 0, 0⟩), env.mm.uLeaf)
      pure (rk.rankAcc, rk.rankX)) := by
    simp only [setupSPrimeActProg, bind_assoc]
  rw [hprog_eq]
  dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hft5 hft6 ⊢
  framed_walk
  subst ht6
  exact ⟨hwf5, hfr5, hr1, hr2, ha5, hb5, hd5⟩

/-- Uniform `Realizes .exact` certificate for `setupSPrimeActProg`. -/
theorem realizes_setupSPrimeAct :
    Realizes .exact setupSPrimeActProg WordEncoding.encode WordEncoding.encode
      SetupSPrimeActPre (fun _ _ => 0) := by
  realize [realizes_clearActOnly, realizes_setActBins, realizes_setActBalls,
    realizes_writeBitsAtGen, realizes_rankActLoop]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, subIdx⟩, ⟨xOld, xNew⟩⟩
    obtain ⟨X, rOld, hsub, hro, hx, hv, hew, hwf, helem, hch, hxo, hxNew⟩ := h
    subst hew
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    have hxo_lt : xOld < env.mm.uLeaf := hxo ▸ (S.val.orderEmbOfFin S.property ⟨rOld, hro⟩).isLt
    have hc := clearActOnlyLoop_ft hv hwf
    obtain ⟨_, _, _, hwf1, hfr1, _, _⟩ := framedTriple_iff_realization.mp hc.2
    obtain ⟨_, _, _, hwf2, hfr2, helem2, hu2, _⟩ :=
      framedTriple_iff_realization.mp (setupSPrime_bins_ft hv hwf helem)
    rw [StateTransitionSpec.clientState_bind] at hwf2 hfr2 helem2 hu2
    have hwa := setupSPrime_writeAct_ft (rOld := ⟨rOld, hro⟩) hv hwf hsub helem hxNew
    obtain ⟨_, _, _, _, hfr5, ha5, _, hd5⟩ := framedTriple_iff_realization.mp hwa
    have hch5 := chooseTabRep_congr_act (hfr5.symm ▸ hv) hch hd5
    have hrk := rankActLoopProg_ft (hxNew := mem_insert_self _ _) (hfr5.symm ▸ hv) hch5 ha5
    have h1w : 1 ≤ env.mm.w := Nat.le_trans (by decide) hv.six_le_w
    have hfr3 : ((Memory.spec 0).clientState ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (clearActOnlyProg env))
        (setActBinsProg env.scan)) (setActBallsProg (env.scan, subIdx))).frontier = s.frontier := by
      have h := (setupSPrime_baseAct_ft hv hwf hsub helem).post.2.1
      rw [clientState_width env.mm.w] at h
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind] at h
      exact h
    have hrk1 := hrk.1
    obtain ⟨_, _, _, _, _, hrk_v2⟩ := framedTriple_iff_realization.mp hrk.2
    simp only [← hxo] at hrk1 hrk_v2
    repeat rw [StateTransitionSpec.clientState_bind] at hrk1 hrk_v2
    repeat rw [clientState_writeBitsAtGenProg] at *
    have hfr_we := hv.frontier_writeEnd
    have hxo_we := (Nat.add_lt_add_left (hxo_lt.trans_le (Nat.le_add_right _ _))
      env.actOff).trans_le env.actEndBit_le_writeEnd
    have hxn_we := (Nat.add_lt_add_left (hx.trans_le (Nat.le_add_right _ _))
      env.actOff).trans_le env.actEndBit_le_writeEnd
    have hxo_fits := (hxo_we.trans_le env.writeEndBit_le_endBit).trans hv.baseEndBit_fits
    have hxn_fits := (hxn_we.trans_le env.writeEndBit_le_endBit).trans hv.baseEndBit_fits
    obtain ⟨_, _, hul_w, hnl_w, _, hcu_w, _, _, _, _, _, hw_pow, _, hnp, _, _⟩ := hv.roundFacts
    dsimp only [BitAccessPre, Fits, MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep,
      MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.actOff] at *
    rw [hfr3] at hrk1 hrk_v2
    try rw [hfr3]
    first
      | exact ⟨X, rfl, hv⟩
      | exact ⟨X, rfl, hfr1.symm ▸ hv.toScanValid, hwf1⟩
      | exact ⟨X, rfl, hfr2.symm ▸ hv.toScanValid, hwf2, hsub, helem2, hu2⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, h1w, hxo_we, hfr_we⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, h1w, hxn_we, hfr_we⟩
      | exact hxo_fits
      | exact hxn_fits
      | exact hrk1
      | omega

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

private theorem realizes_transMatchStep :
    Realizes .exact transMatchStepProg WordEncoding.encode WordEncoding.encode
      TransMatchStepPre (fun _ _ => 0) := by
  realize [realizes_readTransElem, realizes_readBitsAtGen, realizes_scanCircleNext,
    realizes_writeBitsAtGen]
  all_goals
    clear hwords
    rcases d with ⟨⟨env, ⟨⟨subIdx, rOld, xNew⟩, roundIdx⟩⟩, r⟩
    obtain ⟨X, hew, hv, hsub, hx, hrnd, hr⟩ := h
    subst hew
    have ha_lt := clientResult_readTransElem_lt (args := ⟨subIdx, rOld, xNew⟩) (r := r) hv hx
    have hbuf_lt := hv.buf_entry_lt hr
    have hsc_lt := env.scheme_entry_lt hrnd (ha_lt.trans_le (Nat.le_add_right _ _))
    have hfr_el : ((Memory.spec 0).clientState s
        (readTransElemProg ((env, ⟨subIdx, rOld, xNew⟩), r))).frontier = s.frontier :=
      congrArg Memory.State.frontier (clientState_readTransElem _ _)
    have hact_end := env.act_entry_lt (ha_lt.trans_le (Nat.le_add_right _ _))
    have hpos_id : 0 < env.idBits + 1 := Nat.zero_lt_succ _
    have hmul_sc := Nat.le_mul_of_pos_right (roundIdx * (env.mm.uLeaf + env.mm.nLeaf) +
      (Memory.spec 0).clientResult s (readTransElemProg ((env, ⟨subIdx, rOld, xNew⟩), r)))
      hpos_id
    have hmul_ru := Nat.le_mul_of_pos_right roundIdx (by
      have := hv.nLeaf_pos
      omega : 0 < env.mm.uLeaf + env.mm.nLeaf)
    have hsb2 := hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos
    have hmul_buf := Nat.le_mul_of_pos_right r (Nat.lt_of_lt_of_le Nat.zero_lt_two hsb2)
    obtain ⟨_, _, hul_w, hnl_w, hun_w, hcu_w, _, _, _, hsb_w, hbf, hw_pow, _, hnp, hid1, _⟩ :=
      hv.roundFacts
    have hlt_pow := hv.two_nLeaf_lt_slotBits.trans_le (Nat.pow_le_pow_right two_pos hsb_w)
    repeat
      first
        | rw [clientState_readBitsAtGenProg] at *
        | rw [clientState_scanCircleNextProg] at *
    dsimp only [BitAccessPre, ScanCircleNextPre, Fits, MinimapBaseSubEnv.mm,
      MinimapBaseSubEnv.rep, MinimapBaseSubEnv.chooseUn, MinimapBaseSubEnv.idBits,
      MinimapBaseSubEnv.elemOff, MinimapBaseSubEnv.actOff, MinimapBaseSubEnv.schemeOff,
      MinimapBaseSubEnv.bufOff] at *
    rw [hfr_el] at *
    first
      | exact ⟨X, rfl, hv, hsub, hr, hx⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, by omega, hact_end, hv.baseFrontier_le⟩
      | exact ⟨env.endBit, rfl, hv.w_pos, hv.idBits_succ_le_w, hsc_lt, hv.baseFrontier_le⟩
      | exact ⟨X, rfl, hv.toScanValid, hrnd, by assumption⟩
      | exact ⟨env.writeEndBit, rfl, hv.w_pos, hsb_w, hbuf_lt, hv.frontier_writeEnd⟩
      | exact hact_end.trans hv.baseEndBit_fits
      | exact hsc_lt.trans hv.baseEndBit_fits
      | exact (hbuf_lt.trans_le env.writeEndBit_le_endBit).trans hv.baseEndBit_fits
      | omega

/-- Bounded loop executing `fuel` steps of `transMatchStepProg` from index `r₀`. -/
@[expose] def transMatchLoopProg :
    ((MinimapBaseSubEnv × TransMatchArgs) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d, r₀), fuel) => iterate transMatchStepProg d fuel r₀

/-- `transMatchStepProg` executes at least one memory step. -/
theorem memoryCost_transMatchStep_pos (d : MinimapBaseSubEnv × TransMatchArgs)
    (r : ℕ) (s : Memory.State) : 1 ≤ memoryCost (transMatchStepProg (d, r)) s := by
  rcases d with ⟨env, args⟩
  prog_cost [transMatchStepProg, readTransElemProg, memoryCost_readBitsAtGenProg]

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
  rcases d with ⟨env, args⟩
  dsimp only [transMatchStepProg, readTransElemProg]
  split_ifs <;> repeat
    (first | rw [StateTransitionSpec.clientState_bind] | rw [clientState_readBitsAtGenProg] |
      rw [clientState_scanCircleNextProg] | rw [clientState_writeBitsAtGenProg] |
      rw [StateTransitionSpec.clientState_pure] | split_ifs)

/-- `transMatchStepProg` always returns `k + 1`. -/
theorem clientResult_transMatchStep (d : MinimapBaseSubEnv × TransMatchArgs)
    (k : ℕ) (t : Memory.State) :
    (Memory.spec 0).clientResult t (transMatchStepProg (d, k)) = k + 1 := by
  rcases d with ⟨env, args⟩
  dsimp only [transMatchStepProg, readTransElemProg]
  split_ifs <;> repeat
    (first | rw [StateTransitionSpec.clientResult_bind] |
      rw [StateTransitionSpec.clientResult_pure] | split_ifs)

private theorem transMatchStepProg_ft {X subIdx roundIdx r : ℕ} {env : MinimapBaseSubEnv}
    {scheme : DynamicMatching.Scheme env.mm.uLeaf env.mm.nLeaf}
    {rOld : Fin env.mm.nLeaf} {xNew : Fin env.mm.uLeaf} {s : Memory.State}
    (hv : env.Valid X s.frontier) (hwf : Memory.WellFormed env.mm.w s)
    (hsub : subIdx < env.chooseUn) (hrnd : roundIdx < env.mm.uLeaf) (hr : r < env.mm.nLeaf)
    (helem : ElemTabRep env.scan.elem s.mem)
    (hsch : ∀ i : Fin env.mm.uLeaf, IsPermSlice env.mm.streamBase
      (env.schemeOff + i.val * ((env.mm.uLeaf + env.mm.nLeaf) * (env.idBits + 1)))
      (env.idBits + 1) env.mm.w (env.mm.uLeaf + env.mm.nLeaf) (scheme i) s.mem)
    {A : Finset (Fin env.mm.uLeaf)} {B : Finset (Fin env.mm.nLeaf)}
    (hA : ∀ u : Fin env.mm.uLeaf,
      readBitsAt env.mm.streamBase (env.actOff + u.val) 1 env.mm.w s.mem = if u ∈ A then 1 else 0)
    (hB : ∀ b : Fin env.mm.nLeaf,
      readBitsAt env.mm.streamBase (env.actOff + env.mm.uLeaf + b.val) 1 env.mm.w s.mem =
        if b ∈ B then 1 else 0)
    (hxNew : let S := ((Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm
        ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩)
      xNew ∉ S.val.erase (S.val.orderEmbOfFin S.property rOld)) :
    let si : Fin (env.mm.uLeaf.choose env.mm.nLeaf) := ⟨subIdx, hv.chooseUn_eq ▸ hsub⟩
    let S := (Cslib.BitString.subsetEquiv env.mm.uLeaf env.mm.nLeaf).symm si
    let a := (sPrimeElemEquiv S rOld hxNew ⟨r, hr⟩).val
    let rm := DynamicMatching.roundMatchOpt (scheme ⟨roundIdx, hrnd⟩) A B a
    Memory.FramedTriple env.mm.w s
      (transMatchStepProg ((env, ⟨⟨subIdx, rOld.val, xNew.val⟩, roundIdx⟩), r))
      (4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) env.writeRegion fun res s' =>
      res = r + 1 ∧ Memory.WellFormed env.mm.w s' ∧ s'.frontier = s.frontier ∧
      readBitsAt env.mm.streamBase (env.bufOff + r * env.rep.slotBits) env.rep.slotBits env.mm.w
        s'.mem = (match rm with | none => 0 | some b => 1 + b.val) ∧
      (∀ off width,
        (off + width ≤ env.bufOff + r * env.rep.slotBits ∨
          env.bufOff + (r + 1) * env.rep.slotBits ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w s'.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem) := by
  intro si S a rm
  set val := match rm with | none => 0 | some b => 1 + b.val
  have hval : val < 2 ^ env.rep.slotBits := match hrm : rm with
    | none => (show val = 0 by simp [val, hrm]) ▸ Nat.pow_pos two_pos
    | some b => (show val = 1 + b.val by simp [val, hrm]) ▸
      lt_of_le_of_lt (((Nat.add_comm 1 b.val ▸ (b.isLt : b.val + 1 ≤ env.mm.nLeaf) :
        1 + b.val ≤ env.mm.nLeaf).trans (Nat.le_mul_of_pos_left _ two_pos)).trans
        (Nat.le_succ _)) hv.two_nLeaf_lt_slotBits
  have hwb := writeSliceSlot_ft hv hwf
    (Nat.lt_of_lt_of_le Nat.zero_lt_two (hv.toReplaceValid.two_le_slotBits hv.nLeaf_pos))
    hv.slotBits_le_w (lo := env.bufOff) (hi := env.bufEndBit) (k := r) (width := env.rep.slotBits)
    (val := val) (Nat.le_add_right _ _)
    (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt hr) _)
    env.bufEndBit_le_writeEnd hval
  have ha_eq : (if r = rOld.val then xNew.val else
      (S.val.orderEmbOfFin S.property ⟨r, hr⟩).val) = a.val := by
    dsimp only [a]
    rw [sPrimeElemEquiv_apply_val]
    split_ifs <;> simp_all [Fin.ext_iff]
  have hr_el := (readTransElemProg_ft (args := ⟨subIdx, rOld.val, xNew.val⟩) hv hsub hr
    helem).mono le_rfl fun _ _ h => And.intro (h.1.trans ha_eq) h.2
  have hact_lt := env.act_entry_lt (a.isLt.trans_le (Nat.le_add_right _ _))
  unfold transMatchStepProg
  by_cases haA : a ∈ A
  · obtain ⟨hpa_eq, hpa_lt, hnz, hspec⟩ := scanCircle_at_round hrnd hsch hA hB (a := a) haA
    have hr_act := (readBitsAt_base_ft hv hact_lt (width := 1)).mono le_rfl fun _ _ h =>
      And.intro (h.1.trans ((hA a).trans (ite_eq_left haA))) h.2
    have hr_pa := (readBitsAt_base_ft hv (env.scheme_entry_lt hrnd
      (a.isLt.trans_le (Nat.le_add_right _ _))) (width := env.idBits + 1)).mono le_rfl
      fun _ _ h => And.intro (h.1.trans hpa_eq) h.2
    have hsc := scanCircleNextProg_ft hv.toScanValid hrnd hpa_lt
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep, MinimapBaseSubEnv.actOff,
      MinimapBaseSubEnv.schemeOff, MinimapBaseSubEnv.idBits, MinimapBaseSubEnv.bufOff,
      MinimapScanEnv.actOff, MinimapScanEnv.schemeOff] at hr_el hr_act hr_pa hsc hwb hnz hspec ⊢
    framed_triple [hr_el, hr_act, (rfl : (1 : ℕ) = 1), hr_pa, hpa_lt, hsc]
    · simp only [pure_bind]
      rw [show (if env.scan.elem.base.ctx.env.uLeaf ≤ _ ∧
          _ < env.scan.elem.base.ctx.env.uLeaf + env.scan.elem.base.ctx.env.nLeaf then
          1 + (_ - env.scan.elem.base.ctx.env.uLeaf) else 0) = val from by
        dsimp only [val, rm]
        rw [← hspec]
        split_ifs <;> simp_all]
      exact Memory.FramedTriple.call hwb Set.Subset.rfl fun _ _ h _ =>
        Memory.FramedTriple.pure (c := 0) ⟨rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · omega
  · have hr_act := (readBitsAt_base_ft hv hact_lt (width := 1)).mono le_rfl fun _ _ h =>
      And.intro (h.1.trans ((hA a).trans (ite_eq_right haA))) h.2
    rw [show val = 0 from by
      simp only [val, rm, DynamicMatching.roundMatchOpt_eq_none_of_not_mem _ A B haA]] at hwb ⊢
    dsimp only [MinimapBaseSubEnv.mm, MinimapBaseSubEnv.rep] at hr_el hr_act hwb ⊢
    framed_triple [hr_el, hr_act, (by decide : (0 : ℕ) ≠ 1)]
    · simp only [pure_bind]
      exact Memory.FramedTriple.call hwb Set.Subset.rfl fun _ _ h _ =>
        Memory.FramedTriple.pure (c := 0) ⟨rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · omega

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
  dsimp only [transMatchLoopProg]
  refine Memory.FramedTriple.iterate (w := env.mm.w) (s := s) (body := transMatchStepProg)
    (safe := TransMatchStepPre) (d := (env, args)) (n := env.mm.nLeaf) (a₀ := 0)
    (c := 4 * (env.mm.uLeaf + env.mm.nLeaf) + 16) (S := env.writeRegion)
    (fun k r t => r = k ∧ Memory.WellFormed env.mm.w t ∧ t.frontier = s.frontier ∧
      (∀ j : Fin env.mm.nLeaf, j.val < k →
        readBitsAt env.mm.streamBase (env.bufOff + j.val * env.rep.slotBits)
          env.rep.slotBits env.mm.w t.mem =
          match DynamicMatching.roundMatchOpt π A B (f j).val with
          | none => 0 | some b => 1 + b.val) ∧
      (∀ off width, (off + width ≤ env.bufOff ∨ env.bufEndBit ≤ off) →
        readBitsAt env.mm.streamBase off width env.mm.w t.mem =
          readBitsAt env.mm.streamBase off width env.mm.w s.mem))
    ⟨rfl, hwf, rfl, fun j h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk r t ⟨hr, hwft, hfrt, hj, hdt⟩ _ => by
      subst r
      have hvt : env.Valid X t.frontier := hfrt.symm ▸ hv
      have ⟨hebd, hsbd, habd⟩ :=
        (⟨hv.elem_buf_disjoint, hv.scheme_buf_disjoint, hv.act_buf_disjoint⟩ : _ ∧ _ ∧ _)
      dsimp only [MinimapBaseSubEnv.mm] at hebd hsbd habd ⊢
      have hst := transMatchStepProg_ft hvt hwft hsub hrnd hk
        (preserve_elem_of_disj hv helem fun o w _ _ => hdt o w (by wram_omega))
        (env.preserve_scheme_of_disj hsch fun o w _ _ => hdt o w (by wram_omega))
        (fun u => (hdt _ _ (by
          wram_omega [show u.val < env.scan.elem.base.ctx.env.uLeaf from u.isLt])).trans (hA u))
        (fun b => (hdt _ _ (by
          dsimp only [MinimapBaseSubEnv.mm]
          wram_omega [show b.val < env.scan.elem.base.ctx.env.nLeaf from b.isLt])).trans (hB b))
        hxNew
      refine ⟨⟨X, rfl, hvt, hsub, xNew.isLt, hrnd, hk⟩, hst.mono le_rfl
        fun res t' ⟨hr', hwft', hfrt', hbuf', hdt', hreg'⟩ =>
          ⟨hr', hwft', hfrt'.trans hfrt, fun j hjk => ?_,
            fun off wid hb => (hreg' off wid hb).trans (hdt off wid hb)⟩⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with heq | hlt
      · exact (Fin.ext heq : j = ⟨k, hk⟩) ▸ hbuf'
      · rw [hdt' _ _ (Or.inl (Nat.add_assoc _ _ _ ▸
          Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt (s := env.rep.slotBits) hlt) _))]
        exact hj j hlt)
    (fun _ t ⟨_, hwft, hfrt, hj, hdt⟩ _ => ⟨hwft, hfrt, fun r => hj r r.isLt, hdt⟩)

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy

end
