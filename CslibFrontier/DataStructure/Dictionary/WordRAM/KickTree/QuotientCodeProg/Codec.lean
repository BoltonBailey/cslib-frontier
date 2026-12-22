/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.Env
import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.QuotientCodeProg.IntraNR
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Word-RAM Injective Key Quotienting and Auxiliary Hash Codecs for `k`-Kick Trees

This module defines and verifies the three parameter-free Word-RAM `Memory.Prog` evaluators
(`evalAuxKeyGenProg`, `encodeKeyGenProg`, `decodeKeyGenProg`), their specialized forms
(`evalAuxKeyProg`, `encodeKeyProg`, `decodeKeyProg`), uniform width-free `Realizes .exact`
certificates, exact `O_c(1)` memory charges, and read-only `Memory.FramedTriple` refinement
specifications against `evalAuxKey`, `encodeKey`, and `decodeKey`, supporting Sections 5.1 and
5.3 of [BenderFarachColtonKuszmaulKuszmaulLiu2022] (`arXiv:2111.00602v2`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalAuxKeyGenProg`, `encodeKeyGenProg`,
  `decodeKeyGenProg`: parameter-free `Memory.Prog` evaluators for auxiliary hashes, forward key
  quotienting, and left-inverse key reconstruction.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalAuxKeyProg`, `encodeKeyProg`,
  `decodeKeyProg`: specialized evaluators at `(c, U, w, k, n_max, base)`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_evalAuxKeyGen`,
  `realizes_encodeKeyGen`, `realizes_decodeKeyGen`, `clientState_evalAuxKeyGenProg`,
  `clientState_encodeKeyGenProg`, `clientState_decodeKeyGenProg`: uniform width-free
  (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificates and read-only state
  preservation.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.memoryCost_evalAuxKeyProg`,
  `memoryCost_encodeKeyProg`, `memoryCost_decodeKeyProg`: exact memory charges
  (`4 * singleEvalCost c`, `28 * singleEvalCost c`, `28 * singleEvalCost c`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.evalAuxKeyProg_spec`, `encodeKeyProg_spec`,
  `decodeKeyProg_spec`: read-only `Memory.FramedTriple` specifications (empty frame `∅`,
  `ValidHistory` admissibility, unchanged state, exact pure refinement).

## Implementation notes

Packed intermediate words (`inCubWord`, `pfxWord`, `inPreWord`, `uRestWord`) are kept as private
reducible `abbrev`s paired with minimal `Prop`-valued bound helpers (`inCubWord_lt`, `InPreBounds`,
`URestReconstructBounds`, `InCubRealize`, `InPreRealize`) so realization and framed-triple proofs
access every sub-bound by name without `let`-bindings in theorem statements or nested conjunction
projections. The intra-cubby 7-block Naor–Reingold loop (`QuotientCodeProg.IntraNR`) is imported
privately since none of its declarations appear in the public API signatures here.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`, Sections 5.1 and 5.3).
* [M. Naor and O. Reingold, *On the Construction of Pseudorandom Permutations: Luby–Rackoff
  Revisited*][NaorReingold1999], *J. Cryptology* 12(1):29–66, 1999.
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation,
  and High Independence*][Thorup2013], FOCS 2013, pp. 90–99 (`arXiv:1311.3121`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.HashFamily.WordRAM

attribute [local wram_arith] cubbyExp bChunk

/-! ### Private Bit-Packing Range Bounds and Realization Helpers -/

private abbrev inCubWord (fBits shCubQ fac uSlot quot : ℕ) : ℕ :=
  (fac ||| (uSlot <<< fBits)) ||| (quot <<< shCubQ)

private abbrev pfxWord (fBits fac cLocal : ℕ) : ℕ :=
  fac ||| (cLocal <<< fBits)

private abbrev inPreWord (fBits shPfxHi shPreQ fac cLocal bWrap quot : ℕ) : ℕ :=
  (pfxWord fBits fac cLocal ||| (bWrap <<< shPfxHi)) ||| (quot <<< shPreQ)

private abbrev uRestWord (sixEll uCub uSlot quot : ℕ) : ℕ :=
  (uCub ||| (uSlot <<< sixEll)) ||| (quot <<< (sixEll + sixEll))

private theorem inCubWord_lt {U w n_max fac uSlot quot : ℕ} (g : KickGeom U w n_max)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hslot : uSlot < 2 ^ cubbyExp n_max)
    (hquot : quot < 2 ^ fullQuotBits U n_max) :
    inCubWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max)
      fac uSlot quot < 2 ^ (keyBits U - cubbyExp n_max) := by
  unfold fullQuotBits bucketIndexBits at hquot
  dsimp only [inCubWord]
  fits [g.hadd_m, g.hm_le_a]

private structure InPreBounds (U n_max fac cLocal bWrap quot : ℕ) : Prop where
  pfxLt : pfxWord (SuccinctWhp.bWhp n_max) fac cLocal <
    2 ^ (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
  packedLt : inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
    (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) fac cLocal bWrap quot <
      2 ^ (keyBits U - cubbyExp n_max + 2)
  expLeKeyBits : keyBits U - cubbyExp n_max + 2 ≤ keyBits U

private theorem inPreBounds_of_geom {U w n_max fac cLocal bWrap quot : ℕ} (g : KickGeom U w n_max)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hcLocal : cLocal < cubbiesPerFac n_max)
    (hbWrap : bWrap < 2) (hquot : quot < 2 ^ fullQuotBits U n_max) :
    InPreBounds U n_max fac cLocal bWrap quot := by
  have := hcLocal.trans g.hcf_lt
  have hbWrap' : bWrap < 2 ^ 1 := hbWrap
  have := g.hell1
  unfold fullQuotBits bucketIndexBits at hquot
  constructor <;> (try dsimp only [inPreWord, pfxWord]) <;>
    first | fits [g.hadd_m, g.hm_le_a] | wram_omega [g.hadd_m, g.hm_le_a]

private structure URestReconstructBounds (U n_max uCub uSlot quot uFac : ℕ) : Prop where
  uRestLt : uRestWord (cubbyExp n_max) uCub uSlot quot < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max)
  reconstructedLt :
    uFac ||| (uRestWord (cubbyExp n_max) uCub uSlot quot <<< SuccinctWhp.bWhp n_max) < 2 ^ keyBits U

private theorem uRestReconstructBounds_of_geom {U w n_max uCub uSlot quot uFac : ℕ}
    (g : KickGeom U w n_max) (huCub : uCub < 2 ^ cubbyExp n_max)
    (huSlot : uSlot < 2 ^ cubbyExp n_max) (hquot : quot < 2 ^ fullQuotBits U n_max)
    (huFac : uFac < 2 ^ SuccinctWhp.bWhp n_max) :
    URestReconstructBounds U n_max uCub uSlot quot uFac := by
  unfold fullQuotBits bucketIndexBits at hquot
  have huRest : uRestWord (cubbyExp n_max) uCub uSlot quot <
      2 ^ (keyBits U - SuccinctWhp.bWhp n_max) := by
    dsimp only [uRestWord]
    fits [g.hadd_m, g.hm_le_a]
  exact ⟨huRest, by fits [g.hadd_m, g.hm_le_a]⟩

section WitnessRealizeHelpers

variable {w c U k n_max base : ℕ} {qenv : QEnv} {s : Memory.State}

private theorem and_maskCub_lt (hw : QuotientWitness w c U k n_max base qenv s) (x : ℕ) :
    x &&& qenv.qp.maskCub < 2 ^ cubbyExp n_max :=
  hw.qp_eq.symm ▸ Nat.and_two_pow_sub_one_lt x (cubbyExp n_max)

private theorem mod_cPerFac_lt (hw : QuotientWitness w c U k n_max base qenv s) (x : ℕ) :
    x % qenv.qp.cPerFac < cubbiesPerFac n_max :=
  hw.cPerFac_eq.symm ▸ Nat.mod_lt x hw.geom.hcf_pos

private theorem nrIntraLoopPre_of_witness (hw : QuotientWitness w c U k n_max base qenv s)
    {pfx dir sIn : ℕ} (hdir : dir < 2 ^ 64) (hpfx : pfx < 2 ^ qenv.qp.shPfxHi)
    (hsIn : sIn < 2 ^ cubbyExp n_max) :
    NrIntraLoopPre w ⟨qenv, pfx, dir, sIn, 21⟩ s :=
  ⟨⟨c, U, k, n_max, base, hw⟩, le_rfl, fits_of_lt_pow64 hw hdir, hpfx, hw.sixEll_eq.symm ▸ hsIn⟩

private theorem multiLimbPre_fac_of_witness (hw : QuotientWitness w c U k n_max base qenv s)
    {uVal : ℕ} (hu : uVal ≤ (BitPackedDoubleTabulation.hpMaskM qenv.hp <<< 1) + 1) :
    MultiLimbDoubleTabulation.MultiLimbPre w
      ⟨qenv.hp, qenv.qp.sBase0, uVal, 0, 5, qenv.qp.fBits⟩ s := by
  have g := hw.geom
  have hslot0 := hw.seedSlot (idx := 0) (by decide)
  refine ⟨by simpa only [Nat.zero_mul, Nat.add_zero] using hslot0.hashEnv,
    by simpa only [Nat.zero_mul, Nat.add_zero] using hslot0.alphaLe, hu, ?_, ?_, ?_⟩ <;>
    rw [hw.hqenv] <;>
    dsimp only [mkQEnv, mkQuotientParams, BitPackedDoubleTabulation.hpPowB_mk,
      BitPackedDoubleTabulation.hpBChar_mk]
  · have := g.hm_lt_w
    wram_omega
  · have := g.bChar_ge_16
    exact (by decide : 0 + 5 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (by omega))
  · have : w - 1 < 2 ^ (w - 1) := Nat.lt_two_pow_self
    fits [g.h4b, g.hm_ge, g.hm_lt_w]

private theorem clientResult_evalMultiLimbFac_lt {uRest : ℕ}
    (hw : QuotientWitness w c U k n_max base qenv s) :
    (Memory.spec 0).clientResult s (MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨qenv.hp, qenv.qp.sBase0, uRest, 0, 5, qenv.qp.fBits⟩) < 2 ^ SuccinctWhp.bWhp n_max :=
  hw.fBits_eq ▸ MultiLimbDoubleTabulation.clientResult_evalMultiLimbGenProg_lt (by
    rw [hw.hqenv, mkQEnv_hp, BitPackedDoubleTabulation.hpMaskB_mk,
      BitPackedDoubleTabulation.hpBChar_mk])

private theorem add_lt_two_pow_of_cubby {x y : ℕ} (g : KickGeom U w n_max)
    (hx : x ≤ 2 ^ (cubbyExp n_max + 1)) (hy : y < 2 ^ (cubbyExp n_max + 1)) : x + y < 2 ^ w := by
  have : 2 ^ (cubbyExp n_max + 2) = 2 ^ (cubbyExp n_max + 1) * 2 := Nat.pow_succ _ _
  have := g.hadd_m
  have := g.hell1
  have := g.hm_lt_w
  exact (by omega : x + y < 2 ^ (cubbyExp n_max + 2)).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two (by wram_omega))

private theorem sBase1_sBase2_fits (hw : QuotientWitness w c U k n_max base qenv s) :
    Fits w (qenv.qp.sBase0 + qenv.qp.sStride) ∧
    Fits w (qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride) :=
  ⟨by simpa only [one_mul] using (hw.seedSlot (idx := 1) (by decide)).baseFits,
    by simpa only [two_mul, add_assoc] using (hw.seedSlot (idx := 2) (by decide)).baseFits⟩

private structure InCubRealize (w : ℕ) (qenv : QEnv) (s : Memory.State)
    (fac uSlot quot : ℕ) : Prop where
  packedFits : Fits w (inCubWord qenv.qp.fBits qenv.qp.shCubQ fac uSlot quot)
  evalPre : BitPackedDoubleTabulation.EvalGenPre w
    (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride, 0),
      inCubWord qenv.qp.fBits qenv.qp.shCubQ fac uSlot quot)) s

private theorem inCubRealize_of_witness {fac uSlot quot : ℕ}
    (hw : QuotientWitness w c U k n_max base qenv s)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (huSlot : uSlot < 2 ^ cubbyExp n_max)
    (hquot : quot < 2 ^ fullQuotBits U n_max) :
    InCubRealize w qenv s fac uSlot quot := by
  have hlt := inCubWord_lt hw.geom hfac huSlot hquot
  refine ⟨?_, (Nat.one_mul qenv.qp.sStride).symm ▸
    evalGenPre_of_witness hw (idx := 1) (by decide) (by decide) ?_⟩ <;>
    rw [hw.qp_eq]
  · exact fits_of_lt_keyBits hw hlt (Nat.sub_le _ _)
  · exact le_maskM_of_lt_keyBits hw hlt (Nat.sub_le _ _)

private structure InPreRealize (w : ℕ) (qenv : QEnv) (s : Memory.State)
    (fac cLocal bWrap quot : ℕ) : Prop where
  pfxLt : pfxWord qenv.qp.fBits fac cLocal < 2 ^ qenv.qp.shPfxHi
  pfxFits : Fits w (pfxWord qenv.qp.fBits fac cLocal)
  packedFits : Fits w
    (inPreWord qenv.qp.fBits qenv.qp.shPfxHi qenv.qp.shPreQ fac cLocal bWrap quot)
  evalPre : BitPackedDoubleTabulation.EvalGenPre w
    (qenv.hp, ((qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride, 0),
      inPreWord qenv.qp.fBits qenv.qp.shPfxHi qenv.qp.shPreQ fac cLocal bWrap quot)) s

private theorem inPreRealize_of_witness {fac cLocal bWrap quot : ℕ}
    (hw : QuotientWitness w c U k n_max base qenv s)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hcLocal : cLocal < cubbiesPerFac n_max)
    (hbWrap : bWrap < 2) (hquot : quot < 2 ^ fullQuotBits U n_max) :
    InPreRealize w qenv s fac cLocal bWrap quot := by
  have hpre := inPreBounds_of_geom hw.geom hfac hcLocal hbWrap hquot
  refine ⟨?_, ?_, ?_, (show qenv.qp.sBase0 + qenv.qp.sStride + qenv.qp.sStride =
      qenv.qp.sBase0 + 2 * qenv.qp.sStride by ring) ▸
      evalGenPre_of_witness hw (idx := 2) (by decide) (by decide) ?_⟩ <;>
    rw [hw.qp_eq]
  · exact hpre.pfxLt
  · exact fits_of_lt_keyBits hw hpre.pfxLt hw.geom.shPfxHi_le_keyBits
  · exact fits_of_lt_keyBits hw hpre.packedLt hpre.expLeKeyBits
  · exact le_maskM_of_lt_keyBits hw hpre.packedLt hpre.expLeKeyBits

end WitnessRealizeHelpers

/-! ### Auxiliary Hash Compilation (`evalAuxKeyGenProg`, `evalAuxKeyProg`) -/

/-- Parameter-free `Memory.Prog` auxiliary hash evaluator `uVal ↦ AuxKeyHashes`. -/
def evalAuxKeyGenProg : QEnv × ℕ → Memory.Prog AuxKeyHashes
  | (qenv, uVal) => do
    let hp := qenv.hp
    let qp := qenv.qp
    let c24 ← pure 24
    let sBase24 ← pure (qp.sBase0 + c24 * qp.sStride)
    let c0 ← pure 0
    let r0 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c0), uVal))
    let c1 ← pure 1
    let r1 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c1), uVal))
    let c2 ← pure 2
    let r2 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c2), uVal))
    let c3 ← pure 3
    let r3 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase24, c3), uVal))
    pure ⟨r0 &&& qp.maskCap, r1 &&& qp.maskCub, r2 &&& qp.maskBChunk, r3⟩

/-- `evalAuxKeyGenProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_evalAuxKeyGenProg (d : QEnv × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (evalAuxKeyGenProg d) = s := by
  simp only [evalAuxKeyGenProg, pure_bind, StateTransitionSpec.clientState_bind,
    BitPackedDoubleTabulation.clientState_evalGenProg, StateTransitionSpec.clientState_pure]

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for
`evalAuxKeyGenProg` on 31 input words (`words 0..29` = `encQEnv`, `word 30` = key `uVal`) and
4 output words (`encAuxKeyHashes`). -/
theorem realizes_evalAuxKeyGen :
    Realizes .exact evalAuxKeyGenProg
      (appendWords encQEnv wordWords) encAuxKeyHashes
      EncodeKeyPre (fun _ _ => 0) := by
  unfold evalAuxKeyGenProg
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes]
  all_goals
    rcases d with ⟨qenv, uVal⟩
    obtain ⟨⟨c, U, k, n_max, base, hw⟩, hu⟩ := h
    simp only [BitPackedDoubleTabulation.clientState_evalGenProg] at hw hu ⊢
    first
    | exact fits_of_lt_pow64 hw (by decide)
    | exact (hw.seedSlot (idx := 24) (by decide)).baseFits
    | exact evalGenPre_of_witness hw (idx := 24) (by decide) (by decide) hu

/-! ### Forward Key-Quotienting Encoder (`encodeKeyGenProg`, `encodeKeyProg`) -/

/-- Parameter-free `Memory.Prog` forward injective key-quotienting encoder
`uVal ↦ EncodedKey`. -/
def encodeKeyGenProg : QEnv × ℕ → Memory.Prog EncodedKey
  | (qenv, uVal) => do
    let hp := qenv.hp
    let qp := qenv.qp
    let uRest ← pure (uVal >>> qp.fBits)
    let c0 ← pure 0
    let c5 ← pure 5
    let fMask ← MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨hp, qp.sBase0, uRest, c0, c5, qp.fBits⟩
    let fac ← pure ((uVal &&& qp.maskFac) ^^^ fMask)
    let uCub ← pure (uRest &&& qp.maskCub)
    let uRest2 ← pure (uRest >>> qp.sixEll)
    let uSlot ← pure (uRest2 &&& qp.maskCub)
    let quot ← pure (uRest2 >>> qp.sixEll)
    let sBase1 ← pure (qp.sBase0 + qp.sStride)
    let inCub ← pure ((fac ||| (uSlot <<< qp.fBits)) ||| (quot <<< qp.shCubQ))
    let raw1 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase1, c0), inCub))
    let cLocal ← pure ((uCub + raw1 % qp.cPerFac) % qp.cPerFac)
    let bWrap ← pure (uCub / qp.cPerFac)
    let sBase2 ← pure (sBase1 + qp.sStride)
    let pfx ← pure (fac ||| (cLocal <<< qp.fBits))
    let inPre ← pure ((pfx ||| (bWrap <<< qp.shPfxHi)) ||| (quot <<< qp.shPreQ))
    let raw2 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase2, c0), inPre))
    let s1 ← pure (uSlot ^^^ (raw2 &&& qp.maskCub))
    let c21 ← pure 21
    let sPref ← nrIntraLoopGenProg ⟨qenv, pfx, c0, s1, c21⟩
    pure ⟨fac, cLocal, bWrap, sPref, quot⟩

/-- `encodeKeyGenProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_encodeKeyGenProg (d : QEnv × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (encodeKeyGenProg d) = s := by
  simp only [encodeKeyGenProg, pure_bind, StateTransitionSpec.clientState_bind,
    MultiLimbDoubleTabulation.clientState_evalMultiLimbGenProg,
    BitPackedDoubleTabulation.clientState_evalGenProg, clientState_nrIntraLoopGenProg,
    StateTransitionSpec.clientState_pure]

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for
`encodeKeyGenProg` on 31 input words (`words 0..29` = `encQEnv`, `word 30` = key `uVal`) and
5 output words (`encEncodedKey`). -/
theorem realizes_encodeKeyGen :
    Realizes .exact encodeKeyGenProg
      (appendWords encQEnv wordWords) encEncodedKey
      EncodeKeyPre (fun _ _ => 0) := by
  unfold encodeKeyGenProg
  realize [MultiLimbDoubleTabulation.realizes_evalMultiLimbGen,
    BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes, realizes_nrIntraLoopGen]
  all_goals
    rcases d with ⟨qenv, uVal⟩
    obtain ⟨⟨c, U, k, n_max, base, hw⟩, hu⟩ := h
    simp only [MultiLimbDoubleTabulation.clientState_evalMultiLimbGenProg,
      BitPackedDoubleTabulation.clientState_evalGenProg] at hw hu ⊢
    have g := hw.geom
    have := g.hadd_m
    have := g.hm_le_a
    have hfac : ∀ {uR}, (uVal &&& qenv.qp.maskFac) ^^^
        (Memory.spec 0).clientResult s (MultiLimbDoubleTabulation.evalMultiLimbGenProg
          ⟨qenv.hp, qenv.qp.sBase0, uR, 0, 5, qenv.qp.fBits⟩) < 2 ^ SuccinctWhp.bWhp n_max :=
      fun {_} => Nat.xor_lt_two_pow
        (hw.qp_eq.symm ▸ Nat.and_two_pow_sub_one_lt uVal (SuccinctWhp.bWhp n_max))
        (clientResult_evalMultiLimbFac_lt hw)
    have hquot : ((uVal >>> qenv.qp.fBits) >>> qenv.qp.sixEll) >>> qenv.qp.sixEll <
        2 ^ fullQuotBits U n_max := by
      rw [hw.qp_eq]
      exact quot_lt_fullQuotBits hw.hth (lt_keyBits_of_le_maskM hw hu)
    have hbWrap : ((uVal >>> qenv.qp.fBits) &&& qenv.qp.maskCub) / qenv.qp.cPerFac < 2 := by
      have := and_maskCub_lt hw (uVal >>> qenv.qp.fBits)
      have := g.h2cf
      rw [hw.cPerFac_eq]
      exact Nat.div_lt_of_lt_mul (by omega)
    first
    | exact fits_of_lt_pow64 hw (by decide)
    | exact multiLimbPre_fac_of_witness hw ((Nat.shiftRight_le uVal qenv.qp.fBits).trans hu)
    | exact (sBase1_sBase2_fits hw).1 | exact (sBase1_sBase2_fits hw).2
    | exact fits_of_lt_keyBits hw hfac (by omega)
    | exact (inCubRealize_of_witness hw hfac (and_maskCub_lt hw _) hquot).packedFits
    | exact (inCubRealize_of_witness hw hfac (and_maskCub_lt hw _) hquot).evalPre
    | exact hw.cPerFac_eq.symm ▸ g.hcf_pos.ne'
    | exact add_lt_two_pow_of_cubby g
        ((and_maskCub_lt hw _).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ _)))
        ((mod_cPerFac_lt hw _).trans g.hcf_lt)
    | exact (inPreRealize_of_witness hw hfac (mod_cPerFac_lt hw _) hbWrap hquot).pfxFits
    | exact (inPreRealize_of_witness hw hfac (mod_cPerFac_lt hw _) hbWrap hquot).packedFits
    | exact (inPreRealize_of_witness hw hfac (mod_cPerFac_lt hw _) hbWrap hquot).evalPre
    | exact fits_of_lt_keyBits hw
        (Nat.xor_lt_two_pow (and_maskCub_lt hw _) (and_maskCub_lt hw _)) (by omega)
    | exact nrIntraLoopPre_of_witness hw (by decide)
        (inPreRealize_of_witness hw hfac (mod_cPerFac_lt hw _) hbWrap hquot).pfxLt
        (Nat.xor_lt_two_pow (and_maskCub_lt hw _) (and_maskCub_lt hw _))

/-! ### Left-Inverse Key Reconstruction (`decodeKeyGenProg`, `decodeKeyProg`) -/

/-- Parameter-free `Memory.Prog` left-inverse key reconstruction `EncodedKey ↦ ℕ`. -/
def decodeKeyGenProg : QEnv × EncodedKey → Memory.Prog ℕ
  | (qenv, ek) => do
    let hp := qenv.hp
    let qp := qenv.qp
    let pfx ← pure (ek.fac ||| (ek.cLocal <<< qp.fBits))
    let c1 ← pure 1
    let c21 ← pure 21
    let s1 ← nrIntraLoopGenProg ⟨qenv, pfx, c1, ek.sPref, c21⟩
    let sBase1 ← pure (qp.sBase0 + qp.sStride)
    let sBase2 ← pure (sBase1 + qp.sStride)
    let c0 ← pure 0
    let inPre ← pure ((pfx ||| (ek.bWrap <<< qp.shPfxHi)) ||| (ek.quot <<< qp.shPreQ))
    let raw2 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase2, c0), inPre))
    let uSlot ← pure (s1 ^^^ (raw2 &&& qp.maskCub))
    let inCub ← pure ((ek.fac ||| (uSlot <<< qp.fBits)) ||| (ek.quot <<< qp.shCubQ))
    let raw1 ← BitPackedDoubleTabulation.evalGenProg (hp, ((sBase1, c0), inCub))
    let rShift ← pure (raw1 % qp.cPerFac)
    let modLocal ← pure ((ek.cLocal + qp.cPerFac - rShift) % qp.cPerFac)
    let uCub ← pure ((ek.bWrap * qp.cPerFac + modLocal) &&& qp.maskCub)
    let uRest ← pure
      ((uCub ||| (uSlot <<< qp.sixEll)) ||| (ek.quot <<< (qp.sixEll + qp.sixEll)))
    let c5 ← pure 5
    let fMask ← MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨hp, qp.sBase0, uRest, c0, c5, qp.fBits⟩
    pure ((ek.fac ^^^ fMask) ||| (uRest <<< qp.fBits))

/-- `decodeKeyGenProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_decodeKeyGenProg (d : QEnv × EncodedKey) (s : Memory.State) :
    (Memory.spec 0).clientState s (decodeKeyGenProg d) = s := by
  simp only [decodeKeyGenProg, pure_bind, StateTransitionSpec.clientState_bind,
    clientState_nrIntraLoopGenProg, BitPackedDoubleTabulation.clientState_evalGenProg,
    MultiLimbDoubleTabulation.clientState_evalMultiLimbGenProg,
    StateTransitionSpec.clientState_pure]

/-- Uniform width-free (`¬ReadsWidth`, zero auxiliary local work) `Realizes .exact` certificate for
`decodeKeyGenProg` on 35 input words (`words 0..29` = `encQEnv`, `words 30..34` = `encEncodedKey`)
and 1 output word (`wordWords`). -/
theorem realizes_decodeKeyGen :
    Realizes .exact decodeKeyGenProg
      (appendWords encQEnv encEncodedKey) wordWords
      DecodeKeyPre (fun _ _ => 0) := by
  unfold decodeKeyGenProg
  realize [realizes_nrIntraLoopGen, BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes,
    MultiLimbDoubleTabulation.realizes_evalMultiLimbGen]
  all_goals
    rcases d with ⟨qenv, ek⟩
    obtain ⟨c, U, k, n_max, base, hw, hfac, hcLocal, hbWrap, hsPref, hquot⟩ := h
    simp only [clientState_nrIntraLoopGenProg,
      BitPackedDoubleTabulation.clientState_evalGenProg] at hw hfac hcLocal hbWrap hsPref hquot ⊢
    have g := hw.geom
    have := g.hadd_m
    have := g.hm_le_a
    have := g.hm_lt_w
    have hpre := inPreRealize_of_witness hw hfac hcLocal hbWrap hquot
    have hnrPre := nrIntraLoopPre_of_witness hw (by decide : 1 < 2 ^ 64) hpre.pfxLt hsPref
    have huSlot : ∀ {r2},
        (Memory.spec 0).clientResult s
          (nrIntraLoopGenProg ⟨qenv, pfxWord qenv.qp.fBits ek.fac ek.cLocal, 1, ek.sPref, 21⟩) ^^^
          (r2 &&& qenv.qp.maskCub) < 2 ^ cubbyExp n_max := fun {_} =>
      Nat.xor_lt_two_pow (hw.sixEll_eq ▸ clientResult_nrIntraLoopGenProg_lt hnrPre)
        (and_maskCub_lt hw _)
    have hrec : ∀ {uC uS uF}, uC < 2 ^ cubbyExp n_max → uS < 2 ^ cubbyExp n_max →
        uF < 2 ^ SuccinctWhp.bWhp n_max →
        uRestWord qenv.qp.sixEll uC uS ek.quot < 2 ^ (keyBits U - SuccinctWhp.bWhp n_max) ∧
        uF ||| (uRestWord qenv.qp.sixEll uC uS ek.quot <<< qenv.qp.fBits) < 2 ^ keyBits U := by
      intro uC uS uF hC hS hF
      rw [hw.fBits_eq, hw.sixEll_eq]
      have hr := uRestReconstructBounds_of_geom g hC hS hquot hF
      exact ⟨hr.uRestLt, hr.reconstructedLt⟩
    first
    | exact fits_of_lt_pow64 hw (by decide)
    | exact hnrPre | exact (sBase1_sBase2_fits hw).1 | exact (sBase1_sBase2_fits hw).2
    | exact hpre.pfxFits | exact hpre.packedFits | exact hpre.evalPre
    | exact fits_of_lt_keyBits hw huSlot (by omega)
    | exact (inCubRealize_of_witness hw hfac huSlot hquot).packedFits
    | exact (inCubRealize_of_witness hw hfac huSlot hquot).evalPre
    | exact hw.cPerFac_eq.symm ▸ g.hcf_pos.ne'
    | exact hw.cPerFac_eq.symm ▸ (Nat.mod_lt _ g.hcf_pos).le.trans (Nat.le_add_left _ _)
    | exact add_lt_two_pow_of_cubby g (hcLocal.trans g.hcf_lt).le (hw.cPerFac_eq ▸ g.hcf_lt)
    | exact add_lt_two_pow_of_cubby g
        (hw.cPerFac_eq.symm ▸
          ((Nat.mul_le_mul_right _ (by omega : ek.bWrap ≤ 1)).trans_eq
            (one_mul _)).trans g.hcf_lt.le)
        ((mod_cPerFac_lt hw _).trans g.hcf_lt)
    | exact hw.sixEll_eq.symm ▸
        (by omega : cubbyExp n_max + cubbyExp n_max < w).trans Nat.lt_two_pow_self
    | exact fits_of_lt_keyBits hw (hrec (and_maskCub_lt hw _) huSlot hfac).1 (Nat.sub_le _ _)
    | exact multiLimbPre_fac_of_witness hw
        (le_maskM_of_lt_keyBits hw (hrec (and_maskCub_lt hw _) huSlot hfac).1 (Nat.sub_le _ _))
    | exact fits_of_lt_keyBits hw
        (hrec (and_maskCub_lt hw _) huSlot
          (Nat.xor_lt_two_pow hfac (clientResult_evalMultiLimbFac_lt hw))).2 le_rfl

/-! ### Specialized Evaluators and Exact Memory Charges -/

/-- Specialized `Memory.Prog` auxiliary hash evaluator at `(c, U, w, k, n_max, base, uVal)`. -/
abbrev evalAuxKeyProg (c U w k n_max base uVal : ℕ) : Memory.Prog AuxKeyHashes :=
  evalAuxKeyGenProg (mkQEnv c U w k n_max base, uVal)

/-- Specialized `Memory.Prog` forward key-quotienting evaluator at
`(c, U, w, k, n_max, base, uVal)`. -/
abbrev encodeKeyProg (c U w k n_max base uVal : ℕ) : Memory.Prog EncodedKey :=
  encodeKeyGenProg (mkQEnv c U w k n_max base, uVal)

/-- Specialized `Memory.Prog` left-inverse key reconstruction at `(c, U, w, k, n_max, base, ek)`. -/
abbrev decodeKeyProg (c U w k n_max base : ℕ) (ek : EncodedKey) : Memory.Prog ℕ :=
  decodeKeyGenProg (mkQEnv c U w k n_max base, ek)

private theorem memoryCost_evalMultiLimb_mkQEnv (c U w k n_max base sBase uVal sStart L sOut : ℕ)
    (s : Memory.State) :
    memoryCost (MultiLimbDoubleTabulation.evalMultiLimbGenProg
      ⟨(mkQEnv c U w k n_max base).hp, sBase, uVal, sStart, L, sOut⟩) s =
      L * singleEvalCost c :=
  MultiLimbDoubleTabulation.memoryCost_evalMultiLimbProg w (SuccinctWhp.w0Whp U)
    (redBitsKick c n_max) (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max)
    sBase uVal sStart L sOut s

/-- Exact memory charge of `evalAuxKeyProg`: `4 * singleEvalCost c` (`O_c(1)`). -/
theorem memoryCost_evalAuxKeyProg (c U w k n_max base uVal : ℕ) (s : Memory.State) :
    memoryCost (evalAuxKeyProg c U w k n_max base uVal) s = 4 * singleEvalCost c := by
  simp only [evalAuxKeyProg, evalAuxKeyGenProg, pure_bind, memoryCost_bind',
    memoryCost_evalGen_mkQEnv, memoryCost_pure]
  ring

/-- Exact memory charge of `encodeKeyProg`: `28 * singleEvalCost c` (`O_c(1)`). -/
theorem memoryCost_encodeKeyProg (c U w k n_max base uVal : ℕ) (s : Memory.State) :
    memoryCost (encodeKeyProg c U w k n_max base uVal) s = 28 * singleEvalCost c := by
  simp only [encodeKeyProg, encodeKeyGenProg, pure_bind, memoryCost_bind', memoryCost_pure,
    memoryCost_evalGen_mkQEnv, memoryCost_nrIntraLoop_mkQEnv, memoryCost_evalMultiLimb_mkQEnv]
  ring

/-- Exact memory charge of `decodeKeyProg`: `28 * singleEvalCost c` (`O_c(1)`). -/
theorem memoryCost_decodeKeyProg (c U w k n_max base : ℕ) (ek : EncodedKey) (s : Memory.State) :
    memoryCost (decodeKeyProg c U w k n_max base ek) s = 28 * singleEvalCost c := by
  simp only [decodeKeyProg, decodeKeyGenProg, pure_bind, memoryCost_bind', memoryCost_pure,
    memoryCost_evalGen_mkQEnv, memoryCost_nrIntraLoop_mkQEnv, memoryCost_evalMultiLimb_mkQEnv]
  ring

/-! ### Read-Only Framed-Triple Specifications -/

section FramedSpecs

variable {c U w k n_max base : ℕ} {θ : KickSeedPrefix c U n_max 32} {s : Memory.State}

private abbrev ReadOnlyTriple {α : Type} (w : ℕ) (s : Memory.State) (p : Memory.Prog α)
    (cost : ℕ) (v : α) : Prop :=
  Memory.FramedTriple w s p cost ∅ fun r t => r = v ∧ t = s

private theorem evalFac_framedTriple {xWord : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hx : xWord < 2 ^ keyBits U) :
    ReadOnlyTriple w s
      (MultiLimbDoubleTabulation.evalMultiLimbGenProg
        ⟨BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          base + headerWords, xWord, 0, 5, SuccinctWhp.bWhp n_max⟩)
      (5 * singleEvalCost c) (evalFacSeed c U n_max θ xWord) := by
  have hx_w0 : xWord < 2 ^ SuccinctWhp.w0Whp U := hw.geom.hmax_a.symm ▸ hx
  have hml := multiLimbPre_fac_of_witness hw (le_maskM_of_lt_keyBits hw hx le_rfl)
  simp only [mkQEnv_hp, mkQEnv_qp, mkQuotientParams] at hml
  have hs5 : 5 ≤ 2 ^ SuccinctWhp.bCharWhp n_max := by
    have := hml.saltsLe
    dsimp only [BitPackedDoubleTabulation.hpPowB_mk] at this
    omega
  have hft := MultiLimbDoubleTabulation.evalMultiLimbProg_spec
    (U := 2 ^ SuccinctWhp.w0Whp U) (R := redBitsKick c n_max)
    (sStart := 0) (L := 5) (sOut := SuccinctWhp.bWhp n_max) (SuccinctWhp.w0Whp_pos U)
    (by simpa only [seedBase, Fin.val_zero, Nat.zero_mul, Nat.add_zero] using hrep 0)
    ⟨xWord, hx_w0⟩ hml
    (by simpa only [seedBase, seedSpace, Nat.zero_mul, Nat.add_zero] using
      seed_in_frontier hfr (idx := 0) (by decide))
  exact hft.mono le_rfl fun r t ⟨hr, ht⟩ =>
    ⟨by simp only [hr, evalFacSeed, dite_eq_left hs5, Nat.mod_eq_of_lt hx_w0], ht⟩

private theorem evalSeed1_framedTriple {fac uSlot quot : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (huSlot : uSlot < 2 ^ cubbyExp n_max)
    (hquot : quot < 2 ^ fullQuotBits U n_max) :
    ReadOnlyTriple w s
      (BitPackedDoubleTabulation.evalGenProg
        (BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          ((base + headerWords + seedSpace c w n_max, 0),
            inCubWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max)
              fac uSlot quot)))
      (singleEvalCost c)
      (evalSingleSeed c U n_max 1 θ 0
        (inCubWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max)
          fac uSlot quot)
        (SuccinctWhp.bCharWhp n_max)) := by
  simpa only [Fin.val_one, one_mul] using evalGen_framedTriple (idx := 1) (salt := 0) hw hrep hfr
    (Nat.two_pow_pos _) ((inCubWord_lt hw.geom hfac huSlot hquot).trans_le
      (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))

private theorem evalSeed2_framedTriple {fac cLocal bWrap quot : ℕ}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hfac : fac < 2 ^ SuccinctWhp.bWhp n_max) (hcLocal : cLocal < cubbiesPerFac n_max)
    (hbWrap : bWrap < 2) (hquot : quot < 2 ^ fullQuotBits U n_max) :
    ReadOnlyTriple w s
      (BitPackedDoubleTabulation.evalGenProg
        (BitPackedDoubleTabulation.mkHashParams w (SuccinctWhp.w0Whp U) (redBitsKick c n_max)
          (cTabKick c) (dTabKick c) (SuccinctWhp.bCharWhp n_max) (SuccinctWhp.bCharWhp n_max),
          ((base + headerWords + seedSpace c w n_max + seedSpace c w n_max, 0),
            inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
              (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) fac cLocal bWrap quot)))
      (singleEvalCost c)
      (evalSingleSeed c U n_max 2 θ 0
        (inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
          (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) fac cLocal bWrap quot)
        (SuccinctWhp.bCharWhp n_max)) := by
  have hpre := inPreBounds_of_geom hw.geom hfac hcLocal hbWrap hquot
  simpa only [Fin.val_two, two_mul, add_assoc] using
    evalGen_framedTriple (idx := 2) (salt := 0) hw hrep hfr (Nat.two_pow_pos _)
      (hpre.packedLt.trans_le (Nat.pow_le_pow_right two_pos hpre.expLeKeyBits))

private theorem framedTriple_seq4 {α₁ α₂ α₃ α₄ β : Type}
    {p₁ : Memory.Prog α₁} {p₂ : α₁ → Memory.Prog α₂} {p₃ : α₁ → α₂ → Memory.Prog α₃}
    {p₄ : α₁ → α₂ → α₃ → Memory.Prog α₄} {out : α₁ → α₂ → α₃ → α₄ → β}
    {c₁ c₂ c₃ c₄ cTot : ℕ} {v₁ : α₁} {v₂ : α₂} {v₃ : α₃} {v₄ : α₄} {vOut : β}
    (h₁ : ReadOnlyTriple w s p₁ c₁ v₁)
    (h₂ : ReadOnlyTriple w s (p₂ v₁) c₂ v₂)
    (h₃ : ReadOnlyTriple w s (p₃ v₁ v₂) c₃ v₃)
    (h₄ : ReadOnlyTriple w s (p₄ v₁ v₂ v₃) c₄ v₄)
    (hcost : c₁ + (c₂ + (c₃ + (c₄ + 0))) ≤ cTot)
    (hout : out v₁ v₂ v₃ v₄ = vOut) :
    ReadOnlyTriple w s
      (p₁ >>= fun x₁ => p₂ x₁ >>= fun x₂ => p₃ x₁ x₂ >>= fun x₃ =>
        p₄ x₁ x₂ x₃ >>= fun x₄ => pure (out x₁ x₂ x₃ x₄))
      cTot vOut := by
  unfold ReadOnlyTriple at *
  framed_triple

private theorem evalSeed2_and_mask (g : KickGeom U w n_max)
    (θ : KickSeedPrefix c U n_max 32) (inPre : ℕ) :
    evalSingleSeed c U n_max 2 θ 0 inPre (SuccinctWhp.bCharWhp n_max) &&&
      (cubbySize n_max - 1) = evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max) := by
  have := g.h640
  exact evalSingleSeed_and_mask (by wram_omega)

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, unchanged state,
memory charge `4 * singleEvalCost c`, and exact pure refinement against `evalAuxKey`) for
`evalAuxKeyProg`. -/
theorem evalAuxKeyProg_spec
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier) (u : Fin U) :
    Memory.FramedTriple w s (evalAuxKeyProg c U w k n_max base u.val)
      (4 * singleEvalCost c) ∅ fun r t => r = evalAuxKey c U k n_max θ u ∧ t = s := by
  have hu : u.val < 2 ^ keyBits U := u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
  have := hw.geom.h640
  have := hw.geom.hm_ge
  have hs_lt : ∀ {salt}, salt < 4 → salt < 2 ^ SuccinctWhp.bCharWhp n_max := fun hs =>
    (hs.trans (by decide : 4 < 2 ^ 16)).trans_le (Nat.pow_le_pow_right two_pos hw.geom.bChar_ge_16)
  simp only [evalAuxKeyProg, evalAuxKeyGenProg, pure_bind, mkQEnv_hp, mkQEnv_qp, mkQuotientParams]
  refine framedTriple_seq4
    (evalGen_framedTriple (idx := 24) (salt := 0) hw hrep hfr (hs_lt (by decide)) hu)
    (evalGen_framedTriple (idx := 24) (salt := 1) hw hrep hfr (hs_lt (by decide)) hu)
    (evalGen_framedTriple (idx := 24) (salt := 2) hw hrep hfr (hs_lt (by decide)) hu)
    (evalGen_framedTriple (idx := 24) (salt := 3) hw hrep hfr (hs_lt (by decide)) hu) (by omega) ?_
  unfold evalAuxKey
  congr 1
  · exact evalSingleSeed_and_mask ((cubbyCapBits_le_cubbyExp k n_max).trans (by wram_omega))
  · exact evalSingleSeed_and_mask (by wram_omega)
  · exact evalSingleSeed_and_mask (by wram_omega)

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, unchanged state,
memory charge `28 * singleEvalCost c`, and exact pure refinement against `encodeKey`) for
`encodeKeyProg`. -/
theorem encodeKeyProg_spec
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier) (u : Fin U) :
    Memory.FramedTriple w s (encodeKeyProg c U w k n_max base u.val)
      (28 * singleEvalCost c) ∅ fun r t => r = encodeKey c U n_max θ u ∧ t = s := by
  have hu : u.val < 2 ^ keyBits U := u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
  let ek := encodeKey c U n_max θ u
  obtain ⟨hfac_lt, hcLoc, hbWrap_lt, _, hquot_lt⟩ := valid_encodeKey hw.hth θ u
  let uSlot := ((u.val >>> SuccinctWhp.bWhp n_max) >>> cubbyExp n_max) &&& (cubbySize n_max - 1)
  let inPre := inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
    (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) ek.fac ek.cLocal ek.bWrap ek.quot
  have hs1_lt : uSlot ^^^ evalSingleSeed c U n_max 2 θ 0 inPre (cubbyExp n_max) < cubbySize n_max :=
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (Nat.and_two_pow_sub_one_lt _ _)
  have hnrFt := nrIntraLoop_framedTriple (dir := 0) hw hrep hfr
    (inPreBounds_of_geom hw.geom hfac_lt hcLoc hbWrap_lt hquot_lt).pfxLt ⟨_, hs1_lt⟩
  simp only [↓reduceIte, ← evalSeed2_and_mask hw.geom θ inPre] at hnrFt
  simp only [encodeKeyProg, encodeKeyGenProg, pure_bind, mkQEnv_hp, mkQEnv_qp, mkQuotientParams]
  refine framedTriple_seq4
    (evalFac_framedTriple hw hrep hfr ((Nat.shiftRight_le u.val _).trans_lt hu))
    (evalSeed1_framedTriple hw hrep hfr hfac_lt (Nat.and_two_pow_sub_one_lt _ _) hquot_lt)
    (evalSeed2_framedTriple hw hrep hfr hfac_lt hcLoc hbWrap_lt hquot_lt)
    hnrFt (by omega) ?_
  unfold encodeKey
  congr 1
  refine congrArg (fun x => (intraNREquiv c U n_max θ _ x).val) (Fin.ext ?_)
  simp only [evalSeed2_and_mask hw.geom θ inPre]
  exact (Nat.mod_eq_of_lt hs1_lt).symm

/-- Read-only `Memory.FramedTriple` specification (empty frame `∅`, admissibility, unchanged state,
memory charge `28 * singleEvalCost c`, and exact pure refinement against `decodeKey`) for
`decodeKeyProg`. -/
theorem decodeKeyProg_spec {ek : EncodedKey}
    (hw : QuotientWitness w c U k n_max base (mkQEnv c U w k n_max base) s)
    (hrep : SeedPrefixRep base c U w n_max 32 θ s.mem)
    (hfr : base + headerWords + 32 * seedSpace c w n_max ≤ s.frontier)
    (hval : ek.Valid U n_max) :
    Memory.FramedTriple w s (decodeKeyProg c U w k n_max base ek)
      (28 * singleEvalCost c) ∅ fun r t => r = decodeKey c U n_max θ ek ∧ t = s := by
  obtain ⟨hfac_lt, hcLocal_lt, hbWrap_lt, hsPref_lt, hquot_lt⟩ := hval
  let pfx := pfxWord (SuccinctWhp.bWhp n_max) ek.fac ek.cLocal
  have hnrFt := nrIntraLoop_framedTriple (dir := 1) hw hrep hfr
    (inPreBounds_of_geom hw.geom hfac_lt hcLocal_lt hbWrap_lt hquot_lt).pfxLt ⟨ek.sPref, hsPref_lt⟩
  simp only [one_ne_zero, ↓reduceIte] at hnrFt
  let inPre := inPreWord (SuccinctWhp.bWhp n_max) (SuccinctWhp.bWhp n_max + cubbyExp n_max + 1)
    (SuccinctWhp.bWhp n_max + cubbyExp n_max + 2) ek.fac ek.cLocal ek.bWrap ek.quot
  let uSlot := ((intraNREquiv c U n_max θ pfx).symm ⟨ek.sPref, hsPref_lt⟩).val ^^^
    (evalSingleSeed c U n_max 2 θ 0 inPre (SuccinctWhp.bCharWhp n_max) &&& (cubbySize n_max - 1))
  have huSlot_lt : uSlot < 2 ^ cubbyExp n_max := Nat.xor_lt_two_pow
    ((intraNREquiv c U n_max θ pfx).symm ⟨ek.sPref, hsPref_lt⟩).isLt
    (Nat.and_two_pow_sub_one_lt _ _)
  simp only [decodeKeyProg, decodeKeyGenProg, pure_bind, mkQEnv_hp, mkQEnv_qp, mkQuotientParams]
  refine framedTriple_seq4 hnrFt
    (evalSeed2_framedTriple hw hrep hfr hfac_lt hcLocal_lt hbWrap_lt hquot_lt)
    (evalSeed1_framedTriple hw hrep hfr hfac_lt huSlot_lt hquot_lt)
    (evalFac_framedTriple hw hrep hfr
      ((uRestReconstructBounds_of_geom hw.geom (Nat.and_two_pow_sub_one_lt _ _)
        huSlot_lt hquot_lt hfac_lt).uRestLt.trans_le
        (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))) (by omega) ?_
  simp only [decodeKey, inPreWord, pfxWord, inCubWord, Nat.mod_eq_of_lt hsPref_lt,
    evalSeed2_and_mask hw.geom θ]

end FramedSpecs

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
