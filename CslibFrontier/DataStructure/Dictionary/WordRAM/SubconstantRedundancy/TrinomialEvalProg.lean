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
public import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Equiv
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
public import CslibFrontier.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise.Horner
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.Probability.KWiseIndependent.Trinomial
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.StrideOmega

/-!
# Bitstream-Backed Trinomial Evaluator on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Connects the arbitrary-offset bitstream view (`Bitstream`), the bit-packed
Four-Russians `clmul` table (`ClmulTabProg`), and the shared parameterized trinomial-field Horner
engine (`RuntimeReducedKWise.Horner`) to `trinomialPolyHash`:

1. **Bitstream trinomial seed extraction (`trinomialBitsEquiv`, `extractTrinomialSeed`)**:
   identifies a `k_deg * (2 * 3 ^ t_step)`-bit bitstream slice with
   `Fin k_deg → Fin (2 ^ (2 * 3 ^ t_step))`, proving exact agreement with `extractBits` and
   word-range framing.
2. **Word-RAM trinomial evaluator (`evalTrinomialGenProg`)**: instantiates the shared Horner step
   engine (`hornerStepProg`, `hornerLoopProg_framedTriple`, `realizes_hornerLoopProg`) with
   `BitPackedArray` scratch/table accessors and `Bitstream.readBitsAtGenProg` seed-limb reads,
   producing `Memory.FramedTriple` (`evalTrinomialGenProg_framedTriple`) and parameter-free
   `Realizes .exact` (`realizes_evalTrinomialGen`) certificates.

## Main definitions

* `TrinomialEvalParams`, `encTrinomialEvalParams`, `TrinomialParamsValid`, `triScratchSet`,
  `triStreamSet`, `triClmulSet`: minimal 10-word runtime parameter bundle, structured validity
  invariant, and scratch/stream/table footprints.
* `trinomialBitsEquiv`, `extractTrinomialSeed`: bitstream-to-polynomial-seed bijection and
  limb-packed extractor.
* `evalTrinomialGenProg`, `EvalTrinomialPre`, `trinomialEvalCost`: parameter-free evaluator, entry
  domain, and `O(kDeg * halfLimbs ^ 2)` operation bound.

## Main results

* `triScratch_disjoint_stream`, `triScratch_disjoint_clmul`,
  `TrinomialParamsValid.clmulTabRep_of_modifies`: footprint disjointness and disjoint-write `clmul`
  table invariance.
* `extractTrinomialSeed_eq_trinomialBitsEquiv`, `extractTrinomialSeed_congr`,
  `extractTrinomialSeed_of_modifies`: seed extraction laws.
* `evalTrinomialGenProg_framedTriple`, `realizes_evalTrinomialGen`: exact trinomial evaluation and
  parameter-free `Realizes .exact` certification.

## References

* [LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.HashFamily.WordRAM.RuntimeReducedKWise
open Cslib.Probability

/-! ## Section 1: Parameter record and validity for `evalTrinomialGenProg` -/

/-- Minimal 10-word runtime parameters for bitstream-backed `trinomialPolyHash` evaluation.
Drops redundant `maskC` (`= 2 ^ cEff - 1`), computed on demand via `(1 <<< cEff) - 1` since
`0 < cEff ≤ bTri` and `2 * bTri < w` ensure `cEff < w`. -/
structure TrinomialEvalParams where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the `kDeg * (2 * 3 ^ t_step)`-bit seed in `streamBase`. -/
  seedBitOff : ℕ
  /-- Base word address of the bit-packed Four-Russians `clmul` table. -/
  clmulBase : ℕ
  /-- Four-Russians chunk bit-width `bTri` (`2 * bTri < w`). -/
  bTri : ℕ
  /-- Base word address of the `6 * halfLimbs`-limb scratch array (`cEff`-bit packed). -/
  scratchBase : ℕ
  /-- Effective limb width `cEff ≤ bTri`. -/
  cEff : ℕ
  /-- Half-field limb count `L₀` (`2 * L₀ * cEff = 2 * 3 ^ t_step`). -/
  halfLimbs : ℕ
  /-- Polynomial degree bound `kDeg`. -/
  kDeg : ℕ
  /-- Output bit-width `sOut < w`. -/
  sOut : ℕ
  deriving DecidableEq

/-- Faithful 10-word register encoding of `TrinomialEvalParams`. -/
word_enc_structure encTrinomialEvalParams : TrinomialEvalParams where
  w : wordWords, streamBase : wordWords, seedBitOff : wordWords,
  clmulBase : wordWords, bTri : wordWords, scratchBase : wordWords,
  cEff : wordWords, halfLimbs : wordWords, kDeg : wordWords, sOut : wordWords

instance : WordEncoding TrinomialEvalParams := ⟨10, encTrinomialEvalParams⟩

/-- Well-formed parameter bundle for `TrinomialEvalParams` against state `s`. -/
structure TrinomialParamsValid (w totalBits t_step : ℕ)
    (tp : TrinomialEvalParams) (s : Memory.State) : Prop where
  w_eq : tp.w = w
  w_pos : 0 < w
  cEff_pos : 0 < tp.cEff
  cEff_le_bTri : tp.cEff ≤ tp.bTri
  two_bTri_lt_w : 2 * tp.bTri < w
  halfLimbs_pos : 0 < tp.halfLimbs
  halfLimbs_mul_cEff : tp.halfLimbs * tp.cEff = 3 ^ t_step
  fits_six_halfLimbs : Fits w (6 * tp.halfLimbs)
  fits_kDeg : Fits w tp.kDeg
  sOut_lt_w : tp.sOut < w
  seed_end_le : tp.seedBitOff + tp.kDeg * (2 * 3 ^ t_step) ≤ totalBits
  fits_totalBits : Fits w totalBits
  stream_le_frontier : tp.streamBase + packedWords totalBits 1 w ≤ s.frontier
  fits_stream_end : Fits w (tp.streamBase + packedWords totalBits 1 w)
  clmul_le_frontier : tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ s.frontier
  fits_clmul_end : Fits w (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w)
  scratch_le_frontier : tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s.frontier
  fits_scratch_end : Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w)
  stream_disjoint_scratch :
    tp.streamBase + packedWords totalBits 1 w ≤ tp.scratchBase ∨
    tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ tp.streamBase
  clmul_disjoint_scratch :
    tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w ≤ tp.scratchBase ∨
    tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ tp.clmulBase

/-- Word range of the trinomial evaluator scratch array. -/
abbrev triScratchSet (w : ℕ) (tp : TrinomialEvalParams) : Set ℕ :=
  Set.Ico tp.scratchBase (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w)

/-- Seed-stream word range read by `evalTrinomialGenProg` and `idCompressorGenProg`. -/
abbrev triStreamSet (w totalBits : ℕ) (tp : TrinomialEvalParams) : Set ℕ :=
  Set.Ico tp.streamBase (tp.streamBase + packedWords totalBits 1 w)

/-- Four-Russians `clmul` table word range read by `evalTrinomialGenProg` and
`idCompressorGenProg`. -/
abbrev triClmulSet (w : ℕ) (tp : TrinomialEvalParams) : Set ℕ :=
  Set.Ico tp.clmulBase (tp.clmulBase + packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w)

/-- Trinomial evaluator scratch writes are disjoint from the seed-stream slice. -/
theorem triScratch_disjoint_stream {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (h : TrinomialParamsValid w totalBits t_step tp s) :
    Disjoint (triScratchSet w tp) (triStreamSet w totalBits tp) :=
  Set.Ico_disjoint_Ico.mpr (by rcases h.stream_disjoint_scratch with h' | h' <;> omega)

/-- Trinomial evaluator scratch writes are disjoint from the Four-Russians `clmul` table slice. -/
theorem triScratch_disjoint_clmul {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (h : TrinomialParamsValid w totalBits t_step tp s) :
    Disjoint (triScratchSet w tp) (triClmulSet w tp) :=
  Set.Ico_disjoint_Ico.mpr (by rcases h.clmul_disjoint_scratch with h' | h' <;> omega)

namespace TrinomialParamsValid

theorem cEff_lt_w {w totalBits t_step : ℕ} {tp : TrinomialEvalParams} {s : Memory.State}
    (h : TrinomialParamsValid w totalBits t_step tp s) : tp.cEff < w :=
  (h.cEff_le_bTri.trans (Nat.le_mul_of_pos_left _ two_pos)).trans_lt h.two_bTri_lt_w

theorem two_mul_halfLimbs_mul_cEff {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (h : TrinomialParamsValid w totalBits t_step tp s) :
    2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ t_step := by
  rw [Nat.mul_assoc, h.halfLimbs_mul_cEff]

theorem with_frontier {w totalBits t_step : ℕ} {tp : TrinomialEvalParams} {s s' : Memory.State}
    (h : TrinomialParamsValid w totalBits t_step tp s) (hfr : s.frontier ≤ s'.frontier) :
    TrinomialParamsValid w totalBits t_step tp s' :=
  { h with
    stream_le_frontier := h.stream_le_frontier.trans hfr
    clmul_le_frontier := h.clmul_le_frontier.trans hfr
    scratch_le_frontier := h.scratch_le_frontier.trans hfr }

/-- Preserve `ClmulTabRep` across `Memory.Modifies S` when `S` is disjoint from `triClmulSet`. -/
theorem clmulTabRep_of_modifies {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s s' : Memory.State} {S : Set ℕ} (h : TrinomialParamsValid w totalBits t_step tp s)
    (htab : ClmulTabRep tp.clmulBase tp.bTri w s.mem)
    (hmod : Memory.Modifies S s s') (hdisj : Disjoint S (triClmulSet w tp)) :
    ClmulTabRep tp.clmulBase tp.bTri w s'.mem :=
  htab.congr h.w_pos fun a hlo hhi => Block.mem_eq_of_modifies_disjoint
    (b := ⟨tp.clmulBase, packedWords (2 ^ (2 * tp.bTri)) (2 * tp.bTri) w⟩)
    h.clmul_le_frontier hmod hdisj a ⟨hlo, hhi⟩

end TrinomialParamsValid

/-! ## Section 2: Bitstream trinomial seed extraction -/

/-- Bijection `(Fin (k_deg * (2 * 3 ^ t_step)) → Fin 2) ≃ (Fin k_deg → Fin (2 ^ (2 * 3 ^ t_step)))`
matching `extractTrinomialSeed` on `extractBits`. -/
@[expose] def trinomialBitsEquiv (k_deg t_step : ℕ) :
    (Fin (k_deg * (2 * 3 ^ t_step)) → Fin 2) ≃ (Fin k_deg → Fin (2 ^ (2 * 3 ^ t_step))) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin 2))).trans
    ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv))

/-- Extract `k_deg` degree-`< 2 * 3 ^ t_step` field elements as `2 * L₀` packed `c_eff`-bit limbs
from `[seedBitOff, seedBitOff + k_deg * (2 * 3 ^ t_step))`. -/
@[expose] def extractTrinomialSeed (streamBase seedBitOff c_eff L₀ k_deg t_step w : ℕ)
    (hdeg : 2 * L₀ * c_eff = 2 * 3 ^ t_step) (mem : ℕ → ℕ) :
    Fin k_deg → Fin (2 ^ (2 * 3 ^ t_step)) :=
  fun j =>
    let raw := packLimbs c_eff (2 * L₀) fun m =>
      readBitsAt streamBase (seedBitOff + (j.val * (2 * L₀) + m) * c_eff) c_eff w mem
    ⟨raw, hdeg ▸ packLimbs_lt c_eff (2 * L₀) _⟩

/-- Exact agreement between `extractTrinomialSeed` and `trinomialBitsEquiv ∘ extractBits`. -/
theorem extractTrinomialSeed_eq_trinomialBitsEquiv
    {streamBase seedBitOff c_eff L₀ k_deg t_step w : ℕ}
    (hc : c_eff ≤ w) (hdeg : 2 * L₀ * c_eff = 2 * 3 ^ t_step) (mem : ℕ → ℕ) :
    extractTrinomialSeed streamBase seedBitOff c_eff L₀ k_deg t_step w hdeg mem =
      trinomialBitsEquiv k_deg t_step
        (extractBits streamBase seedBitOff (k_deg * (2 * 3 ^ t_step)) w mem) := by
  funext j
  refine Fin.ext ?_
  dsimp only [extractTrinomialSeed, trinomialBitsEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply]
  generalize 2 * 3 ^ t_step = A at hdeg ⊢
  subst hdeg
  simp only [Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc]
  rw [packLimbs_extractBits_eq hc]
  refine congrArg (fun f => (finFunctionFinEquiv f).val) (funext fun i => Fin.ext ?_)
  simp only [Equiv.curry_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, Equiv.symm_symm,
    Function.comp_apply, Function.curry, extractBits, finProdFinEquiv_apply_val, Nat.add_assoc]
  congr 1
  ring

private theorem triSeedBitPos_lt {seedBitOff c_eff L₀ k_deg t_step totalBits j m : ℕ}
    (hdeg : 2 * L₀ * c_eff = 2 * 3 ^ t_step) (hc : 0 < c_eff)
    (hbound : seedBitOff + k_deg * (2 * 3 ^ t_step) ≤ totalBits)
    (hj : j < k_deg) (hm : m < 2 * L₀) :
    seedBitOff + (j * (2 * L₀) + m) * c_eff < totalBits := by
  have h1 : j * (2 * L₀) + m + 1 ≤ k_deg * (2 * L₀) := by stride_omega
  have h2 := Nat.mul_le_mul_right c_eff h1
  rw [Nat.succ_mul, Nat.mul_assoc, hdeg] at h2
  omega

/-- Word-range congruence for `extractTrinomialSeed` on `[streamBase, +packedWords totalBits 1 w)`.
-/
theorem extractTrinomialSeed_congr {streamBase seedBitOff c_eff L₀ k_deg t_step w totalBits : ℕ}
    {hdeg : 2 * L₀ * c_eff = 2 * 3 ^ t_step} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (hbound : seedBitOff + k_deg * (2 * 3 ^ t_step) ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractTrinomialSeed streamBase seedBitOff c_eff L₀ k_deg t_step w hdeg mem' =
      extractTrinomialSeed streamBase seedBitOff c_eff L₀ k_deg t_step w hdeg mem := by
  funext j
  refine Fin.ext (packLimbs_congr fun m hm => ?_)
  rcases Nat.eq_zero_or_pos c_eff with rfl | hc_pos
  · simp [readBitsAt, readBitSlice]
  · exact readBitsAt_congr hw (triSeedBitPos_lt hdeg hc_pos hbound j.isLt hm) heq

/-- Preserve `extractTrinomialSeed` across `Memory.Modifies S` when `S` is disjoint from
`triStreamSet`. -/
theorem extractTrinomialSeed_of_modifies {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s s' : Memory.State} {S : Set ℕ} (h : TrinomialParamsValid w totalBits t_step tp s)
    (hdeg : 2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ t_step)
    (hmod : Memory.Modifies S s s') (hdisj : Disjoint S (triStreamSet w totalBits tp)) :
    extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg t_step w hdeg
        s'.mem =
      extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg t_step w hdeg
        s.mem :=
  extractTrinomialSeed_congr h.w_pos h.seed_end_le fun a hlo hhi =>
    Block.mem_eq_of_modifies_disjoint (b := ⟨tp.streamBase, packedWords totalBits 1 w⟩)
      h.stream_le_frontier hmod hdisj a ⟨hlo, hhi⟩

/-! ## Section 3: Scratch clearing, shared Horner instantiation, and `evalTrinomialGenProg` -/

private abbrev triPackedOk (w base c w' idx : ℕ) : Prop :=
  ∃ N, w = w' ∧ 0 < w ∧ c ≤ w ∧ idx < N ∧ Fits w (base + packedWords N c w)

private def clearScratchLimbBodyProg : (TrinomialEvalParams × ℕ) × ℕ → Memory.Prog Unit
  | ((tp, off), pos) =>
    writePackedGenProg ((((tp.scratchBase, 0), (tp.cEff, tp.w)), off + pos), 0)

private def ClearScratchLimbPre (w : ℕ) : (TrinomialEvalParams × ℕ) × ℕ → Memory.State → Prop
  | ((tp, off), pos), _ =>
    Fits w (off + pos) ∧ triPackedOk w tp.scratchBase tp.cEff tp.w (off + pos)

private theorem realizes_clearScratchLoop :
    Realizes .exact (fun (env, cnt) => forRangeProg clearScratchLimbBodyProg env cnt)
      WordEncoding.encode WordEncoding.encode
      (fun w (env, cnt) s =>
        forRangeSafe clearScratchLimbBodyProg ClearScratchLimbPre w env cnt s)
      (fun _ _ => 0) :=
  realizes_forRangeProg (by realize [realizes_writePackedGen] cases ⟨⟨tp, off⟩, pos⟩)
    fun _ _ => by simp only [clearScratchLimbBodyProg, memoryCost_writePackedGen]; omega

private theorem clearScratchRange_core {w totalBits t_step off cnt : ℕ} {tp : TrinomialEvalParams}
    {s₀ : Memory.State} (hvp : TrinomialParamsValid w totalBits t_step tp s₀)
    (hwf₀ : Memory.WellFormed w s₀) (hcnt : off + cnt ≤ 6 * tp.halfLimbs) :
    forRangeSafe clearScratchLimbBodyProg ClearScratchLimbPre w (tp, off) cnt s₀ ∧
    Memory.FramedTriple w s₀ (forRangeProg clearScratchLimbBodyProg (tp, off) cnt) (4 * cnt)
      (triScratchSet w tp) fun _ t =>
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
        (∀ j < cnt, readPacked tp.scratchBase tp.cEff w t.mem (off + j) = 0) ∧
        ∀ j < off, readPacked tp.scratchBase tp.cEff w t.mem j =
          readPacked tp.scratchBase tp.cEff w s₀.mem j := by
  refine forRangeProg_framed
    (fun k t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < k, readPacked tp.scratchBase tp.cEff w t.mem (off + j) = 0) ∧
      ∀ j < off, readPacked tp.scratchBase tp.cEff w t.mem j =
        readPacked tp.scratchBase tp.cEff w s₀.mem j)
    ⟨rfl, hwf₀, fun _ hj => by omega, fun _ _ => rfl⟩
    (fun k hk t ⟨hfr_t, hwf_t, hz_t, hkeep_t⟩ _ => ?_) (fun _ h _ => h)
  refine ⟨⟨hvp.fits_six_halfLimbs.of_le (by omega), 6 * tp.halfLimbs, hvp.w_eq.symm, hvp.w_pos,
    hvp.cEff_lt_w.le, by omega, hvp.fits_scratch_end⟩, ?_⟩
  dsimp only [clearScratchLimbBodyProg]
  rw [hvp.w_eq]
  refine (framedTriple_writePackedGen (N := 6 * tp.halfLimbs) hvp.w_pos hvp.cEff_lt_w.le (by omega)
    hwf_t (by simpa only [Nat.add_zero, hfr_t] using hvp.scratch_le_frontier)
    (by simpa only [Nat.add_zero] using Set.Subset.rfl)).mono le_rfl fun _ t₁ hr₁ => ?_
  simp only [Nat.add_zero] at hr₁
  rw [hr₁.2]
  exact ⟨hfr_t, ⟨hwf_t.frontier_fits, writePacked_lt_two_pow hvp.cEff_lt_w.le hwf_t.mem_fits _ 0⟩,
    fun j hj => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj)).elim
      (fun hj' => (readPacked_writePacked_of_ne hvp.w_pos t.mem (by omega) 0).trans (hz_t j hj'))
      (fun hje => hje ▸ readPacked_writePacked_self _ _ _ _ _ (Nat.two_pow_pos _)),
    fun j hj => (readPacked_writePacked_of_ne hvp.w_pos t.mem (by omega) 0).trans (hkeep_t j hj)⟩

private abbrev triHornerEnv (tp : TrinomialEvalParams) (maskC zVal : ℕ) : HornerEnv :=
  ⟨tp.cEff, maskC, tp.bTri, tp.halfLimbs, tp.kDeg, zVal,
   tp.w, tp.streamBase, tp.seedBitOff, tp.clmulBase, tp.scratchBase, 0, 0⟩

private abbrev triTpOfHorner (env : HornerEnv) : TrinomialEvalParams :=
  ⟨env.aux0, env.aux1, env.aux2, env.aux3, env.bShift, env.aux4, env.c, env.L0, env.k, 0⟩

private def triReadAcc (x : HornerEnv × ℕ) : Memory.Prog ℕ :=
  readPackedGenProg (((x.1.aux4, 0), (x.1.c, x.1.aux0)), x.2)

private def triWriteAcc (x : (HornerEnv × ℕ) × ℕ) : Memory.Prog Unit :=
  writePackedGenProg ((((x.1.1.aux4, 0), (x.1.1.c, x.1.1.aux0)), x.1.2), x.2)

private def triReadProd (x : HornerEnv × ℕ) : Memory.Prog ℕ :=
  readPackedGenProg (((x.1.aux4, 0), (x.1.c, x.1.aux0)), 2 * x.1.L0 + x.2)

private def triWriteProd (x : (HornerEnv × ℕ) × ℕ) : Memory.Prog Unit :=
  writePackedGenProg ((((x.1.1.aux4, 0), (x.1.1.c, x.1.1.aux0)), 2 * x.1.1.L0 + x.1.2), x.2)

private def triReadClmul (x : HornerEnv × ℕ) : Memory.Prog ℕ :=
  StorageBackend.bitPacked.lookupProg (clmulLayout x.1.aux3 x.1.bShift x.1.aux0, x.2)

private def triReadSeedLimb (x : (HornerEnv × ℕ) × ℕ) : Memory.Prog ℕ :=
  readBitsAtGenProg
    ⟨x.1.1.aux1, x.1.1.aux2 + (x.1.2 * (2 * x.1.1.L0) + x.2) * x.1.1.c, x.1.1.c, x.1.1.aux0⟩

private def triZeroProd (env : HornerEnv) : Memory.Prog Unit := do
  let _ ← readPackedGenProg (((env.aux4, 0), (env.c, env.aux0)), 0)
  forRangeProg clearScratchLimbBodyProg (triTpOfHorner env, 2 * env.L0) (4 * env.L0)

private def triHornerOps : HornerOps where
  readAcc := triReadAcc
  writeAcc := triWriteAcc
  readProd := triReadProd
  writeProd := triWriteProd
  readClmul := triReadClmul
  readSeedLimb := triReadSeedLimb
  zeroProd := triZeroProd
  readAcc_cost := fun _ _ => by simp only [triReadAcc, memoryCost_readPackedGen]; omega
  readClmul_cost := fun _ _ => by
    simp only [triReadClmul, StorageBackend.bitPacked_lookupProg, memoryCost_readPackedGen]; omega
  readSeedLimb_cost := fun _ _ => by
    simp only [triReadSeedLimb, memoryCost_readBitsAtGenProg]; omega
  zeroProd_cost := fun _ _ => by
    simp only [triZeroProd, memoryCost_bind', memoryCost_readPackedGen]; omega

private def triSra (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, m), _ => triPackedOk w env.aux4 env.c env.aux0 m

private def triSwa (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, m), _), _ => triPackedOk w env.aux4 env.c env.aux0 m

private def triSrp (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, d), _ =>
    Fits w (2 * env.L0) ∧ Fits w (2 * env.L0 + d) ∧
    triPackedOk w env.aux4 env.c env.aux0 (2 * env.L0 + d)

private def triSwp (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, d), _), _ =>
    Fits w (2 * env.L0) ∧ Fits w (2 * env.L0 + d) ∧
    triPackedOk w env.aux4 env.c env.aux0 (2 * env.L0 + d)

private def triSrc (w : ℕ) : HornerEnv × ℕ → Memory.State → Prop
  | (env, idx), s =>
    env.aux0 = w ∧ Fits w (2 * env.bShift) ∧ Fits w (2 ^ (2 * env.bShift)) ∧
    idx < 2 ^ (2 * env.bShift) ∧
    (clmulLayout env.aux3 env.bShift w).Ok StorageBackend.bitPacked.toStorageOps s.frontier

private def triSrs (w : ℕ) : (HornerEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, coeffIdx), m), s =>
    Fits w (2 * env.L0) ∧ 0 < env.c ∧ Fits w (env.aux2 + (coeffIdx * (2 * env.L0) + m) * env.c) ∧
    BitAccessPre w
      ⟨env.aux1, env.aux2 + (coeffIdx * (2 * env.L0) + m) * env.c, env.c, env.aux0⟩ s

private def triSz (w : ℕ) : HornerEnv → Memory.State → Prop
  | env, s =>
    triPackedOk w env.aux4 env.c env.aux0 0 ∧ Fits w (2 * env.L0) ∧ Fits w (4 * env.L0) ∧
    forRangeSafe clearScratchLimbBodyProg ClearScratchLimbPre w
      (triTpOfHorner env, 2 * env.L0) (4 * env.L0) s

private def triSafePreds : HornerSafePreds where
  readAcc := triSra
  writeAcc := triSwa
  readProd := triSrp
  writeProd := triSwp
  readClmul := triSrc
  readSeedLimb := triSrs
  zeroProd := triSz

private theorem realizes_triReadAcc :
    Realizes .exact triReadAcc (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) triSra (fun _ _ => 0) := by
  realize [realizes_readPackedGen] cases ⟨env, m⟩
  exact h

private theorem realizes_triWriteAcc :
    Realizes .exact triWriteAcc (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit)) triSwa (fun _ _ => 0) := by
  realize [realizes_writePackedGen] cases ⟨⟨env, m⟩, v⟩
  exact h

private theorem realizes_triReadProd :
    Realizes .exact triReadProd (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) triSrp (fun _ _ => 0) := by
  realize [realizes_readPackedGen] cases ⟨env, dd⟩

private theorem realizes_triWriteProd :
    Realizes .exact triWriteProd (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := Unit)) triSwp (fun _ _ => 0) := by
  realize [realizes_writePackedGen] cases ⟨⟨env, dd⟩, v⟩

private theorem realizes_triReadClmul :
    Realizes .exact triReadClmul (WordEncoding.encode (α := HornerEnv × ℕ))
      (WordEncoding.encode (α := ℕ)) triSrc (fun _ _ => 0) := by
  refine RealizesBounded.toRealizes ?_
  rw [show triReadClmul = fun x => StorageBackend.bitPacked.lookupProg
      (⟨x.1.aux3, 1 <<< (2 * x.1.bShift), 2 * x.1.bShift, x.1.aux0⟩, x.2) from
    funext fun x => by simp only [triReadClmul, clmulLayout, Nat.one_shiftLeft]]
  realize [StorageBackend.bitPacked.realizes_lookup] cases ⟨env, idx⟩
  all_goals
    obtain ⟨rfl, _, _, _, _⟩ := h
    simp only [Nat.one_shiftLeft] at *
    assumption

private theorem realizes_triReadSeedLimb :
    Realizes .exact triReadSeedLimb (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) triSrs (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen] cases ⟨⟨env, cIdx⟩, m⟩
  wram_omega [h.2.2.1, Nat.le_mul_of_pos_right (cIdx * (2 * env.L0) + m) h.2.1]

private theorem realizes_triZeroProd :
    Realizes .exact triZeroProd (WordEncoding.encode (α := HornerEnv))
      (WordEncoding.encode (α := Unit)) triSz (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_clearScratchLoop] cases env
  unfold readPackedGenProg
  rw [clientState_readPackedProg]
  exact h.2.2.2

private def triHornerInv (w totalBits t_step : ℕ) (tp : TrinomialEvalParams)
    (s₀ t : Memory.State) : Prop :=
  TrinomialParamsValid w totalBits t_step tp t ∧ Memory.WellFormed w t ∧
  t.frontier = s₀.frontier ∧ ClmulTabRep tp.clmulBase tp.bTri w t.mem ∧
  Memory.Modifies (triScratchSet w tp) s₀ t

private theorem triHornerInv_step {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s₀ t t' : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hfr' : t'.frontier = t.frontier) (hwf' : Memory.WellFormed w t')
    (hmod' : Memory.Modifies (triScratchSet w tp) t t') :
    triHornerInv w totalBits t_step tp s₀ t' :=
  ⟨ht.1.with_frontier hfr'.symm.le, hwf', hfr'.trans ht.2.2.1,
    ht.1.clmulTabRep_of_modifies ht.2.2.2.1 hmod' (triScratch_disjoint_clmul ht.1),
    ht.2.2.2.2.trans hmod'⟩

private theorem triWriteScratch_ft {w totalBits t_step idx val : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hidx : idx < 6 * tp.halfLimbs) (hv : val < 2 ^ tp.cEff) :
    Memory.FramedTriple w t (writePackedGenProg ((((tp.scratchBase, 0), tp.cEff, w), idx), val))
      4 (triScratchSet w tp) fun _ t' =>
      triHornerInv w totalBits t_step tp s₀ t' ∧ t'.frontier = t.frontier ∧
      ∀ k, readPacked tp.scratchBase tp.cEff w t'.mem k =
        if k = idx then val else readPacked tp.scratchBase tp.cEff w t.mem k := by
  refine (framedTriple_writePackedGen (N := 6 * tp.halfLimbs) ht.1.w_pos ht.1.cEff_lt_w.le hidx
    ht.2.1 (by simpa only [Nat.add_zero] using ht.1.scratch_le_frontier)
    (by simpa only [Nat.add_zero] using Set.Subset.rfl)).weaken subset_rfl
    fun _ t' ⟨_, ht'⟩ hmod' => ?_
  simp only [Nat.add_zero] at ht'
  subst ht'
  exact ⟨triHornerInv_step ht rfl
      ⟨ht.2.1.frontier_fits, writePacked_lt_two_pow ht.1.cEff_lt_w.le ht.2.1.mem_fits idx val⟩
      hmod', rfl, fun k => by
    split_ifs with hk
    · exact hk ▸ readPacked_writePacked_self _ _ _ _ _ hv
    · exact readPacked_writePacked_of_ne ht.1.w_pos t.mem hk val⟩

private theorem triWriteAcc_ft {w totalBits t_step zVal m val : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hm : m < 2 * tp.halfLimbs) (hv : val < 2 ^ tp.cEff) :
    Memory.FramedTriple w t
      (triHornerOps.writeAcc ((triHornerEnv tp (2 ^ tp.cEff - 1) zVal, m), val)) 4
      (triScratchSet w tp) fun _ t' =>
        triHornerInv w totalBits t_step tp s₀ t' ∧ t'.frontier = t.frontier ∧
        (∀ d < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem
          (2 * tp.halfLimbs + d) = readPacked tp.scratchBase tp.cEff w t.mem
          (2 * tp.halfLimbs + d)) ∧
        ∀ i < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem i =
          if i = m then val else readPacked tp.scratchBase tp.cEff w t.mem i := by
  dsimp only [triHornerOps, triWriteAcc, triHornerEnv]
  rw [ht.1.w_eq]
  refine (triWriteScratch_ft ht (by omega) hv).mono le_rfl fun _ t' ⟨ht', hfr', hk⟩ =>
    ⟨ht', hfr', fun d _ => by
      simpa only [show 2 * tp.halfLimbs + d ≠ m by omega, ↓reduceIte] using
        hk (2 * tp.halfLimbs + d),
      fun i _ => hk i⟩

private theorem triWriteProd_ft {w totalBits t_step zVal d val : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hd : d < 4 * tp.halfLimbs) (hv : val < 2 ^ tp.cEff) :
    Memory.FramedTriple w t
      (triHornerOps.writeProd ((triHornerEnv tp (2 ^ tp.cEff - 1) zVal, d), val)) 4
      (triScratchSet w tp) fun _ t' =>
        triHornerInv w totalBits t_step tp s₀ t' ∧ t'.frontier = t.frontier ∧
        (∀ i < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem i =
          readPacked tp.scratchBase tp.cEff w t.mem i) ∧
        ∀ j < 4 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem
          (2 * tp.halfLimbs + j) = if j = d then val else
            readPacked tp.scratchBase tp.cEff w t.mem (2 * tp.halfLimbs + j) := by
  dsimp only [triHornerOps, triWriteProd, triHornerEnv]
  rw [ht.1.w_eq]
  refine (triWriteScratch_ft ht (by omega) hv).mono le_rfl fun _ t' ⟨ht', hfr', hk⟩ =>
    ⟨ht', hfr', fun i _ => by
      simpa only [show i ≠ 2 * tp.halfLimbs + d by omega, ↓reduceIte] using hk i,
      fun j _ => by simpa only [Nat.add_left_cancel_iff] using hk (2 * tp.halfLimbs + j)⟩

private theorem triZeroProd_ft {w totalBits t_step zVal : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t) :
    Memory.FramedTriple w t (triHornerOps.zeroProd (triHornerEnv tp (2 ^ tp.cEff - 1) zVal))
      (2 + 4 * (4 * tp.halfLimbs)) (triScratchSet w tp) fun _ t' =>
      triHornerInv w totalBits t_step tp s₀ t' ∧ t'.frontier = t.frontier ∧
      (∀ i < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w t'.mem i =
        readPacked tp.scratchBase tp.cEff w t.mem i) ∧
      ∀ d < 4 * tp.halfLimbs,
        readPacked tp.scratchBase tp.cEff w t'.mem (2 * tp.halfLimbs + d) = 0 := by
  have hR0 : Memory.FramedTriple w t (readPackedGenProg (((tp.scratchBase, 0), tp.cEff, tp.w), 0))
      2 ∅ fun r t' => r = readPacked (tp.scratchBase + 0) tp.cEff w t.mem 0 ∧ t' = t :=
    ht.1.w_eq.symm ▸ framedTriple_readPackedGen (N := 6 * tp.halfLimbs) (base := tp.scratchBase)
      (offset := 0) (k := tp.cEff) (idx := 0) ht.1.w_pos
      (Nat.mul_pos (by decide) ht.1.halfLimbs_pos)
      (by simpa only [Nat.add_zero] using ht.1.scratch_le_frontier)
  dsimp only [triHornerOps, triZeroProd, triHornerEnv, triTpOfHorner]
  exact hR0.call_eq (Set.empty_subset _) ((clearScratchRange_core (tp := { tp with sOut := 0 })
    (off := 2 * tp.halfLimbs) (cnt := 4 * tp.halfLimbs) { ht.1 with sOut_lt_w := ht.1.w_pos }
    ht.2.1 (by wram_omega)).2.weaken subset_rfl fun _ _ ⟨hfr', hwf', hz', hkeep'⟩ hmod' =>
      ⟨triHornerInv_step ht hfr' hwf' hmod', hfr', hkeep', hz'⟩)

private theorem triReadClmul_ft {w totalBits t_step zVal u v : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hu : u < 2 ^ tp.cEff) (hv : v < 2 ^ tp.cEff) :
    Memory.FramedTriple w t
      (triHornerOps.readClmul (triHornerEnv tp (2 ^ tp.cEff - 1) zVal, (u <<< tp.bTri) + v)) 2
      ∅ fun r t' => r = clmul u v ∧ t' = t := by
  obtain ⟨hvp, _, _, htab, _⟩ := ht
  have htab_lt := (clmul_limb_bounds hvp.cEff_le_bTri hu hv).tabIdx_lt
  dsimp only [triHornerOps, triReadClmul, triHornerEnv]
  rw [hvp.w_eq]
  refine (StorageBackend.bitPacked.triple_lookup (by
    simpa only [StorageBackend.bitPacked_ok, clmulLayout] using
      ⟨hvp.w_pos, hvp.two_bTri_lt_w.le, hvp.clmul_le_frontier⟩) htab_lt).mono
    StorageBackend.bitPacked_lookupCost.le fun r t' ⟨hr, ht'⟩ => ⟨?_, ht'⟩
  have hv_b := hv.trans_le (Nat.pow_le_pow_right two_pos hvp.cEff_le_bTri)
  rw [hr, htab _ htab_lt, clmulSpec, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq]
  congr 1 <;> stride_omega

private theorem triReadSeed_ft {w totalBits t_step zVal m : ℕ} {tp : TrinomialEvalParams}
    {s₀ t : Memory.State} (hvp₀ : TrinomialParamsValid w totalBits t_step tp s₀)
    (coeffIdx : Fin tp.kDeg) (ht : triHornerInv w totalBits t_step tp s₀ t)
    (hm : m < 2 * tp.halfLimbs) :
    Memory.FramedTriple w t
      (triHornerOps.readSeedLimb ((triHornerEnv tp (2 ^ tp.cEff - 1) zVal, coeffIdx.val), m)) 2
      ∅ fun r t' =>
        r = getLimb tp.cEff (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff
          tp.halfLimbs tp.kDeg t_step w hvp₀.two_mul_halfLimbs_mul_cEff s₀.mem coeffIdx).val m ∧
        t' = t := by
  obtain ⟨hvp, _, _, _, hmod⟩ := ht
  dsimp only [triHornerOps, triReadSeedLimb, triHornerEnv]
  rw [hvp.w_eq]
  refine (readBitsAtGenProg_framedTriple rfl hvp.w_pos
    (triSeedBitPos_lt hvp.two_mul_halfLimbs_mul_cEff hvp.cEff_pos hvp.seed_end_le coeffIdx.isLt hm)
    hvp.stream_le_frontier).mono le_rfl fun r t' ⟨hr, ht'⟩ => ⟨?_, ht'⟩
  rw [hr, ← congrArg (fun θ => (θ coeffIdx).val) (extractTrinomialSeed_of_modifies hvp₀
    hvp₀.two_mul_halfLimbs_mul_cEff hmod (triScratch_disjoint_stream hvp₀))]
  dsimp only [extractTrinomialSeed]
  rw [getLimb_packLimbs_of_lt tp.cEff hm (readBitsAt_lt _ _ tp.cEff _ _)]

private def triContract {w totalBits t_step zVal : ℕ} {tp : TrinomialEvalParams}
    {s₀ : Memory.State} (hvp₀ : TrinomialParamsValid w totalBits t_step tp s₀)
    (hz_fit : Fits w zVal) (hz_deg : zVal < 2 ^ (2 * 3 ^ t_step)) :
    HornerContract triHornerOps w t_step (triScratchSet w tp)
      (triHornerEnv tp (2 ^ tp.cEff - 1) zVal) where
  accAt := fun mem m => readPacked tp.scratchBase tp.cEff w mem m
  prodAt := fun mem d => readPacked tp.scratchBase tp.cEff w mem (2 * tp.halfLimbs + d)
  Inv := triHornerInv w totalBits t_step tp s₀
  θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg t_step w
    hvp₀.two_mul_halfLimbs_mul_cEff s₀.mem
  costs := ⟨2, 4, 2, 4, 2, 2, 2 + 4 * (4 * tp.halfLimbs)⟩
  hw_pos := hvp₀.w_pos
  hc_pos := hvp₀.cEff_pos
  hc_le_b := hvp₀.cEff_le_bTri
  h2b_lt_w := hvp₀.two_bTri_lt_w
  hmc := rfl
  hL0_pos := hvp₀.halfLimbs_pos
  hmul := hvp₀.halfLimbs_mul_cEff
  hr_fit := hz_fit
  hr_deg := hz_deg
  readAcc_ft := fun ⟨hvp, _, _, _, _⟩ hm => by
    dsimp only [triHornerOps, triReadAcc, triHornerEnv] at hm ⊢
    rw [hvp.w_eq]
    exact framedTriple_readPackedGen (N := 6 * tp.halfLimbs) hvp.w_pos (by omega)
      (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)
  writeAcc_ft := fun ht hm hv => triWriteAcc_ft ht hm hv
  readProd_ft := fun ⟨hvp, _, _, _, _⟩ hd => by
    dsimp only [triHornerOps, triReadProd, triHornerEnv] at hd ⊢
    rw [hvp.w_eq]
    exact framedTriple_readPackedGen (N := 6 * tp.halfLimbs) hvp.w_pos (by omega)
      (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)
  writeProd_ft := fun ht hd hv => triWriteProd_ft ht hd hv
  readClmul_ft := fun ht hu hv => triReadClmul_ft ht hu hv
  readSeed_ft := fun {_} coeffIdx {_} ht hm =>
    triReadSeed_ft hvp₀ ⟨coeffIdx.val, coeffIdx.isLt⟩ ht hm
  zeroProd_ft := fun ht => triZeroProd_ft ht

private theorem triSafeBridge {w totalBits t_step zVal : ℕ} {tp : TrinomialEvalParams}
    {s₀ : Memory.State} (hvp₀ : TrinomialParamsValid w totalBits t_step tp s₀)
    (hz_fit : Fits w zVal) (hz_deg : zVal < 2 ^ (2 * 3 ^ t_step)) :
    HornerSafeBridge triHornerOps w t_step (triScratchSet w tp)
      (triHornerEnv tp (2 ^ tp.cEff - 1) zVal) (triContract hvp₀ hz_fit hz_deg)
      triSafePreds :=
  have hpk : ∀ {t idx}, triHornerInv w totalBits t_step tp s₀ t → idx < 6 * tp.halfLimbs →
      triPackedOk w tp.scratchBase tp.cEff tp.w idx := fun ht hi =>
    ⟨6 * tp.halfLimbs, ht.1.w_eq.symm, ht.1.w_pos, ht.1.cEff_lt_w.le, hi, ht.1.fits_scratch_end⟩
  have hprod : ∀ {t d}, triHornerInv w totalBits t_step tp s₀ t → d < 4 * tp.halfLimbs →
      Fits w (2 * tp.halfLimbs) ∧ Fits w (2 * tp.halfLimbs + d) ∧
        triPackedOk w tp.scratchBase tp.cEff tp.w (2 * tp.halfLimbs + d) := fun ht hd =>
    ⟨ht.1.fits_six_halfLimbs.of_le (by omega), ht.1.fits_six_halfLimbs.of_le (by omega),
      hpk ht (by omega)⟩
  { hfit4 := hvp₀.fits_six_halfLimbs.of_le (by wram_omega)
    hfitK := hvp₀.fits_kDeg
    ra := fun _ _ ht (hm : _ < 2 * tp.halfLimbs) => hpk ht (by omega)
    wa := fun _ _ _ ht (hm : _ < 2 * tp.halfLimbs) _ => hpk ht (by omega)
    rp := fun _ _ ht hd => hprod ht hd
    wp := fun _ _ _ ht hd _ => hprod ht hd
    rc := fun _ _ _ ht hu hv =>
      ⟨ht.1.w_eq, ht.1.two_bTri_lt_w.trans Nat.lt_two_pow_self,
        Nat.pow_lt_pow_right Nat.one_lt_two ht.1.two_bTri_lt_w,
        (clmul_limb_bounds ht.1.cEff_le_bTri hu hv).tabIdx_lt,
        by simpa only [StorageBackend.bitPacked_ok, clmulLayout] using
          ⟨ht.1.w_pos, ht.1.two_bTri_lt_w.le, ht.1.clmul_le_frontier⟩⟩
    rs := fun _ _ _ ht hc hm =>
      have hbp := triSeedBitPos_lt ht.1.two_mul_halfLimbs_mul_cEff ht.1.cEff_pos ht.1.seed_end_le
        hc hm
      ⟨ht.1.fits_six_halfLimbs.of_le (by wram_omega), ht.1.cEff_pos,
        ht.1.fits_totalBits.of_le hbp.le, totalBits, ht.1.w_eq, ht.1.w_pos, ht.1.cEff_lt_w.le, hbp,
        ht.1.stream_le_frontier⟩
    zp := fun _ ht =>
      ⟨hpk ht (Nat.mul_pos (by decide) ht.1.halfLimbs_pos),
        ht.1.fits_six_halfLimbs.of_le (by wram_omega),
        ht.1.fits_six_halfLimbs.of_le (by wram_omega),
        (clearScratchRange_core (tp := { tp with sOut := 0 }) (off := 2 * tp.halfLimbs)
          (cnt := 4 * tp.halfLimbs) { ht.1 with sOut_lt_w := ht.1.w_pos } ht.2.1
          (by wram_omega)).1⟩ }

private def triHornerLoopProg : (HornerEnv × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((env, st₀), fuel) => iterate (hornerStepProg triHornerOps) env fuel st₀

private theorem realizes_triHornerLoop :
    Realizes .exact triHornerLoopProg (WordEncoding.encode (α := (HornerEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe (hornerStepProg triHornerOps)
          (SharedHornerPre triHornerOps triSafePreds) w env fuel st₀ s)
      (fun _ _ => 0) :=
  realizes_hornerLoopProg (preds := triSafePreds) triHornerOps realizes_triZeroProd
    realizes_triReadAcc realizes_triWriteAcc realizes_triReadProd realizes_triWriteProd
    realizes_triReadClmul realizes_triReadSeedLimb

private def triPackOutStepProg : TrinomialEvalParams × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (tp, (m, accOut)) => do
    let limb ← readPackedGenProg (((tp.scratchBase, 0), (tp.cEff, tp.w)), m)
    let bitStart := m * tp.cEff
    if bitStart < tp.sOut then do
      let rem ← pure (tp.sOut - bitStart)
      let take ← if tp.cEff < rem then pure tp.cEff else pure rem
      let twoPow ← pure (1 <<< take)
      let mask ← pure (twoPow - 1)
      pure (m + 1, accOut ^^^ ((limb &&& mask) <<< bitStart))
    else
      pure (m + 1, accOut)

private def TriPackOutPre (w : ℕ) : TrinomialEvalParams × (ℕ × ℕ) → Memory.State → Prop
  | (tp, (m, accOut)), s =>
    tp.w = w ∧ 0 < w ∧ tp.cEff < w ∧ tp.sOut < w ∧
    m < 2 * tp.halfLimbs ∧ Fits w (6 * tp.halfLimbs) ∧ Fits w (2 * tp.halfLimbs * tp.cEff) ∧
    accOut < 2 ^ tp.sOut ∧
    tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w ≤ s.frontier ∧
    Fits w (tp.scratchBase + packedWords (6 * tp.halfLimbs) tp.cEff w)

private theorem realizes_triPackOutStep :
    Realizes .exact triPackOutStepProg
      (WordEncoding.encode (α := TrinomialEvalParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) TriPackOutPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen] cases ⟨tp, ⟨m, accOut⟩⟩
  all_goals obtain ⟨rfl, hw, hc_lt, hs_lt, hm_lt, hfit6, hfit_deg, hacc_lt, hfr_sc, hfit_sc⟩ := h
  all_goals first
    | fits [Nat.mul_le_mul_right tp.cEff hm_lt.le]
    | exact (Nat.one_shiftLeft _).symm ▸ Nat.one_le_two_pow
    | omega

private def triPackOutLoopProg : (TrinomialEvalParams × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ) :=
  fun ((env, st₀), fuel) => iterate triPackOutStepProg env fuel st₀

private theorem realizes_triPackOutLoop :
    Realizes .exact triPackOutLoopProg
      (WordEncoding.encode (α := (TrinomialEvalParams × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((env, st₀), fuel) s =>
        iterationSafe triPackOutStepProg TriPackOutPre w env fuel st₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ _ _ realizes_triPackOutStep fun _ _ => by
    simp only [triPackOutStepProg, memoryCost_bind', memoryCost_readPackedGen]
    omega

private theorem triPackOutLoop_core {w totalBits t_step evalVal : ℕ} {tp : TrinomialEvalParams}
    {s₀ : Memory.State} (hvp : TrinomialParamsValid w totalBits t_step tp s₀)
    (hfit_deg : Fits w (2 * 3 ^ t_step)) (heval_lt : evalVal < 2 ^ (2 * 3 ^ t_step))
    (heval : ∀ m < 2 * tp.halfLimbs, readPacked tp.scratchBase tp.cEff w s₀.mem m =
      getLimb tp.cEff evalVal m) :
    iterationSafe triPackOutStepProg TriPackOutPre w tp (2 * tp.halfLimbs) (0, 0) s₀ ∧
    Memory.FramedTriple w s₀ (triPackOutLoopProg ((tp, (0, 0)), 2 * tp.halfLimbs))
      (2 * (2 * tp.halfLimbs)) ∅ fun r t => r.2 = evalVal &&& (2 ^ tp.sOut - 1) ∧ t = s₀ := by
  let f := fun m => readPacked tp.scratchBase tp.cEff w s₀.mem m
  refine Memory.FramedTriple.iterate
    (fun m st t => st = (m, packLimbs tp.cEff m f &&& (2 ^ tp.sOut - 1)) ∧ t = s₀)
    ⟨by simp [packLimbs], rfl⟩ (fun m hm st t ⟨hst, ht⟩ _ => ?_)
    fun _ _ ⟨hr, ht⟩ _ => ⟨by
      rw [hr, packLimbs_congr heval, packLimbs_getLimb hvp.cEff_pos (2 * tp.halfLimbs)
        (hvp.two_mul_halfLimbs_mul_cEff.symm ▸ heval_lt)], ht⟩
  subst st t
  refine ⟨⟨hvp.w_eq, hvp.w_pos, hvp.cEff_lt_w, hvp.sOut_lt_w, hm, hvp.fits_six_halfLimbs,
    hvp.two_mul_halfLimbs_mul_cEff.symm ▸ hfit_deg,
    (Nat.and_two_pow_sub_one_eq_mod _ _).symm ▸ Nat.mod_lt _ (Nat.two_pow_pos _),
    hvp.scratch_le_frontier, hvp.fits_scratch_end⟩, ?_⟩
  dsimp only [triPackOutStepProg]
  rw [hvp.w_eq]
  refine (framedTriple_readPackedGen (N := 6 * tp.halfLimbs) hvp.w_pos (by omega)
    (by simpa only [Nat.add_zero] using hvp.scratch_le_frontier)).call_eq (c₂ := 0) subset_rfl ?_
  rw [Nat.add_zero, packLimbs_and_mask_succ]
  simp only [reducedOutMask, reducedOutShift, pure_bind, Nat.one_shiftLeft, Nat.add_zero, f]
  split_ifs with hbs htk <;> refine Memory.FramedTriple.pure ⟨Prod.ext rfl ?_, rfl⟩
  · rw [Nat.min_eq_left htk.le]
  · rw [Nat.min_eq_right (not_lt.mp htk)]
  · simp [Nat.sub_eq_zero_of_le (not_lt.mp hbs)]

/-- Worst-case `Memory.Op` budget of `evalTrinomialGenProg` for `halfLimbs` limbs and degree
`< kDeg`. -/
abbrev trinomialEvalCost (halfLimbs kDeg : ℕ) : ℕ :=
  6 * (2 * halfLimbs) + (2 + 30 * (2 * halfLimbs) + 14 * (2 * halfLimbs) ^ 2) * kDeg

/-- Bitstream-backed Word-RAM evaluator for `trinomialPolyHash` taking `(tp, zVal)`. -/
def evalTrinomialGenProg : TrinomialEvalParams × ℕ → Memory.Prog ℕ
  | (tp, zVal) => do
    let twoPowC ← pure (1 <<< tp.cEff)
    let maskC ← pure (twoPowC - 1)
    forRangeProg clearScratchLimbBodyProg (tp, 0) (2 * tp.halfLimbs)
    let _ ← triHornerLoopProg ((triHornerEnv tp maskC zVal, 0), tp.kDeg)
    let out ← triPackOutLoopProg ((tp, (0, 0)), 2 * tp.halfLimbs)
    pure out.2

/-- Safety domain for `evalTrinomialGenProg`. -/
@[expose] def EvalTrinomialPre (w : ℕ) : TrinomialEvalParams × ℕ → Memory.State → Prop
  | (tp, zVal), s =>
    ∃ totalBits t_step,
      TrinomialParamsValid w totalBits t_step tp s ∧
      ClmulTabRep tp.clmulBase tp.bTri w s.mem ∧
      Fits w zVal ∧ zVal < 2 ^ (2 * 3 ^ t_step) ∧ Fits w (2 * 3 ^ t_step)

private theorem evalTrinomial_core {w totalBits t_step U : ℕ} {tp : TrinomialEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀) (hwf₀ : Memory.WellFormed w s₀)
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem) (hz_fit : Fits w z.val)
    (hz_deg : z.val < 2 ^ (2 * 3 ^ t_step)) (hfit_deg : Fits w (2 * 3 ^ t_step)) :
    let θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
      t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
    let s₁ := (Memory.spec 0).clientState s₀
      (forRangeProg clearScratchLimbBodyProg (tp, 0) (2 * tp.halfLimbs))
    let env := triHornerEnv tp (2 ^ tp.cEff - 1) z.val
    let s₂ := (Memory.spec 0).clientState s₁ (triHornerLoopProg ((env, 0), tp.kDeg))
    (forRangeSafe clearScratchLimbBodyProg ClearScratchLimbPre w (tp, 0) (2 * tp.halfLimbs) s₀ ∧
      iterationSafe (hornerStepProg triHornerOps)
        (SharedHornerPre triHornerOps triSafePreds) w env tp.kDeg 0 s₁ ∧
      iterationSafe triPackOutStepProg TriPackOutPre w tp (2 * tp.halfLimbs) (0, 0) s₂) ∧
    Memory.FramedTriple w s₀ (evalTrinomialGenProg (tp, z.val))
      (trinomialEvalCost tp.halfLimbs tp.kDeg) (triScratchSet w tp) fun r t =>
        r = (trinomialPolyHash t_step tp.kDeg U tp.sOut θ z).val ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  intro θ s₁ env s₂
  have hClr := clearScratchRange_core (off := 0) (cnt := 2 * tp.halfLimbs) hvp hwf₀ (by omega)
  obtain ⟨_, _, hmod₁, hfr₁, hwf₁, hz₁, _⟩ := framedTriple_iff_realization.mp hClr.2
  have hvp₁ := hvp.with_frontier hfr₁.symm.le
  let C := triContract hvp₁ hz_fit hz_deg
  obtain ⟨hHorSafe, hHorFt⟩ := hornerLoopProg_framedTriple C
    (SharedHornerPre triHornerOps triSafePreds) rfl
    ⟨hvp₁, hwf₁, rfl, hvp.clmulTabRep_of_modifies htab₀ hmod₁ (triScratch_disjoint_clmul hvp),
      .refl _ s₁⟩
    (fun m hm => by
      dsimp only [C, triContract]
      simpa only [Nat.zero_add] using hz₁ m hm)
    fun _ hj _ accVal ht _ hdeg hacc =>
      ⟨t_step, triScratchSet w tp, C, triSafeBridge hvp₁ hz_fit hz_deg, accVal, hdeg, ht, hj, hacc⟩
  change Memory.FramedTriple w s₁ (triHornerLoopProg ((env, 0), tp.kDeg)) (C.stepCost * tp.kDeg)
    _ _ at hHorFt
  obtain ⟨_, _, _, hinv₂, hfr₂, heval₂⟩ := framedTriple_iff_realization.mp hHorFt
  have hPack := triPackOutLoop_core (s₀ := s₂) (hvp₁.with_frontier hfr₂.symm.le) hfit_deg
    (trinomialPolyEval t_step tp.kDeg U θ z).isLt fun m hm => by
      dsimp only [C, triContract] at heval₂
      rw [extractTrinomialSeed_of_modifies hvp hvp.two_mul_halfLimbs_mul_cEff hmod₁
        (triScratch_disjoint_stream hvp)] at heval₂
      exact heval₂ m hm
  refine ⟨⟨hClr.1, hHorSafe, hPack.1⟩, ?_⟩
  dsimp only [evalTrinomialGenProg]
  simp only [pure_bind, Nat.one_shiftLeft]
  refine (hClr.2.seq subset_rfl (hHorFt.seq subset_rfl
    (hPack.2.call (c₂ := 0) (Set.empty_subset _) fun out t ⟨hout, ht⟩ _ => ht ▸
      Memory.FramedTriple.pure
        ⟨by rw [hout, val_trinomialPolyHash], hfr₂.trans hfr₁, hinv₂.2.1⟩))).mono ?_
    fun _ _ h => h
  have hstep : C.stepCost ≤ 2 + 30 * (2 * tp.halfLimbs) + 14 * (2 * tp.halfLimbs) ^ 2 := by
    dsimp only [C, triContract, HornerContract.stepCost, triHornerEnv]
    ring_nf
    omega
  have := Nat.mul_le_mul_right tp.kDeg hstep
  dsimp only [trinomialEvalCost]
  omega

/-- `Memory.FramedTriple` specification of `evalTrinomialGenProg`: evaluates
`(trinomialPolyHash t_step tp.kDeg U tp.sOut θ z).val` in at most
`trinomialEvalCost tp.halfLimbs tp.kDeg` operations, confining all memory updates to
`triScratchSet w tp`, preserving `s₀.frontier` and `Memory.WellFormed w`. -/
theorem evalTrinomialGenProg_framedTriple {w totalBits t_step U : ℕ} {tp : TrinomialEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀) (hwf₀ : Memory.WellFormed w s₀)
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem) (hz_fit : Fits w z.val)
    (hz_deg : z.val < 2 ^ (2 * 3 ^ t_step)) (hfit_deg : Fits w (2 * 3 ^ t_step)) :
    let θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
      t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
    Memory.FramedTriple w s₀ (evalTrinomialGenProg (tp, z.val))
      (trinomialEvalCost tp.halfLimbs tp.kDeg) (triScratchSet w tp) fun r t =>
        r = (trinomialPolyHash t_step tp.kDeg U tp.sOut θ z).val ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t :=
  (evalTrinomial_core hvp hwf₀ htab₀ hz_fit hz_deg hfit_deg).2

/-- Uniform parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for
`evalTrinomialGenProg`. -/
theorem realizes_evalTrinomialGen :
    Realizes .exact evalTrinomialGenProg
      (WordEncoding.encode (α := TrinomialEvalParams × ℕ))
      (WordEncoding.encode (α := ℕ)) EvalTrinomialPre (fun _ _ => 0) := by
  realize [realizes_clearScratchLoop, realizes_triHornerLoop, realizes_triPackOutLoop] cases
    ⟨tp, zVal⟩
  all_goals
    obtain ⟨totalBits, t_step, hvp, htab, hz_fit, hz_deg, hfit_deg⟩ := h
    obtain ⟨⟨h1, h2, h3⟩, _⟩ := evalTrinomial_core
      (z := (⟨zVal, Nat.lt_succ_self zVal⟩ : Fin (zVal + 1))) hvp hmem htab hz_fit hz_deg hfit_deg
    try rw [Nat.one_shiftLeft]
    first | exact h1 | exact h2 | exact h3 | wram_omega [hvp.fits_six_halfLimbs, hvp.cEff_lt_w]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
