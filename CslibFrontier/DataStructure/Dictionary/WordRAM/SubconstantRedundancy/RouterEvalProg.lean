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
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.NodeSeeds
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Bitstream-Backed Regime-Switched Router and ID Compressor on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.1,
`arXiv:2310.20536v1`). Connects `TreeSchedule` node-seed extraction (`BitstreamSample`), the
double-tabulation evaluator (`DoubleTabEvalProg`), and the trinomial polynomial evaluator
(`TrinomialEvalProg`) over `Memory.Prog`:

1. **Node-seed extraction (`extractRouterSeed`, `extractIdSeed`, `extractNodeSeed`)**: extracts
   `P.RouterSeed ℓ`, `FeistelPerm.IdCompressorSeed`, and `P.NodeSeed ℓ` from arbitrary-offset
   bitstream slices, proving exact equivalences (`routerSeedBitsEquiv`, `idSeedBitsEquiv`,
   `nodeSeedBitsEquiv`) with `extractBits` and word-range congruence laws.
2. **Regime-switched dispatch and XOR-hash step (`routerRoundGenProg`, `idCompressorGenProg`)**:
   dispatches between `evalDoubleTabGenProg` and `evalTrinomialGenProg` over the 18-word
   `RouterEvalParams` bundle for generic `doubleTabHash` / `trinomialPolyHash` evaluation, and
   evaluates `(xL, xR) ↦ (xL ^^^ trinomialPolyHash ..., xR)`, certified with `Memory.FramedTriple`
   and parameter-free `Realizes .exact`. Section 3 bridges `TreeSchedule.routerRound` and
   `FeistelPerm.idCompressorRound`; full coordinate-step compilation
   (`FeistelPerm.idCompressorPerm`) follows downstream.

3. **Shared two-call composition and level-generic layout bridge (`TrinomialLevelAgree`,
   `RouterLevelAgree`, `IdLevelAgree`, `TrinomialLevelLayout`, `RouterLevelLayout`,
   `IdLevelLayout`)**: packages sequential router/ID composition (`routerThenId_framedTriple`,
   `idThenRouter_framedTriple`), pure `TreeSchedule` field agreement, and full state layout bridges
   (`TrinomialLevelAgree.half_eq`, `TrinomialLevelLayout.half_eq`, `routerLevelLayout_valid`,
   `idLevelLayout_fit_deg`, `routerRound_eq_extractRouterSeed`, `idCompressor_eq_extractIdSeed`).

## Main definitions

* `extractRouterSeed`, `extractIdSeed`, `extractNodeSeed`, `routerSeedBitsEquiv`,
  `idSeedBitsEquiv`, `nodeSeedBitsEquiv`: bitstream node-seed extractors and canonical
  bit-vector equivalences.
* `RouterEvalParams`, `routerRoundCost`, `routerScratchSet`, `routerStreamSet`, `routerClmulSet`:
  18-word runtime router parameters, worst-case cost budget, and scratch/stream/table footprints.
* `routerRoundGenProg`, `RouterRoundPre`, `routerRoundEval`, `RouterRoundValid`: generic
  regime-switched `doubleTabHash` / `trinomialPolyHash` dispatcher, safety domain, host-level
  evaluation, and named validity contract.
* `idCompressorGenProg`, `IdCompressorPre`: XOR-hash step `(xL, xR) ↦ (xL ^^^ f xR, xR)` and
  safety domain.
* `TrinomialLevelAgree`, `RouterLevelAgree`, `IdLevelAgree`, `TrinomialLevelLayout`,
  `RouterLevelLayout`, `IdLevelLayout`: pure parameter-agreement and full Word-RAM layout
  contracts for level steps.

## Main results

* `extractRouterSeed_eq_equiv`, `extractIdSeed_eq_equiv`, `extractNodeSeed_eq_equiv`,
  `extractRouterSeed_congr`, `extractIdSeed_congr`, `extractNodeSeed_congr`: exact equivalence
  and word-range framing laws for bitstream seed extraction.
* `nodeHashSeedBits_succ_lt_eq`: non-leaf positive node-seed bit decomposition into
  ID-compressor and child-router seed bits.
* `RouterRoundValid.w_pos`, `RouterRoundValid.deg_eq`, `RouterRoundValid.of_modifies`,
  `RouterRoundValid.eval_eq_of_modifies`, `RouterRoundValid.scratch_disjoint_stream`,
  `RouterRoundValid.scratch_disjoint_clmul`: validity transport, seed/evaluator invariance, and
  footprint disjointness across both regimes.
* `routerRoundGenProg_framedTriple`, `realizes_routerRoundGen`: framed correctness-and-cost and
  parameter-free `Realizes .exact` certificates across double-tabulation and trinomial regimes.
* `idCompressorGenProg_framedTriple`, `realizes_idCompressorGen`: framed correctness-and-cost
  and parameter-free `Realizes .exact` certificates for `idCompressorGenProg`.
* `routerThenId_framedTriple`, `idThenRouter_framedTriple`: sequential two-call composition across
  disjoint seed-stream and lookup-table footprints.
* `TrinomialLevelAgree.half_eq`, `TrinomialLevelLayout.half_eq`, `idLevelLayout_fit_deg`,
  `routerLevelLayout_valid`, `routerRound_eq_extractRouterSeed`, `idCompressor_eq_extractIdSeed`:
  derived half-limb equalities, level-generic layout validity, and pure evaluation bridges.

## References

* [LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.Probability

/-! ## Section 1: Bitstream node-seed extraction and canonical equivalences -/

/-- Extract `P.RouterSeed ℓ` from `(streamBase, seedBitOff)` using Four-Russians parameter
`n_clmul`. -/
@[expose] def extractRouterSeed (P : TreeSchedule) (ℓ streamBase seedBitOff n_clmul w : ℕ)
    (mem : ℕ → ℕ) : P.RouterSeed ℓ :=
  if h : P.usesDoubleTabRouter ℓ then
    let c := FeistelPerm.childRouterChars P.epsInv
    let q := FeistelPerm.childRouterRep P.epsInv P.alphaInv
    let b := FeistelPerm.childRouterCharBits c (P.routerRightUniv ℓ)
    .doubleTab h (extractDoubleTabSeed streamBase seedBitOff c (2 * q * c) b
      (P.branchBits ℓ) w mem)
  else
    let t_step := trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)
    .trinomial h (extractTrinomialSeed streamBase seedBitOff (effChunkBits n_clmul t_step)
      (effHalfLimbs n_clmul t_step) (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) t_step w
      (two_mul_effHalfLimbs_mul_effChunkBits n_clmul t_step) mem)

/-- Extract `FeistelPerm.IdCompressorSeed (P.idBits ℓ) (P.idCompRightUniv ℓ)` from
`(streamBase, seedBitOff)`. -/
@[expose] def extractIdSeed (P : TreeSchedule) (ℓ streamBase seedBitOff n_clmul w : ℕ)
    (mem : ℕ → ℕ) : FeistelPerm.IdCompressorSeed (P.idBits ℓ) (P.idCompRightUniv ℓ) :=
  let t_step := trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)
  extractTrinomialSeed streamBase seedBitOff (effChunkBits n_clmul t_step)
    (effHalfLimbs n_clmul t_step) 2 t_step w
    (two_mul_effHalfLimbs_mul_effChunkBits n_clmul t_step) mem

/-- Extract `P.NodeSeed ℓ` from `[nodeBitOff, nodeBitOff + P.nodeHashSeedBits ℓ)` in
`streamBase`. -/
@[expose] def extractNodeSeed (P : TreeSchedule) :
    ∀ (ℓ : ℕ), ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ) → P.NodeSeed ℓ
  | 0, streamBase, nodeBitOff, n_clmul, w, mem =>
    .top (extractRouterSeed P 0 streamBase nodeBitOff n_clmul w mem)
  | j + 1, streamBase, nodeBitOff, n_clmul, w, mem =>
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
    let idS := extractIdSeed P (j + 1) streamBase nodeBitOff n_clmul w mem
    if hlt : j + 1 < P.depth then
      .inner hlt idS (extractRouterSeed P (j + 1) streamBase (nodeBitOff + idB) n_clmul w mem)
    else
      .leaf hlt idS

private theorem routerSeedBitsEquiv_dt_eq (P : TreeSchedule) {ℓ : ℕ}
    (h : P.usesDoubleTabRouter ℓ) :
    P.routerSeedBits ℓ =
      FeistelPerm.childRouterChars P.epsInv *
        (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
          FeistelPerm.childRouterChars P.epsInv) *
        2 ^ FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) *
        FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) +
      (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv *
          FeistelPerm.childRouterChars P.epsInv) *
        2 ^ FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) *
        P.branchBits ℓ := by
  simp only [TreeSchedule.routerSeedBits, ite_eq_left (show _ ≤ _ from h),
    FeistelPerm.childRouterSeedBits_eq]; ring

private theorem routerSeedBitsEquiv_tri_eq (P : TreeSchedule) {ℓ : ℕ}
    (h : ¬P.usesDoubleTabRouter ℓ) :
    P.routerSeedBits ℓ =
      2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ) *
        (2 * 3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) := by
  simp only [TreeSchedule.routerSeedBits, trinomialDeg, ite_eq_right (show ¬_ ≤ _ from h)]

/-- Canonical equivalence `(Fin (P.routerSeedBits ℓ) → Fin 2) ≃ P.RouterSeed ℓ`. -/
def routerSeedBitsEquiv (P : TreeSchedule) (ℓ : ℕ) :
    (Fin (P.routerSeedBits ℓ) → Fin 2) ≃ P.RouterSeed ℓ :=
  if h : P.usesDoubleTabRouter ℓ then
    let c := FeistelPerm.childRouterChars P.epsInv
    let q := FeistelPerm.childRouterRep P.epsInv P.alphaInv
    let b := FeistelPerm.childRouterCharBits c (P.routerRightUniv ℓ)
    (Equiv.arrowCongr (finCongr (routerSeedBitsEquiv_dt_eq P h)) (Equiv.refl (Fin 2))).trans
      ((doubleTabBitsEquiv c (2 * q * c) b (P.branchBits ℓ)).trans (P.routerSeedDoubleTabEquiv h))
  else
    (Equiv.arrowCongr (finCongr (routerSeedBitsEquiv_tri_eq P h)) (Equiv.refl (Fin 2))).trans
      ((trinomialBitsEquiv (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ))
          (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))).trans
        (P.routerSeedTrinomialEquiv h))

private theorem arrowCongr_finCongr_extractBits {A B : ℕ} (h : A = B)
    (streamBase bitOff w : ℕ) (mem : ℕ → ℕ) :
    (Equiv.arrowCongr (finCongr h) (Equiv.refl (Fin 2)))
        (extractBits streamBase bitOff A w mem) =
      extractBits streamBase bitOff B w mem := by
  subst h
  rfl

/-- Exact agreement between `extractRouterSeed` and `routerSeedBitsEquiv ∘ extractBits`. -/
theorem extractRouterSeed_eq_equiv (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w : ℕ}
    (hcl : ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (mem : ℕ → ℕ) :
    extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem =
      routerSeedBitsEquiv P ℓ (extractBits streamBase seedBitOff (P.routerSeedBits ℓ) w mem) := by
  unfold extractRouterSeed routerSeedBitsEquiv
  split_ifs with h
  · simp only [Equiv.trans_apply, arrowCongr_finCongr_extractBits, P.routerSeedDoubleTabEquiv_apply,
      ← extractDoubleTabSeed_eq_doubleTabBitsEquiv (hb_dt h).1 (hb_dt h).2]
  · exact (congrArg (TreeSchedule.RouterSeed.trinomial h)
      ((extractTrinomialSeed_eq_trinomialBitsEquiv (hcl h) _ mem).trans
        (congrArg (trinomialBitsEquiv _ _) (arrowCongr_finCongr_extractBits _ _ _ _ _).symm))).trans
      (P.routerSeedTrinomialEquiv_apply h _).symm

/-- Canonical equivalence `(Fin (idCompressorSeedBits ...) → Fin 2) ≃ IdCompressorSeed ...`. -/
@[expose] def idSeedBitsEquiv (P : TreeSchedule) (ℓ : ℕ) :
    (Fin (FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)) → Fin 2) ≃
      FeistelPerm.IdCompressorSeed (P.idBits ℓ) (P.idCompRightUniv ℓ) :=
  (Equiv.arrowCongr (finCongr ((FeistelPerm.idCompressorSeedBits_eq _ _).trans rfl))
    (Equiv.refl (Fin 2))).trans
    (trinomialBitsEquiv 2 (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)))

/-- Exact agreement between `extractIdSeed` and `idSeedBitsEquiv ∘ extractBits`. -/
theorem extractIdSeed_eq_equiv (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w : ℕ}
    (hcl : effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w)
    (mem : ℕ → ℕ) :
    extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem =
      idSeedBitsEquiv P ℓ
        (extractBits streamBase seedBitOff
          (FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)) w mem) :=
  (extractTrinomialSeed_eq_trinomialBitsEquiv hcl (two_mul_effHalfLimbs_mul_effChunkBits _ _)
    mem).trans (congrArg (trinomialBitsEquiv 2 _) (arrowCongr_finCongr_extractBits _ _ _ _ _).symm)

/-- At non-leaf positive levels `j + 1 < P.depth`, `P.nodeHashSeedBits (j + 1)` splits into ID
compressor seed bits plus child router seed bits. -/
theorem nodeHashSeedBits_succ_lt_eq (P : TreeSchedule) {j : ℕ} (hlt : j + 1 < P.depth) :
    P.nodeHashSeedBits (j + 1) =
      FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1)) +
        P.routerSeedBits (j + 1) := by
  simp only [TreeSchedule.nodeHashSeedBits, ite_eq_right (Nat.succ_ne_zero j), ite_eq_left hlt,
    Nat.add_comm]

private theorem nodeHashSeedBits_succ_ge_eq (P : TreeSchedule) {j : ℕ} (hge : ¬j + 1 < P.depth) :
    P.nodeHashSeedBits (j + 1) =
      FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1)) := by
  simp only [TreeSchedule.nodeHashSeedBits, ite_eq_right (Nat.succ_ne_zero j), ite_eq_right hge,
    Nat.zero_add]

/-- Canonical equivalence `(Fin (P.nodeHashSeedBits ℓ) → Fin 2) ≃ P.NodeSeed ℓ`. -/
def nodeSeedBitsEquiv (P : TreeSchedule) :
    ∀ ℓ : ℕ, (Fin (P.nodeHashSeedBits ℓ) → Fin 2) ≃ P.NodeSeed ℓ
  | 0 => (routerSeedBitsEquiv P 0).trans P.nodeSeedZeroEquiv
  | j + 1 =>
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits (j + 1)) (P.idCompRightUniv (j + 1))
    if hlt : j + 1 < P.depth then
      (Equiv.arrowCongr (finCongr (nodeHashSeedBits_succ_lt_eq P hlt)) (Equiv.refl (Fin 2))).trans
        (((Fin.appendEquiv idB (P.routerSeedBits (j + 1))).symm).trans
          ((Equiv.prodCongr (idSeedBitsEquiv P (j + 1)) (routerSeedBitsEquiv P (j + 1))).trans
            (P.nodeSeedInnerEquiv hlt)))
    else
      (Equiv.arrowCongr (finCongr (nodeHashSeedBits_succ_ge_eq P hlt)) (Equiv.refl (Fin 2))).trans
        ((idSeedBitsEquiv P (j + 1)).trans (P.nodeSeedLeafEquiv hlt))

/-- Exact agreement between `extractNodeSeed` and `nodeSeedBitsEquiv ∘ extractBits`. -/
theorem extractNodeSeed_eq_equiv (P : TreeSchedule) {ℓ streamBase nodeBitOff n_clmul w : ℕ}
    (hcl_id : ℓ ≠ 0 →
      effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w)
    (hcl_rt : ℓ < P.depth → ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w)
    (hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w)
    (mem : ℕ → ℕ) :
    extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem =
      nodeSeedBitsEquiv P ℓ (extractBits streamBase nodeBitOff (P.nodeHashSeedBits ℓ) w mem) := by
  cases ℓ with
  | zero =>
    exact (congrArg TreeSchedule.NodeSeed.top (extractRouterSeed_eq_equiv P
      (hcl_rt (Nat.zero_lt_two.trans_le P.two_le_depth))
      (hb_dt (Nat.zero_lt_two.trans_le P.two_le_depth)) mem)).trans
      (P.nodeSeedZeroEquiv_apply _).symm
  | succ j =>
    dsimp only [extractNodeSeed, nodeSeedBitsEquiv]
    split_ifs with hlt
    · simp only [Equiv.trans_apply, arrowCongr_finCongr_extractBits, appendEquiv_symm_extractBits,
        Equiv.prodCongr_apply, Prod.map_apply, P.nodeSeedInnerEquiv_apply,
        ← extractIdSeed_eq_equiv P (hcl_id (Nat.succ_ne_zero j)),
        ← extractRouterSeed_eq_equiv P (hcl_rt hlt) (hb_dt hlt)]
    · simp only [Equiv.trans_apply, arrowCongr_finCongr_extractBits, P.nodeSeedLeafEquiv_apply,
        ← extractIdSeed_eq_equiv P (hcl_id (Nat.succ_ne_zero j))]

/-- Word-range congruence for `extractRouterSeed`. -/
theorem extractRouterSeed_congr (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w)
    (hbd : seedBitOff + P.routerSeedBits ℓ ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem' =
      extractRouterSeed P ℓ streamBase seedBitOff n_clmul w mem := by
  unfold extractRouterSeed
  split_ifs with h
  · exact congrArg _ (extractDoubleTabSeed_congr hw
      (Nat.add_assoc .. ▸ routerSeedBitsEquiv_dt_eq P h ▸ hbd) heq)
  · exact congrArg _ (extractTrinomialSeed_congr hw (routerSeedBitsEquiv_tri_eq P h ▸ hbd) heq)

/-- Word-range congruence for `extractIdSeed`. -/
theorem extractIdSeed_congr (P : TreeSchedule) {ℓ streamBase seedBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w)
    (hbd : seedBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) ≤
      totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem' =
      extractIdSeed P ℓ streamBase seedBitOff n_clmul w mem :=
  extractTrinomialSeed_congr (hdeg := two_mul_effHalfLimbs_mul_effChunkBits _ _) hw
    (FeistelPerm.idCompressorSeedBits_eq .. ▸ hbd) heq

/-- Word-range congruence for `extractNodeSeed`. -/
theorem extractNodeSeed_congr (P : TreeSchedule) {ℓ streamBase nodeBitOff n_clmul w totalBits : ℕ}
    {mem mem' : ℕ → ℕ} (hw : 0 < w)
    (hbd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem' =
      extractNodeSeed P ℓ streamBase nodeBitOff n_clmul w mem := by
  cases ℓ with
  | zero => exact congrArg TreeSchedule.NodeSeed.top (extractRouterSeed_congr P hw hbd heq)
  | succ j =>
    dsimp only [extractNodeSeed]
    split_ifs with hlt
    · rw [nodeHashSeedBits_succ_lt_eq P hlt] at hbd
      exact congrArg₂ _ (extractIdSeed_congr P hw (by omega) heq)
        (extractRouterSeed_congr P hw (by omega) heq)
    · exact congrArg _ (extractIdSeed_congr P hw (nodeHashSeedBits_succ_ge_eq P hlt ▸ hbd) heq)

/-! ## Section 2: Regime-switched hash dispatch and XOR-hash step -/

/-- Runtime parameter record for regime-switched `doubleTabHash` / `trinomialPolyHash`
evaluation. -/
structure RouterEvalParams where
  /-- `1` selects the double-tabulation branch (`evalDoubleTabGenProg`), `0` (or `≠ 1`) selects
  the trinomial branch (`evalTrinomialGenProg`). -/
  usesDoubleTab : ℕ
  /-- Double-tabulation evaluator parameters (used when `usesDoubleTab = 1`). -/
  dt : DoubleTabEvalParams
  /-- Trinomial evaluator parameters (used when `usesDoubleTab ≠ 1`). -/
  tri : TrinomialEvalParams
  deriving DecidableEq

/-- Faithful 18-word register encoding of `RouterEvalParams`. -/
word_enc_structure encRouterEvalParams : RouterEvalParams where
  usesDoubleTab : wordWords, dt : encDoubleTabEvalParams, tri : encTrinomialEvalParams

instance : WordEncoding RouterEvalParams := ⟨18, encRouterEvalParams⟩

/-- Worst-case `Memory.Op` budget of `routerRoundGenProg`. -/
abbrev routerRoundCost (rp : RouterEvalParams) : ℕ :=
  if rp.usesDoubleTab = 1 then
    (2 * rp.dt.c + 2) * rp.dt.d
  else
    trinomialEvalCost rp.tri.halfLimbs rp.tri.kDeg

/-- Scratch footprint of `routerRoundGenProg` (`∅` in the double-tabulation regime). -/
abbrev routerScratchSet (w : ℕ) (rp : RouterEvalParams) : Set ℕ :=
  if rp.usesDoubleTab = 1 then ∅ else triScratchSet w rp.tri

/-- Regime-switched `doubleTabHash` / `trinomialPolyHash` evaluator. -/
def routerRoundGenProg : RouterEvalParams × ℕ → Memory.Prog ℕ
  | (rp, zVal) =>
    if rp.usesDoubleTab = 1 then
      evalDoubleTabGenProg (rp.dt, zVal)
    else
      evalTrinomialGenProg (rp.tri, zVal)

/-- Safety domain for `routerRoundGenProg`. -/
@[expose] def RouterRoundPre (w : ℕ) : RouterEvalParams × ℕ → Memory.State → Prop
  | (rp, zVal), s =>
    if rp.usesDoubleTab = 1 then
      EvalDoubleTabPre w (rp.dt, zVal) s
    else
      EvalTrinomialPre w (rp.tri, zVal) s

/-- Seed-stream word range read by `routerRoundGenProg`. -/
abbrev routerStreamSet (w totalBits : ℕ) (rp : RouterEvalParams) : Set ℕ :=
  if rp.usesDoubleTab = 1 then
    Set.Ico rp.dt.streamBase (rp.dt.streamBase + packedWords totalBits 1 w)
  else
    triStreamSet w totalBits rp.tri

/-- Four-Russians `clmul` table word range read by `routerRoundGenProg` (`∅` in double-tab). -/
abbrev routerClmulSet (w : ℕ) (rp : RouterEvalParams) : Set ℕ :=
  if rp.usesDoubleTab = 1 then ∅ else triClmulSet w rp.tri

/-- Host-level value computed by `routerRoundGenProg` across the double-tabulation and trinomial
regimes. -/
@[expose] noncomputable def routerRoundEval (w t_step U : ℕ) (rp : RouterEvalParams)
    (mem : ℕ → ℕ)
    (hdeg : rp.usesDoubleTab ≠ 1 → 2 * rp.tri.halfLimbs * rp.tri.cEff = 2 * 3 ^ t_step)
    (z : Fin U) : ℕ :=
  if h1 : rp.usesDoubleTab = 1 then
    let θ := extractDoubleTabSeed rp.dt.streamBase rp.dt.seedBitOff rp.dt.c rp.dt.d
      rp.dt.b rp.dt.outBits w mem
    (doubleTabHash rp.dt.c rp.dt.d rp.dt.b U rp.dt.outBits θ.1 θ.2 z).val
  else
    let θ := extractTrinomialSeed rp.tri.streamBase rp.tri.seedBitOff rp.tri.cEff
      rp.tri.halfLimbs rp.tri.kDeg t_step w (hdeg h1) mem
    (trinomialPolyHash t_step rp.tri.kDeg U rp.tri.sOut θ z).val

/-- Memory and parameter validity contract for `routerRoundGenProg` across both regimes. -/
structure RouterRoundValid (w totalBits t_step : ℕ) (rp : RouterEvalParams)
    (s : Memory.State) : Prop where
  /-- Word width match in double-tabulation mode. -/
  dt_w_eq : rp.usesDoubleTab = 1 → rp.dt.w = w
  /-- Seed-stream bit bound in double-tabulation mode. -/
  dt_seed_end_le : rp.usesDoubleTab = 1 →
    rp.dt.seedBitOff + rp.dt.c * rp.dt.d * 2 ^ rp.dt.b * rp.dt.b +
      rp.dt.d * 2 ^ rp.dt.b * rp.dt.outBits ≤ totalBits
  /-- Stream allocation bound in double-tabulation mode. -/
  dt_stream_le_frontier : rp.usesDoubleTab = 1 →
    rp.dt.streamBase + packedWords totalBits 1 w ≤ s.frontier
  /-- Trinomial parameter validity in trinomial mode. -/
  tri_vp : rp.usesDoubleTab ≠ 1 → TrinomialParamsValid w totalBits t_step rp.tri s
  /-- Four-Russians `clmul` table representation in trinomial mode. -/
  tri_tab : rp.usesDoubleTab ≠ 1 → ClmulTabRep rp.tri.clmulBase rp.tri.bTri w s.mem
  /-- Word-fit bound for the trinomial degree `2 * 3 ^ t_step`. -/
  tri_fit_deg : rp.usesDoubleTab ≠ 1 → Fits w (2 * 3 ^ t_step)

namespace RouterRoundValid

/-- Positivity of `w` from `RouterRoundValid` and `Memory.WellFormed`. -/
theorem w_pos {w totalBits t_step : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hr : RouterRoundValid w totalBits t_step rp s) (hwf : Memory.WellFormed w s) : 0 < w :=
  if h1 : rp.usesDoubleTab = 1 then
    Bitstream.pos_of_packedWords_le hwf (hr.dt_stream_le_frontier h1)
  else (hr.tri_vp h1).w_pos

/-- Limb-degree identity `2 * halfLimbs * cEff = 2 * 3 ^ t_step` in the trinomial regime. -/
theorem deg_eq {w totalBits t_step : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hr : RouterRoundValid w totalBits t_step rp s) (h0 : rp.usesDoubleTab ≠ 1) :
    2 * rp.tri.halfLimbs * rp.tri.cEff = 2 * 3 ^ t_step :=
  (hr.tri_vp h0).two_mul_halfLimbs_mul_cEff

/-- Transport `RouterRoundValid` across `Memory.Modifies S` when `S` is disjoint from
`routerClmulSet`. -/
theorem of_modifies {w totalBits t_step : ℕ} {rp : RouterEvalParams}
    {s s' : Memory.State} {S : Set ℕ} (hr : RouterRoundValid w totalBits t_step rp s)
    (hmod : Memory.Modifies S s s') (hdisj : Disjoint S (routerClmulSet w rp)) :
    RouterRoundValid w totalBits t_step rp s' :=
  ⟨hr.dt_w_eq, hr.dt_seed_end_le, fun h1 => (hr.dt_stream_le_frontier h1).trans hmod.1,
    fun h0 => (hr.tri_vp h0).with_frontier hmod.1,
    fun h0 => (hr.tri_vp h0).clmulTabRep_of_modifies (hr.tri_tab h0) hmod
      (by simpa only [routerClmulSet, ite_eq_right h0] using hdisj),
    hr.tri_fit_deg⟩

/-- Invariance of `routerRoundEval` across `Memory.Modifies S` when `S` is disjoint from
`routerStreamSet`. -/
theorem eval_eq_of_modifies {w totalBits t_step U : ℕ} {rp : RouterEvalParams}
    {s s' : Memory.State} {S : Set ℕ} (hr : RouterRoundValid w totalBits t_step rp s)
    (hw : 0 < w) (hmod : Memory.Modifies S s s')
    (hdisj : Disjoint S (routerStreamSet w totalBits rp)) (z : Fin U) :
    routerRoundEval w t_step U rp s'.mem hr.deg_eq z =
      routerRoundEval w t_step U rp s.mem hr.deg_eq z := by
  dsimp only [routerRoundEval]
  split_ifs with h1
  · rw [extractDoubleTabSeed_congr hw (hr.dt_seed_end_le h1) fun a hlo hhi =>
      Block.mem_eq_of_modifies_disjoint (b := ⟨rp.dt.streamBase, packedWords totalBits 1 w⟩)
        (hr.dt_stream_le_frontier h1) hmod
        (by simpa only [routerStreamSet, ite_eq_left h1] using hdisj) a ⟨hlo, hhi⟩]
  · rw [extractTrinomialSeed_of_modifies (hr.tri_vp h1) (hr.deg_eq h1) hmod
      (by simpa only [routerStreamSet, ite_eq_right h1] using hdisj)]

/-- Router scratch writes are disjoint from `routerStreamSet`. -/
theorem scratch_disjoint_stream {w totalBits t_step : ℕ} {rp : RouterEvalParams}
    {s : Memory.State} (hr : RouterRoundValid w totalBits t_step rp s) :
    Disjoint (routerScratchSet w rp) (routerStreamSet w totalBits rp) := by
  dsimp only [routerScratchSet, routerStreamSet]
  split_ifs with h1 <;>
    first | exact Set.empty_disjoint _ | exact triScratch_disjoint_stream (hr.tri_vp h1)

/-- Router scratch writes are disjoint from `routerClmulSet`. -/
theorem scratch_disjoint_clmul {w totalBits t_step : ℕ} {rp : RouterEvalParams}
    {s : Memory.State} (hr : RouterRoundValid w totalBits t_step rp s) :
    Disjoint (routerScratchSet w rp) (routerClmulSet w rp) := by
  dsimp only [routerScratchSet, routerClmulSet]
  split_ifs with h1 <;>
    first | exact Set.empty_disjoint _ | exact triScratch_disjoint_clmul (hr.tri_vp h1)

end RouterRoundValid

/-- `Memory.FramedTriple` specification of `routerRoundGenProg` across both regimes. -/
theorem routerRoundGenProg_framedTriple {w totalBits t_step U : ℕ} {rp : RouterEvalParams}
    {z : Fin U} {s₀ : Memory.State} (hr : RouterRoundValid w totalBits t_step rp s₀)
    (hz_fit : rp.usesDoubleTab ≠ 1 → Fits w z.val)
    (hz_deg : rp.usesDoubleTab ≠ 1 → z.val < 2 ^ (2 * 3 ^ t_step))
    (hwf₀ : Memory.WellFormed w s₀) :
    Memory.FramedTriple w s₀ (routerRoundGenProg (rp, z.val)) (routerRoundCost rp)
      (routerScratchSet w rp) fun r t =>
        r = routerRoundEval w t_step U rp s₀.mem hr.deg_eq z ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  dsimp only [routerRoundGenProg, routerRoundCost, routerScratchSet, routerRoundEval]
  split_ifs with h1
  · exact (evalDoubleTabGenProg_framedTriple (hr.dt_w_eq h1) (hr.w_pos hwf₀)
      (hr.dt_seed_end_le h1) (hr.dt_stream_le_frontier h1) (z := z)).mono le_rfl
      fun _ _ ⟨hres, ht⟩ => ⟨hres, ht ▸ rfl, ht ▸ hwf₀⟩
  · exact evalTrinomialGenProg_framedTriple (hr.tri_vp h1) hwf₀ (hr.tri_tab h1)
      (hz_fit h1) (hz_deg h1) (hr.tri_fit_deg h1) (z := z)

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for `routerRoundGenProg`. -/
theorem realizes_routerRoundGen :
    Realizes .exact routerRoundGenProg
      (WordEncoding.encode (α := RouterEvalParams × ℕ))
      (WordEncoding.encode (α := ℕ))
      RouterRoundPre (fun _ _ => 0) := by
  realize [realizes_evalDoubleTabGen, realizes_evalTrinomialGen]
  · rcases d with ⟨rp, zVal⟩
    dsimp only [RouterRoundPre] at h
    split_ifs at h
    · exact Nat.one_lt_two_pow (Nat.lt_of_le_of_lt (Nat.zero_le _) h.choose_spec.2.1).ne'
    · exact Nat.one_lt_two_pow h.choose_spec.choose_spec.1.w_pos.ne'
  · simpa only [RouterRoundPre, ite_eq_left hc] using h
  · simpa only [RouterRoundPre, ite_eq_right hc] using h

/-- XOR-hash step `(xL, xR) ↦ (xL ^^^ trinomialPolyHash ... xR, xR)` (the Feistel primitive
underlying `FeistelPerm.idCompressorPerm`). -/
def idCompressorGenProg : TrinomialEvalParams × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (tp, (xL, xR)) => do
    let f ← evalTrinomialGenProg (tp, xR)
    pure (xL ^^^ f, xR)

/-- Safety domain for `idCompressorGenProg`. -/
@[expose] def IdCompressorPre (w : ℕ) : TrinomialEvalParams × (ℕ × ℕ) → Memory.State → Prop
  | (tp, (_, xR)), s => EvalTrinomialPre w (tp, xR) s

/-- `Memory.FramedTriple` specification of `idCompressorGenProg`. -/
theorem idCompressorGenProg_framedTriple {w totalBits t_step U xL : ℕ} {tp : TrinomialEvalParams}
    {z : Fin U} {s₀ : Memory.State}
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀) (hwf₀ : Memory.WellFormed w s₀)
    (htab₀ : ClmulTabRep tp.clmulBase tp.bTri w s₀.mem) (hz_fit : Fits w z.val)
    (hz_deg : z.val < 2 ^ (2 * 3 ^ t_step)) (hfit_deg : Fits w (2 * 3 ^ t_step)) :
    let θ := extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
      t_step w hvp.two_mul_halfLimbs_mul_cEff s₀.mem
    Memory.FramedTriple w s₀ (idCompressorGenProg (tp, (xL, z.val)))
      (trinomialEvalCost tp.halfLimbs tp.kDeg) (triScratchSet w tp) fun r t =>
        r = (xL ^^^ (trinomialPolyHash t_step tp.kDeg U tp.sOut θ z).val, z.val) ∧
        t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  rw [idCompressorGenProg, bind_pure_comp]
  exact ((evalTrinomialGenProg_framedTriple hvp hwf₀ htab₀ hz_fit hz_deg hfit_deg (z := z)).mono
    le_rfl fun _ _ ⟨hf, hfr, hwf⟩ => ⟨hf ▸ rfl, hfr, hwf⟩).map _

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for `idCompressorGenProg`. -/
theorem realizes_idCompressorGen :
    Realizes .exact idCompressorGenProg
      (WordEncoding.encode (α := TrinomialEvalParams × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      IdCompressorPre (fun _ _ => 0) := by
  realize [realizes_evalTrinomialGen]
  · exact h
  · rcases d with ⟨tp, xL, xR⟩
    obtain ⟨totalBits, t_step, hvp, htab, hxR, hxR_deg, hfit_deg⟩ := h
    have hxL : Fits w xL := by
      have h' : Fits w (appendWords WordEncoding.encode (appendWords WordEncoding.encode
          WordEncoding.encode) (tp, xL, xR) (Fin.natAdd _ (Fin.castAdd _ 0))) := hwords _
      rwa [appendWords_natAdd, appendWords_castAdd] at h'
    exact (framedTriple_iff_realization.mp (evalTrinomialGenProg_framedTriple hvp hmem htab hxR
      hxR_deg hfit_deg (z := (⟨xR, Nat.lt_succ_self xR⟩ : Fin (xR + 1))))).2.2.2.1 ▸
      Nat.xor_lt_two_pow hxL ((trinomialPolyHash _ _ _ _ _ _).isLt.trans
        (Nat.pow_lt_pow_right Nat.one_lt_two hvp.sOut_lt_w))

/-! ## Section 3: Two-call composition, pure level agreement, and Word-RAM layout bridges -/

/-- Sequential router-then-ID `Memory.FramedTriple` composition across both router regimes. -/
theorem routerThenId_framedTriple {w totalBitsR t_stepR U_R totalBitsI t_stepI U_I : ℕ}
    {rp : RouterEvalParams} {zR : Fin U_R} {tp_id : TrinomialEvalParams} {xL' : ℕ} {zI : Fin U_I}
    {s₀ : Memory.State} {γ : Type} (out : ℕ → ℕ × ℕ → γ)
    (hr : RouterRoundValid w totalBitsR t_stepR rp s₀)
    (hzR_fit : rp.usesDoubleTab ≠ 1 → Fits w zR.val)
    (hzR_deg : rp.usesDoubleTab ≠ 1 → zR.val < 2 ^ (2 * 3 ^ t_stepR))
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hzI_fit : Fits w zI.val) (hzI_deg : zI.val < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hdisj_stream : Disjoint (routerScratchSet w rp) (triStreamSet w totalBitsI tp_id))
    (hdisj_clmul : Disjoint (routerScratchSet w rp) (triClmulSet w tp_id))
    (cont : ℕ → Memory.Prog (ℕ × ℕ))
    (hcont : ∀ f_r, f_r = routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq zR →
      cont f_r = idCompressorGenProg (tp_id, (xL', zI.val))) :
    let fR_val := routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq zR
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let idRes := (xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val,
      zI.val)
    Memory.FramedTriple w s₀
      (do
        let r₁ ← routerRoundGenProg (rp, zR.val)
        let r₂ ← cont r₁
        pure (out r₁ r₂))
      (routerRoundCost rp + trinomialEvalCost tp_id.halfLimbs tp_id.kDeg)
      (routerScratchSet w rp ∪ triScratchSet w tp_id)
      fun r t => r = out fR_val idRes ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  refine (routerRoundGenProg_framedTriple hr hzR_fit hzR_deg hwf₀).call Set.subset_union_left
    fun f_r t₁ ⟨hf_r, hfr₁, hwf₁⟩ hmod₁ => ?_
  rw [hf_r, hcont _ rfl, bind_pure_comp]
  exact (((idCompressorGenProg_framedTriple (xL := xL') (hvpI.with_frontier hfr₁.symm.le) hwf₁
    (hvpI.clmulTabRep_of_modifies htabI hmod₁ hdisj_clmul) hzI_fit hzI_deg hfit_degI).frame_mono
    Set.subset_union_right).mono le_rfl fun _ _ ⟨hr₂, hfr₂, hwf₂⟩ =>
      ⟨by rw [hr₂, extractTrinomialSeed_of_modifies hvpI hvpI.two_mul_halfLimbs_mul_cEff hmod₁
        hdisj_stream], hfr₂.trans hfr₁, hwf₂⟩).map (out _)

/-- Sequential ID-then-router `Memory.FramedTriple` composition across both router regimes. -/
theorem idThenRouter_framedTriple {w totalBitsI t_stepI U_I totalBitsR t_stepR U_R : ℕ}
    {tp_id : TrinomialEvalParams} {xL' : ℕ} {zI : Fin U_I} {rp : RouterEvalParams}
    {zR : Fin U_R} {s₀ : Memory.State} {γ : Type} (out : ℕ → ℕ → γ)
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hzI_fit : Fits w zI.val) (hzI_deg : zI.val < 2 ^ (2 * 3 ^ t_stepI))
    (hfit_degI : Fits w (2 * 3 ^ t_stepI)) (hwf₀ : Memory.WellFormed w s₀)
    (hr : RouterRoundValid w totalBitsR t_stepR rp s₀)
    (hzR_fit : rp.usesDoubleTab ≠ 1 → Fits w zR.val)
    (hzR_deg : rp.usesDoubleTab ≠ 1 → zR.val < 2 ^ (2 * 3 ^ t_stepR))
    (hdisj_stream : Disjoint (triScratchSet w tp_id) (routerStreamSet w totalBitsR rp))
    (hdisj_clmul : Disjoint (triScratchSet w tp_id) (routerClmulSet w rp))
    (cont : ℕ × ℕ → Memory.Prog ℕ)
    (hcont : ∀ primL,
      let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
        tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
      primL = xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val →
      cont (primL, zI.val) = routerRoundGenProg (rp, zR.val)) :
    let θ_id := extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff
      tp_id.halfLimbs tp_id.kDeg t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem
    let primL := xL' ^^^ (trinomialPolyHash t_stepI tp_id.kDeg U_I tp_id.sOut θ_id zI).val
    let fR_val := routerRoundEval w t_stepR U_R rp s₀.mem hr.deg_eq zR
    Memory.FramedTriple w s₀
      (do
        let r₁ ← idCompressorGenProg (tp_id, (xL', zI.val))
        let r₂ ← cont r₁
        pure (out r₁.1 r₂))
      (trinomialEvalCost tp_id.halfLimbs tp_id.kDeg + routerRoundCost rp)
      (triScratchSet w tp_id ∪ routerScratchSet w rp)
      fun r t => r = out primL fR_val ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t := by
  refine (idCompressorGenProg_framedTriple (xL := xL') hvpI hwf₀ htabI hzI_fit hzI_deg
    hfit_degI).call Set.subset_union_left fun r₁ t₁ ⟨hr₁, hfr₁, hwf₁⟩ hmod₁ => ?_
  rw [hr₁, hcont _ rfl, bind_pure_comp]
  exact (((routerRoundGenProg_framedTriple (hr.of_modifies hmod₁ hdisj_clmul) hzR_fit hzR_deg
    hwf₁).frame_mono Set.subset_union_right).mono le_rfl fun _ _ ⟨hr₂, hfr₂, hwf₂⟩ =>
      ⟨by rw [hr₂, hr.eval_eq_of_modifies (hr.w_pos hwf₀) hmod₁ hdisj_stream zR],
        hfr₂.trans hfr₁, hwf₂⟩).map (out _)

/-- Transport `TrinomialEvalParams` seed extraction, `ClmulTabRep`, `RouterRoundValid`, and
disjointness invariants across forward `routerScratchSet ∪ triScratchSet` writes. -/
theorem routerId_roundtrip_transport {w totalBitsR t_stepR totalBitsI t_stepI : ℕ}
    {rp : RouterEvalParams} {tp_id : TrinomialEvalParams} {s₀ t₁ : Memory.State}
    (hr : RouterRoundValid w totalBitsR t_stepR rp s₀)
    (hvpI : TrinomialParamsValid w totalBitsI t_stepI tp_id s₀)
    (htabI : ClmulTabRep tp_id.clmulBase tp_id.bTri w s₀.mem)
    (hmod₁ : Memory.Modifies (routerScratchSet w rp ∪ triScratchSet w tp_id) s₀ t₁)
    (hdisj_stream : Disjoint (routerScratchSet w rp) (triStreamSet w totalBitsI tp_id))
    (hdisj_clmul : Disjoint (routerScratchSet w rp) (triClmulSet w tp_id))
    (hdisj_rstream : Disjoint (triScratchSet w tp_id) (routerStreamSet w totalBitsR rp))
    (hdisj_rclmul : Disjoint (triScratchSet w tp_id) (routerClmulSet w rp)) :
    extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff tp_id.halfLimbs tp_id.kDeg
      t_stepI w hvpI.two_mul_halfLimbs_mul_cEff t₁.mem =
    extractTrinomialSeed tp_id.streamBase tp_id.seedBitOff tp_id.cEff tp_id.halfLimbs tp_id.kDeg
      t_stepI w hvpI.two_mul_halfLimbs_mul_cEff s₀.mem ∧
    ClmulTabRep tp_id.clmulBase tp_id.bTri w t₁.mem ∧
    RouterRoundValid w totalBitsR t_stepR rp t₁ ∧
    Disjoint (routerScratchSet w rp ∪ triScratchSet w tp_id) (routerStreamSet w totalBitsR rp) :=
  ⟨extractTrinomialSeed_of_modifies hvpI hvpI.two_mul_halfLimbs_mul_cEff hmod₁
      (Set.disjoint_union_left.mpr ⟨hdisj_stream, triScratch_disjoint_stream hvpI⟩),
    hvpI.clmulTabRep_of_modifies htabI hmod₁
      (Set.disjoint_union_left.mpr ⟨hdisj_clmul, triScratch_disjoint_clmul hvpI⟩),
    hr.of_modifies hmod₁
      (Set.disjoint_union_left.mpr ⟨hr.scratch_disjoint_clmul, hdisj_rclmul⟩),
    Set.disjoint_union_left.mpr ⟨hr.scratch_disjoint_stream, hdisj_rstream⟩⟩

/-- Pure parameter-agreement contract matching `tp : TrinomialEvalParams` to level trinomial
parameters `(streamBase, bitOff, n_clmul, U, sOut, kDeg)` without state, allocation, or
`clmul` table hypotheses. -/
structure TrinomialLevelAgree (streamBase bitOff n_clmul U sOut kDeg : ℕ)
    (tp : TrinomialEvalParams) : Prop where
  /-- Seed-stream base word address equality. -/
  stream_eq : tp.streamBase = streamBase
  /-- Bitstream start offset equality. -/
  off_eq : tp.seedBitOff = bitOff
  /-- Effective chunk bit width equality. -/
  cEff_eq : tp.cEff = ClmulTabProg.effChunkBits n_clmul (trinomialStep U sOut)
  /-- Polynomial degree bound equality. -/
  kDeg_eq : tp.kDeg = kDeg
  /-- Output bit width equality. -/
  sOut_eq : tp.sOut = sOut

/-- Derived half-limb count equality from `TrinomialLevelAgree.cEff_eq` and the limb-degree
product identity `2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ trinomialStep U sOut`. -/
theorem TrinomialLevelAgree.half_eq {streamBase bitOff n_clmul U sOut kDeg : ℕ}
    {tp : TrinomialEvalParams}
    (hagree : TrinomialLevelAgree streamBase bitOff n_clmul U sOut kDeg tp)
    (hdeg : 2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ trinomialStep U sOut) :
    tp.halfLimbs = effHalfLimbs n_clmul (trinomialStep U sOut) := by
  refine Nat.eq_of_mul_eq_mul_right (effChunkBits_pos n_clmul (trinomialStep U sOut)) ?_
  have := effHalfLimbs_mul_effChunkBits n_clmul (trinomialStep U sOut)
  simp only [hagree.cEff_eq, Nat.mul_assoc] at hdeg; omega

private theorem trinomialLevelAgree_hash_eq
    {streamBase bitOff n_clmul w U sOut kDeg : ℕ}
    {tp : TrinomialEvalParams} {mem : ℕ → ℕ}
    (hagree : TrinomialLevelAgree streamBase bitOff n_clmul U sOut kDeg tp)
    (hdeg : 2 * tp.halfLimbs * tp.cEff = 2 * 3 ^ trinomialStep U sOut)
    (z : Fin U) :
    (trinomialPolyHash (trinomialStep U sOut) kDeg U sOut
      (extractTrinomialSeed streamBase bitOff
        (ClmulTabProg.effChunkBits n_clmul (trinomialStep U sOut))
        (effHalfLimbs n_clmul (trinomialStep U sOut)) kDeg (trinomialStep U sOut) w
        (two_mul_effHalfLimbs_mul_effChunkBits n_clmul (trinomialStep U sOut)) mem) z).val =
    (trinomialPolyHash (trinomialStep U sOut) tp.kDeg U tp.sOut
      (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
        (trinomialStep U sOut) w hdeg mem) z).val := by
  rcases tp with ⟨_, _, _, _, _, _, _, _, _, _⟩
  have hh := hagree.half_eq hdeg
  rcases hagree with ⟨hs, ho, hc, hk, hsOut⟩
  dsimp only at hs ho hc hh hk hsOut
  subst hs ho hc hh hk hsOut
  rfl

/-- Shared Word-RAM trinomial layout contract extending `TrinomialLevelAgree` with state validity
and `clmul` table representation. -/
structure TrinomialLevelLayout (streamBase bitOff n_clmul w totalBits U sOut kDeg : ℕ)
    (tp : TrinomialEvalParams) (s : Memory.State) : Prop extends
    TrinomialLevelAgree streamBase bitOff n_clmul U sOut kDeg tp where
  /-- Trinomial parameter validity against `s`. -/
  vp : TrinomialParamsValid w totalBits (trinomialStep U sOut) tp s
  /-- Four-Russians `clmul` table representation against `s.mem`. -/
  tab : ClmulTabRep tp.clmulBase tp.bTri w s.mem

/-- Derived half-limb count equality on `TrinomialLevelLayout`. -/
theorem TrinomialLevelLayout.half_eq {streamBase bitOff n_clmul w totalBits U sOut kDeg : ℕ}
    {tp : TrinomialEvalParams} {s : Memory.State}
    (hlay : TrinomialLevelLayout streamBase bitOff n_clmul w totalBits U sOut kDeg tp s) :
    tp.halfLimbs = effHalfLimbs n_clmul (trinomialStep U sOut) :=
  hlay.toTrinomialLevelAgree.half_eq hlay.vp.two_mul_halfLimbs_mul_cEff

/-- Pure parameter-agreement contract matching `rp : RouterEvalParams` to `P.routerRound ℓ`
without `Memory.State`, allocation bounds, or `clmul` table hypotheses. -/
structure RouterLevelAgree (P : TreeSchedule) (ℓ streamBase bitOff n_clmul w : ℕ)
    (rp : RouterEvalParams) : Prop where
  /-- Regime flag agreement with `P.usesDoubleTabRouter ℓ`. -/
  uses_iff : rp.usesDoubleTab = 1 ↔ P.usesDoubleTabRouter ℓ
  /-- Double-tabulation bundle field equality. -/
  dt_eq : P.usesDoubleTabRouter ℓ →
    rp.dt = ⟨w, streamBase, bitOff, FeistelPerm.childRouterChars P.epsInv,
      2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv * FeistelPerm.childRouterChars P.epsInv,
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ), P.branchBits ℓ⟩
  /-- Pure trinomial parameter agreement at router output universe, branch width, and degree. -/
  tri_agree : ¬P.usesDoubleTabRouter ℓ →
    TrinomialLevelAgree streamBase bitOff n_clmul
      (P.routerRightUniv ℓ) (P.branchBits ℓ)
      (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) rp.tri

/-- Concrete Word-RAM layout extending `RouterLevelAgree` with allocation bounds, trinomial
parameter validity, and `clmul` table representation. -/
structure RouterLevelLayout (P : TreeSchedule) (ℓ streamBase bitOff n_clmul w totalBits : ℕ)
    (rp : RouterEvalParams) (s : Memory.State) : Prop extends
    RouterLevelAgree P ℓ streamBase bitOff n_clmul w rp where
  /-- Double-tabulation bitstream and frontier bounds. -/
  dt_bounds : P.usesDoubleTabRouter ℓ →
    bitOff + P.routerSeedBits ℓ ≤ totalBits ∧
    streamBase + packedWords totalBits 1 w ≤ s.frontier
  /-- Trinomial parameter validity against `s`. -/
  tri_vp : ¬P.usesDoubleTabRouter ℓ →
    TrinomialParamsValid w totalBits (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
      rp.tri s
  /-- Four-Russians `clmul` table representation against `s.mem`. -/
  tri_tab : ¬P.usesDoubleTabRouter ℓ → ClmulTabRep rp.tri.clmulBase rp.tri.bTri w s.mem

/-- Pure parameter-agreement contract matching `FeistelPerm.idCompressorRound` on `extractIdSeed`
at `tp`. -/
abbrev IdLevelAgree (P : TreeSchedule) (ℓ streamBase bitOff n_clmul : ℕ)
    (tp : TrinomialEvalParams) : Prop :=
  TrinomialLevelAgree streamBase bitOff n_clmul (P.idCompRightUniv ℓ) (P.idBits ℓ) 2 tp

/-- Concrete Word-RAM layout realizing `FeistelPerm.idCompressorRound` on `extractIdSeed` at
`tp`. -/
abbrev IdLevelLayout (P : TreeSchedule) (ℓ streamBase bitOff n_clmul w totalBits : ℕ)
    (tp : TrinomialEvalParams) (s : Memory.State) : Prop :=
  TrinomialLevelLayout streamBase bitOff n_clmul w totalBits
    (P.idCompRightUniv ℓ) (P.idBits ℓ) 2 tp s

private theorem fits_deg_of_trinomial {w totalBits t_step : ℕ} {tp : TrinomialEvalParams}
    {s : Memory.State} (hvp : TrinomialParamsValid w totalBits t_step tp s) (hk : 1 ≤ tp.kDeg) :
    Fits w (2 * 3 ^ t_step) :=
  ((Nat.le_mul_of_pos_left _ hk).trans ((Nat.le_add_left _ _).trans hvp.seed_end_le)).trans_lt
    hvp.fits_totalBits

/-- Degree-bound word fit `Fits w (2 * 3 ^ t_step)` implied by `IdLevelLayout`. -/
theorem idLevelLayout_fit_deg {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {tp : TrinomialEvalParams} {s : Memory.State}
    (hlay : IdLevelLayout P ℓ streamBase bitOff n_clmul w totalBits tp s) :
    Fits w (2 * 3 ^ trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) :=
  fits_deg_of_trinomial hlay.vp (by simp only [hlay.kDeg_eq]; omega)

/-- Build `RouterRoundValid` from `RouterLevelLayout` across both router regimes. -/
theorem routerLevelLayout_valid {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {totalBits : ℕ} {rp : RouterEvalParams} {s : Memory.State}
    (hlay : RouterLevelLayout P ℓ streamBase bitOff n_clmul w totalBits rp s) :
    RouterRoundValid w totalBits (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) rp s where
  dt_w_eq h1 := by rw [hlay.dt_eq (hlay.uses_iff.mp h1)]
  dt_seed_end_le h1 := by
    have := routerSeedBitsEquiv_dt_eq P (hlay.uses_iff.mp h1) ▸
      (hlay.dt_bounds (hlay.uses_iff.mp h1)).1
    simp only [hlay.dt_eq (hlay.uses_iff.mp h1)]; omega
  dt_stream_le_frontier h1 :=
    congrArg DoubleTabEvalParams.streamBase (hlay.dt_eq (hlay.uses_iff.mp h1)) ▸
      (hlay.dt_bounds (hlay.uses_iff.mp h1)).2
  tri_vp h0 := hlay.tri_vp (mt hlay.uses_iff.mpr h0)
  tri_tab h0 := hlay.tri_tab (mt hlay.uses_iff.mpr h0)
  tri_fit_deg h0 := fits_deg_of_trinomial (hlay.tri_vp (mt hlay.uses_iff.mpr h0))
    (by simp only [(hlay.tri_agree (mt hlay.uses_iff.mpr h0)).kDeg_eq,
      FeistelPerm.childRouterHalfInd_eq]; omega)

/-- Equivalence between `TreeSchedule.routerRound` on `extractRouterSeed` and `routerRoundEval`
under pure `RouterLevelAgree` and trinomial limb-degree agreement. -/
theorem routerRound_eq_extractRouterSeed {P : TreeSchedule}
    {ℓ streamBase bitOff n_clmul w : ℕ} {rp : RouterEvalParams} {mem : ℕ → ℕ}
    (hagree : RouterLevelAgree P ℓ streamBase bitOff n_clmul w rp)
    (hdeg : rp.usesDoubleTab ≠ 1 →
      2 * rp.tri.halfLimbs * rp.tri.cEff =
        2 * 3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
    (z : Fin (P.routerRightUniv ℓ)) :
    (P.routerRound ℓ (extractRouterSeed P ℓ streamBase bitOff n_clmul w mem) z).val =
      routerRoundEval w (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
        (P.routerRightUniv ℓ) rp mem hdeg z := by
  unfold extractRouterSeed routerRoundEval
  split_ifs with h1 h2 h3
  · rw [TreeSchedule.routerRound_doubleTab, FeistelPerm.childRouterRound_apply, hagree.dt_eq h1]
  · exact absurd (hagree.uses_iff.mpr h1) h2
  · exact absurd (hagree.uses_iff.mp h3) h1
  · exact (congrArg Fin.val (TreeSchedule.routerRound_trinomial P ℓ h1 _ z)).trans
      (trinomialLevelAgree_hash_eq (hagree.tri_agree h1) (hdeg h3) z)

/-- Equivalence between `FeistelPerm.idCompressorRound` on `extractIdSeed` and `trinomialPolyHash`
under pure `IdLevelAgree` and trinomial limb-degree agreement. -/
theorem idCompressor_eq_extractIdSeed {P : TreeSchedule} {ℓ streamBase bitOff n_clmul w : ℕ}
    {tp : TrinomialEvalParams} {mem : ℕ → ℕ}
    (hagree : IdLevelAgree P ℓ streamBase bitOff n_clmul tp)
    (hdeg : 2 * tp.halfLimbs * tp.cEff =
      2 * 3 ^ trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ))
    (z : Fin (P.idCompRightUniv ℓ)) :
    (FeistelPerm.idCompressorRound (P.idBits ℓ) (P.idCompRightUniv ℓ)
        (extractIdSeed P ℓ streamBase bitOff n_clmul w mem) z).val =
      (trinomialPolyHash (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) tp.kDeg
        (P.idCompRightUniv ℓ) tp.sOut
        (extractTrinomialSeed tp.streamBase tp.seedBitOff tp.cEff tp.halfLimbs tp.kDeg
          (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) w hdeg mem) z).val := by
  rw [FeistelPerm.idCompressorRound_apply]
  exact trinomialLevelAgree_hash_eq hagree hdeg z

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
