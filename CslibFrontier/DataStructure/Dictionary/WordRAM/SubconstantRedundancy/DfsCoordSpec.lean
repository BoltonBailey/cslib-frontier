/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeCore
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeQuery
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask

/-!
# Coordinate-Routing Specifications and First-Hit Query Reductions

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.1, 5.3,
and 5.6, `arXiv:2310.20536v1`). Bridges `RouterEvalProg`, `PrimStepCoordProg`, and `StepCoordProg`
with `SeedEvalReady` and pure `TreeCore`/`TreeQuery` first-hit lemmas.

`SeedEvalReady`, `SeedEvalPost`, `ScratchSafeAt`, the canonical builders, telescoping helpers, and
framed routing specs are original formalization infrastructure over `StepCoordProg` and `TreeCore`.

## Main definitions

* `cumBranchFrom`: cumulative branching bits across consecutive levels.
* `cumRemFrom`: cumulative Feistel remainder bits across consecutive levels.
* `packRelCoord`: bit-packed encoding of `(v, id, quot)` into one machine word.
* `unpackRelCoord`: inverse `LevelCoordWord` projection from a packed relative coordinate word.
* `mkIdTriParams`: canonical trinomial parameters for a level ID compressor.
* `mkRouterEvalParams`: canonical router parameters for a level.
* `mkRouterTemplate`: zero-offset router parameter template for a level.
* `mkPrimZeroOneParams`: canonical parameter record for level `0 ↔ 1` routing.
* `mkStepCoordParams`: canonical parameter record for edge `m ↔ m + 1` routing.
* `routerRoundCostBound`: worst-case memory cost bound for `routerRoundGenProg`.
* `idCompressorCostBound`: worst-case memory cost bound for `idCompressorGenProg`.
* `ScratchSafeAt`: scratch word-fit and disjointness predicate for trinomial evaluation.
* `SeedEvalReady`: machine-state readiness bundle across router and ID-compressor levels.
* `SeedEvalPost`: postcondition combining an output value with `SeedEvalReady` preservation.

## Main results

* `readBitsAt_congr_of_slice`: bitstream sub-slice congruence for `readBitsAt`.
* `extractBits_congr_of_slice`: bitstream sub-slice congruence for `extractBits`.
* `extractNodeSeed_congr_of_slice`: node-seed congruence under slice equality.
* `cumBranchBits_mono`: monotonicity of `TreeSchedule.cumBranchBits`.
* `cumBranchFrom_succ`: successor step identity for `cumBranchFrom`.
* `numNodes_div_eq_two_pow_cumBranchFrom`: level node-count ratio as a power of two.
* `telescoping_coord_bits`: telescoping equality relating cumulative branch, ID, and remainder bits.
* `packRelCoord_lt`: bit-width bound for `packRelCoord`.
* `unpackRelCoord_packRelCoord`: round-trip correctness for `packRelCoord` and `unpackRelCoord`.
* `SeedEvalReady.congr_outside`: preservation of `SeedEvalReady` outside the `clmul` table slice.
* `SeedEvalReady.dt_charBits_lt_w`: character bit width `< w` for double-tabled child routers.
* `routerScratch_disjoint_of_ready`: router scratch disjointness from the bitstream, `clmul` table,
  and below `scratchBase`.
* `routerRoundCost_eq_bound`: agreement between `routerRoundCost` and `routerRoundCostBound`.
* `routerRoundProg_spec`: framed `SeedEvalReady` specification for `routerRoundGenProg`.
* `idCompressorProg_spec`: framed `SeedEvalReady` specification for `idCompressorGenProg`.
* `primZeroToCoordOneProg_spec`: framed `0 → 1` coordinate-routing specification.
* `coordOneToPrimZeroProg_spec`: framed `1 → 0` inverse coordinate-routing specification.
* `stepCoordFwdProg_spec`: framed `m → m + 1` forward coordinate-routing specification.
* `stepCoordFwdGlobal_spec`: global-level specialization of `stepCoordFwdProg_spec`.
* `stepCoordInvProg_spec`: framed `m + 1 → m` inverse coordinate-routing specification.
* `storeLvl_eq_of_mem_nodeDom`: exact storage-level characterization for keys in a node domain.
* `nodeQuery_match_eq_of_mem_nodeDom`: `nodeQuery` hit characterization inside a node domain.
* `eq_none_of_misses`: missed-query characterization for keys not stored at a level.
* `storeLvl_ne_of_nodeQuery_miss`: non-membership of `storeLvl` from a missed `nodeQuery`.

## Implementation notes

* `routerSeedBits_dt_bounds`: lower and upper width bounds for double-tabled child routers
  (`1 ≤ c`, `1 ≤ c * d`, `c * d * 2 ^ b ≤ P.routerSeedBits ℓ`, and
  `c * b + P.branchBits ℓ ≤ P.routerSeedBits ℓ`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule (SeedAssignment TreeState)
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DoubleTabEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.Probability Finset

/-! ## Section 1: Bitstream sub-slice congruence and telescoping subtree coordinates -/

/-- When two `len`-bit bitstream slices (`len ≤ w`) evaluate to the same word, every sub-slice
`[relOff, relOff + subLen)` with `relOff + subLen ≤ len` agrees as well. -/
theorem readBitsAt_congr_of_slice {base₁ off₁ base₂ off₂ len relOff subLen w : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (hlen : len ≤ w) (hsub : relOff + subLen ≤ len)
    (heq : readBitsAt base₁ off₁ len w mem₁ = readBitsAt base₂ off₂ len w mem₂) :
    readBitsAt base₁ (off₁ + relOff) subLen w mem₁ =
      readBitsAt base₂ (off₂ + relOff) subLen w mem₂ := by
  have hsub_w : subLen ≤ w := (Nat.le_add_left _ _).trans (hsub.trans hlen)
  have h1 := readBitsAt_eq_packLimbs_one (base := base₁) (bitPos := off₁) hlen mem₁
  have h2 := readBitsAt_eq_packLimbs_one (base := base₂) (bitPos := off₂) hlen mem₂
  have hbit : ∀ r < len,
      readBitsAt base₁ (off₁ + r) 1 w mem₁ = readBitsAt base₂ (off₂ + r) 1 w mem₂ := fun r hr => by
    have hg1 := getLimb_packLimbs_of_lt 1
      (f := fun j => readBitsAt base₁ (off₁ + j) 1 w mem₁) hr (readBitsAt_lt _ _ 1 _ _)
    have hg2 := getLimb_packLimbs_of_lt 1
      (f := fun j => readBitsAt base₂ (off₂ + j) 1 w mem₂) hr (readBitsAt_lt _ _ 1 _ _)
    rw [← hg1, ← h1, heq, h2, hg2]
  rw [readBitsAt_eq_packLimbs_one hsub_w, readBitsAt_eq_packLimbs_one hsub_w]
  exact packLimbs_congr fun i hi => by
    rw [Nat.add_assoc, Nat.add_assoc]
    exact hbit (relOff + i) (by omega)

/-- Sub-slice congruence for bit-vector extraction `extractBits`. -/
theorem extractBits_congr_of_slice {base₁ off₁ base₂ off₂ len relOff B w : ℕ}
    {mem₁ mem₂ : ℕ → ℕ} (hlen : len ≤ w) (hsub : relOff + B ≤ len)
    (heq : readBitsAt base₁ off₁ len w mem₁ = readBitsAt base₂ off₂ len w mem₂) :
    extractBits base₁ (off₁ + relOff) B w mem₁ =
      extractBits base₂ (off₂ + relOff) B w mem₂ := by
  funext i
  apply Fin.ext
  dsimp only [extractBits]
  rw [Nat.add_assoc, Nat.add_assoc]
  exact readBitsAt_congr_of_slice hlen (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) hsub) heq

/-- Lower and upper seed-width bounds for double-tabled child routers at level `ℓ`. -/
theorem routerSeedBits_dt_bounds (P : TreeSchedule) {ℓ : ℕ}
    (hdt : P.usesDoubleTabRouter ℓ) :
    let c := FeistelPerm.childRouterChars P.epsInv
    let d := 2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv * c
    let b := FeistelPerm.childRouterCharBits c (P.routerRightUniv ℓ)
    1 ≤ c ∧ 1 ≤ c * d ∧ c * d * 2 ^ b ≤ P.routerSeedBits ℓ ∧
      c * b + P.branchBits ℓ ≤ P.routerSeedBits ℓ := by
  intro c d b
  have hc2 : 2 ≤ c := by
    dsimp only [c]
    rw [FeistelPerm.childRouterChars_eq]
    omega
  have hq4 : 4 ≤ FeistelPerm.childRouterRep P.epsInv P.alphaInv := by
    rw [FeistelPerm.childRouterRep_eq]
    nlinarith only [hc2, le_max_right P.alphaInv 1]
  have hb1 : 1 ≤ b := by
    dsimp only [b]
    rw [FeistelPerm.childRouterCharBits_eq]
    exact le_max_left 1 _
  have hd1 : 1 ≤ d := by
    dsimp only [d]
    nlinarith only [hc2, hq4]
  have hcd1 : 1 ≤ c * d := Nat.mul_pos (by omega) hd1
  have hth : FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ := hdt
  have hrs : P.routerSeedBits ℓ = d * 2 ^ b * (c * b + P.branchBits ℓ) := by
    dsimp only [TreeSchedule.routerSeedBits, d, c, b]
    rw [ite_eq_left hth, FeistelPerm.childRouterSeedBits_eq]
  have h1 : d * 2 ^ b * c ≤ d * 2 ^ b * (c * b + P.branchBits ℓ) :=
    Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_right c hb1).trans (Nat.le_add_right _ _))
  exact ⟨by omega, hcd1,
    ((show c * d * 2 ^ b = d * 2 ^ b * c by ring).trans_le h1).trans_eq hrs.symm,
    hrs ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos hd1 (Nat.two_pow_pos _))⟩

/-- Sub-slice congruence for `extractNodeSeed` when the node's seed slice lies inside an agreeing
`≤ w`-bit metadata slice. -/
theorem extractNodeSeed_congr_of_slice {P : TreeSchedule}
    {ℓ base₁ off₁ base₂ off₂ len relOff n_clmul w : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hlen : len ≤ w) (hsub : relOff + P.nodeHashSeedBits ℓ ≤ len)
    (heq : readBitsAt base₁ off₁ len w mem₁ = readBitsAt base₂ off₂ len w mem₂) :
    extractNodeSeed P ℓ base₁ (off₁ + relOff) n_clmul w mem₁ =
      extractNodeSeed P ℓ base₂ (off₂ + relOff) n_clmul w mem₂ := by
  have hseed_w : P.nodeHashSeedBits ℓ ≤ w := (Nat.le_add_left _ _).trans (hsub.trans hlen)
  have hrt_le : ℓ < P.depth → P.routerSeedBits ℓ ≤ P.nodeHashSeedBits ℓ := fun hℓ => by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    split_ifs with h0
    · subst h0
      exact le_rfl
    · exact Nat.le_add_right _ _
  have hchunk (t : ℕ) : effChunkBits n_clmul t ≤ 3 ^ t :=
    effHalfLimbs_mul_effChunkBits n_clmul t ▸ Nat.le_mul_of_pos_left _ (effHalfLimbs_pos n_clmul t)
  have hcl_id : ℓ ≠ 0 →
      effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w := fun h0 => by
    have hid_le : 2 * (2 * 3 ^ trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤
        P.nodeHashSeedBits ℓ := by
      dsimp only [TreeSchedule.nodeHashSeedBits]
      rw [ite_eq_right h0, ← trinomialDeg, ← FeistelPerm.idCompressorSeedBits_eq]
      exact Nat.le_add_left _ _
    exact (hchunk _).trans (by omega)
  have hcl_rt : ℓ < P.depth → ¬P.usesDoubleTabRouter ℓ →
      effChunkBits n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ w :=
    fun hℓ hnt => by
      have hrt := hrt_le hℓ
      have hth : ¬FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ := hnt
      dsimp only [TreeSchedule.routerSeedBits, trinomialDeg] at hrt
      rw [ite_eq_right hth] at hrt
      have hk : 1 ≤ 2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ) * 2 := by
        rw [FeistelPerm.childRouterHalfInd_eq]
        omega
      have h3 := Nat.le_mul_of_pos_left
        (3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) hk
      rw [Nat.mul_assoc] at h3
      exact ((hchunk _).trans h3).trans (hrt.trans hseed_w)
  have hb_dt : ℓ < P.depth → P.usesDoubleTabRouter ℓ →
      FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
        (P.routerRightUniv ℓ) ≤ w ∧ P.branchBits ℓ ≤ w := fun hℓ hdt => by
    obtain ⟨hc1, _, _, hsum⟩ := routerSeedBits_dt_bounds P hdt
    have hle := hsum.trans ((hrt_le hℓ).trans hseed_w)
    exact ⟨(Nat.le_mul_of_pos_left _ hc1).trans ((Nat.le_add_right _ _).trans hle),
      (Nat.le_add_left _ _).trans hle⟩
  rw [extractNodeSeed_eq_equiv P hcl_id hcl_rt hb_dt mem₁,
    extractNodeSeed_eq_equiv P hcl_id hcl_rt hb_dt mem₂,
    extractBits_congr_of_slice hlen hsub heq]

/-- Cumulative branching exponent `cumBranchBits j - cumBranchBits ℓ₀` from `ℓ₀` to `j`. -/
@[expose] def cumBranchFrom (P : TreeSchedule) (ℓ₀ j : ℕ) : ℕ :=
  P.cumBranchBits j - P.cumBranchBits ℓ₀

/-- Cumulative quotient remainder bits `∑ m ∈ Ico ℓ₀ j, remBits m` from `ℓ₀` to `j`. -/
@[expose] def cumRemFrom (P : TreeSchedule) (ℓ₀ j : ℕ) : ℕ :=
  ∑ m ∈ Finset.Ico ℓ₀ j, P.remBits m

/-- Monotonicity of `TreeSchedule.cumBranchBits`. -/
theorem cumBranchBits_mono (P : TreeSchedule) {ℓ₀ j : ℕ} (hle : ℓ₀ ≤ j) :
    P.cumBranchBits ℓ₀ ≤ P.cumBranchBits j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact ih.trans (Nat.le_add_right _ (P.branchBits (ℓ₀ + d)))

/-- Successor step identity for `cumBranchFrom`. -/
theorem cumBranchFrom_succ (P : TreeSchedule) {ℓ₀ j : ℕ} (hle : ℓ₀ ≤ j) :
    cumBranchFrom P ℓ₀ (j + 1) = cumBranchFrom P ℓ₀ j + P.branchBits j := by
  have h1 := cumBranchBits_mono P hle
  have h2 : P.cumBranchBits (j + 1) = P.cumBranchBits j + P.branchBits j := rfl
  dsimp only [cumBranchFrom]
  omega

/-- Successor step identity for `cumRemFrom`. -/
theorem cumRemFrom_succ (P : TreeSchedule) {ℓ₀ j : ℕ} (hle : ℓ₀ ≤ j) :
    cumRemFrom P ℓ₀ (j + 1) = cumRemFrom P ℓ₀ j + P.remBits j :=
  Finset.sum_Ico_succ_top hle P.remBits

/-- Product factorization `P.numNodes j = P.numNodes ℓ₀ * 2 ^ cumBranchFrom P ℓ₀ j` for
`ℓ₀ ≤ j`. -/
theorem numNodes_eq_mul_two_pow_cumBranchFrom (P : TreeSchedule) {ℓ₀ j : ℕ} (hle : ℓ₀ ≤ j) :
    P.numNodes j = P.numNodes ℓ₀ * 2 ^ cumBranchFrom P ℓ₀ j :=
  (pow_mul_pow_sub 2 (cumBranchBits_mono P hle)).symm

/-- Ratio of level node counts `P.numNodes j / P.numNodes ℓ₀ = 2 ^ cumBranchFrom P ℓ₀ j`. -/
theorem numNodes_div_eq_two_pow_cumBranchFrom (P : TreeSchedule) {ℓ₀ j : ℕ} (hle : ℓ₀ ≤ j) :
    P.numNodes j / P.numNodes ℓ₀ = 2 ^ cumBranchFrom P ℓ₀ j := by
  rw [numNodes_eq_mul_two_pow_cumBranchFrom P hle, Nat.mul_div_cancel_left _ (P.numNodes_pos ℓ₀)]

/-- For `ℓ₀ ≤ j` and `u₀ : Fin (P.numNodes ℓ₀)`, the contiguous index interval
`[u₀ * 2 ^ cumBranchFrom P ℓ₀ j, (u₀ + 1) * 2 ^ cumBranchFrom P ℓ₀ j)` fits in `P.numNodes j`.
-/
theorem mul_two_pow_cumBranchFrom_add_le (P : TreeSchedule) {ℓ₀ j : ℕ} (hle : ℓ₀ ≤ j)
    (u₀ : Fin (P.numNodes ℓ₀)) :
    u₀.val * 2 ^ cumBranchFrom P ℓ₀ j + 2 ^ cumBranchFrom P ℓ₀ j ≤ P.numNodes j := by
  rw [numNodes_eq_mul_two_pow_cumBranchFrom P hle, ← Nat.add_one_mul]
  exact Nat.mul_le_mul_right _ u₀.isLt

/-- **Exact telescoping subtree coordinate identity**: for every `1 ≤ ℓ₀ ≤ j ≤ depth`,
`(cumBranchBits j - cumBranchBits ℓ₀) + idBits j + ∑_{m=ℓ₀}^{j-1} remBits m = idBits ℓ₀`. -/
theorem telescoping_coord_bits (P : TreeSchedule) {ℓ₀ j : ℕ}
    (h1 : 1 ≤ ℓ₀) (hle : ℓ₀ ≤ j) (hjd : j ≤ P.depth) :
    cumBranchFrom P ℓ₀ j + P.idBits j + cumRemFrom P ℓ₀ j = P.idBits ℓ₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp only [Nat.add_zero, cumBranchFrom, Nat.sub_self, Nat.zero_add,
      cumRemFrom, Finset.Ico_self, Finset.sum_empty]
  | succ d ih =>
    have hstep := P.idBits_step_le (ℓ₀ + d) (by omega) (by omega)
    rw [show ℓ₀ + (d + 1) = (ℓ₀ + d) + 1 by omega,
      cumBranchFrom_succ P (Nat.le_add_right ℓ₀ d), cumRemFrom_succ P (Nat.le_add_right ℓ₀ d)]
    have hrem : P.branchBits (ℓ₀ + d) + P.idBits (ℓ₀ + d + 1) + P.remBits (ℓ₀ + d) =
        P.idBits (ℓ₀ + d) := by
      dsimp only [TreeSchedule.remBits]
      omega
    have := ih (by omega)
    omega

/-- Pack `(vRel, idJ, relQ)` into `< 2 ^ (branchShift + idB + remShift)` bits. -/
@[expose] def packRelCoord (branchShift idB vRel idJ relQ : ℕ) : ℕ :=
  vRel + (idJ <<< branchShift) + (relQ <<< (branchShift + idB))

/-- Unpack `LevelCoordWord` `(vRel, idJ, relQ)` from
`packed = packRelCoord branchShift idB vRel idJ relQ`. -/
@[expose] def unpackRelCoord (branchShift idB packed : ℕ) : LevelCoordWord :=
  let rest := packed >>> branchShift
  ⟨packed &&& (2 ^ branchShift - 1), rest &&& (2 ^ idB - 1), rest >>> idB⟩

/-- Bit-width bound for `packRelCoord`. -/
theorem packRelCoord_lt {branchShift idB remShift vRel idJ relQ : ℕ}
    (hv : vRel < 2 ^ branchShift) (hi : idJ < 2 ^ idB) (hr : relQ < 2 ^ remShift) :
    packRelCoord branchShift idB vRel idJ relQ < 2 ^ (branchShift + idB + remShift) := by
  dsimp only [packRelCoord]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have h1 : vRel + idJ * 2 ^ branchShift < 2 ^ (branchShift + idB) := by
    calc vRel + idJ * 2 ^ branchShift < 2 ^ branchShift + idJ * 2 ^ branchShift :=
          Nat.add_lt_add_right hv _
      _ = (idJ + 1) * 2 ^ branchShift := by ring
      _ ≤ 2 ^ idB * 2 ^ branchShift := Nat.mul_le_mul_right _ hi
      _ = 2 ^ (branchShift + idB) := by rw [← Nat.pow_add, Nat.add_comm]
  calc vRel + idJ * 2 ^ branchShift + relQ * 2 ^ (branchShift + idB)
      < 2 ^ (branchShift + idB) + relQ * 2 ^ (branchShift + idB) := Nat.add_lt_add_right h1 _
    _ = (relQ + 1) * 2 ^ (branchShift + idB) := by ring
    _ ≤ 2 ^ remShift * 2 ^ (branchShift + idB) := Nat.mul_le_mul_right _ hr
    _ = 2 ^ (branchShift + idB + remShift) := by rw [← Nat.pow_add, Nat.add_comm remShift]

/-- Lossless round-trip unpacking identity for `unpackRelCoord ∘ packRelCoord`. -/
theorem unpackRelCoord_packRelCoord {branchShift idB vRel idJ relQ : ℕ}
    (hv : vRel < 2 ^ branchShift) (hi : idJ < 2 ^ idB) :
    unpackRelCoord branchShift idB (packRelCoord branchShift idB vRel idJ relQ) =
      ⟨vRel, idJ, relQ⟩ := by
  dsimp only [unpackRelCoord, packRelCoord]
  rw [show vRel + (idJ <<< branchShift) + (relQ <<< (branchShift + idB)) =
      ((idJ + (relQ <<< idB)) <<< branchShift) + vRel by
    simp only [Nat.shiftLeft_eq, Nat.pow_add]
    ring]
  obtain ⟨hv_eq, hq_eq⟩ := pack_unpack_roundtrip hv (q := idJ + (relQ <<< idB))
  rw [hv_eq, hq_eq, show idJ + (relQ <<< idB) = (relQ <<< idB) + idJ from Nat.add_comm _ _]
  obtain ⟨hi_eq, hr_eq⟩ := pack_unpack_roundtrip hi (q := relQ)
  rw [hi_eq, hr_eq]

/-! ## Section 2: Canonical parameter builders and `SeedEvalReady` routing specs -/

/-- Canonical `TrinomialEvalParams` for level-`ℓ` ID compression (`1 ≤ ℓ ≤ depth`). -/
@[expose] def mkIdTriParams (P : TreeSchedule)
    (ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul : ℕ) : TrinomialEvalParams :=
  let t := trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)
  { w, streamBase, seedBitOff, clmulBase, bTri := clmulChunkBits n_clmul, scratchBase,
    cEff := effChunkBits n_clmul t, halfLimbs := effHalfLimbs n_clmul t,
    kDeg := 2, sOut := P.idBits ℓ }

@[simp] theorem update_seedBitOff_mkIdTriParams (P : TreeSchedule)
    (ℓ w streamBase clmulBase scratchBase n_clmul off : ℕ) :
    { mkIdTriParams P ℓ w streamBase 0 clmulBase scratchBase n_clmul with seedBitOff := off } =
      mkIdTriParams P ℓ w streamBase off clmulBase scratchBase n_clmul := rfl

/-- Canonical `RouterEvalParams` for level-`ℓ` child routing (`0 ≤ ℓ < depth`) at `seedBitOff`. -/
@[expose] def mkRouterEvalParams (P : TreeSchedule)
    (ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul : ℕ) : RouterEvalParams :=
  let c0 := FeistelPerm.childRouterChars P.epsInv
  let useDt := P.usesDoubleTabRouter ℓ
  let s := P.branchBits ℓ
  let t := trinomialStep (P.routerRightUniv ℓ) s
  { usesDoubleTab := if useDt then 1 else 0
    dt := { w, streamBase, seedBitOff, c := if useDt then c0 else 0,
            d := if useDt then 2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv * c0 else 0,
            b := if useDt then FeistelPerm.childRouterCharBits c0 (P.routerRightUniv ℓ) else 0,
            outBits := s }
    tri := { w, streamBase, seedBitOff, clmulBase, bTri := clmulChunkBits n_clmul, scratchBase,
             cEff := effChunkBits n_clmul t, halfLimbs := effHalfLimbs n_clmul t,
             kDeg := 2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ), sOut := s } }

/-- Template `RouterEvalParams` (`seedBitOff = 0`) compatible with `StepCoordProg.setRouterBitOff`.
-/
@[expose] def mkRouterTemplate (P : TreeSchedule)
    (ℓ w streamBase clmulBase scratchBase n_clmul : ℕ) : RouterEvalParams :=
  mkRouterEvalParams P ℓ w streamBase 0 clmulBase scratchBase n_clmul

@[simp] theorem setRouterBitOff_mkRouterTemplate (P : TreeSchedule)
    (ℓ w streamBase clmulBase scratchBase n_clmul rOff : ℕ) :
    setRouterBitOff (mkRouterTemplate P ℓ w streamBase clmulBase scratchBase n_clmul) rOff =
      mkRouterEvalParams P ℓ w streamBase rOff clmulBase scratchBase n_clmul := rfl

/-- Canonical `PrimZeroOneParams` for top-level `0 ↔ 1` routing. -/
@[expose] def mkPrimZeroOneParams (P : TreeSchedule)
    (w streamBase topSeedOff lvl1BaseOff lvl1Stride clmulBase scratchBase n_clmul : ℕ) :
    PrimZeroOneParams :=
  { topRouter := mkRouterEvalParams P 0 w streamBase topSeedOff clmulBase scratchBase n_clmul,
    lvl1BaseBitOff := lvl1BaseOff, lvl1NodeSeedBits := lvl1Stride,
    idTriTemplate := mkIdTriParams P 1 w streamBase 0 clmulBase scratchBase n_clmul }

/-- Canonical `StepCoordParams` for edge `m ↔ m + 1` (`1 ≤ m < depth`) with configurable per-node
seed strides (`parentStride`, `childStride`). -/
@[expose] def mkStepCoordParams (P : TreeSchedule)
    (m w streamBase parentBaseOff parentStride childBaseOff childStride
      clmulBase scratchBase n_clmul : ℕ) : StepCoordParams :=
  { branchBitsM := P.branchBits m, remBitsM := P.remBits m, parentBaseBitOff := parentBaseOff,
    parentNodeSeedBits := parentStride,
    parentIdSeedBits := FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m),
    childBaseBitOff := childBaseOff, childNodeSeedBits := childStride,
    routerTemplate := mkRouterTemplate P m w streamBase clmulBase scratchBase n_clmul,
    childIdTemplate := mkIdTriParams P (m + 1) w streamBase 0 clmulBase scratchBase n_clmul }

/-- Upper bound on the worst-case `memoryCost` of evaluating `routerRoundGenProg` at level `ℓ`. -/
@[expose] def routerRoundCostBound (P : TreeSchedule) (ℓ n_clmul : ℕ) : ℕ :=
  if P.usesDoubleTabRouter ℓ then
    let c := FeistelPerm.childRouterChars P.epsInv
    (2 * c + 2) * (2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv * c)
  else
    let L₀ := effHalfLimbs n_clmul (trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ))
    trinomialEvalCost L₀ (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ))

/-- Upper bound on the worst-case `memoryCost` of evaluating `idCompressorGenProg` at level `ℓ`. -/
@[expose] def idCompressorCostBound (P : TreeSchedule) (ℓ n_clmul : ℕ) : ℕ :=
  trinomialEvalCost
    (effHalfLimbs n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ))) 2

/-- Scratch word safety and disjointness predicate covering trinomial hash evaluations. -/
@[expose] def ScratchSafeAt (w totalBits streamBase clmulBase scratchBase b_tri L₀ cEff : ℕ)
    (s : Memory.State) : Prop :=
  Fits w (6 * L₀) ∧
  scratchBase + packedWords (6 * L₀) cEff w ≤ s.frontier ∧
  (clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w ≤ scratchBase ∨
    scratchBase + packedWords (6 * L₀) cEff w ≤ clmulBase) ∧
  (streamBase + packedWords totalBits 1 w ≤ scratchBase ∨
    scratchBase + packedWords (6 * L₀) cEff w ≤ streamBase)

/-- Unified machine-state and word-fit readiness bundle for evaluating `P`'s routers and ID
compressors at `(streamBase, clmulBase, scratchBase)`. -/
structure SeedEvalReady (P : TreeSchedule)
    (w totalBits streamBase clmulBase scratchBase n_clmul : ℕ) (s : Memory.State) : Prop where
  /-- Strict double-limb width fit (`2 * clmulChunkBits n_clmul < w`, implying `3 ≤ w`). -/
  h2bTri_lt : 2 * clmulChunkBits n_clmul < w
  /-- Shared Four-Russians `clmul` lookup table representation at `clmulBase`. -/
  htab : ClmulTabRep clmulBase (clmulChunkBits n_clmul) w s.mem
  /-- Word fit for `totalBits`. -/
  hfit_tb : Fits w totalBits
  /-- Frontier bound for the seed bitstream slice. -/
  hfr_st : streamBase + packedWords totalBits 1 w ≤ s.frontier
  /-- Frontier bound for the `clmul` table. -/
  hfr_cl : clmulBase +
    packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w ≤ s.frontier
  /-- Level-`1` ID bit width `< w`. -/
  hid1_lt : P.idBits 1 < w
  /-- Total leaf-level node count fits in a single word. -/
  hnumNodes_fit : Fits w (P.numNodes P.depth)
  /-- Scratch safety for level `1 ≤ ℓ ≤ depth` ID compressors. -/
  hid_tri_ready : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P.depth →
    let t_step := trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)
    ScratchSafeAt w totalBits streamBase clmulBase scratchBase
      (clmulChunkBits n_clmul) (effHalfLimbs n_clmul t_step) (effChunkBits n_clmul t_step) s
  /-- Scratch safety at levels `ℓ < depth` using trinomial routers. -/
  hrouter_tri_ready : ∀ ℓ < P.depth, ¬ P.usesDoubleTabRouter ℓ →
    let t_step := trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)
    ScratchSafeAt w totalBits streamBase clmulBase scratchBase (clmulChunkBits n_clmul)
      (effHalfLimbs n_clmul t_step) (effChunkBits n_clmul t_step) s

/-- Standard postcondition bundled by `SeedEvalReady` coordinate-routing specs. -/
abbrev SeedEvalPost (P : TreeSchedule)
    (w totalBits streamBase clmulBase scratchBase n_clmul : ℕ) (s₀ : Memory.State)
    {α : Type} (res : α) (r : α) (t : Memory.State) : Prop :=
  r = res ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
  SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul t ∧
  (∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → t.mem a = s₀.mem a) ∧
  (∀ a, a < scratchBase → t.mem a = s₀.mem a)

/-- Transport `SeedEvalReady` across frontier-nondecreasing writes disjoint from the `clmul`
table. -/
theorem SeedEvalReady.congr_outside {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul : ℕ} {s s' : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    (hfr : s.frontier ≤ s'.frontier)
    (hcl : ∀ a, clmulBase ≤ a →
      a < clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w →
      s'.mem a = s.mem a) :
    SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s' where
  h2bTri_lt := hr.h2bTri_lt
  htab := hr.htab.congr (Nat.zero_lt_of_lt hr.h2bTri_lt) hcl
  hfit_tb := hr.hfit_tb
  hfr_st := hr.hfr_st.trans hfr
  hfr_cl := hr.hfr_cl.trans hfr
  hid1_lt := hr.hid1_lt
  hnumNodes_fit := hr.hnumNodes_fit
  hid_tri_ready ℓ h1 hℓ :=
    have ⟨h1', h2', h3', h4'⟩ := hr.hid_tri_ready ℓ h1 hℓ
    ⟨h1', h2'.trans hfr, h3', h4'⟩
  hrouter_tri_ready ℓ hlt hn :=
    have ⟨h1', h2', h3', h4'⟩ := hr.hrouter_tri_ready ℓ hlt hn
    ⟨h1', h2'.trans hfr, h3', h4'⟩

/-- Node counts at all levels `ℓ ≤ depth` fit in a single word. -/
theorem SeedEvalReady.numNodes_fit {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul : ℕ} {s : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) : Fits w (P.numNodes ℓ) :=
  (Nat.pow_le_pow_right Nat.two_pos (cumBranchBits_mono P hℓ)).trans_lt hr.hnumNodes_fit

/-- Branch bit widths `< w` at internal levels `ℓ < depth`. -/
theorem SeedEvalReady.branchBits_lt {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul : ℕ} {s : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    {ℓ : ℕ} (hℓ : ℓ < P.depth) : P.branchBits ℓ < w := by
  have h2 : 2 ^ (P.cumBranchBits ℓ + P.branchBits ℓ) < 2 ^ w := hr.numNodes_fit hℓ
  have := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp h2
  omega

/-- ID bit widths `< w` at stored levels `1 ≤ ℓ ≤ depth`. -/
theorem SeedEvalReady.idBits_lt {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul : ℕ} {s : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) : P.idBits ℓ < w := by
  have htel := telescoping_coord_bits P le_rfl h1 hℓ
  have h1w := hr.hid1_lt
  omega

/-- Remainder quotient bit widths `< w` at edges `1 ≤ m < depth`. -/
theorem SeedEvalReady.remBits_lt {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul : ℕ} {s : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    {m : ℕ} (h1 : 1 ≤ m) (hm : m < P.depth) : P.remBits m < w := by
  have := hr.idBits_lt h1 hm.le
  dsimp only [TreeSchedule.remBits]
  omega

/-- Character bit width `< w` for a double-tabled child router at level `ℓ` when the router seed
slice fits in `totalBits`. -/
theorem SeedEvalReady.dt_charBits_lt_w {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ : ℕ} {s : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    (hbd : seedBitOff + P.routerSeedBits ℓ ≤ totalBits)
    (hdt : P.usesDoubleTabRouter ℓ) :
    FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
      (P.routerRightUniv ℓ) < w := by
  obtain ⟨_, hcd1, hcd_le, _⟩ := routerSeedBits_dt_bounds P hdt
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((Nat.le_mul_of_pos_left (2 ^ _) hcd1).trans_lt
      (hr.hfit_tb.of_le (hcd_le.trans ((Nat.le_add_left _ _).trans hbd))))

private theorem mkTriParamsValid {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul U sOut kDeg : ℕ}
    {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf : Memory.WellFormed w s₀) (hsOut : sOut < w) (hkFit : Fits w kDeg)
    (hseed : seedBitOff + kDeg * (2 * 3 ^ trinomialStep U sOut) ≤ totalBits)
    (hsafe : ScratchSafeAt w totalBits streamBase clmulBase scratchBase (clmulChunkBits n_clmul)
      (effHalfLimbs n_clmul (trinomialStep U sOut))
      (effChunkBits n_clmul (trinomialStep U sOut)) s₀) :
    TrinomialParamsValid w totalBits (trinomialStep U sOut)
      { w, streamBase, seedBitOff, clmulBase, bTri := clmulChunkBits n_clmul, scratchBase,
        cEff := effChunkBits n_clmul (trinomialStep U sOut),
        halfLimbs := effHalfLimbs n_clmul (trinomialStep U sOut), kDeg, sOut } s₀ := by
  obtain ⟨hfit6, hfr_sc, hdisj_cs, hdisj_ss⟩ := hsafe
  exact ⟨rfl, Nat.zero_lt_of_lt hr.h2bTri_lt, effChunkBits_pos _ _,
    effChunkBits_le_clmulChunkBits _ _, hr.h2bTri_lt, effHalfLimbs_pos _ _,
    effHalfLimbs_mul_effChunkBits _ _, hfit6, hkFit, hsOut, hseed, hr.hfit_tb, hr.hfr_st,
    hwf.frontier_fits.of_le hr.hfr_st, hr.hfr_cl, hwf.frontier_fits.of_le hr.hfr_cl,
    hfr_sc, hwf.frontier_fits.of_le hfr_sc, hdisj_ss, hdisj_cs⟩

private theorem mkIdLevelLayout {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ : ℕ} {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf : Memory.WellFormed w s₀) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (hbd : seedBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) ≤
      totalBits) :
    IdLevelLayout P ℓ streamBase seedBitOff n_clmul w totalBits
      (mkIdTriParams P ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul) s₀ := by
  have hk2 : Fits w 2 := Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2)
    (Nat.pow_le_pow_right Nat.two_pos
      ((Nat.le_mul_of_pos_right 2 (clmulChunkBits_pos n_clmul)).trans hr.h2bTri_lt.le))
  have hseed : seedBitOff + 2 * (2 * 3 ^ trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤
      totalBits := by
    change seedBitOff + 2 * trinomialDeg (P.idCompRightUniv ℓ) (P.idBits ℓ) ≤ totalBits
    rwa [← FeistelPerm.idCompressorSeedBits_eq]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩,
    mkTriParamsValid hr hwf (hr.idBits_lt h1 hℓ) hk2 hseed (hr.hid_tri_ready ℓ h1 hℓ),
    hr.htab⟩

private theorem mkRouterLevelLayout {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ : ℕ} {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf : Memory.WellFormed w s₀) (hℓ : ℓ < P.depth)
    (hbd : seedBitOff + P.routerSeedBits ℓ ≤ totalBits) :
    RouterLevelLayout P ℓ streamBase seedBitOff n_clmul w totalBits
      (mkRouterEvalParams P ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul) s₀ where
  uses_iff := by
    dsimp only [mkRouterEvalParams]
    split_ifs with h <;> simp only [h]
  dt_eq hdt := by
    dsimp only [mkRouterEvalParams]
    simp only [ite_eq_left hdt]
  tri_agree _ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  dt_bounds _ := ⟨hbd, hr.hfr_st⟩
  tri_vp htri := by
    have hseed : seedBitOff + 2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ) *
        (2 * 3 ^ trinomialStep (P.routerRightUniv ℓ) (P.branchBits ℓ)) ≤ totalBits := by
      have hth : ¬FeistelPerm.childRouterThreshold P.epsInv P.alphaInv ≤ P.nLow ℓ := htri
      dsimp only [TreeSchedule.routerSeedBits, trinomialDeg] at hbd
      rwa [ite_eq_right hth] at hbd
    have hkFit : Fits w (2 * FeistelPerm.childRouterHalfInd (P.nHigh ℓ)) :=
      hr.hfit_tb.of_le ((Nat.le_mul_of_pos_right _ (by positivity)).trans
        ((Nat.le_add_left _ _).trans hseed))
    exact mkTriParamsValid hr hwf (hr.branchBits_lt hℓ) hkFit hseed
      (hr.hrouter_tri_ready ℓ hℓ htri)
  tri_tab _ := hr.htab

private theorem evalTrinomialPre_of_ready {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul t_step : ℕ}
    {tp : TrinomialEvalParams} {zVal : ℕ} {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (htab_cb : tp.clmulBase = clmulBase) (htab_bt : tp.bTri = clmulChunkBits n_clmul)
    (hvp : TrinomialParamsValid w totalBits t_step tp s₀)
    (hz_fit : Fits w zVal) (hz_deg : zVal < 2 ^ (2 * 3 ^ t_step))
    (hfit_deg : Fits w (2 * 3 ^ t_step)) : EvalTrinomialPre w (tp, zVal) s₀ :=
  ⟨totalBits, t_step, hvp, htab_cb ▸ htab_bt ▸ hr.htab, hz_fit, hz_deg, hfit_deg⟩

private theorem routerRoundPre_of_ready {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ : ℕ} {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf : Memory.WellFormed w s₀) (hℓ : ℓ < P.depth)
    (hbd : seedBitOff + P.routerSeedBits ℓ ≤ totalBits)
    (z : Fin (P.routerRightUniv ℓ)) (hz_fit : Fits w z.val) : RouterRoundPre w
      (mkRouterEvalParams P ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul, z.val) s₀ := by
  have hlay := mkRouterLevelLayout hr hwf hℓ hbd
  dsimp only [RouterRoundPre]
  by_cases hdt : P.usesDoubleTabRouter ℓ
  · rw [ite_eq_left (hlay.uses_iff.mpr hdt), hlay.dt_eq hdt]
    have hbd_dt := (routerLevelLayout_valid hlay).dt_seed_end_le (hlay.uses_iff.mpr hdt)
    rw [hlay.dt_eq hdt] at hbd_dt
    obtain ⟨_, _, hcd_le, _⟩ := routerSeedBits_dt_bounds P hdt
    let c := FeistelPerm.childRouterChars P.epsInv
    let d := 2 * FeistelPerm.childRouterRep P.epsInv P.alphaInv * c
    let b := FeistelPerm.childRouterCharBits c (P.routerRightUniv ℓ)
    have hfit_cd2 : Fits w (c * d * 2 ^ b) :=
      hr.hfit_tb.of_le (hcd_le.trans ((Nat.le_add_left _ _).trans hbd))
    exact ⟨totalBits, rfl, hr.dt_charBits_lt_w hbd hdt, (hr.branchBits_lt hℓ).le, hfit_cd2,
      hr.hfit_tb.of_le hbd_dt, hbd_dt, hr.hfr_st⟩
  · rw [ite_eq_right (mt hlay.uses_iff.mp hdt)]
    exact evalTrinomialPre_of_ready hr rfl rfl (hlay.tri_vp hdt) hz_fit
      (z.isLt.trans_le (le_two_pow_trinomialDeg _ _))
      ((routerLevelLayout_valid hlay).tri_fit_deg (mt hlay.uses_iff.mp hdt))

private theorem idCompressorPre_of_ready {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ : ℕ} {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf : Memory.WellFormed w s₀) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (hbd : seedBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) ≤
      totalBits)
    (xL : ℕ) (xR : Fin (P.idCompRightUniv ℓ)) (hxR_fit : Fits w xR.val) : IdCompressorPre w
      (mkIdTriParams P ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul, (xL, xR.val)) s₀ :=
  have hlay := mkIdLevelLayout hr hwf h1 hℓ hbd
  evalTrinomialPre_of_ready hr rfl rfl hlay.vp hxR_fit
    (xR.isLt.trans_le (le_two_pow_trinomialDeg _ _)) (idLevelLayout_fit_deg hlay)

private theorem triScratch_disjoint_of_safe {w totalBits streamBase clmulBase scratchBase : ℕ}
    {b_tri L₀ cEff : ℕ} {s : Memory.State}
    (hsafe : ScratchSafeAt w totalBits streamBase clmulBase scratchBase b_tri L₀ cEff s) :
    let sc := Set.Ico scratchBase (scratchBase + packedWords (6 * L₀) cEff w)
    Disjoint sc (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)) ∧
    Disjoint sc (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * b_tri)) (2 * b_tri) w)) ∧
    ∀ a ∈ sc, scratchBase ≤ a := by
  obtain ⟨_, _, hdisj_cs, hdisj_ss⟩ := hsafe
  exact ⟨Set.Ico_disjoint_Ico.mpr (by omega), Set.Ico_disjoint_Ico.mpr (by omega), fun _ ha => ha.1⟩

/-- Router scratch disjointness from the bitstream, `clmul` table, and below `scratchBase`. -/
theorem routerScratch_disjoint_of_ready {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ : ℕ} {s : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    (hℓ : ℓ < P.depth) :
    let rp := mkRouterEvalParams P ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul
    Disjoint (routerScratchSet w rp)
      (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)) ∧
    Disjoint (routerScratchSet w rp)
      (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)) ∧
    ∀ a ∈ routerScratchSet w rp, scratchBase ≤ a := by
  intro rp
  dsimp only [routerScratchSet]
  by_cases hdt : P.usesDoubleTabRouter ℓ
  · have h1 : rp.usesDoubleTab = 1 := by
      dsimp only [rp, mkRouterEvalParams]
      simp only [ite_eq_left hdt]
    rw [ite_eq_left h1]
    exact ⟨Set.empty_disjoint _, Set.empty_disjoint _, fun _ h => False.elim h⟩
  · have h0 : rp.usesDoubleTab ≠ 1 := by
      dsimp only [rp, mkRouterEvalParams]
      rw [ite_eq_right hdt]
      exact zero_ne_one
    rw [ite_eq_right h0]
    exact triScratch_disjoint_of_safe (hr.hrouter_tri_ready ℓ hℓ hdt)

private theorem lift_framed_ready {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul c₁ c₂ : ℕ}
    {S : Set ℕ} {α : Type} {prog : Memory.Prog α} {s₀ : Memory.State} {res : α}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hft : Memory.FramedTriple w s₀ prog c₁ S fun r t =>
      r = res ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hc : c₁ ≤ c₂)
    (hS_st : Disjoint S (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)))
    (hS_cl : Disjoint S (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hS_low : ∀ a ∈ S, scratchBase ≤ a) :
    Memory.FramedTriple w s₀ prog c₂ S
      (SeedEvalPost P w totalBits streamBase clmulBase scratchBase n_clmul s₀ res) := by
  obtain ⟨hres, hfr, hwf⟩ := hft.post
  have hmem := hft.mem_eq_of_frontier_eq hfr
  exact Memory.framedTriple_iff.mpr ⟨hft.validHistory, hft.cost_le.trans hc, hft.modifies,
    hres, hfr, hwf,
    hr.congr_outside hfr.symm.le (fun a h1 h2 => hmem a (Set.disjoint_right.mp hS_cl ⟨h1, h2⟩)),
    (fun a h1 h2 => hmem a (Set.disjoint_right.mp hS_st ⟨h1, h2⟩)),
    (fun a ha => hmem a fun haS => absurd (hS_low a haS) (not_le_of_gt ha))⟩

private theorem lift_framed_ready_union {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul c₁ c₂ : ℕ}
    {S₁ S₂ : Set ℕ} {α : Type} {prog : Memory.Prog α} {s₀ : Memory.State} {res : α}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hft : Memory.FramedTriple w s₀ prog c₁ (S₁ ∪ S₂) fun r t =>
      r = res ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t)
    (hc : c₁ ≤ c₂)
    (h1 : Disjoint S₁ (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)) ∧
      Disjoint S₁ (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)) ∧
      ∀ a ∈ S₁, scratchBase ≤ a)
    (h2 : Disjoint S₂ (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)) ∧
      Disjoint S₂ (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)) ∧
      ∀ a ∈ S₂, scratchBase ≤ a) :
    Memory.FramedTriple w s₀ prog c₂ (S₁ ∪ S₂)
      (SeedEvalPost P w totalBits streamBase clmulBase scratchBase n_clmul s₀ res) := by
  obtain ⟨h1a, h1b, h1c⟩ := h1
  obtain ⟨h2a, h2b, h2c⟩ := h2
  exact lift_framed_ready hr hft hc (Set.disjoint_union_left.mpr ⟨h1a, h2a⟩)
    (Set.disjoint_union_left.mpr ⟨h1b, h2b⟩) fun a ha => ha.elim (h1c a) (h2c a)

/-- Agreement between `routerRoundCost` on `mkRouterEvalParams` and `routerRoundCostBound`. -/
theorem routerRoundCost_eq_bound (P : TreeSchedule)
    (ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul : ℕ) :
    routerRoundCost (mkRouterEvalParams P ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul) =
      routerRoundCostBound P ℓ n_clmul := by
  dsimp only [routerRoundCost, routerRoundCostBound, mkRouterEvalParams]
  by_cases hdt : P.usesDoubleTabRouter ℓ <;> simp only [hdt, ↓reduceIte, zero_ne_one]

/-- Framed `SeedEvalReady` specification for `routerRoundGenProg` at level `ℓ < depth`. -/
theorem routerRoundProg_spec {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ : ℕ}
    {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀) (hℓ : ℓ < P.depth)
    (hbd : seedBitOff + P.routerSeedBits ℓ ≤ totalBits)
    (z : Fin (P.routerRightUniv ℓ)) (hz_fit : Fits w z.val) :
    let rp := mkRouterEvalParams P ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul
    let prog := routerRoundGenProg (rp, z.val)
    let θ := extractRouterSeed P ℓ streamBase seedBitOff n_clmul w s₀.mem
    RouterRoundPre w (rp, z.val) s₀ ∧
    Memory.FramedTriple w s₀ prog (routerRoundCostBound P ℓ n_clmul) (routerScratchSet w rp)
      (SeedEvalPost P w totalBits streamBase clmulBase scratchBase n_clmul s₀
        (P.routerRound ℓ θ z).val) := by
  intro rp prog θ
  have hlay := mkRouterLevelLayout hr hwf₀ hℓ hbd
  have hr_val := routerLevelLayout_valid hlay
  have heval := routerRound_eq_extractRouterSeed (mem := s₀.mem) hlay.toRouterLevelAgree
    hr_val.deg_eq z
  obtain ⟨hS_st, hS_cl, hS_low⟩ := routerScratch_disjoint_of_ready hr hℓ
  exact ⟨routerRoundPre_of_ready hr hwf₀ hℓ hbd z hz_fit,
    lift_framed_ready hr ((routerRoundGenProg_framedTriple hr_val (fun _ => hz_fit)
      (fun _ => z.isLt.trans_le (le_two_pow_trinomialDeg _ _)) hwf₀).mono le_rfl
      fun r t h => ⟨h.1.trans heval.symm, h.2⟩)
      (routerRoundCost_eq_bound P ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul).le
      hS_st hS_cl hS_low⟩

/-- Framed `SeedEvalReady` specification for `idCompressorGenProg` at level `1 ≤ ℓ ≤ depth`. -/
theorem idCompressorProg_spec {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ : ℕ}
    {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    (hbd : seedBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) ≤
      totalBits)
    (xL : Fin (2 ^ P.idBits ℓ)) (xR : Fin (P.idCompRightUniv ℓ)) (hxR_fit : Fits w xR.val) :
    let tp := mkIdTriParams P ℓ w streamBase seedBitOff clmulBase scratchBase n_clmul
    let prog := idCompressorGenProg (tp, (xL.val, xR.val))
    let θ := extractIdSeed P ℓ streamBase seedBitOff n_clmul w s₀.mem
    let out := FeistelPerm.idCompressorPerm (P.idBits ℓ) (P.idCompRightUniv ℓ) θ (xL, xR)
    IdCompressorPre w (tp, (xL.val, xR.val)) s₀ ∧
    Memory.FramedTriple w s₀ prog (idCompressorCostBound P ℓ n_clmul) (triScratchSet w tp)
      (SeedEvalPost P w totalBits streamBase clmulBase scratchBase n_clmul s₀
        (out.1.val, out.2.val)) := by
  intro tp prog θ out
  have hlay := mkIdLevelLayout hr hwf₀ h1 hℓ hbd
  have hid := idCompressor_eq_extractIdSeed (w := w) (mem := s₀.mem) hlay.toTrinomialLevelAgree
    hlay.vp.two_mul_halfLimbs_mul_cEff xR
  obtain ⟨hS_st, hS_cl, hS_low⟩ := triScratch_disjoint_of_safe (hr.hid_tri_ready ℓ h1 hℓ)
  exact ⟨idCompressorPre_of_ready hr hwf₀ h1 hℓ hbd xL.val xR hxR_fit,
    lift_framed_ready hr ((idCompressorGenProg_framedTriple (xL := xL.val) hlay.vp hwf₀ hlay.tab
      hxR_fit (xR.isLt.trans_le (le_two_pow_trinomialDeg _ _))
      (idLevelLayout_fit_deg hlay)).mono le_rfl fun r t h => ⟨by
        rw [h.1, ← hid]
        dsimp only [out]
        rw [FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
          FeistelPerm.val_feistelHead], h.2⟩)
      le_rfl hS_st hS_cl hS_low⟩

private theorem child_idSeed_bd_of {P : TreeSchedule} {m : ℕ} (hm : m ≠ 0) {off totalBits : ℕ}
    (h : off + P.nodeHashSeedBits m ≤ totalBits) :
    off + FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m) ≤ totalBits := by
  dsimp only [TreeSchedule.nodeHashSeedBits] at h
  rw [ite_eq_right hm] at h
  omega

private theorem parent_router_bd_of {P : TreeSchedule} {m : ℕ} (h1 : 1 ≤ m) (hm : m < P.depth)
    {off totalBits : ℕ} (h : off + P.nodeHashSeedBits m ≤ totalBits) :
    off + FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m) +
      P.routerSeedBits m ≤ totalBits := by
  dsimp only [TreeSchedule.nodeHashSeedBits] at h
  rw [ite_eq_right (by omega : m ≠ 0), ite_eq_left hm] at h
  omega

private theorem xor_cancel_add_shift (x b k : ℕ) :
    (((x &&& (2 ^ b - 1)) ^^^ k) ^^^ k) + ((x >>> b) <<< b) = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  exact Nat.and_two_pow_sub_one_add_shiftRight_shiftLeft x b

/-- Framed `SeedEvalReady` specification for level `0 → 1` routing (`primZeroToCoordOneGenProg`),
refining `seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv`. -/
theorem primZeroToCoordOneProg_spec {P : TreeSchedule} {seeds : P.SeedAssignment}
    {w totalBits streamBase topSeedOff lvl1BaseOff lvl1Stride clmulBase scratchBase n_clmul : ℕ}
    {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀) (htop_bd : topSeedOff + P.nodeHashSeedBits 0 ≤ totalBits)
    (hlvl1_bd : ∀ u : Fin (P.numNodes 1), lvl1BaseOff + u.val * lvl1Stride +
      P.nodeHashSeedBits 1 ≤ totalBits)
    (htop_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase topSeedOff n_clmul w s₀.mem)
    (hlvl1_seed : ∀ u : Fin (P.numNodes 1),
      seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) u =
        extractNodeSeed P 1 streamBase (lvl1BaseOff + u.val * lvl1Stride) n_clmul w s₀.mem)
    (xL : Fin (2 ^ P.branchBits 0)) (xR : Fin (P.routerRightUniv 0)) (hxR_fit : Fits w xR.val) :
    let p := mkPrimZeroOneParams P w streamBase topSeedOff lvl1BaseOff lvl1Stride
      clmulBase scratchBase n_clmul
    let prog := primZeroToCoordOneGenProg (p, (xL.val, xR.val))
    let c₁ := seeds.primOneToCoordOneEquiv
      (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c₁.node.val * p.lvl1NodeSeedBits }
    PrimZeroToCoordOnePre w (p, (xL.val, xR.val)) s₀ ∧
    Memory.FramedTriple w s₀ prog
      (routerRoundCostBound P 0 n_clmul + idCompressorCostBound P 1 n_clmul)
      (routerScratchSet w p.topRouter ∪ triScratchSet w tp1)
      (SeedEvalPost P w totalBits streamBase clmulBase scratchBase n_clmul s₀
        ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩) := by
  intro p prog c₁ tp1
  have h0_lt : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  have h1_le : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have htop_rbd : topSeedOff + P.routerSeedBits 0 ≤ totalBits := htop_bd
  have hc1_id_bd := child_idSeed_bd_of one_ne_zero (hlvl1_bd c₁.node)
  obtain ⟨hR1, hR2, hR3⟩ := routerScratch_disjoint_of_ready hr h0_lt
  obtain hI := triScratch_disjoint_of_safe (hr.hid_tri_ready 1 le_rfl h1_le)
  have hft := primZeroToCoordOneGenProg_refines seeds (p := p) (xL := xL) (xR := xR)
    htop_seed (mkRouterLevelLayout hr hwf₀ h0_lt htop_rbd) hxR_fit
    ((congrArg P.idSeedOfNodeSeed (hlvl1_seed c₁.node)).trans
      (idSeedOfNodeSeed_extractNodeSeed P))
    (mkIdLevelLayout hr hwf₀ le_rfl h1_le hc1_id_bd) hwf₀ hR1 hR2
  have hpre : PrimZeroToCoordOnePre w (p, (xL.val, xR.val)) s₀ := by
    refine ⟨routerRoundPre_of_ready hr hwf₀ h0_lt htop_rbd xR hxR_fit, fun u1 hu1 => ?_⟩
    obtain ⟨hresR, _, hwfR, hreadyR, _, _⟩ :=
      (routerRoundProg_spec hr hwf₀ h0_lt htop_rbd xR hxR_fit).2.post
    rw [← clientResult_width (w := w)] at hu1
    rw [← clientState_width (w := w)]
    have hu1_eq : u1 = c₁.node.val := by
      have hfst := seeds.primZeroToOneEquiv_fst (⟨0, P.numNodes_pos 0⟩, (xL, xR))
      have h1a := seeds.primOneToCoordOneEquiv_apply
        (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR)))
      have h1n : c₁.node = (seeds.primZeroToOneEquiv (⟨0, P.numNodes_pos 0⟩, (xL, xR))).1 :=
        congrArg TreeSchedule.LevelCoord.node h1a
      dsimp only [p, mkPrimZeroOneParams] at hu1 ⊢
      rw [h1n, hfst, hu1, hresR, htop_seed]
      dsimp only [extractNodeSeed, TreeSchedule.routerSeedOfNodeSeed]
      rw [P.val_childNodeEquiv, FeistelPerm.val_feistelHead]
      simp only [Nat.zero_shiftLeft, Nat.zero_add]
    subst hu1_eq
    have hprimR_lt : xR.val >>> P.idBits 1 < P.idCompRightUniv 1 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (xR.isLt.trans_eq (by
        dsimp only [TreeSchedule.routerRightUniv, TreeSchedule.idCompRightUniv]
        rw [ite_eq_left rfl, ite_eq_left le_rfl]))
    dsimp only [p, mkPrimZeroOneParams, update_seedBitOff_mkIdTriParams]
    exact idCompressorPre_of_ready hreadyR hwfR le_rfl h1_le hc1_id_bd
      (xR.val &&& (2 ^ P.idBits 1 - 1)) ⟨_, hprimR_lt⟩
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hxR_fit)
  have hc_le := Nat.add_le_add_right
    (routerRoundCost_eq_bound P 0 w streamBase topSeedOff clmulBase scratchBase n_clmul).le
    (trinomialEvalCost tp1.halfLimbs tp1.kDeg)
  exact ⟨hpre, lift_framed_ready_union hr hft hc_le ⟨hR1, hR2, hR3⟩ hI⟩

private theorem triScratch_disj_routerStream {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ₁ ℓ₂ : ℕ} {s : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    (h1 : 1 ≤ ℓ₁) (hℓ₁ : ℓ₁ ≤ P.depth) :
    Disjoint (triScratchSet w (mkIdTriParams P ℓ₁ w streamBase 0 clmulBase scratchBase n_clmul))
      (routerStreamSet w totalBits
        (mkRouterEvalParams P ℓ₂ w streamBase seedBitOff clmulBase scratchBase n_clmul)) := by
  have hst := (triScratch_disjoint_of_safe (hr.hid_tri_ready ℓ₁ h1 hℓ₁)).1
  dsimp only [routerStreamSet]
  split_ifs <;> exact hst

private theorem triScratch_disj_routerClmul {P : TreeSchedule}
    {w totalBits streamBase seedBitOff clmulBase scratchBase n_clmul ℓ₁ ℓ₂ : ℕ} {s : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    (h1 : 1 ≤ ℓ₁) (hℓ₁ : ℓ₁ ≤ P.depth) :
    Disjoint (triScratchSet w (mkIdTriParams P ℓ₁ w streamBase 0 clmulBase scratchBase n_clmul))
      (routerClmulSet w
        (mkRouterEvalParams P ℓ₂ w streamBase seedBitOff clmulBase scratchBase n_clmul)) := by
  obtain ⟨_, hcl, _⟩ := triScratch_disjoint_of_safe (hr.hid_tri_ready ℓ₁ h1 hℓ₁)
  dsimp only [routerClmulSet]
  split_ifs <;> first | exact (Set.empty_disjoint _).symm | exact hcl

private theorem mixedDomainEquiv_vals {s T U : ℕ} {h : U = 2 ^ s * T} {x : Fin U}
    {q : Fin (2 ^ s) × Fin T} (hq : q = FeistelPerm.mixedDomainEquiv s T (finCongr h x)) :
    q.1.val = x.val &&& (2 ^ s - 1) ∧ q.2.val = x.val >>> s := by
  subst hq
  exact ⟨(FeistelPerm.val_mixedDomainEquiv_fst _ _ _).trans (by
    simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyLow,
      Nat.and_two_pow_sub_one_eq_mod]),
   (FeistelPerm.val_mixedDomainEquiv_snd _ _ _).trans (by
    simp only [finCongr_apply, Fin.val_cast, FeistelQuotient.keyQuotient,
      Nat.shiftRight_eq_div_pow])⟩

/-- Framed `SeedEvalReady` specification for inverse `1 → 0` routing (`coordOneToPrimZeroGenProg`),
refining `(seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm`. -/
theorem coordOneToPrimZeroProg_spec {P : TreeSchedule} {seeds : P.SeedAssignment}
    {w totalBits streamBase topSeedOff lvl1BaseOff lvl1Stride clmulBase scratchBase n_clmul : ℕ}
    {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀) (htop_bd : topSeedOff + P.nodeHashSeedBits 0 ≤ totalBits)
    (hlvl1_bd : ∀ u : Fin (P.numNodes 1), lvl1BaseOff + u.val * lvl1Stride +
      P.nodeHashSeedBits 1 ≤ totalBits)
    (htop_seed : seeds.seed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩ =
      extractNodeSeed P 0 streamBase topSeedOff n_clmul w s₀.mem)
    (hlvl1_seed : ∀ u : Fin (P.numNodes 1),
      seeds.seed 1 (Nat.one_le_of_lt P.two_le_depth) u =
        extractNodeSeed P 1 streamBase (lvl1BaseOff + u.val * lvl1Stride) n_clmul w s₀.mem)
    (c₁ : P.LevelCoord 1) :
    let p := mkPrimZeroOneParams P w streamBase topSeedOff lvl1BaseOff lvl1Stride
      clmulBase scratchBase n_clmul
    let prog := coordOneToPrimZeroGenProg (p, ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩)
    let tp1 : TrinomialEvalParams :=
      { p.idTriTemplate with seedBitOff := p.lvl1BaseBitOff + c₁.node.val * p.lvl1NodeSeedBits }
    let (_, xL₀, xR₀) := (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c₁
    Fits w xR₀.val →
    CoordOneToPrimZeroPre w (p, ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩) s₀ ∧
    Memory.FramedTriple w s₀ prog
      (idCompressorCostBound P 1 n_clmul + routerRoundCostBound P 0 n_clmul)
      (triScratchSet w tp1 ∪ routerScratchSet w p.topRouter)
      (SeedEvalPost P w totalBits streamBase clmulBase scratchBase n_clmul s₀
        (xL₀.val, xR₀.val)) := by
  intro p prog tp1 hxR₀_fit
  have h0_lt : 0 < P.depth := Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_depth
  have h1_le : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have htop_rbd : topSeedOff + P.routerSeedBits 0 ≤ totalBits := htop_bd
  have hc1_id_bd := child_idSeed_bd_of one_ne_zero (hlvl1_bd c₁.node)
  have h1_id_seed : P.idSeedOfNodeSeed (seeds.seed 1 h1_le c₁.node) =
      extractIdSeed P 1 streamBase (lvl1BaseOff + c₁.node.val * lvl1Stride) n_clmul w s₀.mem := by
    rw [hlvl1_seed c₁.node, idSeedOfNodeSeed_extractNodeSeed P]
  rcases hp0 : (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).symm c₁
    with ⟨u0, xL0, xR0⟩
  have hp0_inv :
      seeds.primZeroToOneEquiv.invFun (seeds.primOneToCoordOneEquiv.invFun c₁) = (u0, xL0, xR0) :=
    hp0
  have hxR0_fit : Fits w xR0.val := by simpa only [hp0_inv] using hxR₀_fit
  have hfwd : seeds.primOneToCoordOneEquiv (seeds.primZeroToOneEquiv (u0, (xL0, xR0))) = c₁ :=
    hp0 ▸ (seeds.primZeroToOneEquiv.trans seeds.primOneToCoordOneEquiv).apply_symm_apply c₁
  obtain hR := routerScratch_disjoint_of_ready hr h0_lt
  obtain hI := triScratch_disjoint_of_safe (hr.hid_tri_ready 1 le_rfl h1_le)
  have hpre : CoordOneToPrimZeroPre w (p, ⟨c₁.node.val, c₁.id.val, c₁.quot.val⟩) s₀ := by
    rcases hp1 : seeds.primZeroToOneEquiv (u0, (xL0, xR0)) with ⟨pu1, primL0, primR0⟩
    have h2s := seeds.primZeroToOneEquiv_snd (u0, (xL0, xR0))
    have h1a := seeds.primOneToCoordOneEquiv_apply (seeds.primZeroToOneEquiv (u0, (xL0, xR0)))
    rw [hp1] at h2s h1a hfwd
    dsimp only at h2s
    obtain ⟨hfst0, h2q⟩ := mixedDomainEquiv_vals h2s
    dsimp only at hfst0 h2q
    have h1_eq := hfwd.symm.trans h1a
    have hc1_q_eq : c₁.quot.val = xR0.val >>> P.idBits 1 :=
      (congrArg (fun c : P.LevelCoord 1 => c.quot.val) h1_eq).trans h2q
    have hq_fit : Fits w c₁.quot.val :=
      Nat.lt_of_le_of_lt (hc1_q_eq ▸ Nat.shiftRight_le _ _) hxR0_fit
    dsimp only [CoordOneToPrimZeroPre, p, mkPrimZeroOneParams, update_seedBitOff_mkIdTriParams]
    refine ⟨idCompressorPre_of_ready hr hwf₀ le_rfl h1_le hc1_id_bd c₁.id.val c₁.quot hq_fit,
      fun primL hprimL => ?_⟩
    obtain ⟨hresI, _, hwfI, hreadyI, _, _⟩ :=
      (idCompressorProg_spec hr hwf₀ le_rfl h1_le hc1_id_bd c₁.id c₁.quot hq_fit).2.post
    have hxR_eq : primL + (c₁.quot.val <<< P.idBits 1) = xR0.val := by
      have hid_val : c₁.id.val = (xR0.val &&& (2 ^ P.idBits 1 - 1)) ^^^
          (FeistelPerm.idCompressorRound (P.idBits 1) (P.idCompRightUniv 1)
            (extractIdSeed P 1 streamBase (lvl1BaseOff + c₁.node.val * lvl1Stride) n_clmul w
              s₀.mem) c₁.quot).val := by
        simp only [h1_eq, FeistelPerm.feistelPair, FeistelPerm.val_feistelHead, hfst0,
          hlvl1_seed pu1, idSeedOfNodeSeed_extractNodeSeed P]
      rw [hprimL, ← clientResult_width (w := w), hresI]
      dsimp only
      rw [FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
        FeistelPerm.val_feistelHead, hid_val, hc1_q_eq]
      exact xor_cancel_add_shift xR0.val (P.idBits 1) _
    rw [← clientState_width (w := w)]
    exact ⟨hxR_eq ▸ hxR0_fit,
      hxR_eq ▸ routerRoundPre_of_ready hreadyI hwfI h0_lt htop_rbd xR0 hxR0_fit⟩
  have hft := coordOneToPrimZeroGenProg_refines seeds (lvl0Off := topSeedOff) (p := p) (c := c₁)
    h1_id_seed (mkIdLevelLayout hr hwf₀ le_rfl h1_le hc1_id_bd) htop_seed
    (mkRouterLevelLayout hr hwf₀ h0_lt htop_rbd) (by simpa only [hp0] using hxR0_fit)
    (triScratch_disj_routerStream hr le_rfl h1_le)
    (triScratch_disj_routerClmul hr le_rfl h1_le) hwf₀
  simp only [hp0] at hft
  simp only [hp0_inv]
  exact ⟨hpre, lift_framed_ready_union hr hft
    (Nat.add_le_add_left (routerRoundCost_eq_bound P 0 w streamBase topSeedOff clmulBase
      scratchBase n_clmul).le (trinomialEvalCost tp1.halfLimbs tp1.kDeg)) hI hR⟩

private theorem stepCoord_xR_fit {P : TreeSchedule} {w tb sb cb scb nc m : ℕ}
    {s : Memory.State} (hr : SeedEvalReady P w tb sb cb scb nc s)
    (h1 : 1 ≤ m) (hm : m ≤ P.depth) (id_m : Fin (2 ^ P.idBits m)) :
    Fits w (id_m.val >>> P.branchBits m) :=
  Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _)
    (id_m.isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (hr.idBits_lt h1 hm)))

private theorem stepCoord_fwd_coords_rel {P : TreeSchedule} (seeds : P.SeedAssignment) {m : ℕ}
    (h1 : 1 ≤ m) (hm : m < P.depth)
    {numParent uAnc_val v_m streamBase parentBaseOff parentStride childBaseOff childStride
      n_clmul w : ℕ} {mem : ℕ → ℕ}
    (hv_m : v_m < numParent) (hu_m : uAnc_val * numParent + v_m < P.numNodes m)
    (id_m : Fin (2 ^ P.idBits m)) (q_m : Fin (P.quotUniv m))
    (hparent_seed : ∀ v < numParent, ∀ hu : uAnc_val * numParent + v < P.numNodes m,
      seeds.seed m hm.le ⟨uAnc_val * numParent + v, hu⟩ =
        extractNodeSeed P m streamBase (parentBaseOff + v * parentStride) n_clmul w mem)
    (hchild_seed : ∀ v' < numParent * 2 ^ P.branchBits m,
      ∀ hu' : uAnc_val * (numParent * 2 ^ P.branchBits m) + v' < P.numNodes (m + 1),
      seeds.seed (m + 1) hm ⟨uAnc_val * (numParent * 2 ^ P.branchBits m) + v', hu'⟩ =
        extractNodeSeed P (m + 1) streamBase (childBaseOff + v' * childStride) n_clmul w mem) :
    let c_m : P.LevelCoord m := ⟨⟨uAnc_val * numParent + v_m, hu_m⟩, id_m, q_m⟩
    let c_next := seeds.stepCoordEquiv h1 hm c_m
    let xR_val := id_m.val >>> P.branchBits m
    let primR_val := xR_val >>> P.idBits (m + 1)
    let rOff := parentBaseOff + v_m * parentStride +
      FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m)
    let b_val := (id_m.val &&& (2 ^ P.branchBits m - 1)) ^^^
      (P.routerRound m (extractRouterSeed P m streamBase rOff n_clmul w mem)
        ⟨xR_val, stepCoord_xR_lt h1 hm id_m⟩).val
    let v_next := (v_m <<< P.branchBits m) + b_val
    let idSeed := extractIdSeed P (m + 1) streamBase (childBaseOff + v_next * childStride)
      n_clmul w mem
    v_next < numParent * 2 ^ P.branchBits m ∧
    c_next.node.val = uAnc_val * (numParent * 2 ^ P.branchBits m) + v_next ∧
    c_next.id.val = (xR_val &&& (2 ^ P.idBits (m + 1) - 1)) ^^^
      (FeistelPerm.idCompressorRound (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))
        idSeed ⟨primR_val, stepCoord_primR_lt h1 hm id_m⟩).val ∧
    ∃ rem_m : Fin (2 ^ P.remBits m),
      rem_m.val = primR_val ∧
      c_next.quot = SeedAssignment.quotMergeEquiv h1 (q_m, rem_m) := by
  intro c_m c_next xR_val primR_val rOff b_val v_next idSeed
  obtain ⟨hnode_abs, hid_abs, rem_m, hrem_eq, hquot_eq⟩ :=
    stepCoordEquiv_coords seeds h1 hm c_m
  have hb_lt : b_val < 2 ^ P.branchBits m :=
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _) (P.routerRound m _ _).isLt
  have hv_next_lt : v_next < numParent * 2 ^ P.branchBits m := by
    dsimp only [v_next]
    rw [Nat.shiftLeft_eq]
    exact (Nat.add_lt_add_left hb_lt _).trans_le
      ((Nat.add_one_mul _ _).symm ▸ Nat.mul_le_mul_right _ hv_m)
  have hr_seed : P.routerSeedOfNodeSeed hm (seeds.seed m hm.le c_m.node) =
      extractRouterSeed P m streamBase rOff n_clmul w mem := by
    rw [hparent_seed v_m hv_m hu_m, routerSeedOfNodeSeed_extractNodeSeed P (by omega) hm]
  have hnode_eq : c_next.node.val = uAnc_val * (numParent * 2 ^ P.branchBits m) + v_next := by
    rw [hnode_abs, hr_seed]
    dsimp only [v_next]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    change (uAnc_val * numParent + v_m) * 2 ^ P.branchBits m + b_val = _
    ring
  have hc_next_node : c_next.node =
      ⟨uAnc_val * (numParent * 2 ^ P.branchBits m) + v_next, hnode_eq ▸ c_next.node.isLt⟩ :=
    Fin.ext hnode_eq
  have hm1' : P.idSeedOfNodeSeed (seeds.seed (m + 1) hm c_next.node) = idSeed := by
    have hm1_eq := hchild_seed v_next hv_next_lt (hnode_eq ▸ c_next.node.isLt)
    rw [hc_next_node, hm1_eq, idSeedOfNodeSeed_extractNodeSeed P]
  exact ⟨hv_next_lt, hnode_eq, hm1' ▸ hid_abs, rem_m, hrem_eq, hquot_eq⟩

private theorem stepCoordFwdPre_of_ready {P : TreeSchedule}
    {w totalBits streamBase parentBaseOff parentStride childBaseOff childStride
      clmulBase scratchBase n_clmul m : ℕ} {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀) (h1 : 1 ≤ m) (hm : m < P.depth)
    {v_m v_next : ℕ} (id_m : Fin (2 ^ P.idBits m)) (q_rel : ℕ)
    (hq_fit : Fits w ((q_rel <<< P.remBits m) +
      (id_m.val >>> P.branchBits m >>> P.idBits (m + 1))))
    (hrOff_bd : parentBaseOff + v_m * parentStride +
      FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m) +
      P.routerSeedBits m ≤ totalBits)
    (hc_bd : childBaseOff + v_next * childStride +
      FeistelPerm.idCompressorSeedBits (P.idBits (m + 1)) (P.idCompRightUniv (m + 1)) ≤
      totalBits)
    (hv_fit : Fits w v_next)
    (hv_next_eq : v_next = (v_m <<< P.branchBits m) + ((id_m.val &&& (2 ^ P.branchBits m - 1)) ^^^
      (P.routerRound m (extractRouterSeed P m streamBase (parentBaseOff + v_m * parentStride +
        FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m)) n_clmul w s₀.mem)
        ⟨id_m.val >>> P.branchBits m, stepCoord_xR_lt h1 hm id_m⟩).val)) :
    StepCoordFwdPre w (mkStepCoordParams P m w streamBase parentBaseOff parentStride
      childBaseOff childStride clmulBase scratchBase n_clmul, ⟨v_m, id_m.val, q_rel⟩) s₀ := by
  have hxR_lt := stepCoord_xR_lt h1 hm id_m
  have hprimR_lt := stepCoord_primR_lt h1 hm id_m
  have hxR_fit := stepCoord_xR_fit hr h1 hm.le id_m
  refine ⟨hr.branchBits_lt hm, hq_fit,
    routerRoundPre_of_ready hr hwf₀ hm hrOff_bd ⟨_, hxR_lt⟩ hxR_fit, fun u_n hu_n => ?_⟩
  obtain ⟨hresR, _, hwfR, hreadyR, _, _⟩ :=
    (routerRoundProg_spec hr hwf₀ hm hrOff_bd ⟨_, hxR_lt⟩ hxR_fit).2.post
  dsimp only [mkStepCoordParams, setRouterBitOff_mkRouterTemplate] at hu_n
  rw [← clientResult_width (w := w)] at hu_n
  obtain rfl : u_n = v_next := by rw [hu_n, hresR, ← hv_next_eq]
  refine ⟨hv_fit, ?_⟩
  rw [← clientState_width (w := w)]
  dsimp only [mkStepCoordParams, update_seedBitOff_mkIdTriParams]
  exact idCompressorPre_of_ready hreadyR hwfR (by omega) hm hc_bd
    ((id_m.val >>> P.branchBits m) &&& (2 ^ P.idBits (m + 1) - 1))
    ⟨_, hprimR_lt⟩ (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hxR_fit)

/-- Framed `SeedEvalReady` specification for forward edge `m → m + 1` (`1 ≤ m < depth`),
supporting both global (`uAnc_val = 0`) and subtree-relative (`v_m < numParent`) node indices. -/
theorem stepCoordFwdProg_spec {P : TreeSchedule} {seeds : P.SeedAssignment}
    {w totalBits streamBase parentBaseOff parentStride childBaseOff childStride
      clmulBase scratchBase n_clmul m : ℕ}
    {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀) (h1 : 1 ≤ m) (hm : m < P.depth)
    {numParent : ℕ} (uAnc_val : ℕ)
    (hparent_bd : ∀ v < numParent,
      parentBaseOff + v * parentStride + P.nodeHashSeedBits m ≤ totalBits)
    (hchild_bd : ∀ v' < numParent * 2 ^ P.branchBits m,
      childBaseOff + v' * childStride + P.nodeHashSeedBits (m + 1) ≤ totalBits)
    (hparent_seed : ∀ (v : ℕ), v < numParent →
      ∀ (hu : uAnc_val * numParent + v < P.numNodes m),
      seeds.seed m hm.le ⟨uAnc_val * numParent + v, hu⟩ =
        extractNodeSeed P m streamBase (parentBaseOff + v * parentStride) n_clmul w s₀.mem)
    (hchild_seed : ∀ (v' : ℕ), v' < numParent * 2 ^ P.branchBits m →
      ∀ (hu' : uAnc_val * (numParent * 2 ^ P.branchBits m) + v' < P.numNodes (m + 1)),
      seeds.seed (m + 1) hm ⟨uAnc_val * (numParent * 2 ^ P.branchBits m) + v', hu'⟩ =
        extractNodeSeed P (m + 1) streamBase (childBaseOff + v' * childStride) n_clmul w s₀.mem)
    (v_m : ℕ) (hv_m : v_m < numParent) (hu_m : uAnc_val * numParent + v_m < P.numNodes m)
    (id_m : Fin (2 ^ P.idBits m)) (q_rel : ℕ) (q_m : Fin (P.quotUniv m))
    (hq_fit : Fits w ((q_rel <<< P.remBits m) +
      (id_m.val >>> P.branchBits m >>> P.idBits (m + 1)))) :
    let sp := mkStepCoordParams P m w streamBase parentBaseOff parentStride
      childBaseOff childStride clmulBase scratchBase n_clmul
    let prog := stepCoordFwdGenProg (sp, ⟨v_m, id_m.val, q_rel⟩)
    let c_m : P.LevelCoord m := ⟨⟨uAnc_val * numParent + v_m, hu_m⟩, id_m, q_m⟩
    let c_next := seeds.stepCoordEquiv h1 hm c_m
    let rOff := sp.parentBaseBitOff + v_m * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    StepCoordFwdPre w (sp, ⟨v_m, id_m.val, q_rel⟩) s₀ ∧
    ∃ (v_next : ℕ) (_ : v_next < numParent * 2 ^ P.branchBits m)
      (rem_m : Fin (2 ^ P.remBits m)),
      c_next.node.val = uAnc_val * (numParent * 2 ^ P.branchBits m) + v_next ∧
      c_next.quot = SeedAssignment.quotMergeEquiv h1 (q_m, rem_m) ∧
      Memory.FramedTriple w s₀ prog
        (routerRoundCostBound P m n_clmul + idCompressorCostBound P (m + 1) n_clmul)
        (routerScratchSet w rp ∪ triScratchSet w
          { sp.childIdTemplate with
            seedBitOff := sp.childBaseBitOff + v_next * sp.childNodeSeedBits })
        (SeedEvalPost P w totalBits streamBase clmulBase scratchBase n_clmul s₀
          ⟨v_next, c_next.id.val, (q_rel <<< P.remBits m) + rem_m.val⟩) := by
  intro sp prog c_m c_next rOff rp
  have hxR_lt := stepCoord_xR_lt h1 hm id_m
  have hprimR_lt := stepCoord_primR_lt h1 hm id_m
  have hxR_fit := stepCoord_xR_fit hr h1 hm.le id_m
  have hrOff_bd : rOff + P.routerSeedBits m ≤ totalBits := by
    dsimp only [rOff, sp, mkStepCoordParams]
    exact parent_router_bd_of h1 hm (hparent_bd v_m hv_m)
  obtain ⟨hv_next_lt, hnode_eq, hid_eq, rem_m, hrem_eq, hquot_eq⟩ :=
    stepCoord_fwd_coords_rel seeds h1 hm hv_m hu_m id_m q_m hparent_seed hchild_seed
  have hid_bd_next := child_idSeed_bd_of (by omega : m + 1 ≠ 0) (hchild_bd _ hv_next_lt)
  have hRlay := mkRouterLevelLayout hr hwf₀ hm hrOff_bd
  have hRval := routerLevelLayout_valid hRlay
  have heval := routerRound_eq_extractRouterSeed (mem := s₀.mem) hRlay.toRouterLevelAgree
    hRval.deg_eq ⟨id_m.val >>> P.branchBits m, hxR_lt⟩
  have hIlay := mkIdLevelLayout hr hwf₀ (by omega) hm hid_bd_next
  have hid_hash := idCompressor_eq_extractIdSeed (w := w) (mem := s₀.mem)
    hIlay.toTrinomialLevelAgree hIlay.vp.two_mul_halfLimbs_mul_cEff ⟨_, hprimR_lt⟩
  obtain ⟨hR1, hR2, hR3⟩ := routerScratch_disjoint_of_ready hr hm
  obtain hI := triScratch_disjoint_of_safe (hr.hid_tri_ready (m + 1) (by omega) hm)
  have hpre := stepCoordFwdPre_of_ready hr hwf₀ h1 hm id_m q_rel hq_fit hrOff_bd hid_bd_next
    ((Nat.le_add_left _ _).trans_lt ((hnode_eq ▸ c_next.node.isLt).trans
      (hr.numNodes_fit hm))) rfl
  refine ⟨hpre, _, hv_next_lt, rem_m, hnode_eq, hquot_eq, lift_framed_ready_union hr
    ((stepCoordFwdGenProg_framedTriple (sp := sp) (c := ⟨v_m, id_m.val, q_rel⟩)
      (hxR_lt := hxR_lt)
      (by
        dsimp only [rp, sp, mkStepCoordParams]
        rw [setRouterBitOff_mkRouterTemplate]
        exact hRval)
      (fun _ => hxR_fit) (fun _ => hxR_lt.trans_le (le_two_pow_trinomialDeg _ _))
      (P.routerRound m (extractRouterSeed P m streamBase rOff n_clmul w s₀.mem)
        ⟨id_m.val >>> P.branchBits m, hxR_lt⟩).val
      (by
        dsimp only [sp, mkStepCoordParams, setRouterBitOff_mkRouterTemplate]
        exact heval)
      (by
        dsimp only [sp, mkStepCoordParams, update_seedBitOff_mkIdTriParams]
        exact hIlay.vp)
      hr.htab hprimR_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hxR_fit)
      (hprimR_lt.trans_le (le_two_pow_trinomialDeg _ _)) (idLevelLayout_fit_deg hIlay)
      hwf₀ hR1 hR2).mono le_rfl fun r t h => ⟨by
        rw [h.1, LevelCoordWord.mk.injEq]
        refine ⟨rfl, ?_, by
          dsimp only [sp, mkStepCoordParams, mkIdTriParams]
          rw [hrem_eq]⟩
        dsimp only [sp, mkStepCoordParams, update_seedBitOff_mkIdTriParams, mkIdTriParams]
        rw [hid_eq, hid_hash]
        rfl, h.2⟩)
    (Nat.add_le_add_right (by
      dsimp only [rp, sp, mkStepCoordParams]
      rw [setRouterBitOff_mkRouterTemplate]
      exact (routerRoundCost_eq_bound P m w streamBase rOff clmulBase scratchBase n_clmul).le) _)
    ⟨hR1, hR2, hR3⟩ hI⟩

/-- Global specialization (`uAnc_val = 0`, `numParent = P.numNodes m`) of `stepCoordFwdProg_spec`.
-/
theorem stepCoordFwdGlobal_spec {P : TreeSchedule} {seeds : P.SeedAssignment}
    {w totalBits streamBase parentBaseOff parentStride childBaseOff childStride
      clmulBase scratchBase n_clmul m : ℕ}
    {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀) (h1 : 1 ≤ m) (hm : m < P.depth)
    (hparent_bd : ∀ u : Fin (P.numNodes m),
      parentBaseOff + u.val * parentStride + P.nodeHashSeedBits m ≤ totalBits)
    (hchild_bd : ∀ u' : Fin (P.numNodes (m + 1)),
      childBaseOff + u'.val * childStride + P.nodeHashSeedBits (m + 1) ≤ totalBits)
    (hparent_seed : ∀ u : Fin (P.numNodes m),
      seeds.seed m hm.le u =
        extractNodeSeed P m streamBase (parentBaseOff + u.val * parentStride) n_clmul w s₀.mem)
    (hchild_seed : ∀ u' : Fin (P.numNodes (m + 1)),
      seeds.seed (m + 1) hm u' =
        extractNodeSeed P (m + 1) streamBase (childBaseOff + u'.val * childStride) n_clmul w s₀.mem)
    (c_m : P.LevelCoord m)
    (hq_fit : Fits w ((c_m.quot.val <<< P.remBits m) +
      (c_m.id.val >>> P.branchBits m >>> P.idBits (m + 1)))) :
    let sp := mkStepCoordParams P m w streamBase parentBaseOff parentStride
      childBaseOff childStride clmulBase scratchBase n_clmul
    let prog := stepCoordFwdGenProg (sp, ⟨c_m.node.val, c_m.id.val, c_m.quot.val⟩)
    let c_next := seeds.stepCoordEquiv h1 hm c_m
    let rOff := sp.parentBaseBitOff + c_m.node.val * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + c_next.node.val * sp.childNodeSeedBits }
    StepCoordFwdPre w (sp, ⟨c_m.node.val, c_m.id.val, c_m.quot.val⟩) s₀ ∧
    Memory.FramedTriple w s₀ prog
      (routerRoundCostBound P m n_clmul + idCompressorCostBound P (m + 1) n_clmul)
      (routerScratchSet w rp ∪ triScratchSet w tp_id)
      (SeedEvalPost P w totalBits streamBase clmulBase scratchBase n_clmul s₀
        ⟨c_next.node.val, c_next.id.val, c_next.quot.val⟩) := by
  intro sp prog c_next rOff rp tp_id
  have hcm_eta : (⟨⟨0 * P.numNodes m + c_m.node.val,
      by simp only [Nat.zero_mul, Nat.zero_add, c_m.node.isLt]⟩, c_m.id, c_m.quot⟩ :
      P.LevelCoord m) = c_m := by
    ext <;> simp only [Nat.zero_mul, Nat.zero_add]
  obtain ⟨hpre, v_next, _, rem_m, hnode_eq, hquot_eq, hft⟩ :=
    stepCoordFwdProg_spec (uAnc_val := 0) (numParent := P.numNodes m) hr hwf₀ h1 hm
      (fun v hv => hparent_bd ⟨v, hv⟩) (fun v' hv' => hchild_bd ⟨v', (P.numNodes_succ m) ▸ hv'⟩)
      (fun v hv _ => by simpa only [Nat.zero_mul, Nat.zero_add] using hparent_seed ⟨v, hv⟩)
      (fun v' hv' _ => by
        simpa only [Nat.zero_mul, Nat.zero_add] using
          hchild_seed ⟨v', (P.numNodes_succ m) ▸ hv'⟩)
      c_m.node.val c_m.node.isLt (by simp only [Nat.zero_mul, Nat.zero_add, c_m.node.isLt])
      c_m.id c_m.quot.val c_m.quot hq_fit
  rw [hcm_eta] at hnode_eq hquot_eq hft
  rw [Nat.zero_mul, Nat.zero_add] at hnode_eq
  refine ⟨hpre, ?_⟩
  rw [show tp_id = { sp.childIdTemplate with
      seedBitOff := sp.childBaseBitOff + v_next * sp.childNodeSeedBits } by
    dsimp only [tp_id]
    rw [hnode_eq]]
  exact hft.mono le_rfl fun r t ⟨hres, hfr, hwf, hready, hst, hlow⟩ =>
    ⟨hres.trans (by rw [hnode_eq, hquot_eq, SeedAssignment.val_quotMergeEquiv]),
      hfr, hwf, hready, hst, hlow⟩

private theorem stepCoordInvPre_of_ready {P : TreeSchedule}
    {w totalBits streamBase parentBaseOff parentStride childBaseOff childStride
      clmulBase scratchBase n_clmul m : ℕ} {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀) (h1 : 1 ≤ m) (hm : m < P.depth)
    (c_m : P.LevelCoord m) (c_next : P.LevelCoord (m + 1))
    (hrOff_bd : parentBaseOff + c_m.node.val * parentStride +
      FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m) +
      P.routerSeedBits m ≤ totalBits)
    (hc_bd : childBaseOff + c_next.node.val * childStride +
      FeistelPerm.idCompressorSeedBits (P.idBits (m + 1)) (P.idCompRightUniv (m + 1)) ≤
      totalBits)
    (hnode_eq : c_next.node.val = (c_m.node.val <<< P.branchBits m) +
      ((c_m.id.val &&& (2 ^ P.branchBits m - 1)) ^^^
        (P.routerRound m (extractRouterSeed P m streamBase (parentBaseOff +
          c_m.node.val * parentStride + FeistelPerm.idCompressorSeedBits (P.idBits m)
          (P.idCompRightUniv m)) n_clmul w s₀.mem)
          ⟨c_m.id.val >>> P.branchBits m, stepCoord_xR_lt h1 hm c_m.id⟩).val))
    (hid_eq : c_next.id.val = ((c_m.id.val >>> P.branchBits m) &&& (2 ^ P.idBits (m + 1) - 1)) ^^^
      (FeistelPerm.idCompressorRound (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))
        (extractIdSeed P (m + 1) streamBase (childBaseOff + c_next.node.val * childStride)
          n_clmul w s₀.mem)
        ⟨(c_m.id.val >>> P.branchBits m) >>> P.idBits (m + 1),
          stepCoord_primR_lt h1 hm c_m.id⟩).val)
    (hq_eq : c_next.quot.val =
      (c_m.quot.val <<< P.remBits m) + ((c_m.id.val >>> P.branchBits m) >>> P.idBits (m + 1))) :
    StepCoordInvPre w (mkStepCoordParams P m w streamBase parentBaseOff parentStride
      childBaseOff childStride clmulBase scratchBase n_clmul,
      ⟨c_next.node.val, c_next.id.val, c_next.quot.val⟩) s₀ := by
  let rOff := parentBaseOff + c_m.node.val * parentStride +
    FeistelPerm.idCompressorSeedBits (P.idBits m) (P.idCompRightUniv m)
  let rd := extractRouterSeed P m streamBase rOff n_clmul w s₀.mem
  have hxR_lt := stepCoord_xR_lt h1 hm c_m.id
  have hprimR_lt := stepCoord_primR_lt h1 hm c_m.id
  have hid_fit : Fits w c_m.id.val :=
    c_m.id.isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (hr.idBits_lt h1 hm.le))
  have hxR_fit := stepCoord_xR_fit hr h1 hm.le c_m.id
  have hb_lt : ((c_m.id.val &&& (2 ^ P.branchBits m - 1)) ^^^
      (P.routerRound m rd ⟨c_m.id.val >>> P.branchBits m, hxR_lt⟩).val) < 2 ^ P.branchBits m :=
    Nat.xor_lt_two_pow (Nat.and_two_pow_sub_one_lt _ _)
      (P.routerRound m rd ⟨c_m.id.val >>> P.branchBits m, hxR_lt⟩).isLt
  have hrem_lt_pow : (c_m.id.val >>> P.branchBits m) >>> P.idBits (m + 1) < 2 ^ P.remBits m := by
    simpa only [TreeSchedule.idCompRightUniv, ite_eq_right (by omega : ¬m + 1 ≤ 1),
      Nat.add_sub_cancel] using hprimR_lt
  obtain ⟨hcnode_mod, hum_div⟩ := pack_unpack_roundtrip hb_lt (q := c_m.node.val)
  obtain ⟨hrem_mod, _⟩ := pack_unpack_roundtrip hrem_lt_pow (q := c_m.quot.val)
  rw [← hnode_eq] at hcnode_mod hum_div
  rw [← hq_eq] at hrem_mod
  have hrem_fin : c_next.quot.val &&& (2 ^ P.remBits m - 1) < P.idCompRightUniv (m + 1) :=
    hrem_mod ▸ hprimR_lt
  have hrem_fit : Fits w (c_next.quot.val &&& (2 ^ P.remBits m - 1)) :=
    hrem_mod ▸ Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hxR_fit
  refine ⟨hr.branchBits_lt hm, hr.remBits_lt h1 hm, ?_, fun primL hprimL => ?_⟩
  · dsimp only [mkStepCoordParams, update_seedBitOff_mkIdTriParams]
    exact idCompressorPre_of_ready hr hwf₀ (by omega) hm hc_bd c_next.id.val ⟨_, hrem_fin⟩
      hrem_fit
  · obtain ⟨hresI, _, hwfI, hreadyI, hstI, _⟩ :=
      (idCompressorProg_spec hr hwf₀ (by omega) hm hc_bd c_next.id ⟨_, hrem_fin⟩ hrem_fit).2.post
    rw [← clientResult_width (w := w)] at hprimL
    have hxR_eq : primL + ((c_next.quot.val &&& (2 ^ P.remBits m - 1)) <<< P.idBits (m + 1)) =
        c_m.id.val >>> P.branchBits m := by
      rw [hprimL]
      dsimp only [mkStepCoordParams, update_seedBitOff_mkIdTriParams] at hresI ⊢
      simp only [Nat.succ_eq_add_one] at hresI
      rw [hresI, FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
        FeistelPerm.val_feistelHead, show (⟨_, hrem_fin⟩ : Fin (P.idCompRightUniv (m + 1))) =
          ⟨_, hprimR_lt⟩ from Fin.ext hrem_mod, hid_eq, hrem_mod]
      exact xor_cancel_add_shift (c_m.id.val >>> P.branchBits m) (P.idBits (m + 1)) _
    rw [← clientState_width (w := w)]
    obtain ⟨hresR, _⟩ :=
      (routerRoundProg_spec hreadyI hwfI hm hrOff_bd ⟨_, hxR_lt⟩ hxR_fit).2.post
    dsimp only [mkStepCoordParams, setRouterBitOff_mkRouterTemplate,
      update_seedBitOff_mkIdTriParams, mkIdTriParams] at hstI ⊢
    rw [hum_div, hxR_eq]
    refine ⟨routerRoundPre_of_ready hreadyI hwfI hm hrOff_bd ⟨_, hxR_lt⟩ hxR_fit, ?_⟩
    dsimp only [mkIdTriParams] at hresR
    simp only [Nat.succ_eq_add_one] at hresR
    rw [← clientResult_width (w := w), hresR, hcnode_mod,
      extractRouterSeed_congr P (Nat.zero_lt_of_lt hr.h2bTri_lt) hrOff_bd hstI,
      xor_cancel_add_shift]
    exact hid_fit

/-- Framed `SeedEvalReady` specification for inverse edge `m + 1 → m` (`1 ≤ m < depth`),
refining `(seeds.stepCoordEquiv h1 hm).symm`. -/
theorem stepCoordInvProg_spec {P : TreeSchedule} {seeds : P.SeedAssignment}
    {w totalBits streamBase parentBaseOff parentStride childBaseOff childStride
      clmulBase scratchBase n_clmul m : ℕ}
    {s₀ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀)
    (hwf₀ : Memory.WellFormed w s₀) (h1 : 1 ≤ m) (hm : m < P.depth)
    (hparent_bd : ∀ u : Fin (P.numNodes m),
      parentBaseOff + u.val * parentStride + P.nodeHashSeedBits m ≤ totalBits)
    (hchild_bd : ∀ u' : Fin (P.numNodes (m + 1)),
      childBaseOff + u'.val * childStride + P.nodeHashSeedBits (m + 1) ≤ totalBits)
    (hparent_seed : ∀ u : Fin (P.numNodes m),
      seeds.seed m hm.le u =
        extractNodeSeed P m streamBase (parentBaseOff + u.val * parentStride) n_clmul w s₀.mem)
    (hchild_seed : ∀ u' : Fin (P.numNodes (m + 1)),
      seeds.seed (m + 1) hm u' =
        extractNodeSeed P (m + 1) streamBase (childBaseOff + u'.val * childStride) n_clmul w s₀.mem)
    (c_next : P.LevelCoord (m + 1)) :
    let sp := mkStepCoordParams P m w streamBase parentBaseOff parentStride
      childBaseOff childStride clmulBase scratchBase n_clmul
    let prog := stepCoordInvGenProg (sp, ⟨c_next.node.val, c_next.id.val, c_next.quot.val⟩)
    let c_m := (seeds.stepCoordEquiv h1 hm).symm c_next
    let rOff := sp.parentBaseBitOff + c_m.node.val * sp.parentNodeSeedBits + sp.parentIdSeedBits
    let rp := setRouterBitOff sp.routerTemplate rOff
    let tp_id : TrinomialEvalParams :=
      { sp.childIdTemplate with
        seedBitOff := sp.childBaseBitOff + c_next.node.val * sp.childNodeSeedBits }
    StepCoordInvPre w (sp, ⟨c_next.node.val, c_next.id.val, c_next.quot.val⟩) s₀ ∧
    Memory.FramedTriple w s₀ prog
      (idCompressorCostBound P (m + 1) n_clmul + routerRoundCostBound P m n_clmul)
      (triScratchSet w tp_id ∪ routerScratchSet w rp)
      (SeedEvalPost P w totalBits streamBase clmulBase scratchBase n_clmul s₀
        ⟨c_m.node.val, c_m.id.val, c_m.quot.val⟩) := by
  intro sp prog c_m rOff rp tp_id
  have hnum_succ : P.numNodes m * 2 ^ P.branchBits m = P.numNodes (m + 1) :=
    (P.numNodes_succ m).symm
  have hfwd : seeds.stepCoordEquiv h1 hm c_m = c_next :=
    (seeds.stepCoordEquiv h1 hm).apply_symm_apply c_next
  obtain ⟨_, hnode_eq, hid_eq, rem_m, hrem_eq, hquot_eq⟩ :=
    stepCoord_fwd_coords_rel seeds h1 hm c_m.node.isLt
      (lt_of_eq_of_lt (by rw [Nat.zero_mul, Nat.zero_add]) c_m.node.isLt) c_m.id c_m.quot
      (fun v hv _ => by simpa only [Nat.zero_mul, Nat.zero_add] using hparent_seed ⟨v, hv⟩)
      (fun v' hv' _ => by
        simpa only [Nat.zero_mul, Nat.zero_add] using hchild_seed ⟨v', hnum_succ ▸ hv'⟩)
  simp only [Nat.zero_mul, Nat.zero_add] at hnode_eq hid_eq hquot_eq
  rw [show (⟨⟨c_m.node.val, c_m.node.isLt⟩, c_m.id, c_m.quot⟩ : P.LevelCoord m) = c_m from rfl,
      hfwd] at hnode_eq hid_eq hquot_eq
  have hxR_fit := stepCoord_xR_fit hr h1 hm.le c_m.id
  have hrOff_bd : rOff + P.routerSeedBits m ≤ totalBits := by
    dsimp only [rOff, sp, mkStepCoordParams]
    exact parent_router_bd_of h1 hm (hparent_bd c_m.node)
  have hid_bd_next := child_idSeed_bd_of (by omega : m + 1 ≠ 0) (hchild_bd c_next.node)
  obtain hR := routerScratch_disjoint_of_ready hr hm
  obtain hI := triScratch_disjoint_of_safe (hr.hid_tri_ready (m + 1) (by omega) hm)
  have hft := stepCoordInvGenProg_refines seeds h1 hm (sp := sp) (c' := c_next) rfl rfl rfl
    (hchild_seed c_next.node) (mkIdLevelLayout hr hwf₀ (by omega) hm hid_bd_next)
    (hparent_seed c_m.node) (mkRouterLevelLayout hr hwf₀ hm hrOff_bd) hxR_fit
    (triScratch_disj_routerStream hr (by omega) hm)
    (triScratch_disj_routerClmul hr (by omega) hm) hwf₀
  have hpre := stepCoordInvPre_of_ready hr hwf₀ h1 hm c_m c_next hrOff_bd hid_bd_next
    hnode_eq (hnode_eq.symm ▸ hid_eq)
    (by rw [hquot_eq, SeedAssignment.val_quotMergeEquiv, hrem_eq])
  exact ⟨hpre, lift_framed_ready_union hr hft (Nat.add_le_add_left (by
    dsimp only [rp, sp, mkStepCoordParams]
    rw [setRouterBitOff_mkRouterTemplate]
    exact (routerRoundCost_eq_bound P m w streamBase rOff clmulBase scratchBase n_clmul).le) _)
    hI hR⟩

/-! ## Section 3: First-hit subtree query reductions -/

/-- When an active key `x ∈ P.paddedDom d` collides with `st.nodeDom j₀ u_{j₀}` along its own
routed path under `WellFormedPadded`, `j₀` must be its unique storage level `storeLvl x`. -/
theorem storeLvl_eq_of_mem_nodeDom {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {j₀ : ℕ} (h1j : 1 ≤ j₀) (hjd : j₀ ≤ P.depth)
    {x : Fin P.paddedUniv} (hx : x ∈ P.paddedDom d)
    (hmem : st.seeds.idAt j₀ h1j hjd x ∈ st.nodeDom j₀ h1j hjd (st.seeds.nodeAt j₀ hjd x)) :
    storeLvl x = j₀ := by
  rw [hwf.dom_eq j₀ h1j hjd] at hmem
  obtain ⟨y, hy_filt, hid_eq⟩ := mem_image.mp hmem
  obtain ⟨hy_act, hsl_y⟩ := mem_filter.mp hy_filt
  have hx_act : x ∈ st.seeds.activeAt (P.paddedDom d) j₀ hjd (st.seeds.nodeAt j₀ hjd x) :=
    SeedAssignment.mem_activeAt_iff.mpr ⟨hx, rfl⟩
  exact (st.seeds.injOn_idAt_activeAt hwf.goodSeeds h1j hjd _ hy_act hx_act hid_eq) ▸ hsl_y

/-- Probing any single level `1 ≤ j₀ ≤ depth` where `idAt j₀ x ∈ st.nodeDom j₀ (nodeAt j₀ x)`
recovers `d x` directly (for both active and absent keys `x`). -/
theorem nodeQuery_match_eq_of_mem_nodeDom {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {j₀ : ℕ} (h1j : 1 ≤ j₀) (hjd : j₀ ≤ P.depth)
    (x : Fin P.paddedUniv)
    (hmem : st.seeds.idAt j₀ h1j hjd x ∈ st.nodeDom j₀ h1j hjd (st.seeds.nodeAt j₀ hjd x)) :
    (match st.nodeQuery scheme j₀ h1j hjd (st.seeds.nodeAt j₀ hjd x)
        (st.seeds.idAt j₀ h1j hjd x) with
      | some (q, v) => if q == st.seeds.quotAt j₀ h1j hjd x then some v else none
      | none => none) = d x := by
  refine (TreeState.nodeQuery_match_iff hwf h1j hjd x).trans ?_
  by_cases hx : x ∈ P.paddedDom d
  · rw [ite_eq_left (storeLvl_eq_of_mem_nodeDom hwf h1j hjd hx hmem)]
  · rw [Option.not_isSome_iff_eq_none.mp (mt (P.mem_paddedDom_iff d x).mpr hx)]
    split_ifs <;> rfl

/-- When `storeLvl x ≠ j` for all `1 ≤ j < ℓ₀` and `idAt j x ∉ st.nodeDom j (nodeAt j x)` for all
`ℓ₀ ≤ j ≤ depth`, `x` is absent from `d` (`d x = none`). -/
theorem eq_none_of_misses {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {ℓ₀ : ℕ} (h1 : 1 ≤ ℓ₀) (x : Fin P.paddedUniv)
    (hlow : ∀ j, 1 ≤ j → j < ℓ₀ → storeLvl x ≠ j)
    (hhigh : ∀ (j : ℕ) (hℓj : ℓ₀ ≤ j) (hjd : j ≤ P.depth),
      st.seeds.idAt j (h1.trans hℓj) hjd x ∉
        st.nodeDom j (h1.trans hℓj) hjd (st.seeds.nodeAt j hjd x)) :
    d x = none := by
  by_cases hx : x ∈ P.paddedDom d
  · obtain ⟨hlo_x, hhi_x⟩ := hwf.storeLvl_bounds x hx
    have hge : ℓ₀ ≤ storeLvl x := by_contra fun hlt => hlow _ hlo_x (not_le.mp hlt) rfl
    exact False.elim (hhigh (storeLvl x) hge hhi_x (by
      rw [hwf.dom_eq (storeLvl x) hlo_x hhi_x]
      exact mem_image_of_mem _
        (mem_filter.mpr ⟨SeedAssignment.mem_activeAt_iff.mpr ⟨hx, rfl⟩, rfl⟩)))
  · exact Option.not_isSome_iff_eq_none.mp (mt (P.mem_paddedDom_iff d x).mpr hx)

/-- If probing level `m` (`nodeQuery` + quotient comparison) returns `none` under
`WellFormedPadded`, then `storeLvl x ≠ m`. -/
theorem storeLvl_ne_of_nodeQuery_miss {P : TreeSchedule}
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    {st : P.TreeState} {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl) {m : ℕ} (h1m : 1 ≤ m) (hmd : m ≤ P.depth)
    (x : Fin P.paddedUniv)
    (hmiss : (match st.nodeQuery scheme m h1m hmd (st.seeds.nodeAt m hmd x)
        (st.seeds.idAt m h1m hmd x) with
      | some (q, v) => if q == st.seeds.quotAt m h1m hmd x then some v else none
      | none => none) = none) :
    storeLvl x ≠ m := by
  have hiff := (TreeState.nodeQuery_match_iff hwf h1m hmd x).symm.trans hmiss
  intro hsl
  rw [ite_eq_left hsl] at hiff
  have hx : x ∈ P.paddedDom d :=
    by_contra fun hout => by
      have := hwf.storeLvl_outside x hout
      omega
  have hsome := (P.mem_paddedDom_iff d x).mp hx
  rw [hiff] at hsome
  cases hsome

/-! ## Section 4: Unconditional small-schedule non-vacuity check -/

private def testSched : TreeSchedule :=
  { univ := 8, valBound := 2, cap := 8, depth := 2, branchBits := fun _ => 1,
    nFloor := fun | 0 => 8 | 1 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl, inner_cap_le := fun _ _ _ => by omega,
    root_cap_le := by decide, univ_le_padded := by decide, branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => exact Nat.le_succ 1,
    delta_lt_nFloor := fun ℓ _ _ => by match ℓ with | 0 | 1 | 2 => decide | _ + 3 => omega,
    nFloor_step_le := fun ℓ _ => by match ℓ with | 0 | 1 => decide | _ + 2 => omega,
    idBits_step_le := fun ℓ _ _ => by match ℓ with | 0 => omega | 1 => decide | _ + 2 => omega,
    nHigh_le_two_pow_idBits := fun ℓ _ _ => by
      match ℓ with | 0 => omega | 1 | 2 => decide | _ + 3 => omega }

private theorem trinomial_test_bound {U M : ℕ} (hU : U ≤ 32) (hM : M ≤ 4) :
    2 * 3 ^ trinomialStep U M ≤ 15 ∧ effHalfLimbs 1 (trinomialStep U M) ≤ 9 ∧
    packedWords (6 * effHalfLimbs 1 (trinomialStep U M))
      (effChunkBits 1 (trinomialStep U M)) 64 ≤ 3 := by
  have htarg : trinomialTargetBits U M ≤ 5 :=
    max_le ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)) (by omega)
  have hdeg : 2 * 3 ^ trinomialStep U M ≤ 15 :=
    (two_mul_three_pow_trinomialStepAux_le _).trans (by omega)
  have hmul := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
  refine ⟨hdeg, (Nat.le_mul_of_pos_right _ (effChunkBits_pos _ _)).trans
    (hmul ▸ (by omega : 3 ^ trinomialStep U M ≤ 9)), ?_⟩
  unfold packedWords
  rw [Nat.mul_assoc, hmul]
  exact Nat.add_le_add_right (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))) 2

private theorem testSched_hashBits_le :
    testSched.nodeHashSeedBits 1 ≤ 512 ∧ testSched.nodeHashSeedBits 2 ≤ 30 := by
  have hid (ℓ : ℕ) (hU : testSched.idCompRightUniv ℓ ≤ 32) (hM : testSched.idBits ℓ ≤ 4) :
      FeistelPerm.idCompressorSeedBits (testSched.idBits ℓ) (testSched.idCompRightUniv ℓ) ≤ 30 := by
    rw [FeistelPerm.idCompressorSeedBits_eq]
    dsimp only [trinomialDeg]
    exact Nat.mul_le_mul_left 2 (trinomial_test_bound hU hM).1
  have hnt : ¬FeistelPerm.childRouterThreshold testSched.epsInv testSched.alphaInv ≤
      testSched.nLow 1 := fun hle => by
    have hnlow : testSched.nLow 1 ≤ 8 := by decide
    rw [show testSched.epsInv = 12 from rfl, show testSched.alphaInv = 2 from rfl,
      FeistelPerm.childRouterThreshold_eq 12 2, show FeistelPerm.childRouterChars 12 = 24 from
      (FeistelPerm.childRouterChars_eq 12).trans (by decide)] at hle
    have h4 : 4 ≤ 24 * max 2 1 *
        (4 * (2 * 24 * FeistelPerm.childRouterRep 12 2 + 1) ^ 2) :=
      (by decide : 4 ≤ 24 * max 2 1 * 4).trans
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right 4 (Nat.pow_pos (Nat.succ_pos _))))
    exact absurd ((by decide : 16 ≤ 2 ^ 4).trans ((Nat.pow_le_pow_right Nat.two_pos
      (h4.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))).trans hle)) (by omega)
  have hrt1 : testSched.routerSeedBits 1 ≤ 480 := by
    have hlog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (by decide : max (testSched.nHigh 1) 2 ≤ 2 ^ 4)
    have hhi : FeistelPerm.childRouterHalfInd (testSched.nHigh 1) ≤ 16 := by
      rw [FeistelPerm.childRouterHalfInd_eq]
      omega
    dsimp only [TreeSchedule.routerSeedBits, trinomialDeg]
    rw [ite_eq_right hnt]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hhi)
      (trinomial_test_bound (by decide : testSched.routerRightUniv 1 ≤ 32)
        (by decide : testSched.branchBits 1 ≤ 4)).1).trans (by decide)
  dsimp only [TreeSchedule.nodeHashSeedBits]
  have hid1 := hid 1 (by decide) (by decide)
  have hid2 := hid 2 (by decide) (by decide)
  rw [ite_eq_right one_ne_zero, ite_eq_left (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]
  omega

private example :
    (cumBranchFrom testSched 1 2 + testSched.idBits 2 + cumRemFrom testSched 1 2 =
      testSched.idBits 1) ∧
    (unpackRelCoord 1 2 (packRelCoord 1 2 1 3 1) = ⟨1, 3, 1⟩) ∧
    ∃ (s₀ : Memory.State) (_ : testSched.SeedAssignment),
      SeedEvalReady testSched 64 4096 0 128 135 1 s₀ ∧ StepCoordFwdPre 64
        (mkStepCoordParams testSched 1 64 0 512 512 1024 512 128 135 1, ⟨0, 0, 0⟩) s₀ := by
  obtain ⟨hfr₀, hwf₀, htab₀⟩ := (initClmulTabGenProg_framedTriple (w := 64) (clmulBase := 128)
    (b_tri := 1) (s₀ := ⟨fun _ => 0, 512⟩)
    ⟨by decide, fun _ => Nat.two_pow_pos 64⟩ (by decide)).post
  set s₀ := (Memory.spec 64).clientState ⟨fun _ => 0, 512⟩
    (initClmulTabGenProg (1, ClmulTabProg.clmulLayout 128 1 64))
  have hsafe {U M : ℕ} (hU : U ≤ 32) (hM : M ≤ 4) : ScratchSafeAt 64 4096 0 128 135 1
      (effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) s₀ :=
    ⟨(Nat.mul_le_mul_left 6 (trinomial_test_bound hU hM).2.1).trans_lt (by decide),
      hfr₀ ▸ (Nat.add_le_add_left (trinomial_test_bound hU hM).2.2 135).trans (by decide),
      Or.inl (by decide), Or.inl (by decide)⟩
  have hready : SeedEvalReady testSched 64 4096 0 128 135 1 s₀ :=
    { h2bTri_lt := by decide, htab := htab₀, hfit_tb := by decide,
      hfr_st := hfr₀ ▸ by decide, hfr_cl := hfr₀ ▸ by decide, hid1_lt := by decide,
      hnumNodes_fit := by decide,
      hid_tri_ready := fun ℓ _ hℓ => by
        dsimp only [TreeSchedule.idCompRightUniv, testSched] at hℓ ⊢
        rcases ℓ with _ | _ | _ | _ <;> first | omega | exact hsafe (by decide) (by decide)
      hrouter_tri_ready := fun ℓ hℓ _ => by
        dsimp only [testSched] at hℓ
        rcases ℓ with _ | _ | _ <;> first | exact hsafe (by decide) (by decide) | omega }
  let seeds : testSched.SeedAssignment :=
    ⟨fun ℓ _ u => extractNodeSeed testSched ℓ 0 (ℓ * 512 + u.val * 512) 1 64 s₀.mem⟩
  have hbd := testSched_hashBits_le
  have hb2 : 2 ^ testSched.branchBits 1 = 2 := by decide
  have hspec := stepCoordFwdProg_spec (seeds := seeds) (numParent := 2) (uAnc_val := 0)
    (parentBaseOff := 512) (parentStride := 512) (childBaseOff := 1024) (childStride := 512)
    hready hwf₀ le_rfl (by decide) (fun _ hv => by omega)
    (fun v' hv' => by
      change 1024 + v' * 512 + testSched.nodeHashSeedBits 2 ≤ 4096
      omega)
    (fun _ _ _ => by simp only [seeds, Nat.zero_mul, Nat.zero_add, Nat.one_mul])
    (fun _ _ _ => by simp only [seeds, Nat.zero_mul, Nat.zero_add])
    0 (by decide) (by decide) ⟨0, by decide⟩ 0 ⟨0, by decide⟩ (by decide)
  exact ⟨telescoping_coord_bits testSched le_rfl (by decide) le_rfl,
    unpackRelCoord_packRelCoord (by decide) (by decide), s₀, seeds, hready, hspec.1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
end
