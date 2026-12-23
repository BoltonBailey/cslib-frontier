/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.EDCS
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Spec
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Layout
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Primitives
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.DLList

import CslibFrontier.Tactic.StrideOmega

/-!
# Representation Invariants, Potentials, and Semantic Bridges for Dynamic EDCS

This module defines the Word-RAM memory invariants (`HdrInv`, `PoolInv`, `SubgraphInv`,
`EDCSMaintInv`, `MatchInv`, `EpochInv`, `QuiescentInv`, `Rep`), semantic graph/matching extractors
(`memHandleEdge`, `memGraph`, `memH`, `memMatching`), exact integer potentials (`memPotMaint`,
`memPotEpoch`, `memPot`), combinatorial bridges to `Cslib.Algorithms.Lean.MaxFlow.EDCS`, and
memory-congruence (`*.of_eq`) preservation lemmas.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.HdrInv`, `PoolInv`, `SubgraphInv`,
  `EDCSMaintInv`, `MatchInv`, `EpochInv`, `QuiescentInv`, `Rep`: Word-RAM memory invariants and
  representation relation linking `Data rEDCS` to `AbstractState P`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.memHandleEdge`, `memGraph`, `memH`, `memMatching`:
  semantic handle map, graph `G`, EDCS subgraph `H`, and matching `M` extracted from memory.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.memPotMaint`, `memPotEpoch`, `memPot`: exact
  integer maintenance, epoch, and total potentials.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.QuiescentInv.isEDCS`, `QuiescentInv.approx_bound`,
  `QuiescentInv.abstractState`, `QuiescentInv.numH_le_of_epoch_step`: combinatorial bridges from
  quiescent memory states to `IsEDCS`, lazy-epoch matching approximation, and EDCS sparsity.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.MatchInv.card_memMatching`:
  cardinality of the extracted matching.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.HdrInv.of_eq`, `PoolInv.of_eq`,
  `SubgraphInv.of_eq`, `MatchInv.of_eq`, `memPot_congr`: memory-frame congruence lemmas.

## Implementation notes

The semantic extractors and potential definitions are marked `@[expose]` so initialization,
handle-pool, and maintenance proofs can simplify them directly. In the `*.of_eq` congruence lemmas,
multi-conjunct hypotheses are destructured with `obtain` immediately to keep proofs free of nested
tuple projection chains.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.EDCS
open Cslib.DataStructure

local macro "edcs_addr" : tactic =>
  `(tactic| (
    dsimp only [sNL, sNR, sMaxE, sBeta, sBetaScan, sGamma, sPhasesK, sEpochR,
      sBump, sFreeTop, sNumG, sNumH, sActLCnt, sActRCnt, sOvLLen, sOvRLen,
      sScLLen, sScRLen, sMatchCard, sEpochRem, sEpochTau,
      pUEnd, pVEnd, pAlive, pInH, pPrevL, pNextL, pPrevR, pNextR,
      pPosHL, pPosHR, pInM, pPosM, pMatchEdges, pFreeStack,
      pHeadL, pDegHL, pScanDegL, pActL, pActLPos, pMatchL, pOvStackL, pInOvL, pScStackL, pInScL,
      pHeadR, pDegHR, pScanDegR, pActR, pActRPos, pMatchR, pOvStackR, pInOvR, pScStackR, pInScR,
      pAdjHL, pAdjHR, pHK,
      aUEnd, aVEnd, aAlive, aInH, aPrevL, aNextL, aPrevR, aNextR,
      aPosHL, aPosHR, aInM, aPosM, aMatchEdges, aFreeStack,
      aHeadL, aDegHL, aScanDegL, aActL, aActLPos, aMatchL, aOvStackL, aInOvL, aScStackL, aInScL,
      aHeadR, aDegHR, aScanDegR, aActR, aActRPos, aMatchR, aOvStackR, aInOvR, aScStackR, aInScR,
      aAdjHL, aAdjHR, aHK, aRightBase, aLeftBase, Params.space, Params.wordBound]
    omega))

/-! ## Memory-Centric Representation Invariants and Potential -/

/-- Constant header invariant: parameters (`0..7`) and precomputed array base pointers
(`21..57`). -/
structure HdrInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hNL : mem (base + sNL) = P.nL
  hNR : mem (base + sNR) = P.nR
  hMaxE : mem (base + sMaxE) = P.maxEdges
  hBeta : mem (base + sBeta) = P.beta
  hBetaScan : mem (base + sBetaScan) = P.betaScan
  hGamma : mem (base + sGamma) = P.gamma
  hPhasesK : mem (base + sPhasesK) = P.phasesK
  hEpochR : mem (base + sEpochR) = P.epochR
  hPtr : ∀ s, 21 ≤ s → s ≤ 57 → mem (base + s) = ptrSlotVal P base s

/-- Semantic handle-to-edge map extracted from memory. -/
@[expose] def memHandleEdge (P : Params) (base : ℕ) (mem : ℕ → ℕ) (h : Fin P.maxEdges) :
    Option (Fin P.nL × Fin P.nR) :=
  if mem (aAlive P base + h.val) = 1 then
    if hu : mem (aUEnd P base + h.val) < P.nL then
      if hv : mem (aVEnd P base + h.val) < P.nR then
        some (⟨mem (aUEnd P base + h.val), hu⟩, ⟨mem (aVEnd P base + h.val), hv⟩)
      else none
    else none
  else none

/-- Semantic simple bipartite graph `G` extracted from memory. -/
@[expose] def memGraph (P : Params) (base : ℕ) (mem : ℕ → ℕ) (e : Fin P.nL × Fin P.nR) : Bool :=
  decide (∃ h : Fin P.maxEdges, memHandleEdge P base mem h = some e)

/-- Semantic EDCS subgraph `H` extracted from memory. -/
@[expose] def memH (P : Params) (base : ℕ) (mem : ℕ → ℕ) (e : Fin P.nL × Fin P.nR) : Bool :=
  decide (∃ h : Fin P.maxEdges,
    memHandleEdge P base mem h = some e ∧ mem (aInH P base + h.val) = 1)

/-- Semantic current matching `M` extracted from `matchL`. -/
@[expose] def memMatching (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Finset (Fin P.nL × Fin P.nR) :=
  Finset.univ.filter fun e => mem (aMatchL P base + e.fst.val) = e.snd.val + 1

/-- Edge-pool and doubly-linked `G`-incident-list invariant. -/
structure PoolInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  bump_le : mem (base + sBump) ≤ P.maxEdges
  freeTop_le : mem (base + sFreeTop) ≤ mem (base + sBump)
  freeStack_lt : ∀ i < mem (base + sFreeTop),
    mem (aFreeStack P base + i) < mem (base + sBump)
  freeStack_nodup : ∀ i j, i < mem (base + sFreeTop) → j < mem (base + sFreeTop) →
    mem (aFreeStack P base + i) = mem (aFreeStack P base + j) → i = j
  alive_bool : ∀ h : Fin P.maxEdges,
    mem (aAlive P base + h.val) = 0 ∨ mem (aAlive P base + h.val) = 1
  alive_lt_bump : ∀ h : Fin P.maxEdges,
    mem (aAlive P base + h.val) = 1 → h.val < mem (base + sBump)
  free_iff : ∀ h : Fin P.maxEdges, h.val < mem (base + sBump) →
    (mem (aAlive P base + h.val) = 0 ↔
      ∃ i < mem (base + sFreeTop), mem (aFreeStack P base + i) = h.val)
  ends_lt : ∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 →
    mem (aUEnd P base + h.val) < P.nL ∧ mem (aVEnd P base + h.val) < P.nR
  simple : ∀ h₁ h₂ : Fin P.maxEdges,
    mem (aAlive P base + h₁.val) = 1 → mem (aAlive P base + h₂.val) = 1 →
    mem (aUEnd P base + h₁.val) = mem (aUEnd P base + h₂.val) →
    mem (aVEnd P base + h₁.val) = mem (aVEnd P base + h₂.val) → h₁ = h₂
  numG_eq : mem (base + sNumG) =
    (Finset.univ.filter fun h : Fin P.maxEdges => mem (aAlive P base + h.val) = 1).card
  listL : ∀ u : Fin P.nL, ∃ xs : List ℕ,
    DLChain (mem (aHeadL P base + u.val))
      (fun k => mem (aPrevL P base + k)) (fun k => mem (aNextL P base + k)) xs ∧
    (∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges,
      h.val = k ∧ mem (aAlive P base + h.val) = 1 ∧ mem (aUEnd P base + h.val) = u.val)
  listR : ∀ v : Fin P.nR, ∃ xs : List ℕ,
    DLChain (mem (aHeadR P base + v.val))
      (fun k => mem (aPrevR P base + k)) (fun k => mem (aNextR P base + k)) xs ∧
    (∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges,
      h.val = k ∧ mem (aAlive P base + h.val) = 1 ∧ mem (aVEnd P base + h.val) = v.val)

/-- EDCS subgraph `H`, fixed-stride `adjHL/R`, active-vertex lists, `scanDeg`, and work stacks. -/
structure SubgraphInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  inH_bool : ∀ h : Fin P.maxEdges,
    mem (aInH P base + h.val) = 0 ∨ mem (aInH P base + h.val) = 1
  inH_alive : ∀ h : Fin P.maxEdges,
    mem (aInH P base + h.val) = 1 → mem (aAlive P base + h.val) = 1
  numH_eq : mem (base + sNumH) =
    (Finset.univ.filter fun h : Fin P.maxEdges => mem (aInH P base + h.val) = 1).card
  degHL_le : ∀ u : Fin P.nL, mem (aDegHL P base + u.val) ≤ P.betaScan
  degHR_le : ∀ v : Fin P.nR, mem (aDegHR P base + v.val) ≤ P.betaScan
  scanDegL_ge : ∀ u : Fin P.nL, mem (aDegHL P base + u.val) ≤ mem (aScanDegL P base + u.val)
  scanDegL_le : ∀ u : Fin P.nL, mem (aScanDegL P base + u.val) ≤ P.betaScan
  scanDegR_ge : ∀ v : Fin P.nR, mem (aDegHR P base + v.val) ≤ mem (aScanDegR P base + v.val)
  scanDegR_le : ∀ v : Fin P.nR, mem (aScanDegR P base + v.val) ≤ P.betaScan
  -- Swap-with-last `adjHL` / `posHL`.
  adjHL_valid : ∀ u : Fin P.nL, ∀ p < mem (aDegHL P base + u.val),
    ∃ h : Fin P.maxEdges,
      mem (aAdjHL P base + u.val * P.betaScan + p) = h.val + 1 ∧
      mem (aInH P base + h.val) = 1 ∧
      mem (aUEnd P base + h.val) = u.val ∧
      mem (aPosHL P base + h.val) = p
  posHL_valid : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 →
    let u := mem (aUEnd P base + h.val)
    let p := mem (aPosHL P base + h.val)
    p < mem (aDegHL P base + u) ∧ mem (aAdjHL P base + u * P.betaScan + p) = h.val + 1
  -- Swap-with-last `adjHR` / `posHR`.
  adjHR_valid : ∀ v : Fin P.nR, ∀ p < mem (aDegHR P base + v.val),
    ∃ h : Fin P.maxEdges,
      mem (aAdjHR P base + v.val * P.betaScan + p) = h.val + 1 ∧
      mem (aInH P base + h.val) = 1 ∧
      mem (aVEnd P base + h.val) = v.val ∧
      mem (aPosHR P base + h.val) = p
  posHR_valid : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 →
    let v := mem (aVEnd P base + h.val)
    let p := mem (aPosHR P base + h.val)
    p < mem (aDegHR P base + v) ∧ mem (aAdjHR P base + v * P.betaScan + p) = h.val + 1
  -- Active left vertices (`actLPos[u] > 0 ↔ degHL[u] > 0`).
  actLCnt_le : mem (base + sActLCnt) ≤ P.nL
  actL_valid : ∀ i < mem (base + sActLCnt),
    ∃ u : Fin P.nL, mem (aActL P base + i) = u.val ∧
      mem (aActLPos P base + u.val) = i + 1 ∧ 0 < mem (aDegHL P base + u.val)
  actLPos_valid : ∀ u : Fin P.nL,
    (mem (aDegHL P base + u.val) = 0 → mem (aActLPos P base + u.val) = 0) ∧
    (0 < mem (aDegHL P base + u.val) →
      ∃ i < mem (base + sActLCnt),
        mem (aActLPos P base + u.val) = i + 1 ∧ mem (aActL P base + i) = u.val)
  -- Active right vertices (`actRPos[v] > 0 ↔ degHR[v] > 0`).
  actRCnt_le : mem (base + sActRCnt) ≤ P.nR
  actR_valid : ∀ j < mem (base + sActRCnt),
    ∃ v : Fin P.nR, mem (aActR P base + j) = v.val ∧
      mem (aActRPos P base + v.val) = j + 1 ∧ 0 < mem (aDegHR P base + v.val)
  actRPos_valid : ∀ v : Fin P.nR,
    (mem (aDegHR P base + v.val) = 0 → mem (aActRPos P base + v.val) = 0) ∧
    (0 < mem (aDegHR P base + v.val) →
      ∃ j < mem (base + sActRCnt),
        mem (aActRPos P base + v.val) = j + 1 ∧ mem (aActR P base + j) = v.val)
  -- Four nodup work stacks (`ovStackL`, `ovStackR`, `scStackL`, `scStackR`).
  ovLLen_le : mem (base + sOvLLen) ≤ P.nL
  ovL_mem : ∀ i < mem (base + sOvLLen),
    mem (aOvStackL P base + i) < P.nL ∧
    mem (aInOvL P base + mem (aOvStackL P base + i)) = 1
  ovL_nodup : ∀ i j, i < mem (base + sOvLLen) → j < mem (base + sOvLLen) →
    mem (aOvStackL P base + i) = mem (aOvStackL P base + j) → i = j
  inOvL_iff : ∀ u : Fin P.nL,
    (mem (aInOvL P base + u.val) = 0 ∨ mem (aInOvL P base + u.val) = 1) ∧
    (mem (aInOvL P base + u.val) = 1 ↔
      ∃ i < mem (base + sOvLLen), mem (aOvStackL P base + i) = u.val)
  ovRLen_le : mem (base + sOvRLen) ≤ P.nR
  ovR_mem : ∀ i < mem (base + sOvRLen),
    mem (aOvStackR P base + i) < P.nR ∧
    mem (aInOvR P base + mem (aOvStackR P base + i)) = 1
  ovR_nodup : ∀ i j, i < mem (base + sOvRLen) → j < mem (base + sOvRLen) →
    mem (aOvStackR P base + i) = mem (aOvStackR P base + j) → i = j
  inOvR_iff : ∀ v : Fin P.nR,
    (mem (aInOvR P base + v.val) = 0 ∨ mem (aInOvR P base + v.val) = 1) ∧
    (mem (aInOvR P base + v.val) = 1 ↔
      ∃ i < mem (base + sOvRLen), mem (aOvStackR P base + i) = v.val)
  scLLen_le : mem (base + sScLLen) ≤ P.nL
  scL_mem : ∀ i < mem (base + sScLLen),
    mem (aScStackL P base + i) < P.nL ∧
    mem (aInScL P base + mem (aScStackL P base + i)) = 1
  scL_nodup : ∀ i j, i < mem (base + sScLLen) → j < mem (base + sScLLen) →
    mem (aScStackL P base + i) = mem (aScStackL P base + j) → i = j
  inScL_iff : ∀ u : Fin P.nL,
    (mem (aInScL P base + u.val) = 0 ∨ mem (aInScL P base + u.val) = 1) ∧
    (mem (aInScL P base + u.val) = 1 ↔
      ∃ i < mem (base + sScLLen), mem (aScStackL P base + i) = u.val)
  scRLen_le : mem (base + sScRLen) ≤ P.nR
  scR_mem : ∀ i < mem (base + sScRLen),
    mem (aScStackR P base + i) < P.nR ∧
    mem (aInScR P base + mem (aScStackR P base + i)) = 1
  scR_nodup : ∀ i j, i < mem (base + sScRLen) → j < mem (base + sScRLen) →
    mem (aScStackR P base + i) = mem (aScStackR P base + j) → i = j
  inScR_iff : ∀ v : Fin P.nR,
    (mem (aInScR P base + v.val) = 0 ∨ mem (aInScR P base + v.val) = 1) ∧
    (mem (aInScR P base + v.val) = 1 ↔
      ∃ i < mem (base + sScRLen), mem (aScStackR P base + i) = v.val)

/-- Lazy-scan EDCS maintenance invariant (holds at every outer maintenance loop iteration). -/
structure EDCSMaintInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  p1_queued : ∀ h : Fin P.maxEdges,
    mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 1 →
    P.beta < mem (aDegHL P base + mem (aUEnd P base + h.val)) +
      mem (aDegHR P base + mem (aVEnd P base + h.val)) →
    mem (aInOvL P base + mem (aUEnd P base + h.val)) = 1 ∨
      mem (aInOvR P base + mem (aVEnd P base + h.val)) = 1
  l1_queuedL : ∀ u : Fin P.nL,
    P.gamma < mem (aScanDegL P base + u.val) - mem (aDegHL P base + u.val) →
    mem (aInScL P base + u.val) = 1
  l1_queuedR : ∀ v : Fin P.nR,
    P.gamma < mem (aScanDegR P base + v.val) - mem (aDegHR P base + v.val) →
    mem (aInScR P base + v.val) = 1
  l2_scan : ∀ h : Fin P.maxEdges,
    mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 0 →
    P.betaScan ≤ mem (aScanDegL P base + mem (aUEnd P base + h.val)) +
      mem (aScanDegR P base + mem (aVEnd P base + h.val))

/-- Maintained matching array invariant (`matchCard`, `inM`, `posM`, `matchEdges`, `matchL/R`). -/
structure MatchInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  inM_bool : ∀ h : Fin P.maxEdges,
    mem (aInM P base + h.val) = 0 ∨ mem (aInM P base + h.val) = 1
  inM_alive : ∀ h : Fin P.maxEdges,
    mem (aInM P base + h.val) = 1 → mem (aAlive P base + h.val) = 1
  matchCard_le : mem (base + sMatchCard) ≤ P.maxEdges
  matchEdges_valid : ∀ i < mem (base + sMatchCard),
    ∃ h : Fin P.maxEdges,
      mem (aMatchEdges P base + i) = h.val ∧
      mem (aInM P base + h.val) = 1 ∧
      mem (aPosM P base + h.val) = i
  posM_valid : ∀ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 →
    mem (aPosM P base + h.val) < mem (base + sMatchCard) ∧
    mem (aMatchEdges P base + mem (aPosM P base + h.val)) = h.val
  matchL_iff : ∀ u : Fin P.nL, ∀ v : Fin P.nR,
    mem (aMatchL P base + u.val) = v.val + 1 ↔
      ∃ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val
  matchL_le : ∀ u : Fin P.nL, mem (aMatchL P base + u.val) ≤ P.nR
  matchR_iff : ∀ u : Fin P.nL, ∀ v : Fin P.nR,
    mem (aMatchR P base + v.val) = u.val + 1 ↔
      ∃ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val
  matchR_le : ∀ v : Fin P.nR, mem (aMatchR P base + v.val) ≤ P.nL
  match_uniqueL : ∀ h₁ h₂ : Fin P.maxEdges,
    mem (aInM P base + h₁.val) = 1 → mem (aInM P base + h₂.val) = 1 →
    mem (aUEnd P base + h₁.val) = mem (aUEnd P base + h₂.val) → h₁ = h₂
  match_uniqueR : ∀ h₁ h₂ : Fin P.maxEdges,
    mem (aInM P base + h₁.val) = 1 → mem (aInM P base + h₂.val) = 1 →
    mem (aVEnd P base + h₁.val) = mem (aVEnd P base + h₂.val) → h₁ = h₂

/-- Lazy periodic epoch invariant relating `epochTau`, `epochRem`, `memGraph`, and `memMatching`. -/
structure EpochInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  rem_le_tau : mem (base + sEpochRem) ≤ mem (base + sEpochTau)
  witness : ∃ (G₀ : Fin P.nL × Fin P.nR → Bool) (M₀ : Finset (Fin P.nL × Fin P.nR)),
    let d := mem (base + sEpochTau) - mem (base + sEpochRem)
    mem (base + sEpochTau) = M₀.card / P.epochR ∧
    IsMatching G₀ M₀ ∧
    (∀ M' : Finset (Fin P.nL × Fin P.nR), IsMatching G₀ M' →
      2 * P.phasesK * P.betaLo * M'.card ≤
        (P.phasesK + 1) * (2 * P.beta + P.betaLo) * M₀.card) ∧
    memMatching P base mem ⊆ M₀ ∩ edgeSet (memGraph P base mem) ∧
    M₀.card + (edgeSet (memGraph P base mem) \ edgeSet G₀).card ≤
      (memMatching P base mem).card + d

/-- Exact integer maintenance potential `K_flip * Φ_EDCS + Φ_scan + Φ_ovQ + Φ_scQ`. -/
@[expose] def memPotMaint (P : Params) (base : ℕ) (mem : ℕ → ℕ) : ℕ :=
  P.kFlip * ((P.beta + P.betaScan) * (mem (base + sNumG) - mem (base + sNumH)) +
    (∑ u : Fin P.nL, (mem (aDegHL P base + u.val)) ^ 2) +
    (∑ v : Fin P.nR, (mem (aDegHR P base + v.val)) ^ 2)) +
  P.cSc * ((∑ u : Fin P.nL, (mem (aScanDegL P base + u.val) - mem (aDegHL P base + u.val))) +
    (∑ v : Fin P.nR, (mem (aScanDegR P base + v.val) - mem (aDegHR P base + v.val)))) +
  P.cOv * (mem (base + sOvLLen) + mem (base + sOvRLen)) +
  80 * (mem (base + sScLLen) + mem (base + sScRLen))

/-- Exact integer epoch potential `C_epoch * (epochTau - epochRem)`. -/
@[expose] def memPotEpoch (P : Params) (base : ℕ) (mem : ℕ → ℕ) : ℕ :=
  P.cEpoch * (mem (base + sEpochTau) - mem (base + sEpochRem))

/-- Total 3-term integer potential `Φ(x) = memPotMaint + memPotEpoch` (`= 0` at initialization). -/
@[expose] def memPot (P : Params) (base : ℕ) (mem : ℕ → ℕ) : ℕ :=
  memPotMaint P base mem + memPotEpoch P base mem

/-- Quiescent full memory invariant (all four work stacks empty). -/
structure QuiescentInv (P : Params) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr : HdrInv P base mem
  pool : PoolInv P base mem
  sub : SubgraphInv P base mem
  maint : EDCSMaintInv P base mem
  matchInv : MatchInv P base mem
  epoch : EpochInv P base mem
  ovL_empty : mem (base + sOvLLen) = 0
  ovR_empty : mem (base + sOvRLen) = 0
  scL_empty : mem (base + sScLLen) = 0
  scR_empty : mem (base + sScRLen) = 0

/-- Representation relation `Rep P w base s x` linking `AbstractState P` and Word-RAM `Data 48`. -/
structure Rep (P : Params) (w base : ℕ) (s : AbstractState P) (x : Data rEDCS) : Prop where
  bounded : x.Bounded w
  base_eq : x.regs rBase = base
  quiescent : QuiescentInv P base x.mem
  graph_eq : s.graph = memGraph P base x.mem
  handle_eq : s.handleEdge = memHandleEdge P base x.mem
  matching_eq : s.matching = memMatching P base x.mem

/-! ## Semantic Bridges from `QuiescentInv` -/

section SemanticBridges

variable {P : Params} {base : ℕ} {mem : ℕ → ℕ}

/-- Characterization of `memHandleEdge P base mem h = some (u, v)`. -/
theorem memHandleEdge_eq_some_iff
    (h : Fin P.maxEdges) (u : Fin P.nL) (v : Fin P.nR) :
    memHandleEdge P base mem h = some (u, v) ↔
      mem (aAlive P base + h.val) = 1 ∧
      mem (aUEnd P base + h.val) = u.val ∧
      mem (aVEnd P base + h.val) = v.val := by
  unfold memHandleEdge
  constructor
  · intro heq
    split_ifs at heq with ha hu hv
    cases heq
    exact ⟨ha, rfl, rfl⟩
  · rintro ⟨ha, hu, hv⟩
    have hu_lt : mem (aUEnd P base + h.val) < P.nL := by
      rw [hu]
      exact u.isLt
    have hv_lt : mem (aVEnd P base + h.val) < P.nR := by
      rw [hv]
      exact v.isLt
    simp only [ha, ↓reduceIte, hu_lt, hv_lt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
      Fin.ext_iff]
    exact ⟨hu, hv⟩

/-- Characterization of `memGraph P base mem (u, v) = true`. -/
theorem memGraph_eq_true_iff
    (u : Fin P.nL) (v : Fin P.nR) :
    memGraph P base mem (u, v) = true ↔
      ∃ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val := by
  simp only [memGraph, decide_eq_true_eq, memHandleEdge_eq_some_iff]

private theorem memH_eq_true_iff
    (hs : SubgraphInv P base mem) (u : Fin P.nL) (v : Fin P.nR) :
    memH P base mem (u, v) = true ↔
      ∃ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val := by
  simp only [memH, decide_eq_true_eq, memHandleEdge_eq_some_iff]
  constructor
  · rintro ⟨h, ⟨_, hu, hv⟩, hin⟩
    exact ⟨h, hin, hu, hv⟩
  · rintro ⟨h, hin, hu, hv⟩
    exact ⟨h, ⟨hs.inH_alive h hin, hu, hv⟩, hin⟩

private theorem card_filter_exists_handle_eq {nOther maxE deg : ℕ}
    {endFixed endOther inH posH adjRow : ℕ → ℕ} {fixedVal : ℕ}
    (hsimple : ∀ h₁ h₂ : Fin maxE, inH h₁.val = 1 → inH h₂.val = 1 →
      endFixed h₁.val = endFixed h₂.val → endOther h₁.val = endOther h₂.val → h₁ = h₂)
    (hendOther_lt : ∀ h : Fin maxE, inH h.val = 1 → endOther h.val < nOther)
    (hpos : ∀ h : Fin maxE, inH h.val = 1 → endFixed h.val = fixedVal →
      posH h.val < deg ∧ adjRow (posH h.val) = h.val + 1)
    (hadj : ∀ p < deg, ∃ h : Fin maxE, adjRow p = h.val + 1 ∧ inH h.val = 1 ∧
      endFixed h.val = fixedVal ∧ posH h.val = p)
    {Q : Fin nOther → Prop} [DecidablePred Q]
    (hiff : ∀ w : Fin nOther, Q w ↔
      ∃ h : Fin maxE, inH h.val = 1 ∧ endFixed h.val = fixedVal ∧ endOther h.val = w.val) :
    (Finset.univ.filter Q).card = deg := by
  have hcard : (Finset.univ.filter Q).card = (Finset.range deg).card := by
    refine Finset.card_bij
      (fun w hw => posH (Classical.choose ((hiff w).mp (Finset.mem_filter.mp hw).2)).val) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hin, hfix, _⟩ := Classical.choose_spec ((hiff w).mp (Finset.mem_filter.mp hw).2)
      exact Finset.mem_range.mpr (hpos _ hin hfix).1
    · intro w₁ hw₁ w₂ hw₂ heq
      obtain ⟨hin₁, hfix₁, hoth₁⟩ :=
        Classical.choose_spec ((hiff w₁).mp (Finset.mem_filter.mp hw₁).2)
      obtain ⟨hin₂, hfix₂, hoth₂⟩ :=
        Classical.choose_spec ((hiff w₂).mp (Finset.mem_filter.mp hw₂).2)
      have hp₁ := hpos _ hin₁ hfix₁
      have hp₂ := hpos _ hin₂ hfix₂
      have hval_eq : (Classical.choose ((hiff w₁).mp (Finset.mem_filter.mp hw₁).2)).val + 1 =
          (Classical.choose ((hiff w₂).mp (Finset.mem_filter.mp hw₂).2)).val + 1 := by
        rw [← hp₁.2, ← hp₂.2, heq]
      have h12 : Classical.choose ((hiff w₁).mp (Finset.mem_filter.mp hw₁).2) =
          Classical.choose ((hiff w₂).mp (Finset.mem_filter.mp hw₂).2) := Fin.ext (by omega)
      rw [h12] at hoth₁
      exact Fin.ext (hoth₁.symm.trans hoth₂)
    · intro p hp_mem
      obtain ⟨h, _, hin, hfix, hpos_eq⟩ := hadj p (Finset.mem_range.mp hp_mem)
      let w : Fin nOther := ⟨endOther h.val, hendOther_lt h hin⟩
      have hmem : w ∈ Finset.univ.filter Q := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff]
        exact ⟨h, hin, hfix, rfl⟩
      refine ⟨w, hmem, ?_⟩
      obtain ⟨hin', hfix', hoth'⟩ :=
        Classical.choose_spec ((hiff w).mp (Finset.mem_filter.mp hmem).2)
      have heq_h : Classical.choose ((hiff w).mp (Finset.mem_filter.mp hmem).2) = h :=
        hsimple _ h hin' hin (hfix'.trans hfix.symm) hoth'
      rw [heq_h, hpos_eq]
  simpa only [Finset.card_range] using hcard

private theorem degSide_memH_eq (isLeft : Bool)
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem)
    {nFixed nOther : ℕ} (hF : nFixed = if isLeft then P.nL else P.nR)
    (hO : nOther = if isLeft then P.nR else P.nL) (v : Fin nFixed)
    {Q : Fin nOther → Prop} [DecidablePred Q]
    (hiff : ∀ w : Fin nOther, Q w ↔
      ∃ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 ∧
        mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) = v.val ∧
        mem ((if isLeft then aVEnd P base else aUEnd P base) + h.val) = w.val) :
    (Finset.univ.filter Q).card =
      mem ((if isLeft then aDegHL P base else aDegHR P base) + v.val) :=
  card_filter_exists_handle_eq
    (endFixed := fun i => mem ((if isLeft then aUEnd P base else aVEnd P base) + i))
    (endOther := fun i => mem ((if isLeft then aVEnd P base else aUEnd P base) + i))
    (inH := fun i => mem (aInH P base + i))
    (posH := fun i => mem ((if isLeft then aPosHL P base else aPosHR P base) + i))
    (adjRow := fun p => mem ((if isLeft then aAdjHL P base else aAdjHR P base) +
      v.val * P.betaScan + p))
    (fixedVal := v.val)
    (fun h₁ h₂ i₁ i₂ hf ho => by
      cases isLeft
      · exact hp.simple h₁ h₂ (hs.inH_alive h₁ i₁) (hs.inH_alive h₂ i₂) ho hf
      · exact hp.simple h₁ h₂ (hs.inH_alive h₁ i₁) (hs.inH_alive h₂ i₂) hf ho)
    (fun h hin => by
      subst hO
      cases isLeft
      · exact (hp.ends_lt h (hs.inH_alive h hin)).1
      · exact (hp.ends_lt h (hs.inH_alive h hin)).2)
    (fun h hin hf => by
      cases isLeft
      · exact hf ▸ hs.posHR_valid h hin
      · exact hf ▸ hs.posHL_valid h hin)
    (fun p hp_lt => by
      cases isLeft
      · exact hs.adjHR_valid ⟨v.val, hF ▸ v.isLt⟩ p hp_lt
      · exact hs.adjHL_valid ⟨v.val, hF ▸ v.isLt⟩ p hp_lt)
    hiff

private theorem degLeft_memH_eq
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) (u : Fin P.nL) :
    degLeft (memH P base mem) u = mem (aDegHL P base + u.val) :=
  degSide_memH_eq true hp hs rfl rfl u (memH_eq_true_iff hs u)

private theorem degRight_memH_eq
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) (v : Fin P.nR) :
    degRight (memH P base mem) v = mem (aDegHR P base + v.val) :=
  degSide_memH_eq false hp hs rfl rfl v fun u => (memH_eq_true_iff hs u v).trans
    ⟨fun ⟨h, hin, hu, hv⟩ => ⟨h, hin, hv, hu⟩, fun ⟨h, hin, hv, hu⟩ => ⟨h, hin, hu, hv⟩⟩

private theorem card_edgeSet_memH_eq
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem) :
    (edgeSet (memH P base mem)).card = mem (base + sNumH) := by
  rw [hs.numH_eq]
  refine Finset.card_bij
    (fun e he =>
      Classical.choose ((memH_eq_true_iff hs e.fst e.snd).mp (Finset.mem_filter.mp he).2))
    ?_ ?_ ?_
  · intro ⟨u, v⟩ he
    obtain ⟨hin, _, _⟩ :=
      Classical.choose_spec ((memH_eq_true_iff hs u v).mp (Finset.mem_filter.mp he).2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    obtain ⟨_, hu₁, hv₁⟩ :=
      Classical.choose_spec ((memH_eq_true_iff hs u₁ v₁).mp (Finset.mem_filter.mp h₁).2)
    obtain ⟨_, hu₂, hv₂⟩ :=
      Classical.choose_spec ((memH_eq_true_iff hs u₂ v₂).mp (Finset.mem_filter.mp h₂).2)
    rw [heq] at hu₁ hv₁
    exact Prod.ext (Fin.ext (hu₁.symm.trans hu₂)) (Fin.ext (hv₁.symm.trans hv₂))
  · intro h hh
    have hin := (Finset.mem_filter.mp hh).2
    have hal := hs.inH_alive h hin
    obtain ⟨hu_lt, hv_lt⟩ := hp.ends_lt h hal
    let u : Fin P.nL := ⟨mem (aUEnd P base + h.val), hu_lt⟩
    let v : Fin P.nR := ⟨mem (aVEnd P base + h.val), hv_lt⟩
    have hmem : (u, v) ∈ edgeSet (memH P base mem) := by
      simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, memH_eq_true_iff hs]
      exact ⟨h, hin, rfl, rfl⟩
    refine ⟨(u, v), hmem, ?_⟩
    obtain ⟨hin', hu', hv'⟩ :=
      Classical.choose_spec ((memH_eq_true_iff hs u v).mp (Finset.mem_filter.mp hmem).2)
    exact hp.simple _ h (hs.inH_alive _ hin') hal hu' hv'

private theorem sub_le_of_empty_queue {a b g flag len : ℕ} {Q : ℕ → Prop}
    (hlen : len = 0) (hiff : flag = 1 ↔ ∃ i, i < len ∧ Q i)
    (himp : g < a - b → flag = 1) : a - b ≤ g := by
  by_contra hgt
  obtain ⟨i, hi, _⟩ := hiff.mp (himp (by omega))
  omega

/-- A quiescent memory state induces a valid `(P.beta, P.betaLo)`-EDCS `memH` of `memGraph`. -/
theorem QuiescentInv.isEDCS (hq : QuiescentInv P base mem) :
    IsEDCS (memGraph P base mem) (memH P base mem) P.beta P.betaLo := by
  refine ⟨fun ⟨u, v⟩ hH => ?_, fun u v hH => ?_, fun u v hG hH => ?_⟩
  · obtain ⟨h, hin, hu, hv⟩ := (memH_eq_true_iff hq.sub u v).mp hH
    exact (memGraph_eq_true_iff u v).mpr ⟨h, hq.sub.inH_alive h hin, hu, hv⟩
  · rw [degLeft_memH_eq hq.pool hq.sub, degRight_memH_eq hq.pool hq.sub]
    obtain ⟨h, hin, hu, hv⟩ := (memH_eq_true_iff hq.sub u v).mp hH
    by_contra hgt
    rcases hu ▸ hv ▸ hq.maint.p1_queued h (hq.sub.inH_alive h hin) hin (by
        rw [hu, hv]
        omega) with hovL | hovR
    · obtain ⟨_, hi, _⟩ := (hq.sub.inOvL_iff u).2.mp hovL
      have := hq.ovL_empty
      omega
    · obtain ⟨_, hi, _⟩ := (hq.sub.inOvR_iff v).2.mp hovR
      have := hq.ovR_empty
      omega
  · rw [degLeft_memH_eq hq.pool hq.sub, degRight_memH_eq hq.pool hq.sub]
    obtain ⟨h, hal, hu, hv⟩ := (memGraph_eq_true_iff u v).mp hG
    have hin0 : mem (aInH P base + h.val) = 0 := (hq.sub.inH_bool h).resolve_right fun h1 => by
      simp [(memH_eq_true_iff hq.sub u v).mpr ⟨h, h1, hu, hv⟩] at hH
    have hl2 := hu ▸ hv ▸ hq.maint.l2_scan h hal hin0
    have hl1L := sub_le_of_empty_queue hq.scL_empty (hq.sub.inScL_iff u).2 (hq.maint.l1_queuedL u)
    have hl1R := sub_le_of_empty_queue hq.scR_empty (hq.sub.inScR_iff v).2 (hq.maint.l1_queuedR v)
    have hgeL := hq.sub.scanDegL_ge u
    have hgeR := hq.sub.scanDegR_ge v
    unfold Params.betaLo
    omega

/-- `memMatching` is a valid matching in `memGraph` whenever `MatchInv` holds. -/
private theorem MatchInv.isMatching
    (hm : MatchInv P base mem) :
    IsMatching (memGraph P base mem) (memMatching P base mem) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨u, v⟩ he
    have hml := (Finset.mem_filter.mp he).2
    obtain ⟨h, hinM, hu, hv⟩ := (hm.matchL_iff u v).mp hml
    exact (memGraph_eq_true_iff u v).mpr ⟨h, hm.inM_alive h hinM, hu, hv⟩
  · intro u v₁ v₂ h₁ h₂
    have hm₁ : mem (aMatchL P base + u.val) = v₁.val + 1 := (Finset.mem_filter.mp h₁).2
    have hm₂ : mem (aMatchL P base + u.val) = v₂.val + 1 := (Finset.mem_filter.mp h₂).2
    exact Fin.ext (by omega)
  · intro u₁ u₂ v h₁ h₂
    obtain ⟨h₁', hin₁, hu₁, hv₁⟩ := (hm.matchL_iff u₁ v).mp (Finset.mem_filter.mp h₁).2
    obtain ⟨h₂', hin₂, hu₂, hv₂⟩ := (hm.matchL_iff u₂ v).mp (Finset.mem_filter.mp h₂).2
    have heq := hm.match_uniqueR h₁' h₂' hin₁ hin₂ (hv₁.trans hv₂.symm)
    subst heq
    exact Fin.ext (hu₁.symm.trans hu₂)

/-- The cardinality of `memMatching` equals the header slot `sMatchCard`. -/
theorem MatchInv.card_memMatching
    (hp : PoolInv P base mem) (hm : MatchInv P base mem) :
    (memMatching P base mem).card = mem (base + sMatchCard) := by
  have hcard : (memMatching P base mem).card = (Finset.range (mem (base + sMatchCard))).card := by
    refine Finset.card_bij
      (fun e he =>
        let h := Classical.choose ((hm.matchL_iff e.fst e.snd).mp (Finset.mem_filter.mp he).2)
        mem (aPosM P base + h.val)) ?_ ?_ ?_
    · intro ⟨u, v⟩ he
      obtain ⟨hinM, _, _⟩ :=
        Classical.choose_spec ((hm.matchL_iff u v).mp (Finset.mem_filter.mp he).2)
      exact Finset.mem_range.mpr (hm.posM_valid _ hinM).1
    · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      obtain ⟨hin₁, hu₁, hv₁⟩ :=
        Classical.choose_spec ((hm.matchL_iff u₁ v₁).mp (Finset.mem_filter.mp h₁).2)
      obtain ⟨hin₂, hu₂, hv₂⟩ :=
        Classical.choose_spec ((hm.matchL_iff u₂ v₂).mp (Finset.mem_filter.mp h₂).2)
      have hpm₁ := hm.posM_valid _ hin₁
      have hpm₂ := hm.posM_valid _ hin₂
      have he12 : Classical.choose ((hm.matchL_iff u₁ v₁).mp (Finset.mem_filter.mp h₁).2) =
          Classical.choose ((hm.matchL_iff u₂ v₂).mp (Finset.mem_filter.mp h₂).2) :=
        Fin.ext (by rw [← hpm₁.2, ← hpm₂.2, heq])
      rw [he12] at hu₁ hv₁
      exact Prod.ext (Fin.ext (hu₁.symm.trans hu₂)) (Fin.ext (hv₁.symm.trans hv₂))
    · intro i hi
      obtain ⟨h, _, hinM, hposM⟩ := hm.matchEdges_valid i (Finset.mem_range.mp hi)
      have hal := hm.inM_alive h hinM
      obtain ⟨hu_lt, hv_lt⟩ := hp.ends_lt h hal
      let u : Fin P.nL := ⟨mem (aUEnd P base + h.val), hu_lt⟩
      let v : Fin P.nR := ⟨mem (aVEnd P base + h.val), hv_lt⟩
      have hmem : (u, v) ∈ memMatching P base mem := by
        simp only [memMatching, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hm.matchL_iff u v).mpr ⟨h, hinM, rfl, rfl⟩
      refine ⟨(u, v), hmem, ?_⟩
      obtain ⟨hin', hu', _⟩ :=
        Classical.choose_spec ((hm.matchL_iff u v).mp (Finset.mem_filter.mp hmem).2)
      have heq_h : _ = h := hm.match_uniqueL _ h hin' hinM hu'
      rw [heq_h, hposM]
  simpa only [Finset.card_range] using hcard

/-- A quiescent memory state satisfies the lazy-epoch EDCS matching approximation inequality. -/
theorem QuiescentInv.approx_bound (hq : QuiescentInv P base mem) :
    ∀ M' : Finset (Fin P.nL × Fin P.nR),
      IsMatching (memGraph P base mem) M' →
      P.approxNum * M'.card ≤ P.approxDen * (memMatching P base mem).card := by
  intro M' hM'
  obtain ⟨G₀, M₀, htau, hM₀, hEp0, hMsub, hupd⟩ := hq.epoch.witness
  have hd_le : (mem (base + sEpochTau) - mem (base + sEpochRem)) * P.epochR ≤ 1 * M₀.card := by
    rw [Nat.one_mul]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (htau.symm ▸ Nat.div_mul_le_self _ _)
  have htight :=
    (epoch_approx_preserved_of_subset (Nat.lt_of_succ_le P.hR)
      hM₀ hMsub hd_le hupd hEp0).2 M' hM'
  unfold Params.approxNum Params.approxDen
  exact htight.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

/-- Extract the certified `AbstractState P` represented by a quiescent memory state. -/
@[expose] def QuiescentInv.abstractState (hq : QuiescentInv P base mem) : AbstractState P where
  graph := memGraph P base mem
  handleEdge := memHandleEdge P base mem
  matching := memMatching P base mem
  isMatching := by exact MatchInv.isMatching hq.matchInv
  approx_bound := hq.approx_bound

/-- Epoch-end sparsity bound on `numH` used to charge Hopcroft–Karp rebuilds against `C_epoch`. -/
theorem QuiescentInv.numH_le_of_epoch_step
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem)
    (hEDCS : IsEDCS (memGraph P base mem) (memH P base mem) P.beta P.betaLo)
    {G₀ : Fin P.nL × Fin P.nR → Bool} {M₀ : Finset (Fin P.nL × Fin P.nR)}
    (htau : mem (base + sEpochTau) = M₀.card / P.epochR)
    (hEp0 : ∀ M' : Finset (Fin P.nL × Fin P.nR), IsMatching G₀ M' →
      2 * P.phasesK * P.betaLo * M'.card ≤
        (P.phasesK + 1) * (2 * P.beta + P.betaLo) * M₀.card)
    (hG_add : (edgeSet (memGraph P base mem) \ edgeSet G₀).card ≤ mem (base + sEpochTau) + 1) :
    mem (base + sNumH) ≤
      P.beta * (P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1) := by
  rw [← card_edgeSet_memH_eq hp hs]
  obtain ⟨M_H, _, hMH, _, _⟩ := exists_maxMatching_eq_minVertexCover (memH P base mem)
  have hH_le := card_edgeSet_le_beta_mul_maxMatching hEDCS.upper hMH
  obtain ⟨⟨hMH_sub, hMH_match⟩, _⟩ := hMH
  have hMH_G : IsMatching (memGraph P base mem) M_H :=
    ⟨fun e he => hEDCS.sub e (hMH_sub e he), hMH_match⟩
  set M_old := M_H ∩ edgeSet G₀
  obtain ⟨hMold_M, hsplit⟩ := isMatching_inter_edgeSet G₀ hMH_G
  have hMH_split : M_H.card ≤ M_old.card + (mem (base + sEpochTau) + 1) :=
    hsplit.trans (Nat.add_le_add_left hG_add _)
  have hK := P.hK
  have hR := P.hR
  have hblo_pos := P.betaLo_pos
  have hMold_le_rf : M_old.card ≤ P.ratioFactor * M₀.card := by
    have h1 : P.betaLo * M_old.card ≤ (2 * P.beta + P.betaLo) * M₀.card :=
      Nat.le_of_mul_le_mul_left
        (calc 2 * P.phasesK * (P.betaLo * M_old.card)
            = 2 * P.phasesK * P.betaLo * M_old.card := by ring
          _ ≤ (P.phasesK + 1) * (2 * P.beta + P.betaLo) * M₀.card := hEp0 M_old hMold_M
          _ ≤ (2 * P.phasesK) * (2 * P.beta + P.betaLo) * M₀.card :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          _ = 2 * P.phasesK * ((2 * P.beta + P.betaLo) * M₀.card) := by ring)
        (by omega)
    have hrf : 2 * P.beta + P.betaLo ≤ P.betaLo * P.ratioFactor := by
      have hlt := Nat.lt_div_mul_add (a := 2 * P.beta + 2 * P.betaLo) hblo_pos
      have hr : P.betaLo * P.ratioFactor =
          (2 * P.beta + 2 * P.betaLo) / P.betaLo * P.betaLo + P.betaLo := by
        unfold Params.ratioFactor
        ring
      omega
    exact Nat.le_of_mul_le_mul_left
      (h1.trans ((Nat.mul_le_mul_right _ hrf).trans (Nat.mul_assoc _ _ _).le)) hblo_pos
  have hM0_le : M₀.card ≤ P.epochR * (mem (base + sEpochTau) + 1) := by
    have hlt := htau ▸ Nat.lt_div_mul_add (a := M₀.card) (b := P.epochR) (by omega)
    have hr : P.epochR * (mem (base + sEpochTau) + 1) =
        mem (base + sEpochTau) * P.epochR + P.epochR := by ring
    omega
  have hMH_le : M_H.card ≤ (P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1) := by
    have h1 := Nat.mul_le_mul_left P.ratioFactor hM0_le
    have hr : P.ratioFactor * (P.epochR * (mem (base + sEpochTau) + 1)) +
        (mem (base + sEpochTau) + 1) =
        (P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1) := by ring
    omega
  calc (edgeSet (memH P base mem)).card
      ≤ P.beta * M_H.card := hH_le
    _ ≤ P.beta * ((P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1)) :=
        Nat.mul_le_mul_left P.beta hMH_le
    _ = P.beta * (P.ratioFactor * P.epochR + 1) * (mem (base + sEpochTau) + 1) := by ring

end SemanticBridges

/-! ## Invariant and Potential Congruence Lemmas -/

section Congruence

variable {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}

/-- Transfer `HdrInv` across memories agreeing on the constant header slots `0..7` and `21..57`. -/
theorem HdrInv.of_eq (h : HdrInv P base mem)
    (heq : ∀ a, (base ≤ a ∧ a < base + 8) ∨ (base + 21 ≤ a ∧ a < base + 58) → mem' a = mem a) :
    HdrInv P base mem' := by
  have hpar : ∀ s < 8, mem' (base + s) = mem (base + s) :=
    fun s hs => heq _ (Or.inl ⟨by omega, by omega⟩)
  exact
    { hNL := (hpar sNL (by decide)).trans h.hNL
      hNR := (hpar sNR (by decide)).trans h.hNR
      hMaxE := (hpar sMaxE (by decide)).trans h.hMaxE
      hBeta := (hpar sBeta (by decide)).trans h.hBeta
      hBetaScan := (hpar sBetaScan (by decide)).trans h.hBetaScan
      hGamma := (hpar sGamma (by decide)).trans h.hGamma
      hPhasesK := (hpar sPhasesK (by decide)).trans h.hPhasesK
      hEpochR := (hpar sEpochR (by decide)).trans h.hEpochR
      hPtr := fun s hs1 hs2 => (heq _ (Or.inr ⟨by omega, by omega⟩)).trans (h.hPtr s hs1 hs2) }

/-- Read an array base pointer from header slot `s ∈ [21, 57]`. -/
theorem HdrInv.ptr_eq (h : HdrInv P base mem) {s v : ℕ} (h1 : 21 ≤ s) (h2 : s ≤ 57)
    (hv : ptrSlotVal P base s = v) : mem (base + s) = v :=
  (h.hPtr s h1 h2).trans hv

/-- Footprint congruence: `memPot` depends only on memory addresses in `[base, base + P.space)`. -/
theorem memPot_congr
    (heq : ∀ a ∈ (Block.mk base P.space).footprint, mem' a = mem a) :
    memPot P base mem' = memPot P base mem := by
  have hmem : ∀ a, base ≤ a → a < base + P.space → mem' a = mem a :=
    fun a h1 h2 => heq a (Block.mem_footprint.mpr ⟨h1, h2⟩)
  have hslot : ∀ s < 64, mem' (base + s) = mem (base + s) := fun s hs =>
    hmem _ (by omega) (by edcs_addr)
  have harr : ∀ (off cap : ℕ), base ≤ off → off + cap ≤ base + P.space →
      ∀ i : Fin cap, mem' (off + i.val) = mem (off + i.val) :=
    fun off cap h1 h2 i =>
      hmem _ (by omega) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt off) h2)
  unfold memPot memPotMaint memPotEpoch
  rw [hslot sNumG (by decide), hslot sNumH (by decide), hslot sOvLLen (by decide),
    hslot sOvRLen (by decide), hslot sScLLen (by decide), hslot sScRLen (by decide),
    hslot sEpochTau (by decide), hslot sEpochRem (by decide)]
  simp only [harr (aDegHL P base) P.nL (by edcs_addr) (by edcs_addr),
    harr (aDegHR P base) P.nR (by edcs_addr) (by edcs_addr),
    harr (aScanDegL P base) P.nL (by edcs_addr) (by edcs_addr),
    harr (aScanDegR P base) P.nR (by edcs_addr) (by edcs_addr)]

/-- Transfer `PoolInv` across memories agreeing on the handle-pool and adjacency-list regions. -/
theorem PoolInv.of_eq (hp : PoolInv P base mem)
    (h1 : mem' (base + sBump) = mem (base + sBump) ∧
      mem' (base + sFreeTop) = mem (base + sFreeTop) ∧
      mem' (base + sNumG) = mem (base + sNumG))
    (h2 : ∀ h : Fin P.maxEdges,
      mem' (aUEnd P base + h.val) = mem (aUEnd P base + h.val) ∧
      mem' (aVEnd P base + h.val) = mem (aVEnd P base + h.val) ∧
      mem' (aAlive P base + h.val) = mem (aAlive P base + h.val) ∧
      mem' (aPrevL P base + h.val) = mem (aPrevL P base + h.val) ∧
      mem' (aNextL P base + h.val) = mem (aNextL P base + h.val) ∧
      mem' (aPrevR P base + h.val) = mem (aPrevR P base + h.val) ∧
      mem' (aNextR P base + h.val) = mem (aNextR P base + h.val) ∧
      mem' (aFreeStack P base + h.val) = mem (aFreeStack P base + h.val))
    (h3 : ∀ u : Fin P.nL, mem' (aHeadL P base + u.val) = mem (aHeadL P base + u.val))
    (h4 : ∀ v : Fin P.nR, mem' (aHeadR P base + v.val) = mem (aHeadR P base + v.val)) :
    PoolInv P base mem' := by
  obtain ⟨hbump, hft, hng⟩ := h1
  have huEq h := (h2 h).1
  have hvEq h := match h2 h with | ⟨_, hv, _⟩ => hv
  have halEq h := match h2 h with | ⟨_, _, ha, _⟩ => ha
  have hlinks h := match h2 h with | ⟨_, _, _, hr⟩ => hr
  have hfs i (hi : i < mem (base + sFreeTop)) :=
    match hlinks ⟨i, lt_of_lt_of_le hi (hp.freeTop_le.trans hp.bump_le)⟩ with
    | ⟨_, _, _, _, heq⟩ => heq
  have hlist (headOff prevOff nextOff endOff v : ℕ)
      (hhd : mem' (headOff + v) = mem (headOff + v))
      (hpE : ∀ h : Fin P.maxEdges, mem' (prevOff + h.val) = mem (prevOff + h.val))
      (hnE : ∀ h : Fin P.maxEdges, mem' (nextOff + h.val) = mem (nextOff + h.val))
      (heE : ∀ h : Fin P.maxEdges, mem' (endOff + h.val) = mem (endOff + h.val))
      (hxs : ∃ xs : List ℕ, DLChain (mem (headOff + v)) (fun k => mem (prevOff + k))
          (fun k => mem (nextOff + k)) xs ∧
        (∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges,
          h.val = k ∧ mem (aAlive P base + h.val) = 1 ∧ mem (endOff + h.val) = v)) :
      ∃ xs : List ℕ, DLChain (mem' (headOff + v)) (fun k => mem' (prevOff + k))
          (fun k => mem' (nextOff + k)) xs ∧
        (∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges,
          h.val = k ∧ mem' (aAlive P base + h.val) = 1 ∧ mem' (endOff + h.val) = v) := by
    obtain ⟨xs, hdl, hmem⟩ := hxs
    exact ⟨xs, hdl.of_mem_eq hhd
      (fun k hk => match (hmem k).mp hk with | ⟨h, hk', _⟩ => hk' ▸ hpE h)
      (fun k hk => match (hmem k).mp hk with | ⟨h, hk', _⟩ => hk' ▸ hnE h),
     fun k => (hmem k).trans
      ⟨fun ⟨h, hk, ha, he⟩ => ⟨h, hk, (halEq h).trans ha, (heE h).trans he⟩,
       fun ⟨h, hk, ha, he⟩ => ⟨h, hk, (halEq h).symm.trans ha, (heE h).symm.trans he⟩⟩⟩
  refine ⟨hbump.symm ▸ hp.bump_le, hbump.symm ▸ hft.symm ▸ hp.freeTop_le,
    fun i hi => hbump.symm ▸ (hfs i (hft ▸ hi)).symm ▸ hp.freeStack_lt i (hft ▸ hi),
    fun i j hi hj heq => hp.freeStack_nodup i j (hft ▸ hi) (hft ▸ hj)
      ((hfs i (hft ▸ hi)).symm.trans (heq.trans (hfs j (hft ▸ hj)))),
    fun h => (halEq h).symm ▸ hp.alive_bool h,
    fun h ha => hbump.symm ▸ hp.alive_lt_bump h (halEq h ▸ ha),
    fun h hlt => by
      rw [hbump] at hlt
      rw [halEq h, hp.free_iff h hlt, hft]
      exact ⟨fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs i hi).trans heq⟩,
        fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs i hi).symm.trans heq⟩⟩,
    fun h ha => match hp.ends_lt h (halEq h ▸ ha) with
      | ⟨hl, hr⟩ => ⟨(huEq h).symm ▸ hl, (hvEq h).symm ▸ hr⟩,
    fun h₁ h₂ ha₁ ha₂ hu hv => hp.simple h₁ h₂ (halEq h₁ ▸ ha₁) (halEq h₂ ▸ ha₂)
      (((huEq h₁).symm.trans hu).trans (huEq h₂)) (((hvEq h₁).symm.trans hv).trans (hvEq h₂)),
    by
      rw [hng, hp.numG_eq]
      exact congrArg Finset.card (Finset.filter_congr fun h _ => by rw [halEq h]),
    fun u => hlist _ _ _ _ u.val (h3 u) (fun h => (hlinks h).1)
      (fun h => match hlinks h with | ⟨_, hn, _⟩ => hn) huEq (hp.listL u),
    fun v => hlist _ _ _ _ v.val (h4 v)
      (fun h => match hlinks h with | ⟨_, _, hp', _⟩ => hp')
      (fun h => match hlinks h with | ⟨_, _, _, hn, _⟩ => hn) hvEq (hp.listR v)⟩

/-- Transfer `SubgraphInv` across memories agreeing on the EDCS subgraph, active-list, and
work-stack regions. -/
theorem SubgraphInv.of_eq
    (hp : PoolInv P base mem) (hs : SubgraphInv P base mem)
    (hscal : mem' (base + sNumH) = mem (base + sNumH) ∧
      mem' (base + sActLCnt) = mem (base + sActLCnt) ∧
      mem' (base + sActRCnt) = mem (base + sActRCnt) ∧
      mem' (base + sOvLLen) = mem (base + sOvLLen) ∧
      mem' (base + sOvRLen) = mem (base + sOvRLen) ∧
      mem' (base + sScLLen) = mem (base + sScLLen) ∧
      mem' (base + sScRLen) = mem (base + sScRLen))
    (hinH : ∀ h : Fin P.maxEdges, mem' (aInH P base + h.val) = mem (aInH P base + h.val))
    (hinH_edge : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 →
      mem' (aAlive P base + h.val) = mem (aAlive P base + h.val) ∧
      mem' (aUEnd P base + h.val) = mem (aUEnd P base + h.val) ∧
      mem' (aVEnd P base + h.val) = mem (aVEnd P base + h.val) ∧
      mem' (aPosHL P base + h.val) = mem (aPosHL P base + h.val) ∧
      mem' (aPosHR P base + h.val) = mem (aPosHR P base + h.val))
    (hL : ∀ a, aDegHL P base ≤ a → a < aHeadR P base → mem' a = mem a)
    (hR : ∀ a, aDegHR P base ≤ a → a < aHK P base → mem' a = mem a) :
    SubgraphInv P base mem' := by
  obtain ⟨hnumH, hactLC, hactRC, hst_lens⟩ := hscal
  obtain ⟨hovLL, hovRL, hscLL, hscRL⟩ := hst_lens
  have hL_arr (off : ℕ) (h1 : aDegHL P base ≤ off) (h2 : off + P.nL ≤ aHeadR P base) i
      (hi : i < P.nL) : mem' (off + i) = mem (off + i) := hL _ (by omega) (by omega)
  have hR_arr (off : ℕ) (h1 : aDegHR P base ≤ off) (h2 : off + P.nR ≤ aHK P base) i
      (hi : i < P.nR) : mem' (off + i) = mem (off + i) := hR _ (by omega) (by omega)
  have hR_adj (off cap : ℕ) (h1 : aDegHR P base ≤ off) (h2 : off + cap * P.betaScan ≤ aHK P base)
      (u : Fin cap) (p : ℕ) (hp_lt : p < P.betaScan) :
      mem' (off + u.val * P.betaScan + p) = mem (off + u.val * P.betaScan + p) :=
    hR _ (by omega) (by stride_omega)
  have hdL (u : Fin P.nL) := hL_arr (aDegHL P base) (by edcs_addr) (by edcs_addr) u.val u.isLt
  have hdR (v : Fin P.nR) := hR_arr (aDegHR P base) (by edcs_addr) (by edcs_addr) v.val v.isLt
  have hsL (u : Fin P.nL) := hL_arr (aScanDegL P base) (by edcs_addr) (by edcs_addr) u.val u.isLt
  have hsR (v : Fin P.nR) := hR_arr (aScanDegR P base) (by edcs_addr) (by edcs_addr) v.val v.isLt
  have hadjL := hR_adj (aAdjHL P base) P.nL (by edcs_addr) (by edcs_addr)
  have hadjR := hR_adj (aAdjHR P base) P.nR (by edcs_addr) (by edcs_addr)
  have hact {cap cnt cnt' : ℕ} (aB pB dB : ℕ)
      (h : ActInv cap cnt (fun i => mem (aB + i)) (fun u => mem (pB + u)) (fun u => mem (dB + u)))
      (hc : cnt' = cnt) (ha' : ∀ i < cap, mem' (aB + i) = mem (aB + i))
      (hp' : ∀ u < cap, mem' (pB + u) = mem (pB + u))
      (hd' : ∀ u : Fin cap, mem' (dB + u.val) = mem (dB + u.val)) :
      ActInv cap cnt' (fun i => mem' (aB + i)) (fun u => mem' (pB + u)) (fun u => mem' (dB + u)) :=
    h.of_eq hc (fun i hi => ha' i (lt_of_lt_of_le hi h.cnt_le)) hp' fun u hu => hd' ⟨u, hu⟩
  have hactL := hact (aActL P base) (aActLPos P base) (aDegHL P base)
    ⟨hs.actLCnt_le, fun i hi => (hs.actL_valid i hi).elim fun u ⟨h1, h2, h3⟩ =>
      ⟨h1.symm ▸ u.isLt, h1.symm ▸ h2, h1.symm ▸ h3⟩, fun u hu => hs.actLPos_valid ⟨u, hu⟩⟩
    hactLC (hL_arr _ (by edcs_addr) (by edcs_addr)) (hL_arr _ (by edcs_addr) (by edcs_addr)) hdL
  have hactR := hact (aActR P base) (aActRPos P base) (aDegHR P base)
    ⟨hs.actRCnt_le, fun j hj => (hs.actR_valid j hj).elim fun v ⟨h1, h2, h3⟩ =>
      ⟨h1.symm ▸ v.isLt, h1.symm ▸ h2, h1.symm ▸ h3⟩, fun v hv => hs.actRPos_valid ⟨v, hv⟩⟩
    hactRC (hR_arr _ (by edcs_addr) (by edcs_addr)) (hR_arr _ (by edcs_addr) (by edcs_addr)) hdR
  have hst {cap len len' : ℕ} {s s' f f' : ℕ → ℕ} (h : StackInv cap len s f) (hl : len' = len)
      (hs' : ∀ i < cap, s' i = s i) (hf' : ∀ v < cap, f' v = f v) :=
    h.of_eq hl (fun i hi => hs' i (lt_of_lt_of_le hi h.len_le)) hf'
  have hovL := hst ⟨hs.ovLLen_le, hs.ovL_mem, hs.ovL_nodup, fun u hu => hs.inOvL_iff ⟨u, hu⟩⟩
    hovLL (hL_arr _ (by edcs_addr) (by edcs_addr)) (hL_arr _ (by edcs_addr) (by edcs_addr))
  have hovR := hst ⟨hs.ovRLen_le, hs.ovR_mem, hs.ovR_nodup, fun v hv => hs.inOvR_iff ⟨v, hv⟩⟩
    hovRL (hR_arr _ (by edcs_addr) (by edcs_addr)) (hR_arr _ (by edcs_addr) (by edcs_addr))
  have hscL := hst ⟨hs.scLLen_le, hs.scL_mem, hs.scL_nodup, fun u hu => hs.inScL_iff ⟨u, hu⟩⟩
    hscLL (hL_arr _ (by edcs_addr) (by edcs_addr)) (hL_arr _ (by edcs_addr) (by edcs_addr))
  have hscR := hst ⟨hs.scRLen_le, hs.scR_mem, hs.scR_nodup, fun v hv => hs.inScR_iff ⟨v, hv⟩⟩
    hscRL (hR_arr _ (by edcs_addr) (by edcs_addr)) (hR_arr _ (by edcs_addr) (by edcs_addr))
  refine ⟨fun h => (hinH h).symm ▸ hs.inH_bool h,
    fun h hh => (hinH_edge h ((hinH h).symm.trans hh)).1.trans
      (hs.inH_alive h ((hinH h).symm.trans hh)),
    by
      rw [hnumH, hs.numH_eq]
      exact congrArg Finset.card (Finset.filter_congr fun h _ => by rw [hinH h]),
    fun u => (hdL u).symm ▸ hs.degHL_le u, fun v => (hdR v).symm ▸ hs.degHR_le v,
    fun u => (hdL u).symm ▸ (hsL u).symm ▸ hs.scanDegL_ge u,
    fun u => (hsL u).symm ▸ hs.scanDegL_le u,
    fun v => (hdR v).symm ▸ (hsR v).symm ▸ hs.scanDegR_ge v,
    fun v => (hsR v).symm ▸ hs.scanDegR_le v,
    fun u p hp_lt => by
      obtain ⟨h, ha, hh, hu, hpos⟩ := hs.adjHL_valid u p (hdL u ▸ hp_lt)
      obtain ⟨_, heu, _, hepL, _⟩ := hinH_edge h hh
      exact ⟨h, (hadjL u p (lt_of_lt_of_le (hdL u ▸ hp_lt) (hs.degHL_le u))).trans ha,
        (hinH h).trans hh, heu.trans hu, hepL.trans hpos⟩,
    fun h hh => by
      have hh' := (hinH h).symm.trans hh
      obtain ⟨_, heu, _, hepL, _⟩ := hinH_edge h hh'
      have hpos := hs.posHL_valid h hh'
      have hu_lt := (hp.ends_lt h (hs.inH_alive h hh')).1
      dsimp only
      rw [heu, hepL, hdL ⟨_, hu_lt⟩,
        hadjL ⟨_, hu_lt⟩ _ (lt_of_lt_of_le hpos.1 (hs.degHL_le ⟨_, hu_lt⟩))]
      exact hpos,
    fun v p hp_lt => by
      obtain ⟨h, ha, hh, hv, hpos⟩ := hs.adjHR_valid v p (hdR v ▸ hp_lt)
      obtain ⟨_, _, hev, _, hepR⟩ := hinH_edge h hh
      exact ⟨h, (hadjR v p (lt_of_lt_of_le (hdR v ▸ hp_lt) (hs.degHR_le v))).trans ha,
        (hinH h).trans hh, hev.trans hv, hepR.trans hpos⟩,
    fun h hh => by
      have hh' := (hinH h).symm.trans hh
      obtain ⟨_, _, hev, _, hepR⟩ := hinH_edge h hh'
      have hpos := hs.posHR_valid h hh'
      have hv_lt := (hp.ends_lt h (hs.inH_alive h hh')).2
      dsimp only
      rw [hev, hepR, hdR ⟨_, hv_lt⟩,
        hadjR ⟨_, hv_lt⟩ _ (lt_of_lt_of_le hpos.1 (hs.degHR_le ⟨_, hv_lt⟩))]
      exact hpos,
    hactL.cnt_le,
    fun i hi => match hactL.act_valid i hi with | ⟨h1, h2, h3⟩ => ⟨⟨_, h1⟩, rfl, h2, h3⟩,
    fun u => hactL.pos_valid u.val u.isLt, hactR.cnt_le,
    fun j hj => match hactR.act_valid j hj with | ⟨h1, h2, h3⟩ => ⟨⟨_, h1⟩, rfl, h2, h3⟩,
    fun v => hactR.pos_valid v.val v.isLt,
    hovL.len_le, hovL.mem_valid, hovL.nodup, fun u => hovL.flag_iff u.val u.isLt,
    hovR.len_le, hovR.mem_valid, hovR.nodup, fun v => hovR.flag_iff v.val v.isLt,
    hscL.len_le, hscL.mem_valid, hscL.nodup, fun u => hscL.flag_iff u.val u.isLt,
    hscR.len_le, hscR.mem_valid, hscR.nodup, fun v => hscR.flag_iff v.val v.isLt⟩

/-- Transfer `MatchInv` across memories agreeing on the matching arrays. -/
theorem MatchInv.of_eq (hm : MatchInv P base mem)
    (hmc : mem' (base + sMatchCard) = mem (base + sMatchCard))
    (hinM : ∀ h : Fin P.maxEdges, mem' (aInM P base + h.val) = mem (aInM P base + h.val))
    (hM_edge : ∀ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 →
      mem' (aAlive P base + h.val) = mem (aAlive P base + h.val) ∧
      mem' (aUEnd P base + h.val) = mem (aUEnd P base + h.val) ∧
      mem' (aVEnd P base + h.val) = mem (aVEnd P base + h.val) ∧
      mem' (aPosM P base + h.val) = mem (aPosM P base + h.val))
    (hme : ∀ i < mem (base + sMatchCard),
      mem' (aMatchEdges P base + i) = mem (aMatchEdges P base + i))
    (hmL : ∀ u : Fin P.nL, mem' (aMatchL P base + u.val) = mem (aMatchL P base + u.val))
    (hmR : ∀ v : Fin P.nR, mem' (aMatchR P base + v.val) = mem (aMatchR P base + v.val)) :
    MatchInv P base mem' := by
  have hmem_iff (u : Fin P.nL) (v : Fin P.nR) :
      (∃ h : Fin P.maxEdges, mem (aInM P base + h.val) = 1 ∧
        mem (aUEnd P base + h.val) = u.val ∧ mem (aVEnd P base + h.val) = v.val) ↔
      (∃ h : Fin P.maxEdges, mem' (aInM P base + h.val) = 1 ∧
        mem' (aUEnd P base + h.val) = u.val ∧ mem' (aVEnd P base + h.val) = v.val) :=
    ⟨fun ⟨h, hh, hu, hv⟩ => match hM_edge h hh with
      | ⟨_, heu, hev, _⟩ => ⟨h, (hinM h).trans hh, heu.trans hu, hev.trans hv⟩,
     fun ⟨h, hh, hu, hv⟩ => match hM_edge h ((hinM h).symm.trans hh) with
      | ⟨_, heu, hev, _⟩ => ⟨h, (hinM h).symm.trans hh, heu.symm.trans hu, hev.symm.trans hv⟩⟩
  have huniq (f f' : Fin P.maxEdges → ℕ)
      (hfeq : ∀ h, mem (aInM P base + h.val) = 1 → f' h = f h)
      (hu : ∀ h₁ h₂, mem (aInM P base + h₁.val) = 1 → mem (aInM P base + h₂.val) = 1 →
        f h₁ = f h₂ → h₁ = h₂)
      h₁ h₂ (h1 : mem' (aInM P base + h₁.val) = 1) (h2 : mem' (aInM P base + h₂.val) = 1)
      (heq : f' h₁ = f' h₂) :=
    hu h₁ h₂ ((hinM h₁).symm.trans h1) ((hinM h₂).symm.trans h2)
      (((hfeq h₁ ((hinM h₁).symm.trans h1)).symm.trans heq).trans
        (hfeq h₂ ((hinM h₂).symm.trans h2)))
  exact
    { inM_bool := fun h => (hinM h).symm ▸ hm.inM_bool h
      inM_alive := fun h hh => (hM_edge h ((hinM h).symm.trans hh)).1.trans
        (hm.inM_alive h ((hinM h).symm.trans hh))
      matchCard_le := hmc.symm ▸ hm.matchCard_le
      matchEdges_valid := fun i hi => by
        obtain ⟨h, hme', hin', hpm'⟩ := hm.matchEdges_valid i (hmc ▸ hi)
        obtain ⟨_, _, _, hpm_eq⟩ := hM_edge h hin'
        exact ⟨h, (hme i (hmc ▸ hi)).trans hme', (hinM h).trans hin', hpm_eq.trans hpm'⟩
      posM_valid := fun h hh => by
        have hh' := (hinM h).symm.trans hh
        obtain ⟨_, _, _, hpm_eq⟩ := hM_edge h hh'
        have hpm := hm.posM_valid h hh'
        rw [hmc, hpm_eq, hme _ hpm.1]
        exact hpm
      matchL_iff := fun u v => (hmL u ▸ hm.matchL_iff u v).trans (hmem_iff u v)
      matchL_le := fun u => (hmL u).symm ▸ hm.matchL_le u
      matchR_iff := fun u v => (hmR v ▸ hm.matchR_iff u v).trans (hmem_iff u v)
      matchR_le := fun v => (hmR v).symm ▸ hm.matchR_le v
      match_uniqueL := huniq _ _ (fun h hh => match hM_edge h hh with | ⟨_, heu, _⟩ => heu)
        hm.match_uniqueL
      match_uniqueR := huniq _ _ (fun h hh => match hM_edge h hh with | ⟨_, _, hev, _⟩ => hev)
        hm.match_uniqueR }

end Congruence

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
