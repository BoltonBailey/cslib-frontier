/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants

/-!
# Handle-Pool Allocation and Graph-Adjacency Linking for Dynamic EDCS

This module provides shared edge-operation frame/invariant infrastructure (`EdgeFrameRegions`,
`EdgeOpPreserved`, `exec_storeEdgeArr_step`, `edcs_dl_addrs_ok`) and the `Basis.standard` Word-RAM
edge-handle allocator and graph-adjacency linking routine (`allocAndLinkGCode`) together with its
execution, invariant-preservation, potential-change, and memory-frame certificate.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.EdgeFrameRegions`, `EdgeOpPreserved`: structured
  frame decompositions shared by `allocAndLinkGCode` and `unlinkAndFreeGCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.allocAndLinkGCode`: allocate a free edge handle
  into `rH` and link `(rU, rV)` into both `G`-adjacency doubly-linked lists (`≤ 125` steps).

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.edcs_edge_op_potMaint_eq`: maintenance-potential
  difference identity shared by `allocAndLinkGCode` and `unlinkAndFreeGCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.memGraph_update_of_memHandleEdge_update`: derives
  a point update of `memGraph` from a single-handle update of `memHandleEdge`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_allocAndLinkGCode`: execution, invariant,
  semantic update (`memHandleEdge`, `memGraph`, `memMatching`), exact potential increment
  `+ P.kFlip * (P.beta + P.betaScan)`, and memory-frame certificate for `allocAndLinkGCode`.

## Implementation notes

Multi-conjunct internal postconditions and frame decompositions are structured as named `Prop`
records (`AllocHandlePost`, `EdgeFrameRegions`, `EdgeOpPreserved`, `AllocAndLinkPost`), and the
post-insertion invariant and potential assembly is factored into private `allocAndLinkG_post_invs`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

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

/-! ## Shared Edge-Operation Frame and Doubly-Linked List Helpers -/

/-- Memory regions left untouched by a single graph-edge link or unlink at handle `h`. -/
structure EdgeFrameRegions (P : Params) (base : ℕ) (h : Fin P.maxEdges)
    (mem mem' : ℕ → ℕ) : Prop where
  /-- Constant header slots (`0..7` and `21..57`) are preserved. -/
  hdr : ∀ a, (base ≤ a ∧ a < base + 8) ∨ (base + 21 ≤ a ∧ a < base + 58) → mem' a = mem a
  /-- Non-pool scalar header slots (`11..20`) are preserved. -/
  scalars : ∀ s, 11 ≤ s → s ≤ 20 → mem' (base + s) = mem (base + s)
  /-- `alive[h']` is preserved for all handles `h' ≠ h`. -/
  alive_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val)
  /-- `uEnd[h']` is preserved for all handles `h' ≠ h`. -/
  uEnd_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aUEnd P base + h'.val) = mem (aUEnd P base + h'.val)
  /-- `vEnd[h']` is preserved for all handles `h' ≠ h`. -/
  vEnd_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aVEnd P base + h'.val) = mem (aVEnd P base + h'.val)
  /-- `inH[h']` is preserved for all handles `h' ≠ h`. -/
  inH_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aInH P base + h'.val) = mem (aInH P base + h'.val)
  /-- `inM[h']` is preserved for all handles `h' ≠ h`. -/
  inM_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
    mem' (aInM P base + h'.val) = mem (aInM P base + h'.val)
  /-- EDCS position arrays `[aPosHL, aInM)` are preserved. -/
  posH : ∀ a, aPosHL P base ≤ a → a < aInM P base → mem' a = mem a
  /-- Matching position/edge arrays `[aPosM, aFreeStack)` are preserved. -/
  posM : ∀ a, aPosM P base ≤ a → a < aFreeStack P base → mem' a = mem a
  /-- Left-vertex EDCS/matching/stack arrays `[aDegHL, aHeadR)` are preserved. -/
  left : ∀ a, aDegHL P base ≤ a → a < aHeadR P base → mem' a = mem a
  /-- Right-vertex and packed-adjacency arrays `[aDegHR, aHK)` are preserved. -/
  right : ∀ a, aDegHR P base ≤ a → a < aHK P base → mem' a = mem a

/-- Derive `EdgeFrameRegions` from the single-edge modification frame of link/unlink routines. -/
theorem edcs_edge_frame_regions {P : Params} {base ft : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    (hft : ft < P.maxEdges)
    (hframe : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
      a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      a ≠ aFreeStack P base + ft →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
      mem' a = mem a) :
    EdgeFrameRegions P base h mem mem' := by
  have := h.isLt
  have := u.isLt
  have := v.isLt
  have hdisj : ∀ a,
      ((base ≤ a ∧ a < base + 8) ∨ (base + 11 ≤ a ∧ a < base + 58) ∨
        (aPosHL P base ≤ a ∧ a < aInM P base) ∨
        (aPosM P base ≤ a ∧ a < aFreeStack P base) ∨
        (aDegHL P base ≤ a ∧ a < aHeadR P base) ∨
        (aDegHR P base ≤ a ∧ a < aHK P base)) →
      mem' a = mem a := fun a ha => by
    dsimp only [sBump, sFreeTop, sNumG, aUEnd, aVEnd, aAlive, aInH, aInM, aPrevL, aPosHL, aPosM,
      aFreeStack, aHeadL, aDegHL, aHeadR, aDegHR, aAdjHL, aAdjHR, aHK, aRightBase, aLeftBase] at *
    rcases ha with h1 | h1 | h1 | h1 | h1 | h1 <;>
      exact hframe a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hne_arr : ∀ (off : ℕ) (h' : Fin P.maxEdges), h' ≠ h →
      (off = aAlive P base ∨ off = aUEnd P base ∨ off = aVEnd P base ∨
        off = aInH P base ∨ off = aInM P base) →
      mem' (off + h'.val) = mem (off + h'.val) := fun off h' hne hoff => by
    have := h'.isLt
    have hneq : h'.val ≠ h.val := fun heq => hne (Fin.ext heq)
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;> (
      dsimp only [sBump, sFreeTop, sNumG, aUEnd, aVEnd, aAlive, aInH, aInM, aPrevL, aPosHL,
        aFreeStack, aHeadL, aHeadR, aRightBase, aLeftBase] at *
      exact hframe _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  exact
    { hdr := fun a ha => hdisj a (ha.elim Or.inl fun h1 => Or.inr (Or.inl ⟨by omega, h1.2⟩))
      scalars := fun s hs1 hs2 => hdisj (base + s) (Or.inr (Or.inl ⟨by omega, by omega⟩))
      alive_ne := fun h' hne => hne_arr _ h' hne (Or.inl rfl)
      uEnd_ne := fun h' hne => hne_arr _ h' hne (Or.inr (Or.inl rfl))
      vEnd_ne := fun h' hne => hne_arr _ h' hne (Or.inr (Or.inr (Or.inl rfl)))
      inH_ne := fun h' hne => hne_arr _ h' hne (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      inM_ne := fun h' hne => hne_arr _ h' hne (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      posH := fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
      posM := fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))
      left := fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))
      right := fun a h1 h2 => hdisj a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))) }

/-- Subgraph, matching, epoch-potential, and degree invariants preserved across a graph-only edge
link or unlink. -/
structure EdgeOpPreserved (P : Params) (base : ℕ) (mem mem' : ℕ → ℕ) : Prop where
  /-- `SubgraphInv` is preserved. -/
  sub : SubgraphInv P base mem'
  /-- `MatchInv` is preserved. -/
  matchInv : MatchInv P base mem'
  /-- Semantic matching `memMatching` is unchanged. -/
  matching_eq : memMatching P base mem' = memMatching P base mem
  /-- Epoch potential `memPotEpoch` is unchanged. -/
  potEpoch_eq : memPotEpoch P base mem' = memPotEpoch P base mem
  /-- Left EDCS degrees are unchanged. -/
  degHL_eq : ∀ u' : Fin P.nL, mem' (aDegHL P base + u'.val) = mem (aDegHL P base + u'.val)
  /-- Right EDCS degrees are unchanged. -/
  degHR_eq : ∀ v' : Fin P.nR, mem' (aDegHR P base + v'.val) = mem (aDegHR P base + v'.val)
  /-- Left scan degrees are unchanged. -/
  scanDegL_eq : ∀ u' : Fin P.nL, mem' (aScanDegL P base + u'.val) = mem (aScanDegL P base + u'.val)
  /-- Right scan degrees are unchanged. -/
  scanDegR_eq : ∀ v' : Fin P.nR, mem' (aScanDegR P base + v'.val) = mem (aScanDegR P base + v'.val)

/-- Shared preservation of `SubgraphInv`, `MatchInv`, `memMatching`, `memPotEpoch`, and EDCS
degree arrays for a graph-only edge update at a handle `h` with `inH[h] = inM[h] = 0`. -/
theorem edcs_edge_op_sub_match_pot {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges}
    (hp : PoolInv P base mem) (hsub : SubgraphInv P base mem) (hm : MatchInv P base mem)
    (hinH_h0 : mem (aInH P base + h.val) = 0) (hinM_h0 : mem (aInM P base + h.val) = 0)
    (hscal : ∀ s, 11 ≤ s → s ≤ 20 → mem' (base + s) = mem (base + s))
    (hinH_eq : ∀ h' : Fin P.maxEdges, mem' (aInH P base + h'.val) = mem (aInH P base + h'.val))
    (hinM_eq : ∀ h' : Fin P.maxEdges, mem' (aInM P base + h'.val) = mem (aInM P base + h'.val))
    (hal_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val))
    (hu_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aUEnd P base + h'.val) = mem (aUEnd P base + h'.val))
    (hv_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aVEnd P base + h'.val) = mem (aVEnd P base + h'.val))
    (hposH : ∀ a, aPosHL P base ≤ a → a < aInM P base → mem' a = mem a)
    (hposM : ∀ a, aPosM P base ≤ a → a < aFreeStack P base → mem' a = mem a)
    (hL : ∀ a, aDegHL P base ≤ a → a < aHeadR P base → mem' a = mem a)
    (hR : ∀ a, aDegHR P base ≤ a → a < aHK P base → mem' a = mem a) :
    EdgeOpPreserved P base mem mem' := by
  have hsub_y : SubgraphInv P base mem' := hsub.of_eq hp
    ⟨hscal sNumH (by decide) (by decide), hscal sActLCnt (by decide) (by decide),
      hscal sActRCnt (by decide) (by decide), hscal sOvLLen (by decide) (by decide),
      hscal sOvRLen (by decide) (by decide), hscal sScLLen (by decide) (by decide),
      hscal sScRLen (by decide) (by decide)⟩
    hinH_eq
    (fun h' hh' => by
      have hne : h' ≠ h := fun heq => by
        subst heq
        omega
      have := h'.isLt
      exact ⟨hal_ne h' hne, hu_ne h' hne, hv_ne h' hne,
        hposH _ (by edcs_addr) (by edcs_addr), hposH _ (by edcs_addr) (by edcs_addr)⟩)
    hL hR
  have hmatch_y : MatchInv P base mem' := hm.of_eq (hscal sMatchCard (by decide) (by decide))
    hinM_eq
    (fun h' hh' => by
      have hne : h' ≠ h := fun heq => by
        subst heq
        omega
      have := h'.isLt
      exact ⟨hal_ne h' hne, hu_ne h' hne, hv_ne h' hne, hposM _ (by edcs_addr) (by edcs_addr)⟩)
    (fun i hi => by
      have := lt_of_lt_of_le hi hm.matchCard_le
      exact hposM _ (by edcs_addr) (by edcs_addr))
    (fun u' => by
      have := u'.isLt
      exact hL _ (by edcs_addr) (by edcs_addr))
    (fun v' => by
      have := v'.isLt
      exact hR _ (by edcs_addr) (by edcs_addr))
  have hmt_eq : memMatching P base mem' = memMatching P base mem := by
    ext ⟨u', v'⟩
    have := u'.isLt
    simp [memMatching, hL (aMatchL P base + u'.val) (by edcs_addr) (by edcs_addr)]
  have hpotE : memPotEpoch P base mem' = memPotEpoch P base mem := by
    unfold memPotEpoch
    rw [hscal sEpochTau (by decide) (by decide), hscal sEpochRem (by decide) (by decide)]
  exact
    { sub := hsub_y
      matchInv := hmatch_y
      matching_eq := hmt_eq
      potEpoch_eq := hpotE
      degHL_eq := fun u' => by
        have := u'.isLt
        exact hL _ (by edcs_addr) (by edcs_addr)
      degHR_eq := fun v' => by
        have := v'.isLt
        exact hR _ (by edcs_addr) (by edcs_addr)
      scanDegL_eq := fun u' => by
        have := u'.isLt
        exact hL _ (by edcs_addr) (by edcs_addr)
      scanDegR_eq := fun v' => by
        have := v'.isLt
        exact hR _ (by edcs_addr) (by edcs_addr) }

/-- Maintenance-potential difference identity when a graph-only edge operation changes only
`numG` while preserving all other maintenance scalars and degree/scan arrays. -/
theorem edcs_edge_op_potMaint_eq {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hscal : ∀ s, 11 ≤ s → s ≤ 20 → mem' (base + s) = mem (base + s))
    (hpres : EdgeOpPreserved P base mem mem') :
    memPotMaint P base mem' + P.kFlip * (P.beta + P.betaScan) *
      (mem (base + sNumG) - mem (base + sNumH)) =
    memPotMaint P base mem + P.kFlip * (P.beta + P.betaScan) *
      (mem' (base + sNumG) - mem (base + sNumH)) := by
  unfold memPotMaint
  rw [hscal sNumH (by decide) (by decide), hscal sOvLLen (by decide) (by decide),
    hscal sOvRLen (by decide) (by decide), hscal sScLLen (by decide) (by decide),
    hscal sScRLen (by decide) (by decide)]
  simp only [hpres.degHL_eq, hpres.degHR_eq, hpres.scanDegL_eq, hpres.scanDegR_eq]
  ring

/-- Derive the `memGraph` point update from a single-handle update of `memHandleEdge`. -/
theorem memGraph_update_of_memHandleEdge_update {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    {o : Option (Fin P.nL × Fin P.nR)} {b : Bool}
    (hhe : memHandleEdge P base mem' = Function.update (memHandleEdge P base mem) h o)
    (ho_eq : ∀ e, o = some e → e = (u, v))
    (hold_eq : ∀ e, memHandleEdge P base mem h = some e → e = (u, v))
    (hat_uv : (∃ h', memHandleEdge P base mem' h' = some (u, v)) ↔ b = true) :
    memGraph P base mem' = Function.update (memGraph P base mem) (u, v) b :=
  funext fun ⟨u', v'⟩ => by
    rcases eq_or_ne (u', v') (u, v) with heq | hne
    · cases heq
      rw [Function.update_self, memGraph, Bool.eq_iff_iff, decide_eq_true_eq]
      exact hat_uv
    · simp only [Function.update_of_ne hne, memGraph, hhe]
      congr 1
      apply propext
      refine ⟨fun ⟨h', hh'⟩ => ?_, fun ⟨h', hh'⟩ => ?_⟩
      · rcases eq_or_ne h' h with rfl | hne'
        · simp only [Function.update_self] at hh'
          exact absurd (ho_eq _ hh') hne
        · exact ⟨h', (Function.update_of_ne hne' _ _).symm.trans hh'⟩
      · rcases eq_or_ne h' h with rfl | hne'
        · exact absurd (hold_eq _ hh') hne
        · exact ⟨h', (Function.update_of_ne hne' _ _).trans hh'⟩

/-- Store `src` into edge array `ptrSlot ∈ [21, 35)` at handle `rH`, preserving `HdrInv`. -/
theorem exec_storeEdgeArr_step {P : Params} {w base ptrSlot aBase val : ℕ}
    {h : Fin P.maxEdges} {src : Fin 48} {x : Data 48}
    (hptr_lo : 21 ≤ ptrSlot) (hptr_hi : ptrSlot < 35)
    (hv_ptr : ptrSlotVal P base ptrSlot = aBase)
    (hsrc : src ≠ rPtr) (hb : x.regs rBase = base) (hh : x.regs rH = h.val)
    (hv : x.regs src = val) (hhdr : HdrInv P base x.mem)
    (hw : Fits w (P.wordBound base)) :
    ∃ y, ExecWithin w (storeArr ptrSlot rH src) x y 5 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → y.regs i = x.regs i) ∧
      HdrInv P base y.mem ∧
      y.mem (aBase + h.val) = val ∧
      (∀ a, a ≠ aBase + h.val → y.mem a = x.mem a) := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hptr_eq : x.mem (base + ptrSlot) = aBase := hhdr.ptr_eq hptr_lo (by omega) hv_ptr
  have haddr_eq : aBase = base + 64 + (ptrSlot - 21) * P.maxEdges :=
    hv_ptr.symm.trans (ptrSlotVal_edge P base hptr_lo hptr_hi).symm
  have hmul : (ptrSlot - 21 + 1) * P.maxEdges ≤ 14 * P.maxEdges :=
    Nat.mul_le_mul_right _ (by omega)
  have hr : (ptrSlot - 21 + 1) * P.maxEdges = (ptrSlot - 21) * P.maxEdges + P.maxEdges := by ring
  have hh_lt : h.val < P.maxEdges := h.isLt
  obtain ⟨y, e, by_, hrest⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := ptrSlot) (idxVal := h.val) (val := val) (idx := rH) (src := src)
    (by decide) hsrc hb hh hv (hfit_sp.of_le (by edcs_addr))
    (by
      rw [hptr_eq, haddr_eq]
      exact hfit_sp.of_le (by edcs_addr))
  obtain ⟨rry, my, fmy⟩ := hrest
  rw [hptr_eq] at my fmy
  have hhdr' : HdrInv P base y.mem := hhdr.of_eq fun a ha =>
    fmy a (by
      rw [haddr_eq]
      rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
  exact ⟨y, e, by_, rry, hhdr', my, fmy⟩

/-- Instantiate `DLMemSpec` from `HdrInv` and layout ordering. -/
theorem edcs_dl_addrs_ok {P : Params}
    {w base headPtr prevPtr nextPtr cap hBase pBase nBase : ℕ} {mem : ℕ → ℕ}
    (hhdr : HdrInv P base mem) (hw : Fits w (P.wordBound base))
    (h1_lo : 21 ≤ headPtr) (h1_hi : headPtr ≤ 57) (h1_val : ptrSlotVal P base headPtr = hBase)
    (h2_lo : 21 ≤ prevPtr) (h2_hi : prevPtr ≤ 57) (h2_val : ptrSlotVal P base prevPtr = pBase)
    (h3_lo : 21 ≤ nextPtr) (h3_hi : nextPtr ≤ 57) (h3_val : ptrSlotVal P base nextPtr = nBase)
    (hp_lo : base + 64 ≤ pBase) (hpn_le : pBase + P.maxEdges ≤ nBase)
    (hnh_le : nBase + P.maxEdges ≤ hBase) (hh_hi : hBase + cap ≤ base + P.space) :
    DLMemSpec w base headPtr prevPtr nextPtr cap P.maxEdges hBase pBase nBase mem := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  refine ⟨hhdr.ptr_eq h1_lo h1_hi h1_val, hhdr.ptr_eq h2_lo h2_hi h2_val,
    hhdr.ptr_eq h3_lo h3_hi h3_val, fun _ _ _ _ => by omega, fun _ _ _ _ => by omega,
    fun _ _ _ _ => by omega, ?_, hfit_sp.of_le (by edcs_addr), hfit_sp.of_le (by edcs_addr),
    hfit_sp.of_le (by edcs_addr), by fits, by fits, by fits⟩
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl <;>
    exact ⟨fun _ _ => by omega, fun _ _ => ⟨by omega, by omega⟩⟩

/-! ## Handle-Allocation and `allocAndLinkGCode` Subroutines -/

private def allocHandleCode : Code .standard 48 :=
  .seq (loadHdr rVal sFreeTop)
    (.branch (.eq rVal rZero)
      (.seq (loadHdr rH sBump)
        (.seq (ram[ rVal ← rH + rOne ]) (storeHdr sBump rVal)))
      (.seq (ram[ rVal ← rVal - rOne ])
        (.seq (storeHdr sFreeTop rVal) (loadArr rH pFreeStack rVal))))

private def linkGCode : Code .standard 48 :=
  .seq (storeArr pUEnd rH rU)
    (.seq (storeArr pVEnd rH rV)
      (.seq (storeArr pAlive rH rOne)
        (.seq (storeArr pInH rH rZero)
          (.seq (storeArr pInM rH rZero)
            (.seq (dlInsertCode pHeadL pPrevL pNextL rU)
              (.seq (dlInsertCode pHeadR pPrevR pNextR rV)
                (.seq (loadHdr rVal sNumG)
                  (.seq (ram[ rVal ← rVal + rOne ]) (storeHdr sNumG rVal)))))))))

/-- Allocate a free handle into `rH` and link edge `(rU, rV)` into `G` (`≤ 125` steps), preserving
`HdrInv`, `PoolInv`, `SubgraphInv`, `MatchInv`, and updating `memHandleEdge`, `memGraph`, and
`numG` (`+ 1`). -/
def allocAndLinkGCode : Code .standard 48 :=
  .seq allocHandleCode linkGCode

private structure AllocHandlePost (P : Params) (w base : ℕ) (x y : Data 48)
    (h : Fin P.maxEdges) : Prop where
  exec : ExecWithin w allocHandleCode x y 20
  base_eq : y.regs rBase = base
  h_eq : y.regs rH = h.val
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rH → y.regs i = x.regs i
  alive_h0 : x.mem (aAlive P base + h.val) = 0
  bump_mono : x.mem (base + sBump) ≤ y.mem (base + sBump)
  bump_le : y.mem (base + sBump) ≤ P.maxEdges
  freeTop_le : y.mem (base + sFreeTop) ≤ y.mem (base + sBump)
  h_lt_bump : h.val < y.mem (base + sBump)
  freeStack_lt : ∀ i < y.mem (base + sFreeTop),
    y.mem (aFreeStack P base + i) < y.mem (base + sBump)
  freeStack_nodup : ∀ i j, i < y.mem (base + sFreeTop) → j < y.mem (base + sFreeTop) →
    y.mem (aFreeStack P base + i) = y.mem (aFreeStack P base + j) → i = j
  free_iff_ne : ∀ h' : Fin P.maxEdges, h'.val < y.mem (base + sBump) → h' ≠ h →
    (x.mem (aAlive P base + h'.val) = 0 ↔
      ∃ i < y.mem (base + sFreeTop), y.mem (aFreeStack P base + i) = h'.val)
  freeStack_ne_h : ∀ i < y.mem (base + sFreeTop), y.mem (aFreeStack P base + i) ≠ h.val
  frame : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → y.mem a = x.mem a

private theorem exec_allocHandleCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem)
    (hfree : ∃ h₀ : Fin P.maxEdges, x.mem (aAlive P base + h₀.val) = 0) :
    ∃ (y : Data 48) (h : Fin P.maxEdges), AllocHandlePost P w base x y h := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sFreeTop) (dst := rVal) (by decide) hb (hfit_sp.of_le (by edcs_addr))
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  have h0_1 : x1.regs rZero = 0 := (rr1 rZero (by decide) (by decide)).trans h0
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
  by_cases hft0 : x.mem (base + sFreeTop) = 0
  · have hcond : (Cond.eq rVal rZero).Holds x1 := by rw [Cond.holds_eq, rv1, hft0, h0_1]
    have hbump_lt : x.mem (base + sBump) < P.maxEdges := by
      obtain ⟨h₀, hh₀⟩ := hfree
      by_contra hge
      have := h₀.isLt
      obtain ⟨_, hi, _⟩ := (hp.free_iff h₀ (by omega)).mp hh₀
      omega
    let h : Fin P.maxEdges := ⟨x.mem (base + sBump), hbump_lt⟩
    have hal_h : x.mem (aAlive P base + h.val) = 0 :=
      (hp.alive_bool h).resolve_right fun h1' => Nat.lt_irrefl _ (hp.alive_lt_bump h h1')
    obtain ⟨x2, e2, m2, hrest2⟩ := exec_loadHdr_step (w := w) (base := base)
      (slot := sBump) (dst := rH) (by decide) b1 (hfit_sp.of_le (by edcs_addr))
    obtain ⟨b2, rh2, rr2⟩ := hrest2
    rw [m1] at rh2
    obtain ⟨_, y, e3, e4, hrest3⟩ := exec_addOne_storeHdr_step (w := w)
      (base := base) (slot := sBump) (v := x.mem (base + sBump)) (dst := rVal) (src := rH)
      (by decide) (by decide) b2 rh2 ((rr2 rOne (by decide) (by decide)).trans h1_1)
      (hfit_sp.of_le ((Nat.succ_le_of_lt hbump_lt).trans (by edcs_addr)))
      (hfit_sp.of_le (by edcs_addr))
    obtain ⟨by_, _, rry, mby, fmy⟩ := hrest3
    have hframe a (ha : a ≠ base + sBump) : y.mem a = x.mem a :=
      (fmy a ha).trans ((congrFun m2 a).trans (congrFun m1 a))
    have hft_y : y.mem (base + sFreeTop) = 0 := (hframe _ (by edcs_addr)).trans hft0
    refine ⟨y, h, ⟨(e1.seq ((e2.seq (e3.seq e4)).branch_pos hcond)).mono (by omega), by_,
      (rry rH (by decide) (by decide)).trans rh2,
      fun i hi1 hi2 hi3 => (rry i hi1 hi2).trans ((rr2 i hi1 hi3).trans (rr1 i hi1 hi2)),
      hal_h, by omega, by omega, by omega, by simp [h, mby],
      fun _ hi => by omega, fun _ _ hi => by omega, fun h' hlt' hne => ?_,
      fun _ hi => by omega, fun a ha _ => hframe a ha⟩⟩
    have hlt_old : h'.val < x.mem (base + sBump) := by
      have : h'.val ≠ x.mem (base + sBump) := fun heq => hne (Fin.ext heq)
      omega
    rw [hft_y]
    refine ⟨fun h0' => ?_, fun ⟨_, hi, _⟩ => by omega⟩
    obtain ⟨_, hi, _⟩ := (hp.free_iff h' hlt_old).mp h0'
    omega
  · have hnc : ¬(Cond.eq rVal rZero).Holds x1 := by
      rw [Cond.holds_eq, rv1, h0_1]
      omega
    set topIdx := x.mem (base + sFreeTop) - 1
    have htop_lt : topIdx < x.mem (base + sFreeTop) := by omega
    have hh_lt_bump := hp.freeStack_lt topIdx htop_lt
    let h : Fin P.maxEdges := ⟨x.mem (aFreeStack P base + topIdx), hh_lt_bump.trans_le hp.bump_le⟩
    have hal_h : x.mem (aAlive P base + h.val) = 0 :=
      (hp.free_iff h hh_lt_bump).mpr ⟨topIdx, htop_lt, rfl⟩
    have htop_lt_me : topIdx < P.maxEdges :=
      lt_of_lt_of_le htop_lt (hp.freeTop_le.trans hp.bump_le)
    obtain ⟨_, x3, e2, e3, hrest3⟩ := exec_subOne_storeHdr_step (w := w)
      (base := base) (slot := sFreeTop) (v := x.mem (base + sFreeTop)) (dst := rVal) (src := rVal)
      (by decide) (by decide) b1 rv1 h1_1
      (hfit_sp.of_le (htop_lt_me.le.trans (by edcs_addr)))
      (hfit_sp.of_le (by edcs_addr))
    obtain ⟨b3, hrv3, rr3, mft3, fm3⟩ := hrest3
    have hfs_ptr : x3.mem (base + pFreeStack) = aFreeStack P base :=
      (fm3 _ (by edcs_addr)).trans (m1.symm ▸ hhdr.hPtr pFreeStack (by decide) (by decide))
    obtain ⟨y, e4, my, hrest4⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := pFreeStack) (idxVal := topIdx) (dst := rH) (idx := rVal)
      (by decide) (by decide) b3 hrv3 (hfit_sp.of_le (by edcs_addr))
      (hfs_ptr.symm ▸ hfit_sp.of_le (by edcs_addr))
    obtain ⟨by_, rhy, rry⟩ := hrest4
    have hframe a (ha : a ≠ base + sFreeTop) : y.mem a = x.mem a :=
      (congrFun my a).trans ((fm3 a ha).trans (congrFun m1 a))
    have hfs_eq i (_ : i < P.maxEdges) := hframe (aFreeStack P base + i) (by edcs_addr)
    have hft_y : y.mem (base + sFreeTop) = topIdx := (congrFun my _).trans mft3
    have hbm_y : y.mem (base + sBump) = x.mem (base + sBump) := hframe _ (by edcs_addr)
    refine ⟨y, h, ⟨(e1.seq ((e2.seq (e3.seq e4)).branch_neg hnc)).mono (by omega), by_,
      by rw [rhy, hfs_ptr, fm3 _ (by edcs_addr), m1],
      fun i hi1 hi2 hi3 => (rry i hi1 hi3).trans ((rr3 i hi1 hi2).trans (rr1 i hi1 hi2)),
      hal_h, hbm_y.ge, hbm_y.symm ▸ hp.bump_le,
      hft_y.symm ▸ hbm_y.symm ▸ (Nat.sub_le _ _).trans hp.freeTop_le,
      hbm_y.symm ▸ hh_lt_bump,
      fun i hi => by
        rw [hbm_y, hfs_eq i (by omega)]
        exact hp.freeStack_lt i (by omega),
      fun i j hi hj heq => by
        rw [hfs_eq i (by omega), hfs_eq j (by omega)] at heq
        exact hp.freeStack_nodup i j (by omega) (by omega) heq,
      fun h' hlt' hne => by
        rw [hbm_y] at hlt'
        rw [hp.free_iff h' hlt', hft_y]
        exact ⟨fun ⟨i, hi, heq⟩ => ⟨i,
            Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt hi) fun hEq =>
              hne (Fin.ext (hEq ▸ heq).symm),
            (hfs_eq i (by omega)).trans heq⟩,
          fun ⟨i, hi, heq⟩ => ⟨i, by omega, (hfs_eq i (by omega)).symm.trans heq⟩⟩,
      fun i hi heq => by
        rw [hfs_eq i (by omega)] at heq
        have := hp.freeStack_nodup i topIdx (by omega) htop_lt heq
        omega,
      fun a _ ha => hframe a ha⟩⟩

private theorem edcs_inactive_flag_eq {P : Params} {base aFlag : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges}
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hb : ∀ h' : Fin P.maxEdges, mem (aFlag + h'.val) = 0 ∨ mem (aFlag + h'.val) = 1)
    (ha : ∀ h' : Fin P.maxEdges, mem (aFlag + h'.val) = 1 →
      mem (aAlive P base + h'.val) = 1)
    (hflag_h0 : mem' (aFlag + h.val) = 0)
    (hflag_ne : ∀ h' : Fin P.maxEdges, h' ≠ h → mem' (aFlag + h'.val) = mem (aFlag + h'.val)) :
    ∀ h' : Fin P.maxEdges, mem' (aFlag + h'.val) = mem (aFlag + h'.val) := fun h' =>
  if hne : h' = h then hne ▸ hflag_h0.trans
    ((hb h).resolve_right fun h1 => Nat.zero_ne_one (hal_h0.symm.trans (ha h h1))).symm
  else hflag_ne h' hne

private structure DLInsertEdcsRes (P : Params)
    (w base headPtr prevPtr nextPtr hBase pBase nBase v : ℕ)
    (vReg : Fin 48) (h : Fin P.maxEdges) (xs : List ℕ) (x y : Data 48) : Prop where
  exec : ExecWithin w (dlInsertCode headPtr prevPtr nextPtr vReg) x y 32
  base_eq : y.regs rBase = base
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x.regs i
  chain : DLChain (y.mem (hBase + v)) (fun k => y.mem (pBase + k)) (fun k => y.mem (nBase + k))
    (h.val :: xs)
  hdr : HdrInv P base y.mem
  frame : ∀ a, a ≠ hBase + v → a ≠ pBase + h.val → a ≠ nBase + h.val →
    (∀ y₀ ys, xs = y₀ :: ys → a ≠ pBase + y₀) → y.mem a = x.mem a
  frame_out : ∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) → y.mem a = x.mem a

private theorem exec_dlInsert_edcs {P : Params}
    {w base headPtr prevPtr nextPtr cap hBase pBase nBase v : ℕ}
    {vReg : Fin 48} {h : Fin P.maxEdges} {xs : List ℕ} {x : Data 48}
    (hv_ne : vReg ∉ [rPtr, rVal, rVal2])
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h.val) (hv_lt : v < cap)
    (hhdr : HdrInv P base x.mem) (hw : Fits w (P.wordBound base))
    (hp1_lo : 21 ≤ headPtr) (hp1_hi : headPtr ≤ 57) (hp1_val : ptrSlotVal P base headPtr = hBase)
    (hp2_lo : 21 ≤ prevPtr) (hp2_hi : prevPtr ≤ 57) (hp2_val : ptrSlotVal P base prevPtr = pBase)
    (hp3_lo : 21 ≤ nextPtr) (hp3_hi : nextPtr ≤ 57) (hp3_val : ptrSlotVal P base nextPtr = nBase)
    (hp_lo : base + 64 ≤ pBase) (hpn_le : pBase + P.maxEdges ≤ nBase)
    (hnh_le : nBase + P.maxEdges ≤ hBase) (hh_hi : hBase + cap ≤ base + P.space)
    (hxs_lt : ∀ k ∈ xs, k < P.maxEdges) (hnot : h.val ∉ xs)
    (hdl : DLChain (x.mem (hBase + v)) (fun k => x.mem (pBase + k))
      (fun k => x.mem (nBase + k)) xs) :
    ∃ y, DLInsertEdcsRes P w base headPtr prevPtr nextPtr hBase pBase nBase v vReg h xs x y := by
  have hmem := edcs_dl_addrs_ok hhdr hw hp1_lo hp1_hi hp1_val hp2_lo hp2_hi hp2_val
    hp3_lo hp3_hi hp3_val hp_lo hpn_le hnh_le hh_hi
  obtain ⟨y, e, by_, hrest⟩ := exec_dlInsertCode hv_ne hb h0 h1 hv_reg
    hh_reg hv_lt h.isLt hmem hxs_lt hnot hdl
  obtain ⟨rry, hdl', fm⟩ := hrest
  have hfm_out : ∀ a, a ≠ hBase + v → ¬(pBase ≤ a ∧ a < nBase + P.maxEdges) →
      y.mem a = x.mem a := fun a ha1 ha2 => by
    have := h.isLt
    exact fm a ha1 (by omega) (by omega) fun y₀ ys heq => by
      have := hxs_lt y₀ (heq ▸ List.mem_cons_self)
      omega
  exact ⟨y, ⟨e, by_, rry, hdl', hhdr.of_eq fun a ha =>
    hfm_out a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
      (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> omega), fm, hfm_out⟩⟩

private theorem pool_list_free_handle {P : Params} {base aEnd aHead aPrev aNext w₀ : ℕ}
    {mem mem' : ℕ → ℕ} {h : Fin P.maxEdges}
    (hlist : ∃ xs, DLChain (mem (aHead + w₀)) (fun k => mem (aPrev + k))
        (fun k => mem (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀)
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hhead : mem' (aHead + w₀) = mem (aHead + w₀))
    (hprev : ∀ k < P.maxEdges, mem' (aPrev + k) = mem (aPrev + k))
    (hnext : ∀ k < P.maxEdges, mem' (aNext + k) = mem (aNext + k)) :
    ∃ xs, DLChain (mem' (aHead + w₀)) (fun k => mem' (aPrev + k))
        (fun k => mem' (aNext + k)) xs ∧
      (∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀) ∧
      (∀ k ∈ xs, k < P.maxEdges) ∧ h.val ∉ xs := by
  obtain ⟨xs, hdl, hmem⟩ := hlist
  have hlt : ∀ k ∈ xs, k < P.maxEdges := fun k hk => by
    obtain ⟨h', rfl, _⟩ := (hmem k).mp hk
    exact h'.isLt
  have hnot : h.val ∉ xs := fun hm => by
    obtain ⟨h', heq, hal', _⟩ := (hmem h.val).mp hm
    have : h' = h := Fin.ext heq
    subst this
    omega
  exact ⟨xs, hdl.of_mem_eq hhead (fun k hk => hprev k (hlt k hk)) (fun k hk => hnext k (hlt k hk)),
    hmem, hlt, hnot⟩

private theorem pool_list_cons_preserve {P : Params} {base cap aEnd aHead aPrev aNext : ℕ}
    {mem mem' : ℕ → ℕ} {h : Fin P.maxEdges} {w₀ : Fin cap} {xs₀ : List ℕ}
    (hlist : ∀ w : Fin cap, ∃ xs,
      DLChain (mem (aHead + w.val)) (fun k => mem (aPrev + k)) (fun k => mem (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w.val)
    (hmem₀ : ∀ k, k ∈ xs₀ ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
      mem (aAlive P base + h'.val) = 1 ∧ mem (aEnd + h'.val) = w₀.val)
    (hdl_y : DLChain (mem' (aHead + w₀.val))
      (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) (h.val :: xs₀))
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hy_al : mem' (aAlive P base + h.val) = 1)
    (hy_end : mem' (aEnd + h.val) = w₀.val)
    (hy_al_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aAlive P base + h'.val) = mem (aAlive P base + h'.val))
    (hy_end_ne : ∀ h' : Fin P.maxEdges, h' ≠ h →
      mem' (aEnd + h'.val) = mem (aEnd + h'.val))
    (hhead_ne : ∀ w' : Fin cap, w' ≠ w₀ → mem' (aHead + w'.val) = mem (aHead + w'.val))
    (hprev_ne : ∀ k < P.maxEdges, k ≠ h.val → k ∉ xs₀ →
      mem' (aPrev + k) = mem (aPrev + k))
    (hnext_ne : ∀ k < P.maxEdges, k ≠ h.val →
      mem' (aNext + k) = mem (aNext + k)) :
    ∀ w' : Fin cap, ∃ xs,
      DLChain (mem' (aHead + w'.val)) (fun k => mem' (aPrev + k)) (fun k => mem' (aNext + k)) xs ∧
      ∀ k, k ∈ xs ↔ ∃ h' : Fin P.maxEdges, h'.val = k ∧
        mem' (aAlive P base + h'.val) = 1 ∧ mem' (aEnd + h'.val) = w'.val := by
  intro w'
  rcases eq_or_ne w' w₀ with rfl | hne
  · refine ⟨h.val :: xs₀, hdl_y, fun k => ?_⟩
    rw [List.mem_cons, hmem₀ k]
    refine ⟨fun hm => hm.elim (fun e => ⟨h, e.symm, hy_al, hy_end⟩) fun ⟨h', hk, hal', hw'⟩ =>
        let hne_h : h' ≠ h := fun e => Nat.zero_ne_one (hal_h0.symm.trans (e ▸ hal'))
        ⟨h', hk, (hy_al_ne h' hne_h).trans hal', (hy_end_ne h' hne_h).trans hw'⟩,
      fun ⟨h', hk, hal', hw'⟩ => (eq_or_ne h' h).elim (fun e => Or.inl (hk.symm.trans (e ▸ rfl)))
        fun hne_h => Or.inr ⟨h', hk, (hy_al_ne h' hne_h).symm.trans hal',
          (hy_end_ne h' hne_h).symm.trans hw'⟩⟩
  · obtain ⟨xs, hdl, hmem⟩ := hlist w'
    have hxs_disj k (hk : k ∈ xs) : k < P.maxEdges ∧ k ≠ h.val ∧ k ∉ xs₀ := by
      obtain ⟨h', rfl, hal', hw'⟩ := (hmem k).mp hk
      exact ⟨h'.isLt, fun heq => Nat.zero_ne_one (hal_h0.symm.trans (Fin.ext heq ▸ hal')),
        fun hm => by
          obtain ⟨h'', heq, _, hw''⟩ := (hmem₀ h'.val).mp hm
          exact hne (Fin.ext (hw'.symm.trans (Fin.ext heq ▸ hw'')))⟩
    refine ⟨xs, hdl.of_mem_eq (hhead_ne w' hne)
      (fun k hk => match hxs_disj k hk with | ⟨h1, h2, h3⟩ => hprev_ne k h1 h2 h3)
      (fun k hk => match hxs_disj k hk with | ⟨h1, h2, _⟩ => hnext_ne k h1 h2), fun k => ?_⟩
    rw [hmem k]
    exact ⟨fun ⟨h', hk, hal', hw'⟩ =>
        let hne_h : h' ≠ h := fun e => Nat.zero_ne_one (hal_h0.symm.trans (e ▸ hal'))
        ⟨h', hk, (hy_al_ne h' hne_h).trans hal', (hy_end_ne h' hne_h).trans hw'⟩,
      fun ⟨h', hk, hal', hw'⟩ => (eq_or_ne h' h).elim
        (fun e => absurd (Fin.ext (hy_end.symm.trans (e ▸ hw'))) hne.symm)
        fun hne_h => ⟨h', hk, (hy_al_ne h' hne_h).symm.trans hal',
          (hy_end_ne h' hne_h).symm.trans hw'⟩⟩

private structure AllocAndLinkPost (P : Params) (base : ℕ) (mem mem' : ℕ → ℕ)
    (h : Fin P.maxEdges) (u : Fin P.nL) (v : Fin P.nR) : Prop where
  sub : SubgraphInv P base mem'
  matchInv : MatchInv P base mem'
  handle_none : memHandleEdge P base mem h = none
  handle_upd : memHandleEdge P base mem' =
    Function.update (memHandleEdge P base mem) h (some (u, v))
  graph_upd : memGraph P base mem' = Function.update (memGraph P base mem) (u, v) true
  matching_eq : memMatching P base mem' = memMatching P base mem
  potMaint_eq : memPotMaint P base mem' =
    memPotMaint P base mem + P.kFlip * (P.beta + P.betaScan)
  potEpoch_eq : memPotEpoch P base mem' = memPotEpoch P base mem

private theorem allocAndLinkG_post_invs {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    (hp : PoolInv P base mem) (hsub : SubgraphInv P base mem) (hm : MatchInv P base mem)
    (hal_h0 : mem (aAlive P base + h.val) = 0)
    (hy_u : mem' (aUEnd P base + h.val) = u.val)
    (hy_v : mem' (aVEnd P base + h.val) = v.val)
    (hy_al : mem' (aAlive P base + h.val) = 1)
    (hy_inH : mem' (aInH P base + h.val) = 0)
    (hy_inM : mem' (aInM P base + h.val) = 0)
    (mngy : mem' (base + sNumG) = mem (base + sNumG) + 1)
    (hframe_all : ∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
      a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
      a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
      ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
      a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
      mem' a = mem a) :
    AllocAndLinkPost P base mem mem' h u v := by
  have hreg := edcs_edge_frame_regions (P := P) (base := base) (ft := 0) (h := h) (u := u) (v := v)
    (Nat.zero_lt_of_lt h.isLt)
    (fun a h1 h2 h3 h4 h5 h6 h7 h8 _ h10 h11 h12 =>
      hframe_all a h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h12)
  have hy_inH_eq := edcs_inactive_flag_eq (P := P) (base := base) (aFlag := aInH P base)
    hal_h0 hsub.inH_bool hsub.inH_alive hy_inH hreg.inH_ne
  have hy_inM_eq := edcs_inactive_flag_eq (P := P) (base := base) (aFlag := aInM P base)
    hal_h0 hm.inM_bool hm.inM_alive hy_inM hreg.inM_ne
  have hinH_h0 : mem (aInH P base + h.val) = 0 := (hy_inH_eq h).symm.trans hy_inH
  have hinM_h0 : mem (aInM P base + h.val) = 0 := (hy_inM_eq h).symm.trans hy_inM
  have hpres := edcs_edge_op_sub_match_pot hp hsub hm hinH_h0 hinM_h0 hreg.scalars
    hy_inH_eq hy_inM_eq hreg.alive_ne hreg.uEnd_ne hreg.vEnd_ne
    hreg.posH hreg.posM hreg.left hreg.right
  have hhe_none : memHandleEdge P base mem h = none := by simp [memHandleEdge, hal_h0]
  have hhe_upd : memHandleEdge P base mem' =
      Function.update (memHandleEdge P base mem) h (some (u, v)) :=
    funext fun h' => by
      rcases eq_or_ne h' h with rfl | hne
      · simp only [Function.update_self]
        exact (memHandleEdge_eq_some_iff h' u v).mpr ⟨hy_al, hy_u, hy_v⟩
      · simp only [Function.update_of_ne hne, memHandleEdge, hreg.alive_ne h' hne,
          hreg.uEnd_ne h' hne, hreg.vEnd_ne h' hne]
  have hgr_upd : memGraph P base mem' = Function.update (memGraph P base mem) (u, v) true :=
    memGraph_update_of_memHandleEdge_update hhe_upd (fun _ heq => (Option.some.inj heq).symm)
      (fun _ heq => nomatch hhe_none.symm.trans heq)
      ⟨fun _ => rfl, fun _ => ⟨h, hhe_upd ▸ Function.update_self h _ _⟩⟩
  have hnh_le_ng : mem (base + sNumH) ≤ mem (base + sNumG) := by
    rw [hsub.numH_eq, hp.numG_eq]
    exact Finset.card_le_card fun h' hh' =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.inH_alive h' (Finset.mem_filter.mp hh').2⟩
  have hpotM : memPotMaint P base mem' =
      memPotMaint P base mem + P.kFlip * (P.beta + P.betaScan) := by
    have hdiff := edcs_edge_op_potMaint_eq hreg.scalars hpres
    rw [mngy, show mem (base + sNumG) + 1 - mem (base + sNumH) =
        (mem (base + sNumG) - mem (base + sNumH)) + 1 by omega] at hdiff
    have hr : P.kFlip * (P.beta + P.betaScan) * ((mem (base + sNumG) - mem (base + sNumH)) + 1) =
        P.kFlip * (P.beta + P.betaScan) * (mem (base + sNumG) - mem (base + sNumH)) +
          P.kFlip * (P.beta + P.betaScan) := by ring
    omega
  exact ⟨hpres.sub, hpres.matchInv, hhe_none, hhe_upd, hgr_upd, hpres.matching_eq, hpotM,
    hpres.potEpoch_eq⟩

private structure StoreEdgeArrRes (P : Params) (w base ptrSlot aBase val : ℕ)
    (h : Fin P.maxEdges) (src : Fin 48) (x0 x y : Data 48) : Prop where
  exec : ExecWithin w (storeArr ptrSlot rH src) x y 5
  base_eq : y.regs rBase = base
  regs : ∀ i : Fin 48, i ≠ rPtr → y.regs i = x0.regs i
  hdr : HdrInv P base y.mem
  wrote : y.mem (aBase + h.val) = val
  frame : ∀ a, a ≠ aBase + h.val → y.mem a = x.mem a

private theorem storeEdgeArr_res {P : Params} {w base ptrSlot aBase val : ℕ}
    {h : Fin P.maxEdges} {src : Fin 48} {x0 x : Data 48}
    (hrr0 : ∀ i : Fin 48, i ≠ rPtr → x.regs i = x0.regs i)
    (b0 : x0.regs rBase = base) (hh0 : x0.regs rH = h.val) (hv0 : x0.regs src = val)
    (hhdr : HdrInv P base x.mem) (hw : Fits w (P.wordBound base))
    (hptr_lo : 21 ≤ ptrSlot := by decide) (hptr_hi : ptrSlot < 35 := by decide)
    (hv_ptr : ptrSlotVal P base ptrSlot = aBase := by rfl) (hsrc : src ≠ rPtr := by decide) :
    ∃ y, StoreEdgeArrRes P w base ptrSlot aBase val h src x0 x y := by
  obtain ⟨y, e, by_, hrest⟩ := exec_storeEdgeArr_step hptr_lo hptr_hi hv_ptr hsrc
    ((hrr0 rBase (by decide)).trans b0) ((hrr0 rH (by decide)).trans hh0)
    ((hrr0 src hsrc).trans hv0) hhdr hw
  obtain ⟨rry, hhdr', my, fmy⟩ := hrest
  exact ⟨y, ⟨e, by_, fun i hi => (rry i hi).trans (hrr0 i hi), hhdr', my, fmy⟩⟩

private structure LinkGRes (P : Params) (w base : ℕ) (x1 y : Data 48)
    (h : Fin P.maxEdges) (u : Fin P.nL) (v : Fin P.nR) (xsL xsR : List ℕ) : Prop where
  exec : ExecWithin w linkGCode x1 y 105
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x1.regs i
  uEnd : y.mem (aUEnd P base + h.val) = u.val
  vEnd : y.mem (aVEnd P base + h.val) = v.val
  alive : y.mem (aAlive P base + h.val) = 1
  inH : y.mem (aInH P base + h.val) = 0
  inM : y.mem (aInM P base + h.val) = 0
  numG : y.mem (base + sNumG) = x1.mem (base + sNumG) + 1
  chainL : DLChain (y.mem (aHeadL P base + u.val))
    (fun k => y.mem (aPrevL P base + k)) (fun k => y.mem (aNextL P base + k)) (h.val :: xsL)
  chainR : DLChain (y.mem (aHeadR P base + v.val))
    (fun k => y.mem (aPrevR P base + k)) (fun k => y.mem (aNextR P base + k)) (h.val :: xsR)
  frame : ∀ a, a ≠ base + sNumG → a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
    a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
    a ≠ aHeadL P base + u.val → a ≠ aPrevL P base + h.val → a ≠ aNextL P base + h.val →
    (∀ y₀ ys, xsL = y₀ :: ys → a ≠ aPrevL P base + y₀) →
    a ≠ aHeadR P base + v.val → a ≠ aPrevR P base + h.val → a ≠ aNextR P base + h.val →
    (∀ y₀ ys, xsR = y₀ :: ys → a ≠ aPrevR P base + y₀) →
    y.mem a = x1.mem a

private theorem exec_linkG_raw {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x1 : Data 48} {h : Fin P.maxEdges} {u : Fin P.nL} {v : Fin P.nR}
    {xsL xsR : List ℕ}
    (b1 : x1.regs rBase = base) (h0_1 : x1.regs rZero = 0) (h1_1 : x1.regs rOne = 1)
    (rh1 : x1.regs rH = h.val) (hu1 : x1.regs rU = u.val) (hv1 : x1.regs rV = v.val)
    (hhdr1 : HdrInv P base x1.mem)
    (hxsL_lt : ∀ k ∈ xsL, k < P.maxEdges) (hnotL : h.val ∉ xsL)
    (hdlL1 : DLChain (x1.mem (aHeadL P base + u.val))
      (fun k => x1.mem (aPrevL P base + k)) (fun k => x1.mem (aNextL P base + k)) xsL)
    (hxsR_lt : ∀ k ∈ xsR, k < P.maxEdges) (hnotR : h.val ∉ xsR)
    (hdlR1 : DLChain (x1.mem (aHeadR P base + v.val))
      (fun k => x1.mem (aPrevR P base + k)) (fun k => x1.mem (aNextR P base + k)) xsR)
    (hng_lt : x1.mem (base + sNumG) < P.maxEdges) :
    ∃ y : Data 48, LinkGRes P w base x1 y h u v xsL xsR := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  -- Phase 1: Write edge-record fields `(uEnd, vEnd, alive, inH, inM)` at handle `h`.
  obtain ⟨x2, s2⟩ := storeEdgeArr_res (ptrSlot := pUEnd) (aBase := aUEnd P base)
    (fun _ _ => rfl) b1 rh1 hu1 hhdr1 hw
  obtain ⟨x3, s3⟩ := storeEdgeArr_res (ptrSlot := pVEnd) (aBase := aVEnd P base)
    s2.regs b1 rh1 hv1 s2.hdr hw
  obtain ⟨x4, s4⟩ := storeEdgeArr_res (ptrSlot := pAlive) (aBase := aAlive P base)
    s3.regs b1 rh1 h1_1 s3.hdr hw
  obtain ⟨x5, s5⟩ := storeEdgeArr_res (ptrSlot := pInH) (aBase := aInH P base)
    s4.regs b1 rh1 h0_1 s4.hdr hw
  obtain ⟨x6, s6⟩ := storeEdgeArr_res (ptrSlot := pInM) (aBase := aInM P base)
    s5.regs b1 rh1 h0_1 s5.hdr hw
  have hf a (h1 : a ≠ aUEnd P base + h.val) (h2 : a ≠ aVEnd P base + h.val)
      (h3 : a ≠ aAlive P base + h.val) (h4 : a ≠ aInH P base + h.val)
      (h5 : a ≠ aInM P base + h.val) : x6.mem a = x1.mem a :=
    (s6.frame a h5).trans ((s5.frame a h4).trans ((s4.frame a h3).trans
      ((s3.frame a h2).trans (s2.frame a h1))))
  have hfm6_out (a : ℕ) (ha : a < aUEnd P base ∨ aPrevL P base ≤ a ∧ a < aInM P base ∨
      aPosM P base ≤ a) : x6.mem a = x1.mem a := by
    dsimp only [aUEnd, aVEnd, aAlive, aInH, aPrevL, aInM, aPosM] at ha hf
    rcases ha with h | h | h <;> exact hf a (by omega) (by omega) (by omega) (by omega) (by omega)
  have hdl_in {aB lo hi : ℕ} {ls : List ℕ} (hlt : ∀ k ∈ ls, k < P.maxEdges)
      (k : ℕ) (hk : k ∈ ls) (h1 : lo ≤ aB := by edcs_addr)
      (h2 : aB + P.maxEdges ≤ hi := by edcs_addr) : lo ≤ aB + k ∧ aB + k < hi := by
    have := hlt k hk
    omega
  have hdlL6 := hdlL1.of_mem_eq (hfm6_out _ (Or.inr (Or.inr (by edcs_addr))))
    (fun k hk => hfm6_out _ (Or.inr (Or.inl (hdl_in hxsL_lt (aB := aPrevL P base) k hk))))
    (fun k hk => hfm6_out _ (Or.inr (Or.inl (hdl_in hxsL_lt (aB := aNextL P base) k hk))))
  obtain ⟨x7, s7⟩ := exec_dlInsert_edcs (P := P)
    (headPtr := pHeadL) (prevPtr := pPrevL) (nextPtr := pNextL) (cap := P.nL)
    (hBase := aHeadL P base) (pBase := aPrevL P base) (nBase := aNextL P base) (vReg := rU)
    (by decide) s6.base_eq ((s6.regs rZero (by decide)).trans h0_1)
    ((s6.regs rOne (by decide)).trans h1_1) ((s6.regs rU (by decide)).trans hu1)
    ((s6.regs rH (by decide)).trans rh1) u.isLt s6.hdr hw
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) hxsL_lt hnotL hdlL6
  have hrr7 (r : Fin 48) (h1 : r ≠ rPtr := by decide) (h2 : r ≠ rVal := by decide)
      (h3 : r ≠ rVal2 := by decide) : x7.regs r = x1.regs r :=
    (s7.regs r h1 h2 h3).trans (s6.regs r h1)
  have hfm7_R (a : ℕ) (ha : aPrevR P base ≤ a ∧ a < aPosHL P base) : x7.mem a = x1.mem a := by
    dsimp only [aPrevR, aPosHL] at ha
    exact (s7.frame_out a (by edcs_addr) (by edcs_addr)).trans
      (hfm6_out a (Or.inr (Or.inl (by edcs_addr))))
  have hdlR7 := hdlR1.of_mem_eq
    ((s7.frame_out _ (by edcs_addr) (by edcs_addr)).trans
      (hfm6_out _ (Or.inr (Or.inr (by edcs_addr)))))
    (fun k hk => hfm7_R _ (hdl_in hxsR_lt (aB := aPrevR P base) k hk))
    (fun k hk => hfm7_R _ (hdl_in hxsR_lt (aB := aNextR P base) k hk))
  obtain ⟨x8, s8⟩ := exec_dlInsert_edcs (P := P)
    (headPtr := pHeadR) (prevPtr := pPrevR) (nextPtr := pNextR) (cap := P.nR)
    (hBase := aHeadR P base) (pBase := aPrevR P base) (nBase := aNextR P base) (vReg := rV)
    (by decide) s7.base_eq ((hrr7 rZero).trans h0_1) ((hrr7 rOne).trans h1_1)
    ((hrr7 rV).trans hv1) ((hrr7 rH).trans rh1) v.isLt s7.hdr hw
    (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide) rfl
    (by edcs_addr) (by edcs_addr) (by edcs_addr) (by edcs_addr) hxsR_lt hnotR hdlR7
  have hng_x8 : x8.mem (base + sNumG) = x1.mem (base + sNumG) :=
    (s8.frame_out _ (by edcs_addr) (by edcs_addr)).trans
      ((s7.frame_out _ (by edcs_addr) (by edcs_addr)).trans (hfm6_out _ (Or.inl (by edcs_addr))))
  have h1_8 : x8.regs rOne = 1 :=
    (s8.regs rOne (by decide) (by decide) (by decide)).trans ((hrr7 rOne).trans h1_1)
  have hng_fit : Fits w (x1.mem (base + sNumG) + 1) :=
    hfit_sp.of_le ((Nat.succ_le_of_lt hng_lt).trans (by edcs_addr))
  obtain ⟨y, e9, _, _, hrest9⟩ := exec_load_modify_storeHdr_step (w := w) (base := base)
    (slot := sNumG) (v := x1.mem (base + sNumG)) (v' := x1.mem (base + sNumG) + 1)
    (c := ram[ rVal ← rVal + rOne ]) (dst := rVal) (by decide) (by decide) s8.base_eq hng_x8
    (hfit_sp.of_le (by edcs_addr)) fun _ hv rr =>
      exec_addOne_step hv ((rr rOne (by decide) (by decide)).trans h1_8) hng_fit
  obtain ⟨rry, mngy, fmy⟩ := hrest9
  have htail_edge (a : ℕ) (ha : (aUEnd P base ≤ a ∧ a < aPrevL P base) ∨
      (aInM P base ≤ a ∧ a < aPosM P base)) : y.mem a = x6.mem a := by
    have hf8 := s8.frame_out
    have hf7 := s7.frame_out
    dsimp only [sNumG, aUEnd, aPrevL, aNextL, aPrevR, aNextR, aInM, aPosM, aHeadL, aHeadR,
      aRightBase, aLeftBase] at ha fmy hf8 hf7
    rcases ha with ha | ha <;>
      exact (fmy a (by omega)).trans ((hf8 a (by omega) (by omega)).trans
        (hf7 a (by omega) (by omega)))
  have hdlL_out (a : ℕ) (ha : aPrevL P base ≤ a ∧ a < aPrevR P base) : y.mem a = x7.mem a := by
    dsimp only [aPrevL, aPrevR] at ha
    exact (fmy a (by edcs_addr)).trans (s8.frame_out a (by edcs_addr) (by edcs_addr))
  have hdlL_mem k (hk : k ∈ h.val :: xsL) : k < P.maxEdges :=
    (List.mem_cons.mp hk).elim (· ▸ hh_lt) (hxsL_lt _)
  have hdlL_y := s7.chain.of_mem_eq
    ((fmy _ (by edcs_addr)).trans (s8.frame_out _ (by edcs_addr) (by edcs_addr)))
    (fun k hk => hdlL_out _ (hdl_in hdlL_mem (aB := aPrevL P base) k hk))
    (fun k hk => hdlL_out _ (hdl_in hdlL_mem (aB := aNextL P base) k hk))
  have hdlR_y := s8.chain.of_mem_eq (fmy _ (by edcs_addr))
    (fun _ _ => fmy _ (by edcs_addr)) (fun _ _ => fmy _ (by edcs_addr))
  exact ⟨y, ⟨(s2.exec.seq (s3.exec.seq (s4.exec.seq (s5.exec.seq (s6.exec.seq
      (s7.exec.seq (s8.exec.seq e9))))))).mono (by omega),
    fun i hi1 hi2 hi3 => (rry i hi1 hi2).trans ((s8.regs i hi1 hi2 hi3).trans (hrr7 i hi1 hi2 hi3)),
    (htail_edge _ (Or.inl (by edcs_addr))).trans ((s6.frame _ (by edcs_addr)).trans
      ((s5.frame _ (by edcs_addr)).trans ((s4.frame _ (by edcs_addr)).trans
        ((s3.frame _ (by edcs_addr)).trans s2.wrote)))),
    (htail_edge _ (Or.inl (by edcs_addr))).trans ((s6.frame _ (by edcs_addr)).trans
      ((s5.frame _ (by edcs_addr)).trans ((s4.frame _ (by edcs_addr)).trans s3.wrote))),
    (htail_edge _ (Or.inl (by edcs_addr))).trans ((s6.frame _ (by edcs_addr)).trans
      ((s5.frame _ (by edcs_addr)).trans s4.wrote)),
    (htail_edge _ (Or.inl (by edcs_addr))).trans ((s6.frame _ (by edcs_addr)).trans s5.wrote),
    (htail_edge _ (Or.inr (by edcs_addr))).trans s6.wrote,
    mngy, hdlL_y, hdlR_y,
    fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =>
      (fmy a h1).trans ((s8.frame a h11 h12 h13 h14).trans ((s7.frame a h7 h8 h9 h10).trans
        (hf a h2 h3 h4 h5 h6)))⟩⟩

/-- Execution certificate for `allocAndLinkGCode`: allocates a free handle `h` and links non-present
edge `(u, v)` into `G` in `≤ 125` `Basis.standard` steps while preserving `HdrInv`, `PoolInv`,
`SubgraphInv`, and `MatchInv`. -/
theorem exec_allocAndLinkGCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} {u : Fin P.nL} {v : Fin P.nR}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hu : x.regs rU = u.val) (hv : x.regs rV = v.val)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem)
    (hsub : SubgraphInv P base x.mem) (hm : MatchInv P base x.mem)
    (hnotG : memGraph P base x.mem (u, v) = false)
    (hfree : ∃ h₀ : Fin P.maxEdges, x.mem (aAlive P base + h₀.val) = 0) :
    ∃ (y : Data 48) (h : Fin P.maxEdges), ExecWithin w allocAndLinkGCode x y 125 ∧
      y.regs rBase = base ∧ y.regs rH = h.val ∧ y.regs rU = u.val ∧ y.regs rV = v.val ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      memHandleEdge P base x.mem h = none ∧
      HdrInv P base y.mem ∧ PoolInv P base y.mem ∧ SubgraphInv P base y.mem ∧
      MatchInv P base y.mem ∧
      memHandleEdge P base y.mem = Function.update (memHandleEdge P base x.mem) h (some (u, v)) ∧
      memGraph P base y.mem = Function.update (memGraph P base x.mem) (u, v) true ∧
      memMatching P base y.mem = memMatching P base x.mem ∧
      y.mem (aInH P base + h.val) = 0 ∧
      y.mem (base + sNumG) = x.mem (base + sNumG) + 1 ∧
      memPotMaint P base y.mem = memPotMaint P base x.mem + P.kFlip * (P.beta + P.betaScan) ∧
      memPotEpoch P base y.mem = memPotEpoch P base x.mem ∧
      (∀ a, a ≠ base + sBump → a ≠ base + sFreeTop → a ≠ base + sNumG →
        a ≠ aUEnd P base + h.val → a ≠ aVEnd P base + h.val →
        a ≠ aAlive P base + h.val → a ≠ aInH P base + h.val → a ≠ aInM P base + h.val →
        ¬(aPrevL P base ≤ a ∧ a < aPosHL P base) →
        a ≠ aHeadL P base + u.val → a ≠ aHeadR P base + v.val →
        y.mem a = x.mem a) := by
  -- Phase 1: Allocate handle `h` from `freeStack` or `bump`.
  obtain ⟨x1, h, halloc⟩ := exec_allocHandleCode hw hb h0 h1 hhdr hp hfree
  have hu1 : x1.regs rU = u.val := (halloc.regs rU (by decide) (by decide) (by decide)).trans hu
  have hv1 : x1.regs rV = v.val := (halloc.regs rV (by decide) (by decide) (by decide)).trans hv
  have h0_1 : x1.regs rZero = 0 := (halloc.regs rZero (by decide) (by decide) (by decide)).trans h0
  have h1_1 : x1.regs rOne = 1 := (halloc.regs rOne (by decide) (by decide) (by decide)).trans h1
  have hhdr1 : HdrInv P base x1.mem := hhdr.of_eq fun a ha =>
    halloc.frame a (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> edcs_addr)
      (by rcases ha with ⟨_, _⟩ | ⟨_, _⟩ <;> edcs_addr)
  have hh_lt : h.val < P.maxEdges := h.isLt
  have hu_lt := u.isLt
  have hv_lt := v.isLt
  have hbm_le := halloc.bump_le
  have hft_le := halloc.freeTop_le
  obtain ⟨xsL, hdlL1, hmemL, hxsL_lt, hnotL⟩ := pool_list_free_handle (hp.listL u) halloc.alive_h0
    (halloc.frame _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => halloc.frame _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => halloc.frame _ (by edcs_addr) (by edcs_addr))
  obtain ⟨xsR, hdlR1, hmemR, hxsR_lt, hnotR⟩ := pool_list_free_handle (hp.listR v) halloc.alive_h0
    (halloc.frame _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => halloc.frame _ (by edcs_addr) (by edcs_addr))
    (fun _ _ => halloc.frame _ (by edcs_addr) (by edcs_addr))
  have hng1 : x1.mem (base + sNumG) = x.mem (base + sNumG) :=
    halloc.frame _ (by edcs_addr) (by edcs_addr)
  have hng_lt : x1.mem (base + sNumG) < P.maxEdges := by
    rw [hng1, hp.numG_eq]
    exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq => by
        have hm : h ∈ Finset.univ.filter fun h' : Fin P.maxEdges =>
            x.mem (aAlive P base + h'.val) = 1 := by
          rw [heq]
          exact Finset.mem_univ h
        exact Nat.zero_ne_one (halloc.alive_h0.symm.trans (Finset.mem_filter.mp hm).2)⟩)).trans_eq
      (by simp)
  obtain ⟨y, sl⟩ := exec_linkG_raw hw halloc.base_eq h0_1 h1_1 halloc.h_eq hu1 hv1 hhdr1
    hxsL_lt hnotL hdlL1 hxsR_lt hnotR hdlR1 hng_lt
  have mngy : y.mem (base + sNumG) = x.mem (base + sNumG) + 1 := sl.numG.trans (by rw [hng1])
  have hnot_hd {arr : ℕ} {ls : List ℕ} (hlt : ∀ k ∈ ls, k < P.maxEdges) {a : ℕ}
      (hout : a < arr ∨ arr + P.maxEdges ≤ a) y₀ ys (heq : ls = y₀ :: ys) : a ≠ arr + y₀ := by
    have := hlt y₀ (heq ▸ List.mem_cons_self)
    omega
  have hup_a a (h1 : a ≠ base + sNumG) (h2 : a ≠ aUEnd P base + h.val)
      (h3 : a ≠ aVEnd P base + h.val) (h4 : a ≠ aAlive P base + h.val)
      (h5 : a ≠ aInH P base + h.val) (h6 : a ≠ aInM P base + h.val)
      (h7 : ¬(aPrevL P base ≤ a ∧ a < aPosHL P base)) (h8 : a ≠ aHeadL P base + u.val)
      (h9 : a ≠ aHeadR P base + v.val) : y.mem a = x1.mem a := by
    have hf := sl.frame
    dsimp only [aPrevL, aNextL, aPrevR, aNextR, aPosHL] at h7 hf
    exact hf a h1 h2 h3 h4 h5 h6 h8 (by omega) (by omega)
      (hnot_hd hxsL_lt (by omega)) h9 (by omega) (by omega) (hnot_hd hxsR_lt (by omega))
  have hframe_all a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 : y.mem a = x.mem a :=
    (hup_a a h3 h4 h5 h6 h7 h8 h9 h10 h11).trans (halloc.frame a h1 h2)
  have hreg := edcs_edge_frame_regions (P := P) (base := base) (ft := 0) (h := h) (u := u) (v := v)
    (Nat.zero_lt_of_lt h.isLt)
    (fun a h1 h2 h3 h4 h5 h6 h7 h8 _ h10 h11 h12 =>
      hframe_all a h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h12)
  have hup_out (a : ℕ) (ha : (base + 8 ≤ a ∧ a < base + 10) ∨
      (aFreeStack P base ≤ a ∧ a < aHeadL P base)) : y.mem a = x1.mem a := by
    dsimp only [sNumG, aUEnd, aVEnd, aAlive, aInH, aInM, aPrevL, aPosHL, aFreeStack, aHeadL, aHeadR,
      aRightBase, aLeftBase] at ha hup_a
    rcases ha with ha | ha <;>
      exact hup_a a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
  have hbm_y : y.mem (base + sBump) = x1.mem (base + sBump) := hup_out _ (Or.inl (by edcs_addr))
  have hft_y := hup_out (base + sFreeTop) (Or.inl (by edcs_addr))
  have hfs_y i (hi : i < P.maxEdges) := hup_out (aFreeStack P base + i) (Or.inr (by edcs_addr))
  have hf_dl {a : ℕ} (ha : aPrevL P base ≤ a ∧ a < aPosHL P base)
      (h1 : a ≠ aPrevL P base + h.val) (h2 : a ≠ aNextL P base + h.val)
      (h3 : ∀ y₀ ys, xsL = y₀ :: ys → a ≠ aPrevL P base + y₀)
      (h4 : a ≠ aPrevR P base + h.val) (h5 : a ≠ aNextR P base + h.val)
      (h6 : ∀ y₀ ys, xsR = y₀ :: ys → a ≠ aPrevR P base + y₀) : y.mem a = x.mem a := by
    have hf1 := sl.frame
    have hf2 := halloc.frame
    dsimp only [sBump, sFreeTop, sNumG, aUEnd, aVEnd, aAlive, aInH, aInM, aPrevL, aPosHL,
      aHeadL, aHeadR, aRightBase, aLeftBase] at ha hf1 hf2
    exact (hf1 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      h1 h2 h3 (by omega) h4 h5 h6).trans (hf2 a (by omega) (by omega))
  have hhead_ne (a : ℕ) (ha : aHeadL P base ≤ a ∧ a < aDegHL P base ∨
      aHeadR P base ≤ a ∧ a < aDegHR P base)
      (hL : a ≠ aHeadL P base + u.val) (hR : a ≠ aHeadR P base + v.val) : y.mem a = x.mem a := by
    dsimp only [sBump, sFreeTop, sNumG, aUEnd, aVEnd, aAlive, aInH, aInM, aPrevL, aPosHL,
      aHeadL, aDegHL, aHeadR, aDegHR, aRightBase, aLeftBase] at ha hframe_all
    rcases ha with ha | ha <;>
      exact hframe_all a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hL hR
  have hpool_y : PoolInv P base y.mem := by
    refine ⟨hbm_y.symm ▸ hbm_le, hbm_y.symm ▸ hft_y.symm ▸ hft_le,
      fun i hi => hbm_y.symm ▸ (hfs_y i (by omega)).symm ▸ halloc.freeStack_lt i (hft_y ▸ hi),
      fun i j hi hj heq => halloc.freeStack_nodup i j (hft_y ▸ hi) (hft_y ▸ hj)
        ((hfs_y i (by omega)).symm.trans (heq.trans (hfs_y j (by omega)))),
      fun h' => (eq_or_ne h' h).elim (fun e => Or.inr (e ▸ sl.alive))
        (fun hne => (hreg.alive_ne h' hne).symm ▸ hp.alive_bool h'),
      fun h' ha' => hbm_y.symm ▸ (eq_or_ne h' h).elim (· ▸ halloc.h_lt_bump) fun hne =>
        lt_of_lt_of_le (hp.alive_lt_bump h' (hreg.alive_ne h' hne ▸ ha')) halloc.bump_mono,
      fun h' hlt' => by
        rw [hbm_y] at hlt'
        rcases eq_or_ne h' h with rfl | hne
        · exact ⟨fun hc => absurd (sl.alive.symm.trans hc) (by decide), fun ⟨i, hi, heq⟩ =>
            absurd ((hfs_y i (by omega)).symm.trans heq) (halloc.freeStack_ne_h i (hft_y ▸ hi))⟩
        · rw [hreg.alive_ne h' hne, halloc.free_iff_ne h' hlt' hne, hft_y]
          exact ⟨fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs_y i (by omega)).trans heq⟩,
            fun ⟨i, hi, heq⟩ => ⟨i, hi, (hfs_y i (by omega)).symm.trans heq⟩⟩,
      fun h' ha' => (eq_or_ne h' h).elim (fun e => ⟨e ▸ sl.uEnd.symm ▸ u.isLt,
          e ▸ sl.vEnd.symm ▸ v.isLt⟩)
        fun hne => (hreg.uEnd_ne h' hne).symm ▸ (hreg.vEnd_ne h' hne).symm ▸
          hp.ends_lt h' (hreg.alive_ne h' hne ▸ ha'),
      fun h₁ h₂ ha₁ ha₂ hu12 hv12 => ?_, ?_,
      pool_list_cons_preserve hp.listL hmemL sl.chainL halloc.alive_h0 sl.alive sl.uEnd
        hreg.alive_ne hreg.uEnd_ne
        (fun u' hne => hhead_ne (aHeadL P base + u'.val) (Or.inl ⟨by omega, by
            have := u'.isLt
            edcs_addr⟩)
          (fun heq => hne (Fin.ext (Nat.add_left_cancel heq))) (by
            have := u'.isLt
            edcs_addr))
        (fun k hk hk_h hk_xs => hf_dl (by edcs_addr) (by omega) (by edcs_addr)
          (fun y₀ _ heq heq' => hk_xs (heq ▸ (Nat.add_left_cancel heq') ▸ List.mem_cons_self))
          (by edcs_addr) (by edcs_addr) (hnot_hd hxsR_lt (by edcs_addr)))
        (fun k hk hk_h => hf_dl (by edcs_addr) (by edcs_addr) (by omega)
          (hnot_hd hxsL_lt (by edcs_addr)) (by edcs_addr) (by edcs_addr)
          (hnot_hd hxsR_lt (by edcs_addr))),
      pool_list_cons_preserve hp.listR hmemR sl.chainR halloc.alive_h0 sl.alive sl.vEnd
        hreg.alive_ne hreg.vEnd_ne
        (fun v' hne => hhead_ne (aHeadR P base + v'.val) (Or.inr ⟨by omega, by
            have := v'.isLt
            edcs_addr⟩)
          (by
            have := v'.isLt
            edcs_addr)
          (fun heq => hne (Fin.ext (Nat.add_left_cancel heq))))
        (fun k hk hk_h hk_xs => hf_dl (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (hnot_hd hxsL_lt (by edcs_addr)) (by omega) (by edcs_addr)
          (fun y₀ _ heq heq' => hk_xs (heq ▸ (Nat.add_left_cancel heq') ▸ List.mem_cons_self)))
        (fun k hk hk_h => hf_dl (by edcs_addr) (by edcs_addr) (by edcs_addr)
          (hnot_hd hxsL_lt (by edcs_addr)) (by edcs_addr) (by omega)
          (hnot_hd hxsR_lt (by edcs_addr)))⟩
    · have hdup (h' : Fin P.maxEdges) (hne : h' ≠ h) (ha' : y.mem (aAlive P base + h'.val) = 1)
          (hu' : y.mem (aUEnd P base + h'.val) = u.val)
          (hv' : y.mem (aVEnd P base + h'.val) = v.val) : False :=
        Bool.false_ne_true (hnotG.symm.trans ((memGraph_eq_true_iff u v).mpr
          ⟨h', hreg.alive_ne h' hne ▸ ha', hreg.uEnd_ne h' hne ▸ hu', hreg.vEnd_ne h' hne ▸ hv'⟩))
      rcases eq_or_ne h₁ h with rfl | hn1
      · exact (eq_or_ne h₂ h₁).elim Eq.symm fun hn2 =>
          (hdup h₂ hn2 ha₂ (hu12.symm.trans sl.uEnd) (hv12.symm.trans sl.vEnd)).elim
      · rcases eq_or_ne h₂ h with rfl | hn2
        · exact (hdup h₁ hn1 ha₁ (hu12.trans sl.uEnd) (hv12.trans sl.vEnd)).elim
        · exact hp.simple h₁ h₂ (hreg.alive_ne h₁ hn1 ▸ ha₁) (hreg.alive_ne h₂ hn2 ▸ ha₂)
            (((hreg.uEnd_ne h₁ hn1).symm.trans hu12).trans (hreg.uEnd_ne h₂ hn2))
            (((hreg.vEnd_ne h₁ hn1).symm.trans hv12).trans (hreg.vEnd_ne h₂ hn2))
    · rw [mngy, hp.numG_eq, show (Finset.univ.filter fun h' : Fin P.maxEdges =>
        y.mem (aAlive P base + h'.val) = 1) = insert h (Finset.univ.filter fun h' =>
          x.mem (aAlive P base + h'.val) = 1) from by
        ext h'
        rcases eq_or_ne h' h with rfl | hne
        · simp [sl.alive]
        · simp [hne, hreg.alive_ne h' hne],
        Finset.card_insert_of_notMem (by simp [halloc.alive_h0])]
  have hpost := allocAndLinkG_post_invs hp hsub hm halloc.alive_h0 sl.uEnd sl.vEnd sl.alive sl.inH
    sl.inM mngy hframe_all
  refine ⟨y, h, (halloc.exec.seq sl.exec).mono (by omega),
    (sl.regs rBase (by decide) (by decide) (by decide)).trans halloc.base_eq,
    (sl.regs rH (by decide) (by decide) (by decide)).trans halloc.h_eq,
    (sl.regs rU (by decide) (by decide) (by decide)).trans hu1,
    (sl.regs rV (by decide) (by decide) (by decide)).trans hv1,
    (sl.regs rZero (by decide) (by decide) (by decide)).trans h0_1,
    (sl.regs rOne (by decide) (by decide) (by decide)).trans h1_1,
    hpost.handle_none, hhdr.of_eq hreg.hdr, hpool_y, hpost.sub, hpost.matchInv, hpost.handle_upd,
    hpost.graph_upd, hpost.matching_eq, sl.inH, mngy, hpost.potMaint_eq, hpost.potEpoch_eq,
    hframe_all⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
