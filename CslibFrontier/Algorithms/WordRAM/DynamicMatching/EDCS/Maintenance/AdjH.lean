/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega

/-!
# One-Side `H`-Adjacency Subroutines for Dynamic EDCS Maintenance

This module defines the generic one-side fixed-stride `H`-adjacency invariant (`AdjSideInv`), the
bundled memory-layout specification (`AdjMemSpec`), the Word-RAM subroutines `adjHAddSideCode`,
`adjHRemSideCode`, and `maybePushScCode`, their execution proofs (`exec_adjHAddSideCode`,
`exec_adjHRemSideCode`, `exec_maybePushScCode`), and the projection/assembly bridges to
`SubgraphInv` (`SubgraphInv.adjSide`, `SubgraphInv.actLeft`, `SubgraphInv.actRight`,
`SubgraphInv.ovLStack`, `SubgraphInv.ovRStack`, `SubgraphInv.scLStack`, `SubgraphInv.scRStack`,
`SubgraphInv.of_parts`).

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.AdjSideInv`: one-side fixed-stride `H`-adjacency
  invariant shared by the left and right sides of `SubgraphInv`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.AdjMemSpec`: header pointers, pairwise region
  disjointness, and word-width fits predicates for one side's `H`-adjacency arrays.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.adjHAddSideCode`: appends an edge handle to one
  side's `H`-adjacency list and updates `posH`, `degH`, `act`, and `scanDeg`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.adjHRemSideCode`: swap-with-last removal of an
  edge handle from one side's `H`-adjacency list, `posH`, `degH`, and `act`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.maybePushScCode`: conditionally queues a vertex
  onto a lazy-scan stack when `scanDeg[v] - degH[v] > gamma`.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.AdjSideInv.of_eq`: pointwise congruence for
  `AdjSideInv`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.SubgraphInv.adjSide`, `edcs_stackInv_of_eq`,
  `SubgraphInv.of_parts`: projection, work-stack transport, and reassembly bridges to `SubgraphInv`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_adjHAddSideCode`: execution, frame, and
  invariant preservation for `adjHAddSideCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_adjHRemSideCode`: execution, frame, and
  invariant preservation for `adjHRemSideCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_maybePushScCode`: execution, frame, and
  stack invariant preservation for `maybePushScCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

/-- Generic one-side fixed-stride `H`-adjacency invariant (instantiated for Left and Right). -/
structure AdjSideInv (cap maxE betaScan : ℕ)
    (adjH posH degH scanDeg endSelf inH : ℕ → ℕ) : Prop where
  /-- Every vertex `H`-degree is bounded by `betaScan`. -/
  deg_le : ∀ v < cap, degH v ≤ betaScan
  /-- Every vertex scan degree is at least its current `H`-degree. -/
  scan_ge : ∀ v < cap, degH v ≤ scanDeg v
  /-- Every vertex scan degree is bounded by `betaScan`. -/
  scan_le : ∀ v < cap, scanDeg v ≤ betaScan
  /-- Every occupied adjacency slot `(v, p)` holds a valid `H`-edge handle incident to `v` at
  inverse position `p`. -/
  adj_valid : ∀ v < cap, ∀ p < degH v,
    ∃ h < maxE, adjH (v * betaScan + p) = h + 1 ∧ inH h = 1 ∧ endSelf h = v ∧ posH h = p
  /-- Every `H`-edge handle has its endpoint in range and appears at its inverse position in
  `adjH`. -/
  pos_valid : ∀ h < maxE, inH h = 1 →
    endSelf h < cap ∧ posH h < degH (endSelf h) ∧ adjH (endSelf h * betaScan + posH h) = h + 1

/-- Bundled header pointers, pairwise array disjointness, and word-width bounds for one side's
`H`-adjacency arrays (`degH`, `posH`, `adjH`, `act`, `actPos`, and `actCnt`, plus disjointness
from `scanDeg`). -/
structure AdjMemSpec (w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
    cap maxE betaScan dB pB adjB aB apB scB : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Header pointer slots resolve to the five array bases. -/
  ptrs : mem (base + degPtr) = dB ∧ mem (base + posPtr) = pB ∧
    mem (base + adjPtr) = adjB ∧ mem (base + actPtr) = aB ∧
    mem (base + actPosPtr) = apB
  /-- All six header slots are disjoint from all six arrays. -/
  disj_hdr : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, actCntSlot} : Finset ℕ) →
    (∀ u < cap, base + s ≠ dB + u ∧ base + s ≠ aB + u ∧ base + s ≠ apB + u ∧ base + s ≠ scB + u) ∧
    (∀ k < maxE, base + s ≠ pB + k) ∧
    (∀ t < cap * betaScan, base + s ≠ adjB + t)
  /-- The active-count header slot is distinct from all five pointer header slots. -/
  cnt_ne_ptrs : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr} : Finset ℕ) →
    base + actCntSlot ≠ base + s
  /-- All six arrays are pairwise disjoint. -/
  disj_arr :
    (∀ u < cap, ∀ k < maxE,
      dB + u ≠ pB + k ∧ aB + u ≠ pB + k ∧ apB + u ≠ pB + k ∧ scB + u ≠ pB + k) ∧
    (∀ u < cap, ∀ t < cap * betaScan, dB + u ≠ adjB + t ∧ aB + u ≠ adjB + t ∧
      apB + u ≠ adjB + t ∧ scB + u ≠ adjB + t) ∧
    (∀ k < maxE, ∀ t < cap * betaScan, pB + k ≠ adjB + t) ∧
    (∀ u₁ < cap, ∀ u₂ < cap, dB + u₁ ≠ aB + u₂ ∧ dB + u₁ ≠ apB + u₂ ∧ dB + u₁ ≠ scB + u₂ ∧
      aB + u₁ ≠ apB + u₂ ∧ aB + u₁ ≠ scB + u₂ ∧ apB + u₁ ≠ scB + u₂)
  /-- All six header-slot addresses fit in a `w`-bit word. -/
  fit_s : ∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, actCntSlot} : Finset ℕ) →
    Fits w (base + s)
  /-- All five accessed array end addresses and value bounds fit in a `w`-bit word. -/
  fit_a : Fits w (dB + cap) ∧ Fits w (pB + maxE) ∧ Fits w (adjB + cap * betaScan) ∧
    Fits w (aB + cap) ∧ Fits w (apB + cap) ∧ Fits w (maxE + 1) ∧ Fits w (betaScan + 1)

private structure AdjValidWit (maxE betaScan : ℕ) (adjH posH endSelf inH : ℕ → ℕ)
    (v p : ℕ) (h : ℕ) : Prop where
  h_lt : h < maxE
  adj_eq : adjH (v * betaScan + p) = h + 1
  inH_eq : inH h = 1
  end_eq : endSelf h = v
  pos_eq : posH h = p

private theorem AdjSideInv.adj_valid_wit {cap maxE betaScan : ℕ}
    {adjH posH degH scanDeg endSelf inH : ℕ → ℕ}
    (h : AdjSideInv cap maxE betaScan adjH posH degH scanDeg endSelf inH)
    {v p : ℕ} (hv : v < cap) (hp : p < degH v) :
    ∃ k, AdjValidWit maxE betaScan adjH posH endSelf inH v p k := by
  obtain ⟨k, hk, hrest⟩ := h.adj_valid v hv p hp
  obtain ⟨h1, h2, h3, h4⟩ := hrest
  exact ⟨k, ⟨hk, h1, h2, h3, h4⟩⟩

private structure AdjHdrDisj (base cap maxE betaScan dB pB adjB aB apB scB s : ℕ) : Prop where
  d : ∀ u < cap, base + s ≠ dB + u
  a : ∀ u < cap, base + s ≠ aB + u
  ap : ∀ u < cap, base + s ≠ apB + u
  sc : ∀ u < cap, base + s ≠ scB + u
  p : ∀ k < maxE, base + s ≠ pB + k
  adj : ∀ t < cap * betaScan, base + s ≠ adjB + t

private theorem AdjMemSpec.hdrDisj {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
    cap maxE betaScan dB pB adjB aB apB scB : ℕ} {m : ℕ → ℕ}
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan dB pB adjB aB apB scB m)
    {s : ℕ} (hs : s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, actCntSlot} : Finset ℕ)) :
    AdjHdrDisj base cap maxE betaScan dB pB adjB aB apB scB s := by
  obtain ⟨hu, hp, hadj⟩ := hspec.disj_hdr s hs
  exact ⟨fun u h => (hu u h).1, fun u h => match hu u h with | ⟨_, ha, _⟩ => ha,
    fun u h => match hu u h with | ⟨_, _, hap, _⟩ => hap,
    fun u h => match hu u h with | ⟨_, _, _, hsc⟩ => hsc, hp, hadj⟩

private structure AdjArrDisj (cap maxE betaScan dB pB adjB aB apB scB : ℕ) : Prop where
  d_p : ∀ u < cap, ∀ k < maxE, dB + u ≠ pB + k
  a_p : ∀ u < cap, ∀ k < maxE, aB + u ≠ pB + k
  ap_p : ∀ u < cap, ∀ k < maxE, apB + u ≠ pB + k
  sc_p : ∀ u < cap, ∀ k < maxE, scB + u ≠ pB + k
  d_adj : ∀ u < cap, ∀ t < cap * betaScan, dB + u ≠ adjB + t
  a_adj : ∀ u < cap, ∀ t < cap * betaScan, aB + u ≠ adjB + t
  ap_adj : ∀ u < cap, ∀ t < cap * betaScan, apB + u ≠ adjB + t
  sc_adj : ∀ u < cap, ∀ t < cap * betaScan, scB + u ≠ adjB + t
  p_adj : ∀ k < maxE, ∀ t < cap * betaScan, pB + k ≠ adjB + t
  d_a : ∀ u₁ < cap, ∀ u₂ < cap, dB + u₁ ≠ aB + u₂
  d_ap : ∀ u₁ < cap, ∀ u₂ < cap, dB + u₁ ≠ apB + u₂
  d_sc : ∀ u₁ < cap, ∀ u₂ < cap, dB + u₁ ≠ scB + u₂
  a_ap : ∀ u₁ < cap, ∀ u₂ < cap, aB + u₁ ≠ apB + u₂
  a_sc : ∀ u₁ < cap, ∀ u₂ < cap, aB + u₁ ≠ scB + u₂
  ap_sc : ∀ u₁ < cap, ∀ u₂ < cap, apB + u₁ ≠ scB + u₂

private theorem AdjMemSpec.arrDisj {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
    cap maxE betaScan dB pB adjB aB apB scB : ℕ} {m : ℕ → ℕ}
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan dB pB adjB aB apB scB m) :
    AdjArrDisj cap maxE betaScan dB pB adjB aB apB scB := by
  obtain ⟨h1, h2, h3, h4⟩ := hspec.disj_arr
  exact ⟨fun u hu k hk => (h1 u hu k hk).1,
    fun u hu k hk => match h1 u hu k hk with | ⟨_, h, _⟩ => h,
    fun u hu k hk => match h1 u hu k hk with | ⟨_, _, h, _⟩ => h,
    fun u hu k hk => match h1 u hu k hk with | ⟨_, _, _, h⟩ => h,
    fun u hu t ht => (h2 u hu t ht).1,
    fun u hu t ht => match h2 u hu t ht with | ⟨_, h, _⟩ => h,
    fun u hu t ht => match h2 u hu t ht with | ⟨_, _, h, _⟩ => h,
    fun u hu t ht => match h2 u hu t ht with | ⟨_, _, _, h⟩ => h,
    h3,
    fun u₁ h₁ u₂ h₂ => (h4 u₁ h₁ u₂ h₂).1,
    fun u₁ h₁ u₂ h₂ => match h4 u₁ h₁ u₂ h₂ with | ⟨_, h, _⟩ => h,
    fun u₁ h₁ u₂ h₂ => match h4 u₁ h₁ u₂ h₂ with | ⟨_, _, h, _⟩ => h,
    fun u₁ h₁ u₂ h₂ => match h4 u₁ h₁ u₂ h₂ with | ⟨_, _, _, h, _⟩ => h,
    fun u₁ h₁ u₂ h₂ => match h4 u₁ h₁ u₂ h₂ with | ⟨_, _, _, _, h, _⟩ => h,
    fun u₁ h₁ u₂ h₂ => match h4 u₁ h₁ u₂ h₂ with | ⟨_, _, _, _, _, h⟩ => h⟩

private structure AdjFitA (w cap maxE betaScan dB pB adjB aB apB : ℕ) : Prop where
  d : Fits w (dB + cap)
  p : Fits w (pB + maxE)
  adj : Fits w (adjB + cap * betaScan)
  a : Fits w (aB + cap)
  ap : Fits w (apB + cap)
  m1 : Fits w (maxE + 1)
  b1 : Fits w (betaScan + 1)

private theorem AdjMemSpec.fitA {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
    cap maxE betaScan dB pB adjB aB apB scB : ℕ} {m : ℕ → ℕ}
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan dB pB adjB aB apB scB m) :
    AdjFitA w cap maxE betaScan dB pB adjB aB apB := by
  obtain ⟨hd, hp, hadj, hrest⟩ := hspec.fit_a
  obtain ⟨ha, hap, hm1, hb1⟩ := hrest
  exact ⟨hd, hp, hadj, ha, hap, hm1, hb1⟩

/-- Pointwise congruence for `AdjSideInv`. -/
theorem AdjSideInv.of_eq {cap maxE bs : ℕ} {aj aj' p p' d d' sc sc' e e' ih ih' : ℕ → ℕ}
    (h : AdjSideInv cap maxE bs aj p d sc e ih)
    (haj : ∀ t < cap * bs, aj' t = aj t) (hp : ∀ k < maxE, p' k = p k)
    (hd : ∀ u < cap, d' u = d u) (hsc : ∀ u < cap, sc' u = sc u)
    (he : ∀ k < maxE, e' k = e k) (hih : ∀ k < maxE, ih' k = ih k) :
    AdjSideInv cap maxE bs aj' p' d' sc' e' ih' where
  deg_le u hu := (hd u hu).symm ▸ h.deg_le u hu
  scan_ge u hu := by
    rw [hd u hu, hsc u hu]
    exact h.scan_ge u hu
  scan_le u hu := (hsc u hu).symm ▸ h.scan_le u hu
  adj_valid u hu q hq := by
    rw [hd u hu] at hq
    obtain ⟨k, wk⟩ := h.adj_valid_wit hu hq
    have hlt : u * bs + q < cap * bs := by
      have := h.deg_le u hu
      stride_omega
    exact ⟨k, wk.h_lt, (haj _ hlt).trans wk.adj_eq, (hih k wk.h_lt).trans wk.inH_eq,
      (he k wk.h_lt).trans wk.end_eq, (hp k wk.h_lt).trans wk.pos_eq⟩
  pos_valid k hk hkin := by
    rw [hih k hk] at hkin
    obtain ⟨he1, he2, he3⟩ := h.pos_valid k hk hkin
    have hlt : e k * bs + p k < cap * bs := by
      have := h.deg_le _ he1
      stride_omega
    rw [he k hk, hp k hk, hd _ he1, haj _ hlt]
    exact ⟨he1, he2, he3⟩

/-- Add edge handle `rH` to one side's `adjH`, `posH`, `degH`, `act`, and `scanDeg` (`≤ 68` insts).
-/
def adjHAddSideCode (degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr : ℕ)
    (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal degPtr vReg)
    (.seq (storeArr posPtr rH rVal)
      (.seq (ram[ rVal2 ← vReg * rBetaScan; rVal2 ← rVal2 + rVal; rVal3 ← rH + rOne ])
        (.seq (storeArr adjPtr rVal2 rVal3)
          (.seq (ram[ rVal ← rVal + rOne ])
            (.seq (storeArr degPtr vReg rVal)
              (.seq (.branch (.eq rVal rOne)
                  (actAddCode actPtr actPosPtr actCntSlot vReg)
                  (ram[ rVal ← rVal ]))
                (.seq (loadArr rVal degPtr vReg)
                  (.seq (loadArr rVal2 scanPtr vReg)
                    (.branch (.lt rVal2 rVal)
                      (storeArr scanPtr vReg rVal)
                      (ram[ rVal2 ← rVal2 ]))))))))))

/-- Swap-with-last remove edge handle `rH` from one side's `adjH`, `posH`, `degH`, and `act`
(`≤ 78` insts). -/
def adjHRemSideCode (degPtr posPtr adjPtr actPtr actPosPtr actCntSlot : ℕ)
    (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal degPtr vReg)
    (.seq (ram[ rVal ← rVal - rOne ])
      (.seq (storeArr degPtr vReg rVal)
        (.seq (loadArr rVal2 posPtr rH)
          (.seq (ram[ rVal3 ← vReg * rBetaScan; rTmp1 ← rVal3 + rVal ])
            (.seq (loadArr rVal4 adjPtr rTmp1)
              (.seq (ram[ rTmp1 ← rVal3 + rVal2 ])
                (.seq (storeArr adjPtr rTmp1 rVal4)
                  (.seq (ram[ rVal4 ← rVal4 - rOne ])
                    (.seq (storeArr posPtr rVal4 rVal2)
                      (.branch (.eq rVal rZero)
                        (actRemCode actPtr actPosPtr actCntSlot vReg)
                        (ram[ rVal ← rVal ])))))))))))

/-- Conditionally push `vReg` onto `scStack` when `scanDeg[vReg] - degH[vReg] > rGamma`. -/
def maybePushScCode (scanPtr degPtr flagPtr stackPtr lenSlot : ℕ)
    (vReg : Fin 48) : Code .standard 48 :=
  .seq (loadArr rVal scanPtr vReg)
    (.seq (loadArr rVal2 degPtr vReg)
      (.seq (ram[ rVal ← rVal - rVal2 ])
        (.branch (.lt rGamma rVal)
          (pushStackCode flagPtr stackPtr lenSlot vReg)
          (ram[ rVal ← rVal ]))))

private theorem AdjMemSpec.eq_of_frame3 {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
    cap maxE betaScan dB pB adjB aB apB scB v slot k0 : ℕ} {m0 m1 : ℕ → ℕ}
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan dB pB adjB aB apB scB m0)
    (hv_lt : v < cap) (hslot_lt : slot < cap * betaScan) (hk0_lt : k0 < maxE)
    (hfm : ∀ a, a ≠ dB + v → a ≠ adjB + slot → a ≠ pB + k0 → m1 a = m0 a) :
    (∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, actCntSlot} : Finset ℕ) →
      m1 (base + s) = m0 (base + s)) ∧
    (∀ i < cap, m1 (aB + i) = m0 (aB + i)) ∧
    (∀ u < cap, m1 (apB + u) = m0 (apB + u)) ∧
    (∀ u < cap, m1 (scB + u) = m0 (scB + u)) ∧
    (∀ u < cap, u ≠ v → m1 (dB + u) = m0 (dB + u)) := by
  have hd := hspec.arrDisj
  exact ⟨fun s hs =>
      let hh := hspec.hdrDisj hs
      hfm _ (hh.d v hv_lt) (hh.adj _ hslot_lt) (hh.p k0 hk0_lt),
    fun i hi => hfm _ (hd.d_a v hv_lt i hi).symm (hd.a_adj i hi _ hslot_lt) (hd.a_p i hi k0 hk0_lt),
    fun u hu => hfm _ (hd.d_ap v hv_lt u hu).symm (hd.ap_adj u hu _ hslot_lt)
      (hd.ap_p u hu k0 hk0_lt),
    fun u hu => hfm _ (hd.d_sc v hv_lt u hu).symm (hd.sc_adj u hu _ hslot_lt)
      (hd.sc_p u hu k0 hk0_lt),
    fun u hu hne => hfm _ (by omega) (hd.d_adj u hu _ hslot_lt) (hd.d_p u hu k0 hk0_lt)⟩

private theorem AdjMemSpec.eq_of_actFrame {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
    cap maxE betaScan dB pB adjB aB apB scB : ℕ} {m0 m1 m2 : ℕ → ℕ}
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan dB pB adjB aB apB scB m0)
    (fm : ∀ a, a ≠ base + actCntSlot → (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) →
      m2 a = m1 a) :
    (∀ s, s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr} : Finset ℕ) →
      m2 (base + s) = m1 (base + s)) ∧
    (∀ u < cap, m2 (dB + u) = m1 (dB + u)) ∧
    (∀ u < cap, m2 (scB + u) = m1 (scB + u)) ∧
    (∀ k < maxE, m2 (pB + k) = m1 (pB + k)) ∧
    (∀ t < cap * betaScan, m2 (adjB + t) = m1 (adjB + t)) := by
  have hd := hspec.arrDisj
  have hcnt := hspec.hdrDisj (s := actCntSlot) (by simp)
  exact ⟨fun s hs =>
      let hs' : s ∈ ({degPtr, posPtr, adjPtr, actPtr, actPosPtr, actCntSlot} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
        rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp
      let hh := hspec.hdrDisj hs'
      fm _ (hspec.cnt_ne_ptrs s hs).symm hh.a hh.ap,
    fun u hu => fm _ (hcnt.d u hu).symm (hd.d_a u hu) (hd.d_ap u hu),
    fun u hu => fm _ (hcnt.sc u hu).symm
      (fun i hi => (hd.a_sc i hi u hu).symm) (fun u' hu' => (hd.ap_sc u' hu' u hu).symm),
    fun k hk => fm _ (hcnt.p k hk).symm
      (fun i hi => (hd.a_p i hi k hk).symm) (fun u hu => (hd.ap_p u hu k hk).symm),
    fun t ht => fm _ (hcnt.adj t ht).symm
      (fun i hi => (hd.a_adj i hi t ht).symm) (fun u hu => (hd.ap_adj u hu t ht).symm)⟩

private structure ActBranchRes (isAdd : Bool) (w base actPtr actPosPtr actCntSlot cap dB aB apB : ℕ)
    (vReg : Fin 48) (x y : Data 48) : Prop where
  exec : ExecWithin w
    (if isAdd then
      .branch (.eq rVal rOne) (actAddCode actPtr actPosPtr actCntSlot vReg) (ram[ rVal ← rVal ])
    else
      .branch (.eq rVal rZero) (actRemCode actPtr actPosPtr actCntSlot vReg) (ram[ rVal ← rVal ]))
    x y (if isAdd then 22 else 38)
  base_eq : y.regs rBase = base
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i
  act : ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
    (fun u => y.mem (apB + u)) (fun u => x.mem (dB + u))
  frame : ∀ a, a ≠ base + actCntSlot → (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) →
    y.mem a = x.mem a

private theorem exec_adjH_actBranch (isAdd : Bool)
    {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan v dOld dNew dB pB adjB aB apB scB : ℕ}
    {vReg : Fin 48} {m0 : ℕ → ℕ} {x : Data 48}
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan dB pB adjB aB apB scB m0)
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧
      vReg ≠ rBase ∧ vReg ≠ rOne)
    (hv_zero : isAdd = false → vReg ≠ rZero)
    (hb : x.regs rBase = base) (h0 : isAdd = false → x.regs rZero = 0)
    (h1 : x.regs rOne = 1) (hv_reg : x.regs vReg = v) (hv_lt : v < cap)
    (hrv : x.regs rVal = dNew) (hdv : x.mem (dB + v) = dNew)
    (hdRel : if isAdd then dNew = dOld + 1 else 1 ≤ dOld ∧ dNew = dOld - 1)
    (hdOld : m0 (dB + v) = dOld)
    (hact_old : ActInv cap (m0 (base + actCntSlot)) (fun i => m0 (aB + i))
      (fun u => m0 (apB + u)) (fun u => m0 (dB + u)))
    (hcnt_eq : x.mem (base + actCntSlot) = m0 (base + actCntSlot))
    (ha_eq : ∀ i < cap, x.mem (aB + i) = m0 (aB + i))
    (hap_eq : ∀ u < cap, x.mem (apB + u) = m0 (apB + u))
    (hd_other : ∀ u < cap, u ≠ v → x.mem (dB + u) = m0 (dB + u))
    (hpa : x.mem (base + actPtr) = aB) (hpap : x.mem (base + actPosPtr) = apB) :
    ∃ y, ActBranchRes isAdd w base actPtr actPosPtr actCntSlot cap dB aB apB vReg x y := by
  obtain ⟨hv_p, hv_v, hv_2, hv_rest⟩ := hv_ne
  obtain ⟨hv_3, hv_b, hv_1⟩ := hv_rest
  have hd := hspec.arrDisj
  have hcnt_d := hspec.hdrDisj (s := actCntSlot) (by simp)
  have hact_d := hspec.hdrDisj (s := actPtr) (by simp)
  have hap_d := hspec.hdrDisj (s := actPosPtr) (by simp)
  have hfA := hspec.fitA
  have hd_cnt a ha := And.intro (hcnt_d.a a ha) (hcnt_d.ap a ha)
  have hd_ptrs a ha := And.intro (hact_d.a a ha)
    (And.intro (hap_d.a a ha)
      (And.intro (hact_d.ap a ha)
        (And.intro (hap_d.ap a ha)
          (And.intro (hspec.cnt_ne_ptrs actPtr (by simp))
            (hspec.cnt_ne_ptrs actPosPtr (by simp))))))
  have hfs := And.intro (hspec.fit_s actPtr (by simp))
    (And.intro (hspec.fit_s actPosPtr (by simp)) (hspec.fit_s actCntSlot (by simp)))
  have hfa := And.intro hfA.a hfA.ap
  have ha_lt i hi := ha_eq i (lt_of_lt_of_le hi hact_old.cnt_le)
  have hact_pre (k : ℕ) (hk : k = dOld) := hact_old.of_eq hcnt_eq ha_lt hap_eq
    (d' := fun u => if u = v then k else x.mem (dB + u)) fun u hu =>
      if huv : u = v then by simp [huv, hdOld, hk] else by simp [huv, hd_other u hu huv]
  have hnop_act (hiff : dNew = 0 ↔ dOld = 0) :=
    hact_old.of_pos_iff hcnt_eq ha_lt hap_eq fun u hu =>
      if huv : u = v then huv ▸ hdv.symm ▸ hdOld.symm ▸ hiff else by rw [hd_other u hu huv]
  cases isAdd with
  | true =>
    simp only [↓reduceIte] at hdRel
    by_cases hd0 : dOld = 0
    · have hc : (Cond.eq rVal rOne).Holds x := by rw [Cond.holds_eq, hrv, hdRel, hd0, h1]
      have hcnt_lt : m0 (base + actCntSlot) < cap :=
        hact_old.cnt_lt_of_pos_zero hv_lt ((hact_old.pos_valid v hv_lt).1 (hdOld.trans hd0))
      obtain ⟨y, ey, by_, hrest⟩ := exec_actAddCode ⟨hv_p, hv_v, hv_b, hv_1⟩ hb h1 hv_reg
        hv_lt hpa hpap (fun a b ha hb => hd.a_ap a ha b hb) hd_cnt hd_ptrs (hact_pre 0 hd0.symm)
        (by omega) hfs hfa
      obtain ⟨rry, hacty, fmy⟩ := hrest
      rw [hcnt_eq] at fmy
      exact ⟨y, ⟨(ey.branch_pos hc).mono (by decide), by_, fun i h1 h2 _ _ => rry i h1 h2, hacty,
        fun a h1' h2' h3' => fmy a h1' (h2' _ hcnt_lt) (h3' v hv_lt)⟩⟩
    · have hnc : ¬(Cond.eq rVal rOne).Holds x := by
        rw [Cond.holds_eq, hrv, h1]
        omega
      exact ⟨x, ⟨((exec_nop_step (w := w) rVal x).branch_neg hnc).mono (by decide), hb,
        fun _ _ _ _ _ => rfl, hnop_act (by omega), fun _ _ _ _ => rfl⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hdRel
    have h0' := h0 rfl
    by_cases hd'0 : dNew = 0
    · have hc : (Cond.eq rVal rZero).Holds x := by rw [Cond.holds_eq, hrv, hd'0, h0']
      obtain ⟨y, ey, by_, hrest⟩ := exec_actRemCode
        ⟨hv_p, hv_v, hv_2, hv_3, hv_b, hv_zero rfl, hv_1⟩ hb h0' h1 hv_reg hv_lt hpa hpap
        (fun a b ha hb => hd.a_ap a ha b hb) hd_cnt hd_ptrs (hact_pre 1 (by omega))
        (hdv.trans hd'0) hfs hfa
      obtain ⟨rry, hacty, fmy⟩ := hrest
      exact ⟨y, ⟨(ey.branch_pos hc).mono (by decide), by_, rry, hacty, fmy⟩⟩
    · have hnc : ¬(Cond.eq rVal rZero).Holds x := by
        rw [Cond.holds_eq, hrv, h0']
        omega
      exact ⟨x, ⟨((exec_nop_step (w := w) rVal x).branch_neg hnc).mono (by decide), hb,
        fun _ _ _ _ _ => rfl, hnop_act (by omega), fun _ _ _ _ => rfl⟩⟩

private theorem AdjSideInv.add_slot {cap maxE betaScan v h : ℕ}
    {adj0 pos0 deg0 sc0 adj1 pos1 deg1 sc1 endSelf inH0 : ℕ → ℕ}
    (hadj_old : AdjSideInv cap maxE betaScan adj0 pos0 deg0 sc0 endSelf inH0)
    (hv_lt : v < cap) (hh_lt : h < maxE) (hd_lt : deg0 v < betaScan)
    (hend_h : endSelf h = v) (hinH0 : inH0 h = 0)
    (hdv : deg1 v = deg0 v + 1) (hd_oth : ∀ u < cap, u ≠ v → deg1 u = deg0 u)
    (hsc_ge : deg1 v ≤ sc1 v) (hsc_le : sc1 v ≤ betaScan)
    (hsc_oth : ∀ u < cap, u ≠ v → sc1 u = sc0 u)
    (hadj_at : adj1 (v * betaScan + deg0 v) = h + 1)
    (hadj_oth : ∀ t < cap * betaScan, t ≠ v * betaScan + deg0 v → adj1 t = adj0 t)
    (hpos_at : pos1 h = deg0 v) (hpos_oth : ∀ k < maxE, k ≠ h → pos1 k = pos0 k) :
    AdjSideInv cap maxE betaScan adj1 pos1 deg1 sc1 endSelf (Function.update inH0 h 1) where
  deg_le u hu :=
    if huv : u = v then huv ▸ hdv.symm ▸ Nat.succ_le_of_lt hd_lt
    else (hd_oth u hu huv).symm ▸ hadj_old.deg_le u hu
  scan_ge u hu :=
    if huv : u = v then huv ▸ hsc_ge
    else (hd_oth u hu huv).symm ▸ (hsc_oth u hu huv).symm ▸ hadj_old.scan_ge u hu
  scan_le u hu :=
    if huv : u = v then huv ▸ hsc_le
    else (hsc_oth u hu huv).symm ▸ hadj_old.scan_le u hu
  adj_valid u hu q hq := by
    by_cases hcase : u = v ∧ q = deg0 v
    · rcases hcase with ⟨rfl, rfl⟩
      exact ⟨h, hh_lt, hadj_at, by simp, hend_h, hpos_at⟩
    · have hq_old : q < deg0 u := by
        by_cases huv : u = v
        · subst huv
          rw [hdv] at hq
          have : q ≠ deg0 u := fun heq => hcase ⟨rfl, heq⟩
          omega
        · rwa [hd_oth u hu huv] at hq
      have hdeg_u := hadj_old.deg_le u hu
      have huq_lt : u * betaScan + q < cap * betaScan := by stride_omega
      have hidx_ne : u * betaScan + q ≠ v * betaScan + deg0 v := fun heq =>
        hcase (Nat.mul_add_inj_right (lt_of_lt_of_le hq_old hdeg_u) hd_lt heq)
      obtain ⟨k, wk⟩ := hadj_old.adj_valid_wit hu hq_old
      have hk_ne : k ≠ h := fun heq => Nat.zero_ne_one ((heq ▸ hinH0).symm.trans wk.inH_eq)
      exact ⟨k, wk.h_lt, (hadj_oth _ huq_lt hidx_ne).trans wk.adj_eq, by simp [hk_ne, wk.inH_eq],
        wk.end_eq, (hpos_oth k wk.h_lt hk_ne).trans wk.pos_eq⟩
  pos_valid k hk_lt hin_k := by
    by_cases hkh : k = h
    · rw [hkh, hend_h, hpos_at, hdv, hadj_at]
      exact ⟨hv_lt, Nat.lt_succ_self _, rfl⟩
    · simp only [Function.update_of_ne hkh] at hin_k
      obtain ⟨he_lt, hp_lt, hadj_k⟩ := hadj_old.pos_valid k hk_lt hin_k
      have hdeg_e := hadj_old.deg_le _ he_lt
      have hidx_lt : endSelf k * betaScan + pos0 k < cap * betaScan := by stride_omega
      have hidx_ne : endSelf k * betaScan + pos0 k ≠ v * betaScan + deg0 v := fun heq => by
        obtain ⟨hev, hpeq⟩ := Nat.mul_add_inj_right (lt_of_lt_of_le hp_lt hdeg_e) hd_lt heq
        rw [hev, hpeq] at hp_lt
        exact Nat.lt_irrefl _ hp_lt
      rw [hpos_oth k hk_lt hkh, hadj_oth _ hidx_lt hidx_ne]
      refine ⟨he_lt, ?_, hadj_k⟩
      by_cases hev : endSelf k = v
      · rw [hev, hdv]
        rw [hev] at hp_lt
        omega
      · rw [hd_oth _ he_lt hev]
        exact hp_lt

private theorem AdjSideInv.rem_slot {cap maxE betaScan v h hLast : ℕ}
    {adj0 pos0 deg0 sc0 adj1 pos1 deg1 sc1 endSelf inH0 : ℕ → ℕ}
    (hadj_old : AdjSideInv cap maxE betaScan adj0 pos0 deg0 sc0 endSelf inH0)
    (hh_lt : h < maxE) (hend_h : endSelf h = v) (hinH0 : inH0 h = 1)
    (hadj_last : adj0 (v * betaScan + (deg0 v - 1)) = hLast + 1)
    (hdv : deg1 v = deg0 v - 1) (hd_oth : ∀ u < cap, u ≠ v → deg1 u = deg0 u)
    (hsc_eq : ∀ u < cap, sc1 u = sc0 u)
    (hadj_at : adj1 (v * betaScan + pos0 h) = hLast + 1)
    (hadj_oth : ∀ t < cap * betaScan, t ≠ v * betaScan + pos0 h → adj1 t = adj0 t)
    (hpos_at : pos1 hLast = pos0 h) (hpos_oth : ∀ k < maxE, k ≠ hLast → pos1 k = pos0 k) :
    AdjSideInv cap maxE betaScan adj1 pos1 deg1 sc1 endSelf (Function.update inH0 h 0) := by
  obtain ⟨hv_lt, hp_lt_d, hadj_h⟩ := hend_h ▸ hadj_old.pos_valid h hh_lt hinH0
  have hd_le_b : deg0 v ≤ betaScan := hadj_old.deg_le v hv_lt
  obtain ⟨kL, wkL⟩ := hadj_old.adj_valid_wit hv_lt (p := deg0 v - 1) (by omega)
  have hkL_adj := wkL.adj_eq
  obtain rfl : hLast = kL := by omega
  exact {
    deg_le := fun u hu => if huv : u = v then
        huv ▸ hdv.symm ▸ (Nat.sub_le _ _).trans (hadj_old.deg_le v hv_lt)
      else (hd_oth u hu huv).symm ▸ hadj_old.deg_le u hu
    scan_ge := fun u hu => (hsc_eq u hu).symm ▸ if huv : u = v then
        huv ▸ hdv.symm ▸ (Nat.sub_le _ _).trans (hadj_old.scan_ge v hv_lt)
      else (hd_oth u hu huv).symm ▸ hadj_old.scan_ge u hu
    scan_le := fun u hu => (hsc_eq u hu).symm ▸ hadj_old.scan_le u hu
    adj_valid := fun u hu q hq => by
      by_cases hcase : u = v ∧ q = pos0 h
      · rcases hcase with ⟨rfl, rfl⟩
        have hne : hLast ≠ h := fun heq => Nat.ne_of_lt (hdv ▸ hq) (heq ▸ wkL.pos_eq)
        exact ⟨hLast, wkL.h_lt, hadj_at, by simp [hne, wkL.inH_eq], wkL.end_eq, hpos_at⟩
      · have hq_old : q < deg0 u :=
          if huv : u = v then huv.symm ▸ lt_of_lt_of_le (hdv ▸ huv ▸ hq) (Nat.sub_le _ _)
          else hd_oth u hu huv ▸ hq
        have hdeg_u := hadj_old.deg_le u hu
        have huq_lt : u * betaScan + q < cap * betaScan := by stride_omega
        have hidx_ne : u * betaScan + q ≠ v * betaScan + pos0 h := fun heq =>
          hcase (Nat.mul_add_inj_right (lt_of_lt_of_le hq_old hdeg_u) (by omega) heq)
        obtain ⟨k, wk⟩ := hadj_old.adj_valid_wit hu hq_old
        have hkh : k ≠ h := fun heq =>
          hcase ⟨wk.end_eq.symm.trans (heq ▸ hend_h), wk.pos_eq.symm.trans (heq ▸ rfl)⟩
        have hk_ne_last : k ≠ hLast := fun heq =>
          Nat.ne_of_lt (hdv ▸ (wk.end_eq.symm.trans (heq ▸ wkL.end_eq) ▸ hq))
            (wk.pos_eq.symm.trans (heq ▸ wkL.pos_eq))
        exact ⟨k, wk.h_lt, (hadj_oth _ huq_lt hidx_ne).trans wk.adj_eq, by simp [hkh, wk.inH_eq],
          wk.end_eq, (hpos_oth k wk.h_lt hk_ne_last).trans wk.pos_eq⟩
    pos_valid := fun k hk_lt hin_k => by
      have hk_ne_h : k ≠ h := fun heq =>
        Nat.zero_ne_one ((Function.update_self h 0 inH0).symm.trans (heq ▸ hin_k))
      by_cases hkl : k = hLast
      · subst hkl
        rw [wkL.end_eq, hpos_at, hdv, hadj_at]
        have : pos0 h ≠ deg0 v - 1 := fun hpeq =>
          hk_ne_h (Nat.succ.inj (hadj_last.symm.trans (hpeq ▸ hadj_h)))
        exact ⟨hv_lt, by omega, rfl⟩
      · simp only [Function.update_of_ne hk_ne_h] at hin_k
        obtain ⟨he_lt, hp_lt, hadj_k⟩ := hadj_old.pos_valid k hk_lt hin_k
        have hdeg_e := hadj_old.deg_le _ he_lt
        have hidx_lt : endSelf k * betaScan + pos0 k < cap * betaScan := by stride_omega
        have hidx_ne : endSelf k * betaScan + pos0 k ≠ v * betaScan + pos0 h := fun heq =>
          hk_ne_h (Nat.succ.inj (hadj_k.symm.trans (heq ▸ hadj_h)))
        rw [hpos_oth k hk_lt hkl, hadj_oth _ hidx_lt hidx_ne]
        refine ⟨he_lt, if hev : endSelf k = v then ?_ else (hd_oth _ he_lt hev).symm ▸ hp_lt,
          hadj_k⟩
        rw [hev, hdv]
        rw [hev] at hp_lt
        have hp_ne : pos0 k ≠ deg0 v - 1 := fun heq =>
          hkl (Nat.succ.inj (hadj_k.symm.trans (hev ▸ heq ▸ hadj_last)))
        omega
  }

/-- Execution, frame, and invariant preservation for `adjHAddSideCode`. -/
theorem exec_adjHAddSideCode
    {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr
      cap maxE betaScan v h dB pB adjB aB apB scB : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rBase ∧
      vReg ≠ rOne)
    {endSelf inH : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h) (hbs_reg : x.regs rBetaScan = betaScan)
    (hv_lt : v < cap) (hh_lt : h < maxE) (hd_lt : x.mem (dB + v) < betaScan)
    (hend_h : endSelf h = v) (hinH_old : inH h = 0)
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan dB pB adjB aB apB scB x.mem)
    (hpsc : x.mem (base + scanPtr) = scB)
    (hdisj_scan : base + actCntSlot ≠ base + scanPtr ∧
      (∀ u < cap, base + scanPtr ≠ dB + u ∧ base + scanPtr ≠ aB + u ∧
        base + scanPtr ≠ apB + u) ∧
      (∀ k < maxE, base + scanPtr ≠ pB + k) ∧
      (∀ t < cap * betaScan, base + scanPtr ≠ adjB + t))
    (hfit_scan : Fits w (base + scanPtr) ∧ Fits w (scB + cap))
    (hadj_old : AdjSideInv cap maxE betaScan (fun t => x.mem (adjB + t)) (fun k => x.mem (pB + k))
      (fun u => x.mem (dB + u)) (fun u => x.mem (scB + u)) endSelf inH)
    (hact_old : ActInv cap (x.mem (base + actCntSlot)) (fun i => x.mem (aB + i))
      (fun u => x.mem (apB + u)) (fun u => x.mem (dB + u))) :
    ∃ y : Data 48,
      ExecWithin w (adjHAddSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot scanPtr vReg)
        x y 68 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      AdjSideInv cap maxE betaScan (fun t => y.mem (adjB + t)) (fun k => y.mem (pB + k))
        (fun u => y.mem (dB + u)) (fun u => y.mem (scB + u)) endSelf (Function.update inH h 1) ∧
      ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
        (fun u => y.mem (apB + u)) (fun u => y.mem (dB + u)) ∧
      y.mem (dB + v) = x.mem (dB + v) + 1 ∧
      y.mem (scB + v) = max (x.mem (scB + v)) (x.mem (dB + v) + 1) ∧
      (∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u) ∧ y.mem (scB + u) = x.mem (scB + u)) ∧
      (∀ a, a ≠ base + actCntSlot → a ≠ pB + h → a ≠ adjB + (v * betaScan + x.mem (dB + v)) →
        a ≠ dB + v → a ≠ scB + v → (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) →
        y.mem a = x.mem a) := by
  obtain ⟨hpd, hpp, hpadj, hpa, hpap⟩ := hspec.ptrs
  obtain ⟨hv_p, hv_v, hv_2, hv_rest⟩ := hv_ne
  obtain ⟨hv_3, hv_b, hv_1⟩ := hv_rest
  have hd := hspec.arrDisj
  have hfA := hspec.fitA
  obtain ⟨hf_scP, hf_sc⟩ := hfit_scan
  obtain ⟨hsc_cnt, hsc_u, hsc_p, hsc_adj⟩ := hdisj_scan
  have hslot_lt : v * betaScan + x.mem (dB + v) < cap * betaScan := by stride_omega
  set d := x.mem (dB + v)
  obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadArr_step (ptrSlot := degPtr) (dst := rVal) (idx := vReg)
    (by decide) hv_p hb hv_reg (hspec.fit_s degPtr (by simp)) (hpd.symm ▸ by fits [hfA.d])
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  rw [hpd] at rv1
  have hh1 : x1.regs rH = h := (rr1 rH (by decide) (by decide)).trans hh_reg
  have hpp1 : x1.mem (base + posPtr) = pB := m1.symm ▸ hpp
  obtain ⟨x2, e2, b2, hrest2⟩ := exec_storeArr_step (ptrSlot := posPtr) (idx := rH) (src := rVal)
    (by decide) (by decide) b1 hh1 rv1 (hspec.fit_s posPtr (by simp))
    (hpp1.symm ▸ by fits [hfA.p])
  obtain ⟨rr2, mp2, fm2⟩ := hrest2
  rw [hpp1] at mp2 fm2
  have hrr2 (i : Fin 48) (h1' : i ≠ rPtr) (h2' : i ≠ rVal) : x2.regs i = x.regs i :=
    (rr2 i h1').trans (rr1 i h1' h2')
  have hv2 : x2.regs vReg = v := (hrr2 vReg hv_p hv_v).trans hv_reg
  have hrv2 : x2.regs rVal = d := (rr2 rVal (by decide)).trans rv1
  have h1_2 : x2.regs rOne = 1 := (hrr2 rOne (by decide) (by decide)).trans h1
  let x3 := ((x2.set rVal2 (v * betaScan)).set rVal2 (v * betaScan + d)).set rVal3 (h + 1)
  have e3 : ExecWithin w
      (ram[ rVal2 ← vReg * rBetaScan; rVal2 ← rVal2 + rVal; rVal3 ← rH + rOne ] : Code .standard 48)
      x2 x3 3 := WP.execWithin (by
    wram_exec [hv2, (hrr2 rBetaScan (by decide) (by decide)).trans hbs_reg, hrv2,
      (rr2 rH (by decide)).trans hh1, h1_2, (by fits [hfA.adj] : Fits w (v * betaScan)),
      (by fits [hfA.adj] : Fits w (v * betaScan + d)), (by fits [hfA.m1] : Fits w (h + 1)),
      hv_2, hv_3]
    rfl)
  have hpadj3 : x3.mem (base + adjPtr) = adjB :=
    (fm2 _ ((hspec.hdrDisj (s := adjPtr) (by simp)).p h hh_lt)).trans ((congrFun m1 _).trans hpadj)
  obtain ⟨x4, e4, b4, hrest4⟩ := exec_storeArr_step (ptrSlot := adjPtr) (idxVal := v * betaScan + d)
    (val := h + 1) (idx := rVal2) (src := rVal3) (x := x3) (by decide) (by decide)
    (by wram_simp [x3, b2]) (by wram_simp [x3]) (by wram_simp [x3])
    (hspec.fit_s _ (by simp)) (hpadj3.symm ▸ by fits [hfA.adj])
  obtain ⟨rr4, ma4, fm4⟩ := hrest4
  rw [hpadj3] at ma4 fm4
  have e5 := exec_addOne_step (w := w) (v := d) (dst := rVal) ((rr4 rVal (by decide)).trans
    (by wram_simp [x3, hrv2])) ((rr4 rOne (by decide)).trans (by wram_simp [x3, h1_2]))
    (by fits [hfA.b1])
  have hpd5 : (x4.set rVal (d + 1)).mem (base + degPtr) = dB :=
    (fm4 _ ((hspec.hdrDisj (s := degPtr) (by simp)).adj _ hslot_lt)).trans
      ((fm2 _ ((hspec.hdrDisj (s := degPtr) (by simp)).p h hh_lt)).trans
        ((congrFun m1 _).trans hpd))
  obtain ⟨x6, e6, b6, hrest6⟩ := exec_storeArr_step (ptrSlot := degPtr) (idxVal := v) (val := d + 1)
    (idx := vReg) (src := rVal) (x := x4.set rVal (d + 1)) hv_p (by decide) (by wram_simp [b4])
    (by wram_simp [hv_v, rr4 vReg hv_p, x3, hv_2, hv_3, hv2]) (by wram_simp)
    (hspec.fit_s degPtr (by simp)) (hpd5.symm ▸ by fits [hfA.d])
  obtain ⟨rr6, md6, fm6⟩ := hrest6
  rw [hpd5] at md6 fm6
  have hfm6 a (h1' : a ≠ dB + v) (h2' : a ≠ adjB + (v * betaScan + d)) (h3' : a ≠ pB + h) :
      x6.mem a = x.mem a :=
    (fm6 a h1').trans ((fm4 a h2').trans ((fm2 a h3').trans (congrFun m1 a)))
  have hrr6 (i : Fin 48) (h1' : i ≠ rPtr) (h2' : i ≠ rVal) (h3' : i ≠ rVal2) (h4' : i ≠ rVal3) :
      x6.regs i = x.regs i := by
    rw [rr6 i h1']
    wram_simp [h2', rr4 i h1', x3, h3', h4', hrr2 i h1' h2']
  obtain ⟨hhs6, ha6, hap6, hsc6, hd_oth6⟩ := hspec.eq_of_frame3 hv_lt hslot_lt hh_lt hfm6
  obtain ⟨x7, s7⟩ := exec_adjH_actBranch true hspec ⟨hv_p, hv_v, hv_2, hv_3, hv_b, hv_1⟩ (by simp)
    b6 (by simp) ((hrr6 rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr6 vReg hv_p hv_v hv_2 hv_3).trans hv_reg) hv_lt
    ((rr6 rVal (by decide)).trans (by wram_simp)) md6 rfl rfl hact_old
    (hhs6 actCntSlot (by simp)) ha6 hap6 hd_oth6
    ((hhs6 actPtr (by simp)).trans hpa) ((hhs6 actPosPtr (by simp)).trans hpap)
  have e7 := s7.exec
  simp only [↓reduceIte] at e7
  obtain ⟨hhs7, hd7, hsc7, hp7, hadj7⟩ := hspec.eq_of_actFrame s7.frame
  have hpd7 : x7.mem (base + degPtr) = dB :=
    (hhs7 degPtr (by simp)).trans ((hhs6 degPtr (by simp)).trans hpd)
  have hpsc7 : x7.mem (base + scanPtr) = scB :=
    (s7.frame _ hsc_cnt.symm (fun i hi => match hsc_u i hi with | ⟨_, ha, _⟩ => ha)
      (fun u hu => match hsc_u u hu with | ⟨_, _, hap⟩ => hap)).trans
      ((hfm6 _ (hsc_u v hv_lt).1 (hsc_adj _ hslot_lt) (hsc_p h hh_lt)).trans hpsc)
  have hdv7 : x7.mem (dB + v) = d + 1 := (hd7 v hv_lt).trans md6
  have hscv7 : x7.mem (scB + v) = x.mem (scB + v) := (hsc7 v hv_lt).trans (hsc6 v hv_lt)
  have hv7 : x7.regs vReg = v :=
    ((s7.regs vReg hv_p hv_v hv_2 hv_3).trans (hrr6 vReg hv_p hv_v hv_2 hv_3)).trans hv_reg
  obtain ⟨x8, e8, m8, hrest8⟩ := exec_loadArr_step (ptrSlot := degPtr) (dst := rVal) (idx := vReg)
    (by decide) hv_p s7.base_eq hv7 (hspec.fit_s degPtr (by simp)) (hpd7.symm ▸ by fits [hfA.d])
  obtain ⟨b8, rv8, rr8⟩ := hrest8
  have hpsc8 : x8.mem (base + scanPtr) = scB := m8.symm ▸ hpsc7
  obtain ⟨x9, e9, m9, hrest9⟩ := exec_loadArr_step (ptrSlot := scanPtr) (dst := rVal2) (idx := vReg)
    (by decide) hv_p b8 ((rr8 vReg hv_p hv_v).trans hv7) hf_scP (hpsc8.symm ▸ by fits)
  obtain ⟨b9, rv9, rr9⟩ := hrest9
  have hrv9_2 : x9.regs rVal2 = x.mem (scB + v) :=
    (hpsc8 ▸ rv9).trans ((congrFun m8 _).trans hscv7)
  have hrv9 : x9.regs rVal = d + 1 :=
    (rr9 rVal (by decide) (by decide)).trans ((hpd7 ▸ rv8).trans hdv7)
  have hsc_br : ∃ y, ExecWithin w
      (.branch (.lt rVal2 rVal) (storeArr scanPtr vReg rVal) (ram[ rVal2 ← rVal2 ])) x9 y 7 ∧
      y.regs rBase = base ∧ (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal2 → y.regs i = x9.regs i) ∧
      y.mem (scB + v) = max (x.mem (scB + v)) (d + 1) ∧
      (∀ a, a ≠ scB + v → y.mem a = x7.mem a) := by
    by_cases hlt : x.mem (scB + v) < d + 1
    · have hpsc9 : x9.mem (base + scanPtr) = scB := m9.symm ▸ hpsc8
      obtain ⟨y, e10, b10, hrest10⟩ := exec_storeArr_step (ptrSlot := scanPtr) (idx := vReg)
        (src := rVal) hv_p (by decide) b9
        ((rr9 vReg hv_p hv_2).trans ((rr8 vReg hv_p hv_v).trans hv7))
        hrv9 hf_scP (hpsc9.symm ▸ by fits)
      obtain ⟨rr10, msc10, fm10⟩ := hrest10
      rw [hpsc9] at msc10 fm10
      exact ⟨y, (e10.branch_pos (Cond.holds_lt.mpr (hrv9_2.symm ▸ hrv9.symm ▸ hlt))).mono
        (by omega), b10, fun i hi _ => rr10 i hi,
        msc10.trans (Nat.max_eq_right (le_of_lt hlt)).symm,
        fun a ha => (fm10 a ha).trans ((congrFun m9 a).trans (congrFun m8 a))⟩
    · exact ⟨x9, ((exec_nop_step (w := w) rVal2 x9).branch_neg
          (by rwa [Cond.holds_lt, hrv9_2, hrv9])).mono (by omega), b9, fun _ _ _ => rfl,
        by rw [m9, m8, hscv7, max_eq_left (by omega)], fun _ _ => by rw [m9, m8]⟩
  obtain ⟨y, e10, by_, hrest10⟩ := hsc_br
  obtain ⟨rry, hscv_y, fmy⟩ := hrest10
  have hdv_y : y.mem (dB + v) = d + 1 := (fmy _ (hd.d_sc v hv_lt v hv_lt)).trans hdv7
  have hd_other u (hu : u < cap) (hne : u ≠ v) : y.mem (dB + u) = x.mem (dB + u) :=
    (fmy _ (hd.d_sc u hu v hv_lt)).trans ((hd7 u hu).trans (hd_oth6 u hu hne))
  have hsc_other u (hu : u < cap) (hne : u ≠ v) : y.mem (scB + u) = x.mem (scB + u) :=
    (fmy _ (by omega)).trans ((hsc7 u hu).trans (hsc6 u hu))
  have hpos_h_y : y.mem (pB + h) = d := (fmy _ (hd.sc_p v hv_lt h hh_lt).symm).trans
    ((hp7 h hh_lt).trans ((fm6 _ (hd.d_p v hv_lt h hh_lt).symm).trans
      ((fm4 _ (hd.p_adj h hh_lt _ hslot_lt)).trans mp2)))
  have hadj_new_y : y.mem (adjB + (v * betaScan + d)) = h + 1 :=
    (fmy _ (hd.sc_adj v hv_lt _ hslot_lt).symm).trans
      ((hadj7 _ hslot_lt).trans ((fm6 _ (hd.d_adj v hv_lt _ hslot_lt).symm).trans ma4))
  exact ⟨y, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq
      (e7.seq (e8.seq (e9.seq e10))))))))).mono (by omega), by_, fun i hi1 hi2 hi3 hi4 =>
      (rry i hi1 hi3).trans ((rr9 i hi1 hi3).trans ((rr8 i hi1 hi2).trans
        ((s7.regs i hi1 hi2 hi3 hi4).trans (hrr6 i hi1 hi2 hi3 hi4)))),
    hadj_old.add_slot hv_lt hh_lt hd_lt hend_h hinH_old hdv_y hd_other
      (hdv_y.symm ▸ hscv_y.symm ▸ le_max_right _ _)
      (hscv_y.symm ▸ max_le (hadj_old.scan_le v hv_lt) (Nat.succ_le_of_lt hd_lt))
      hsc_other hadj_new_y
      (fun t ht hne => (fmy _ (hd.sc_adj v hv_lt t ht).symm).trans
        ((hadj7 t ht).trans (hfm6 _ (hd.d_adj v hv_lt t ht).symm (by omega)
          (hd.p_adj h hh_lt t ht).symm)))
      hpos_h_y (fun k hk hne => (fmy _ (hd.sc_p v hv_lt k hk).symm).trans
        ((hp7 k hk).trans (hfm6 _ (hd.d_p v hv_lt k hk).symm (hd.p_adj k hk _ hslot_lt)
          (by omega)))),
    s7.act.of_eq (fmy _ ((hspec.hdrDisj (s := actCntSlot) (by simp)).sc v hv_lt))
      (fun i hi => fmy _ (hd.a_sc i (lt_of_lt_of_le hi s7.act.cnt_le) v hv_lt))
      (fun u hu => fmy _ (hd.ap_sc u hu v hv_lt))
      (fun u hu => (fmy _ (hd.d_sc u hu v hv_lt)).trans (hd7 u hu)),
    hdv_y, hscv_y, fun u hu hne => ⟨hd_other u hu hne, hsc_other u hu hne⟩,
    fun a h1' h2' h3' h4' h5' h6' h7' => (fmy a h5').trans ((s7.frame a h1' h6' h7').trans
      (hfm6 a h4' h3' h2'))⟩

/-- Execution, frame, and invariant preservation for `adjHRemSideCode`. -/
theorem exec_adjHRemSideCode
    {w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan v h dB pB adjB aB apB scB : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rVal3 ∧ vReg ≠ rVal4 ∧
      vReg ≠ rTmp1 ∧ vReg ≠ rBase ∧ vReg ≠ rZero ∧ vReg ≠ rOne)
    {endSelf inH : ℕ → ℕ} {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hh_reg : x.regs rH = h) (hbs_reg : x.regs rBetaScan = betaScan)
    (hh_lt : h < maxE)
    (hend_h : endSelf h = v) (hinH_old : inH h = 1)
    (hspec : AdjMemSpec w base degPtr posPtr adjPtr actPtr actPosPtr actCntSlot
      cap maxE betaScan dB pB adjB aB apB scB x.mem)
    (hadj_old : AdjSideInv cap maxE betaScan (fun t => x.mem (adjB + t)) (fun k => x.mem (pB + k))
      (fun u => x.mem (dB + u)) (fun u => x.mem (scB + u)) endSelf inH)
    (hact_old : ActInv cap (x.mem (base + actCntSlot)) (fun i => x.mem (aB + i))
      (fun u => x.mem (apB + u)) (fun u => x.mem (dB + u))) :
    ∃ y : Data 48,
      ExecWithin w (adjHRemSideCode degPtr posPtr adjPtr actPtr actPosPtr actCntSlot vReg) x y 78 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 → i ≠ rTmp1 →
        y.regs i = x.regs i) ∧
      AdjSideInv cap maxE betaScan (fun t => y.mem (adjB + t)) (fun k => y.mem (pB + k))
        (fun u => y.mem (dB + u)) (fun u => y.mem (scB + u)) endSelf (Function.update inH h 0) ∧
      ActInv cap (y.mem (base + actCntSlot)) (fun i => y.mem (aB + i))
        (fun u => y.mem (apB + u)) (fun u => y.mem (dB + u)) ∧
      1 ≤ x.mem (dB + v) ∧
      y.mem (dB + v) = x.mem (dB + v) - 1 ∧
      (∀ u < cap, u ≠ v → y.mem (dB + u) = x.mem (dB + u)) ∧
      (∀ q < x.mem (pB + h),
        y.mem (adjB + (v * betaScan + q)) = x.mem (adjB + (v * betaScan + q))) ∧
      (∀ a, a ≠ base + actCntSlot → a ≠ dB + v →
        (∀ k < maxE, a ≠ pB + k) → (∀ t < cap * betaScan, a ≠ adjB + t) →
        (∀ i < cap, a ≠ aB + i) → (∀ u < cap, a ≠ apB + u) → y.mem a = x.mem a) := by
  obtain ⟨hv_p, hv_v, hv_2, hv_3, hv_rest⟩ := hv_ne
  obtain ⟨hv_4, hv_t1, hv_b, hv_0, hv_1⟩ := hv_rest
  obtain ⟨hpd, hpp, hpadj, hpa, hpap⟩ := hspec.ptrs
  have hd := hspec.arrDisj
  have hfA := hspec.fitA
  obtain ⟨hv_lt, hp_lt_d, -⟩ := hend_h ▸ hadj_old.pos_valid h hh_lt hinH_old
  set d := x.mem (dB + v) with hd_def
  set p := x.mem (pB + h) with hp_def
  have hd_pos : 1 ≤ d := by omega
  have hd_le_b : d ≤ betaScan := hadj_old.deg_le v hv_lt
  set d' := d - 1 with hd'_def
  have hlast_slot_lt : v * betaScan + d' < cap * betaScan := by stride_omega
  have hp_slot_lt : v * betaScan + p < cap * betaScan := by stride_omega
  obtain ⟨hLast, wLast⟩ := hadj_old.adj_valid_wit hv_lt (p := d') (by omega)
  obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadArr_step (ptrSlot := degPtr) (dst := rVal) (idx := vReg)
    (by decide) hv_p hb hv_reg (hspec.fit_s degPtr (by simp)) (hpd.symm ▸ by fits [hfA.d])
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  have e2 := exec_subOne_step (w := w) (dst := rVal) (hpd ▸ rv1)
    ((rr1 rOne (by decide) (by decide)).trans h1) (by fits [hfA.b1])
  have hpd2 : (x1.set rVal d').mem (base + degPtr) = dB := m1.symm ▸ hpd
  obtain ⟨x3, e3, b3, hrest3⟩ := exec_storeArr_step (ptrSlot := degPtr) (idxVal := v) (val := d')
    (idx := vReg) (src := rVal) (x := x1.set rVal d') hv_p (by decide) (by wram_simp [b1])
    (by wram_simp [hv_v, rr1 vReg hv_p hv_v, hv_reg]) (by wram_simp)
    (hspec.fit_s degPtr (by simp)) (hpd2.symm ▸ by fits [hfA.d])
  obtain ⟨rr3, md3, fm3⟩ := hrest3
  rw [hpd2] at md3 fm3
  have hrr3 (i : Fin 48) (h1' : i ≠ rPtr) (h2' : i ≠ rVal) : x3.regs i = x.regs i := by
    rw [rr3 i h1']
    wram_simp [h2', rr1 i h1' h2']
  have hpp3 : x3.mem (base + posPtr) = pB :=
    (fm3 _ ((hspec.hdrDisj (s := posPtr) (by simp)).d v hv_lt)).trans (m1.symm ▸ hpp)
  obtain ⟨x4, e4, m4, hrest4⟩ := exec_loadArr_step (ptrSlot := posPtr) (dst := rVal2) (idx := rH)
    (by decide) (by decide) b3 ((hrr3 rH (by decide) (by decide)).trans hh_reg)
    (hspec.fit_s posPtr (by simp)) (hpp3.symm ▸ by fits [hfA.p])
  obtain ⟨b4, rv4, rr4⟩ := hrest4
  have hrv4_2 : x4.regs rVal2 = p :=
    (hpp3 ▸ rv4).trans ((fm3 _ (hd.d_p v hv_lt h hh_lt).symm).trans (congrFun m1 _))
  have hrv4 : x4.regs rVal = d' :=
    (rr4 rVal (by decide) (by decide)).trans ((rr3 rVal (by decide)).trans (by wram_simp))
  let x5 := (x4.set rVal3 (v * betaScan)).set rTmp1 (v * betaScan + d')
  have e5 := exec_mulAdd_step (w := w) (dst1 := rVal3) (dst2 := rTmp1)
    ((rr4 vReg hv_p hv_2).trans ((hrr3 vReg hv_p hv_v).trans hv_reg))
    ((rr4 rBetaScan (by decide) (by decide)).trans
      ((hrr3 rBetaScan (by decide) (by decide)).trans hbs_reg))
    hrv4 (by decide) (by fits [hfA.adj])
  have hpadj5 : x5.mem (base + adjPtr) = adjB :=
    m4.symm ▸ (fm3 _ ((hspec.hdrDisj (s := adjPtr) (by simp)).d v hv_lt)).trans
      ((congrFun m1 _).trans hpadj)
  obtain ⟨x6, e6, m6, hrest6⟩ := exec_loadArr_step (ptrSlot := adjPtr) (idxVal := v * betaScan + d')
    (dst := rVal4) (idx := rTmp1) (x := x5) (by decide) (by decide) (by wram_simp [x5, b4])
    (by wram_simp [x5]) (hspec.fit_s adjPtr (by simp)) (hpadj5.symm ▸ by fits [hfA.adj])
  obtain ⟨b6, rv6, rr6⟩ := hrest6
  have hrv6 : x6.regs rVal4 = hLast + 1 := (hpadj5 ▸ rv6).trans ((congrFun m4 _).trans
    ((fm3 _ (hd.d_adj v hv_lt _ hlast_slot_lt).symm).trans ((congrFun m1 _).trans wLast.adj_eq)))
  have hrv2_6 : x6.regs rVal2 = p :=
    (rr6 rVal2 (by decide) (by decide)).trans (by wram_simp [x5, hrv4_2])
  have e7 : ExecWithin w (ram[ rTmp1 ← rVal3 + rVal2 ] : Code .standard 48) x6
      (x6.set rTmp1 (v * betaScan + p)) 1 := WP.execWithin (by
    wram_exec [(rr6 rVal3 (by decide) (by decide)).trans
        (by wram_simp [x5] : x5.regs rVal3 = v * betaScan),
      hrv2_6, (by fits [hfA.adj] : Fits w (v * betaScan + p))]
    rfl)
  have hpadj7 : (x6.set rTmp1 (v * betaScan + p)).mem (base + adjPtr) = adjB :=
    (congrFun m6 _).trans hpadj5
  obtain ⟨x8, e8, b8, hrest8⟩ := exec_storeArr_step (ptrSlot := adjPtr) (idxVal := v * betaScan + p)
    (val := hLast + 1) (idx := rTmp1) (src := rVal4) (x := x6.set rTmp1 (v * betaScan + p))
    (by decide) (by decide) (by wram_simp [b6]) (by wram_simp) (by wram_simp [hrv6])
    (hspec.fit_s adjPtr (by simp)) (hpadj7.symm ▸ by fits [hfA.adj])
  obtain ⟨rr8, ma8, fm8⟩ := hrest8
  rw [hpadj7] at ma8 fm8
  have hrr8 (i : Fin 48) (h1' : i ≠ rPtr) (h2' : i ≠ rVal) (h3' : i ≠ rVal2) (h4' : i ≠ rVal3)
      (h5' : i ≠ rVal4) (h6' : i ≠ rTmp1) : x8.regs i = x.regs i := by
    rw [rr8 i h1']
    wram_simp [h6', rr6 i h1' h5', x5, h4', rr4 i h1' h3', hrr3 i h1' h2']
  have hpp8 : x8.mem (base + posPtr) = pB :=
    (fm8 _ ((hspec.hdrDisj (s := posPtr) (by simp)).adj _ hp_slot_lt)).trans
      ((congrFun m6 _).trans ((congrFun m4 _).trans hpp3))
  obtain ⟨_, x10, e9, e10, hrest10⟩ := exec_subOne_storeArr_step (w := w)
    (base := base) (ptrSlot := posPtr) (v := hLast) (val := p) (idx := rVal4) (idxSrc := rVal4)
    (valReg := rVal2) (x := x8) (by decide) (by decide) (by decide) (by decide) b8
    ((rr8 rVal4 (by decide)).trans (by wram_simp [hrv6]))
    ((hrr8 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((rr8 rVal2 (by decide)).trans (by wram_simp [hrv2_6])) (hspec.fit_s posPtr (by simp))
    (hpp8.symm ▸ by fits [hfA.p, wLast.h_lt])
  obtain ⟨b10, -, rr910, mp10, fm10⟩ := hrest10
  rw [hpp8] at mp10 fm10
  have hfm10 a (h1' : a ≠ dB + v) (h2' : a ≠ adjB + (v * betaScan + p)) (h3' : a ≠ pB + hLast) :
      x10.mem a = x.mem a :=
    (fm10 a h3').trans ((fm8 a h2').trans ((congrFun m6 a).trans ((congrFun m4 a).trans
      ((fm3 a h1').trans (congrFun m1 a)))))
  have hrr10 (i : Fin 48) (h1' : i ≠ rPtr) (h2' : i ≠ rVal) (h3' : i ≠ rVal2) (h4' : i ≠ rVal3)
      (h5' : i ≠ rVal4) (h6' : i ≠ rTmp1) : x10.regs i = x.regs i :=
    (rr910 i h1' h5').trans (hrr8 i h1' h2' h3' h4' h5' h6')
  have hrv10 : x10.regs rVal = d' := by
    rw [rr910 rVal (by decide) (by decide), rr8 rVal (by decide)]
    wram_simp [rr6 rVal (by decide) (by decide), x5, hrv4]
  have hdv10 : x10.mem (dB + v) = d' :=
    (fm10 _ (hd.d_p v hv_lt hLast wLast.h_lt)).trans
      ((fm8 _ (hd.d_adj v hv_lt _ hp_slot_lt)).trans
        ((congrFun m6 _).trans ((congrFun m4 _).trans md3)))
  obtain ⟨hhs10, ha10, hap10, hsc10, hd_oth10⟩ :=
    hspec.eq_of_frame3 hv_lt hp_slot_lt wLast.h_lt hfm10
  obtain ⟨y, s11⟩ := exec_adjH_actBranch false hspec
    ⟨hv_p, hv_v, hv_2, hv_3, hv_b, hv_1⟩ (fun _ => hv_0)
    b10 (fun _ => (hrr10 rZero (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans h0)
    ((hrr10 rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
    ((hrr10 vReg hv_p hv_v hv_2 hv_3 hv_4 hv_t1).trans hv_reg)
    hv_lt hrv10 hdv10 ⟨hd_pos, rfl⟩ rfl hact_old (hhs10 actCntSlot (by simp)) ha10 hap10 hd_oth10
    ((hhs10 actPtr (by simp)).trans hpa) ((hhs10 actPosPtr (by simp)).trans hpap)
  have e11 := s11.exec
  simp only [Bool.false_eq_true, ↓reduceIte] at e11
  obtain ⟨-, hd_eq10, hsc_eq10, hp_eq10, hadj_eq10⟩ := hspec.eq_of_actFrame s11.frame
  have hdv_y : y.mem (dB + v) = d' := (hd_eq10 v hv_lt).trans hdv10
  have hd_other u (hu : u < cap) (hne : u ≠ v) : y.mem (dB + u) = x.mem (dB + u) :=
    (hd_eq10 u hu).trans (hd_oth10 u hu hne)
  have hadj_other t (ht : t < cap * betaScan) (hne : t ≠ v * betaScan + p) :
      y.mem (adjB + t) = x.mem (adjB + t) :=
    (hadj_eq10 t ht).trans (hfm10 _ (hd.d_adj v hv_lt t ht).symm (by omega)
      (hd.p_adj hLast wLast.h_lt t ht).symm)
  have hpos_other k (hk : k < maxE) (hne : k ≠ hLast) : y.mem (pB + k) = x.mem (pB + k) :=
    (hp_eq10 k hk).trans
      (hfm10 _ (hd.d_p v hv_lt k hk).symm (hd.p_adj k hk _ hp_slot_lt) (by omega))
  exact ⟨y, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq
      (e9.seq (e10.seq e11)))))))))).mono (by omega), s11.base_eq, fun i hi1 hi2 hi3 hi4 hi5 hi6 =>
      (s11.regs i hi1 hi2 hi3 hi4).trans (hrr10 i hi1 hi2 hi3 hi4 hi5 hi6),
    hadj_old.rem_slot hh_lt hend_h hinH_old wLast.adj_eq hdv_y hd_other
      (fun u hu => (hsc_eq10 u hu).trans (hsc10 u hu))
      ((hadj_eq10 _ hp_slot_lt).trans
        ((fm10 _ (hd.p_adj hLast wLast.h_lt _ hp_slot_lt).symm).trans ma8))
      hadj_other ((hp_eq10 hLast wLast.h_lt).trans mp10) hpos_other,
    s11.act.of_eq rfl (fun _ _ => rfl) (fun _ _ => rfl) hd_eq10,
    hd_pos, hdv_y, hd_other, fun q hq => hadj_other _ (by omega) (by omega),
    fun a h1' h2' h3' h4' h5' h6' =>
      (s11.frame a h1' h5' h6').trans (hfm10 a h2' (h4' _ hp_slot_lt) (h3' hLast wLast.h_lt))⟩

private theorem mk_adjSideInv {cap maxE bs adjB posB degB scB endB inHB : ℕ} {mem : ℕ → ℕ}
    (hdeg : ∀ u : Fin cap, mem (degB + u.val) ≤ bs)
    (hsg : ∀ u : Fin cap, mem (degB + u.val) ≤ mem (scB + u.val))
    (hsl : ∀ u : Fin cap, mem (scB + u.val) ≤ bs)
    (hadj : ∀ u : Fin cap, ∀ p < mem (degB + u.val),
      ∃ h : Fin maxE, mem (adjB + u.val * bs + p) = h.val + 1 ∧
        mem (inHB + h.val) = 1 ∧ mem (endB + h.val) = u.val ∧ mem (posB + h.val) = p)
    (hpos : ∀ h : Fin maxE, mem (inHB + h.val) = 1 →
      mem (endB + h.val) < cap ∧ mem (posB + h.val) < mem (degB + mem (endB + h.val)) ∧
        mem (adjB + mem (endB + h.val) * bs + mem (posB + h.val)) = h.val + 1) :
    AdjSideInv cap maxE bs (fun t => mem (adjB + t)) (fun k => mem (posB + k))
      (fun u => mem (degB + u)) (fun u => mem (scB + u))
      (fun k => mem (endB + k)) (fun k => mem (inHB + k)) where
  deg_le u hu := hdeg ⟨u, hu⟩
  scan_ge u hu := hsg ⟨u, hu⟩
  scan_le u hu := hsl ⟨u, hu⟩
  adj_valid u hu p hlt := by
    obtain ⟨h, ha, hi, he, hp'⟩ := hadj ⟨u, hu⟩ p hlt
    exact ⟨h.val, h.isLt, by simpa only [Nat.add_assoc] using ha, hi, he, hp'⟩
  pos_valid h hh hi := by
    obtain ⟨he, hp1, hp2⟩ := hpos ⟨h, hh⟩ hi
    exact ⟨he, hp1, by simpa only [Nat.add_assoc] using hp2⟩

/-- Extract the left-side `ActInv` from `SubgraphInv`. -/
theorem SubgraphInv.actLeft {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    ActInv P.nL (mem (base + sActLCnt)) (fun i => mem (aActL P base + i))
      (fun u => mem (aActLPos P base + u)) (fun u => mem (aDegHL P base + u)) where
  cnt_le := hs.actLCnt_le
  act_valid i hi := by
    obtain ⟨u, h1, h2, h3⟩ := hs.actL_valid i hi
    exact ⟨h1.symm ▸ u.isLt, h1.symm ▸ h2, h1.symm ▸ h3⟩
  pos_valid u hu := hs.actLPos_valid ⟨u, hu⟩

/-- Extract the right-side `ActInv` from `SubgraphInv`. -/
theorem SubgraphInv.actRight {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    ActInv P.nR (mem (base + sActRCnt)) (fun i => mem (aActR P base + i))
      (fun v => mem (aActRPos P base + v)) (fun v => mem (aDegHR P base + v)) where
  cnt_le := hs.actRCnt_le
  act_valid i hi := by
    obtain ⟨v, h1, h2, h3⟩ := hs.actR_valid i hi
    exact ⟨h1.symm ▸ v.isLt, h1.symm ▸ h2, h1.symm ▸ h3⟩
  pos_valid v hv := hs.actRPos_valid ⟨v, hv⟩

/-- Extract the left overfull work-stack invariant from `SubgraphInv`. -/
theorem SubgraphInv.ovLStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nL (mem (base + sOvLLen)) (fun i => mem (aOvStackL P base + i))
      (fun u => mem (aInOvL P base + u)) :=
  ⟨hs.ovLLen_le, hs.ovL_mem, hs.ovL_nodup, fun u hu => hs.inOvL_iff ⟨u, hu⟩⟩

/-- Extract the right overfull work-stack invariant from `SubgraphInv`. -/
theorem SubgraphInv.ovRStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nR (mem (base + sOvRLen)) (fun i => mem (aOvStackR P base + i))
      (fun v => mem (aInOvR P base + v)) :=
  ⟨hs.ovRLen_le, hs.ovR_mem, hs.ovR_nodup, fun v hv => hs.inOvR_iff ⟨v, hv⟩⟩

/-- Extract the left lazy-scan work-stack invariant from `SubgraphInv`. -/
theorem SubgraphInv.scLStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nL (mem (base + sScLLen)) (fun i => mem (aScStackL P base + i))
      (fun u => mem (aInScL P base + u)) :=
  ⟨hs.scLLen_le, hs.scL_mem, hs.scL_nodup, fun u hu => hs.inScL_iff ⟨u, hu⟩⟩

/-- Extract the right lazy-scan work-stack invariant from `SubgraphInv`. -/
theorem SubgraphInv.scRStack {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) :
    StackInv P.nR (mem (base + sScRLen)) (fun i => mem (aScStackR P base + i))
      (fun v => mem (aInScR P base + v)) :=
  ⟨hs.scRLen_le, hs.scR_mem, hs.scR_nodup, fun v hv => hs.inScR_iff ⟨v, hv⟩⟩

/-- Extract the left (`isLeft = true`) or right (`isLeft = false`) `AdjSideInv` from
`SubgraphInv`. -/
theorem SubgraphInv.adjSide (isLeft : Bool) {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) (hp : PoolInv P base mem) :
    AdjSideInv (if isLeft then P.nL else P.nR) P.maxEdges P.betaScan
      (fun t => mem ((if isLeft then aAdjHL P base else aAdjHR P base) + t))
      (fun k => mem ((if isLeft then aPosHL P base else aPosHR P base) + k))
      (fun u => mem ((if isLeft then aDegHL P base else aDegHR P base) + u))
      (fun u => mem ((if isLeft then aScanDegL P base else aScanDegR P base) + u))
      (fun k => mem ((if isLeft then aUEnd P base else aVEnd P base) + k))
      (fun k => mem (aInH P base + k)) := by
  cases isLeft
  · exact mk_adjSideInv hs.degHR_le hs.scanDegR_ge hs.scanDegR_le hs.adjHR_valid fun h hi =>
      ⟨(hp.ends_lt h (hs.inH_alive h hi)).2, (hs.posHR_valid h hi).1, (hs.posHR_valid h hi).2⟩
  · exact mk_adjSideInv hs.degHL_le hs.scanDegL_ge hs.scanDegL_le hs.adjHL_valid fun h hi =>
      ⟨(hp.ends_lt h (hs.inH_alive h hi)).1, (hs.posHL_valid h hi).1, (hs.posHL_valid h hi).2⟩

attribute [local wram_arith]
  sOvLLen sOvRLen sScLLen sScRLen aLeftBase aRightBase aAdjHL
  aOvStackL aInOvL aScStackL aInScL aOvStackR aInOvR aScStackR aInScR

/-- Transport any of the four EDCS work-stack invariants across memories agreeing on that stack's
length slot and stack/flag region. -/
theorem edcs_stackInv_of_eq (isOv isLeft : Bool) {P : Params} {base : ℕ} {mx ms : ℕ → ℕ}
    (hs : SubgraphInv P base mx)
    (hreg_eq : ∀ a, (base + (if isOv then (if isLeft then sOvLLen else sOvRLen)
        else (if isLeft then sScLLen else sScRLen)) = a ∨
      ((if isOv then (if isLeft then aOvStackL P base else aOvStackR P base)
        else (if isLeft then aScStackL P base else aScStackR P base)) ≤ a ∧
        a < (if isOv then (if isLeft then aScStackL P base else aScStackR P base)
          else (if isLeft then aRightBase P base else aAdjHL P base)))) → ms a = mx a) :
    StackInv (if isLeft then P.nL else P.nR)
      (ms (base + if isOv then (if isLeft then sOvLLen else sOvRLen)
        else (if isLeft then sScLLen else sScRLen)))
      (fun i => ms ((if isOv then (if isLeft then aOvStackL P base else aOvStackR P base)
        else (if isLeft then aScStackL P base else aScStackR P base)) + i))
      (fun w' => ms ((if isOv then (if isLeft then aInOvL P base else aInOvR P base)
        else (if isLeft then aInScL P base else aInScR P base)) + w')) := by
  have _ := hs.ovLLen_le
  have _ := hs.ovRLen_le
  have _ := hs.scLLen_le
  have _ := hs.scRLen_le
  cases isOv <;> cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq ⊢
  · exact hs.scRStack.of_eq (hreg_eq _ (Or.inl rfl))
      (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))
  · exact hs.scLStack.of_eq (hreg_eq _ (Or.inl rfl))
      (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))
  · exact hs.ovRStack.of_eq (hreg_eq _ (Or.inl rfl))
      (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))
  · exact hs.ovLStack.of_eq (hreg_eq _ (Or.inl rfl))
      (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))

/-- Reassemble `SubgraphInv` from its decomposed `AdjSideInv`, `ActInv`, and `StackInv` parts. -/
theorem SubgraphInv.of_parts {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hbool : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 0 ∨ mem (aInH P base + h.val) = 1)
    (hal : ∀ h : Fin P.maxEdges, mem (aInH P base + h.val) = 1 → mem (aAlive P base + h.val) = 1)
    (hnum : mem (base + sNumH) = (Finset.univ.filter fun h : Fin P.maxEdges =>
      mem (aInH P base + h.val) = 1).card)
    (hL : AdjSideInv P.nL P.maxEdges P.betaScan (fun t => mem (aAdjHL P base + t))
      (fun k => mem (aPosHL P base + k)) (fun u => mem (aDegHL P base + u))
      (fun u => mem (aScanDegL P base + u)) (fun k => mem (aUEnd P base + k))
      (fun k => mem (aInH P base + k)))
    (hR : AdjSideInv P.nR P.maxEdges P.betaScan (fun t => mem (aAdjHR P base + t))
      (fun k => mem (aPosHR P base + k)) (fun v => mem (aDegHR P base + v))
      (fun v => mem (aScanDegR P base + v)) (fun k => mem (aVEnd P base + k))
      (fun k => mem (aInH P base + k)))
    (haL : ActInv P.nL (mem (base + sActLCnt)) (fun i => mem (aActL P base + i))
      (fun u => mem (aActLPos P base + u)) (fun u => mem (aDegHL P base + u)))
    (haR : ActInv P.nR (mem (base + sActRCnt)) (fun i => mem (aActR P base + i))
      (fun v => mem (aActRPos P base + v)) (fun v => mem (aDegHR P base + v)))
    (hoL : StackInv P.nL (mem (base + sOvLLen)) (fun i => mem (aOvStackL P base + i))
      (fun u => mem (aInOvL P base + u)))
    (hoR : StackInv P.nR (mem (base + sOvRLen)) (fun i => mem (aOvStackR P base + i))
      (fun v => mem (aInOvR P base + v)))
    (hsL : StackInv P.nL (mem (base + sScLLen)) (fun i => mem (aScStackL P base + i))
      (fun u => mem (aInScL P base + u)))
    (hsR : StackInv P.nR (mem (base + sScRLen)) (fun i => mem (aScStackR P base + i))
      (fun v => mem (aInScR P base + v))) :
    SubgraphInv P base mem :=
  ⟨hbool, hal, hnum, fun u => hL.deg_le u.val u.isLt, fun v => hR.deg_le v.val v.isLt,
   fun u => hL.scan_ge u.val u.isLt, fun u => hL.scan_le u.val u.isLt,
   fun v => hR.scan_ge v.val v.isLt, fun v => hR.scan_le v.val v.isLt,
   fun u p hp => (hL.adj_valid_wit u.isLt hp).elim fun h wh =>
     ⟨⟨h, wh.h_lt⟩, by simpa only [Nat.add_assoc] using wh.adj_eq, wh.inH_eq, wh.end_eq, wh.pos_eq⟩,
   fun h hh => match hL.pos_valid h.val h.isLt hh with
     | ⟨_, hp1, hp2⟩ => ⟨hp1, by simpa only [Nat.add_assoc] using hp2⟩,
   fun v p hp => (hR.adj_valid_wit v.isLt hp).elim fun h wh =>
     ⟨⟨h, wh.h_lt⟩, by simpa only [Nat.add_assoc] using wh.adj_eq, wh.inH_eq, wh.end_eq, wh.pos_eq⟩,
   fun h hh => match hR.pos_valid h.val h.isLt hh with
     | ⟨_, hp1, hp2⟩ => ⟨hp1, by simpa only [Nat.add_assoc] using hp2⟩,
   haL.cnt_le, fun i hi => match haL.act_valid i hi with | ⟨h1, h2, h3⟩ => ⟨⟨_, h1⟩, rfl, h2, h3⟩,
   fun u => haL.pos_valid u.val u.isLt,
   haR.cnt_le, fun j hj => match haR.act_valid j hj with | ⟨h1, h2, h3⟩ => ⟨⟨_, h1⟩, rfl, h2, h3⟩,
   fun v => haR.pos_valid v.val v.isLt,
   hoL.len_le, hoL.mem_valid, hoL.nodup, fun u => hoL.flag_iff u.val u.isLt,
   hoR.len_le, hoR.mem_valid, hoR.nodup, fun v => hoR.flag_iff v.val v.isLt,
   hsL.len_le, hsL.mem_valid, hsL.nodup, fun u => hsL.flag_iff u.val u.isLt,
   hsR.len_le, hsR.mem_valid, hsR.nodup, fun v => hsR.flag_iff v.val v.isLt⟩

/-- Execution, frame, and stack invariant preservation for `maybePushScCode`. -/
theorem exec_maybePushScCode
    {w base scanPtr degPtr flagPtr stackPtr lenSlot cap v gamma scB dB fB sB : ℕ}
    {vReg : Fin 48}
    (hv_ne : vReg ≠ rPtr ∧ vReg ≠ rVal ∧ vReg ≠ rVal2 ∧ vReg ≠ rBase ∧ vReg ≠ rZero ∧
      vReg ≠ rOne)
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hv_reg : x.regs vReg = v) (hg_reg : x.regs rGamma = gamma) (hv_lt : v < cap)
    (hptrs : x.mem (base + scanPtr) = scB ∧ x.mem (base + degPtr) = dB ∧
      x.mem (base + flagPtr) = fB ∧ x.mem (base + stackPtr) = sB)
    (hdisj_sf : ∀ a b, a < cap → b < cap → sB + a ≠ fB + b)
    (hdisj_len : ∀ a < cap, base + lenSlot ≠ sB + a ∧ base + lenSlot ≠ fB + a)
    (hdisj_ptrs : ∀ a < cap, base + flagPtr ≠ fB + a ∧ base + stackPtr ≠ fB + a ∧
      base + flagPtr ≠ sB + a ∧ base + stackPtr ≠ sB + a ∧
      base + lenSlot ≠ base + flagPtr ∧ base + lenSlot ≠ base + stackPtr)
    (hs : StackInv cap (x.mem (base + lenSlot)) (fun i => x.mem (sB + i)) (fun u => x.mem (fB + u)))
    (hfit_s : Fits w (base + scanPtr) ∧ Fits w (base + degPtr) ∧ Fits w (base + flagPtr) ∧
      Fits w (base + stackPtr) ∧ Fits w (base + lenSlot))
    (hfit_a : Fits w (scB + cap) ∧ Fits w (dB + cap) ∧ Fits w (fB + cap) ∧ Fits w (sB + cap))
    (hfit_diff : Fits w (x.mem (scB + v) - x.mem (dB + v))) :
    ∃ y : Data 48,
      ExecWithin w (maybePushScCode scanPtr degPtr flagPtr stackPtr lenSlot vReg) x y 40 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → y.regs i = x.regs i) ∧
      StackInv cap (y.mem (base + lenSlot)) (fun i => y.mem (sB + i)) (fun u => y.mem (fB + u)) ∧
      (gamma < x.mem (scB + v) - x.mem (dB + v) → y.mem (fB + v) = 1) ∧
      (x.mem (fB + v) = 1 → y.mem (fB + v) = 1) ∧
      y.mem (base + lenSlot) ≤ x.mem (base + lenSlot) + 1 ∧
      (∀ a, a ≠ base + lenSlot → a ≠ fB + v → (∀ i < cap, a ≠ sB + i) →
        y.mem a = x.mem a) := by
  obtain ⟨hv_p, hv_v, hv_2, hv_rest⟩ := hv_ne
  obtain ⟨hv_b, hv_0, hv_1⟩ := hv_rest
  obtain ⟨hpsc, hpd, hpf, hps⟩ := hptrs
  obtain ⟨hf_sc, hf_d, hf_f, hf_s, hf_l⟩ := hfit_s
  obtain ⟨ha_sc, ha_d, ha_f, ha_s⟩ := hfit_a
  obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadArr_step (ptrSlot := scanPtr) (dst := rVal) (idx := vReg)
    (by decide) hv_p hb hv_reg hf_sc (hpsc.symm ▸ by fits)
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  have hpd1 : x1.mem (base + degPtr) = dB := m1.symm ▸ hpd
  obtain ⟨x2, e2, m2, hrest2⟩ := exec_loadArr_step (ptrSlot := degPtr) (dst := rVal2) (idx := vReg)
    (by decide) hv_p b1 ((rr1 vReg hv_p hv_v).trans hv_reg) hf_d (hpd1.symm ▸ by fits)
  obtain ⟨b2, rv2, rr2⟩ := hrest2
  let x3 := x2.set rVal (x.mem (scB + v) - x.mem (dB + v))
  have e3 : ExecWithin w (ram[ rVal ← rVal - rVal2 ] : Code .standard 48) x2 x3 1 :=
    WP.execWithin (by
      wram_exec [(rr2 rVal (by decide) (by decide)).trans (hpsc ▸ rv1),
        (hpd1 ▸ rv2).trans (congrFun m1 _), hfit_diff]
      rfl)
  have hrr3 i (a : i ≠ rPtr) (b : i ≠ rVal) (c : i ≠ rVal2) : x3.regs i = x.regs i :=
    (by wram_simp [x3, b] : x3.regs i = x2.regs i).trans ((rr2 i a c).trans (rr1 i a b))
  have hg3 : x3.regs rGamma = gamma :=
    (hrr3 rGamma (by decide) (by decide) (by decide)).trans hg_reg
  have hm3 : x3.mem = x.mem := m2.trans m1
  by_cases hgt : gamma < x.mem (scB + v) - x.mem (dB + v)
  · have hc : (Cond.lt rGamma rVal).Holds x3 := by
      rw [Cond.holds_lt, hg3]
      simpa [x3] using hgt
    obtain ⟨y, e4, by_, rry, hrest4⟩ := exec_pushStackCode (w := w) (base := base)
      (flagPtrSlot := flagPtr) (stackPtrSlot := stackPtr) (lenSlot := lenSlot) (cap := cap) (v := v)
      (sBase := sB) (fBase := fB) (vReg := vReg) ⟨hv_p, hv_v, hv_b, hv_0, hv_1⟩
      (by wram_simp [x3, b2]) ((hrr3 rZero (by decide) (by decide) (by decide)).trans h0)
      ((hrr3 rOne (by decide) (by decide) (by decide)).trans h1)
      ((hrr3 vReg hv_p hv_v hv_2).trans hv_reg) hv_lt (hm3 ▸ hps) (hm3 ▸ hpf)
      hdisj_sf hdisj_len hdisj_ptrs (hm3 ▸ hs) ⟨hf_f, hf_s, hf_l⟩ ⟨ha_f, ha_s⟩
    obtain ⟨hsy, hfv1, hlen_le, fmy⟩ := hrest4
    rw [hm3] at hlen_le fmy
    exact ⟨y, (e1.seq (e2.seq (e3.seq (e4.branch_pos hc)))).mono (by omega), by_,
      fun i hi1 hi2 hi3 => (rry i hi1 hi2).trans (hrr3 i hi1 hi2 hi3),
      hsy, fun _ => hfv1, fun _ => hfv1, hlen_le, fmy⟩
  · have hnc : ¬(Cond.lt rGamma rVal).Holds x3 := by
      rw [Cond.holds_lt, hg3]
      simpa [x3] using hgt
    exact ⟨x3, (e1.seq (e2.seq (e3.seq ((exec_nop_step rVal x3).branch_neg hnc)))).mono
      (by omega), by wram_simp [x3, b2], hrr3, hm3 ▸ hs, fun hc => absurd hc hgt,
      fun h1' => hm3 ▸ h1', hm3 ▸ Nat.le_succ _, fun _ _ _ _ => congrFun hm3 _⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
