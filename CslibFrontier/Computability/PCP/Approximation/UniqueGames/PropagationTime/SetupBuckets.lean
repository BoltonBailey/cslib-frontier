/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.UniqueGames.PropagationTime.Layout
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# Phase 1–2 symbolic execution: header setup, `slots` scan, and incidence-list construction

This internal module defines and certifies `setupCode` (header loading, `slots g` scan over input
edges, and workspace base-address computation) and `bucketsLoop` (reverse-order linked
incidence-list construction matching `buckets (slots g) g.edges = adj g`).

## Main definitions

* `Cslib.Complexity.UniqueGames.Propagation.setupCode`: header, `slots`, and layout setup code.
* `Cslib.Complexity.UniqueGames.Propagation.bucketsLoop`: incidence-list construction loop.

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.slotsSetup_spec`: `ExecWithin` specification for
  `setupCode` establishing `ConstRegs` and `InputAt` with zeroed workspace above `headBase g`.
* `Cslib.Complexity.UniqueGames.Propagation.bucketsLoop_spec`: `ExecWithin` specification for
  `bucketsLoop` establishing `BucketsAt g` while preserving zeroed workspace from `visBase g` up.
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded Cslib.WordRAM Cslib.WordRAM.Block Reg

private def initSetupCode : Code .standard 34 := ram[
  rZero ← #0;
  rOne ← #1;
  rTwo ← #2;
  rL ← *rOne;
  rStride ← rL + rTwo;
  rN ← *rTwo;
  rTmp1 ← #3;
  rE ← *rTmp1;
  rEdgeBase ← #4;
  rOuterIdx ← rZero ]

private def slotsBody : Code .standard 34 := ram[
  rTmp1 ← rOuterIdx * rStride;
  rTmp1 ← rEdgeBase + rTmp1;
  rSrc ← *rTmp1;
  rTmp2 ← rTmp1 + rOne;
  rDst ← *rTmp2;
  rTmp3 ← rSrc + rOne;
  if rN < rTmp3 then [ rN ← rTmp3 ] else [ rN ← rN ];
  rTmp3 ← rDst + rOne;
  if rN < rTmp3 then [ rN ← rTmp3 ] else [ rN ← rN ];
  rOuterIdx ← rOuterIdx + rOne ]

private def slotsLoop : Code .standard 34 :=
  .loop (.lt rOuterIdx rE) slotsBody

private def layoutSetupA : Code .standard 34 := ram[
  rHeadBase ← *rZero;
  rHeadBase ← rHeadBase + rOne;
  rNodeBase ← rHeadBase + rN;
  rTmp1 ← #4;
  rTmp1 ← rTmp1 * rE;
  rVisBase ← rNodeBase + rTmp1;
  rTabBase ← rVisBase + rN ]

private def layoutSetupB : Code .standard 34 := ram[
  rTmp1 ← rN * rL;
  rCandBase ← rTabBase + rTmp1;
  rInvBase ← rCandBase + rL;
  rStackBase ← rInvBase + rL;
  rCompBase ← rStackBase + rN;
  outBase ← rCompBase + rN;
  rNodeFree ← rNodeBase;
  rOuterIdx ← rZero ]

private def layoutSetupCode : Code .standard 34 := ram[
  ⟪layoutSetupA⟫;
  ⟪layoutSetupB⟫ ]

/-- Phase 1 setup block: initialize constants, scan edges for `slots g`, and compute layout
bases. -/
def setupCode : Code .standard 34 := ram[
  ⟪initSetupCode⟫;
  ⟪slotsLoop⟫;
  ⟪layoutSetupCode⟫ ]

private def prependToSlot (slotReg : Fin 34) : Code .standard 34 := ram[
  rTmp3 ← rHeadBase + slotReg;
  rTmp4 ← *rTmp3;
  *rNodeFree ← rEdgeIdx;
  rTmp5 ← rNodeFree + rOne;
  *rTmp5 ← rTmp4;
  *rTmp3 ← rNodeFree;
  rNodeFree ← rNodeFree + rTwo ]

private def bucketsHead : Code .standard 34 := ram[
  rEdgeIdx ← rE - rOne;
  rEdgeIdx ← rEdgeIdx - rOuterIdx;
  rTmp1 ← rEdgeIdx * rStride;
  rTmp1 ← rEdgeBase + rTmp1;
  rSrc ← *rTmp1;
  rTmp2 ← rTmp1 + rOne;
  rDst ← *rTmp2 ]

private def bucketsBody : Code .standard 34 := ram[
  ⟪bucketsHead⟫;
  ⟪prependToSlot rSrc⟫;
  if rSrc = rDst then [ rOuterIdx ← rOuterIdx ] else [ ⟪prependToSlot rDst⟫ ];
  rOuterIdx ← rOuterIdx + rOne ]

/-- Phase 2 loop building per-slot linked incidence lists in `[headBase g, visBase g)`. -/
def bucketsLoop : Code .standard 34 :=
  .loop (.lt rOuterIdx rE) bucketsBody

private def slotsPrefix {C : Type} (g : Graph C) (k : ℕ) : ℕ :=
  (g.edges.take k).foldl (fun n e => max n (max e.src e.dst + 1)) g.vertices

private theorem slotsPrefix_succ {C : Type} (g : Graph C) {k : ℕ} (hk : k < g.edges.length) :
    slotsPrefix g (k + 1) =
      max (slotsPrefix g k) (max g.edges[k].src g.edges[k].dst + 1) := by
  rw [slotsPrefix, List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  rfl

private theorem initSetup_spec {L w : ℕ} (g : Graph (Fin L → Fin L))
    (hinp : InputAt g (Data.init (encode g) : Data 34).mem) (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w initSetupCode (Data.init (encode g)) y 10 ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rL = L ∧
      y.regs rStride = L + 2 ∧ y.regs rN = g.vertices ∧ y.regs rE = g.edges.length ∧
      y.regs rEdgeBase = 4 ∧ y.regs rOuterIdx = 0 ∧
      y.mem = (Data.init (encode g) : Data 34).mem := by
  have htop := fits_top hw le_rfl
  wram_exec * [initSetupCode, Data.init_regs]
  wram_simp

private theorem layoutSetupA_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) (x : Data 34)
    (hz0 : x.regs rZero = 0) (hz1 : x.regs rOne = 1) (hz2 : x.regs rTwo = 2)
    (hzL : x.regs rL = L) (hzSt : x.regs rStride = L + 2) (hzN : x.regs rN = slots g)
    (hzE : x.regs rE = g.edges.length) (hzEB : x.regs rEdgeBase = 4)
    (hm0 : x.mem 0 = 3 + g.edges.length * (L + 2)) (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w layoutSetupA x y 7 ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rTwo = 2 ∧ y.regs rL = L ∧
      y.regs rStride = L + 2 ∧ y.regs rN = slots g ∧ y.regs rE = g.edges.length ∧
      y.regs rEdgeBase = 4 ∧ y.regs rHeadBase = headBase g ∧ y.regs rNodeBase = nodeBase g ∧
      y.regs rVisBase = visBase g ∧ y.regs rTabBase = tabBase g ∧ y.mem = x.mem := by
  have htop := fits_top hw le_rfl
  wram_exec * [layoutSetupA]
  refine ⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2], by wram_simp [hzL],
    by wram_simp [hzSt], by wram_simp [hzN], by wram_simp [hzE], by wram_simp [hzEB],
    by wram_simp; wram_omega, by wram_simp; wram_omega,
    by wram_simp; wram_omega, by wram_simp; wram_omega, by wram_simp⟩

private theorem layoutSetupB_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) (x : Data 34)
    (hz0 : x.regs rZero = 0) (hz1 : x.regs rOne = 1) (hz2 : x.regs rTwo = 2)
    (hzL : x.regs rL = L) (hzSt : x.regs rStride = L + 2) (hzN : x.regs rN = slots g)
    (hzE : x.regs rE = g.edges.length) (hzEB : x.regs rEdgeBase = 4)
    (hzHB : x.regs rHeadBase = headBase g) (hzNB : x.regs rNodeBase = nodeBase g)
    (hzVB : x.regs rVisBase = visBase g) (hzTB : x.regs rTabBase = tabBase g)
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w layoutSetupB x y 8 ∧
      ConstRegs g y ∧ y.regs rNodeFree = nodeBase g ∧ y.regs rOuterIdx = 0 ∧ y.mem = x.mem := by
  have htop := fits_top hw le_rfl
  wram_exec * [layoutSetupB]
  refine ⟨?_, by wram_simp, by wram_simp, by wram_simp⟩
  apply ConstRegs.mk <;>
    wram_simp [hz0, hz1, hz2, hzL, hzSt, hzN, hzE, hzEB, hzHB, hzNB, hzVB, hzTB]

/-- Specification for `setupCode`. -/
theorem slotsSetup_spec {L w : ℕ} (g : Graph (Fin L → Fin L))
    (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w setupCode
        (Data.init (encode g)) y (16 * g.edges.length + 30) ∧
      ConstRegs g y ∧ InputAt g y.mem ∧ y.regs rNodeFree = nodeBase g ∧
      y.regs rOuterIdx = 0 ∧ ∀ a, headBase g ≤ a → y.mem a = 0 := by
  have htop := fits_top hw le_rfl
  obtain ⟨hinp, hzero_above⟩ := inputAt_init g
  let Pslots (k : ℕ) (x : Data 34) : Prop :=
    x.regs rN = slotsPrefix g k ∧ x.mem = (Data.init (encode g) : Data 34).mem
  obtain ⟨x1, hx1, hz0, hz1, hz2, hzL, hzSt, hzN0, hzE, hzEB, hzIdx0, hx1m⟩ :=
    initSetup_spec (w := w) g hinp hw
  obtain ⟨x2, hx2, hz0', hz1', hz2', hzL', hzSt', hzN', hzE', hzEB', hx2m⟩ :
      ∃ x2, ExecWithin w slotsLoop x1 x2 (g.edges.length * 16 + 2) ∧
        x2.regs rZero = 0 ∧ x2.regs rOne = 1 ∧ x2.regs rTwo = 2 ∧ x2.regs rL = L ∧
        x2.regs rStride = L + 2 ∧ x2.regs rN = slotsPrefix g g.edges.length ∧
        x2.regs rE = g.edges.length ∧ x2.regs rEdgeBase = 4 ∧
        x2.mem = (Data.init (encode g) : Data 34).mem := by
    unfold slotsLoop
    wram_loop_count Pslots limit g.edges.length cost 14 [hzE, hzIdx0]
    · exact ⟨by simpa [slotsPrefix] using hzN0, hx1m⟩
    · intro k hlt regs m hidx ⟨hN, hmem⟩
      have hsrc_mem : m (4 + k * (L + 2)) = g.edges[k].src := hmem ▸ hinp.edge_src k hlt
      have hdst_mem : m (4 + k * (L + 2) + 1) = g.edges[k].dst := hmem ▸ hinp.edge_dst k hlt
      have hs_lt : g.edges[k].src < slots g := src_lt_slots (List.getElem_mem hlt)
      have hd_lt : g.edges[k].dst < slots g := dst_lt_slots (List.getElem_mem hlt)
      have hed := edge_end_le_headBase hlt
      wram_exec * [slotsBody, hidx, hsrc_mem, hdst_mem]
      all_goals
        refine ⟨by wram_simp, ?_, by wram_simp [hmem]⟩
        wram_simp [hN]
        rw [slotsPrefix_succ g hlt]
        omega
    · intro regs m _ ⟨hN, hmem⟩
      wram_simp [hz0, hz1, hz2, hzL, hzSt, hzE, hzEB]
      exact ⟨by omega, hN, hmem⟩
  obtain ⟨x3, hx3, ha0, ha1, ha2, haL, haSt, haN, haE, haEB, haHB, haNB, haVB, haTB, hx3m⟩ :=
    layoutSetupA_spec (w := w) g x2 hz0' hz1' hz2' hzL' hzSt'
      (by simpa only [slotsPrefix, List.take_length, slots] using hzN') hzE' hzEB'
      (hx2m ▸ hinp.mem0) hw
  obtain ⟨x4, hx4, hc4, hnf4, hidx4, hx4m⟩ :=
    layoutSetupB_spec (w := w) g x3 ha0 ha1 ha2 haL haSt haN haE haEB haHB haNB haVB haTB hw
  have hmem4 : x4.mem = (Data.init (encode g) : Data 34).mem := hx4m.trans (hx3m.trans hx2m)
  exact ⟨x4, (hx1.seq (hx2.seq (hx3.seq hx4))).mono (by omega), hc4, hmem4 ▸ hinp, hnf4, hidx4,
    fun a ha => (congrFun hmem4 a).trans (hzero_above a ha)⟩

private theorem prepend_adjChain {L : ℕ} {g : Graph (Fin L → Fin L)} {mem : ℕ → ℕ}
    {top u j : ℕ} {bs : List (List (Edge (Fin L → Fin L)))}
    (hlen : bs.length = slots g) (hu : u < slots g) (hj : j < g.edges.length)
    (htop_lo : nodeBase g ≤ top)
    (hbs : ∀ v < slots g, AdjChain g mem top (mem (headBase g + v)) (bs.getD v [])) :
    let mem' := Function.update (Function.update (Function.update mem top j)
      (top + 1) (mem (headBase g + u))) (headBase g + u) top
    ∀ v < slots g,
      AdjChain g mem' (top + 2) (mem' (headBase g + v))
        ((bs.set u (g.edges[j] :: bs.getD u [])).getD v []) := by
  intro mem' v hv
  have hnb : headBase g + slots g ≤ top := htop_lo
  have hfr : ∀ a, nodeBase g ≤ a → a < top → mem' a = mem a := fun a ha1 ha2 => by
    have : headBase g + slots g ≤ a := ha1
    update_simp [mem']
  by_cases hvu : v = u
  · subst hvu
    rw [getD_set_self (hlen ▸ hu)]
    simp only [mem', Function.update_self]
    refine .cons hj htop_lo (le_refl _) ?_ ?_
    · update_simp
    · update_simp
      exact (hbs v hv).frame (by omega) hfr
  · have hhd : mem' (headBase g + v) = mem (headBase g + v) := by
      update_simp [mem']
    simpa only [getD_set_ne (Ne.symm hvu), hhd] using (hbs v hv).frame (by omega) hfr

private theorem prependToSlot_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) (slotReg : Fin 34)
    (x : Data 34) (bs : List (List (Edge (Fin L → Fin L)))) (u j : ℕ)
    (hsr : slotReg = rSrc ∨ slotReg = rDst)
    (hC : ConstRegs g x) (hinp : InputAt g x.mem)
    (hslot : x.regs slotReg = u) (hj_reg : x.regs rEdgeIdx = j)
    (hlen : bs.length = slots g) (hu : u < slots g) (hj : j < g.edges.length)
    (hlo : nodeBase g ≤ x.regs rNodeFree) (hhi : x.regs rNodeFree + 2 ≤ visBase g)
    (hbs : ∀ v < slots g,
      AdjChain g x.mem (x.regs rNodeFree) (x.mem (headBase g + v)) (bs.getD v []))
    (hzero : ∀ a, visBase g ≤ a → x.mem a = 0) (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w (prependToSlot slotReg) x y 7 ∧
      y.regs rNodeFree = x.regs rNodeFree + 2 ∧ InputAt g y.mem ∧
      (∀ v < slots g,
        AdjChain g y.mem (y.regs rNodeFree) (y.mem (headBase g + v))
          ((bs.set u (g.edges[j] :: bs.getD u [])).getD v [])) ∧
      ∀ a, visBase g ≤ a → y.mem a = 0 := by
  have hprep := prepend_adjChain hlen hu hj hlo hbs
  have htop := fits_top hw le_rfl
  have hnb : headBase g + slots g ≤ x.regs rNodeFree := hlo
  apply WP.exists_execWithin
  rcases hsr with rfl | rfl <;>
  · wram_exec * [prependToSlot]
    refine ⟨by wram_simp, hinp.frame fun a ha => by update_simp,
      by wram_simp; exact hprep, fun a ha => by
        have : headBase g + slots g + 4 * g.edges.length ≤ a := ha
        update_simp
        exact hzero a ha⟩

/-- Specification for `bucketsLoop`. -/
theorem bucketsLoop_spec {L w : ℕ} (g : Graph (Fin L → Fin L)) {x : Data 34}
    (hc : ConstRegs g x) (hinp : InputAt g x.mem)
    (hnf : x.regs rNodeFree = nodeBase g) (hidx : x.regs rOuterIdx = 0)
    (hzero : ∀ a, headBase g ≤ a → x.mem a = 0) (hw : Fits w (wordBound g)) :
    ∃ y, ExecWithin w bucketsLoop x y (g.edges.length * 28 + 2) ∧
      ConstRegs g y ∧ InputAt g y.mem ∧ BucketsAt g y.mem ∧
      ∀ a, visBase g ≤ a → y.mem a = 0 := by
  have hC := hc
  have htop := fits_top hw le_rfl
  let bsAt (k : ℕ) := buckets (slots g) (g.edges.drop (g.edges.length - k))
  have hbs_len : ∀ k ≤ g.edges.length, (bsAt k).length = slots g := fun k _ =>
    (buckets_spec (slots g) _ fun e he => by
      have hm := List.mem_of_mem_drop he
      exact ⟨src_lt_slots hm, dst_lt_slots hm⟩).1
  apply WP.exists_execWithin
  -- After `k` iterations the lists hold the last `k` edges, in nodes below `nodeBase g + 4 * k`.
  wram_fold (fun rest z => z.regs rOuterIdx + rest.length = g.edges.length ∧ InputAt g z.mem ∧
      nodeBase g ≤ z.regs rNodeFree ∧ z.regs rNodeFree ≤ nodeBase g + 4 * z.regs rOuterIdx ∧
      (∀ u < slots g, AdjChain g z.mem (z.regs rNodeFree) (z.mem (headBase g + u))
        ((bsAt (z.regs rOuterIdx)).getD u [])) ∧
      ∀ a, visBase g ≤ a → z.mem a = 0)
    over (List.replicate g.edges.length ()) cost (fun _ => 26)
  case init =>
    refine ⟨by simp [hidx], hinp, by omega, by omega, fun u hu => ?_, fun a ha =>
      hzero a (by simp only [visBase, nodeBase] at ha; omega)⟩
    simpa only [bsAt, hidx, Nat.sub_zero, List.drop_length, buckets, List.foldr_nil,
      List.getD_replicate (n := slots g) [] hu, hnf,
      hzero (headBase g + u) (Nat.le_add_right _ _)] using AdjChain.nil
  case exit => rintro v m ⟨hk, -⟩; rw [hC.regE]; omega
  case step =>
    rintro _ as v m ⟨hk, hinp', hlo, hhi, hadj, hz⟩
    have hk' : v rOuterIdx < g.edges.length := by omega
    refine ⟨by rw [hC.regE]; exact hk', ?_⟩
    set j := g.edges.length - 1 - v rOuterIdx with hj_def
    have hj : j < g.edges.length := by omega
    have hbs_next : bsAt (v rOuterIdx + 1) = insertEdge (bsAt (v rOuterIdx)) g.edges[j] := by
      simp only [bsAt, show g.edges.length - (v rOuterIdx + 1) = j by omega,
        show g.edges.length - v rOuterIdx = j + 1 by omega, List.drop_eq_getElem_cons hj, buckets,
        List.foldr_cons]
    have hs_lt : g.edges[j].src < slots g := src_lt_slots (List.getElem_mem hj)
    have hd_lt : g.edges[j].dst < slots g := dst_lt_slots (List.getElem_mem hj)
    have hlen_k := hbs_len _ hk'.le
    have hfree : v rNodeFree + 4 ≤ visBase g := by simp only [visBase]; omega
    have hed := edge_end_le_headBase hj
    wram_exec * [bucketsBody, bucketsHead, hj_def.symm, hinp'.edge_src j hj, hinp'.edge_dst j hj]
    wram_call (prependToSlot_spec (w := w) g rSrc _ (bsAt (v rOuterIdx)) g.edges[j].src j
      (Or.inl rfl) ..) framed with v₁ m₁ ⟨hnf₁, hinp₁, hadj₁, hz₁⟩
    wram_exec * []
    case pos =>
      wram_simp [hnf₁]
      exact ⟨by omega, hinp₁, by omega, by omega, fun u hu => by
        simpa only [hbs_next, insertEdge, hc, ↓reduceIte, hnf₁] using hadj₁ u hu, hz₁⟩
    wram_call (prependToSlot_spec (w := w) g rDst _ ((bsAt (v rOuterIdx)).set g.edges[j].src
        (g.edges[j] :: (bsAt (v rOuterIdx)).getD g.edges[j].src [])) g.edges[j].dst j (Or.inr rfl)
      (hlen := by rw [List.length_set, hlen_k]) ..) framed with v₂ m₂ ⟨hnf₂, hinp₂, hadj₂, hz₂⟩
    wram_exec * []
    wram_simp [hnf₁, hnf₂]
    refine ⟨by omega, hinp₂, by omega, by omega, fun u hu => ?_, hz₂⟩
    simp only [hbs_next, insertEdge, hc, ↓reduceIte]
    simpa only [getD_set_ne hc, hnf₁, hnf₂] using hadj₂ u hu
  case post =>
    rintro v m ⟨hk, hinp', -, hhi, hadj, hz⟩
    refine ⟨by simp, by wram_simp [hC], hinp', fun u hu => ?_, hz⟩
    simpa only [bsAt, hk, Nat.sub_self, List.drop_zero, buckets_getD] using
      (hadj u hu).frame (by simp only [visBase]; omega) fun _ _ _ => rfl

end Cslib.Complexity.UniqueGames.Propagation
