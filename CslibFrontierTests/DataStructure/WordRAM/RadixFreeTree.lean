/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg.PageSlice
public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Set
public import CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
import Mathlib.Tactic.FinCases

/-!
# Concrete and Native Word-RAM Tests for `PageSlice` and `RadixFreeTree` (`Layout`, `Set`)

Ground-term 64-bit concrete tests (`b = 4`, `B = 2`, `nodeChunks = 1`, nonzero base `10`) with
external sentinels (`mem 0 = 777`, `mem 59 = 999`) covering `PageSlice`, `writeBitSliceGenProg`,
`readBitSliceGenProg`, `extractFreeTree`, and `freeTreeSetGenProg`, together with native
`ExecWithin 64` (`¬Code.ReadsWidth`, `y ≠ x`) clients via `RealizesBounded.toRealizes`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.RadixFreeTree

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport

private theorem runNativeBounded {k m : ℕ} {δ α : Type}
    {prog : δ → Memory.Prog α} (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin m → ℕ))
    {safe : ℕ → δ → Memory.State → Prop}
    (hreal : RealizesBounded .exact prog input output safe (fun _ _ => 0)) :
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin k → Fin r)
      (res : Fin m → Fin r) (c : Code .exact r),
      ¬c.ReadsWidth ∧
      ∀ (w : ℕ) (d : δ) (s : Memory.State),
        (∀ i, Fits w (input d i)) → Memory.WellFormed w s → safe w d s →
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (prog d)) →
        ∃ x y : Data r,
          x = mkTestData frontier s.frontier (input d) s.mem ∧
          x.regs ∘ src = input d ∧ memoryState frontier x = s ∧
          ExecWithin w c x y (C * (memoryCost (prog d) s + 1)) ∧
          memoryState frontier y = (Memory.spec w).clientState s (prog d) ∧
          ∀ i, y.regs (res i) =
            output ((Memory.spec w).clientResult s (prog d)) i := by
  obtain ⟨r, C, frontier, src, res, c, hwidth, hbank, hsrcBank, hrun⟩ :=
    exists_emitted_not_readsWidth hreal.toRealizes
  refine ⟨r, C, frontier, src, res, c, hwidth, fun w d s hfit hwf hsafe hhistory => ?_⟩
  let x := mkTestData frontier s.frontier (input d) s.mem
  have hstate : memoryState frontier x = s := Memory.State.ext rfl (by
    dsimp only [memoryState, x, mkTestData]
    rw [dite_eq_right (Nat.not_lt_of_ge hbank), ite_eq_left rfl])
  have hsrc : x.regs ∘ src = input d := funext fun i => by
    dsimp only [Function.comp_apply, x, mkTestData]
    rw [dite_eq_left (show (src i).val < k from hsrcBank i ▸ i.isLt)]
    exact congrArg (input d) (Fin.ext (hsrcBank i))
  have hx : x.Bounded w := ⟨fun reg => by
    dsimp only [x, mkTestData]
    split_ifs with hinput hfrontier
    · exact hfit ⟨reg.val, hinput⟩
    · exact hwf.frontier_fits
    · exact Nat.two_pow_pos w, hwf.mem_fits⟩
  obtain ⟨y, hex, hm, hout⟩ := hrun w d x hx hsrc (hstate ▸ hsafe) (hstate ▸ hhistory)
  rw [hstate] at hex hm hout
  exact ⟨x, y, rfl, hsrc, hstate, by simpa only [add_zero] using hex, hm, hout⟩

@[expose] def testFRP : FRTablesParams := ⟨10, 0, 3, 9, 4, 16, 4, 64⟩
@[expose] def testFTP : FreeTreeParams := ⟨testFRP, 2, 1, 15, 3, 31⟩
@[expose] def testState0 : Memory.State :=
  ⟨fun a => if a = 0 then 777 else if a = 59 then 999 else 0, 60⟩

private theorem testState0_wf : Memory.WellFormed 64 testState0 := by
  refine ⟨by decide, fun a => ?_⟩
  dsimp only [testState0]
  split_ifs <;> decide

private theorem testFRP_valid : testFRP.Valid 60 := by
  refine ⟨by decide, by decide, rfl, rfl, by decide, by decide, by decide,
    Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩

private theorem testFTP_valid : testFTP.Valid 60 := by
  refine ⟨testFRP_valid, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, Set.disjoint_iff.mpr fun a ⟨haT, haFR⟩ => ?_⟩
  simp only [FreeTreeParams.treeRegion, FRTablesParams.allRegion, FRTablesParams.popRegion,
    FRTablesParams.selRegion, FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico,
    packedWords, testFTP, testFRP] at haT haFR
  omega

theorem test_pageSlice_ops :
    let addr := (Memory.spec 64).clientResult testState0
      (pageSliceAddrProg ((41, (128, 2)), (62, (5, 64))))
    let progW := writeBitSliceGenProg (((addr.base, (addr.wordOff, addr.bitOff)),
      (addr.width, addr.w)), 21)
    let progR := readBitSliceGenProg ((addr.base, (addr.wordOff, addr.bitOff)),
      (addr.width, addr.w))
    let s1 := (Memory.spec 64).clientState testState0 progW
    (Memory.spec 64).ValidHistory testState0 ((Memory.spec 64).clientHistory testState0 progW) ∧
    (Memory.spec 64).clientResult s1 progR = 21 ∧
    s1.mem 0 = 777 ∧ s1.mem 59 = 999 := by
  let addr := (Memory.spec 64).clientResult testState0
    (pageSliceAddrProg ((41, (128, 2)), (62, (5, 64))))
  have hpre : WriteBitSlicePre 64 (((addr.base, (addr.wordOff, addr.bitOff)),
      (addr.width, addr.w)), 21) testState0 :=
    ⟨by decide, rfl, by decide, by decide, by decide⟩
  have hwr := framedTriple_writeBitSliceGen testState0_wf hpre
  have hfr1 : addr.base + addr.wordOff + 1 <
      ((Memory.spec 64).clientState testState0 (writeBitSliceGenProg
        (((addr.base, (addr.wordOff, addr.bitOff)), (addr.width, addr.w)), 21))).frontier := by
    rw [hwr.post]
    decide
  have hrd := framedTriple_readBitSliceGen (w := 64) (wVal := addr.w)
    (k := addr.width) (bOff := addr.bitOff) hfr1
  refine ⟨hwr.validHistory, ?_, ?_, ?_⟩
  · rw [hrd.post.2, hwr.post]
    exact readBitSlice_writeBitSlice_self addr.base addr.wordOff addr.bitOff addr.width addr.w
      testState0.mem (by decide)
  · exact (hwr.modifies.mem_eq_of_not_mem (a := 0) (by decide) (by decide)).trans rfl
  · exact (hwr.modifies.mem_eq_of_not_mem (a := 59) (by decide) (by decide)).trans rfl

private theorem test_tree_state0_valid :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    (extractFreeTree testFTP s0.mem 0).Valid ∧
      (extractFreeTree testFTP s0.mem 0).isFree 0 = true ∧
      FRTablesRep testFRP s0.mem ∧ s0.frontier = 60 ∧ Memory.WellFormed 64 s0 ∧
      s0.mem 0 = 777 ∧ s0.mem 59 = 999 := by
  have hinit := framedTriple_initFRTablesGen testFRP testState0 testState0_wf testFRP_valid
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  have hzero : ∀ a ∈ testFTP.treeRegion, s0.mem a = 0 := fun a haT => by
    have haNot : a ∉ testFRP.allRegion := Set.disjoint_left.mp testFTP_valid.disj_tree_fr haT
    have haLt : a < 60 := by
      have := testFTP_valid.tree_in_bounds
      simp only [FreeTreeParams.treeRegion, Set.mem_Ico, testFTP, testFRP] at this haT
      omega
    have hm : s0.mem a = testState0.mem a := hinit.modifies.mem_eq_of_not_mem haLt haNot
    rw [hm]
    simp only [FreeTreeParams.treeRegion, Set.mem_Ico, testFTP, testFRP] at haT
    dsimp only [testState0]
    split_ifs <;> first | rfl | omega
  have hval := valid_extractFreeTree_of_zero testFTP_valid hzero (treeIdx := 0) (by decide)
  have hmem0 : (extractFreeTree testFTP s0.mem 0).isFree 0 = true := by
    rw [isFree_extractFreeTree (by decide : 0 < testFTP.B)]
    have hz0 : s0.mem (testFTP.frp.base + testFTP.offTree +
        (0 * testFTP.B ^ 6 + 0) / testFTP.frp.w) = 0 := by
      simpa [testFTP, testFRP] using
        hzero _ (by simp [FreeTreeParams.treeRegion, testFTP, testFRP])
    rw [memBit, hz0]
    decide
  have hs0 : s0.mem 0 = 777 := (hinit.modifies.mem_eq_of_not_mem (a := 0) (by decide) (by
    simp [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
      FRTablesParams.kickRegion, packedWords, testFRP])).trans rfl
  have hs59 : s0.mem 59 = 999 := (hinit.modifies.mem_eq_of_not_mem (a := 59) (by decide) (by
    simp [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
      FRTablesParams.kickRegion, packedWords, testFRP])).trans rfl
  exact ⟨hval.1, hmem0, hinit.post.rep, hinit.post.frontier_eq, hinit.post.wellFormed, hs0, hs59⟩

private theorem set_step_props {s : Memory.State} (hwf : Memory.WellFormed 64 s)
    (hfr : s.frontier = 60) (hrep : FRTablesRep testFRP s.mem)
    (hvTree : (extractFreeTree testFTP s.mem 0).Valid)
    (hsent : s.mem 0 = 777 ∧ s.mem 59 = 999) (slot occBit : ℕ) (hsl : slot < 64) :
    let t := (Memory.spec 64).clientState s (freeTreeSetGenProg (testFTP, (0, (slot, occBit))))
    Memory.WellFormed 64 t ∧ t.frontier = 60 ∧ FRTablesRep testFRP t.mem ∧
      extractFreeTree testFTP t.mem 0 =
        (extractFreeTree testFTP s.mem 0).setSlot (occBit &&& 1 == 0) slot ∧
      (extractFreeTree testFTP t.mem 0).Valid ∧ (t.mem 0 = 777 ∧ t.mem 59 = 999) := by
  have hv : testFTP.Valid s.frontier := hfr ▸ testFTP_valid
  have hft := framedTriple_freeTreeSetGen hwf hv hrep (treeIdx := 0) (by decide) hsl
    (occBit := occBit)
  have hrep' : FRTablesRep testFRP _ := hrep.congr (by decide) fun a haFR => by
    have haLt : a < 60 := by
      have hp := testFTP_valid.frp_valid.pop_in_bounds
      have hs := testFTP_valid.frp_valid.sel_in_bounds
      have hk := testFTP_valid.frp_valid.kick_in_bounds
      simp only [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
        FRTablesParams.kickRegion, Set.mem_union, Set.mem_Ico, packedWords,
        testFTP, testFRP] at hp hs hk haFR
      omega
    exact (hft.modifies.mem_eq_of_disjoint testFTP_valid.disj_tree_fr (hfr.symm ▸ haLt) haFR).symm
  have hs0 : ((Memory.spec 64).clientState s
      (freeTreeSetGenProg (testFTP, (0, (slot, occBit))))).mem 0 = 777 :=
    (hft.modifies.mem_eq_of_not_mem (a := 0) (hfr ▸ by decide) (by
      simp [FreeTreeParams.treeRegion, Set.mem_Ico, testFTP, testFRP])).trans hsent.1
  have hs59 : ((Memory.spec 64).clientState s
      (freeTreeSetGenProg (testFTP, (0, (slot, occBit))))).mem 59 = 999 :=
    (hft.modifies.mem_eq_of_not_mem (a := 59) (hfr ▸ by decide) (by
      simp [FreeTreeParams.treeRegion, Set.mem_Ico, testFTP, testFRP])).trans hsent.2
  exact ⟨hft.post.2.1, hft.post.1.trans hfr, hrep', hft.post.2.2 0 (by decide),
    (hft.post.2.2 0 (by decide)).symm ▸ FreeSlotTree.setSlot_preserves_valid _ _ _ hvTree,
    hs0, hs59⟩

private theorem tree5_isFree_lt {m0 m1 m2 m3 m4 m5 : ℕ → ℕ}
    (he1 : extractFreeTree testFTP m1 0 = (extractFreeTree testFTP m0 0).setSlot false 0)
    (he2 : extractFreeTree testFTP m2 0 = (extractFreeTree testFTP m1 0).setSlot false 1)
    (he3 : extractFreeTree testFTP m3 0 = (extractFreeTree testFTP m2 0).setSlot false 2)
    (he4 : extractFreeTree testFTP m4 0 = (extractFreeTree testFTP m3 0).setSlot false 3)
    (he5 : extractFreeTree testFTP m5 0 = (extractFreeTree testFTP m4 0).setSlot false 4)
    {r : ℕ} (hr : r < 5) : (extractFreeTree testFTP m5 0).isFree r = false := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with h | h | h | h | h
  · rw [h, he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he3, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he2, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he1, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]
  · rw [h, he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he3, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he2, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]
  · rw [h, he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he3, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]
  · rw [h, he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]
  · rw [h, he5, FreeSlotTree.isFree_setSlot_self _ _ _ (by decide)]

theorem test_radix_tree_set_trace :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let set := fun st k occ =>
      (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, occ))))
    let s5 := set (set (set (set (set s0 0 1) 1 1) 2 1) 3 1) 4 1
    let s6 := set s5 0 0
    (extractFreeTree testFTP s5.mem 0).isFree 5 = true ∧
    (∀ r < 5, (extractFreeTree testFTP s5.mem 0).isFree r = false) ∧
    (extractFreeTree testFTP s6.mem 0).isFree 0 = true ∧
    s6.mem 0 = 777 ∧ s6.mem 59 = 999 := by
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  let set := fun st k occ =>
    (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, occ))))
  set s5 := set (set (set (set (set s0 0 1) 1 1) 2 1) 3 1) 4 1
  set s6 := set s5 0 0
  obtain ⟨hv0, _, hrep0, hfr0, hwf0, hs0⟩ := test_tree_state0_valid
  obtain ⟨hwf1, hfr1, hrep1, he1, hv1, hs1⟩ :=
    set_step_props hwf0 hfr0 hrep0 hv0 hs0 0 1 (by decide)
  obtain ⟨hwf2, hfr2, hrep2, he2, hv2, hs2⟩ :=
    set_step_props hwf1 hfr1 hrep1 hv1 hs1 1 1 (by decide)
  obtain ⟨hwf3, hfr3, hrep3, he3, hv3, hs3⟩ :=
    set_step_props hwf2 hfr2 hrep2 hv2 hs2 2 1 (by decide)
  obtain ⟨hwf4, hfr4, hrep4, he4, hv4, hs4⟩ :=
    set_step_props hwf3 hfr3 hrep3 hv3 hs3 3 1 (by decide)
  obtain ⟨hwf5, hfr5, hrep5, he5, hv5, hs5⟩ :=
    set_step_props hwf4 hfr4 hrep4 hv4 hs4 4 1 (by decide)
  obtain ⟨_, _, _, he6, _, hs6⟩ := set_step_props hwf5 hfr5 hrep5 hv5 hs5 0 0 (by decide)
  have hzero5 : (extractFreeTree testFTP s5.mem 0).isFree 5 = true := by
    rw [he5, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he4, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he3, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he2, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      he1, FreeSlotTree.isFree_setSlot_of_ne _ _ _ _ (by omega),
      isFree_extractFreeTree (by decide : 0 < testFTP.B)]
    have hinit := framedTriple_initFRTablesGen testFRP testState0 testState0_wf testFRP_valid
    have haNot : 25 ∉ testFRP.allRegion := by
      simp [FRTablesParams.allRegion, FRTablesParams.popRegion, FRTablesParams.selRegion,
        FRTablesParams.kickRegion, packedWords, testFRP]
    have hm25 : s0.mem 25 = 0 := (hinit.modifies.mem_eq_of_not_mem (by decide) haNot).trans rfl
    have h25 :
        testFTP.frp.base + testFTP.offTree + (0 * testFTP.B ^ 6 + 5) / testFTP.frp.w = 25 := by
      decide
    rw [memBit, h25, hm25]
    decide
  refine ⟨hzero5, fun r hr => tree5_isFree_lt he1 he2 he3 he4 he5 hr, ?_, hs6.1, hs6.2⟩
  rw [he6]
  exact FreeSlotTree.isFree_setSlot_self _ true 0 (by decide)

theorem native_pageSliceAddr :
    let d : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) := ((41, (128, 2)), (62, (5, 64)))
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin 6 → Fin r) (res : Fin 5 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        x = mkTestData frontier testState0.frontier (WordEncoding.encode d) testState0.mem ∧
        x.regs ∘ src = WordEncoding.encode d ∧
        memoryState frontier x = testState0 ∧
        ExecWithin 64 c x y (C * (memoryCost (pageSliceAddrProg d) testState0 + 1)) ∧
        memoryState frontier y = (Memory.spec 64).clientState testState0 (pageSliceAddrProg d) ∧
        (∀ i, y.regs (res i) =
          pageSliceAddrWords ((Memory.spec 64).clientResult testState0 (pageSliceAddrProg d)) i) ∧
        y ≠ x ∧
        y.regs (res 0) = 41 ∧ y.regs (res 1) = 4 ∧ y.regs (res 2) = 62 ∧
        y.regs (res 3) = 5 ∧ y.regs (res 4) = 64 ∧
        y.mem 0 = 777 ∧ y.mem 59 = 999 := by
  let d : (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ)) := ((41, (128, 2)), (62, (5, 64)))
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeBounded (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))))
      pageSliceAddrWords realizesBounded_pageSliceAddr
  have hvh : (Memory.spec 64).ValidHistory testState0
      ((Memory.spec 64).clientHistory testState0 (pageSliceAddrProg d)) := by
    trivial
  obtain ⟨x, y, hx, hsrc, hxs, hex, hys, hout⟩ :=
    hrun 64 d testState0 (fun i => by fin_cases i <;> decide) testState0_wf
      ⟨rfl, by decide, by decide⟩ hvh
  have hym : y.mem = testState0.mem :=
    (congrArg Memory.State.mem hys).trans rfl
  have hout1 : y.regs (res 1) = 4 := (hout 1).trans (by decide)
  have hne : y ≠ x :=
    ne_of_reg_ne_init hx hout1 (by decide) (by decide) fun j => by fin_cases j <;> decide
  refine ⟨r, C, frontier, src, res, c, hnw, x, y, hx, hsrc, hxs, hex, hys, hout, hne,
    ?_, hout1, ?_, ?_, ?_, by rw [hym]; rfl, by rw [hym]; rfl⟩
  · exact (hout 0).trans (by decide)
  · exact (hout 2).trans (by decide)
  · exact (hout 3).trans (by decide)
  · exact (hout 4).trans (by decide)

theorem native_writeBitSlice :
    let addr := (Memory.spec 64).clientResult testState0
      (pageSliceAddrProg ((41, (128, 2)), (62, (5, 64))))
    let d : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ :=
      (((addr.base, (addr.wordOff, addr.bitOff)), (addr.width, addr.w)), 21)
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin 6 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        x = mkTestData frontier testState0.frontier (WordEncoding.encode d) testState0.mem ∧
        x.regs ∘ src = WordEncoding.encode d ∧
        memoryState frontier x = testState0 ∧
        ExecWithin 64 c x y (C * (memoryCost (writeBitSliceGenProg d) testState0 + 1)) ∧
        memoryState frontier y = (Memory.spec 64).clientState testState0 (writeBitSliceGenProg d) ∧
        y ≠ x ∧
        readBitSlice addr.base addr.wordOff addr.bitOff addr.width addr.w y.mem = 21 ∧
        y.mem 0 = 777 ∧ y.mem 59 = 999 := by
  let addr := (Memory.spec 64).clientResult testState0
    (pageSliceAddrProg ((41, (128, 2)), (62, (5, 64))))
  let d : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ :=
    (((addr.base, (addr.wordOff, addr.bitOff)), (addr.width, addr.w)), 21)
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeBounded (WordEncoding.encode (α := ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ))
      WordEncoding.encode realizesBounded_writeBitSliceGen
  have hpre : WriteBitSlicePre 64 d testState0 := ⟨by decide, rfl, by decide, by decide, by decide⟩
  have hwr := framedTriple_writeBitSliceGen testState0_wf hpre
  obtain ⟨x, y, hx, hsrc, hxs, hex, hys, _⟩ := hrun 64 d testState0
    (fun i => by fin_cases i <;> decide) testState0_wf hpre hwr.validHistory
  have hym : y.mem = ((Memory.spec 64).clientState testState0 (writeBitSliceGenProg d)).mem :=
    congrArg Memory.State.mem hys
  have hy21 : readBitSlice addr.base addr.wordOff addr.bitOff addr.width addr.w y.mem = 21 := by
    rw [hym, hwr.post]
    exact readBitSlice_writeBitSlice_self addr.base addr.wordOff addr.bitOff addr.width addr.w
      testState0.mem (by decide)
  have hne : y ≠ x := fun heq => by
    have hxmem : x.mem = testState0.mem := congrArg Memory.State.mem hxs
    have h0 : readBitSlice addr.base addr.wordOff addr.bitOff addr.width addr.w
        testState0.mem = 0 := by decide
    rw [heq, hxmem, h0] at hy21
    omega
  exact ⟨r, C, frontier, src, c, hnw, x, y, hx, hsrc, hxs, hex, hys, hne, hy21,
    hym ▸ test_pageSlice_ops.2.2.1, hym ▸ test_pageSlice_ops.2.2.2⟩

theorem native_freeTreeSet :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let d := (testFTP, (0, (0, 1)))
    let inputEnc := appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
    ∃ (r C : ℕ) (frontier : Fin r) (src : Fin 16 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        x = mkTestData frontier s0.frontier (inputEnc d) s0.mem ∧
        x.regs ∘ src = inputEnc d ∧
        memoryState frontier x = s0 ∧
        ExecWithin 64 c x y (C * (memoryCost (freeTreeSetGenProg d) s0 + 1)) ∧
        memoryState frontier y = (Memory.spec 64).clientState s0 (freeTreeSetGenProg d) ∧
        y ≠ x ∧
        (extractFreeTree testFTP y.mem 0).isFree 0 = false ∧
        y.mem 0 = 777 ∧ y.mem 59 = 999 := by
  obtain ⟨hv0, his0, hrep0, hfr0, hwf0, hs0⟩ := test_tree_state0_valid
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  set s1 := (Memory.spec 64).clientState s0 (freeTreeSetGenProg (testFTP, (0, (0, 1))))
  obtain ⟨_, _, _, he1, _, hs1⟩ := set_step_props hwf0 hfr0 hrep0 hv0 hs0 0 1 (by decide)
  obtain ⟨r, C, frontier, src, _, c, hnw, hrun⟩ :=
    runNativeBounded (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
      WordEncoding.encode realizesBounded_freeTreeSetGen
  have hft := framedTriple_freeTreeSetGen hwf0 (hfr0 ▸ testFTP_valid) hrep0 (treeIdx := 0)
    (by decide) (by decide : 0 < testFTP.B ^ 6) (occBit := 1)
  obtain ⟨x, y, hx, hsrc, hxs, hex, hys, _⟩ := hrun 64 (testFTP, (0, (0, 1))) s0
    (fun i => by fin_cases i <;> decide) hwf0
    ⟨rfl, hfr0 ▸ testFTP_valid, by decide, by decide⟩ hft.validHistory
  have hym : y.mem = s1.mem := congrArg Memory.State.mem hys
  have hy0 : (extractFreeTree testFTP y.mem 0).isFree 0 = false := by
    rw [hym, he1]
    exact FreeSlotTree.isFree_setSlot_self _ false 0 (by decide)
  have hne : y ≠ x := fun heq => by
    have hxmem : x.mem = s0.mem := congrArg Memory.State.mem hxs
    rw [heq, hxmem, his0] at hy0
    contradiction
  exact ⟨r, C, frontier, src, c, hnw, x, y, hx, hsrc, hxs, hex, hys, hne, hy0,
    hym ▸ hs1.1, hym ▸ hs1.2⟩

end CslibFrontierTests.DataStructure.WordRAM.RadixFreeTree

end
