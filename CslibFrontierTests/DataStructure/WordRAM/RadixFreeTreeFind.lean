/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Set
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixFreeTree.Find
public import CslibFrontierTests.DataStructure.WordRAM.RadixFreeTree
import Mathlib.Tactic.FinCases

/-!
# Concrete and Native Word-RAM Tests for `RadixFreeTree.Find`

Ground-term 64-bit concrete tests (`b = 4`, `B = 2`, `nodeChunks = 1`, nonzero base `10`) with
external sentinels (`mem 0 = 777`, `mem 59 = 999`) covering `freeTreeFindGenProg` and
`freeTreeFindInRangeGenProg` (including full-bin miss, aligned-bin hit, `binSz = 0` fallback, and
re-freed slot reuse), together with native `ExecWithin 64` (`¬Code.ReadsWidth`, `y ≠ x`)
witnesses via `RealizesBounded.toRealizes`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.RadixFreeTreeFind

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.RadixFreeTree
open CslibFrontierTests.DataStructure.WordRAM.KickTreeTestSupport
open CslibFrontierTests.DataStructure.WordRAM.RadixFreeTree

private theorem runNativeFind {k m : ℕ} {δ α : Type}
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

private theorem test_tree_state5_valid :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let set := fun st k =>
      (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
    let s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
    Memory.WellFormed 64 s5 ∧ s5.frontier = 60 ∧ FRTablesRep testFRP s5.mem ∧
      (extractFreeTree testFTP s5.mem 0).Valid ∧
      (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
        (extractFreeTree testFTP s5.mem 0).isFree r.val) = some ⟨5, by decide⟩ ∧
      (s5.mem 0 = 777 ∧ s5.mem 59 = 999) := by
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  let set := fun st k =>
    (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
  set s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
  obtain ⟨hv0, _, hrep0, hfr0, hwf0, hs0⟩ := test_tree_state0_valid
  obtain ⟨hwf1, hfr1, hrep1, _, hv1, hs1⟩ := set_step_props hwf0 hfr0 hrep0 hv0 hs0 0 1 (by decide)
  obtain ⟨hwf2, hfr2, hrep2, _, hv2, hs2⟩ := set_step_props hwf1 hfr1 hrep1 hv1 hs1 1 1 (by decide)
  obtain ⟨hwf3, hfr3, hrep3, _, hv3, hs3⟩ := set_step_props hwf2 hfr2 hrep2 hv2 hs2 2 1 (by decide)
  obtain ⟨hwf4, hfr4, hrep4, _, hv4, hs4⟩ := set_step_props hwf3 hfr3 hrep3 hv3 hs3 3 1 (by decide)
  obtain ⟨hwf5, hfr5, hrep5, _, hv5, hs5⟩ := set_step_props hwf4 hfr4 hrep4 hv4 hs4 4 1 (by decide)
  have htr := test_radix_tree_set_trace
  have hfin5 : (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP s5.mem 0).isFree r.val) = some ⟨5, by decide⟩ :=
    Fin.find?_eq_some_iff.mpr ⟨htr.1, fun r hr => htr.2.1 r.val (Fin.lt_def.mp hr)⟩
  exact ⟨hwf5, hfr5, hrep5, hv5, hfin5, hs5⟩

private theorem trace_range_facts_5 (mem : ℕ → ℕ)
    (hfin5 : (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP mem 0).isFree r.val) = some ⟨5, by decide⟩) :
    (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP mem 0).isFree r.val && decide (4 = 0 ∨ (0 ≤ r.val ∧ r.val < 4))) =
      none ∧
    (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP mem 0).isFree r.val && decide (4 = 0 ∨ (4 ≤ r.val ∧ r.val < 8))) =
      some ⟨5, by decide⟩ ∧
    (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP mem 0).isFree r.val && decide (0 = 0 ∨ (0 ≤ r.val ∧ r.val < 0))) =
      some ⟨5, by decide⟩ := by
  have hsp5 := Fin.find?_eq_some_iff.mp hfin5
  have hisLt5 : ∀ r : Fin (testFTP.B ^ 6), r.val < 5 →
      (extractFreeTree testFTP mem 0).isFree r.val = false := fun r hr =>
    hsp5.2 r (Fin.lt_def.mpr hr)
  refine ⟨Fin.find?_eq_none_iff.mpr fun r => ?_, Fin.find?_eq_some_iff.mpr ⟨?_, ?_⟩,
    by simpa using hfin5⟩
  · rcases lt_or_ge r.val 4 with hlt | hge
    · simp [hisLt5 r (Nat.lt_trans hlt (by decide))]
    · simp [show ¬(r.val < 4) by omega]
  · simp [hsp5.1]
  · intro r hr
    simp [hisLt5 r (Fin.lt_def.mp hr)]

theorem test_radix_tree_find_trace :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let set := fun st k occ =>
      (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, occ))))
    let s5 := set (set (set (set (set s0 0 1) 1 1) 2 1) 3 1) 4 1
    let s6 := set s5 0 0
    (Memory.spec 64).clientResult s5 (freeTreeFindGenProg (testFTP, 0)) = 5 ∧
    (Memory.spec 64).clientResult s5 (freeTreeFindInRangeGenProg (testFTP, (0, (1, 4)))) = 64 ∧
    (Memory.spec 64).clientResult s5 (freeTreeFindInRangeGenProg (testFTP, (0, (6, 4)))) = 5 ∧
    (Memory.spec 64).clientResult s5 (freeTreeFindInRangeGenProg (testFTP, (0, (0, 0)))) = 5 ∧
    (Memory.spec 64).clientResult s6 (freeTreeFindGenProg (testFTP, 0)) = 0 ∧
    s6.mem 0 = 777 ∧ s6.mem 59 = 999 := by
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  let set := fun st k occ =>
    (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, occ))))
  set s5 := set (set (set (set (set s0 0 1) 1 1) 2 1) 3 1) 4 1
  set s6 := set s5 0 0
  obtain ⟨hwf5, hfr5, hrep5, hv5, hfin5, hs5⟩ := test_tree_state5_valid
  have hv5' : testFTP.Valid s5.frontier := hfr5 ▸ testFTP_valid
  have hfind5 := framedTriple_freeTreeFindGen hv5' hrep5 (treeIdx := 0) (by decide) hv5
  have hrng_full := framedTriple_freeTreeFindInRangeGen hv5' hrep5 (treeIdx := 0) (by decide) hv5
    (Or.inr ⟨by decide, by decide⟩) (hintSlot := 1) (binSz := 4)
  have hrng_hit := framedTriple_freeTreeFindInRangeGen hv5' hrep5 (treeIdx := 0) (by decide) hv5
    (Or.inr ⟨by decide, by decide⟩) (hintSlot := 6) (binSz := 4)
  have hrng_all := framedTriple_freeTreeFindInRangeGen hv5' hrep5 (treeIdx := 0) (by decide) hv5
    (Or.inl rfl) (hintSlot := 0) (binSz := 0)
  obtain ⟨hnone, hhit, hall⟩ := trace_range_facts_5 s5.mem hfin5
  obtain ⟨hwf6, hfr6, hrep6, he6, hv6, hs6⟩ :=
    set_step_props hwf5 hfr5 hrep5 hv5 hs5 0 0 (by decide)
  have hfin6 : (Fin.find? fun r : Fin (testFTP.B ^ 6) =>
      (extractFreeTree testFTP s6.mem 0).isFree r.val) = some ⟨0, by decide⟩ :=
    Fin.find?_eq_some_iff.mpr
      ⟨by
         rw [he6]
         exact FreeSlotTree.isFree_setSlot_self _ true 0 (by decide),
       fun r hr => absurd (Fin.lt_def.mp hr) (Nat.not_lt_zero _)⟩
  have hfind6 := framedTriple_freeTreeFindGen (hfr6 ▸ testFTP_valid) hrep6 (treeIdx := 0)
    (by decide) hv6
  refine ⟨?_, ?_, ?_, ?_, ?_, hs6⟩
  · exact hfind5.post.2.trans (by
      rw [FreeSlotTree.findFree?_eq_fin_find? hv5, hfin5]
      rfl)
  · exact hrng_full.post.2.trans (by
      rw [hnone]
      rfl)
  · exact hrng_hit.post.2.trans (by
      rw [hhit]
      rfl)
  · exact hrng_all.post.2.trans (by
      rw [hall]
      rfl)
  · exact hfind6.post.2.trans (by
      rw [FreeSlotTree.findFree?_eq_fin_find? hv6, hfin6]
      rfl)

theorem native_freeTreeFind :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let set := fun st k =>
      (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
    let s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
    ∃ (r C : ℕ) (frontier : Fin r) (_src : Fin 14 → Fin r) (res : Fin 1 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        ExecWithin 64 c x y (C * (memoryCost (freeTreeFindGenProg (testFTP, 0)) s5 + 1)) ∧
        y ≠ x ∧ y.regs (res 0) = 5 ∧
        (memoryState frontier y).mem 0 = 777 ∧ (memoryState frontier y).mem 59 = 999 := by
  obtain ⟨hwf5, hfr5, hrep5, hv5, _, hs5⟩ := test_tree_state5_valid
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  let set := fun st k =>
    (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
  set s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ :=
    runNativeFind (appendWords freeTreeParamsWords wordWords) WordEncoding.encode
      realizesBounded_freeTreeFindGen
  have hft := framedTriple_freeTreeFindGen (hfr5 ▸ testFTP_valid) hrep5 (treeIdx := 0)
    (by decide) hv5
  have hft_st : (Memory.spec 64).clientState s5 (freeTreeFindGenProg (testFTP, 0)) = s5 :=
    hft.post.1
  obtain ⟨x, y, hx, _, _, hex, hys, hout⟩ := hrun 64 (testFTP, 0) s5
    (fun i => by fin_cases i <;> decide) hwf5
    ⟨rfl, hfr5 ▸ testFTP_valid⟩ hft.validHistory
  have hout0 : y.regs (res 0) = 5 := (hout 0).trans (by
    change (Memory.spec 64).clientResult s5 (freeTreeFindGenProg (testFTP, 0)) = 5
    exact test_radix_tree_find_trace.1)
  have hne : y ≠ x := ne_of_reg_ne_init hx hout0 (by decide) (by
      rw [hfr5]
      decide)
    fun j => by fin_cases j <;> decide
  exact ⟨r, C, frontier, src, res, c, hnw, x, y, hex, hne, hout0,
    by
      rw [hys, hft_st]
      exact hs5.1,
    by
      rw [hys, hft_st]
      exact hs5.2⟩

theorem native_freeTreeFindInRange :
    let s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
    let set := fun st k =>
      (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
    let s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
    ∃ (r C : ℕ) (frontier : Fin r) (_src : Fin 16 → Fin r) (res : Fin 1 → Fin r)
      (c : Code .exact r), ¬c.ReadsWidth ∧
      ∃ x y : Data r,
        ExecWithin 64 c x y
          (C * (memoryCost (freeTreeFindInRangeGenProg (testFTP, (0, (6, 4)))) s5 + 1)) ∧
        y ≠ x ∧ y.regs (res 0) = 5 ∧
        (memoryState frontier y).mem 0 = 777 ∧ (memoryState frontier y).mem 59 = 999 := by
  obtain ⟨hwf5, hfr5, hrep5, hv5, _, hs5⟩ := test_tree_state5_valid
  set s0 := (Memory.spec 64).clientState testState0 (initFRTablesGenProg testFRP)
  let set := fun st k =>
    (Memory.spec 64).clientState st (freeTreeSetGenProg (testFTP, (0, (k, 1))))
  set s5 := set (set (set (set (set s0 0) 1) 2) 3) 4
  obtain ⟨r, C, frontier, src, res, c, hnw, hrun⟩ := runNativeFind
    (appendWords freeTreeParamsWords (WordEncoding.encode (α := ℕ × (ℕ × ℕ))))
    WordEncoding.encode realizesBounded_freeTreeFindInRangeGen
  have hft := framedTriple_freeTreeFindInRangeGen (hfr5 ▸ testFTP_valid) hrep5 (treeIdx := 0)
    (by decide) hv5 (Or.inr ⟨by decide, by decide⟩) (hintSlot := 6) (binSz := 4)
  have hft_st : (Memory.spec 64).clientState s5
      (freeTreeFindInRangeGenProg (testFTP, (0, (6, 4)))) = s5 := hft.post.1
  obtain ⟨x, y, hx, _, _, hex, hys, hout⟩ := hrun 64 (testFTP, (0, (6, 4))) s5
    (fun i => by fin_cases i <;> decide) hwf5
    ⟨rfl, hfr5 ▸ testFTP_valid, by decide⟩ hft.validHistory
  have hout0 : y.regs (res 0) = 5 := (hout 0).trans (by
    change (Memory.spec 64).clientResult s5
      (freeTreeFindInRangeGenProg (testFTP, (0, (6, 4)))) = 5
    exact test_radix_tree_find_trace.2.2.1)
  have hne : y ≠ x := ne_of_reg_ne_init hx hout0 (by decide) (by
      rw [hfr5]
      decide)
    fun j => by fin_cases j <;> decide
  exact ⟨r, C, frontier, src, res, c, hnw, x, y, hex, hne, hout0,
    by
      rw [hys, hft_st]
      exact hs5.1,
    by
      rw [hys, hft_st]
      exact hs5.2⟩

end CslibFrontierTests.DataStructure.WordRAM.RadixFreeTreeFind

end
