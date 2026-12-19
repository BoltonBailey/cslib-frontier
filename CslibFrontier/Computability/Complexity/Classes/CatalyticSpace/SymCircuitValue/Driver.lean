/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.LayerOps
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith

/-!
# Iterative stack machine, top-level catalytic driver, and valid-word execution

This module proves reachability for the evaluation half of
`Cslib.Complexity.SymCircuitValue.symCvpProgram`:

1. `reaches_symIter_oneStep`: simulates one step of the 4-call iterative stack machine
   `Cslib.Catalytic.symLayerIterStep` at `lblDispatch → lblDispatch`, dispatching across base case
   (`curL = 0`), phase `0`, odd child-push phases (`1, 3, 5, 7`), midpoint phases (`2, 4, 6`), and
   phase `8`.
2. `reaches_symPass`: iterates `reaches_symIter_oneStep` for `matPowIterSteps d` steps to simulate
   `Cslib.Catalytic.layerExec`.
3. `reaches_driver`: saves the initial output cell `ρ`, runs `reaches_symPass` forward (`+`), reads
   `ans := (ρ' ≠ ρ)`, runs `reaches_symPass` backward (`-`) to restore the catalytic tape
   bit-for-bit, and halts with `I.eval`.
4. `symCircuitValue_valid_run`: connects `ValidWord` and `SetupRegs` at `lblKSetup` to halting with
   `decide (w ∈ symCircuitValueLang c)`.

## Main results

* `Cslib.Complexity.SymCircuitValue.symCircuitValue_valid_run`: complete valid-input execution from
  `lblKSetup` to halting with bit-for-bit catalytic tape restoration.

## Implementation notes

The seven register-ceiling bounds (`numGates`, `maxFanIn + 1`, `numInputs + 1`, `maxDepth`,
`bitWidth`, `2 ^ bitWidth + 2`, and `19 ^ (maxDepth + 1)`) are collected into a private
`EvalBounds` record so the internal simulation stages (`reaches_symIter_oneStep`,
`reaches_symPass`, `reaches_driver`) stay concise, and all catalytic bank states use the reducible
abbreviations `I.bitWidth`, `I.decodeBanks`, and `I.flatBitCount`.
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity.SymCircuitValue

open Cslib.Complexity.CatalyticStep
open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Expr
open Cslib.Catalytic
open SymCircuitValueInstance
open CatalyticCounterProgram (Reaches)

/-! ### Register-bound bundle and frame-encoding helpers -/

private structure EvalBounds (I : SymCircuitValueInstance) (B : ℕ) : Prop where
  /-- Number of gates fits in `B`. -/
  hsB : I.circuit.numGates ≤ B
  /-- `maxFanIn + 1` fits in `B`. -/
  hm1B : I.circuit.maxFanIn + 1 ≤ B
  /-- `numInputs + 1` fits in `B`. -/
  hn1B : I.circuit.numInputs + 1 ≤ B
  /-- `maxDepth` fits in `B`. -/
  hdB : I.circuit.maxDepth ≤ B
  /-- Cell bit-width `I.bitWidth` fits in `B`. -/
  hkB : I.bitWidth ≤ B
  /-- Cell-slot ceiling `2 ^ I.bitWidth + 2` fits in `B`. -/
  h2k2B : 2 ^ I.bitWidth + 2 ≤ B
  /-- Base-19 stack ceiling `19 ^ (maxDepth + 1)` fits in `B`. -/
  h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B

private theorem EvalBounds.h19_ge {I : SymCircuitValueInstance} {B : ℕ} (h : EvalBounds I B) :
    19 ≤ B :=
  (by nat_log : 19 ≤ 19 ^ (I.circuit.maxDepth + 1)).trans h.h19B

private def symIterMidOp (I : SymCircuitValueInstance) {k' : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (dir : Bool) (ph : ℕ) :
    LayerBankState I.circuit.maxDepth I.circuit.numGates (2 ^ I.bitWidth) →
      LayerBankState I.circuit.maxDepth I.circuit.numGates (2 ^ I.bitWidth) :=
  if ph / 2 = 1 then accumLookup I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ dir
  else if ph / 2 = 2 then bumpTbl I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ false
  else accumLookup I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ (!dir)

private theorem encodeSymFrame_mod9 (dir : Bool) {ph : ℕ} (hph : ph < 9) :
    encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ % 9 = ph := by
  unfold encodeSymFrame
  cases dir <;> simp <;> omega

private theorem encodeSymFrame_div9 (dir : Bool) {ph : ℕ} (hph : ph < 9) :
    encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ / 9 = if dir then 1 else 0 := by
  unfold encodeSymFrame
  cases dir <;> simp <;> omega

private theorem encodeSymStack_push_next {d B ph : ℕ} (h19B : 19 ^ (d + 1) ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8)
    (rest : List SymLayerFrame) (hrest_lt : rest.length < d) :
    encodeSymStack rest * 19 + (encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ + 2) =
      encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
    encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ≤ B := by
  refine ⟨?_, ?_⟩
  · cases dir
    · simp only [encodeSymStack, encodeStackBase, encodeSymFrame, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [encodeSymStack, encodeStackBase, encodeSymFrame, ↓reduceIte]
      omega
  · exact ((encodeSymStack_lt_pow _).le.trans
      (Nat.pow_le_pow_right (by decide) (by simp; omega))).trans h19B

/-! ### Phase handlers and single-step stack simulation -/

section StackSimulation

variable (c : ℕ) (I : SymCircuitValueInstance)

private theorem symCvp_addChildSums_call {B k' l₁ l₂ tag : ℕ} {e₁ e₂ : Expr}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (sgn : Bool)
    (hi₁ : (symCvpProgram c).instr l₁ = .assign 20 e₁ l₂)
    (hi₂ : (symCvpProgram c).instr l₂ = .assign 21 e₂ lblAddCh)
    (rg : List ℕ) (ct : List Bool) (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hE : EvalRegs I rg) (h19 : rg.getD 19 0 = k' + 1)
    (he₁ : e₁.eval rg = if sgn then 1 else 0) (hsgnB : (if sgn then 1 else 0) ≤ B)
    (he₂ : e₂.eval (rg.set 20 (if sgn then 1 else 0)) = tag) (htagB : tag ≤ B)
    (hclen : I.flatBitCount ≤ ct.length) :
    ∃ rgX ct1,
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨l₁, rg, ct⟩ ⟨lblAddChExit, rgX, ct1⟩ ∧
      (∀ x ∈ rgX, x ≤ B) ∧ rgX.length = 30 ∧
      (∀ i < 20, rgX.getD i 0 = rg.getD i 0) ∧ rgX.getD 21 0 = tag ∧
      ct1.length = ct.length ∧
      I.decodeBanks ct1 =
        addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ sgn
          (I.decodeBanks ct) ∧
      (∀ idx, I.flatBitCount ≤ idx → ct1.getD idx false = ct.getD idx false) := by
  obtain ⟨hs12, hBC, hlenC, hC_ne, hC_20, hC_21⟩ := Reaches.assign_pair (w := I.encode) (cat := ct)
    (v₁ := if sgn then 1 else 0) (v₂ := tag) hB hlen hi₁ hi₂ he₁ hsgnB he₂ htagB
  have hC_lt20 : ∀ i < 20, ((rg.set 20 (if sgn then 1 else 0)).set 21 tag).getD i 0 = rg.getD i 0 :=
    fun i hi => hC_ne i (by omega) (by omega)
  obtain ⟨rgX, ct1, hadd, hBX, hlenX, hregX, hcl1, hdec1, hoth1⟩ :=
    reaches_addChildSums c I (by omega) hLle sgn _ ct hBC hlenC
      (hE.of_eq (k := 13) le_rfl fun i hi => hC_lt20 i (by omega))
      ((hC_lt20 19 (by omega)).trans h19) (hC_20 (by decide) (by simp)) hclen
  exact ⟨rgX, ct1, hs12.trans hadd, hBX, hlenX,
    fun i hi => (hregX i (by omega)).trans (hC_lt20 i hi),
    (hregX 21 (by omega)).trans (hC_21 (by simp)),
    hcl1, by simpa only [Nat.add_sub_cancel] using hdec1, hoth1⟩

private theorem reaches_symIter_mid {B k' ph : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth)
    (hm1B : I.circuit.maxFanIn + 1 ≤ B)
    (h2k2B : 2 ^ I.bitWidth + 2 ≤ B) (h19_ge : 19 ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8) (heven : ph % 2 = 0) (hphpos : 0 < ph)
    (r4 : List ℕ) (cat : List Bool)
    (hB4 : ∀ x ∈ r4, x ≤ B) (hlen4 : r4.length = 30) (hE4 : EvalRegs I r4)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩)
    (h4_19 : r4.getD 19 0 = k' + 1)
    (hclen : I.flatBitCount ≤ cat.length) :
    ∃ rgM ct2,
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDispatch + 7, r4, cat⟩ ⟨lblAfterMid, rgM, ct2⟩ ∧
      (∀ x ∈ rgM, x ≤ B) ∧ rgM.length = 30 ∧
      (∀ i < 20, rgM.getD i 0 = r4.getD i 0) ∧
      ct2.length = cat.length ∧
      I.decodeBanks ct2 =
        symIterMidOp I hLle dir ph
          (addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ true
            (I.decodeBanks cat)) ∧
      (∀ idx, I.flatBitCount ≤ idx → ct2.getD idx false = cat.getD idx false) := by
  have hLpos : 1 ≤ k' + 1 := by omega
  have hdir_div := encodeSymFrame_div9 dir hph
  have hph_mod := encodeSymFrame_mod9 dir hph
  -- Phase 1: enter `addChildSums(+)` with return tag `ph / 2 ∈ {1, 2, 3}`.
  have hs7 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, hph8, ↓reduceIte] at hs7
  have hs10 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 10 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, heven, Nat.lt_irrefl,
    ↓reduceIte] at hs10
  have hs11 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 11 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, hphpos, ↓reduceIte] at hs11
  obtain ⟨rgX, ct1, hadd1, hBX, hlenX, hX_lt20, hX21, hcl1, hdec1', hoth1⟩ :=
    symCvp_addChildSums_call c I (tag := ph / 2) hLle true
      (codeAt_sym_dispatch c 14 (by decide)) (codeAt_sym_dispatch c 15 (by decide)) r4 cat hB4
      hlen4 hE4 h4_19 rfl (by simp only [↓reduceIte]; omega)
      (by simp only [eval_div, eval_mod, eval_reg, eval_const,
            getD_set_ne (show 20 ≠ 18 by decide), h4_18, hph_mod])
      (by omega) hclen
  have hpreX := ((hs7.trans hs10).trans hs11).trans hadd1
  -- Phase 2: dispatch on `r21 = ph / 2` to `accumLookup(dir)`, `bumpTbl(-)`, or
  -- `accumLookup(!dir)`.
  have hs25 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 25 (by decide))
  simp only [eval_const, eval_reg, hX21, show 0 < ph / 2 by omega, ↓reduceIte] at hs25
  have hs26 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 26 (by decide))
  simp only [eval_reg, eval_const, hX21] at hs26
  have hdiv3 : ph / 2 = 1 ∨ ph / 2 = 2 ∨ ph / 2 = 3 := by omega
  rcases hdiv3 with h1 | h2 | h3
  · simp only [h1, show 1 < 2 by decide, ↓reduceIte] at hs26
    obtain ⟨hs29, hBM0, hlenM0, hM_ne, hM_20⟩ := Reaches.assign_bound (w := I.encode) (cat := ct1)
      (v := if dir then 1 else 0) hBX hlenX (codeAt_sym_addCh c 29 (by decide))
      (by simp only [eval_div, eval_reg, eval_const, hX_lt20 18 (by omega), h4_18, hdir_div])
      (by split_ifs <;> omega)
    have hM_lt20 : ∀ i < 20, (rgX.set 20 (if dir then 1 else 0)).getD i 0 = r4.getD i 0 :=
      fun i hi => (hM_ne i (by omega)).trans (hX_lt20 i hi)
    obtain ⟨rgM, ct2, hmid, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
      reaches_accumLookup c I hLpos hLle hm1B h2k2B dir _ ct1 hBM0 hlenM0
        (hE4.of_eq (k := 13) le_rfl fun i hi => hM_lt20 i (by omega))
        ((hM_lt20 19 (by omega)).trans h4_19) (hM_20 (by simp)) (hcl1.symm ▸ hclen)
    refine ⟨rgM, ct2, (((hpreX.trans hs25).trans hs26).trans hs29).trans hmid, hBM, hlenM,
      fun i hi => (hregM i (by omega)).trans (hM_lt20 i hi), hcl2.trans hcl1, ?_,
      fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩
    rw [hdec2, hdec1']
    simp only [symIterMidOp, h1, ↓reduceIte]
  · simp only [h2, show ¬ 2 < 2 by decide, ↓reduceIte] at hs26
    have hs27 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX
      (codeAt_sym_addCh c 27 (by decide))
    simp only [eval_reg, eval_const, hX21, h2, show 2 < 3 by decide, ↓reduceIte] at hs27
    obtain ⟨hs30, hBM0, hlenM0, hM_ne, hM_20⟩ := Reaches.assign_bound (w := I.encode) (cat := ct1)
      (v := 0) hBX hlenX (codeAt_sym_addCh c 30 (by decide)) rfl (Nat.zero_le _)
    have hM_lt20 : ∀ i < 20, (rgX.set 20 0).getD i 0 = r4.getD i 0 :=
      fun i hi => (hM_ne i (by omega)).trans (hX_lt20 i hi)
    obtain ⟨rgM, ct2, hmid, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
      reaches_bumpTbl c I hLpos hLle false _ ct1 hBM0 hlenM0
        (hE4.of_eq (k := 13) le_rfl fun i hi => hM_lt20 i (by omega))
        ((hM_lt20 19 (by omega)).trans h4_19) (hM_20 (by simp)) (hcl1.symm ▸ hclen)
    refine ⟨rgM, ct2, ((((hpreX.trans hs25).trans hs26).trans hs27).trans hs30).trans hmid, hBM,
      hlenM, fun i hi => (hregM i (by omega)).trans (hM_lt20 i hi), hcl2.trans hcl1, ?_,
      fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩
    rw [hdec2, hdec1']
    simp only [symIterMidOp, h2, show ¬ (2 = 1) by decide, ↓reduceIte]
  · simp only [h3, show ¬ 3 < 2 by decide, ↓reduceIte] at hs26
    have hs27 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX
      (codeAt_sym_addCh c 27 (by decide))
    simp only [eval_reg, eval_const, hX21, h3, show ¬ 3 < 3 by decide, ↓reduceIte] at hs27
    have hs28 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX
      (codeAt_sym_addCh c 28 (by decide))
    simp only [eval_reg, eval_const, hX21, h3, show 3 < 4 by decide, ↓reduceIte] at hs28
    have hnotd : 1 - (if dir then 1 else 0) = if !dir then 1 else 0 := by cases dir <;> rfl
    obtain ⟨hs31, hBM0, hlenM0, hM_ne, hM_20⟩ := Reaches.assign_bound (w := I.encode) (cat := ct1)
      (v := if !dir then 1 else 0) hBX hlenX (codeAt_sym_addCh c 31 (by decide))
      (by simp only [eval_sub, eval_const, eval_div, eval_reg, hX_lt20 18 (by omega), h4_18,
            hdir_div, hnotd])
      (by split_ifs <;> omega)
    have hM_lt20 : ∀ i < 20, (rgX.set 20 (if !dir then 1 else 0)).getD i 0 = r4.getD i 0 :=
      fun i hi => (hM_ne i (by omega)).trans (hX_lt20 i hi)
    obtain ⟨rgM, ct2, hmid, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
      reaches_accumLookup c I hLpos hLle hm1B h2k2B (!dir) _ ct1 hBM0 hlenM0
        (hE4.of_eq (k := 13) le_rfl fun i hi => hM_lt20 i (by omega))
        ((hM_lt20 19 (by omega)).trans h4_19) (hM_20 (by simp)) (hcl1.symm ▸ hclen)
    refine ⟨rgM, ct2,
      (((((hpreX.trans hs25).trans hs26).trans hs27).trans hs28).trans hs31).trans hmid, hBM, hlenM,
      fun i hi => (hregM i (by omega)).trans (hM_lt20 i hi), hcl2.trans hcl1, ?_,
      fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩
    rw [hdec2, hdec1']
    simp only [symIterMidOp, h3, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide, ↓reduceIte]

private theorem reaches_symIter_phase0 {B k' : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth)
    (hn1B : I.circuit.numInputs + 1 ≤ B) (h19_ge : 19 ≤ B)
    (dir : Bool) (r4 : List ℕ) (cat : List Bool)
    (hB4 : ∀ x ∈ r4, x ≤ B) (hlen4 : r4.length = 30) (hE4 : EvalRegs I r4)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨0, by decide⟩⟩)
    (h4_19 : r4.getD 19 0 = k' + 1)
    (hclen : I.flatBitCount ≤ cat.length) :
    ∃ rgM ct2,
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDispatch + 7, r4, cat⟩ ⟨lblAfterMid, rgM, ct2⟩ ∧
      (∀ x ∈ rgM, x ≤ B) ∧ rgM.length = 30 ∧
      (∀ i < 20, rgM.getD i 0 = r4.getD i 0) ∧
      ct2.length = cat.length ∧
      I.decodeBanks ct2 =
        bumpTbl I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ true
          (applyLeaves I.circuit I.input ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ dir
            (I.decodeBanks cat)) ∧
      (∀ idx, I.flatBitCount ≤ idx → ct2.getD idx false = cat.getD idx false) := by
  have hLpos : 1 ≤ k' + 1 := by omega
  have hdir_div := encodeSymFrame_div9 dir (by decide : 0 < 9)
  have hph_mod := encodeSymFrame_mod9 dir (by decide : 0 < 9)
  have hs7 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, show 0 < 8 by decide,
    ↓reduceIte] at hs7
  have hs10 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 10 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, show ¬ 0 < 0 % 2 by decide,
    ↓reduceIte] at hs10
  have hs11 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 11 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, Nat.lt_irrefl, ↓reduceIte] at hs11
  obtain ⟨hs123, hBA, hlenA, hA_ne, hA_20, hA_21⟩ :=
    Reaches.assign_pair (w := I.encode) (cat := cat)
    (v₁ := if dir then 1 else 0) (v₂ := 1) hB4 hlen4 (codeAt_sym_dispatch c 12 (by decide))
    (codeAt_sym_dispatch c 13 (by decide))
    (by simp only [eval_div, eval_reg, eval_const, h4_18, hdir_div])
    (by split_ifs <;> omega) rfl (by omega)
  have hA_lt20 : ∀ i < 20, ((r4.set 20 (if dir then 1 else 0)).set 21 1).getD i 0 = r4.getD i 0 :=
    fun i hi => hA_ne i (by omega) (by omega)
  obtain ⟨rgE, ct1, happ, hBE, hlenE, hregE, hcl1, hdec1, hoth1⟩ :=
    reaches_applyLeaves c I hLle hn1B dir _ cat hBA hlenA
      (hE4.of_eq (k := 13) le_rfl fun i hi => hA_lt20 i (by omega))
      ((hA_lt20 19 (by omega)).trans h4_19) (hA_20 (by decide) (by simp)) hclen
  have hE21 : rgE.getD 21 0 = 1 := (hregE 21 (by omega)).trans (hA_21 (by simp))
  have hsE20 := Reaches.lt (w := I.encode) (cat := ct1) hBE hlenE
    (codeAt_sym_apply c 20 (by decide))
  simp only [eval_const, eval_reg, hE21, Nat.zero_lt_one, ↓reduceIte] at hsE20
  obtain ⟨hsE21, hBB, hlenB, hB_ne, hB_20⟩ := Reaches.assign_bound (w := I.encode) (cat := ct1)
    (v := 1) hBE hlenE (codeAt_sym_apply c 21 (by decide)) rfl (by omega)
  have hB_lt20 : ∀ i < 20, (rgE.set 20 1).getD i 0 = r4.getD i 0 :=
    fun i hi => (hB_ne i (by omega)).trans ((hregE i (by omega)).trans (hA_lt20 i hi))
  obtain ⟨rgM, ct2, hbmp, hBM, hlenM, hregM, hcl2, hdec2, hoth2⟩ :=
    reaches_bumpTbl c I hLpos hLle true _ ct1 hBB hlenB
      (hE4.of_eq (k := 13) le_rfl fun i hi => hB_lt20 i (by omega))
      ((hB_lt20 19 (by omega)).trans h4_19) (hB_20 (by simp)) (hcl1.symm ▸ hclen)
  exact ⟨rgM, ct2,
    ((((((hs7.trans hs10).trans hs11).trans hs123).trans happ).trans hsE20).trans hsE21).trans hbmp,
    hBM, hlenM, fun i hi => (hregM i (by omega)).trans (hB_lt20 i hi), hcl2.trans hcl1,
    by rw [hdec2, hdec1], fun idx hidx => (hoth2 idx hidx).trans (hoth1 idx hidx)⟩

private theorem reaches_symIter_odd {B ph : ℕ}
    (h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8) (hodd : ph % 2 = 1)
    (rest : List SymLayerFrame) (hrest_lt : rest.length < I.circuit.maxDepth)
    (r4 : List ℕ) (cat : List Bool)
    (hB4 : ∀ x ∈ r4, x ≤ B) (hlen4 : r4.length = 30)
    (h4_16 : r4.getD 16 0 = encodeSymStack rest) (h4_17 : r4.getD 17 0 = rest.length)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩) :
    ∃ rg', (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDispatch + 7, r4, cat⟩ ⟨lblDispatch, rg', cat⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 16, rg'.getD i 0 = r4.getD i 0) ∧
      rg'.getD 16 0 =
        encodeSymStack (⟨decide (ph / 2 % 2 = 0), ⟨0, by decide⟩⟩ ::
          ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
      rg'.getD 17 0 = rest.length + 1 := by
  let cd : Bool := decide (ph / 2 % 2 = 0)
  have hph_mod := encodeSymFrame_mod9 dir hph
  obtain ⟨hnext_enc, hpush1_B⟩ := encodeSymStack_push_next h19B dir hph hph8 rest hrest_lt
  have hpush2_B :
      encodeSymStack (⟨cd, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ≤ B :=
    ((encodeSymStack_lt_pow _).le.trans
      (Nat.pow_le_pow_right (by decide) (by simp; omega))).trans h19B
  have hlen_B : rest.length + 1 ≤ B := by
    have h1 : rest.length + 1 ≤ 19 ^ (I.circuit.maxDepth + 1) := by
      have := Nat.lt_pow_self (a := 19) (by decide) (n := I.circuit.maxDepth + 1)
      omega
    exact h1.trans h19B
  have hs7 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, hph8, ↓reduceIte] at hs7
  have hs10 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 10 (by decide))
  simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod, hodd, Nat.zero_lt_one,
    ↓reduceIte] at hs10
  let s1 := encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest)
  obtain ⟨hs16, hB17, hlen17, h17_ne, h17_16'⟩ := Reaches.assign_bound (w := I.encode) (cat := cat)
    (v := s1) hB4 hlen4 (codeAt_sym_dispatch c 16 (by decide))
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, h4_16, h4_18, hnext_enc, s1]) hpush1_B
  have h17_18 : (r4.set 16 s1).getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ :=
    (h17_ne 18 (by decide)).trans h4_18
  have h17_16 : (r4.set 16 s1).getD 16 0 = s1 := h17_16' (by simp)
  have hs17 := Reaches.lt (w := I.encode) (cat := cat) hB17 hlen17
    (codeAt_sym_dispatch c 17 (by decide))
  simp only [eval_const, eval_mod, eval_div, eval_reg, h17_18, hph_mod] at hs17
  let s2 := encodeSymStack (⟨cd, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest)
  let r20 := (r4.set 16 s1).set 16 s2
  have hto20 : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨lblDispatch + 17, r4.set 16 s1, cat⟩ ⟨lblDispatch + 20, r20, cat⟩ := by
    have hpush_step : ∀ {l δ : ℕ},
        (symCvpProgram c).instr l = .assign 16 (add (mul (reg 16) (const 19)) (const δ))
          (lblDispatch + 20) →
        s1 * 19 + δ = s2 →
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨l, r4.set 16 s1, cat⟩ ⟨lblDispatch + 20, r20, cat⟩ := fun hi hδ =>
      (Reaches.assign_bound (w := I.encode) (cat := cat) (v := s2) hB17 hlen17 hi
        (by simp only [eval_add, eval_mul, eval_reg, eval_const, h17_16, hδ]) hpush2_B).1
    by_cases hdiv0 : ph / 2 % 2 = 0
    · simp only [hdiv0, Nat.lt_irrefl, ↓reduceIte] at hs17
      exact hs17.trans (hpush_step (codeAt_sym_dispatch c 18 (by decide))
        (by simp [s2, s1, cd, hdiv0, encodeStackBase, encodeSymFrame]))
    · simp only [show 0 < ph / 2 % 2 by omega, ↓reduceIte] at hs17
      exact hs17.trans (hpush_step (codeAt_sym_dispatch c 19 (by decide))
        (by simp [s2, s1, cd, hdiv0, encodeStackBase, encodeSymFrame]))
  have hB20 : ∀ x ∈ r20, x ≤ B := List.forall_mem_set_of_forall_mem hB17 hpush2_B
  have hlen20 : r20.length = 30 := by simpa [r20] using hlen17
  obtain ⟨hs20, hB', hlen', h20_ne, h20_17'⟩ := Reaches.assign_bound (w := I.encode) (cat := cat)
    (v := rest.length + 1) hB20 hlen20 (codeAt_sym_dispatch c 20 (by decide))
    (by simp only [eval_add, eval_reg, eval_const, r20, getD_set_ne (show 16 ≠ 17 by decide),
          h4_17]) hlen_B
  exact ⟨r20.set 17 (rest.length + 1), (((hs7.trans hs10).trans hs16).trans hto20).trans hs20,
    hB', hlen', fun i hi => (h20_ne i (by omega)).trans
      ((getD_set_ne (show 16 ≠ i by omega)).trans (h17_ne i (by omega))),
    (h20_ne 16 (by decide)).trans
      (getD_set_self (show 16 < (r4.set 16 s1).length by simp [hlen4])),
    h20_17' (by simp)⟩

private theorem reaches_symIter_phase8 {B k' : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (h19_ge : 19 ≤ B)
    (dir : Bool) (r4 : List ℕ) (cat : List Bool)
    (hB4 : ∀ x ∈ r4, x ≤ B) (hlen4 : r4.length = 30) (hE4 : EvalRegs I r4)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨8, by decide⟩⟩)
    (h4_19 : r4.getD 19 0 = k' + 1)
    (hclen : I.flatBitCount ≤ cat.length) :
    ∃ rgX ct1,
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDispatch + 7, r4, cat⟩ ⟨lblPopRest, rgX, ct1⟩ ∧
      (∀ x ∈ rgX, x ≤ B) ∧ rgX.length = 30 ∧
      (∀ i < 20, rgX.getD i 0 = r4.getD i 0) ∧
      ct1.length = cat.length ∧
      I.decodeBanks ct1 =
        addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ true
          (I.decodeBanks cat) ∧
      (∀ idx, I.flatBitCount ≤ idx → ct1.getD idx false = cat.getD idx false) := by
  have hph_mod := encodeSymFrame_mod9 dir (by decide : 8 < 9)
  have hs7 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 7 (by decide))
  simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod, Nat.lt_irrefl, ↓reduceIte] at hs7
  obtain ⟨rgX, ct1, hadd, hBX, hlenX, hX_lt20, hX21, hcl1, hdec1, hoth1⟩ :=
    symCvp_addChildSums_call c I (tag := 4) hLle true
      (codeAt_sym_dispatch c 8 (by decide)) (codeAt_sym_dispatch c 9 (by decide)) r4 cat hB4 hlen4
      hE4 h4_19 rfl (by simp only [↓reduceIte]; omega) rfl (by omega) hclen
  have hs25 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 25 (by decide))
  simp only [eval_const, eval_reg, hX21, show 0 < 4 by decide, ↓reduceIte] at hs25
  have hs26 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 26 (by decide))
  simp only [eval_reg, eval_const, hX21, show ¬ 4 < 2 by decide, ↓reduceIte] at hs26
  have hs27 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 27 (by decide))
  simp only [eval_reg, eval_const, hX21, show ¬ 4 < 3 by decide, ↓reduceIte] at hs27
  have hs28 := Reaches.lt (w := I.encode) (cat := ct1) hBX hlenX (codeAt_sym_addCh c 28 (by decide))
  simp only [eval_reg, eval_const, hX21, Nat.lt_irrefl, ↓reduceIte] at hs28
  exact ⟨rgX, ct1, ((((hs7.trans hadd).trans hs25).trans hs26).trans hs27).trans hs28,
    hBX, hlenX, hX_lt20, hcl1, hdec1, hoth1⟩

private theorem reaches_symIter_finishEven {B k' ph : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth)
    (h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8)
    (rest : List SymLayerFrame) (hrest_lt : rest.length < I.circuit.maxDepth)
    (rgM : List ℕ) (ctM : List Bool)
    (hBM : ∀ x ∈ rgM, x ≤ B) (hlenM : rgM.length = 30) (hEM : EvalRegs I rgM)
    (hM16 : rgM.getD 16 0 = encodeSymStack rest) (hM17 : rgM.getD 17 0 = rest.length)
    (hM18 : rgM.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩) (hM19 : rgM.getD 19 0 = k' + 1)
    (hCM : I.flatBitCount ≤ ctM.length) :
    ∃ rg' ct',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblAfterMid, rgM, ctM⟩ ⟨lblDispatch, rg', ct'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 16, rg'.getD i 0 = rgM.getD i 0) ∧
      rg'.getD 16 0 = encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
      rg'.getD 17 0 = rest.length ∧
      ct'.length = ctM.length ∧
      I.decodeBanks ct' =
        addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ false
          (I.decodeBanks ctM) ∧
      (∀ idx, I.flatBitCount ≤ idx → ct'.getD idx false = ctM.getD idx false) := by
  obtain ⟨hnext_enc, hpush1_B⟩ := encodeSymStack_push_next h19B dir hph hph8 rest hrest_lt
  obtain ⟨rgX, ct', hadd, hBX, hlenX, hX_lt20, hX21, hcl', hdec', hoth'⟩ :=
    symCvp_addChildSums_call c I hLle false
      (codeAt_sym_accum c 31 (by decide)) (codeAt_sym_accum c 32 (by decide)) rgM ctM hBM hlenM
      hEM hM19 rfl (Nat.zero_le _) rfl (Nat.zero_le _) hCM
  have hsX := Reaches.lt (w := I.encode) (cat := ct') hBX hlenX (codeAt_sym_addCh c 25 (by decide))
  simp only [eval_const, eval_reg, hX21, Nat.lt_irrefl, ↓reduceIte] at hsX
  obtain ⟨hsP, hB', hlen', hne', hself'⟩ := Reaches.assign_bound (w := I.encode) (cat := ct') hBX
    hlenX (codeAt_sym_dispatch c 21 (by decide))
    (by simp only [eval_add, eval_mul, eval_reg, eval_const, (hX_lt20 16 (by omega)).trans hM16,
          (hX_lt20 18 (by omega)).trans hM18, hnext_enc]) hpush1_B
  exact ⟨_, ct', (hadd.trans hsX).trans hsP, hB', hlen',
    fun i hi => (hne' i (by omega)).trans (hX_lt20 i (by omega)),
    hself' (by simp),
    (hne' 17 (by decide)).trans ((hX_lt20 17 (by omega)).trans hM17), hcl', hdec', hoth'⟩

private theorem reaches_symIter_oneStep {B : ℕ} (hBnd : EvalBounds I B)
    (f : SymLayerFrame) (rest : List SymLayerFrame) (hrest : rest.length ≤ I.circuit.maxDepth)
    (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) (hE : EvalRegs I regs)
    (h16 : regs.getD 16 0 = encodeSymStack (f :: rest))
    (h17 : regs.getD 17 0 = rest.length)
    (hclen : I.flatBitCount ≤ cat.length) :
    ∃ regs' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDispatch, regs, cat⟩ ⟨lblDispatch, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 16, regs'.getD i 0 = regs.getD i 0) ∧
      regs'.getD 16 0 =
        encodeSymStack (symLayerIterStep I.circuit I.input (f :: rest, I.decodeBanks cat)).1 ∧
      ((symLayerIterStep I.circuit I.input (f :: rest, I.decodeBanks cat)).1 ≠ [] →
        regs'.getD 17 0 =
          (symLayerIterStep I.circuit I.input (f :: rest, I.decodeBanks cat)).1.length - 1) ∧
      cat'.length = cat.length ∧
      I.decodeBanks cat' = (symLayerIterStep I.circuit I.input (f :: rest, I.decodeBanks cat)).2 ∧
      (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  let d := I.circuit.maxDepth
  let res := symLayerIterStep I.circuit I.input (f :: rest, I.decodeBanks cat)
  have hpos : 0 < encodeSymStack (f :: rest) := encodeStackBase_cons_pos 19 encodeSymFrame f rest
  have hflt : encodeSymFrame f < 18 := encodeSymFrame_lt f
  have h19_ge : 19 ≤ B := hBnd.h19_ge
  have hrest_B : encodeSymStack rest ≤ B :=
    ((encodeSymStack_lt_pow rest).le.trans (by nat_log)).trans hBnd.h19B
  -- Phase 1: pop frame `f` into `r18`, rest stack into `r16`, and compute `curL = d - restLen`.
  have hs0 := Reaches.lt (w := I.encode) (cat := cat) hB hlen (codeAt_sym_dispatch c 0 (by decide))
  simp only [eval_const, eval_reg, h16, hpos, ↓reduceIte] at hs0
  obtain ⟨hs12, hB3, hlen3, h3_ne, h3_18, h3_16⟩ := Reaches.assign_pair (w := I.encode) (cat := cat)
    (v₁ := encodeSymFrame f) (v₂ := encodeSymStack rest) hB hlen
    (codeAt_sym_dispatch c 1 (by decide)) (codeAt_sym_dispatch c 2 (by decide))
    (by simp only [eval_sub, eval_mod, eval_reg, eval_const, h16, encodeSymStack,
          encodeStackBase_cons_mod (B := 19) (enc := encodeSymFrame) (f := f) (by omega) rest])
    (by omega)
    (by simp only [eval_div, eval_reg, eval_const, getD_set_ne (show 18 ≠ 16 by decide), h16,
          encodeSymStack,
          encodeStackBase_cons_div (B := 19) (enc := encodeSymFrame) (f := f) (by omega) rest])
    hrest_B
  obtain ⟨hs3, hB4, hlen4, h4_ne, h4_19'⟩ := Reaches.assign_bound (w := I.encode) (cat := cat)
    (v := d - rest.length) hB3 hlen3 (codeAt_sym_dispatch c 3 (by decide))
    (by simp only [eval_sub, eval_reg, h3_ne 0 (by decide) (by decide), hE.setup.r0,
          h3_ne 17 (by decide) (by decide), h17, d])
    (by have := hBnd.hdB; omega)
  set r4 := ((regs.set 18 (encodeSymFrame f)).set 16 (encodeSymStack rest)).set 19 (d - rest.length)
  have h4_lt16 : ∀ i < 16, r4.getD i 0 = regs.getD i 0 :=
    fun i hi => (h4_ne i (by omega)).trans (h3_ne i (by omega) (by omega))
  have h4_16 : r4.getD 16 0 = encodeSymStack rest :=
    (h4_ne 16 (by decide)).trans (h3_16 (by simp))
  have h4_17 : r4.getD 17 0 = rest.length :=
    (h4_ne 17 (by decide)).trans ((h3_ne 17 (by decide) (by decide)).trans h17)
  have h4_18 : r4.getD 18 0 = encodeSymFrame f :=
    (h4_ne 18 (by decide)).trans (h3_18 (by decide) (by simp))
  have h4_19 : r4.getD 19 0 = d - rest.length := h4_19' (by simp)
  have hpre4 := (hs0.trans hs12).trans hs3
  have hs4 := Reaches.lt (w := I.encode) (cat := cat) hB4 hlen4
    (codeAt_sym_dispatch c 4 (by decide))
  simp only [eval_const, eval_reg, h4_19] at hs4
  have hdoPop : ∀ (rgP : List ℕ) (ctP : List Bool),
      (∀ x ∈ rgP, x ≤ B) → rgP.length = 30 → (∀ i < 16, rgP.getD i 0 = regs.getD i 0) →
      rgP.getD 16 0 = encodeSymStack rest → rgP.getD 17 0 = rest.length →
      ∃ rg', (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨lblPopRest, rgP, ctP⟩ ⟨lblDispatch, rg', ctP⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ (∀ i < 16, rg'.getD i 0 = regs.getD i 0) ∧
        rg'.getD 16 0 = encodeSymStack rest ∧ (rest ≠ [] → rg'.getD 17 0 = rest.length - 1) := by
    intro rgP ctP hBP hlenP hPlt hP16 hP17
    obtain ⟨hsP, hB', hlen', hne', h17'⟩ := Reaches.assign_bound (w := I.encode) (cat := ctP)
      (v := rest.length - 1) hBP hlenP (codeAt_sym_dispatch c 22 (by decide))
      (by simp only [eval_sub, eval_reg, eval_const, hP17]) (by have := hBnd.hdB; omega)
    exact ⟨rgP.set 17 (rest.length - 1), hsP, hB', hlen',
      fun i hi => (hne' i (by omega)).trans (hPlt i hi), (hne' 16 (by decide)).trans hP16,
      fun _ => h17' (by simp)⟩
  -- Phase 2: dispatch on `curL = 0` vs. `curL = k' + 1`.
  cases hk : d - rest.length with
  | zero =>
    have hres_eq : res = (rest, applyLeaves I.circuit I.input ⟨0, Nat.zero_lt_succ _⟩ f.dir
        (I.decodeBanks cat)) := by
      dsimp only [res, symLayerIterStep]
      split
      · rfl
      · omega
    simp only [hk, Nat.lt_irrefl, ↓reduceIte] at hs4
    obtain ⟨hs56, hBA, hlenA, hA_ne, hA_20, hA_21⟩ :=
      Reaches.assign_pair (w := I.encode) (cat := cat)
      (v₁ := if f.dir then 1 else 0) (v₂ := 0) hB4 hlen4 (codeAt_sym_dispatch c 5 (by decide))
      (codeAt_sym_dispatch c 6 (by decide))
      (by simp only [eval_div, eval_reg, eval_const, h4_18, encodeSymFrame_div9 f.dir f.phase.isLt])
      (by split_ifs <;> omega) rfl (Nat.zero_le _)
    have hA_lt20 : ∀ i < 20,
        ((r4.set 20 (if f.dir then 1 else 0)).set 21 0).getD i 0 = r4.getD i 0 :=
      fun i hi => hA_ne i (by omega) (by omega)
    obtain ⟨rgE, cat1, happ, hBE, hlenE, hregE, hcl1, hdec1, hoth1⟩ :=
      reaches_applyLeaves c I (Nat.zero_le d) hBnd.hn1B f.dir _ cat hBA hlenA
        (hE.of_eq (k := 13) le_rfl fun i hi => (hA_lt20 i (by omega)).trans (h4_lt16 i (by omega)))
        (by rw [hA_lt20 19 (by omega), h4_19, hk]) (hA_20 (by decide) (by simp))
        hclen
    have hE21 : rgE.getD 21 0 = 0 := (hregE 21 (by omega)).trans (hA_21 (by simp))
    have hsE := Reaches.lt (w := I.encode) (cat := cat1) hBE hlenE
      (codeAt_sym_apply c 20 (by decide))
    simp only [eval_const, eval_reg, hE21, Nat.lt_irrefl, ↓reduceIte] at hsE
    obtain ⟨rg', hpop, hB', hlen', hlt16', h16', h17'⟩ :=
      hdoPop rgE cat1 hBE hlenE
        (fun i hi => (hregE i (by omega)).trans ((hA_lt20 i (by omega)).trans (h4_lt16 i hi)))
        ((hregE 16 (by omega)).trans ((hA_lt20 16 (by omega)).trans h4_16))
        ((hregE 17 (by omega)).trans ((hA_lt20 17 (by omega)).trans h4_17))
    change ∃ regs' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDispatch, regs, cat⟩ ⟨lblDispatch, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 16, regs'.getD i 0 = regs.getD i 0) ∧
      regs'.getD 16 0 = encodeSymStack res.1 ∧
      (res.1 ≠ [] → regs'.getD 17 0 = res.1.length - 1) ∧
      cat'.length = cat.length ∧
      I.decodeBanks cat' = res.2 ∧
      (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false)
    rw [hres_eq]
    exact ⟨rg', cat1, ((((hpre4.trans hs4).trans hs56).trans happ).trans hsE).trans hpop,
      hB', hlen', hlt16', h16', h17', hcl1, hdec1, hoth1⟩
  | succ k' =>
    have hLle : k' + 1 ≤ d := by omega
    simp only [hk, Nat.zero_lt_succ, ↓reduceIte] at hs4
    have hpre7 := hpre4.trans hs4
    rcases f with ⟨dir, ⟨ph, hph⟩⟩
    have hE4 : EvalRegs I r4 := hE.of_eq (k := 13) le_rfl fun i hi => h4_lt16 i (by omega)
    have h4_19s : r4.getD 19 0 = k' + 1 := h4_19.trans hk
    have hres_succ : res =
        let L : Fin (d + 1) := ⟨k' + 1, Nat.lt_succ_of_le hLle⟩
        let Lprev : Fin (d + 1) := ⟨k', by omega⟩
        match (⟨ph, hph⟩ : Fin 9) with
        | ⟨0, _⟩ => (⟨dir, ⟨1, by decide⟩⟩ :: rest,
            addChildSums I.circuit L Lprev false
              (bumpTbl I.circuit L true
                (applyLeaves I.circuit I.input L dir (I.decodeBanks cat))))
        | ⟨1, _⟩ => (⟨true, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨2, by decide⟩⟩ :: rest, I.decodeBanks cat)
        | ⟨2, _⟩ => (⟨dir, ⟨3, by decide⟩⟩ :: rest,
            addChildSums I.circuit L Lprev false
              (accumLookup I.circuit L dir
                (addChildSums I.circuit L Lprev true (I.decodeBanks cat))))
        | ⟨3, _⟩ =>
            (⟨false, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨4, by decide⟩⟩ :: rest, I.decodeBanks cat)
        | ⟨4, _⟩ => (⟨dir, ⟨5, by decide⟩⟩ :: rest,
            addChildSums I.circuit L Lprev false
              (bumpTbl I.circuit L false
                (addChildSums I.circuit L Lprev true (I.decodeBanks cat))))
        | ⟨5, _⟩ => (⟨true, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨6, by decide⟩⟩ :: rest, I.decodeBanks cat)
        | ⟨6, _⟩ => (⟨dir, ⟨7, by decide⟩⟩ :: rest,
            addChildSums I.circuit L Lprev false
              (accumLookup I.circuit L (!dir)
                (addChildSums I.circuit L Lprev true (I.decodeBanks cat))))
        | ⟨7, _⟩ =>
            (⟨false, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨8, by decide⟩⟩ :: rest, I.decodeBanks cat)
        | ⟨8, _⟩ => (rest, addChildSums I.circuit L Lprev true (I.decodeBanks cat)) := by
      dsimp only [res, symLayerIterStep]
      split
      · omega
      · rename_i k'' _
        have hk'' : k'' = k' := by omega
        subst hk''
        rfl
    have hfinishEven : ∀ (hph8 : ph < 8) (rgM : List ℕ) (ctM : List Bool),
        (∀ x ∈ rgM, x ≤ B) → rgM.length = 30 → (∀ i < 20, rgM.getD i 0 = r4.getD i 0) →
        ctM.length = cat.length →
        (∀ idx, I.flatBitCount ≤ idx → ctM.getD idx false = cat.getD idx false) →
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨lblDispatch + 7, r4, cat⟩ ⟨lblAfterMid, rgM, ctM⟩ →
        ∃ rg' ct',
          (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
            ⟨lblDispatch, regs, cat⟩ ⟨lblDispatch, rg', ct'⟩ ∧
          (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ (∀ i < 16, rg'.getD i 0 = regs.getD i 0) ∧
          rg'.getD 16 0 = encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
          (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest ≠ [] → rg'.getD 17 0 = rest.length) ∧
          ct'.length = cat.length ∧
          I.decodeBanks ct' =
            addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ false
              (I.decodeBanks ctM) ∧
          (∀ idx, I.flatBitCount ≤ idx → ct'.getD idx false = cat.getD idx false) := by
      intro hph8 rgM ctM hBM hlenM hMlt hclM hothM htoM
      obtain ⟨rg', ct', hfin, hB', hlen', hlt16', h16', h17', hcl', hdec', hoth'⟩ :=
        reaches_symIter_finishEven c I hLle hBnd.h19B dir hph hph8
          rest (by omega) rgM ctM hBM hlenM
          (hE4.of_eq (k := 13) le_rfl fun i hi => hMlt i (by omega))
          ((hMlt 16 (by omega)).trans h4_16) ((hMlt 17 (by omega)).trans h4_17)
          ((hMlt 18 (by omega)).trans h4_18) ((hMlt 19 (by omega)).trans h4_19s)
          (hclM.symm ▸ hclen)
      exact ⟨rg', ct', (hpre7.trans htoM).trans hfin, hB', hlen',
        fun i hi => (hlt16' i hi).trans ((hMlt i (by omega)).trans (h4_lt16 i hi)),
        h16', fun _ => h17', hcl'.trans hclM, hdec',
        fun idx hidx => (hoth' idx hidx).trans (hothM idx hidx)⟩
    clear hs0 hs12 hs3 hs4 hpre4 hpos hflt hrest_B
    change ∃ regs' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDispatch, regs, cat⟩ ⟨lblDispatch, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 16, regs'.getD i 0 = regs.getD i 0) ∧
      regs'.getD 16 0 = encodeSymStack res.1 ∧
      (res.1 ≠ [] → regs'.getD 17 0 = res.1.length - 1) ∧
      cat'.length = cat.length ∧
      I.decodeBanks cat' = res.2 ∧
      (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false)
    rcases (by omega : ph = 0 ∨ (ph = 1 ∨ ph = 3 ∨ ph = 5 ∨ ph = 7) ∨
        (ph = 2 ∨ ph = 4 ∨ ph = 6) ∨ ph = 8) with h0 | hodd | hmid | h8
    · subst h0
      obtain ⟨rgM, ct2, hp0, hBM, hlenM, hM_lt20, hcl2, hdec2, hoth2⟩ :=
        reaches_symIter_phase0 c I hLle hBnd.hn1B h19_ge dir r4 cat
          hB4 hlen4 hE4 h4_18 h4_19s hclen
      obtain ⟨rg', ct', hr, hB', hlen', hlt, h16', h17', hcl', hdec', hoth'⟩ :=
        hfinishEven (by decide) rgM ct2 hBM hlenM hM_lt20 hcl2 hoth2 hp0
      rw [hres_succ]
      dsimp only
      exact ⟨rg', ct', hr, hB', hlen', hlt, h16', h17', hcl', hdec'.trans (congrArg _ hdec2),
        hoth'⟩
    · rcases hodd with rfl | rfl | rfl | rfl <;>
      · obtain ⟨rg', hrun, hB', hlen', hlt, h16', h17'⟩ :=
          reaches_symIter_odd c I hBnd.h19B dir (by decide) (by decide) rfl rest (by omega) r4 cat
            hB4 hlen4 h4_16 h4_17 h4_18
        rw [hres_succ]
        dsimp only
        exact ⟨rg', cat, hpre7.trans hrun, hB', hlen', fun i hi => (hlt i hi).trans (h4_lt16 i hi),
          h16', fun _ => h17', rfl, rfl, fun _ _ => rfl⟩
    · rcases hmid with rfl | rfl | rfl <;>
      · obtain ⟨rgM, ct2, hmidR, hBM, hlenM, hM_lt20, hcl2, hdec2, hoth2⟩ :=
          reaches_symIter_mid c I hLle hBnd.hm1B hBnd.h2k2B h19_ge dir
            (by decide) (by decide) rfl (by decide) r4 cat hB4 hlen4 hE4 h4_18 h4_19s hclen
        obtain ⟨rg', ct', hr, hB', hlen', hlt, h16', h17', hcl', hdec', hoth'⟩ :=
          hfinishEven (by decide) rgM ct2 hBM hlenM hM_lt20 hcl2 hoth2 hmidR
        rw [hres_succ]
        dsimp only
        exact ⟨rg', ct', hr, hB', hlen', hlt, h16', h17', hcl', hdec'.trans (congrArg _ hdec2),
          hoth'⟩
    · subst h8
      obtain ⟨rgX, ct1, hp8, hBX, hlenX, hX_lt20, hcl1, hdec1, hoth1⟩ :=
        reaches_symIter_phase8 c I hLle h19_ge dir r4 cat hB4 hlen4
          hE4 h4_18 h4_19s hclen
      obtain ⟨rg', hpop, hB', hlen', hlt16', h16', h17'⟩ :=
        hdoPop rgX ct1 hBX hlenX (fun i hi => (hX_lt20 i (by omega)).trans (h4_lt16 i hi))
          ((hX_lt20 16 (by omega)).trans h4_16) ((hX_lt20 17 (by omega)).trans h4_17)
      rw [hres_succ]
      dsimp only
      exact ⟨rg', ct1, (hpre7.trans hp8).trans hpop, hB', hlen', hlt16', h16', h17', hcl1, hdec1,
        hoth1⟩

/-! ### Full pass and top-level catalytic driver -/

private theorem reaches_symPass {B : ℕ} (hBnd : EvalBounds I B)
    (dir : Bool) (regs : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) (hE : EvalRegs I regs)
    (h16 : regs.getD 16 0 = encodeSymStack [⟨dir, ⟨0, by decide⟩⟩])
    (h17 : regs.getD 17 0 = 0)
    (hclen : I.flatBitCount ≤ cat.length) :
    ∃ regs' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDispatch, regs, cat⟩ ⟨lblDriverRet, regs', cat'⟩ ∧
      (∀ x ∈ regs', x ≤ B) ∧ regs'.length = 30 ∧
      (∀ i < 16, regs'.getD i 0 = regs.getD i 0) ∧
      cat'.length = cat.length ∧
      I.decodeBanks cat' = layerExec I.circuit I.input I.circuit.maxDepth le_rfl dir
        (I.decodeBanks cat) ∧
      (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  let d := I.circuit.maxDepth
  have hsteps : ∀ (t : ℕ) (stk : List SymLayerFrame) (rg : List ℕ) (ct : List Bool),
      stk.length ≤ d + 1 →
      (∀ x ∈ rg, x ≤ B) → rg.length = 30 → EvalRegs I rg →
      rg.getD 16 0 = encodeSymStack stk → (stk ≠ [] → rg.getD 17 0 = stk.length - 1) →
      I.flatBitCount ≤ ct.length →
      let res := (symLayerIterStep I.circuit I.input)^[t] (stk, I.decodeBanks ct)
      ∃ rg' ct',
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨lblDispatch, rg, ct⟩ ⟨lblDispatch, rg', ct'⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
        (∀ i < 16, rg'.getD i 0 = rg.getD i 0) ∧
        rg'.getD 16 0 = encodeSymStack res.1 ∧
        (res.1 ≠ [] → rg'.getD 17 0 = res.1.length - 1) ∧
        ct'.length = ct.length ∧ I.decodeBanks ct' = res.2 ∧
        (∀ idx, I.flatBitCount ≤ idx → ct'.getD idx false = ct.getD idx false) := by
    intro t
    induction t with
    | zero =>
      intro stk rg ct _ hBg hlg _ h16g h17g _
      exact ⟨rg, ct, .refl _, hBg, hlg, fun _ _ => rfl, h16g, h17g, rfl, rfl, fun _ _ => rfl⟩
    | succ t ih =>
      intro stk rg ct hstk hBg hlg hEg h16g h17g hct
      cases stk with
      | nil =>
        have hnil : (symLayerIterStep I.circuit I.input)^[t + 1] ([], I.decodeBanks ct) =
            ([], I.decodeBanks ct) := by
          clear ih
          induction t with
          | zero => rfl
          | succ t' ih' =>
            rw [Function.iterate_succ_apply, symLayerIterStep]
            exact ih'
        simp only [hnil]
        exact ⟨rg, ct, .refl _, hBg, hlg, fun _ _ => rfl, h16g, fun h => absurd rfl h, rfl, rfl,
          fun _ _ => rfl⟩
      | cons f rest =>
        have hrest : rest.length ≤ d := by
          simp only [List.length_cons] at hstk
          omega
        have h17_eq : rg.getD 17 0 = rest.length := by
          simpa using h17g (List.cons_ne_nil f rest)
        obtain ⟨rg1, ct1, h1, hB1, hlen1, hlt1, h16_1, h17_1, hcl1, hdec1, hoth1⟩ :=
          reaches_symIter_oneStep c I hBnd f rest hrest rg ct hBg hlg hEg h16g h17_eq hct
        let st1 := symLayerIterStep I.circuit I.input (f :: rest, I.decodeBanks ct)
        have hstk1 : st1.1.length ≤ d + 1 := by
          have := symLayerIterStep_stack_le I.circuit I.input 1 (f :: rest) hstk (I.decodeBanks ct)
          simpa [st1] using this
        obtain ⟨rg', ct', htail, hB', hlen', hlt', h16', h17', hcl', hdec', hoth'⟩ :=
          ih st1.1 rg1 ct1 hstk1 hB1 hlen1 (hEg.of_eq (by omega) hlt1) h16_1 h17_1 (hcl1.symm ▸ hct)
        have hiter : (symLayerIterStep I.circuit I.input)^[t + 1]
            (f :: rest, I.decodeBanks ct) =
            (symLayerIterStep I.circuit I.input)^[t] (st1.1, I.decodeBanks ct1) := by
          rw [Function.iterate_succ_apply, hdec1]
        rw [hiter]
        exact ⟨rg', ct', h1.trans htail, hB', hlen', fun i hi => (hlt' i hi).trans (hlt1 i hi),
          h16', h17', hcl'.trans hcl1, hdec',
          fun idx hidx => (hoth' idx hidx).trans (hoth1 idx hidx)⟩
  obtain ⟨rg1, ct1, hrun, hB1, hlen1, hlt1, h16_1, _, hcl1, hdec1, hoth1⟩ :=
    hsteps (matPowIterSteps d) [⟨dir, ⟨0, by decide⟩⟩] regs cat (by simp) hB hlen hE h16
      (fun _ => h17) hclen
  have hspec := symLayerIterStep_run_level (N := 2 ^ I.bitWidth) I.circuit I.input d le_rfl []
    (Nat.zero_le _) (Nat.sub_zero _) dir (I.decodeBanks cat)
  rw [hspec] at h16_1 hdec1
  have hs0 := Reaches.lt (w := I.encode) (cat := ct1) hB1 hlen1
    (codeAt_sym_dispatch c 0 (by decide))
  simp only [eval_const, eval_reg, h16_1, encodeStackBase, Nat.lt_irrefl, ↓reduceIte] at hs0
  exact ⟨rg1, ct1, hrun.trans hs0, hB1, hlen1, hlt1, hcl1, hdec1, hoth1⟩

private theorem reaches_driver {B : ℕ} (hBnd : EvalBounds I B)
    (regs : List ℕ) (τ : List Bool)
    (hB : ∀ x ∈ regs, x ≤ B) (hlen : regs.length = 30) (hE : EvalRegs I regs)
    (hclen : I.flatBitCount ≤ τ.length) :
    ∃ cEnd, (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDriver, regs, τ⟩ cEnd ∧
      ValidHaltCfg c B τ I.eval cEnd := by
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let k := I.bitWidth
  have h19_ge : 19 ≤ B := hBnd.h19_ge
  have hreadOut : ∀ {l₀ lExit : ℕ} (rg0 : List ℕ) (ct0 : List Bool),
      (symCvpProgram c).CodeAt l₀ (readCellBlock l₀ lExit (reg 0) (reg 4) (const 0)) →
      (∀ x ∈ rg0, x ≤ B) → rg0.length = 30 → EvalRegs I rg0 →
      I.flatBitCount ≤ ct0.length →
      ∃ rg', (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨l₀, rg0, ct0⟩ ⟨lExit, rg', ct0⟩ ∧
        (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧ (∀ i < 25, rg'.getD i 0 = rg0.getD i 0) ∧
        rg'.getD 25 0 = ((I.decodeBanks ct0).out ⟨d, Nat.lt_succ_self d⟩ I.outGate).val :=
    fun rg0 ct0 hcode hB0 hlen0 hE0 hcl0 =>
      reaches_readCellBlock hcode rfl (slot := 0) (Nat.lt_succ_self d) I.outGate.isLt
        (Nat.zero_lt_succ _)
        (fun a => a.getD 0 0 = d ∧ a.getD 4 0 = I.outGate.val)
        (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 0 (by omega)).trans h1, (heq 4 (by omega)).trans h2⟩)
        (fun _ h => h.1) (fun _ h => h.2) (fun _ _ => rfl)
        rg0 ct0 hB0 hlen0 hE0.setup.r1 hE0.r11 hE0.r12 ⟨hE0.setup.r0, hE0.setup.r4⟩ hcl0
  -- Phase 1: read initial output cell `rho = (out d outGate).val`.
  obtain ⟨rg8, hread0, hB8, hlen8, h8_lt25, h8_25⟩ :=
    hreadOut regs τ (codeAt_sym_driver_read0 c) hB hlen hE hclen
  let st0 := I.decodeBanks τ
  let top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let rho := st0.out top I.outGate
  have hrho_eq : rg8.getD 25 0 = rho.val := h8_25
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hrho_B : rho.val ≤ B := by
    have hlt : rho.val < 2 ^ I.bitWidth := ZMod.val_lt rho
    have := hBnd.h2k2B
    omega
  have hsetPass : ∀ {l₀ pVal stkVal : ℕ} (rg0 : List ℕ) (ct0 : List Bool),
      (symCvpProgram c).instr l₀ = .assign 15 (const pVal) (l₀ + 1) →
      (symCvpProgram c).instr (l₀ + 1) = .assign 16 (const stkVal) (l₀ + 2) →
      (symCvpProgram c).instr (l₀ + 2) = .assign 17 (const 0) lblDispatch →
      (∀ x ∈ rg0, x ≤ B) → rg0.length = 30 → pVal ≤ B → stkVal ≤ B →
      let rg3 := ((rg0.set 15 pVal).set 16 stkVal).set 17 0
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨l₀, rg0, ct0⟩ ⟨lblDispatch, rg3, ct0⟩ ∧
      (∀ x ∈ rg3, x ≤ B) ∧ rg3.length = 30 ∧
      (∀ i < 15, rg3.getD i 0 = rg0.getD i 0) ∧
      rg3.getD 15 0 = pVal ∧ rg3.getD 16 0 = stkVal ∧ rg3.getD 17 0 = 0 := by
    intro l₀ pVal stkVal rg0 ct0 hi0 hi1 hi2 hB0 hlen0 hpB hsB'
    obtain ⟨h01, hB2, hlen2, h2_ne, h2_15, h2_16⟩ := Reaches.assign_pair (w := I.encode)
      (cat := ct0) (v₁ := pVal) (v₂ := stkVal) hB0 hlen0 hi0 hi1 rfl hpB rfl hsB'
    obtain ⟨h2, hB3, hlen3, h3_ne, h3_17⟩ :=
      Reaches.assign_bound (w := I.encode) (cat := ct0) (v := 0) hB2 hlen2 hi2 rfl (Nat.zero_le _)
    exact ⟨h01.trans h2, hB3, hlen3,
      fun i hi => (h3_ne i (by omega)).trans (h2_ne i (by omega) (by omega)),
      (h3_ne 15 (by decide)).trans (h2_15 (by decide) (by simp)),
      (h3_ne 16 (by decide)).trans (h2_16 (by simp)),
      h3_17 (by simp)⟩
  -- Phase 2: launch forward pass (`pass := 0`, `stk := 10`, `restLen := 0`).
  obtain ⟨hs89, hB10, hlen10, h10_ne, h10_13, h10_14⟩ := Reaches.assign_pair (w := I.encode)
    (cat := τ) (v₁ := rho.val) (v₂ := 0) hB8 hlen8 (codeAt_sym_driver c 8 (by decide))
    (codeAt_sym_driver c 9 (by decide)) (by simp only [eval_reg, hrho_eq]) hrho_B rfl
    (Nat.zero_le _)
  obtain ⟨hs1012, hBF0, hlenF0, hF0_lt15, hF0_15, hF0_16, hF0_17⟩ :=
    hsetPass ((rg8.set 13 rho.val).set 14 0) τ (l₀ := lblDriver + 10)
      (codeAt_sym_driver c 10 (by decide)) (codeAt_sym_driver c 11 (by decide))
      (codeAt_sym_driver c 12 (by decide)) hB10 hlen10 (Nat.zero_le _) (by omega)
  have hF_lt13 : ∀ i < 13,
      (((((rg8.set 13 rho.val).set 14 0).set 15 0).set 16 10).set 17 0).getD i 0 =
        regs.getD i 0 :=
    fun i hi => (hF0_lt15 i (by omega)).trans ((h10_ne i (by omega) (by omega)).trans
      (h8_lt25 i (by omega)))
  obtain ⟨rgF, catPlus, hpassF, hBF, hlenF, hFlt16, hclPlus, hdecPlus, hothPlus⟩ :=
    reaches_symPass c I hBnd true _ τ hBF0 hlenF0
      (hE.of_eq le_rfl hF_lt13) (by simpa [encodeStackBase, encodeSymFrame] using hF0_16)
      hF0_17 hclen
  have hF13 : rgF.getD 13 0 = rho.val :=
    (hFlt16 13 (by omega)).trans ((hF0_lt15 13 (by omega)).trans (h10_13 (by decide) (by simp)))
  have hF14 : rgF.getD 14 0 = 0 :=
    (hFlt16 14 (by omega)).trans ((hF0_lt15 14 (by omega)).trans (h10_14 (by simp)))
  have hF15 : rgF.getD 15 0 = 0 := (hFlt16 15 (by omega)).trans hF0_15
  -- Phase 3: read `rho'`, compare with `rho`, and record `ans := I.eval` in `r14`.
  have hs13 := Reaches.lt (w := I.encode) (cat := catPlus) hBF hlenF
    (codeAt_sym_driver c 13 (by decide))
  simp only [eval_const, eval_reg, hF15, Nat.lt_irrefl, ↓reduceIte] at hs13
  have hEF : EvalRegs I rgF :=
    hE.of_eq le_rfl fun i hi => (hFlt16 i (by omega)).trans (hF_lt13 i hi)
  obtain ⟨rg22, hread1, hB22, hlen22, h22_lt25, h22_25⟩ :=
    hreadOut rgF catPlus (codeAt_sym_driver_read1 c) hBF hlenF hEF (hclPlus.symm ▸ hclen)
  let rho' := (I.decodeBanks catPlus).out top I.outGate
  have hrho'_eq : rg22.getD 25 0 = rho'.val := h22_25
  have h22_13 : rg22.getD 13 0 = rho.val := (h22_lt25 13 (by omega)).trans hF13
  have h22_14 : rg22.getD 14 0 = 0 := (h22_lt25 14 (by omega)).trans hF14
  have hdiff_iff : rho'.val ≠ rho.val ↔ I.eval = true := by
    have h2 : 2 ≤ 2 ^ k := by
      dsimp only [k, bitWidth]
      nat_log
    have hm : I.circuit.maxFanIn < 2 ^ k := Nat.lt_pow_succ_log_self (b := 2) (by decide) m
    have htop :=
      congrArg Prod.fst (evalTopBank_eq (N := 2 ^ k) I.circuit h2 hm I.input I.outGate st0)
    have hne_iff : rho'.val ≠ rho.val ↔ rho' ≠ rho :=
      not_congr ⟨fun h => ZMod.val_injective _ h, fun h => congrArg ZMod.val h⟩
    have hrp : rho' = (layerExec I.circuit I.input d le_rfl true st0).out top I.outGate := by
      dsimp only [rho', st0]
      rw [hdecPlus]
    have htop' : decide ((layerExec I.circuit I.input d le_rfl true st0).out top I.outGate ≠ rho) =
        I.eval := by
      simpa only [evalTopBank, SymCircuitValueInstance.eval, rho, top, d] using htop
    rw [hne_iff, hrp, ← htop', decide_eq_true_eq]
  let rg25 := if rho'.val ≠ rho.val then rg22.set 14 1 else rg22
  have hto25 : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨lblDriver + 22, rg22, catPlus⟩ ⟨lblDriver + 25, rg25, catPlus⟩ := by
    have hs22 := Reaches.lt (w := I.encode) (cat := catPlus) hB22 hlen22
      (codeAt_sym_driver c 22 (by decide))
    have hs24 := (Reaches.assign_bound (w := I.encode) (cat := catPlus) (v := 1) hB22 hlen22
      (codeAt_sym_driver c 24 (by decide)) rfl (by omega)).1
    simp only [eval_reg, hrho'_eq, h22_13] at hs22
    by_cases hlt1 : rho'.val < rho.val
    · simp only [hlt1, ↓reduceIte] at hs22
      dsimp only [rg25]
      rw [ite_eq_left (by omega)]
      exact hs22.trans hs24
    · simp only [hlt1, ↓reduceIte] at hs22
      have hs23 := Reaches.lt (w := I.encode) (cat := catPlus) hB22 hlen22
        (codeAt_sym_driver c 23 (by decide))
      simp only [eval_reg, h22_13, hrho'_eq] at hs23
      by_cases hlt2 : rho.val < rho'.val
      · simp only [hlt2, ↓reduceIte] at hs23
        dsimp only [rg25]
        rw [ite_eq_left (by omega)]
        exact (hs22.trans hs23).trans hs24
      · simp only [hlt2, ↓reduceIte] at hs23
        dsimp only [rg25]
        rw [ite_eq_right (by omega)]
        exact hs22.trans hs23
  have hB25 : ∀ x ∈ rg25, x ≤ B := by
    dsimp only [rg25]
    split_ifs
    · exact List.forall_mem_set_of_forall_mem hB22 (by omega)
    · exact hB22
  have hlen25 : rg25.length = 30 := by
    dsimp only [rg25]
    split_ifs <;> simp [hlen22]
  have h25_lt13 : ∀ i < 13, rg25.getD i 0 = regs.getD i 0 := fun i hi => by
    dsimp only [rg25]
    split_ifs
    · exact (getD_set_ne (by omega)).trans ((h22_lt25 i (by omega)).trans
        ((hFlt16 i (by omega)).trans (hF_lt13 i hi)))
    · exact (h22_lt25 i (by omega)).trans ((hFlt16 i (by omega)).trans (hF_lt13 i hi))
  have h25_14 : rg25.getD 14 0 = if I.eval then 1 else 0 := by
    cases hev : I.eval with
    | true =>
      dsimp only [rg25]
      rw [ite_eq_left (hdiff_iff.mpr hev)]
      simp only [↓reduceIte]
      exact getD_set_self (show 14 < rg22.length by omega)
    | false =>
      have hne : ¬ rho'.val ≠ rho.val := fun h => by
        have := hdiff_iff.mp h
        rw [hev] at this
        cases this
      dsimp only [rg25]
      rw [ite_eq_right hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact h22_14
  -- Phase 4: backward pass (`pass := 1`, `stk := 1`, `restLen := 0`) restoring `τ` bit-for-bit.
  obtain ⟨hs2527, hBB0, hlenB0, hB0_lt15, hB0_15, hB0_16, hB0_17⟩ :=
    hsetPass rg25 catPlus (l₀ := lblDriver + 25) (codeAt_sym_driver c 25 (by decide))
      (codeAt_sym_driver c 26 (by decide)) (codeAt_sym_driver c 27 (by decide)) hB25 hlen25
      (by omega) (by omega)
  obtain ⟨rgB, catRest, hpassB, hBB, hlenB, hBlt16, hclRest, hdecRest, hothRest⟩ :=
    reaches_symPass c I hBnd false _ catPlus hBB0 hlenB0
      (hE.of_eq le_rfl fun i hi => (hB0_lt15 i (by omega)).trans (h25_lt13 i hi))
      (by simpa [encodeStackBase, encodeSymFrame] using hB0_16) hB0_17 (hclPlus.symm ▸ hclen)
  have hcat_eq : catRest = τ := by
    refine cat_eq_of_decodeBanks_eq (hclRest.trans hclPlus) ?_
      fun idx hidx => (hothRest idx hidx).trans (hothPlus idx hidx)
    change I.decodeBanks catRest = I.decodeBanks τ
    rw [hdecRest, hdecPlus]
    exact layerExec_inv I.circuit (Nat.lt_pow_succ_log_self (b := 2) (by decide) m) I.input d le_rfl
      true (I.decodeBanks τ)
  subst hcat_eq
  -- Phase 5: branch on `r14 = I.eval` to halt at `lblAcc` or `lblRej`.
  have hB14 : rgB.getD 14 0 = if I.eval then 1 else 0 :=
    (hBlt16 14 (by omega)).trans ((hB0_lt15 14 (by omega)).trans h25_14)
  have hB15 : rgB.getD 15 0 = 1 := (hBlt16 15 (by omega)).trans hB0_15
  have hs13b := Reaches.lt (w := I.encode) (cat := catRest) hBB hlenB
    (codeAt_sym_driver c 13 (by decide))
  simp only [eval_const, eval_reg, hB15, Nat.zero_lt_one, ↓reduceIte] at hs13b
  have hs28 := Reaches.lt (w := I.encode) (cat := catRest) hBB hlenB
    (codeAt_sym_driver c 28 (by decide))
  simp only [eval_const, eval_reg, hB14] at hs28
  have hpre28 :=
    (((((((hread0.trans hs89).trans hs1012).trans hpassF).trans hs13).trans hread1).trans
      hto25).trans hs2527).trans (hpassB.trans hs13b)
  cases hev : I.eval with
  | true =>
    simp only [hev, ↓reduceIte, Nat.zero_lt_one] at hs28
    exact ⟨⟨lblAcc, rgB, catRest⟩, hpre28.trans hs28,
      { regs_le := hBB
        regs_length := hlenB
        label_le := by dsimp only; decide
        cat_eq := rfl
        instr_halt := sym_instr_acc c }⟩
  | false =>
    simp only [hev, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs28
    exact ⟨⟨lblRej, rgB, catRest⟩, hpre28.trans hs28,
      { regs_le := hBB
        regs_length := hlenB
        label_le := by dsimp only; decide
        cat_eq := rfl
        instr_halt := sym_instr_rej c }⟩

end StackSimulation

/-! ### Complete valid-word run from `lblKSetup` to halting -/

/-- Starting from `lblKSetup` on a structurally valid word `w`, `symCvpProgram c` sets up
`r11..r12`, runs the forward/backward catalytic driver, restores `τ` bit-for-bit, and halts with
`decide (w ∈ symCircuitValueLang c)`. -/
theorem symCircuitValue_valid_run (c : ℕ) {w τ : List Bool} {d s m n out : ℕ}
    (hτ : τ.length = symCatPoly.eval (Turing.MultiTapeTM.encBits w).length)
    (hVW : ValidWord c w d s m n out)
    (rgK : List ℕ)
    (hBK : ∀ x ∈ rgK, x ≤ symCvpBound c w.length)
    (hlenK : rgK.length = 30) (hSK : SetupRegs d s m n out rgK) :
    ∃ cEnd,
      (symCvpProgram c).Reaches w ((symCvpProgram c).Running (symCvpBound c w.length))
        ⟨lblKSetup, rgK, τ⟩ cEnd ∧
      ValidHaltCfg c (symCvpBound c w.length) τ
        (open scoped Classical in decide (w ∈ symCircuitValueLang c)) cEnd := by
  set B := symCvpBound c w.length
  let L := w.length
  -- Phase 1: reconstruct `I` from `hVW` and match its dimensions to `(d, s, m, n, out)`.
  have hhdr_le : depthOffset d s m n out ≤ L := by
    have := hVW.len_eq
    simp only [encodedLength, inputOffset, acceptOffset, childOffset, leafOffset] at this
    omega
  have hL5 : 5 ≤ L := by
    simp only [depthOffset] at hhdr_le
    omega
  obtain ⟨hB2, hL2, hL1⟩ := symCvp_poly_bounds (c := c) (L := w.length)
  have hdB : d ≤ B := by
    simp only [depthOffset] at hhdr_le
    omega
  have hsB : s ≤ B := by
    simp only [depthOffset] at hhdr_le
    omega
  have hm1B : m + 1 ≤ B := by
    simp only [depthOffset] at hhdr_le
    omega
  obtain ⟨I, hIw, hIdcap⟩ := exists_instance_of_validWord hVW
  have hIw' : I.encode = w := hIw
  have hparams := validWord_header_unique hVW.hdr_eq
    (hIw' ▸ validWord_of_instance I (hIw' ▸ hIdcap))
  rcases hparams with ⟨hdEq, hsEq, hmEq, hnEq, houtEq⟩
  -- Phase 2: establish numeric register bounds (`EvalBounds`) and catalytic-tape capacity.
  have hk_le : Nat.log 2 m + 1 ≤ L + 1 := by
    have : Nat.log 2 m ≤ m := Nat.log_le_self 2 m
    simp only [depthOffset] at hhdr_le
    omega
  have h2k_le : 2 ^ (Nat.log 2 m + 1) ≤ 2 * L + 2 := by
    rcases eq_or_ne m 0 with rfl | hne
    · simp only [Nat.log_zero_right, zero_add, pow_one]
      omega
    · have hle := Nat.pow_log_le_self 2 hne
      rw [pow_succ']
      simp only [depthOffset] at hhdr_le
      omega
  have h5L : 5 * (w.length + 1) ≤ (w.length + 1) * (w.length + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hkB : Nat.log 2 m + 1 ≤ B := by omega
  have h2k2B : 2 ^ (Nat.log 2 m + 1) + 2 ≤ B := by omega
  have h19B : 19 ^ (d + 1) ≤ B := by
    have h1 : 19 ^ (d + 1) ≤ 32 * (2 ^ (Nat.log2 L + 1)) ^ (5 * c) := by
      have : 5 * d ≤ (Nat.log2 L + 1) * (5 * c) := by nlinarith [hVW.depth_cap]
      nat_log
    have h2log : 2 ^ (Nat.log2 L + 1) ≤ (L + 1) ^ 2 := by
      have := Nat.two_pow_log2_succ_le L
      nlinarith
    have h32 : 32 ≤ (L + 1) ^ 2 := by nlinarith
    have h2 : 32 * (2 ^ (Nat.log2 L + 1)) ^ (5 * c) ≤ B := by
      dsimp only [B, symCvpBound]
      nat_log
    exact h1.trans h2
  have hcat_fits : Cslib.Catalytic.flatBitCount d s (Nat.log 2 m + 1) ≤ τ.length := by
    rw [hτ, Turing.MultiTapeTM.encBits_apply, symCatPoly_eval]
    have h1 : Cslib.Catalytic.flatBitCount d s (Nat.log 2 m + 1) ≤
        (d + 1) * s * (2 * m + 4) * (Nat.log 2 m + 1) := by
      unfold Cslib.Catalytic.flatBitCount bankCellCount
      have h2m : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m + 2 := by
        rcases eq_or_ne m 0 with rfl | hne
        · decide
        · have hle := Nat.pow_log_le_self 2 hne
          rw [pow_succ']
          omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    simp only [depthOffset] at hhdr_le
    have hmul1 : (d + 1) * s ≤ (L + 1) * L := Nat.mul_le_mul (by omega) (by omega)
    have hmul2 : (d + 1) * s * (2 * m + 4) ≤ (L + 1) * L * (2 * L + 4) :=
      Nat.mul_le_mul hmul1 (by omega)
    exact h1.trans (Nat.mul_le_mul hmul2 hk_le)
  -- Phase 3: run `kSetupBlock` and the top-level driver.
  obtain ⟨rgD, hrunK, hBD, hlenD, hSD, h11D, h12D⟩ :=
    reaches_kSetup c (by omega) rgK τ hBK hlenK hSK
  have hED : EvalRegs I rgD :=
    { setup := by
        rw [houtEq, hdEq, hsEq, hmEq, hnEq]
        exact hSD
      r11 := by
        rw [bitWidth, hmEq]
        exact h11D
      r12 := by
        rw [bitWidth, hmEq]
        exact h12D }
  have hBnd : EvalBounds I B :=
    { hsB := hsEq.symm ▸ hsB
      hm1B := hmEq.symm ▸ hm1B
      hn1B := by
        rw [hnEq]
        simp only [depthOffset] at hhdr_le
        omega
      hdB := hdEq.symm ▸ hdB
      hkB := by
        rw [bitWidth, hmEq]
        exact hkB
      h2k2B := by
        rw [bitWidth, hmEq]
        exact h2k2B
      h19B := hdEq.symm ▸ h19B }
  have hcat_I : I.flatBitCount ≤ τ.length := by
    rw [SymCircuitValueInstance.flatBitCount, bitWidth, hdEq, hsEq, hmEq]
    exact hcat_fits
  obtain ⟨cEnd, hdrv, hHalt⟩ := reaches_driver c I hBnd rgD τ hBD hlenD hED hcat_I
  have hdec_eq : (open scoped Classical in decide (w ∈ symCircuitValueLang c)) = I.eval := by
    open scoped Classical in
    rw [← hIw, encSymCircuitValue_mem_symCircuitValueLang_iff c I (hIw ▸ hIdcap)]
    cases I.eval <;> simp
  refine ⟨cEnd, hrunK.trans (hIw' ▸ hdrv), ?_⟩
  rw [hdec_eq]
  exact hHalt

end Cslib.Complexity.SymCircuitValue
