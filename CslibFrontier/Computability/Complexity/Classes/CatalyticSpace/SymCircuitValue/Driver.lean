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

The seven register-ceiling bounds are bundled in `EvalBounds`, the per-configuration invariant
(`regs ≤ B`, `regs.length = 30`, `EvalRegs I`, `I.flatBitCount ≤ cat.length`) is bundled in
`EvalState`, and all internal stack-machine and driver stages compose through the framed catalytic
run contract `DRun`.
-/

public section

namespace Cslib.Complexity.SymCircuitValue

open Cslib.Complexity.CatalyticStep
open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Expr
open Cslib.Catalytic
open SymCircuitValueInstance
open CatalyticCounterProgram (Reaches)

/-! ### Register-bound bundle, state invariant, and framed run contract `DRun` -/

private structure EvalBounds (I : SymCircuitValueInstance) (B : ℕ) : Prop where
  hsB : I.circuit.numGates ≤ B
  hm1B : I.circuit.maxFanIn + 1 ≤ B
  hn1B : I.circuit.numInputs + 1 ≤ B
  hdB : I.circuit.maxDepth ≤ B
  hkB : I.bitWidth ≤ B
  h2k2B : 2 ^ I.bitWidth + 2 ≤ B
  h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B

private theorem EvalBounds.h19_ge {I : SymCircuitValueInstance} {B : ℕ} (h : EvalBounds I B) :
    19 ≤ B :=
  (by nat_log : 19 ≤ 19 ^ (I.circuit.maxDepth + 1)).trans h.h19B

private structure EvalState (I : SymCircuitValueInstance) (B : ℕ)
    (rg : List ℕ) (ct : List Bool) : Prop where
  regs_le : ∀ x ∈ rg, x ≤ B
  regs_len : rg.length = 30
  evalRegs : EvalRegs I rg
  cat_len : I.flatBitCount ≤ ct.length

private theorem EvalState.of_step {I : SymCircuitValueInstance} {B k : ℕ}
    {rg rg' : List ℕ} {ct ct' : List Bool} (h : EvalState I B rg ct) (hk : 13 ≤ k)
    (hB' : ∀ x ∈ rg', x ≤ B) (hlen' : rg'.length = 30)
    (hlt : ∀ i < k, rg'.getD i 0 = rg.getD i 0) (hcl : ct'.length = ct.length) :
    EvalState I B rg' ct' :=
  ⟨hB', hlen', h.evalRegs.of_eq hk hlt, hcl.symm ▸ h.cat_len⟩

/-- Framed catalytic execution contract preserving `EvalState`, registers `< k`, catalytic tape
length, and all catalytic bits at indices `≥ I.flatBitCount`. -/
private abbrev DRun (c : ℕ) (I : SymCircuitValueInstance) (B l₀ l₁ : ℕ)
    (rg : List ℕ) (cat : List Bool) (k : ℕ) (Post : List ℕ → List Bool → Prop) : Prop :=
  ∃ rg' cat',
    (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨l₀, rg, cat⟩ ⟨l₁, rg', cat'⟩ ∧
    EvalState I B rg' cat' ∧
    (∀ i < k, rg'.getD i 0 = rg.getD i 0) ∧
    cat'.length = cat.length ∧
    (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false) ∧
    Post rg' cat'

private theorem DRun.refl {c B l k : ℕ} {I : SymCircuitValueInstance}
    {rg : List ℕ} {cat : List Bool} {Post : List ℕ → List Bool → Prop}
    (hS : EvalState I B rg cat) (hP : Post rg cat) :
    DRun c I B l l rg cat k Post :=
  ⟨rg, cat, .refl _, hS, fun _ _ => rfl, rfl, fun _ _ => rfl, hP⟩

private theorem DRun.trans {c B l₀ l₁ l₂ k k₁ k₂ : ℕ} {I : SymCircuitValueInstance}
    {rg : List ℕ} {cat : List Bool} {P₁ P₂ : List ℕ → List Bool → Prop}
    (hk₁ : k ≤ k₁) (hk₂ : k ≤ k₂) (h₁ : DRun c I B l₀ l₁ rg cat k₁ P₁)
    (h₂ : ∀ rg₁ ct₁, EvalState I B rg₁ ct₁ →
      (∀ i < k₁, rg₁.getD i 0 = rg.getD i 0) → ct₁.length = cat.length →
      (∀ idx, I.flatBitCount ≤ idx → ct₁.getD idx false = cat.getD idx false) →
      P₁ rg₁ ct₁ → DRun c I B l₁ l₂ rg₁ ct₁ k₂ P₂) :
    DRun c I B l₀ l₂ rg cat k P₂ := by
  obtain ⟨rg₁, ct₁, hr₁, hS₁, hlt₁, hcl₁, hoth₁, hp₁⟩ := h₁
  obtain ⟨rg₂, ct₂, hr₂, hS₂, hlt₂, hcl₂, hoth₂, hp₂⟩ := h₂ rg₁ ct₁ hS₁ hlt₁ hcl₁ hoth₁ hp₁
  exact ⟨rg₂, ct₂, hr₁.trans hr₂, hS₂,
    fun i hi => (hlt₂ i (lt_of_lt_of_le hi hk₂)).trans (hlt₁ i (lt_of_lt_of_le hi hk₁)),
    hcl₂.trans hcl₁, fun idx hidx => (hoth₂ idx hidx).trans (hoth₁ idx hidx), hp₂⟩

private theorem DRun.step_lt_true {c B l lt lf lEnd k : ℕ} {I : SymCircuitValueInstance}
    {lhsE rhsE : Expr} {rg : List ℕ} {cat : List Bool} {Post : List ℕ → List Bool → Prop}
    (hS : EvalState I B rg cat) (hi : (symCvpProgram c).instr l = .lt lhsE rhsE lt lf)
    (hq : lhsE.eval rg < rhsE.eval rg) (hnext : DRun c I B lt lEnd rg cat k Post) :
    DRun c I B l lEnd rg cat k Post := by
  have hs := Reaches.lt (w := I.encode) (cat := cat) hS.regs_le hS.regs_len hi
  simp only [hq, ↓reduceIte] at hs
  obtain ⟨rg', cat', hr, hrest⟩ := hnext
  exact ⟨rg', cat', hs.trans hr, hrest⟩

private theorem DRun.step_lt_false {c B l lt lf lEnd k : ℕ} {I : SymCircuitValueInstance}
    {lhsE rhsE : Expr} {rg : List ℕ} {cat : List Bool} {Post : List ℕ → List Bool → Prop}
    (hS : EvalState I B rg cat) (hi : (symCvpProgram c).instr l = .lt lhsE rhsE lt lf)
    (hq : ¬ lhsE.eval rg < rhsE.eval rg) (hnext : DRun c I B lf lEnd rg cat k Post) :
    DRun c I B l lEnd rg cat k Post := by
  have hs := Reaches.lt (w := I.encode) (cat := cat) hS.regs_le hS.regs_len hi
  simp only [hq, ↓reduceIte] at hs
  obtain ⟨rg', cat', hr, hrest⟩ := hnext
  exact ⟨rg', cat', hs.trans hr, hrest⟩

private theorem DRun.step_assign {c B l r v l' lEnd k : ℕ} {I : SymCircuitValueInstance}
    {e : Expr} {rg : List ℕ} {cat : List Bool} {Post : List ℕ → List Bool → Prop}
    (hS : EvalState I B rg cat) (hi : (symCvpProgram c).instr l = .assign r e l')
    (he : e.eval rg = v) (hvB : v ≤ B) (hkr : k ≤ r) (h13 : 13 ≤ r)
    (hnext : EvalState I B (rg.set r v) cat →
      (∀ i ≠ r, (rg.set r v).getD i 0 = rg.getD i 0) →
      (r < 30 → (rg.set r v).getD r 0 = v) →
      DRun c I B l' lEnd (rg.set r v) cat k Post) :
    DRun c I B l lEnd rg cat k Post := by
  obtain ⟨hs, hB1, hlen1, hne1, hr1⟩ :=
    Reaches.assign_bound (w := I.encode) (cat := cat) (v := v) hS.regs_le hS.regs_len hi he hvB
  have hS1 : EvalState I B (rg.set r v) cat :=
    hS.of_step h13 hB1 hlen1 (fun i hi => hne1 i (by omega)) rfl
  obtain ⟨rg', cat', hr, hS', hlt', hcl', hoth', hP'⟩ := hnext hS1 hne1 fun hrlt => hr1 hrlt
  exact ⟨rg', cat', hs.trans hr, hS',
    fun i hi => (hlt' i hi).trans (hne1 i (by omega)), hcl', hoth', hP'⟩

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
  refine ⟨?_, ((encodeSymStack_lt_pow _).le.trans
      (Nat.pow_le_pow_right (by decide) (by simp; omega))).trans h19B⟩
  cases dir <;>
    simp only [encodeSymStack, encodeStackBase, encodeSymFrame, Bool.false_eq_true, ↓reduceIte] <;>
    omega

/-! ### Phase handlers and single-step stack simulation -/

section StackSimulation

attribute [-simp] List.getD_eq_getElem?_getD

variable (c : ℕ) (I : SymCircuitValueInstance)

private theorem dRun_applyLeaves {B L : ℕ} (hL : L ≤ I.circuit.maxDepth)
    (hn1B : I.circuit.numInputs + 1 ≤ B) (sgn : Bool) {rg : List ℕ} {cat : List Bool}
    (hS : EvalState I B rg cat) (h19 : rg.getD 19 0 = L)
    (h20 : rg.getD 20 0 = if sgn then 1 else 0) :
    DRun c I B lblApply lblApplyExit rg cat 22 (fun _ ct =>
      I.decodeBanks ct = applyLeaves I.circuit I.input ⟨L, Nat.lt_succ_of_le hL⟩ sgn
        (I.decodeBanks cat)) := by
  obtain ⟨rg', ct', hr, hB', hlen', hreg', hcl', hdec', hoth'⟩ :=
    reaches_applyLeaves c I hL hn1B sgn rg cat hS.regs_le hS.regs_len hS.evalRegs h19 h20 hS.cat_len
  exact ⟨rg', ct', hr, hS.of_step (by decide) hB' hlen' hreg' hcl', hreg', hcl', hoth', hdec'⟩

private theorem dRun_bumpTbl {B L : ℕ} (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth)
    (sgn : Bool) {rg : List ℕ} {cat : List Bool} (hS : EvalState I B rg cat)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0) :
    DRun c I B lblBump lblAfterMid rg cat 22 (fun _ ct =>
      I.decodeBanks ct =
        bumpTbl I.circuit ⟨L, Nat.lt_succ_of_le hLle⟩ sgn (I.decodeBanks cat)) := by
  obtain ⟨rg', ct', hr, hB', hlen', hreg', hcl', hdec', hoth'⟩ :=
    reaches_bumpTbl c I hLpos hLle sgn rg cat hS.regs_le hS.regs_len hS.evalRegs h19 h20 hS.cat_len
  exact ⟨rg', ct', hr, hS.of_step (by decide) hB' hlen' hreg' hcl', hreg', hcl', hoth', hdec'⟩

private theorem dRun_accumLookup {B L : ℕ} (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth)
    (hm1B : I.circuit.maxFanIn + 1 ≤ B) (h2k2B : 2 ^ I.bitWidth + 2 ≤ B) (sgn : Bool)
    {rg : List ℕ} {cat : List Bool} (hS : EvalState I B rg cat)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0) :
    DRun c I B lblAccum lblAfterMid rg cat 22 (fun _ ct =>
      I.decodeBanks ct = accumLookup I.circuit ⟨L, Nat.lt_succ_of_le hLle⟩ sgn
        (I.decodeBanks cat)) := by
  obtain ⟨rg', ct', hr, hB', hlen', hreg', hcl', hdec', hoth'⟩ :=
    reaches_accumLookup c I hLpos hLle hm1B h2k2B sgn rg cat hS.regs_le hS.regs_len hS.evalRegs
      h19 h20 hS.cat_len
  exact ⟨rg', ct', hr, hS.of_step (by decide) hB' hlen' hreg' hcl', hreg', hcl', hoth', hdec'⟩

private theorem symCvp_addChildSums_call {B k' l₁ l₂ tag : ℕ} {e₁ e₂ : Expr}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (sgn : Bool)
    (hi₁ : (symCvpProgram c).instr l₁ = .assign 20 e₁ l₂)
    (hi₂ : (symCvpProgram c).instr l₂ = .assign 21 e₂ lblAddCh)
    {rg : List ℕ} {ct : List Bool} (hS : EvalState I B rg ct) (h19 : rg.getD 19 0 = k' + 1)
    (he₁ : e₁.eval rg = if sgn then 1 else 0) (hsgnB : (if sgn then 1 else 0) ≤ B)
    (he₂ : e₂.eval (rg.set 20 (if sgn then 1 else 0)) = tag) (htagB : tag ≤ B) :
    DRun c I B l₁ lblAddChExit rg ct 20 (fun rgX ct1 =>
      rgX.getD 21 0 = tag ∧
      I.decodeBanks ct1 =
        addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ sgn
          (I.decodeBanks ct)) := by
  refine DRun.step_assign hS hi₁ he₁ hsgnB le_rfl (by decide) fun hS1 hne1 h20_1 => ?_
  refine DRun.step_assign hS1 hi₂ he₂ htagB (by decide) (by decide) fun hS2 hne2 h21_2 => ?_
  obtain ⟨rgX, ct1, hadd, hBX, hlenX, hregX, hcl1, hdec1, hoth1⟩ :=
    reaches_addChildSums c I (by omega) hLle sgn _ ct hS2.regs_le hS2.regs_len hS2.evalRegs
      ((hne2 19 (by decide)).trans ((hne1 19 (by decide)).trans h19))
      ((hne2 20 (by decide)).trans (h20_1 (by decide))) hS2.cat_len
  exact ⟨rgX, ct1, hadd, hS2.of_step (by decide) hBX hlenX hregX hcl1,
    fun i hi => hregX i (by omega), hcl1, hoth1, (hregX 21 (by decide)).trans (h21_2 (by decide)),
    by simpa only [Nat.add_sub_cancel] using hdec1⟩

private theorem reaches_symIter_mid {B k' ph : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (hBnd : EvalBounds I B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8) (heven : ph % 2 = 0) (hphpos : 0 < ph)
    {r4 : List ℕ} {cat : List Bool} (hS4 : EvalState I B r4 cat)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩) (h4_19 : r4.getD 19 0 = k' + 1) :
    DRun c I B (lblDispatch + 7) lblAfterMid r4 cat 20 (fun _ ct2 =>
      I.decodeBanks ct2 =
        symIterMidOp I hLle dir ph
          (addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ true
            (I.decodeBanks cat))) := by
  have h19_ge : 19 ≤ B := hBnd.h19_ge
  have hdir_div := encodeSymFrame_div9 dir hph
  have hph_mod := encodeSymFrame_mod9 dir hph
  refine DRun.step_lt_true hS4 (codeAt_sym_dispatch c 7 (by decide))
    (by simp [h4_18, hph_mod, hph8]) ?_
  refine DRun.step_lt_false hS4 (codeAt_sym_dispatch c 10 (by decide))
    (by simp [h4_18, hph_mod, heven]) ?_
  refine DRun.step_lt_true hS4 (codeAt_sym_dispatch c 11 (by decide))
    (by simp [h4_18, hph_mod, hphpos]) ?_
  refine DRun.trans le_rfl le_rfl (symCvp_addChildSums_call c I (tag := ph / 2) hLle true
      (codeAt_sym_dispatch c 14 (by decide)) (codeAt_sym_dispatch c 15 (by decide)) hS4 h4_19 rfl
      (by simp only [↓reduceIte]; omega)
      (by simp only [eval_div, eval_mod, eval_reg, eval_const,
            Cslib.ForMathlib.List.getD_set_ne (show 20 ≠ 18 by decide), h4_18, hph_mod])
      (by omega))
    fun rgX ct1 hSX hX_lt20 _ _ ⟨hX21, hdec1⟩ => ?_
  have hX18 : rgX.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ := (hX_lt20 18 (by omega)).trans h4_18
  have hX19 : rgX.getD 19 0 = k' + 1 := (hX_lt20 19 (by omega)).trans h4_19
  refine DRun.step_lt_true hSX (codeAt_sym_addCh c 25 (by decide))
    (by
      rw [eval_const, eval_reg, hX21]
      omega) ?_
  rcases (by omega : ph / 2 = 1 ∨ ph / 2 = 2 ∨ ph / 2 = 3) with h1 | h2 | h3
  · refine DRun.step_lt_true hSX (codeAt_sym_addCh c 26 (by decide)) (by simp [hX21, h1]) ?_
    refine DRun.step_assign hSX (codeAt_sym_addCh c 29 (by decide)) (v := if dir then 1 else 0)
      (by simp [hX18, hdir_div]) (by split_ifs <;> omega) le_rfl (by decide)
      fun hSM0 hM_ne hM_20 => ?_
    refine DRun.trans (by decide) le_rfl (dRun_accumLookup c I (by omega) hLle hBnd.hm1B hBnd.h2k2B
        dir hSM0 ((hM_ne 19 (by decide)).trans hX19) (hM_20 (by decide)))
      fun _ _ hSM _ _ _ hdec2 => DRun.refl hSM (by
        rw [hdec2, hdec1]
        simp only [symIterMidOp, h1, ↓reduceIte])
  · refine DRun.step_lt_false hSX (codeAt_sym_addCh c 26 (by decide)) (by simp [hX21, h2]) ?_
    refine DRun.step_lt_true hSX (codeAt_sym_addCh c 27 (by decide)) (by simp [hX21, h2]) ?_
    refine DRun.step_assign hSX (codeAt_sym_addCh c 30 (by decide)) (v := 0) rfl
      (Nat.zero_le _) le_rfl (by decide) fun hSM0 hM_ne hM_20 => ?_
    refine DRun.trans (by decide) le_rfl (dRun_bumpTbl c I (by omega) hLle false hSM0
        ((hM_ne 19 (by decide)).trans hX19) (hM_20 (by decide)))
      fun _ _ hSM _ _ _ hdec2 => DRun.refl hSM (by
        rw [hdec2, hdec1]
        simp only [symIterMidOp, h2, show ¬ (2 = 1) by decide, ↓reduceIte])
  · refine DRun.step_lt_false hSX (codeAt_sym_addCh c 26 (by decide)) (by simp [hX21, h3]) ?_
    refine DRun.step_lt_false hSX (codeAt_sym_addCh c 27 (by decide)) (by simp [hX21, h3]) ?_
    refine DRun.step_lt_true hSX (codeAt_sym_addCh c 28 (by decide)) (by simp [hX21, h3]) ?_
    have hnotd : 1 - (if dir then 1 else 0) = if !dir then 1 else 0 := by cases dir <;> rfl
    refine DRun.step_assign hSX (codeAt_sym_addCh c 31 (by decide)) (v := if !dir then 1 else 0)
      (by simp [hX18, hdir_div, hnotd]) (by split_ifs <;> omega) le_rfl (by decide)
      fun hSM0 hM_ne hM_20 => ?_
    refine DRun.trans (by decide) le_rfl (dRun_accumLookup c I (by omega) hLle hBnd.hm1B hBnd.h2k2B
        (!dir) hSM0 ((hM_ne 19 (by decide)).trans hX19) (hM_20 (by decide)))
      fun _ _ hSM _ _ _ hdec2 => DRun.refl hSM (by
        rw [hdec2, hdec1]
        simp only [symIterMidOp, h3, show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide,
          ↓reduceIte])

private theorem reaches_symIter_odd {B ph : ℕ} (h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8) (hodd : ph % 2 = 1)
    (rest : List SymLayerFrame) (hrest_lt : rest.length < I.circuit.maxDepth)
    {r4 : List ℕ} {cat : List Bool} (hS4 : EvalState I B r4 cat)
    (h4_16 : r4.getD 16 0 = encodeSymStack rest) (h4_17 : r4.getD 17 0 = rest.length)
    (h4_18 : r4.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩) :
    DRun c I B (lblDispatch + 7) lblDispatch r4 cat 16 (fun rg' ct' =>
      ct' = cat ∧
      rg'.getD 16 0 =
        encodeSymStack (⟨decide (ph / 2 % 2 = 0), ⟨0, by decide⟩⟩ ::
          ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
      rg'.getD 17 0 = rest.length + 1) := by
  let cd : Bool := decide (ph / 2 % 2 = 0)
  have hph_mod := encodeSymFrame_mod9 dir hph
  obtain ⟨hnext_enc, hpush1_B⟩ := encodeSymStack_push_next h19B dir hph hph8 rest hrest_lt
  have hpush2_B :
      encodeSymStack (⟨cd, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ≤ B :=
    ((encodeSymStack_lt_pow _).le.trans
      (Nat.pow_le_pow_right (by decide) (by simp; omega))).trans h19B
  have hlen_B : rest.length + 1 ≤ B :=
    (lt_of_lt_of_le (by omega : rest.length + 1 < I.circuit.maxDepth + 1)
      (Nat.lt_pow_self (a := 19) (by decide) (n := I.circuit.maxDepth + 1)).le).le.trans h19B
  refine DRun.step_lt_true hS4 (codeAt_sym_dispatch c 7 (by decide))
    (by simp [h4_18, hph_mod, hph8]) ?_
  refine DRun.step_lt_true hS4 (codeAt_sym_dispatch c 10 (by decide))
    (by simp [h4_18, hph_mod, hodd]) ?_
  let s1 := encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest)
  let s2 := encodeSymStack (⟨cd, ⟨0, by decide⟩⟩ :: ⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest)
  refine DRun.step_assign hS4 (codeAt_sym_dispatch c 16 (by decide)) (v := s1)
    (by simp [h4_16, h4_18, hnext_enc, s1]) hpush1_B le_rfl (by decide) fun hS17 h17_ne h17_16 => ?_
  have h17_18 : (r4.set 16 s1).getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩ :=
    (h17_ne 18 (by decide)).trans h4_18
  have h17_17 : (r4.set 16 s1).getD 17 0 = rest.length := (h17_ne 17 (by decide)).trans h4_17
  have hfinish : ∀ {l δ : ℕ},
      (symCvpProgram c).instr l = .assign 16 (add (mul (reg 16) (const 19)) (const δ))
        (lblDispatch + 20) →
      s1 * 19 + δ = s2 →
      DRun c I B l lblDispatch (r4.set 16 s1) cat 16 (fun rg' ct' =>
        ct' = cat ∧ rg'.getD 16 0 = s2 ∧ rg'.getD 17 0 = rest.length + 1) := by
    intro l δ hi hδ
    refine DRun.step_assign hS17 hi (v := s2) (by simp [h17_16 (by decide), hδ])
      hpush2_B le_rfl (by decide) fun hS20 h20_ne h20_16 => ?_
    refine DRun.step_assign hS20 (codeAt_sym_dispatch c 20 (by decide)) (v := rest.length + 1)
      (by simp only [eval_add, eval_reg, eval_const, h20_ne 17 (by decide), h17_17])
      hlen_B (by decide) (by decide)
      fun hS' h21_ne h21_17 =>
        DRun.refl hS' ⟨rfl, (h21_ne 16 (by decide)).trans (h20_16 (by decide)), h21_17 (by decide)⟩
  by_cases hdiv0 : ph / 2 % 2 = 0
  · exact DRun.step_lt_false hS17 (codeAt_sym_dispatch c 17 (by decide))
      (by simp [h17_18, hph_mod, hdiv0])
      (hfinish (codeAt_sym_dispatch c 18 (by decide))
        (by simp [s2, s1, cd, hdiv0, encodeStackBase, encodeSymFrame]))
  · exact DRun.step_lt_true hS17 (codeAt_sym_dispatch c 17 (by decide))
      (by
        simp only [eval_const, eval_mod, eval_div, eval_reg, h17_18, hph_mod]
        omega)
      (hfinish (codeAt_sym_dispatch c 19 (by decide))
        (by simp [s2, s1, cd, hdiv0, encodeStackBase, encodeSymFrame]))

private theorem reaches_symIter_finishEven {B k' ph : ℕ}
    (hLle : k' + 1 ≤ I.circuit.maxDepth) (h19B : 19 ^ (I.circuit.maxDepth + 1) ≤ B)
    (dir : Bool) (hph : ph < 9) (hph8 : ph < 8)
    (rest : List SymLayerFrame) (hrest_lt : rest.length < I.circuit.maxDepth)
    {rgM : List ℕ} {ctM : List Bool} (hSM : EvalState I B rgM ctM)
    (hM16 : rgM.getD 16 0 = encodeSymStack rest) (hM17 : rgM.getD 17 0 = rest.length)
    (hM18 : rgM.getD 18 0 = encodeSymFrame ⟨dir, ⟨ph, hph⟩⟩) (hM19 : rgM.getD 19 0 = k' + 1) :
    DRun c I B lblAfterMid lblDispatch rgM ctM 16 (fun rg' ct' =>
      rg'.getD 16 0 = encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
      rg'.getD 17 0 = rest.length ∧
      I.decodeBanks ct' =
        addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ false
          (I.decodeBanks ctM)) := by
  obtain ⟨hnext_enc, hpush1_B⟩ := encodeSymStack_push_next h19B dir hph hph8 rest hrest_lt
  refine DRun.trans (by decide) le_rfl (symCvp_addChildSums_call c I hLle false
      (codeAt_sym_accum c 31 (by decide)) (codeAt_sym_accum c 32 (by decide)) hSM hM19 rfl
      (Nat.zero_le _) rfl (Nat.zero_le _))
    fun rgX ct' hSX hX_lt20 _ _ ⟨hX21, hdec'⟩ => ?_
  refine DRun.step_lt_false hSX (codeAt_sym_addCh c 25 (by decide)) (by simp [hX21]) ?_
  refine DRun.step_assign hSX (codeAt_sym_dispatch c 21 (by decide))
    (by simp [(hX_lt20 16 (by omega)).trans hM16, (hX_lt20 18 (by omega)).trans hM18, hnext_enc])
    hpush1_B le_rfl (by decide) fun hS' hne' h16' =>
    DRun.refl hS'
      ⟨h16' (by decide), (hne' 17 (by decide)).trans ((hX_lt20 17 (by omega)).trans hM17), hdec'⟩

private theorem reaches_symIter_oneStep {B : ℕ} (hBnd : EvalBounds I B)
    (f : SymLayerFrame) (rest : List SymLayerFrame) (hrest : rest.length ≤ I.circuit.maxDepth)
    {regs : List ℕ} {cat : List Bool} (hS : EvalState I B regs cat)
    (h16 : regs.getD 16 0 = encodeSymStack (f :: rest)) (h17 : regs.getD 17 0 = rest.length) :
    DRun c I B lblDispatch lblDispatch regs cat 16 (fun regs' cat' =>
      let res := symLayerIterStep I.circuit I.input (f :: rest, I.decodeBanks cat)
      regs'.getD 16 0 = encodeSymStack res.1 ∧
      (res.1 ≠ [] → regs'.getD 17 0 = res.1.length - 1) ∧
      I.decodeBanks cat' = res.2) := by
  let d := I.circuit.maxDepth
  have hpos : 0 < encodeSymStack (f :: rest) := encodeStackBase_cons_pos 19 encodeSymFrame f rest
  have hflt : encodeSymFrame f < 18 := encodeSymFrame_lt f
  have h19_ge : 19 ≤ B := hBnd.h19_ge
  have hrest_B : encodeSymStack rest ≤ B :=
    ((encodeSymStack_lt_pow rest).le.trans (by nat_log)).trans hBnd.h19B
  refine DRun.step_lt_true hS (codeAt_sym_dispatch c 0 (by decide)) (by simp [h16, hpos]) ?_
  refine DRun.step_assign hS (codeAt_sym_dispatch c 1 (by decide)) (v := encodeSymFrame f)
    (by simp [h16, encodeSymStack,
      encodeStackBase_cons_mod (B := 19) (enc := encodeSymFrame) (f := f) (by omega) rest])
    (by omega) (by decide) (by decide) fun hS1 h1_ne h1_18 => ?_
  refine DRun.step_assign hS1 (codeAt_sym_dispatch c 2 (by decide)) (v := encodeSymStack rest)
    (by simp [h1_ne 16 (by decide), h16, encodeSymStack,
      encodeStackBase_cons_div (B := 19) (enc := encodeSymFrame) (f := f) (by omega) rest])
    hrest_B le_rfl (by decide) fun hS2 h2_ne h2_16 => ?_
  refine DRun.step_assign hS2 (codeAt_sym_dispatch c 3 (by decide)) (v := d - rest.length)
    (by simp [h2_ne 0 (by decide), h1_ne 0 (by decide), hS.evalRegs.setup.r0,
      h2_ne 17 (by decide), h1_ne 17 (by decide), h17, d])
    (Nat.sub_le_of_le_add (hBnd.hdB.trans (Nat.le_add_right _ _))) (by decide) (by decide)
    fun hS4 h4_ne h4_19' => ?_
  set r4 := ((regs.set 18 (encodeSymFrame f)).set 16 (encodeSymStack rest)).set 19 (d - rest.length)
  have h4_16 : r4.getD 16 0 = encodeSymStack rest :=
    (h4_ne 16 (by decide)).trans (h2_16 (by decide))
  have h4_17 : r4.getD 17 0 = rest.length :=
    (h4_ne 17 (by decide)).trans ((h2_ne 17 (by decide)).trans ((h1_ne 17 (by decide)).trans h17))
  have h4_18 : r4.getD 18 0 = encodeSymFrame f :=
    (h4_ne 18 (by decide)).trans ((h2_ne 18 (by decide)).trans (h1_18 (by decide)))
  have h4_19 : r4.getD 19 0 = d - rest.length := h4_19' (by decide)
  have hdoPop : ∀ {rgP : List ℕ} {ctP : List Bool}, EvalState I B rgP ctP →
      rgP.getD 16 0 = encodeSymStack rest → rgP.getD 17 0 = rest.length →
      DRun c I B lblPopRest lblDispatch rgP ctP 16 (fun rg' ct' =>
        ct' = ctP ∧ rg'.getD 16 0 = encodeSymStack rest ∧
        (rest ≠ [] → rg'.getD 17 0 = rest.length - 1)) := fun hSP hP16 hP17 =>
    DRun.step_assign hSP (codeAt_sym_dispatch c 22 (by decide)) (v := rest.length - 1)
      (by simp [hP17]) (Nat.sub_le_of_le_add ((hrest.trans hBnd.hdB).trans (Nat.le_add_right _ _)))
      (by decide) (by decide) fun hS' hne' h17' =>
        DRun.refl hS' ⟨rfl, (hne' 16 (by decide)).trans hP16, fun _ => h17' (by decide)⟩
  cases hk : d - rest.length with
  | zero =>
    have hres_eq : symLayerIterStep I.circuit I.input (f :: rest, I.decodeBanks cat) =
        (rest, applyLeaves I.circuit I.input ⟨0, Nat.zero_lt_succ _⟩ f.dir
          (I.decodeBanks cat)) := by
      dsimp only [symLayerIterStep]
      split
      · rfl
      · omega
    refine DRun.step_lt_false hS4 (codeAt_sym_dispatch c 4 (by decide)) (by simp [h4_19, hk]) ?_
    refine DRun.step_assign hS4 (codeAt_sym_dispatch c 5 (by decide)) (v := if f.dir then 1 else 0)
      (by simp [h4_18, encodeSymFrame_div9 f.dir f.phase.isLt]) (by split_ifs <;> omega)
      (by decide) (by decide) fun hSA1 hA1_ne hA1_20 => ?_
    refine DRun.step_assign hSA1 (codeAt_sym_dispatch c 6 (by decide)) (v := 0) rfl
      (Nat.zero_le _) (by decide) (by decide) fun hSA hA2_ne hA2_21 => ?_
    refine DRun.trans (by decide) le_rfl (dRun_applyLeaves c I (Nat.zero_le d) hBnd.hn1B f.dir hSA
        ((hA2_ne 19 (by decide)).trans ((hA1_ne 19 (by decide)).trans (h4_19.trans hk)))
        ((hA2_ne 20 (by decide)).trans (hA1_20 (by decide))))
      fun rgE cat1 hSE hregE _ _ hdec1 => ?_
    refine DRun.step_lt_false hSE (codeAt_sym_apply c 20 (by decide))
      (by simp [hregE 21 (by decide), hA2_21 (by decide)]) ?_
    refine DRun.trans le_rfl le_rfl (hdoPop hSE
        ((hregE 16 (by decide)).trans ((hA2_ne 16 (by decide)).trans
          ((hA1_ne 16 (by decide)).trans h4_16)))
        ((hregE 17 (by decide)).trans ((hA2_ne 17 (by decide)).trans
          ((hA1_ne 17 (by decide)).trans h4_17))))
      fun _ _ hS' _ _ _ ⟨hct, h16', h17'⟩ =>
      DRun.refl hS' (by
        rw [hres_eq, hct]
        exact ⟨h16', h17', hdec1⟩)
  | succ k' =>
    have hLle : k' + 1 ≤ d := by omega
    refine DRun.step_lt_true hS4 (codeAt_sym_dispatch c 4 (by decide)) (by simp [h4_19, hk]) ?_
    rcases f with ⟨dir, ⟨ph, hph⟩⟩
    have h4_19s : r4.getD 19 0 = k' + 1 := h4_19.trans hk
    have hres_succ :
        symLayerIterStep I.circuit I.input (⟨dir, ⟨ph, hph⟩⟩ :: rest, I.decodeBanks cat) =
          symLayerIterStepCore I.circuit I.input k' hLle ⟨dir, ⟨ph, hph⟩⟩ rest
            (I.decodeBanks cat) := by
      dsimp only [symLayerIterStep]
      split
      · omega
      · rename_i k'' _
        obtain rfl : k'' = k' := by omega
        rfl
    have hfinishEven : ∀ (hph8 : ph < 8)
        {stM : LayerBankState I.circuit.maxDepth I.circuit.numGates (2 ^ I.bitWidth)},
        DRun c I B (lblDispatch + 7) lblAfterMid r4 cat 20 (fun _ ctM => I.decodeBanks ctM = stM) →
        DRun c I B (lblDispatch + 7) lblDispatch r4 cat 16 (fun rg' ct' =>
          rg'.getD 16 0 = encodeSymStack (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest) ∧
          (⟨dir, ⟨ph + 1, by omega⟩⟩ :: rest ≠ [] → rg'.getD 17 0 = rest.length) ∧
          I.decodeBanks ct' =
            addChildSums I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ ⟨k', by omega⟩ false stM) :=
      fun hph8 {_} hmid =>
        DRun.trans (by decide) le_rfl hmid fun rgM ctM hSM hMlt _ _ hdecM =>
          DRun.trans le_rfl le_rfl (reaches_symIter_finishEven c I hLle hBnd.h19B dir hph hph8
              rest (by omega) hSM ((hMlt 16 (by omega)).trans h4_16)
              ((hMlt 17 (by omega)).trans h4_17) ((hMlt 18 (by omega)).trans h4_18)
              ((hMlt 19 (by omega)).trans h4_19s))
            fun _ _ hS' _ _ _ ⟨h16', h17', hdec'⟩ =>
            DRun.refl hS' ⟨h16', fun _ => h17', hdec'.trans (congrArg _ hdecM)⟩
    rcases (by omega : ph = 0 ∨ (ph = 1 ∨ ph = 3 ∨ ph = 5 ∨ ph = 7) ∨
        (ph = 2 ∨ ph = 4 ∨ ph = 6) ∨ ph = 8) with rfl | hodd | hmid | rfl
    · have hp0 : DRun c I B (lblDispatch + 7) lblAfterMid r4 cat 20 (fun _ ct2 =>
          I.decodeBanks ct2 = bumpTbl I.circuit ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ true
            (applyLeaves I.circuit I.input ⟨k' + 1, Nat.lt_succ_of_le hLle⟩ dir
              (I.decodeBanks cat))) := by
        have hph_mod := encodeSymFrame_mod9 dir (by decide : 0 < 9)
        refine DRun.step_lt_true hS4 (codeAt_sym_dispatch c 7 (by decide))
          (by
            simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod]
            decide) ?_
        refine DRun.step_lt_false hS4 (codeAt_sym_dispatch c 10 (by decide))
          (by
            simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod]
            decide) ?_
        refine DRun.step_lt_false hS4 (codeAt_sym_dispatch c 11 (by decide))
          (by
            simp only [eval_const, eval_mod, eval_reg, h4_18, hph_mod]
            decide) ?_
        refine DRun.step_assign hS4 (codeAt_sym_dispatch c 12 (by decide))
          (v := if dir then 1 else 0)
          (by simp only [eval_div, eval_reg, eval_const, h4_18,
            encodeSymFrame_div9 dir (ph := 0) (by decide)])
          (by split_ifs <;> omega) le_rfl (by decide) fun hSA1 hA1_ne hA1_20 => ?_
        refine DRun.step_assign hSA1 (codeAt_sym_dispatch c 13 (by decide)) (v := 1) rfl
          (by omega) (by decide) (by decide) fun hSA hA2_ne hA2_21 => ?_
        refine DRun.trans (by decide) le_rfl (dRun_applyLeaves c I hLle hBnd.hn1B dir hSA
            ((hA2_ne 19 (by decide)).trans ((hA1_ne 19 (by decide)).trans h4_19s))
            ((hA2_ne 20 (by decide)).trans (hA1_20 (by decide))))
          fun rgE ct1 hSE hregE _ _ hdec1 => ?_
        refine DRun.step_lt_true hSE (codeAt_sym_apply c 20 (by decide))
          (by simp [hregE 21 (by decide), hA2_21 (by decide)]) ?_
        refine DRun.step_assign hSE (codeAt_sym_apply c 21 (by decide)) (v := 1) rfl
          (by omega) le_rfl (by decide) fun hSB hB_ne hB_20 => ?_
        refine DRun.trans (by decide) le_rfl (dRun_bumpTbl c I (by omega) hLle true hSB
            ((hB_ne 19 (by decide)).trans ((hregE 19 (by decide)).trans
              ((hA2_ne 19 (by decide)).trans ((hA1_ne 19 (by decide)).trans h4_19s))))
            (hB_20 (by decide)))
          fun _ _ hSM _ _ _ hdec2 => DRun.refl hSM (by rw [hdec2, hdec1])
      have h := hfinishEven (by decide) hp0
      rw [hres_succ]
      dsimp only [symLayerIterStepCore]
      exact h
    · rcases hodd with rfl | rfl | rfl | rfl <;>
        exact DRun.trans le_rfl le_rfl (reaches_symIter_odd c I hBnd.h19B dir (by decide)
          (by decide) rfl rest (by omega) hS4 h4_16 h4_17 h4_18)
          fun _ _ hS' _ _ _ ⟨hct, h16', h17'⟩ =>
            DRun.refl hS' (by
              rw [hres_succ, hct]
              dsimp only [symLayerIterStepCore]
              exact ⟨h16', fun _ => h17', rfl⟩)
    · rcases hmid with rfl | rfl | rfl <;>
      · have h := hfinishEven (by decide) (reaches_symIter_mid c I hLle hBnd dir (by decide)
          (by decide) rfl (by decide) hS4 h4_18 h4_19s)
        rw [hres_succ]
        dsimp only [symLayerIterStepCore]
        exact h
    · have hph_mod := encodeSymFrame_mod9 dir (by decide : 8 < 9)
      refine DRun.step_lt_false hS4 (codeAt_sym_dispatch c 7 (by decide))
        (by
          simp only [eval_mod, eval_reg, eval_const, h4_18, hph_mod]
          decide) ?_
      refine DRun.trans (by decide) le_rfl (symCvp_addChildSums_call c I (tag := 4) hLle true
          (codeAt_sym_dispatch c 8 (by decide)) (codeAt_sym_dispatch c 9 (by decide)) hS4 h4_19s rfl
          (Nat.le_trans (by decide : 1 ≤ 19) h19_ge) rfl (by omega))
        fun rgX ct1 hSX hX_lt20 _ _ ⟨hX21, hdec1⟩ => ?_
      refine DRun.step_lt_true hSX (codeAt_sym_addCh c 25 (by decide)) (by simp [hX21]) ?_
      refine DRun.step_lt_false hSX (codeAt_sym_addCh c 26 (by decide)) (by simp [hX21]) ?_
      refine DRun.step_lt_false hSX (codeAt_sym_addCh c 27 (by decide)) (by simp [hX21]) ?_
      refine DRun.step_lt_false hSX (codeAt_sym_addCh c 28 (by decide)) (by simp [hX21]) ?_
      refine DRun.trans le_rfl le_rfl (hdoPop hSX ((hX_lt20 16 (by decide)).trans h4_16)
          ((hX_lt20 17 (by decide)).trans h4_17))
        fun _ _ hS' _ _ _ ⟨hct, h16', h17'⟩ =>
          DRun.refl hS' (by
            rw [hres_succ, hct]
            dsimp only [symLayerIterStepCore]
            exact ⟨h16', h17', hdec1⟩)

/-! ### Full pass and top-level catalytic driver -/

private theorem reaches_symPass {B : ℕ} (hBnd : EvalBounds I B) (dir : Bool)
    {regs : List ℕ} {cat : List Bool} (hS : EvalState I B regs cat)
    (h16 : regs.getD 16 0 = encodeSymStack [⟨dir, ⟨0, by decide⟩⟩]) (h17 : regs.getD 17 0 = 0) :
    DRun c I B lblDispatch lblDriverRet regs cat 16 (fun _ cat' =>
      I.decodeBanks cat' = layerExec I.circuit I.input I.circuit.maxDepth le_rfl dir
        (I.decodeBanks cat)) := by
  let d := I.circuit.maxDepth
  have hsteps : ∀ (t : ℕ) (stk : List SymLayerFrame) (rg : List ℕ) (ct : List Bool),
      stk.length ≤ d + 1 → EvalState I B rg ct →
      rg.getD 16 0 = encodeSymStack stk → (stk ≠ [] → rg.getD 17 0 = stk.length - 1) →
      DRun c I B lblDispatch lblDispatch rg ct 16 (fun rg' ct' =>
        let res := (symLayerIterStep I.circuit I.input)^[t] (stk, I.decodeBanks ct)
        rg'.getD 16 0 = encodeSymStack res.1 ∧
        (res.1 ≠ [] → rg'.getD 17 0 = res.1.length - 1) ∧
        I.decodeBanks ct' = res.2) := by
    intro t
    induction t with
    | zero =>
      intro stk rg ct _ hSg h16g h17g
      exact DRun.refl hSg ⟨h16g, h17g, rfl⟩
    | succ t ih =>
      intro stk rg ct hstk hSg h16g h17g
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
        exact DRun.refl hSg (by
          dsimp only
          rw [hnil]
          exact ⟨h16g, fun h => absurd rfl h, rfl⟩)
      | cons f rest =>
        have hrest : rest.length ≤ d := by
          simp only [List.length_cons] at hstk
          omega
        refine DRun.trans le_rfl le_rfl (reaches_symIter_oneStep c I hBnd f rest hrest hSg h16g
            (by simpa using h17g (List.cons_ne_nil f rest)))
          fun rg1 ct1 hS1 _ _ _ ⟨h16_1, h17_1, hdec1⟩ => ?_
        let st1 := symLayerIterStep I.circuit I.input (f :: rest, I.decodeBanks ct)
        have hstk1 : st1.1.length ≤ d + 1 := by
          simpa [st1] using
            symLayerIterStep_stack_le I.circuit I.input 1 (f :: rest) hstk (I.decodeBanks ct)
        have hiter : (symLayerIterStep I.circuit I.input)^[t + 1]
            (f :: rest, I.decodeBanks ct) =
            (symLayerIterStep I.circuit I.input)^[t] (st1.1, I.decodeBanks ct1) := by
          rw [Function.iterate_succ_apply, hdec1]
        simpa only [hiter] using ih st1.1 rg1 ct1 hstk1 hS1 h16_1 h17_1
  refine DRun.trans le_rfl le_rfl
    (hsteps (matPowIterSteps d) [⟨dir, ⟨0, by decide⟩⟩] regs cat (by simp) hS h16 fun _ => h17)
    fun rg1 ct1 hS1 _ _ _ ⟨h16_1, _, hdec1⟩ => ?_
  have hspec := symLayerIterStep_run_level (N := 2 ^ I.bitWidth) I.circuit I.input d le_rfl []
    (Nat.zero_le _) (Nat.sub_zero _) dir (I.decodeBanks cat)
  rw [hspec] at h16_1 hdec1
  exact DRun.step_lt_false hS1 (codeAt_sym_dispatch c 0 (by decide))
    (by simp [h16_1, encodeStackBase]) (DRun.refl hS1 hdec1)

private theorem reaches_driver {B : ℕ} (hBnd : EvalBounds I B)
    {regs : List ℕ} {τ : List Bool} (hS : EvalState I B regs τ) :
    ∃ cEnd, (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblDriver, regs, τ⟩ cEnd ∧
      ValidHaltCfg c B τ I.eval cEnd := by
  let d := I.circuit.maxDepth
  let m := I.circuit.maxFanIn
  let k := I.bitWidth
  have h19_ge : 19 ≤ B := hBnd.h19_ge
  let st0 := I.decodeBanks τ
  let top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  let rho := st0.out top I.outGate
  have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hrho_B : rho.val ≤ B := by
    have := ZMod.val_lt rho
    have := hBnd.h2k2B
    omega
  have hreadOut : ∀ {l₀ lExit : ℕ} {rg0 : List ℕ} {ct0 : List Bool},
      (symCvpProgram c).CodeAt l₀ (readCellBlock l₀ lExit (reg 0) (reg 4) (const 0)) →
      EvalState I B rg0 ct0 →
      DRun c I B l₀ lExit rg0 ct0 25 (fun rg' ct' =>
        ct' = ct0 ∧ rg'.getD 25 0 = ((I.decodeBanks ct0).out top I.outGate).val) := by
    intro l₀ lExit rg0 ct0 hcode hS0
    obtain ⟨rg', hr, hB', hlen', hlt', h25'⟩ :=
      reaches_readCellBlock hcode rfl (slot := 0) (Nat.lt_succ_self d) I.outGate.isLt
        (Nat.zero_lt_succ _)
        (fun a => a.getD 0 0 = d ∧ a.getD 4 0 = I.outGate.val)
        (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 0 (by omega)).trans h1, (heq 4 (by omega)).trans h2⟩)
        (fun _ h => h.1) (fun _ h => h.2) (fun _ _ => rfl)
        rg0 ct0 hS0.regs_le hS0.regs_len hS0.evalRegs.setup.r1 hS0.evalRegs.r11 hS0.evalRegs.r12
        ⟨hS0.evalRegs.setup.r0, hS0.evalRegs.setup.r4⟩ hS0.cat_len
    exact ⟨rg', ct0, hr, hS0.of_step (by decide) hB' hlen' hlt' rfl, hlt', rfl,
      fun _ _ => rfl, rfl, h25'⟩
  have hsetPass : ∀ {l₀ pVal stkVal : ℕ} {rg0 : List ℕ} {ct0 : List Bool},
      (symCvpProgram c).instr l₀ = .assign 15 (const pVal) (l₀ + 1) →
      (symCvpProgram c).instr (l₀ + 1) = .assign 16 (const stkVal) (l₀ + 2) →
      (symCvpProgram c).instr (l₀ + 2) = .assign 17 (const 0) lblDispatch →
      EvalState I B rg0 ct0 → pVal ≤ B → stkVal ≤ B →
      DRun c I B l₀ lblDispatch rg0 ct0 15 (fun rg' ct' =>
        ct' = ct0 ∧ rg'.getD 15 0 = pVal ∧ rg'.getD 16 0 = stkVal ∧ rg'.getD 17 0 = 0) := by
    intro l₀ pVal stkVal rg0 ct0 hi0 hi1 hi2 hS0 hpB hsB'
    refine DRun.step_assign hS0 hi0 rfl hpB le_rfl (by decide) fun hS1 _ h15 => ?_
    refine DRun.step_assign hS1 hi1 rfl hsB' (by decide) (by decide) fun hS2 h2_ne h16 => ?_
    refine DRun.step_assign hS2 hi2 rfl (Nat.zero_le _) (by decide) (by decide) fun hS3 h3_ne h17 =>
      DRun.refl hS3 ⟨rfl, (h3_ne 15 (by decide)).trans ((h2_ne 15 (by decide)).trans
        (h15 (by decide))), (h3_ne 16 (by decide)).trans (h16 (by decide)), h17 (by decide)⟩
  have hto28 : DRun c I B lblDriver (lblDriver + 28) regs τ 13 (fun rgB ctB =>
      ctB = τ ∧ rgB.getD 14 0 = if I.eval then 1 else 0) := by
    refine DRun.trans (by decide) le_rfl (hreadOut (codeAt_sym_driver_read0 c) hS)
      fun rg8 ct0 hS8 _ _ _ ⟨hct0, h8_25⟩ => ?_
    rw [hct0] at hS8 ⊢
    refine DRun.step_assign hS8 (codeAt_sym_driver c 8 (by decide)) (v := rho.val)
      (by simp [h8_25, rho, st0]) hrho_B le_rfl le_rfl fun hS9 _ h9_13 => ?_
    refine DRun.step_assign hS9 (codeAt_sym_driver c 9 (by decide)) (v := 0) rfl
      (Nat.zero_le _) (by decide) (by decide) fun hS10 h10_ne h10_14 => ?_
    refine DRun.trans (by decide) le_rfl (hsetPass (l₀ := lblDriver + 10)
        (codeAt_sym_driver c 10 (by decide)) (codeAt_sym_driver c 11 (by decide))
        (codeAt_sym_driver c 12 (by decide)) hS10 (Nat.zero_le _) (by omega))
      fun rgF0 ct0' hSF0 hF0_lt15 _ _ ⟨hct0', hF0_15, hF0_16, hF0_17⟩ => ?_
    rw [hct0'] at hSF0 ⊢
    refine DRun.trans (by decide) le_rfl (reaches_symPass c I hBnd true hSF0
        (by simpa [encodeStackBase, encodeSymFrame] using hF0_16) hF0_17)
      fun rgF catPlus hSF hF_lt16 hclPlus hothPlus hdecPlus => ?_
    have hF13 : rgF.getD 13 0 = rho.val :=
      (hF_lt16 13 (by decide)).trans ((hF0_lt15 13 (by decide)).trans
        ((h10_ne 13 (by decide)).trans (h9_13 (by decide))))
    have hF14 : rgF.getD 14 0 = 0 :=
      (hF_lt16 14 (by decide)).trans ((hF0_lt15 14 (by decide)).trans (h10_14 (by decide)))
    refine DRun.step_lt_false hSF (codeAt_sym_driver c 13 (by decide))
      (by simp [(hF_lt16 15 (by decide)).trans hF0_15]) ?_
    refine DRun.trans (by decide) le_rfl (hreadOut (codeAt_sym_driver_read1 c) hSF)
      fun rg22 ctP hS22 h22_lt25 _ _ ⟨hctP, h22_25⟩ => ?_
    rw [hctP] at hS22 ⊢
    let rho' := (I.decodeBanks catPlus).out top I.outGate
    have h22_13 : rg22.getD 13 0 = rho.val := (h22_lt25 13 (by decide)).trans hF13
    have h22_14 : rg22.getD 14 0 = 0 := (h22_lt25 14 (by decide)).trans hF14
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
      have htop' :
          decide ((layerExec I.circuit I.input d le_rfl true st0).out top I.outGate ≠ rho) =
            I.eval := by
        simpa only [evalTopBank, SymCircuitValueInstance.eval, rho, top, d] using htop
      rw [hne_iff, hrp, ← htop', decide_eq_true_eq]
    have hcmp : DRun c I B (lblDriver + 22) (lblDriver + 25) rg22 catPlus 14
        (fun rg25 ct25 => ct25 = catPlus ∧ rg25.getD 14 0 = if I.eval then 1 else 0) := by
      have hset1 (hev : I.eval = true) :
          DRun c I B (lblDriver + 24) (lblDriver + 25) rg22 catPlus 14
            (fun rg25 ct25 => ct25 = catPlus ∧ rg25.getD 14 0 = if I.eval then 1 else 0) :=
        DRun.step_assign hS22 (codeAt_sym_driver c 24 (by decide)) (v := 1) rfl (by omega)
          le_rfl (by decide) fun hS' _ h14' =>
            DRun.refl hS' ⟨rfl, (h14' (by decide)).trans (by simp [hev])⟩
      rcases lt_trichotomy rho'.val rho.val with hlt | heq | hgt
      · exact DRun.step_lt_true hS22 (codeAt_sym_driver c 22 (by decide))
          (by simpa [h22_25, h22_13] using hlt) (hset1 (hdiff_iff.mp (ne_of_lt hlt)))
      · have hev : I.eval = false := Bool.eq_false_iff.mpr fun ht => (hdiff_iff.mpr ht) heq
        refine DRun.step_lt_false hS22 (codeAt_sym_driver c 22 (by decide))
          (by simp [h22_25, h22_13, ← heq, rho']) ?_
        refine DRun.step_lt_false hS22 (codeAt_sym_driver c 23 (by decide))
          (by simp [h22_25, h22_13, heq, rho']) ?_
        exact DRun.refl hS22 ⟨rfl, h22_14.trans (by simp [hev])⟩
      · refine DRun.step_lt_false hS22 (codeAt_sym_driver c 22 (by decide))
          (by simpa [h22_25, h22_13, rho'] using hgt.le) ?_
        exact DRun.step_lt_true hS22 (codeAt_sym_driver c 23 (by decide))
          (by simpa [h22_25, h22_13] using hgt) (hset1 (hdiff_iff.mp (ne_of_gt hgt)))
    refine DRun.trans (by decide) le_rfl hcmp fun rg25 ct25 hS25 _ _ _ ⟨hct25, h25_14⟩ => ?_
    rw [hct25] at hS25 ⊢
    refine DRun.trans (by decide) le_rfl (hsetPass (l₀ := lblDriver + 25)
        (codeAt_sym_driver c 25 (by decide)) (codeAt_sym_driver c 26 (by decide))
        (codeAt_sym_driver c 27 (by decide)) hS25 (by omega) (by omega))
      fun rgB0 ctP' hSB0 hB0_lt15 _ _ ⟨hctP', hB0_15, hB0_16, hB0_17⟩ => ?_
    rw [hctP'] at hSB0 ⊢
    refine DRun.trans (by decide) le_rfl (reaches_symPass c I hBnd false hSB0
        (by simpa [encodeStackBase, encodeSymFrame] using hB0_16) hB0_17)
      fun rgB catRest hSB hB_lt16 hclRest hothRest hdecRest => ?_
    have hcat_eq : catRest = τ := by
      refine cat_eq_of_decodeBanks_eq (hclRest.trans hclPlus) ?_
        fun idx hidx => (hothRest idx hidx).trans (hothPlus idx hidx)
      change I.decodeBanks catRest = I.decodeBanks τ
      rw [hdecRest, hdecPlus]
      exact layerExec_inv I.circuit (Nat.lt_pow_succ_log_self (b := 2) (by decide) m) I.input d
        le_rfl true (I.decodeBanks τ)
    exact DRun.step_lt_true hSB (codeAt_sym_driver c 13 (by decide))
      (by simp [(hB_lt16 15 (by decide)).trans hB0_15])
      (DRun.refl hSB
        ⟨hcat_eq, (hB_lt16 14 (by decide)).trans ((hB0_lt15 14 (by decide)).trans h25_14)⟩)
  obtain ⟨rgB, ctB, hpre28, hSB, _, _, _, hcat_eq, hB14⟩ := hto28
  subst hcat_eq
  have hs28 := Reaches.lt (w := I.encode) (cat := ctB) hSB.regs_le hSB.regs_len
    (codeAt_sym_driver c 28 (by decide))
  simp only [eval_const, eval_reg, hB14] at hs28
  cases hev : I.eval with
  | true =>
    simp only [hev, ↓reduceIte, Nat.zero_lt_one] at hs28
    exact ⟨⟨lblAcc, rgB, ctB⟩, hpre28.trans hs28,
      { regs_le := hSB.regs_le, regs_length := hSB.regs_len,
        label_le := (by decide : lblAcc ≤ lblCodeLen),
        cat_eq := rfl, instr_halt := sym_instr_acc c }⟩
  | false =>
    simp only [hev, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl] at hs28
    exact ⟨⟨lblRej, rgB, ctB⟩, hpre28.trans hs28,
      { regs_le := hSB.regs_le, regs_length := hSB.regs_len,
        label_le := (by decide : lblRej ≤ lblCodeLen),
        cat_eq := rfl, instr_halt := sym_instr_rej c }⟩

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
  have hhdr_le : d + s + m + n + out + 5 ≤ L := by
    have := hVW.len_eq
    simp only [encodedLength, inputOffset, acceptOffset, childOffset, leafOffset,
      depthOffset] at this
    omega
  obtain ⟨_, hL2, hL1⟩ := symCvp_poly_bounds (c := c) (L := w.length)
  obtain ⟨I, hIw, hIdcap⟩ := exists_instance_of_validWord hVW
  have hIw' : I.encode = w := hIw
  rcases validWord_header_unique hVW.hdr_eq (hIw' ▸ validWord_of_instance I (hIw' ▸ hIdcap)) with
    ⟨hdEq, hsEq, hmEq, hnEq, houtEq⟩
  have hk_le : Nat.log 2 m + 1 ≤ L + 1 := by
    have := Nat.log_le_self 2 m
    omega
  have h2m : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m + 2 := by
    rcases eq_or_ne m 0 with rfl | hne
    · decide
    · rw [pow_succ']
      have := Nat.pow_log_le_self 2 hne
      omega
  have h5L : 5 * (w.length + 1) ≤ (w.length + 1) * (w.length + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h19B : 19 ^ (d + 1) ≤ B := by
    have h1 : 19 ^ (d + 1) ≤ 32 * (2 ^ (Nat.log2 L + 1)) ^ (5 * c) := by
      have : 5 * d ≤ (Nat.log2 L + 1) * (5 * c) :=
        (Nat.mul_le_mul_left 5 hVW.depth_cap).trans_eq (by ring)
      nat_log
    have h2log : 2 ^ (Nat.log2 L + 1) ≤ (L + 1) ^ 2 := by
      have h := Nat.two_pow_log2_succ_le L
      have hsq : 2 * (L + 1) ≤ (L + 1) ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h32 : 32 ≤ (L + 1) ^ 2 := by
      rw [sq]
      exact (show 32 ≤ 6 * 6 by decide).trans (Nat.mul_le_mul (by omega) (by omega))
    exact h1.trans (by
      dsimp only [B, symCvpBound]
      nat_log)
  have hcat_fits : Cslib.Catalytic.flatBitCount d s (Nat.log 2 m + 1) ≤ τ.length := by
    rw [hτ, Turing.MultiTapeTM.encBits_apply, symCatPoly_eval]
    have h1 : Cslib.Catalytic.flatBitCount d s (Nat.log 2 m + 1) ≤
        (d + 1) * s * (2 * m + 4) * (Nat.log 2 m + 1) := by
      unfold Cslib.Catalytic.flatBitCount bankCellCount
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    exact h1.trans (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) hk_le)
  obtain ⟨rgD, hrunK, hBD, hlenD, hSD, h11D, h12D⟩ :=
    reaches_kSetup c (by omega) rgK τ hBK hlenK hSK
  have hED : EvalRegs I rgD :=
    { setup := houtEq ▸ hdEq ▸ hsEq ▸ hmEq ▸ hnEq ▸ hSD
      r11 := by
        rw [bitWidth, hmEq]
        exact h11D
      r12 := by
        rw [bitWidth, hmEq]
        exact h12D }
  have hBnd : EvalBounds I B :=
    { hsB := by omega
      hm1B := by omega
      hn1B := by omega
      hdB := by omega
      hkB := by
        rw [bitWidth, hmEq]
        omega
      h2k2B := by
        rw [bitWidth, hmEq]
        omega
      h19B := hdEq.symm ▸ h19B }
  have hcat_I : I.flatBitCount ≤ τ.length := by
    rw [SymCircuitValueInstance.flatBitCount, bitWidth, hdEq, hsEq, hmEq]
    exact hcat_fits
  obtain ⟨cEnd, hdrv, hHalt⟩ := reaches_driver c I hBnd ⟨hBD, hlenD, hED, hcat_I⟩
  have hdec_eq : (open scoped Classical in decide (w ∈ symCircuitValueLang c)) = I.eval := by
    open scoped Classical in
    rw [← hIw, encSymCircuitValue_mem_symCircuitValueLang_iff c I (hIw ▸ hIdcap)]
    cases I.eval <;> simp
  exact ⟨cEnd, hrunK.trans (hIw' ▸ hdrv), hdec_eq ▸ hHalt⟩

end Cslib.Complexity.SymCircuitValue
