/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.Verify
import CslibFrontier.Foundations.Data.List.Lookup
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Atomic catalytic layer operations (`applyLeaves`, `bumpTbl`, `addChildSums`, `accumLookup`)

This module proves exact bank-level specifications for the four atomic layer-operation blocks of
`Cslib.Complexity.SymCircuitValue.symCvpProgram`:

* `reaches_applyLeaves`: simulates `Cslib.Catalytic.applyLeaves` at `lblApply → lblApplyExit`,
* `reaches_bumpTbl`: simulates `Cslib.Catalytic.bumpTbl` at `lblBump → lblAfterMid`,
* `reaches_addChildSums`: simulates `Cslib.Catalytic.addChildSums` at `lblAddCh → lblAddChExit`, and
* `reaches_accumLookup`: simulates `Cslib.Catalytic.accumLookup` at `lblAccum → lblAfterMid`.

All four operations share the gate-scanning loop driver `symCvp_gateForLoop`, and the three
internal-gate operations share the active-gate guard `reaches_activeGateGuard`.

## Main definitions

* `Cslib.Complexity.SymCircuitValue.EvalRegs`: immutable register bundle `r0..r12` during catalytic
  evaluation of a `SymCircuitValueInstance` (`SetupRegs` plus `r11 = I.bitWidth` and
  `r12 = 2 ^ I.bitWidth`).
* `Cslib.Complexity.SymCircuitValueInstance.bitWidth`,
  `Cslib.Complexity.SymCircuitValueInstance.decodeBanks`,
  `Cslib.Complexity.SymCircuitValueInstance.flatBitCount`: reducible catalytic-bank abbreviations
  shared across layer operations and the stack driver.

## Main results

* `Cslib.Complexity.SymCircuitValue.reaches_applyLeaves`,
  `Cslib.Complexity.SymCircuitValue.reaches_bumpTbl`,
  `Cslib.Complexity.SymCircuitValue.reaches_addChildSums`,
  `Cslib.Complexity.SymCircuitValue.reaches_accumLookup`: exact reachability and catalytic-bank
  specifications for the four layer-operation blocks.

## Implementation notes

Each theorem expresses its catalytic-bank state through the reducible instance abbreviations
`I.bitWidth`, `I.decodeBanks`, and `I.flatBitCount`, eliminating local `let` bindings in theorem
statements. A private per-gate loop invariant (`GateLoopInv`) and two small private index-update
lemmas (`ite_gateLt_succ_of_ne` and `ite_gateLt_succ_of_not_active`) factor out the gate-prefix
step shared across all four inductive loop proofs.
-/

open Cslib.ForMathlib.List (getD_set_ne)

public section

namespace Cslib.Complexity.SymCircuitValueInstance

/-- Catalytic cell bit-width `⌊log₂ maxFanIn⌋ + 1` for a normalized instance. -/
abbrev bitWidth (I : SymCircuitValueInstance) : ℕ :=
  Nat.log 2 I.circuit.maxFanIn + 1

/-- Catalytic bank view decoded from a flat binary catalytic tape `cat`. -/
abbrev decodeBanks (I : SymCircuitValueInstance) (cat : List Bool) :
    Cslib.Catalytic.LayerBankState I.circuit.maxDepth I.circuit.numGates (2 ^ I.bitWidth) :=
  Cslib.Catalytic.decodeBanks I.circuit.maxDepth I.circuit.numGates I.bitWidth cat

/-- Total number of catalytic tape bits used by `I.decodeBanks`. -/
abbrev flatBitCount (I : SymCircuitValueInstance) : ℕ :=
  Cslib.Catalytic.flatBitCount I.circuit.maxDepth I.circuit.numGates I.bitWidth

end Cslib.Complexity.SymCircuitValueInstance

namespace Cslib.Complexity.SymCircuitValue

open Cslib.Complexity.CatalyticStep
open _root_.Turing _root_.Turing.CounterProgram _root_.Turing.CounterProgram.Expr
open Cslib.Catalytic
open SymCircuitValueInstance
open CatalyticCounterProgram (Reaches)

/-! ### Evaluation register invariants and shared gate-loop helpers -/

/-- Immutable registers `r0..r12` during catalytic evaluation of a `SymCircuitValueInstance`. -/
structure EvalRegs (I : SymCircuitValueInstance) (rg : List ℕ) : Prop where
  /-- Header and section-offset registers `r0..r10`. -/
  setup : SetupRegs I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
    I.outGate.val rg
  /-- Cell bit-width `r11 = I.bitWidth`. -/
  r11 : rg.getD 11 0 = I.bitWidth
  /-- Cell modulus `r12 = 2 ^ I.bitWidth`. -/
  r12 : rg.getD 12 0 = 2 ^ I.bitWidth

theorem EvalRegs.of_eq {I : SymCircuitValueInstance} {k : ℕ} {rg rg' : List ℕ}
    (hk : 13 ≤ k) (heq : ∀ i < k, rg'.getD i 0 = rg.getD i 0) (h : EvalRegs I rg) :
    EvalRegs I rg' where
  setup := h.setup.of_eq (by omega) heq
  r11 := (heq 11 (by omega)).trans h.r11
  r12 := (heq 12 (by omega)).trans h.r12

private structure GateLoopInv (I : SymCircuitValueInstance) (L : ℕ) (sgn : Bool)
    (rg : List ℕ) : Prop where
  /-- Immutable circuit and cell-width registers `r0..r12`. -/
  eval : EvalRegs I rg
  /-- Current circuit layer `r19 = L`. -/
  r19 : rg.getD 19 0 = L
  /-- Operation sign bit `r20 = if sgn then 1 else 0`. -/
  r20 : rg.getD 20 0 = if sgn then 1 else 0

private theorem ite_gateLt_succ_of_ne {L g ℓ' g' : ℕ} {P : Prop}
    [Decidable (ℓ' = L ∧ g' < g ∧ P)] [Decidable (ℓ' = L ∧ g' < g + 1 ∧ P)]
    (hlg : ¬ (ℓ' = L ∧ g' = g)) {α : Type*} (a b : α) :
    (if ℓ' = L ∧ g' < g ∧ P then a else b) =
      (if ℓ' = L ∧ g' < g + 1 ∧ P then a else b) := by
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hne : g' ≠ g := fun he => hlg ⟨h1, he⟩
    exact ⟨h1, by omega, h3⟩

private theorem ite_gateLt_succ_of_not_active {s L g ℓ' : ℕ} (hg : g < s) {g' : Fin s}
    {Act : Fin s → Prop} [Decidable (ℓ' = L ∧ g'.val < g ∧ Act g')]
    [Decidable (ℓ' = L ∧ g'.val < g + 1 ∧ Act g')]
    (hnact : ¬ Act ⟨g, hg⟩) {α : Type*} (a b : α) :
    (if ℓ' = L ∧ g'.val < g ∧ Act g' then a else b) =
      (if ℓ' = L ∧ g'.val < g + 1 ∧ Act g' then a else b) := by
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    by_contra hge
    have hgf : g' = ⟨g, hg⟩ := Fin.ext (show g'.val = g by omega)
    subst hgf
    exact hnact h3

section LayerOps

variable (c : ℕ) (I : SymCircuitValueInstance)

private theorem symCvp_gateForLoop {B L lInit lInc lExit : ℕ} (hsB : I.circuit.numGates ≤ B)
    (sgn : Bool)
    (hInit : (symCvpProgram c).instr lInit = .assign 22 (const 0) (lInit + 1))
    (hHead : (symCvpProgram c).instr (lInit + 1) = .lt (reg 22) (reg 1) (lInit + 2) lExit)
    (hInc : (symCvpProgram c).instr lInc = .assign 22 (add (reg 22) (const 1)) (lInit + 1))
    (rg : List ℕ) (cat : List Bool)
    (BankInv : ℕ → LayerBankState I.circuit.maxDepth I.circuit.numGates (2 ^ I.bitWidth) → Prop)
    (hBank0 : BankInv 0 (I.decodeBanks cat))
    (hbody : ∀ g < I.circuit.numGates, ∀ rgG ct,
      (∀ x ∈ rgG, x ≤ B) → rgG.length = 30 → rgG.getD 22 0 = g →
      (∀ i < 22, rgG.getD i 0 = rg.getD i 0) →
      EvalRegs I rgG → rgG.getD 19 0 = L → rgG.getD 20 0 = (if sgn then 1 else 0) →
      ct.length = cat.length →
      BankInv g (I.decodeBanks ct) →
      (∀ idx, I.flatBitCount ≤ idx → ct.getD idx false = cat.getD idx false) →
      ∃ rg1 ct1,
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨lInit + 2, rgG, ct⟩ ⟨lInc, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧
        (∀ i ≤ 22, rg1.getD i 0 = rgG.getD i 0) ∧
        ct1.length = cat.length ∧
        BankInv (g + 1) (I.decodeBanks ct1) ∧
        (∀ idx, I.flatBitCount ≤ idx → ct1.getD idx false = cat.getD idx false))
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30)
    (hE : EvalRegs I rg) (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0) :
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lInit, rg, cat⟩ ⟨lExit, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      BankInv I.circuit.numGates (I.decodeBanks cat') ∧
      (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  let Inv (g : ℕ) (rgG : List ℕ) (ct : List Bool) : Prop :=
    (∀ i < 22, rgG.getD i 0 = rg.getD i 0) ∧ ct.length = cat.length ∧
      BankInv g (I.decodeBanks ct) ∧
      (∀ idx, I.flatBitCount ≤ idx → ct.getD idx false = cat.getD idx false)
  exact Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
    (lInit := lInit) (lHead := lInit + 1) (lBody := lInit + 2) (lInc := lInc) (lExit := lExit)
    (idxReg := 22) (bound := I.circuit.numGates) (boundE := reg 1) hInit hHead hInc
    (by simp) hsB Inv
    (fun _ _ _ _ ⟨hlt, hcl, hbi, hoth⟩ =>
      ⟨fun i hi => (getD_set_ne (by omega)).trans (hlt i hi), hcl, hbi, hoth⟩)
    (fun _ _ _ _ hI => (hI.1 1 (by omega)).trans hE.setup.r1)
    (fun g hg rgG ct hBG hlenG h22G ⟨hlt, hcl, hbi, hoth⟩ => by
      obtain ⟨rg1, ct1, hrun, hB1, hlen1, hle22, hcl1, hbi1, hoth1⟩ :=
        hbody g hg rgG ct hBG hlenG h22G hlt (hE.of_eq (by omega) hlt)
          ((hlt 19 (by omega)).trans h19) ((hlt 20 (by omega)).trans h20) hcl hbi hoth
      exact ⟨rg1, ct1, hrun, hB1, hlen1, (hle22 22 le_rfl).trans h22G,
        fun i hi => (hle22 i (by omega)).trans (hlt i hi), hcl1, hbi1, hoth1⟩)
    rg cat hB hlen ⟨fun _ _ => rfl, rfl, hBank0, fun _ _ => rfl⟩

/-- Active internal-gate guard (`2..4`) shared by `bumpTbl`, `addChildSums`, and `accumLookup`:
jumps to `base + 5` iff `1 ≤ gateDepth g ∧ gateDepth g ≤ L`, else jumps to `lSkip`. -/
private theorem reaches_activeGateGuard {B base lSkip L g : ℕ}
    (hcode0 : (symCvpProgram c).instr (base + 2) =
      .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) lSkip lSkip)
    (hcode1 : (symCvpProgram c).instr (base + 3) = .lt (reg 19) (reg 0) (base + 4) (base + 5))
    (hcode2 : (symCvpProgram c).instr (base + 4) =
      .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19)) lSkip (base + 5) lSkip)
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth)
    (hg : g < I.circuit.numGates) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h22 : rg.getD 22 0 = g) :
    (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨base + 2, rg, cat⟩
      ⟨if 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        then base + 5 else lSkip, rg, cat⟩ := by
  have hs2 := Reaches.inRead (w := I.encode) (cat := cat) hB hlen hcode0
  have hd0 := I.getElem?_encode_depth hg (show 0 < I.circuit.maxDepth by omega)
  simp only [Nat.add_zero] at hd0
  rw [hE.setup.eval_depthBase h22, hd0] at hs2
  by_cases hg1 : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩
  · have hpos : decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = true := by
      simp only [decide_eq_true_eq]
      omega
    simp only [hpos] at hs2
    have hs3 := Reaches.lt (w := I.encode) (cat := cat) hB hlen hcode1
    simp only [eval_reg, h19, hE.setup.r0] at hs3
    by_cases hLd : L < I.circuit.maxDepth
    · simp only [hLd, ↓reduceIte] at hs3
      have hs4 := Reaches.inRead (w := I.encode) (cat := cat) hB hlen hcode2
      have hdL := I.getElem?_encode_depth hg hLd
      rw [hE.setup.eval_depthAddr h22 h19, hdL] at hs4
      by_cases hgle : I.circuit.gateDepth ⟨g, hg⟩ ≤ L
      · simp only [show decide (L < I.circuit.gateDepth ⟨g, hg⟩) = false by
          simp only [decide_eq_false_iff_not]; omega] at hs4
        simpa [hg1, hgle] using (hs2.trans hs3).trans hs4
      · simp only [show decide (L < I.circuit.gateDepth ⟨g, hg⟩) = true by
          simp only [decide_eq_true_eq]; omega] at hs4
        simpa [hg1, hgle] using (hs2.trans hs3).trans hs4
    · obtain rfl : L = I.circuit.maxDepth := by omega
      have hgle : I.circuit.gateDepth ⟨g, hg⟩ ≤ I.circuit.maxDepth := I.circuit.gateDepth_le _
      simp only [Nat.lt_irrefl, ↓reduceIte] at hs3
      simpa [hg1, hgle] using hs2.trans hs3
  · simp only [show decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = false by
      simp only [decide_eq_false_iff_not]; omega] at hs2
    simpa [hg1] using hs2

/-! ### `applyLeavesBlock` (`lblApply → lblApplyExit`) -/

/-- Exact specification of `applyLeavesBlock` (`lblApply → lblApplyExit`). -/
theorem reaches_applyLeaves {B L : ℕ}
    (hL : L ≤ I.circuit.maxDepth) (hn1B : I.circuit.numInputs + 1 ≤ B)
    (sgn : Bool) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0)
    (hclen : I.flatBitCount ≤ cat.length) :
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblApply, rg, cat⟩ ⟨lblApplyExit, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      I.decodeBanks cat' = applyLeaves I.circuit I.input ⟨L, Nat.lt_succ_of_le hL⟩ sgn
        (I.decodeBanks cat) ∧
      (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  have hsB : I.circuit.numGates ≤ B := by
    rw [← hE.setup.r1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let n := I.circuit.numInputs
  let k := I.bitWidth
  let st0 := I.decodeBanks cat
  -- Phase 1: helper invoking the embedded `symRippleBlock` on `out[L, g]`.
  have hrip_once : ∀ (g : ℕ) (hg : g < s) (rgR : List ℕ) (ctR : List Bool),
      (∀ x ∈ rgR, x ≤ B) → rgR.length = 30 → GateLoopInv I L sgn rgR → rgR.getD 22 0 = g →
      I.flatBitCount ≤ ctR.length →
      ∃ rg1 ct1,
        (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨lblApply + 6, rgR, ctR⟩ ⟨lblApply + 11, rg1, ct1⟩ ∧
        (∀ x ∈ rg1, x ≤ B) ∧ rg1.length = 30 ∧ (∀ i < 29, rg1.getD i 0 = rgR.getD i 0) ∧
        ct1.length = ctR.length ∧
        (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
          (I.decodeBanks ct1).out ℓ' g' =
            (I.decodeBanks ctR).out ℓ' g' +
              if ℓ'.val = L ∧ g'.val = g then signedOne sgn else 0) ∧
        (I.decodeBanks ct1).sum = (I.decodeBanks ctR).sum ∧
        (I.decodeBanks ct1).tbl = (I.decodeBanks ctR).tbl ∧
        (∀ idx, I.flatBitCount ≤ idx → ct1.getD idx false = ctR.getD idx false) := by
    intro g hg rgR ctR hBR hlenR hInv h22R hCR
    obtain ⟨hs6, hB6, hlen6, h6_ne, h6_29⟩ := Reaches.assign_bound (w := I.encode) (cat := ctR)
      (v := 0) hBR hlenR (codeAt_sym_apply c 6 (by decide)) rfl (Nat.zero_le _)
    have h6_lt29 : ∀ i < 29, (rgR.set 29 0).getD i 0 = rgR.getD i 0 :=
      fun i hi => h6_ne i (by omega)
    obtain ⟨rg1, ct1, hrunR, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
      reaches_symRippleBlock (codeAt_sym_apply_ripple c) rfl (slot := 0) (Nat.lt_succ_of_le hL) hg
        (Nat.zero_lt_succ _) sgn (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
        (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
        (fun _ h => h.1) (fun _ h => h.2) (fun _ _ => rfl)
        k 0 (rgR.set 29 0) ctR (Nat.zero_add k) hB6 hlen6
        ((h6_lt29 1 (by omega)).trans hInv.eval.setup.r1)
        ((h6_lt29 11 (by omega)).trans hInv.eval.r11)
        ((h6_lt29 12 (by omega)).trans hInv.eval.r12)
        ((h6_lt29 20 (by omega)).trans hInv.r20)
        (h6_29 (by simp))
        ⟨(h6_lt29 19 (by omega)).trans hInv.r19, (h6_lt29 22 (by omega)).trans h22R⟩ hCR
    have hof1 : ofBits (cellBits s k ct1 L g 0) =
        ofBits (cellBits s k ctR L g 0) + signedOne sgn := by
      dsimp only [s, k] at hcell1 ⊢
      rw [hcell1]
      cases sgn
      · simp [ofBits_rippleSubBit, signedOne_false, sub_eq_add_neg]
      · simp [ofBits_rippleAddBit, signedOne_true]
    have hupd := decodeBanks_update_cell (d := d) (Nat.lt_succ_of_le hL) hg (Nat.zero_lt_succ _)
      hof1 hoth1
    exact ⟨rg1, ct1, hs6.trans hrunR, hB1, hlen1, fun i hi => (hreg1 i hi).trans (h6_lt29 i hi),
      hcl1, fun ℓ' g' => by simpa only [and_true] using hupd.out_eq ℓ' g',
      (by funext ℓ' g'; rw [hupd.sum_eq]; simp; rfl),
      (by funext ℓ' g' y; rw [hupd.tbl_eq]; simp [show (0 : ℕ) ≠ 2 + y.val by omega]; rfl),
      hupd.tail_eq⟩
  -- Phase 2: bank invariant across the gate loop `g = 0 .. s - 1`.
  let BankInv (g0 : ℕ) (st : LayerBankState d s (2 ^ k)) : Prop :=
    (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
      st.out ℓ' g' = st0.out ℓ' g' +
        if ℓ'.val = L ∧ g'.val < g0 ∧ I.circuit.gateDepth g' = 0 then
          signedOne sgn * BitString.bitVal (ZMod (2 ^ k)) ((I.circuit.leafSpec g').eval I.input)
        else 0) ∧
    st.sum = st0.sum ∧ st.tbl = st0.tbl
  have hstep_out : ∀ {g : ℕ} (hg : g < s) {st ct1 : List Bool},
      (∀ ℓ' g', (I.decodeBanks ct1).out ℓ' g' =
        (I.decodeBanks st).out ℓ' g' +
          if ℓ'.val = L ∧ g'.val = g ∧ I.circuit.gateDepth ⟨g, hg⟩ = 0 then
            signedOne sgn * BitString.bitVal (ZMod (2 ^ k))
              ((I.circuit.leafSpec ⟨g, hg⟩).eval I.input)
          else 0) →
      (I.decodeBanks ct1).sum = (I.decodeBanks st).sum →
      (I.decodeBanks ct1).tbl = (I.decodeBanks st).tbl →
      BankInv g (I.decodeBanks st) → BankInv (g + 1) (I.decodeBanks ct1) :=
    fun {g} hg {_ _} hout hsum htbl ⟨hbo, hbs, hbt⟩ =>
      ⟨fun ℓ' g' => by
        rw [hout, hbo, add_assoc]
        congr 1
        by_cases hlg : ℓ'.val = L ∧ g'.val = g
        · obtain ⟨hℓe, hge⟩ := hlg
          have hg' : g' = ⟨g, hg⟩ := Fin.ext hge
          subst hg'
          simp [hℓe]
        · have hne : ¬ (ℓ'.val = L ∧ g'.val = g ∧ I.circuit.gateDepth ⟨g, hg⟩ = 0) := by
            rintro ⟨h1, h2, -⟩
            exact hlg ⟨h1, h2⟩
          simp only [hne, ↓reduceIte, add_zero]
          exact ite_gateLt_succ_of_ne hlg _ _,
       hsum.trans hbs, htbl.trans hbt⟩
  -- Phase 3: run the gate loop over `const true`, `const false`/`input`, and internal gates.
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ⟨hout', hsum', htbl'⟩, hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := lblApply) (lInc := lblApply + 19)
      (lExit := lblApplyExit)
      (codeAt_sym_apply c 0 (by decide)) (codeAt_sym_apply c 1 (by decide))
      (codeAt_sym_apply c 19 (by decide)) rg cat BankInv
      ⟨fun _ _ => by simp [st0, d, s, k], rfl, rfl⟩
      (fun g hg rgG ct hBG hlenG h22G _ hEG h19G h20G hclG hbiG hothG => by
        have hCG : I.flatBitCount ≤ ct.length := hclG.symm ▸ hclen
        have hs2 := Reaches.lt (w := I.encode) (cat := ct) hBG hlenG
          (codeAt_sym_apply c 2 (by decide))
        simp only [eval_const, eval_reg, hEG.setup.r0] at hs2
        have hstep_g0 : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
            ⟨lblApply + 2, rgG, ct⟩
            ⟨if I.circuit.gateDepth ⟨g, hg⟩ = 0 then lblApply + 4 else lblApply + 19, rgG, ct⟩ := by
          rcases eq_or_ne d 0 with hd0 | hdpos
          · have hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0 := by
              have := I.circuit.gateDepth_le ⟨g, hg⟩
              omega
            simp only [d] at hd0
            simpa [hd0, hg0] using hs2
          · have h0d : 0 < d := Nat.pos_of_ne_zero hdpos
            simp only [show 0 < I.circuit.maxDepth from h0d, ↓reduceIte] at hs2
            have hs3 := Reaches.inRead (w := I.encode) (cat := ct) hBG hlenG
              (codeAt_sym_apply c 3 (by decide))
            have hge := I.getElem?_encode_depth hg h0d
            simp only [Nat.add_zero] at hge
            rw [hEG.setup.eval_depthBase h22G, hge] at hs3
            by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
            · simpa [hg0] using hs2.trans hs3
            · simp only [show decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = true by
                simp only [decide_eq_true_eq]; omega] at hs3
              simpa [hg0] using hs2.trans hs3
        by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
        · simp only [hg0, ↓reduceIte] at hstep_g0
          have hs4 := Reaches.inRead (w := I.encode) (cat := ct) hBG hlenG
            (codeAt_sym_apply c 4 (by decide))
          have hlf1 := I.getElem?_encode_leaf hg (show 1 < n + 2 by omega)
          rw [hEG.setup.eval_leafAddr_expr h22G (t := 1) (tE := const 1) rfl, hlf1] at hs4
          simp only [hg0, ↓reduceIte] at hs4
          by_cases hctrue : I.circuit.leafSpec ⟨g, hg⟩ = .const true
          · -- Branch 1: constant-`true` leaf gate ripples immediately and skips the input loop.
            simp only [hctrue, leafCode, decide_true] at hs4
            obtain ⟨hs5, hB5, hlen5, h5_ne, h5_23⟩ := Reaches.assign_bound (w := I.encode)
              (cat := ct) (v := n) hBG hlenG (codeAt_sym_apply c 5 (by decide))
              (by simp only [eval_reg, hEG.setup.r3, n]) (show n ≤ B by dsimp only [n]; omega)
            have h5_lt23 : ∀ i < 23, (rgG.set 23 n).getD i 0 = rgG.getD i 0 :=
              fun i hi => h5_ne i (by omega)
            obtain ⟨rg11, ct1, hrip1, hB11, hlen11, hreg11, hcl1, hout1, hsum1, htbl1, hoth1⟩ :=
              hrip_once g hg (rgG.set 23 n) ct hB5 hlen5
                ⟨hEG.of_eq (by omega) h5_lt23, (h5_lt23 19 (by omega)).trans h19G,
                 (h5_lt23 20 (by omega)).trans h20G⟩ ((h5_lt23 22 (by omega)).trans h22G) hCG
            obtain ⟨hs11, hB8, hlen8, h8_ne, h8_23⟩ := Reaches.assign_bound (w := I.encode)
              (cat := ct1) (v := n + 1) hB11 hlen11 (codeAt_sym_apply c 11 (by decide))
              (by simp only [eval_add, eval_reg, eval_const, hreg11 23 (by omega), h5_23 (by simp)])
              hn1B
            have hs8 := Reaches.lt (w := I.encode) (cat := ct1) hB8 hlen8
              (codeAt_sym_apply c 8 (by decide))
            have h8_3 : (rg11.set 23 (n + 1)).getD 3 0 = n :=
              (h8_ne 3 (by decide)).trans ((hreg11 3 (by omega)).trans
                ((h5_lt23 3 (by omega)).trans hEG.setup.r3))
            simp only [eval_reg, h8_23 (by simp), h8_3, show ¬ n + 1 < n by omega,
              ↓reduceIte] at hs8
            refine ⟨rg11.set 23 (n + 1), ct1,
              ((((hstep_g0.trans hs4).trans hs5).trans hrip1).trans hs11).trans hs8, hB8, hlen8,
              fun i hi => (h8_ne i (by omega)).trans ((hreg11 i (by omega)).trans
                (h5_lt23 i (by omega))), hcl1.trans hclG,
              hstep_out hg (fun ℓ' g' => by simpa [hg0, hctrue, LeafSource.eval] using hout1 ℓ' g')
                hsum1 htbl1 hbiG, fun idx hidx => (hoth1 idx hidx).trans (hothG idx hidx)⟩
          · -- Branch 2: unified `i`-loop for `const false` and `input i0`.
            have hne1 : decide (leafCode (I.circuit.leafSpec ⟨g, hg⟩) = 1) = false := by
              cases hls : I.circuit.leafSpec ⟨g, hg⟩ with
              | const b => cases b <;> simp_all [leafCode]
              | input i0 =>
                change decide (2 + i0.val = 1) = false
                rw [decide_eq_false_iff_not]
                omega
            simp only [hne1] at hs4
            let hitBefore (i : ℕ) : Prop :=
              ∃ i0 : Fin n, I.circuit.leafSpec ⟨g, hg⟩ = .input i0 ∧ i0.val < i ∧ I.input i0 = true
            let IInv (i : ℕ) (rgI : List ℕ) (ctI : List Bool) : Prop :=
              (∀ j ≤ 22, rgI.getD j 0 = rgG.getD j 0) ∧ ctI.length = ct.length ∧
              (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
                (I.decodeBanks ctI).out ℓ' g' =
                  (I.decodeBanks ct).out ℓ' g' +
                    if ℓ'.val = L ∧ g'.val = g ∧ hitBefore i then signedOne sgn else 0) ∧
              (I.decodeBanks ctI).sum = (I.decodeBanks ct).sum ∧
              (I.decodeBanks ctI).tbl = (I.decodeBanks ct).tbl ∧
              (∀ idx, I.flatBitCount ≤ idx → ctI.getD idx false = ct.getD idx false)
            obtain ⟨rg19, ct1, hloopI, hB19, hlen19, hle22, hcl1, hout1, hsum1, htbl1, hoth1⟩ :=
              Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
                (lInit := lblApply + 7) (lHead := lblApply + 8) (lBody := lblApply + 9)
                (lInc := lblApply + 11) (lExit := lblApply + 19) (idxReg := 23) (bound := n)
                (boundE := reg 3) (codeAt_sym_apply c 7 (by decide))
                (codeAt_sym_apply c 8 (by decide)) (codeAt_sym_apply c 11 (by decide))
                (by simp) (by omega) IInv
                (fun _ _ _ _ ⟨h1, h2⟩ => ⟨fun j hj => (getD_set_ne (by omega)).trans (h1 j hj),
                  h2⟩)
                (fun _ _ _ _ hI => (hI.1 3 (by omega)).trans hEG.setup.r3)
                (fun i hi rgI ctI hBI hlenI h23I ⟨hleI, hclI, houtI, hsumI, htblI, hothI⟩ => by
                  have hEI := hEG.of_eq (k := 23) (by omega) fun j hj => hleI j (by omega)
                  have h22I : rgI.getD 22 0 = g := (hleI 22 le_rfl).trans h22G
                  have hs9 := Reaches.inRead (w := I.encode) (cat := ctI) hBI hlenI
                    (codeAt_sym_apply c 9 (by decide))
                  have hlf := I.getElem?_encode_leaf hg (show i + 2 < n + 2 by omega)
                  have heval9 :
                      (add (add (reg 6) (mul (reg 22) (add (reg 3) (const 2))))
                        (add (reg 23) (const 2))).eval rgI =
                      leafOffset d s I.circuit.maxFanIn n I.outGate.val + g * (n + 2) + (i + 2) :=
                    hEI.setup.eval_leafAddr_expr h22I
                      (by simp only [eval_add, eval_reg, eval_const, h23I])
                  rw [heval9, hlf] at hs9
                  simp only [hg0, ↓reduceIte] at hs9
                  have hnohit : I.circuit.leafSpec ⟨g, hg⟩ ≠ .input ⟨i, hi⟩ →
                      (hitBefore (i + 1) ↔ hitBefore i) := fun hne =>
                    ⟨fun ⟨i0, hls, hlt, htr⟩ =>
                      ⟨i0, hls, by
                        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with h | heq
                        · exact h
                        · exact absurd (hls.trans (congrArg LeafSource.input (Fin.ext heq))) hne,
                        htr⟩,
                     fun ⟨i0, hls, hlt, htr⟩ => ⟨i0, hls, by omega, htr⟩⟩
                  by_cases hmatch : I.circuit.leafSpec ⟨g, hg⟩ = .input ⟨i, hi⟩
                  · simp only [hmatch, leafCode,
                      show decide (2 + i = i + 2) = true by simp [Nat.add_comm]] at hs9
                    have hs10 := Reaches.inRead (w := I.encode) (cat := ctI) hBI hlenI
                      (codeAt_sym_apply c 10 (by decide))
                    have hin := I.getElem?_encode_input hi
                    simp only [eval_add, eval_reg, hEI.setup.r9, h23I, hin] at hs10
                    cases hx : I.input ⟨i, hi⟩ with
                    | false =>
                      simp only [hx] at hs10
                      have hiff : hitBefore (i + 1) ↔ hitBefore i :=
                        ⟨fun ⟨i0, hls, _, htr⟩ => by
                          have heq : i0 = ⟨i, hi⟩ := LeafSource.input.inj (hls.symm.trans hmatch)
                          subst heq
                          exact False.elim (Bool.false_ne_true (hx.symm.trans htr)),
                         fun ⟨i0, hls, hlt, htr⟩ => ⟨i0, hls, by omega, htr⟩⟩
                      exact ⟨rgI, ctI, hs9.trans hs10, hBI, hlenI, h23I, hleI, hclI,
                        fun ℓ' g' => by
                          rw [houtI]
                          exact congrArg _ (if_congr (by simp [hiff]) rfl rfl),
                        hsumI, htblI, hothI⟩
                    | true =>
                      simp only [hx] at hs10
                      obtain ⟨rg1, ct2, hrip2, hB2, hlen2, hreg2, hcl2, hout2, hsum2, htbl2,
                          hoth2⟩ := hrip_once g hg rgI ctI hBI hlenI
                        ⟨hEI, (hleI 19 (by omega)).trans h19G, (hleI 20 (by omega)).trans h20G⟩
                        h22I (hclI.symm ▸ hCG)
                      have hnot_pre : ¬ hitBefore i := fun ⟨i0, hls, hlt, _⟩ => by
                        have heq : i0 = ⟨i, hi⟩ := LeafSource.input.inj (hls.symm.trans hmatch)
                        subst heq
                        exact Nat.lt_irrefl _ hlt
                      have hhit_post : hitBefore (i + 1) :=
                        ⟨⟨i, hi⟩, hmatch, Nat.lt_succ_self i, hx⟩
                      refine ⟨rg1, ct2, (hs9.trans hs10).trans hrip2, hB2, hlen2,
                        (hreg2 23 (by omega)).trans h23I,
                        fun j hj => (hreg2 j (by omega)).trans (hleI j hj), hcl2.trans hclI,
                        fun ℓ' g' => ?_, hsum2.trans hsumI, htbl2.trans htblI,
                        fun idx hidx => (hoth2 idx hidx).trans (hothI idx hidx)⟩
                      rw [hout2, houtI]
                      simp [hnot_pre, hhit_post]
                  · have hcodeF :
                        decide (leafCode (I.circuit.leafSpec ⟨g, hg⟩) = i + 2) = false := by
                      cases hls : I.circuit.leafSpec ⟨g, hg⟩ with
                      | const b => cases b <;> simp [leafCode]
                      | input i0 =>
                        rw [leafCode, decide_eq_false_iff_not]
                        intro heq
                        exact hmatch (hls.trans (congrArg LeafSource.input
                          (Fin.ext (show i0.val = i by omega))))
                    simp only [hcodeF] at hs9
                    exact ⟨rgI, ctI, hs9, hBI, hlenI, h23I, hleI, hclI,
                      fun ℓ' g' => by
                        rw [houtI]
                        exact congrArg _ (if_congr (by simp [hnohit hmatch]) rfl rfl),
                      hsumI, htblI, hothI⟩)
                rgG ct hBG hlenG ⟨fun _ _ => rfl, rfl,
                  fun _ _ => by simp [hitBefore], rfl, rfl, fun _ _ => rfl⟩
            have hhit_eq : (if hitBefore n then signedOne sgn else (0 : ZMod (2 ^ k))) =
                signedOne sgn * BitString.bitVal (ZMod (2 ^ k))
                  ((I.circuit.leafSpec ⟨g, hg⟩).eval I.input) := by
              dsimp only [hitBefore]
              cases hls : I.circuit.leafSpec ⟨g, hg⟩ with
              | const b =>
                cases b
                · simp [LeafSource.eval]
                · exact absurd hls hctrue
              | input i0 =>
                cases hx : I.input i0 <;> simp [hx, LeafSource.eval]
            refine ⟨rg19, ct1, (hstep_g0.trans hs4).trans hloopI, hB19, hlen19, hle22,
              hcl1.trans hclG, hstep_out hg (fun ℓ' g' => ?_) hsum1 htbl1 hbiG,
              fun idx hidx => (hoth1 idx hidx).trans (hothG idx hidx)⟩
            rw [hout1]
            by_cases hlg : ℓ'.val = L ∧ g'.val = g
            · simp [hlg, hg0, hhit_eq]
            · have hneHit : ¬ (ℓ'.val = L ∧ g'.val = g ∧ hitBefore n) := by
                rintro ⟨h1, h2, -⟩
                exact hlg ⟨h1, h2⟩
              have hneDep : ¬ (ℓ'.val = L ∧ g'.val = g ∧ I.circuit.gateDepth ⟨g, hg⟩ = 0) := by
                rintro ⟨h1, h2, -⟩
                exact hlg ⟨h1, h2⟩
              simp [hneHit, hneDep]
        · simp only [hg0, ↓reduceIte] at hstep_g0
          exact ⟨rgG, ct, hstep_g0, hBG, hlenG, fun _ _ => rfl, hclG,
            hstep_out hg (fun _ _ => by simp [hg0]) rfl rfl hbiG, hothG⟩)
      hB hlen hE h19 h20
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext ?_ hsum' htbl'
  funext ℓ' g'
  rw [hout' ℓ' g']
  simp only [applyLeaves, LayerBankState.addOut, Function.update_apply, g'.isLt, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hL⟩
  · subst hℓ
    dsimp only [d, s, k, st0]
    simp
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k, st0]
    simp [hℓ, hne]

/-! ### `bumpTblBlock` (`lblBump → lblAfterMid`) -/

/-- Exact specification of `bumpTblBlock` (`lblBump → lblAfterMid`). -/
theorem reaches_bumpTbl {B L : ℕ}
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth)
    (sgn : Bool) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0)
    (hclen : I.flatBitCount ≤ cat.length) :
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblBump, rg, cat⟩ ⟨lblAfterMid, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      I.decodeBanks cat' = bumpTbl I.circuit ⟨L, Nat.lt_succ_of_le hLle⟩ sgn (I.decodeBanks cat) ∧
      (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  have hsB : I.circuit.numGates ≤ B := by
    rw [← hE.setup.r1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let k := I.bitWidth
  let st0 := I.decodeBanks cat
  let BankInv (g0 : ℕ) (st : LayerBankState d s (2 ^ k)) : Prop :=
    st.out = st0.out ∧ st.sum = st0.sum ∧
    (∀ ℓ' : Fin (d + 1), ∀ (g' : Fin s) (y : ZMod (2 ^ k)),
      st.tbl ℓ' g' y = st0.tbl ℓ' g' y +
        if ℓ'.val = L ∧ g'.val < g0 ∧
            ((1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) ∧ y = st0.sum ℓ' g') then
          signedOne sgn
        else 0)
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ⟨hout', hsum', htbl'⟩, hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := lblBump) (lInc := lblBump + 21) (lExit := lblAfterMid)
      (codeAt_sym_bump c 0 (by decide)) (codeAt_sym_bump c 1 (by decide))
      (codeAt_sym_bump c 21 (by decide)) rg cat BankInv
      ⟨rfl, rfl, fun _ _ _ => by simp [st0, d, s, k]⟩
      (fun g hg rgG ct hBG hlenG h22G _ hEG h19G h20G hclG ⟨hbo, hbs, hbt⟩ hothG => by
        have hCG : I.flatBitCount ≤ ct.length := hclG.symm ▸ hclen
        have hgrd := reaches_activeGateGuard c I (base := lblBump) (lSkip := lblBump + 21)
          (codeAt_sym_bump c 2 (by decide)) (codeAt_sym_bump c 3 (by decide))
          (codeAt_sym_bump c 4 (by decide)) hLpos hLle hg rgG ct hBG hlenG hEG h19G h22G
        by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        · simp only [hact, and_self, ↓reduceIte] at hgrd
          -- Read `sum[L, g]` into `r25`, then ripple `tbl[L, g, r25]` by `signedOne sgn`.
          obtain ⟨rg13, hread, hB13, hlen13, h13_lt25, h13_25⟩ :=
            reaches_readCellBlock (codeAt_sym_bump_read c) rfl (slot := 1)
              (Nat.lt_succ_of_le hLle) hg (Nat.succ_lt_succ (Nat.zero_lt_succ _))
              (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
              (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
              (fun _ h => h.1) (fun _ h => h.2) (fun _ _ => rfl)
              rgG ct hBG hlenG hEG.setup.r1 hEG.r11 hEG.r12 ⟨h19G, h22G⟩ hCG
          let sval := st0.sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
          have hsval_eq : rg13.getD 25 0 = sval.val := by
            have : (I.decodeBanks ct).sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ = sval := by rw [hbs]
            exact h13_25.trans (congrArg ZMod.val this)
          have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
          have hsval_slot : 2 + sval.val < 2 ^ k + 2 := by
            have : sval.val < 2 ^ k := ZMod.val_lt sval
            omega
          obtain ⟨hs13, hB14, hlen14, h14_ne, h14_29⟩ := Reaches.assign_bound (w := I.encode)
            (cat := ct) (v := 0) hB13 hlen13 (codeAt_sym_bump c 13 (by decide)) rfl (Nat.zero_le _)
          have h14_lt29 : ∀ i < 29, (rg13.set 29 0).getD i 0 = rg13.getD i 0 :=
            fun i hi => h14_ne i (by omega)
          obtain ⟨rg1, ct1, hrip, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
            reaches_symRippleBlock (codeAt_sym_bump_ripple c) rfl (slot := 2 + sval.val)
              (Nat.lt_succ_of_le hLle) hg hsval_slot sgn
              (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g ∧ a.getD 25 0 = sval.val)
              (fun _ _ heq ⟨h1, h2, h3⟩ =>
                ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2,
                 (heq 25 (by omega)).trans h3⟩)
              (fun _ ⟨h1, _, _⟩ => h1) (fun _ ⟨_, h2, _⟩ => h2)
              (fun _ ⟨_, _, h3⟩ => by simp only [eval_add, eval_const, eval_reg, h3])
              k 0 (rg13.set 29 0) ct (Nat.zero_add k) hB14 hlen14
              ((h14_lt29 1 (by omega)).trans ((h13_lt25 1 (by omega)).trans hEG.setup.r1))
              ((h14_lt29 11 (by omega)).trans ((h13_lt25 11 (by omega)).trans hEG.r11))
              ((h14_lt29 12 (by omega)).trans ((h13_lt25 12 (by omega)).trans hEG.r12))
              ((h14_lt29 20 (by omega)).trans ((h13_lt25 20 (by omega)).trans h20G))
              (h14_29 (by simp))
              ⟨(h14_lt29 19 (by omega)).trans ((h13_lt25 19 (by omega)).trans h19G),
               (h14_lt29 22 (by omega)).trans ((h13_lt25 22 (by omega)).trans h22G),
               (h14_lt29 25 (by omega)).trans hsval_eq⟩ hCG
          have hof1 : ofBits (cellBits s k ct1 L g (2 + sval.val)) =
              ofBits (cellBits s k ct L g (2 + sval.val)) + signedOne sgn := by
            dsimp only [s, k] at hcell1 ⊢
            rw [hcell1]
            cases sgn
            · simp [ofBits_rippleSubBit, signedOne_false, sub_eq_add_neg]
            · simp [ofBits_rippleAddBit, signedOne_true]
          have hupd := decodeBanks_update_cell (d := d) (Nat.lt_succ_of_le hLle) hg hsval_slot
            hof1 hoth1
          refine ⟨rg1, ct1, ((hgrd.trans hread).trans hs13).trans hrip, hB1, hlen1,
            fun i hi => (hreg1 i (by omega)).trans ((h14_lt29 i (by omega)).trans
              (h13_lt25 i (by omega))), hcl1.trans hclG,
            ⟨(by funext ℓ' g'; rw [hupd.out_eq, hbo]; simp),
             (by funext ℓ' g'; rw [hupd.sum_eq, hbs]; simp [show 2 + sval.val ≠ 1 by omega]),
             fun ℓ' g' y => ?_⟩, fun idx hidx => (hupd.tail_eq idx hidx).trans (hothG idx hidx)⟩
          rw [hupd.tbl_eq, hbt, add_assoc]
          congr 1
          by_cases hlg : ℓ'.val = L ∧ g'.val = g
          · rcases hlg with ⟨hℓe, hge⟩
            have hℓf : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩ := Fin.ext hℓe
            have hgf : g' = ⟨g, hg⟩ := Fin.ext hge
            subst hℓf hgf
            have hyiff : sval.val = y.val ↔ y = sval :=
              ⟨fun h => (ZMod.val_injective _ h).symm, fun h => by rw [h]⟩
            simp [hact, hyiff, sval]
          · have hneSlot : ¬ (ℓ'.val = L ∧ g'.val = g ∧ 2 + sval.val = 2 + y.val) := by
              rintro ⟨h1, h2, -⟩
              exact hlg ⟨h1, h2⟩
            simp only [hneSlot, ↓reduceIte, add_zero]
            exact ite_gateLt_succ_of_ne hlg _ _
        · simp only [hact, ↓reduceIte] at hgrd
          refine ⟨rgG, ct, hgrd, hBG, hlenG, fun _ _ => rfl, hclG, ⟨hbo, hbs, fun ℓ' g' y => ?_⟩,
            hothG⟩
          rw [hbt]
          congr 1
          exact ite_gateLt_succ_of_not_active (Act := fun g' =>
            (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) ∧ y = st0.sum ℓ' g')
            hg (fun h => hact h.1) _ _)
      hB hlen hE h19 h20
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext hout' hsum' ?_
  funext ℓ' g' y
  rw [htbl' ℓ' g' y]
  simp only [bumpTbl, Function.update_apply, g'.isLt, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩
  · subst hℓ
    dsimp only [d, s, k, st0]
    simp only [↓reduceIte, true_and]
    by_cases hact : 1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L
    · simp only [hact, and_self, ↓reduceIte, true_and, Function.update_apply]
      by_cases hy : y = (I.decodeBanks cat).sum ⟨L, Nat.lt_succ_of_le hLle⟩ g'
      · rw [hy]
        simp
      · simp [hy]
    · simp [hact]
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k, st0]
    simp [hℓ, hne]

/-! ### `addChildSumsBlock` (`lblAddCh → lblAddChExit`) -/

/-- Exact specification of `addChildSumsBlock` (`lblAddCh → lblAddChExit`). -/
theorem reaches_addChildSums {B L : ℕ}
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth)
    (sgn : Bool) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0)
    (hclen : I.flatBitCount ≤ cat.length) :
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblAddCh, rg, cat⟩ ⟨lblAddChExit, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      I.decodeBanks cat' = addChildSums I.circuit ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨L - 1, by omega⟩ sgn
        (I.decodeBanks cat) ∧
      (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  have hsB : I.circuit.numGates ≤ B := by
    rw [← hE.setup.r1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  have hmB : I.circuit.maxFanIn ≤ B := by
    rw [← hE.setup.r2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let k := I.bitWidth
  let st0 := I.decodeBanks cat
  let BankInv (g0 : ℕ) (st : LayerBankState d s (2 ^ k)) : Prop :=
    st.out = st0.out ∧ st.tbl = st0.tbl ∧
    (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
      st.sum ℓ' g' = st0.sum ℓ' g' +
        if ℓ'.val = L ∧ g'.val < g0 ∧
            (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) then
          signedOne sgn * ((I.circuit.children g').map (st0.out ⟨L - 1, by omega⟩)).sum
        else 0)
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ⟨hout', htbl', hsum'⟩, hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := lblAddCh) (lInc := lblAddCh + 24)
      (lExit := lblAddChExit)
      (codeAt_sym_addCh c 0 (by decide)) (codeAt_sym_addCh c 1 (by decide))
      (codeAt_sym_addCh c 24 (by decide)) rg cat BankInv
      ⟨rfl, rfl, fun _ _ => by simp [st0, d, s, k]⟩
      (fun g hg rgG ct hBG hlenG h22G _ hEG h19G h20G hclG ⟨hbo, hbt, hbs⟩ hothG => by
        have hCG : I.flatBitCount ≤ ct.length := hclG.symm ▸ hclen
        have hgrd := reaches_activeGateGuard c I (base := lblAddCh) (lSkip := lblAddCh + 24)
          (codeAt_sym_addCh c 2 (by decide)) (codeAt_sym_addCh c 3 (by decide))
          (codeAt_sym_addCh c 4 (by decide)) hLpos hLle hg rgG ct hBG hlenG hEG h19G h22G
        by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        · simp only [hact, and_self, ↓reduceIte] at hgrd
          -- Scan child slots `p = 0 .. m - 1` and target gates `h = 0 .. s - 1`.
          let ch := I.circuit.children ⟨g, hg⟩
          have hch_le : ch.length ≤ m := I.circuit.children_length_le ⟨g, hg⟩ hact.1
          let slotTerm (p : ℕ) : ZMod (2 ^ k) :=
            match ch[p]? with
            | some h => signedOne sgn * st0.out ⟨L - 1, by omega⟩ h
            | none => 0
          let PInv (p : ℕ) (rgP : List ℕ) (ctP : List Bool) : Prop :=
            (∀ i ≤ 22, rgP.getD i 0 = rgG.getD i 0) ∧ ctP.length = ct.length ∧
            (I.decodeBanks ctP).out = st0.out ∧ (I.decodeBanks ctP).tbl = st0.tbl ∧
            (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
              (I.decodeBanks ctP).sum ℓ' g' = (I.decodeBanks ct).sum ℓ' g' +
                if ℓ'.val = L ∧ g'.val = g then ∑ q ∈ Finset.range p, slotTerm q else 0) ∧
            (∀ idx, I.flatBitCount ≤ idx → ctP.getD idx false = ct.getD idx false)
          obtain ⟨rg24, ct1, hloopP, hB24, hlen24, hle22, hcl1, hout1, htbl1, hsum1, hoth1⟩ :=
            Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
              (lInit := lblAddCh + 5) (lHead := lblAddCh + 6) (lBody := lblAddCh + 7)
              (lInc := lblAddCh + 23) (lExit := lblAddCh + 24) (idxReg := 23) (bound := m)
              (boundE := reg 2) (codeAt_sym_addCh c 5 (by decide))
              (codeAt_sym_addCh c 6 (by decide)) (codeAt_sym_addCh c 23 (by decide))
              (by simp) hmB PInv
              (fun _ _ _ _ ⟨h1, h2⟩ => ⟨fun i hi => (getD_set_ne (by omega)).trans (h1 i hi),
                h2⟩)
              (fun _ _ _ _ hI => (hI.1 2 (by omega)).trans hEG.setup.r2)
              (fun p hp rgP ctP hBP hlenP h23P ⟨hleP, hclP, houtP, htblP, hsumP, hothP⟩ => by
                let HInv (h : ℕ) (rgH : List ℕ) (ctH : List Bool) : Prop :=
                  (∀ i ≤ 23, rgH.getD i 0 = rgP.getD i 0) ∧ ctH.length = ctP.length ∧
                  (I.decodeBanks ctH).out = st0.out ∧ (I.decodeBanks ctH).tbl = st0.tbl ∧
                  (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
                    (I.decodeBanks ctH).sum ℓ' g' = (I.decodeBanks ctP).sum ℓ' g' +
                      if ℓ'.val = L ∧ g'.val = g then
                        match ch[p]? with
                        | some v => if v.val < h then signedOne sgn * st0.out ⟨L - 1, by omega⟩ v
                          else 0
                        | none => 0
                      else 0) ∧
                  (∀ idx, I.flatBitCount ≤ idx → ctH.getD idx false = ctP.getD idx false)
                obtain ⟨rg23, ct2, hloopH, hB23, hlen23, hle23, hcl2, hout2, htbl2, hsum2, hoth2⟩ :=
                  Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
                    (lInit := lblAddCh + 7) (lHead := lblAddCh + 8) (lBody := lblAddCh + 9)
                    (lInc := lblAddCh + 22) (lExit := lblAddCh + 23) (idxReg := 24) (bound := s)
                    (boundE := reg 1) (codeAt_sym_addCh c 7 (by decide))
                    (codeAt_sym_addCh c 8 (by decide)) (codeAt_sym_addCh c 22 (by decide))
                    (by simp) hsB HInv
                    (fun _ _ _ _ ⟨h1, h2⟩ =>
                      ⟨fun i hi => (getD_set_ne (by omega)).trans (h1 i hi), h2⟩)
                    (fun _ _ _ _ hI => (hI.1 1 (by omega)).trans ((hleP 1 (by omega)).trans
                      hEG.setup.r1))
                    (fun h hh rgH ctH hBH hlenH h24H ⟨hleH, hclH, houtH, htblH, hsumH, hothH⟩ => by
                      have hlt23 : ∀ i < 23, rgH.getD i 0 = rgG.getD i 0 :=
                        fun i hi => (hleH i (by omega)).trans (hleP i (by omega))
                      have hEH := hEG.of_eq (by omega) hlt23
                      have h22H : rgH.getD 22 0 = g := (hlt23 22 (by omega)).trans h22G
                      have h23H : rgH.getD 23 0 = p := (hleH 23 le_rfl).trans h23P
                      have hs9 := Reaches.inRead (w := I.encode) (cat := ctH) hBH hlenH
                        (codeAt_sym_addCh c 9 (by decide))
                      have hcb := I.getElem?_encode_child hg hp hh
                      rw [hEH.setup.eval_childAddr h22H h23H h24H, hcb] at hs9
                      by_cases hmatch : ch[p]? = some ⟨h, hh⟩
                      · simp only [ch] at hmatch
                        simp only [hmatch, decide_true] at hs9
                        obtain ⟨rg22, ct3, haddRun, hB22, hlen22, hreg22, hcl3, hof3, hoth3⟩ :=
                          reaches_addCellBlock (codeAt_sym_addCh_addCell c) rfl (ss := 0) (ds := 1)
                            (by omega : L - 1 < d + 1) hh (Nat.zero_lt_succ _)
                            (Nat.lt_succ_of_le hLle) hg (Nat.succ_lt_succ (Nat.zero_lt_succ _))
                            (by simp) sgn
                            (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g ∧ a.getD 24 0 = h)
                            (fun _ _ heq ⟨h1, h2, h3⟩ =>
                              ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2,
                               (heq 24 (by omega)).trans h3⟩)
                            (fun _ ⟨h1, _, _⟩ => by simp only [eval_sub, eval_reg, eval_const, h1])
                            (fun _ ⟨_, _, h3⟩ => h3) (fun _ _ => rfl)
                            (fun _ ⟨h1, _, _⟩ => h1) (fun _ ⟨_, h2, _⟩ => h2) (fun _ _ => rfl)
                            rgH ctH hBH hlenH hEH.setup.r1 hEH.r11 hEH.r12
                            ((hlt23 20 (by omega)).trans h20G)
                            ⟨(hlt23 19 (by omega)).trans h19G, h22H, h24H⟩
                            (hclH.symm ▸ hclP.symm ▸ hCG)
                        have hupd := decodeBanks_update_cell (d := d) (Nat.lt_succ_of_le hLle) hg
                          (Nat.succ_lt_succ (Nat.zero_lt_succ _)) hof3 hoth3
                        have hsrc_eq : ofBits (cellBits s k ctH (L - 1) h 0) =
                            st0.out ⟨L - 1, by omega⟩ ⟨h, hh⟩ := by
                          simpa only [decodeBanks_out_eq] using
                            congrFun (congrFun houtH ⟨L - 1, by omega⟩) ⟨h, hh⟩
                        refine ⟨rg22, ct3, hs9.trans haddRun, hB22, hlen22,
                          (hreg22 24 (by omega)).trans h24H,
                          fun i hi => (hreg22 i (by omega)).trans (hleH i hi), hcl3.trans hclH,
                          funext fun ℓ' => funext fun g' => by
                            rw [hupd.out_eq, houtH]
                            simp,
                          funext fun ℓ' => funext fun g' => funext fun y => by
                            rw [hupd.tbl_eq, htblH]
                            simp [show (1 : ℕ) ≠ 2 + y.val by omega],
                          fun ℓ' g' => ?_,
                          fun idx hidx => (hupd.tail_eq idx hidx).trans (hothH idx hidx)⟩
                        rw [hupd.sum_eq, hsumH, hsrc_eq]
                        by_cases hlg : ℓ'.val = L ∧ g'.val = g
                        · simp [hlg, ch, hmatch]
                        · simp [hlg]
                      · simp only [ch] at hmatch
                        simp only [hmatch, decide_false] at hs9
                        refine ⟨rgH, ctH, hs9, hBH, hlenH, h24H, hleH, hclH, houtH, htblH,
                          fun ℓ' g' => ?_, hothH⟩
                        rw [hsumH]
                        congr 1
                        by_cases hlg : ℓ'.val = L ∧ g'.val = g
                        · simp only [hlg, and_self, ↓reduceIte]
                          cases hchp : ch[p]? with
                          | none => rfl
                          | some v =>
                            have hvne : v.val ≠ h := fun heq =>
                              hmatch (by
                                simpa only [ch] using hchp.trans (congrArg some (Fin.ext heq)))
                            exact if_congr (by omega) rfl rfl
                        · simp [hlg])
                    rgP ctP hBP hlenP ⟨fun _ _ => rfl, rfl, houtP, htblP,
                      fun _ _ => by cases ch[p]? <;> simp, fun _ _ => rfl⟩
                refine ⟨rg23, ct2, hloopH, hB23, hlen23, (hle23 23 le_rfl).trans h23P,
                  fun i hi => (hle23 i (by omega)).trans (hleP i hi), hcl2.trans hclP, hout2, htbl2,
                  fun ℓ' g' => ?_, fun idx hidx => (hoth2 idx hidx).trans (hothP idx hidx)⟩
                rw [hsum2, hsumP, add_assoc]
                congr 1
                by_cases hlg : ℓ'.val = L ∧ g'.val = g
                · simp only [hlg, and_self, ↓reduceIte, Finset.sum_range_succ, add_comm]
                  congr 1
                  cases hchp : ch[p]? with
                  | none => simp [slotTerm, hchp]
                  | some v => simp [slotTerm, hchp, show v.val < s from v.isLt]
                · simp [hlg])
              rgG ct hBG hlenG ⟨fun _ _ => rfl, rfl, hbo, hbt, fun _ _ => by simp, fun _ _ => rfl⟩
          -- Relate the slot sum `∑ q < m, slotTerm q` to `(ch.map (st0.out (L - 1))).sum`.
          have hsum_ch : (∑ q ∈ Finset.range m, slotTerm q) =
              signedOne sgn * (ch.map (st0.out ⟨L - 1, by omega⟩)).sum := by
            have h1 : (ch.map (st0.out ⟨L - 1, by omega⟩)).sum =
                ∑ i : Fin ch.length, st0.out ⟨L - 1, by omega⟩ ch[i.val] := by
              rw [Fin.sum_univ_def]
              congr 1
              exact List.ext_getElem (by simp) fun i _ _ => by simp
            rw [h1, Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hch_le]
            have htail0 : ∑ q ∈ Finset.Ico ch.length m, slotTerm q = 0 :=
              Finset.sum_eq_zero fun q hq => by
                simp only [slotTerm, List.getElem?_eq_none (Finset.mem_Ico.mp hq).1]
            rw [htail0, add_zero, ← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun i _ => by simp [slotTerm]
          refine ⟨rg24, ct1, hgrd.trans hloopP, hB24, hlen24, hle22, hcl1.trans hclG,
            ⟨hout1, htbl1, fun ℓ' g' => ?_⟩,
            fun idx hidx => (hoth1 idx hidx).trans (hothG idx hidx)⟩
          rw [hsum1, hbs, add_assoc]
          congr 1
          by_cases hlg : ℓ'.val = L ∧ g'.val = g
          · rcases hlg with ⟨hℓe, hge⟩
            have hgf : g' = ⟨g, hg⟩ := Fin.ext hge
            subst hgf
            simp only [hℓe, Nat.lt_irrefl, hact, and_self, and_false, false_and, ↓reduceIte,
              zero_add, Nat.lt_succ_self]
            exact hsum_ch
          · simp only [hlg, ↓reduceIte, add_zero]
            exact ite_gateLt_succ_of_ne hlg _ _
        · simp only [hact, ↓reduceIte] at hgrd
          refine ⟨rgG, ct, hgrd, hBG, hlenG, fun _ _ => rfl, hclG, ⟨hbo, hbt, fun ℓ' g' => ?_⟩,
            hothG⟩
          rw [hbs]
          congr 1
          exact ite_gateLt_succ_of_not_active (Act := fun g' =>
            1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) hg hact _ _)
      hB hlen hE h19 h20
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext hout' ?_ htbl'
  funext ℓ' g'
  rw [hsum' ℓ' g']
  simp only [addChildSums, Function.update_apply, g'.isLt, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩
  · subst hℓ
    dsimp only [d, s, k, st0]
    simp only [↓reduceIte, true_and]
    split_ifs <;> simp
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k, st0]
    simp [hℓ, hne]

/-! ### `accumLookupBlock` (`lblAccum → lblAfterMid`) -/

/-- Exact specification of `accumLookupBlock` (`lblAccum → lblAfterMid`). -/
theorem reaches_accumLookup {B L : ℕ}
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth)
    (hm1B : I.circuit.maxFanIn + 1 ≤ B) (h2k2B : 2 ^ I.bitWidth + 2 ≤ B)
    (sgn : Bool) (rg : List ℕ) (cat : List Bool)
    (hB : ∀ x ∈ rg, x ≤ B) (hlen : rg.length = 30) (hE : EvalRegs I rg)
    (h19 : rg.getD 19 0 = L) (h20 : rg.getD 20 0 = if sgn then 1 else 0)
    (hclen : I.flatBitCount ≤ cat.length) :
    ∃ rg' cat',
      (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
        ⟨lblAccum, rg, cat⟩ ⟨lblAfterMid, rg', cat'⟩ ∧
      (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
      (∀ i < 22, rg'.getD i 0 = rg.getD i 0) ∧
      cat'.length = cat.length ∧
      I.decodeBanks cat' = accumLookup I.circuit ⟨L, Nat.lt_succ_of_le hLle⟩ sgn
        (I.decodeBanks cat) ∧
      (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false) := by
  have hsB : I.circuit.numGates ≤ B := by
    rw [← hE.setup.r1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hB _ (List.getElem_mem _)
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let k := I.bitWidth
  let st0 := I.decodeBanks cat
  let BankInv (g0 : ℕ) (st : LayerBankState d s (2 ^ k)) : Prop :=
    st.sum = st0.sum ∧ st.tbl = st0.tbl ∧
    (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
      st.out ℓ' g' = st0.out ℓ' g' +
        if ℓ'.val = L ∧ g'.val < g0 ∧
            (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) then
          signedOne sgn * ∑ a ∈ I.circuit.acceptSet g',
            st0.tbl ℓ' g' (st0.sum ℓ' g' - (a : ZMod (2 ^ k)))
        else 0)
  obtain ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ⟨hsum', htbl', hout'⟩, hoth'⟩ :=
    symCvp_gateForLoop c I hsB sgn (lInit := lblAccum) (lInc := lblAccum + 30)
      (lExit := lblAfterMid)
      (codeAt_sym_accum c 0 (by decide)) (codeAt_sym_accum c 1 (by decide))
      (codeAt_sym_accum c 30 (by decide)) rg cat BankInv
      ⟨rfl, rfl, fun _ _ => by simp [st0, d, s, k]⟩
      (fun g hg rgG ct hBG hlenG h22G _ hEG h19G h20G hclG ⟨hbs, hbt, hbo⟩ hothG => by
        have hCG : I.flatBitCount ≤ ct.length := hclG.symm ▸ hclen
        have hgrd := reaches_activeGateGuard c I (base := lblAccum) (lSkip := lblAccum + 30)
          (codeAt_sym_accum c 2 (by decide)) (codeAt_sym_accum c 3 (by decide))
          (codeAt_sym_accum c 4 (by decide)) hLpos hLle hg rgG ct hBG hlenG hEG h19G h22G
        by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        · simp only [hact, and_self, ↓reduceIte] at hgrd
          -- Read `sum[L, g]` into `r25`, then accumulate `tbl[L, g, sum - a]` over `acceptSet g`.
          obtain ⟨rg13, hread, hB13, hlen13, h13_lt25, h13_25⟩ :=
            reaches_readCellBlock (codeAt_sym_accum_read c) rfl (slot := 1)
              (Nat.lt_succ_of_le hLle) hg (Nat.succ_lt_succ (Nat.zero_lt_succ _))
              (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
              (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
              (fun _ h => h.1) (fun _ h => h.2) (fun _ _ => rfl)
              rgG ct hBG hlenG hEG.setup.r1 hEG.r11 hEG.r12 ⟨h19G, h22G⟩ hCG
          let sval := st0.sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
          have hsval_eq : rg13.getD 25 0 = sval.val := by
            have : (I.decodeBanks ct).sum ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ = sval := by rw [hbs]
            exact h13_25.trans (congrArg ZMod.val this)
          have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
          let accTerm (a : ℕ) : ZMod (2 ^ k) :=
            if a ∈ I.circuit.acceptSet ⟨g, hg⟩ then
              signedOne sgn * st0.tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩
                (sval - (a : ZMod (2 ^ k)))
            else 0
          let AInv (a : ℕ) (rgA : List ℕ) (ctA : List Bool) : Prop :=
            (∀ i < 26, rgA.getD i 0 = rg13.getD i 0) ∧ ctA.length = ct.length ∧
            (I.decodeBanks ctA).sum = st0.sum ∧ (I.decodeBanks ctA).tbl = st0.tbl ∧
            (∀ ℓ' : Fin (d + 1), ∀ g' : Fin s,
              (I.decodeBanks ctA).out ℓ' g' = (I.decodeBanks ct).out ℓ' g' +
                if ℓ'.val = L ∧ g'.val = g then ∑ b ∈ Finset.range a, accTerm b else 0) ∧
            (∀ idx, I.flatBitCount ≤ idx → ctA.getD idx false = ct.getD idx false)
          obtain ⟨rg30, ct1, hloopA, hB30, hlen30, hlt26, hcl1, hsum1, htbl1, hout1, hoth1⟩ :=
            Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
              (lInit := lblAccum + 13) (lHead := lblAccum + 14) (lBody := lblAccum + 15)
              (lInc := lblAccum + 29) (lExit := lblAccum + 30) (idxReg := 26) (bound := m + 1)
              (boundE := add (reg 2) (const 1)) (codeAt_sym_accum c 13 (by decide))
              (codeAt_sym_accum c 14 (by decide)) (codeAt_sym_accum c 29 (by decide))
              (by simp) hm1B AInv
              (fun _ _ _ _ ⟨h1, h2⟩ => ⟨fun i hi => (getD_set_ne (by omega)).trans (h1 i hi),
                h2⟩)
              (fun _ _ _ _ hI => by
                simp only [eval_add, eval_reg, eval_const, (hI.1 2 (by omega)).trans
                  ((h13_lt25 2 (by omega)).trans hEG.setup.r2), m])
              (fun a ha rgA ctA hBA hlenA h26A ⟨hltA, hclA, hsumA, htblA, houtA, hothA⟩ => by
                have hlt25 : ∀ i < 25, rgA.getD i 0 = rgG.getD i 0 :=
                  fun i hi => (hltA i (by omega)).trans (h13_lt25 i hi)
                have hEA := hEG.of_eq (by omega) hlt25
                have h22A : rgA.getD 22 0 = g := (hlt25 22 (by omega)).trans h22G
                have h25A : rgA.getD 25 0 = sval.val := (hltA 25 (by omega)).trans hsval_eq
                have hs15 := Reaches.inRead (w := I.encode) (cat := ctA) hBA hlenA
                  (codeAt_sym_accum c 15 (by decide))
                have hab := I.getElem?_encode_accept hg ha
                rw [hEA.setup.eval_acceptAddr h22A h26A, hab] at hs15
                by_cases hmem : a ∈ I.circuit.acceptSet ⟨g, hg⟩
                · simp only [hmem, decide_true] at hs15
                  have ha_lt_2k : a < 2 ^ k := by
                    have hlt : m < 2 ^ k := Nat.lt_pow_succ_log_self (b := 2) (by decide) m
                    omega
                  let diffVal := (sval - (a : ZMod (2 ^ k))).val
                  have hsub_val : (sval.val + 2 ^ k - a) % 2 ^ k = diffVal := by
                    have hcast : (((sval.val + 2 ^ k - a) % 2 ^ k : ℕ) : ZMod (2 ^ k)) =
                        sval - (a : ZMod (2 ^ k)) := by
                      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
                        ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
                    dsimp only [diffVal]
                    rw [← hcast, ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))]
                  have hdiff_lt : diffVal < 2 ^ k := ZMod.val_lt _
                  have hdiff_slot : 2 + diffVal < 2 ^ k + 2 := by omega
                  obtain ⟨hs16, hB17, hlen17, h17_ne, h17_27⟩ :=
                    Reaches.assign_bound (w := I.encode)
                    (cat := ctA) (v := 2 + diffVal) hBA hlenA (codeAt_sym_accum c 16 (by decide))
                    (by
                      simp only [eval_add, eval_const, eval_mod, eval_sub, eval_reg, h25A,
                        hEA.r12, h26A]
                      exact congrArg (2 + ·) hsub_val)
                    (by
                      dsimp only [k, m] at hdiff_lt
                      omega)
                  have h17_lt27 : ∀ i < 27, (rgA.set 27 (2 + diffVal)).getD i 0 = rgA.getD i 0 :=
                    fun i hi => h17_ne i (by omega)
                  obtain ⟨rg29, ct2, haddRun, hB29, hlen29, hreg29, hcl2, hof2, hoth2⟩ :=
                    reaches_addCellBlock (codeAt_sym_accum_addCell c) rfl
                      (ss := 2 + diffVal) (ds := 0)
                      (Nat.lt_succ_of_le hLle) hg hdiff_slot
                      (Nat.lt_succ_of_le hLle) hg (Nat.zero_lt_succ _)
                      (by simp) sgn
                      (fun x => x.getD 19 0 = L ∧ x.getD 22 0 = g ∧ x.getD 27 0 = 2 + diffVal)
                      (fun _ _ heq ⟨h1, h2, h3⟩ =>
                        ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2,
                         (heq 27 (by omega)).trans h3⟩)
                      (fun _ ⟨h1, _, _⟩ => h1) (fun _ ⟨_, h2, _⟩ => h2) (fun _ ⟨_, _, h3⟩ => h3)
                      (fun _ ⟨h1, _, _⟩ => h1) (fun _ ⟨_, h2, _⟩ => h2) (fun _ _ => rfl)
                      (rgA.set 27 (2 + diffVal)) ctA hB17 hlen17
                      ((h17_lt27 1 (by omega)).trans hEA.setup.r1)
                      ((h17_lt27 11 (by omega)).trans hEA.r11)
                      ((h17_lt27 12 (by omega)).trans hEA.r12)
                      ((h17_lt27 20 (by omega)).trans ((hlt25 20 (by omega)).trans h20G))
                      ⟨(h17_lt27 19 (by omega)).trans ((hlt25 19 (by omega)).trans h19G),
                       (h17_lt27 22 (by omega)).trans h22A, h17_27 (by simp)⟩
                      (hclA.symm ▸ hCG)
                  have hupd := decodeBanks_update_cell (d := d) (Nat.lt_succ_of_le hLle) hg
                    (Nat.zero_lt_succ _) hof2 hoth2
                  have hsrc_eq : ofBits (cellBits s k ctA L g (2 + diffVal)) =
                      st0.tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ (sval - (a : ZMod (2 ^ k))) := by
                    simpa only [decodeBanks_tbl_eq, diffVal] using
                      congrFun (congrFun (congrFun htblA ⟨L, Nat.lt_succ_of_le hLle⟩) ⟨g, hg⟩)
                        (sval - (a : ZMod (2 ^ k)))
                  refine ⟨rg29, ct2, (hs15.trans hs16).trans haddRun, hB29, hlen29,
                    (hreg29 26 (by omega)).trans ((h17_lt27 26 (by omega)).trans h26A),
                    fun i hi => (hreg29 i (by omega)).trans
                      ((h17_lt27 i (by omega)).trans (hltA i hi)),
                    hcl2.trans hclA,
                    funext fun ℓ' => funext fun g' => by
                      rw [hupd.sum_eq, hsumA]
                      simp,
                    funext fun ℓ' => funext fun g' => funext fun y => by
                      rw [hupd.tbl_eq, htblA]
                      simp [show (0 : ℕ) ≠ 2 + y.val by omega],
                    fun ℓ' g' => ?_,
                    fun idx hidx => (hupd.tail_eq idx hidx).trans (hothA idx hidx)⟩
                  rw [hupd.out_eq, houtA, hsrc_eq, add_assoc]
                  congr 1
                  by_cases hlg : ℓ'.val = L ∧ g'.val = g
                  · rw [Finset.sum_range_succ]
                    simp [hlg, accTerm, hmem]
                  · simp [hlg]
                · simp only [hmem, decide_false] at hs15
                  refine ⟨rgA, ctA, hs15, hBA, hlenA, h26A, hltA, hclA, hsumA, htblA,
                    fun ℓ' g' => ?_, hothA⟩
                  rw [houtA]
                  congr 1
                  by_cases hlg : ℓ'.val = L ∧ g'.val = g
                  · rw [Finset.sum_range_succ]
                    simp [hlg, accTerm, hmem]
                  · simp [hlg])
              rg13 ct hB13 hlen13
              ⟨fun _ _ => rfl, rfl, hbs, hbt, fun _ _ => by simp, fun _ _ => rfl⟩
          have hsum_acc : (∑ b ∈ Finset.range (m + 1), accTerm b) =
              signedOne sgn * ∑ a ∈ I.circuit.acceptSet ⟨g, hg⟩,
                st0.tbl ⟨L, Nat.lt_succ_of_le hLle⟩ ⟨g, hg⟩ (sval - (a : ZMod (2 ^ k))) := by
            simp only [accTerm, ← Finset.sum_filter, Finset.mul_sum]
            have hsub : (Finset.range (m + 1)).filter (· ∈ I.circuit.acceptSet ⟨g, hg⟩) =
                I.circuit.acceptSet ⟨g, hg⟩ := by
              ext a
              simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
              intro ha
              have hle := (I.circuit.acceptSet_le ⟨g, hg⟩ hact.1 a ha).trans
                (I.circuit.children_length_le ⟨g, hg⟩ hact.1)
              omega
            rw [hsub]
          refine ⟨rg30, ct1, (hgrd.trans hread).trans hloopA, hB30, hlen30,
            fun i hi => (hlt26 i (by omega)).trans (h13_lt25 i (by omega)), hcl1.trans hclG,
            ⟨hsum1, htbl1, fun ℓ' g' => ?_⟩,
            fun idx hidx => (hoth1 idx hidx).trans (hothG idx hidx)⟩
          rw [hout1, hbo, add_assoc]
          congr 1
          by_cases hlg : ℓ'.val = L ∧ g'.val = g
          · rcases hlg with ⟨hℓe, hge⟩
            have hℓf : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩ := Fin.ext hℓe
            have hgf : g' = ⟨g, hg⟩ := Fin.ext hge
            subst hℓf hgf
            simp only [Nat.lt_irrefl, hact, and_self, and_false, false_and, ↓reduceIte,
              zero_add, Nat.lt_succ_self]
            exact hsum_acc
          · simp only [hlg, ↓reduceIte, add_zero]
            exact ite_gateLt_succ_of_ne hlg _ _
        · simp only [hact, ↓reduceIte] at hgrd
          refine ⟨rgG, ct, hgrd, hBG, hlenG, fun _ _ => rfl, hclG, ⟨hbs, hbt, fun ℓ' g' => ?_⟩,
            hothG⟩
          rw [hbo]
          congr 1
          exact ite_gateLt_succ_of_not_active (Act := fun g' =>
            1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) hg hact _ _)
      hB hlen hE h19 h20
  refine ⟨rg', cat', hrun, hB', hlen', hreg', hcl', ?_, hoth'⟩
  refine LayerBankState.ext ?_ hsum' htbl'
  funext ℓ' g'
  rw [hout' ℓ' g']
  simp only [accumLookup, LayerBankState.addOut, Function.update_apply, g'.isLt, true_and]
  by_cases hℓ : ℓ' = ⟨L, Nat.lt_succ_of_le hLle⟩
  · subst hℓ
    dsimp only [d, s, k, st0]
    simp
  · have hne : ℓ'.val ≠ L := fun h => hℓ (Fin.ext h)
    dsimp only [d, s, k, st0]
    simp [hℓ, hne]

end LayerOps

end Cslib.Complexity.SymCircuitValue
