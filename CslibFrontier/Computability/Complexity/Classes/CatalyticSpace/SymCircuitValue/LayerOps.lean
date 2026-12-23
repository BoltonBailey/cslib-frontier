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

All four operations share the framed catalytic contract `CatRun`, the generic single-bank prefix
combinator `layerPrefix`, the additive cell-update action `bankAdd`, the unified loop combinators
`catForLoop`, `bankSumLoop`, and `symCvp_activeGateLoop`, and `CatRun`-returning cell wrappers
(`runReadSum`, `runRippleCell`, `runAddCell`).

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

Each theorem expresses its catalytic-bank state through `I.bitWidth`, `I.decodeBanks`, and
`I.flatBitCount`. Loop invariants are pure `LayerBankState` equalities (`· = F i`) over
`layerPrefix` and `bankAdd`, eliminating per-bank boilerplate across all four operations.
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

/-! ### Evaluation register invariants, bank updates, and `CatRun` combinators -/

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

/-- Prefix-updated bank layer: adds `Δ g'` to every gate `g' < g0` on layer `L`. -/
private abbrev layerPrefix {α : Type*} [AddCommMonoid α] {d s : ℕ}
    (f₀ : Fin (d + 1) → Fin s → α) (L : Fin (d + 1)) (Δ : Fin s → α) (g0 : ℕ) :
    Fin (d + 1) → Fin s → α :=
  fun ℓ' g' => f₀ ℓ' g' + if ℓ' = L ∧ g'.val < g0 then Δ g' else 0

private theorem layerPrefix_zero {α : Type*} [AddCommMonoid α] {d s : ℕ}
    (f₀ : Fin (d + 1) → Fin s → α) (L : Fin (d + 1)) (Δ : Fin s → α) :
    layerPrefix f₀ L Δ 0 = f₀ := by
  funext ℓ' g'
  simp [layerPrefix]

private theorem layerPrefix_full {α : Type*} [AddCommMonoid α] {d s : ℕ}
    (f₀ : Fin (d + 1) → Fin s → α) (L : Fin (d + 1)) (Δ : Fin s → α) :
    layerPrefix f₀ L Δ s = Function.update f₀ L (fun g' => f₀ L g' + Δ g') := by
  funext ℓ' g'
  by_cases hℓ : ℓ' = L
  · subst hℓ
    simp [layerPrefix, g'.isLt]
  · simp [layerPrefix, hℓ]

private theorem layerPrefix_succ {α : Type*} [AddCommMonoid α] {d s g : ℕ} (hg : g < s)
    (f₀ : Fin (d + 1) → Fin s → α) (L : Fin (d + 1)) (Δ : Fin s → α) :
    (fun ℓ' g' => layerPrefix f₀ L Δ g ℓ' g' + if ℓ' = L ∧ g' = ⟨g, hg⟩ then Δ ⟨g, hg⟩ else 0) =
      layerPrefix f₀ L Δ (g + 1) := by
  funext ℓ' g'
  simp only [layerPrefix, add_assoc]
  congr 1
  by_cases hlg : ℓ' = L ∧ g' = ⟨g, hg⟩
  · rcases hlg with ⟨rfl, rfl⟩
    simp
  · simp only [hlg, ↓reduceIte, add_zero]
    refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩ rfl rfl
    have : g'.val ≠ g := fun he => hlg ⟨h1, Fin.ext he⟩
    omega

private theorem layerPrefix_succ_zero {α : Type*} [AddCommMonoid α] {d s g : ℕ} (hg : g < s)
    (f₀ : Fin (d + 1) → Fin s → α) (L : Fin (d + 1)) (Δ : Fin s → α) (h0 : Δ ⟨g, hg⟩ = 0) :
    layerPrefix f₀ L Δ (g + 1) = layerPrefix f₀ L Δ g := by
  rw [← layerPrefix_succ hg, h0]
  funext ℓ' g'
  simp

/-- Pointwise single-cell update on `LayerBankState` corresponding to `BankCellUpdate`. -/
private def bankAdd {d s k : ℕ} (st : LayerBankState d s (2 ^ k))
    (L : Fin (d + 1)) (g : Fin s) (slot : ℕ) (δ : ZMod (2 ^ k)) :
    LayerBankState d s (2 ^ k) where
  out ℓ' g' := st.out ℓ' g' + if ℓ' = L ∧ g' = g ∧ slot = 0 then δ else 0
  sum ℓ' g' := st.sum ℓ' g' + if ℓ' = L ∧ g' = g ∧ slot = 1 then δ else 0
  tbl ℓ' g' y := st.tbl ℓ' g' y + if ℓ' = L ∧ g' = g ∧ slot = 2 + y.val then δ else 0

private theorem bankAdd_zero {d s k : ℕ} (st : LayerBankState d s (2 ^ k))
    (L : Fin (d + 1)) (g : Fin s) (δ : ZMod (2 ^ k)) :
    bankAdd st L g 0 δ =
      { st with out := fun ℓ' g' => st.out ℓ' g' + if ℓ' = L ∧ g' = g then δ else 0 } :=
  LayerBankState.ext (by funext _ _; simp [bankAdd]) (by funext _ _; simp [bankAdd])
    (by funext _ _ y; simp [bankAdd, show 0 ≠ 2 + y.val by omega])

private theorem bankAdd_one {d s k : ℕ} (st : LayerBankState d s (2 ^ k))
    (L : Fin (d + 1)) (g : Fin s) (δ : ZMod (2 ^ k)) :
    bankAdd st L g 1 δ =
      { st with sum := fun ℓ' g' => st.sum ℓ' g' + if ℓ' = L ∧ g' = g then δ else 0 } :=
  LayerBankState.ext (by funext _ _; simp [bankAdd]) (by funext _ _; simp [bankAdd])
    (by funext _ _ y; simp [bankAdd, show 1 ≠ 2 + y.val by omega])

private theorem bankAdd_tbl {d s k : ℕ} [NeZero (2 ^ k)] (st : LayerBankState d s (2 ^ k))
    (L : Fin (d + 1)) (g : Fin s) (y : ZMod (2 ^ k)) (δ : ZMod (2 ^ k)) :
    bankAdd st L g (2 + y.val) δ =
      { st with tbl := fun ℓ' g' y' =>
          st.tbl ℓ' g' y' + if ℓ' = L ∧ g' = g ∧ y' = y then δ else 0 } := by
  refine LayerBankState.ext (by funext _ _; simp [bankAdd])
    (by funext _ _; simp [bankAdd, show 2 + y.val ≠ 1 by omega]) ?_
  funext ℓ' g' y'
  simp [bankAdd, (ZMod.val_injective (2 ^ k)).eq_iff, eq_comm]

private theorem bankAdd_zero_delta {d s k : ℕ} (st : LayerBankState d s (2 ^ k))
    (L : Fin (d + 1)) (g : Fin s) (slot : ℕ) : bankAdd st L g slot 0 = st :=
  LayerBankState.ext (by funext _ _; simp [bankAdd]) (by funext _ _; simp [bankAdd])
    (by funext _ _ _; simp [bankAdd])

private theorem bankAdd_add {d s k : ℕ} (st : LayerBankState d s (2 ^ k))
    (L : Fin (d + 1)) (g : Fin s) (slot : ℕ) (δ₁ δ₂ : ZMod (2 ^ k)) :
    bankAdd (bankAdd st L g slot δ₁) L g slot δ₂ = bankAdd st L g slot (δ₁ + δ₂) :=
  LayerBankState.ext
    (funext fun _ => funext fun _ => by dsimp only [bankAdd]; split_ifs <;> simp [add_assoc])
    (funext fun _ => funext fun _ => by dsimp only [bankAdd]; split_ifs <;> simp [add_assoc])
    (funext fun _ => funext fun _ => funext fun _ => by
      dsimp only [bankAdd]; split_ifs <;> simp [add_assoc])

private theorem bankAdd_zero_layerPrefix {d s k g : ℕ} (hg : g < s)
    (st0 : LayerBankState d s (2 ^ k)) (L : Fin (d + 1)) (Δ : Fin s → ZMod (2 ^ k)) :
    bankAdd { st0 with out := layerPrefix st0.out L Δ g } L ⟨g, hg⟩ 0 (Δ ⟨g, hg⟩) =
      { st0 with out := layerPrefix st0.out L Δ (g + 1) } := by
  rw [bankAdd_zero]
  exact LayerBankState.ext (layerPrefix_succ hg st0.out L Δ) rfl rfl

private theorem bankAdd_one_layerPrefix {d s k g : ℕ} (hg : g < s)
    (st0 : LayerBankState d s (2 ^ k)) (L : Fin (d + 1)) (Δ : Fin s → ZMod (2 ^ k)) :
    bankAdd { st0 with sum := layerPrefix st0.sum L Δ g } L ⟨g, hg⟩ 1 (Δ ⟨g, hg⟩) =
      { st0 with sum := layerPrefix st0.sum L Δ (g + 1) } := by
  rw [bankAdd_one]
  exact LayerBankState.ext rfl (layerPrefix_succ hg st0.sum L Δ) rfl

private theorem bankAdd_tbl_layerPrefix {d s k g : ℕ} [NeZero (2 ^ k)] (hg : g < s)
    (st0 : LayerBankState d s (2 ^ k)) (L : Fin (d + 1))
    (Δ : Fin s → ZMod (2 ^ k) → ZMod (2 ^ k)) (y δ : ZMod (2 ^ k))
    (hΔ : Δ ⟨g, hg⟩ = fun y' => if y' = y then δ else 0) :
    bankAdd { st0 with tbl := layerPrefix st0.tbl L Δ g } L ⟨g, hg⟩ (2 + y.val) δ =
      { st0 with tbl := layerPrefix st0.tbl L Δ (g + 1) } := by
  rw [bankAdd_tbl]
  refine LayerBankState.ext rfl rfl ?_
  rw [← layerPrefix_succ hg]
  funext ℓ' g' y'
  simp only [Pi.add_apply, hΔ]
  congr 1
  by_cases hlg : ℓ' = L ∧ g' = ⟨g, hg⟩
  · simp [hlg]
  · have hne : ¬ (ℓ' = L ∧ g' = ⟨g, hg⟩ ∧ y' = y) := fun ⟨h1, h2, _⟩ => hlg ⟨h1, h2⟩
    simp [hlg, hne]

private theorem BankCellUpdate.decodeBanks_eq {d s k : ℕ} {L : Fin (d + 1)} {g : Fin s}
    {slot : ℕ} {ct ct' : List Bool} {δ : ZMod (2 ^ k)}
    (h : BankCellUpdate d s k L.val g.val slot ct ct' δ) :
    decodeBanks d s k ct' = bankAdd (decodeBanks d s k ct) L g slot δ :=
  LayerBankState.ext
    (funext fun ℓ' => funext fun g' => by simpa [bankAdd, Fin.ext_iff] using h.out_eq ℓ' g')
    (funext fun ℓ' => funext fun g' => by simpa [bankAdd, Fin.ext_iff] using h.sum_eq ℓ' g')
    (funext fun ℓ' => funext fun g' => funext fun y => by
      simpa [bankAdd, Fin.ext_iff] using h.tbl_eq ℓ' g' y)

section LayerOps

attribute [-simp] List.getD_eq_getElem?_getD

/-- Per-configuration layer-operation invariant bundling register bounds, `EvalRegs`, fixed layer
register `r19 = L`, fixed direction sign `r20 = if sgn then 1 else 0`, and catalytic tape length. -/
private structure CatState (I : SymCircuitValueInstance) (B L : ℕ) (sgn : Bool)
    (rg : List ℕ) (ct : List Bool) : Prop where
  regs_le : ∀ x ∈ rg, x ≤ B
  regs_len : rg.length = 30
  evalRegs : EvalRegs I rg
  r19 : rg.getD 19 0 = L
  r20 : rg.getD 20 0 = if sgn then 1 else 0
  cat_len : I.flatBitCount ≤ ct.length

private theorem CatState.of_step {I : SymCircuitValueInstance} {B L k : ℕ} {sgn : Bool}
    {rg rg' : List ℕ} {ct ct' : List Bool} (h : CatState I B L sgn rg ct) (hk : 21 ≤ k)
    (hB' : ∀ x ∈ rg', x ≤ B) (hlen' : rg'.length = 30)
    (hlt : ∀ i < k, rg'.getD i 0 = rg.getD i 0) (hcl : ct'.length = ct.length) :
    CatState I B L sgn rg' ct' :=
  ⟨hB', hlen', h.evalRegs.of_eq (by omega) hlt, (hlt 19 (by omega)).trans h.r19,
   (hlt 20 (by omega)).trans h.r20, hcl.symm ▸ h.cat_len⟩

variable (c : ℕ) (I : SymCircuitValueInstance)

/-- Framed catalytic execution contract preserving registers `< k`, catalytic tape length, and all
bits at indices `≥ I.flatBitCount`. -/
private abbrev CatRun (B l₀ l₁ : ℕ) (rg : List ℕ) (cat : List Bool) (k : ℕ)
    (Post : LayerBankState I.circuit.maxDepth I.circuit.numGates (2 ^ I.bitWidth) → Prop) : Prop :=
  ∃ rg' cat',
    (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨l₀, rg, cat⟩ ⟨l₁, rg', cat'⟩ ∧
    (∀ x ∈ rg', x ≤ B) ∧ rg'.length = 30 ∧
    (∀ i < k, rg'.getD i 0 = rg.getD i 0) ∧
    cat'.length = cat.length ∧
    Post (I.decodeBanks cat') ∧
    (∀ idx, I.flatBitCount ≤ idx → cat'.getD idx false = cat.getD idx false)

private theorem CatRun.prepend {B l₀ l₁ l₂ k : ℕ} {rg : List ℕ} {cat : List Bool} {Post}
    (hpre : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨l₀, rg, cat⟩ ⟨l₁, rg, cat⟩)
    (h : CatRun c I B l₁ l₂ rg cat k Post) : CatRun c I B l₀ l₂ rg cat k Post := by
  obtain ⟨rg', ct', hr, hrest⟩ := h
  exact ⟨rg', ct', hpre.trans hr, hrest⟩

private theorem CatRun.of_noop {B L l₀ l₁ k : ℕ} {sgn : Bool} {rg : List ℕ} {cat : List Bool} {Post}
    (hr : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨l₀, rg, cat⟩ ⟨l₁, rg, cat⟩)
    (hS : CatState I B L sgn rg cat) (hP : Post (I.decodeBanks cat)) :
    CatRun c I B l₀ l₁ rg cat k Post :=
  ⟨rg, cat, hr, hS.regs_le, hS.regs_len, fun _ _ => rfl, rfl, hP, fun _ _ => rfl⟩

private theorem CatRun.weaken {B l₀ l₁ k k' : ℕ} {rg : List ℕ} {cat : List Bool}
    {P Q : LayerBankState I.circuit.maxDepth I.circuit.numGates (2 ^ I.bitWidth) → Prop}
    (hk : k' ≤ k) (h : CatRun c I B l₀ l₁ rg cat k P) (hPQ : ∀ st, P st → Q st) :
    CatRun c I B l₀ l₁ rg cat k' Q := by
  obtain ⟨rg', ct', hr, hB', hlen', hlt', hcl', hP', hoth'⟩ := h
  exact ⟨rg', ct', hr, hB', hlen', fun i hi => hlt' i (lt_of_lt_of_le hi hk),
    hcl', hPQ _ hP', hoth'⟩

private theorem catForLoop {B L lInit lHead lBody lInc lExit idxReg bound k : ℕ} {sgn : Bool}
    {boundE : Expr}
    (hInit : (symCvpProgram c).instr lInit = .assign idxReg (const 0) lHead)
    (hHead : (symCvpProgram c).instr lHead = .lt (reg idxReg) boundE lBody lExit)
    (hInc : (symCvpProgram c).instr lInc = .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hk21 : 21 ≤ k) (hk : k ≤ idxReg) (hidx : idxReg < 30) (hbndB : bound ≤ B)
    (F : ℕ → LayerBankState I.circuit.maxDepth I.circuit.numGates (2 ^ I.bitWidth))
    {rg : List ℕ} {cat : List Bool} (hS : CatState I B L sgn rg cat)
    (hBank0 : I.decodeBanks cat = F 0)
    (hBndEval : ∀ rg', (∀ i < k, rg'.getD i 0 = rg.getD i 0) → boundE.eval rg' = bound)
    (hbody : ∀ i < bound, ∀ rgI ctI, CatState I B L sgn rgI ctI → rgI.getD idxReg 0 = i →
      (∀ j < k, rgI.getD j 0 = rg.getD j 0) → I.decodeBanks ctI = F i →
      CatRun c I B lBody lInc rgI ctI (idxReg + 1) (· = F (i + 1))) :
    CatRun c I B lInit lExit rg cat k (· = F bound) := by
  let Inv (i : ℕ) (rgI : List ℕ) (ctI : List Bool) : Prop :=
    (∀ j < k, rgI.getD j 0 = rg.getD j 0) ∧ ctI.length = cat.length ∧
      I.decodeBanks ctI = F i ∧
      (∀ idx, I.flatBitCount ≤ idx → ctI.getD idx false = cat.getD idx false)
  exact Reaches.forLoop_init (P := symCvpProgram c) (w := I.encode) (B := B)
    (lInit := lInit) (lHead := lHead) (lBody := lBody) (lInc := lInc) (lExit := lExit)
    (idxReg := idxReg) (bound := bound) (boundE := boundE) hInit hHead hInc (by simpa using hidx)
    hbndB Inv
    (fun _ _ _ _ ⟨hlt, hrest⟩ => ⟨fun j hj => (getD_set_ne (by omega)).trans (hlt j hj), hrest⟩)
    (fun _ _ _ _ hI => hBndEval _ hI.1)
    (fun i hi rgI ctI hBI hlenI hidxI ⟨hltI, hclI, hbiI, hothI⟩ => by
      obtain ⟨rg1, ct1, hr1, hB1, hlen1, hlt1, hcl1, hbi1, hoth1⟩ :=
        hbody i hi rgI ctI (hS.of_step hk21 hBI hlenI hltI hclI) hidxI hltI hbiI
      exact ⟨rg1, ct1, hr1, hB1, hlen1, (hlt1 idxReg (Nat.lt_succ_self _)).trans hidxI,
        fun j hj => (hlt1 j (by omega)).trans (hltI j hj), hcl1.trans hclI, hbi1,
        fun idx hidx => (hoth1 idx hidx).trans (hothI idx hidx)⟩)
    rg cat hS.regs_le hS.regs_len ⟨fun _ _ => rfl, rfl, hBank0, fun _ _ => rfl⟩

/-- Single-cell additive accumulation loop over `Finset.range bound`, updating `(L, g, slot)` by
`term i` at each iteration via `bankAdd`. -/
private theorem bankSumLoop {B L lInit lHead lBody lInc lExit idxReg bound k slot : ℕ}
    {sgn : Bool} {boundE : Expr} (Lf : Fin (I.circuit.maxDepth + 1)) (g : Fin I.circuit.numGates)
    (term : ℕ → ZMod (2 ^ I.bitWidth))
    (hInit : (symCvpProgram c).instr lInit = .assign idxReg (const 0) lHead)
    (hHead : (symCvpProgram c).instr lHead = .lt (reg idxReg) boundE lBody lExit)
    (hInc : (symCvpProgram c).instr lInc = .assign idxReg (add (reg idxReg) (const 1)) lHead)
    (hk21 : 21 ≤ k) (hk : k ≤ idxReg) (hidx : idxReg < 30) (hbndB : bound ≤ B)
    {rg : List ℕ} {cat : List Bool} (hS : CatState I B L sgn rg cat)
    (hBndEval : ∀ rg', (∀ i < k, rg'.getD i 0 = rg.getD i 0) → boundE.eval rg' = bound)
    (hbody : ∀ i < bound, ∀ rgI ctI, CatState I B L sgn rgI ctI → rgI.getD idxReg 0 = i →
      (∀ j < k, rgI.getD j 0 = rg.getD j 0) →
      I.decodeBanks ctI = bankAdd (I.decodeBanks cat) Lf g slot (∑ j ∈ Finset.range i, term j) →
      CatRun c I B lBody lInc rgI ctI (idxReg + 1)
        (· = bankAdd (I.decodeBanks ctI) Lf g slot (term i))) :
    CatRun c I B lInit lExit rg cat k
      (· = bankAdd (I.decodeBanks cat) Lf g slot (∑ j ∈ Finset.range bound, term j)) :=
  catForLoop c I hInit hHead hInc hk21 hk hidx hbndB
    (fun i => bankAdd (I.decodeBanks cat) Lf g slot (∑ j ∈ Finset.range i, term j))
    hS (by simp only [Finset.sum_range_zero, bankAdd_zero_delta]) hBndEval
    fun i hi rgI ctI hSI hidxI hltI hbiI =>
      CatRun.weaken c I le_rfl (hbody i hi rgI ctI hSI hidxI hltI hbiI) fun st hst => by
        rw [hst, hbiI, bankAdd_add, Finset.sum_range_succ]

/-- Active internal-gate guard (`2..4`) shared by `bumpTbl`, `addChildSums`, and `accumLookup`:
jumps to `base + 5` iff `1 ≤ gateDepth g ∧ gateDepth g ≤ L`, else jumps to `lSkip`. -/
private theorem reaches_activeGateGuard {B base lSkip L g : ℕ} {sgn : Bool}
    (hcode0 : (symCvpProgram c).instr (base + 2) =
      .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) lSkip lSkip)
    (hcode1 : (symCvpProgram c).instr (base + 3) = .lt (reg 19) (reg 0) (base + 4) (base + 5))
    (hcode2 : (symCvpProgram c).instr (base + 4) =
      .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19)) lSkip (base + 5) lSkip)
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth) (hg : g < I.circuit.numGates)
    {rg : List ℕ} {cat : List Bool} (hS : CatState I B L sgn rg cat) (h22 : rg.getD 22 0 = g) :
    (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
      ⟨base + 2, rg, cat⟩
      ⟨if 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
        then base + 5 else lSkip, rg, cat⟩ := by
  have hs2 := Reaches.inRead (w := I.encode) (cat := cat) hS.regs_le hS.regs_len hcode0
  have hd0 := I.getElem?_encode_depth hg (show 0 < I.circuit.maxDepth by omega)
  simp only [Nat.add_zero] at hd0
  rw [hS.evalRegs.setup.eval_depthBase h22, hd0] at hs2
  by_cases hg1 : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩
  · simp only [show decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = true by
      simp only [decide_eq_true_eq]; omega] at hs2
    have hs3 := Reaches.lt (w := I.encode) (cat := cat) hS.regs_le hS.regs_len hcode1
    simp only [eval_reg, hS.r19, hS.evalRegs.setup.r0] at hs3
    by_cases hLd : L < I.circuit.maxDepth
    · simp only [hLd, ↓reduceIte] at hs3
      have hs4 := Reaches.inRead (w := I.encode) (cat := cat) hS.regs_le hS.regs_len hcode2
      rw [hS.evalRegs.setup.eval_depthAddr h22 hS.r19, I.getElem?_encode_depth hg hLd] at hs4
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

/-- Active-gate outer loop shared by `bumpTbl`, `addChildSums`, and `accumLookup`: reads the shared
5-instruction loop header directly from `CodeAt`, skips inactive gates via
`reaches_activeGateGuard`, and runs `hactBody` on active internal gates. -/
private theorem symCvp_activeGateLoop {B L base lInc lExit : ℕ} {blk : List CatInstr} (sgn : Bool)
    (hblk : (symCvpProgram c).CodeAt base blk)
    (h5 : blk.take 5 =
      [.assign 22 (const 0) (base + 1),
       .lt (reg 22) (reg 1) (base + 2) lExit,
       .inRead (add (reg 5) (mul (reg 22) (reg 0))) (base + 3) lInc lInc,
       .lt (reg 19) (reg 0) (base + 4) (base + 5),
       .inRead (add (add (reg 5) (mul (reg 22) (reg 0))) (reg 19)) lInc (base + 5) lInc])
    (hInc : (symCvpProgram c).instr lInc = .assign 22 (add (reg 22) (const 1)) (base + 1))
    (hLpos : 1 ≤ L) (hLle : L ≤ I.circuit.maxDepth) {rg : List ℕ} {cat : List Bool}
    (hS : CatState I B L sgn rg cat)
    (F : ℕ → LayerBankState I.circuit.maxDepth I.circuit.numGates (2 ^ I.bitWidth))
    (hBank0 : I.decodeBanks cat = F 0)
    (hskip : ∀ g (hg : g < I.circuit.numGates),
      ¬ (1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L) → F (g + 1) = F g)
    (hactBody : ∀ g (hg : g < I.circuit.numGates),
      1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L →
      ∀ rgG ct, CatState I B L sgn rgG ct → rgG.getD 22 0 = g → I.decodeBanks ct = F g →
      CatRun c I B (base + 5) lInc rgG ct 23 (· = F (g + 1))) :
    CatRun c I B base lExit rg cat 22 (· = F I.circuit.numGates) := by
  have hlen5 : 5 ≤ blk.length := by
    have h := congrArg List.length h5
    simp only [List.length_take, List.length_cons, List.length_nil] at h
    omega
  have hget (j : ℕ) (hj : j < 5) :
      (symCvpProgram c).instr (base + j) = (blk.take 5)[j]'(by rw [h5]; exact hj) := by
    rw [List.getElem_take]
    exact hblk j (by omega)
  have h0 := hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  have h4 := hget 4 (by decide)
  simp only [Nat.add_zero, h5] at h0 h1 h2 h3 h4
  exact catForLoop c I h0 h1 hInc (by decide) le_rfl (by decide)
    (hS.evalRegs.setup.r1 ▸ List.getD_le_of_forall_le hS.regs_le 1) F hS hBank0
    (fun _ hlt => (hlt 1 (by decide)).trans hS.evalRegs.setup.r1)
    fun g hg rgG ct hSG h22G _ hbiG => by
      have hgrd := reaches_activeGateGuard c I h2 h3 h4 hLpos hLle hg hSG h22G
      by_cases hact : 1 ≤ I.circuit.gateDepth ⟨g, hg⟩ ∧ I.circuit.gateDepth ⟨g, hg⟩ ≤ L
      · simp only [hact, and_self, ↓reduceIte] at hgrd
        exact CatRun.prepend c I hgrd (hactBody g hg hact rgG ct hSG h22G hbiG)
      · simp only [hact, ↓reduceIte] at hgrd
        exact CatRun.of_noop c I hgrd hSG (hbiG.trans (hskip g hg hact).symm)

private theorem runReadSum {B l0 lMid lExit L g k : ℕ} {sgn : Bool} {Post}
    (hcode : (symCvpProgram c).CodeAt l0 (readCellBlock l0 lMid (reg 19) (reg 22) (const 1)))
    (hL : L ≤ I.circuit.maxDepth) (hg : g < I.circuit.numGates) (hk : k ≤ 25)
    {rg : List ℕ} {ct : List Bool} (hS : CatState I B L sgn rg ct) (h22 : rg.getD 22 0 = g)
    (hcont : ∀ rg1, CatState I B L sgn rg1 ct → (∀ i < 25, rg1.getD i 0 = rg.getD i 0) →
      rg1.getD 25 0 = ((I.decodeBanks ct).sum ⟨L, Nat.lt_succ_of_le hL⟩ ⟨g, hg⟩).val →
      CatRun c I B lMid lExit rg1 ct 25 Post) :
    CatRun c I B l0 lExit rg ct k Post := by
  obtain ⟨rg1, hread, hB1, hlen1, hlt1, h25⟩ :=
    reaches_readCellBlock hcode rfl (slot := 1) (Nat.lt_succ_of_le hL) hg
      (Nat.succ_lt_succ (Nat.zero_lt_succ _))
      (fun a => a.getD 19 0 = L ∧ a.getD 22 0 = g)
      (fun _ _ heq ⟨h1, h2⟩ => ⟨(heq 19 (by omega)).trans h1, (heq 22 (by omega)).trans h2⟩)
      (fun _ h => h.1) (fun _ h => h.2) (fun _ _ => rfl)
      rg ct hS.regs_le hS.regs_len hS.evalRegs.setup.r1 hS.evalRegs.r11 hS.evalRegs.r12
      ⟨hS.r19, h22⟩ hS.cat_len
  obtain ⟨rg', ct', hrun, hB', hlen', hlt', hcl', hP', hoth'⟩ :=
    hcont rg1 (hS.of_step (by decide) hB1 hlen1 hlt1 rfl) hlt1 h25
  exact ⟨rg', ct', hread.trans hrun, hB', hlen',
    fun i hi => (hlt' i (lt_of_lt_of_le hi hk)).trans (hlt1 i (lt_of_lt_of_le hi hk)),
    hcl', hP', hoth'⟩

private theorem runRippleCell {B lInit lRip lRet L g slot : ℕ} {slotE : Expr}
    (hInit : (symCvpProgram c).instr lInit = .assign 29 (const 0) lRip)
    (hcode : (symCvpProgram c).CodeAt lRip (symRippleBlock lRip lRet (reg 19) (reg 22) slotE))
    (hL : L ≤ I.circuit.maxDepth) (hg : g < I.circuit.numGates) (hslot : slot < 2 ^ I.bitWidth + 2)
    (sgn : Bool) {rg : List ℕ} {ct : List Bool} (hS : CatState I B L sgn rg ct)
    (hEvalS : ∀ rg', (∀ i < 29, rg'.getD i 0 = rg.getD i 0) → slotE.eval rg' = slot)
    (h22 : rg.getD 22 0 = g) :
    CatRun c I B lInit lRet rg ct 29
      (· = bankAdd (I.decodeBanks ct) ⟨L, Nat.lt_succ_of_le hL⟩ ⟨g, hg⟩ slot (signedOne sgn)) := by
  obtain ⟨hs0, hB0, hlen0, h0_ne, h0_29⟩ :=
    Reaches.assign_bound (w := I.encode) (cat := ct) (v := 0) hS.regs_le hS.regs_len hInit rfl
      (Nat.zero_le _)
  have h0_lt29 : ∀ i < 29, (rg.set 29 0).getD i 0 = rg.getD i 0 := fun i hi => h0_ne i (by omega)
  obtain ⟨rg1, ct1, hrun, hB1, hlen1, hreg1, hcl1, hcell1, hoth1⟩ :=
    reaches_symRippleBlock hcode rfl (slot := slot) (Nat.lt_succ_of_le hL) hg hslot sgn
      (fun a => ∀ i < 29, a.getD i 0 = rg.getD i 0)
      (fun _ _ heq h i hi => (heq i hi).trans (h i hi))
      (fun _ h => (h 19 (by decide)).trans hS.r19) (fun _ h => (h 22 (by decide)).trans h22) hEvalS
      I.bitWidth 0 (rg.set 29 0) ct (Nat.zero_add _) hB0 hlen0
      ((h0_lt29 1 (by omega)).trans hS.evalRegs.setup.r1)
      ((h0_lt29 11 (by omega)).trans hS.evalRegs.r11)
      ((h0_lt29 12 (by omega)).trans hS.evalRegs.r12) ((h0_lt29 20 (by omega)).trans hS.r20)
      (h0_29 (by simp)) h0_lt29 hS.cat_len
  have hof1 : ofBits (cellBits I.circuit.numGates I.bitWidth ct1 L g slot) =
      ofBits (cellBits I.circuit.numGates I.bitWidth ct L g slot) + signedOne sgn := by
    rw [hcell1]
    cases sgn
    · simp [ofBits_rippleSubBit, signedOne_false, sub_eq_add_neg]
    · simp [ofBits_rippleAddBit, signedOne_true]
  have hupd := decodeBanks_update_cell (Nat.lt_succ_of_le hL) hg hslot hof1 hoth1
  exact ⟨rg1, ct1, hs0.trans hrun, hB1, hlen1, fun i hi => (hreg1 i hi).trans (h0_lt29 i hi), hcl1,
    hupd.decodeBanks_eq, hupd.tail_eq⟩

private theorem runAddCell {B L base ret sℓ sg ss dℓ dg ds : ℕ}
    {sL sG sSlot dL dG dSlot : Expr}
    (hcode : (symCvpProgram c).CodeAt base (addCellBlock base ret sL sG sSlot dL dG dSlot))
    (hsℓ : sℓ < I.circuit.maxDepth + 1) (hsg : sg < I.circuit.numGates)
    (hss : ss < 2 ^ I.bitWidth + 2)
    (hdℓ : dℓ < I.circuit.maxDepth + 1) (hdg : dg < I.circuit.numGates)
    (hds : ds < 2 ^ I.bitWidth + 2)
    (hdisj : (sℓ, sg, ss) ≠ (dℓ, dg, ds)) (sgn : Bool) {rg : List ℕ} {ct : List Bool}
    (hS : CatState I B L sgn rg ct)
    (hSrcL : ∀ a, (∀ i < 28, a.getD i 0 = rg.getD i 0) → sL.eval a = sℓ)
    (hSrcG : ∀ a, (∀ i < 28, a.getD i 0 = rg.getD i 0) → sG.eval a = sg)
    (hSrcS : ∀ a, (∀ i < 28, a.getD i 0 = rg.getD i 0) → sSlot.eval a = ss)
    (hDstL : ∀ a, (∀ i < 28, a.getD i 0 = rg.getD i 0) → dL.eval a = dℓ)
    (hDstG : ∀ a, (∀ i < 28, a.getD i 0 = rg.getD i 0) → dG.eval a = dg)
    (hDstS : ∀ a, (∀ i < 28, a.getD i 0 = rg.getD i 0) → dSlot.eval a = ds) :
    CatRun c I B base ret rg ct 28
      (· = bankAdd (I.decodeBanks ct) ⟨dℓ, hdℓ⟩ ⟨dg, hdg⟩ ds
        (signedOne sgn * ofBits (cellBits I.circuit.numGates I.bitWidth ct sℓ sg ss))) := by
  obtain ⟨rg1, ct1, hrun, hB1, hlen1, hreg1, hcl1, hof1, hoth1⟩ :=
    reaches_addCellBlock hcode rfl hsℓ hsg hss hdℓ hdg hds hdisj sgn
      (fun a => ∀ i < 28, a.getD i 0 = rg.getD i 0)
      (fun _ _ heq h i hi => (heq i hi).trans (h i hi))
      hSrcL hSrcG hSrcS hDstL hDstG hDstS rg ct hS.regs_le hS.regs_len hS.evalRegs.setup.r1
      hS.evalRegs.r11 hS.evalRegs.r12 hS.r20 (fun _ _ => rfl) hS.cat_len
  have hupd := decodeBanks_update_cell hdℓ hdg hds hof1 hoth1
  exact ⟨rg1, ct1, hrun, hB1, hlen1, hreg1, hcl1, hupd.decodeBanks_eq, hupd.tail_eq⟩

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
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let n := I.circuit.numInputs
  let k := I.bitWidth
  let st0 := I.decodeBanks cat
  let Lf : Fin (d + 1) := ⟨L, Nat.lt_succ_of_le hL⟩
  let Δ (g' : Fin s) : ZMod (2 ^ k) :=
    if I.circuit.gateDepth g' = 0 then
      signedOne sgn * BitString.bitVal (ZMod (2 ^ k)) ((I.circuit.leafSpec g').eval I.input)
    else 0
  let F (g0 : ℕ) : LayerBankState d s (2 ^ k) := { st0 with out := layerPrefix st0.out Lf Δ g0 }
  change CatRun c I B lblApply lblApplyExit rg cat 22 (· = applyLeaves I.circuit I.input Lf sgn st0)
  refine CatRun.weaken c I le_rfl (P := (· = F s)) ?_ fun st hst => by
    rw [hst]
    exact LayerBankState.ext (layerPrefix_full st0.out Lf Δ) rfl rfl
  refine catForLoop c I (codeAt_sym_apply c 0 (by decide)) (codeAt_sym_apply c 1 (by decide))
    (codeAt_sym_apply c 19 (by decide)) (by decide) le_rfl (by decide)
    (hE.setup.r1 ▸ List.getD_le_of_forall_le hB 1 : I.circuit.numGates ≤ B) F
    ⟨hB, hlen, hE, h19, h20, hclen⟩
    (LayerBankState.ext (layerPrefix_zero ..).symm rfl rfl)
    (fun _ hlt => (hlt 1 (by decide)).trans hE.setup.r1)
    fun g hg rgG ct hSG h22G _ hbiG => by
      have hs2 := Reaches.lt (w := I.encode) (cat := ct) hSG.regs_le hSG.regs_len
        (codeAt_sym_apply c 2 (by decide))
      simp only [eval_const, eval_reg, hSG.evalRegs.setup.r0] at hs2
      have hstep_g0 : (symCvpProgram c).Reaches I.encode ((symCvpProgram c).Running B)
          ⟨lblApply + 2, rgG, ct⟩
          ⟨if I.circuit.gateDepth ⟨g, hg⟩ = 0 then lblApply + 4 else lblApply + 19, rgG, ct⟩ := by
        rcases eq_or_ne d 0 with hd0 | hdpos
        · have hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0 := by
            have := I.circuit.gateDepth_le ⟨g, hg⟩
            omega
          simpa [d, hd0, hg0] using hs2
        · have h0d : 0 < d := Nat.pos_of_ne_zero hdpos
          simp only [show 0 < I.circuit.maxDepth from h0d, ↓reduceIte] at hs2
          have hs3 := Reaches.inRead (w := I.encode) (cat := ct) hSG.regs_le hSG.regs_len
            (codeAt_sym_apply c 3 (by decide))
          have hge := I.getElem?_encode_depth hg h0d
          simp only [Nat.add_zero] at hge
          rw [hSG.evalRegs.setup.eval_depthBase h22G, hge] at hs3
          by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
          · simpa [hg0] using hs2.trans hs3
          · simp only [show decide (0 < I.circuit.gateDepth ⟨g, hg⟩) = true by
              simp only [decide_eq_true_eq]; omega] at hs3
            simpa [hg0] using hs2.trans hs3
      by_cases hg0 : I.circuit.gateDepth ⟨g, hg⟩ = 0
      · simp only [hg0, ↓reduceIte] at hstep_g0
        have hs4 := Reaches.inRead (w := I.encode) (cat := ct) hSG.regs_le hSG.regs_len
          (codeAt_sym_apply c 4 (by decide))
        rw [hSG.evalRegs.setup.eval_leafAddr_expr h22G (t := 1) (tE := const 1) rfl,
            I.getElem?_encode_leaf hg (show 1 < n + 2 by omega)] at hs4
        simp only [hg0, ↓reduceIte] at hs4
        by_cases hctrue : I.circuit.leafSpec ⟨g, hg⟩ = .const true
        · simp only [hctrue, leafCode, decide_true] at hs4
          obtain ⟨hs5, hB5, hlen5, h5_ne, h5_23⟩ := Reaches.assign_bound (w := I.encode)
            (cat := ct) (v := n) hSG.regs_le hSG.regs_len (codeAt_sym_apply c 5 (by decide))
            (by simp only [eval_reg, hSG.evalRegs.setup.r3, n])
            (Nat.le_of_succ_le hn1B)
          have h5_lt23 : ∀ i < 23, (rgG.set 23 n).getD i 0 = rgG.getD i 0 :=
            fun i hi => h5_ne i (by omega)
          obtain ⟨rg11, ct1, hrip1, hB11, hlen11, hreg11, hcl1, hdec1, hoth1⟩ :=
            runRippleCell c I (codeAt_sym_apply c 6 (by decide)) (codeAt_sym_apply_ripple c)
              hL hg (Nat.zero_lt_succ _) sgn (hSG.of_step (by decide) hB5 hlen5 h5_lt23 rfl)
              (fun _ _ => rfl) ((h5_lt23 22 (by omega)).trans h22G)
          obtain ⟨hs11, hB8, hlen8, h8_ne, h8_23⟩ := Reaches.assign_bound (w := I.encode)
            (cat := ct1) (v := n + 1) hB11 hlen11 (codeAt_sym_apply c 11 (by decide))
            (by simp only [eval_add, eval_reg, eval_const, hreg11 23 (by omega), h5_23 (by simp)])
            hn1B
          have hs8 := Reaches.lt (w := I.encode) (cat := ct1) hB8 hlen8
            (codeAt_sym_apply c 8 (by decide))
          have h8_3 : (rg11.set 23 (n + 1)).getD 3 0 = n :=
            (h8_ne 3 (by decide)).trans ((hreg11 3 (by omega)).trans
              ((h5_lt23 3 (by omega)).trans hSG.evalRegs.setup.r3))
          simp only [eval_reg, h8_23 (by simp), h8_3, show ¬ n + 1 < n by omega, ↓reduceIte] at hs8
          refine ⟨rg11.set 23 (n + 1), ct1,
            ((((hstep_g0.trans hs4).trans hs5).trans hrip1).trans hs11).trans hs8, hB8, hlen8,
            fun i hi => (h8_ne i (by omega)).trans ((hreg11 i (by omega)).trans (h5_lt23 i hi)),
            hcl1, ?_, hoth1⟩
          have hΔg : Δ ⟨g, hg⟩ = signedOne sgn := by simp [Δ, hg0, hctrue, LeafSource.eval]
          rw [hdec1, hbiG, ← hΔg]
          exact bankAdd_zero_layerPrefix hg st0 Lf Δ
        · have hne1 : decide (leafCode (I.circuit.leafSpec ⟨g, hg⟩) = 1) = false := by
            cases hls : I.circuit.leafSpec ⟨g, hg⟩ with
            | const b => cases b <;> simp_all [leafCode]
            | input i0 =>
              change decide (2 + i0.val = 1) = false
              rw [decide_eq_false_iff_not]
              omega
          simp only [hne1] at hs4
          let hitTerm (i : ℕ) : ZMod (2 ^ k) :=
            if hi : i < I.circuit.numInputs then
              if I.circuit.leafSpec ⟨g, hg⟩ = .input ⟨i, hi⟩ ∧ I.input ⟨i, hi⟩ = true then
                signedOne sgn
              else 0
            else 0
          have hhit_sum : (∑ j ∈ Finset.range I.circuit.numInputs, hitTerm j) = Δ ⟨g, hg⟩ := by
            dsimp only [Δ]
            simp only [hg0, ↓reduceIte]
            cases hls : I.circuit.leafSpec ⟨g, hg⟩ with
            | const b => cases b with
              | false => simp [hitTerm, hls, LeafSource.eval]
              | true => exact absurd hls hctrue
            | input i0 =>
              rw [Finset.sum_eq_single i0.val
                (fun j _ hne => by
                  simp only [hitTerm, hls]
                  split_ifs with hj hmatch
                  · exact absurd (congrArg Fin.val (LeafSource.input.inj hmatch.1)).symm hne
                  · rfl
                  · rfl)
                (fun h => absurd (Finset.mem_range.mpr i0.isLt) h)]
              cases hx : I.input i0 <;> simp [hitTerm, hls, i0.isLt, hx, LeafSource.eval]
          refine CatRun.prepend c I (hstep_g0.trans hs4)
            (CatRun.weaken c I le_rfl
              (bankSumLoop c I Lf ⟨g, hg⟩ hitTerm (slot := 0) (codeAt_sym_apply c 7 (by decide))
                (codeAt_sym_apply c 8 (by decide)) (codeAt_sym_apply c 11 (by decide))
                (by decide) le_rfl (by decide) (by omega) hSG
                (fun _ hlt => (hlt 3 (by decide)).trans hSG.evalRegs.setup.r3)
                fun i hi rgI ctI hSI h23I hltI _ => by
                  have h22I : rgI.getD 22 0 = g := (hltI 22 (by decide)).trans h22G
                  have hs9 := Reaches.inRead (w := I.encode) (cat := ctI) hSI.regs_le hSI.regs_len
                    (codeAt_sym_apply c 9 (by decide))
                  rw [hSI.evalRegs.setup.eval_leafAddr_expr h22I (t := i + 2)
                        (by simp only [eval_add, eval_reg, eval_const, h23I]),
                      I.getElem?_encode_leaf hg (show i + 2 < n + 2 by omega)] at hs9
                  simp only [hg0, ↓reduceIte] at hs9
                  by_cases hmatch : I.circuit.leafSpec ⟨g, hg⟩ = .input ⟨i, hi⟩
                  · simp only [hmatch, leafCode,
                      show decide (2 + i = i + 2) = true by simp [Nat.add_comm]] at hs9
                    have hs10 := Reaches.inRead (w := I.encode) (cat := ctI) hSI.regs_le
                      hSI.regs_len (codeAt_sym_apply c 10 (by decide))
                    simp only [eval_add, eval_reg, hSI.evalRegs.setup.r9, h23I,
                      I.getElem?_encode_input hi] at hs10
                    cases hx : I.input ⟨i, hi⟩ with
                    | false =>
                      simp only [hx] at hs10
                      exact CatRun.of_noop c I (hs9.trans hs10) hSI
                        (by simp [hitTerm, hi, hx, bankAdd_zero_delta])
                    | true =>
                      simp only [hx] at hs10
                      have hti : hitTerm i = signedOne sgn := by simp [hitTerm, hi, hmatch, hx]
                      exact CatRun.prepend c I (hs9.trans hs10) (CatRun.weaken c I (by decide)
                        (runRippleCell c I (codeAt_sym_apply c 6 (by decide))
                          (codeAt_sym_apply_ripple c) hL hg (Nat.zero_lt_succ _) sgn hSI
                          (fun _ _ => rfl) h22I)
                        fun _ h => h.trans (congrArg _ hti.symm))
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
                    exact CatRun.of_noop c I hs9 hSI
                      (by simp [hitTerm, hi, hmatch, bankAdd_zero_delta]))
              fun st hst => by
                rw [hst, hbiG, hhit_sum]
                exact bankAdd_zero_layerPrefix hg st0 Lf Δ)
      · simp only [hg0, ↓reduceIte] at hstep_g0
        exact CatRun.of_noop c I hstep_g0 hSG (hbiG.trans (LayerBankState.ext
          (layerPrefix_succ_zero hg st0.out Lf Δ (by simp [Δ, hg0])).symm rfl rfl))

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
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let k := I.bitWidth
  let st0 := I.decodeBanks cat
  let Lf : Fin (d + 1) := ⟨L, Nat.lt_succ_of_le hLle⟩
  let Δ (g' : Fin s) (y : ZMod (2 ^ k)) : ZMod (2 ^ k) :=
    if (1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L) ∧ y = st0.sum Lf g' then
      signedOne sgn
    else 0
  let F (g0 : ℕ) : LayerBankState d s (2 ^ k) := { st0 with tbl := layerPrefix st0.tbl Lf Δ g0 }
  change CatRun c I B lblBump lblAfterMid rg cat 22 (· = bumpTbl I.circuit Lf sgn st0)
  refine CatRun.weaken c I le_rfl (P := (· = F s)) ?_ fun st hst => by
    rw [hst]
    refine LayerBankState.ext rfl rfl (by
      dsimp only [F]
      rw [layerPrefix_full]
      funext ℓ' g' y
      by_cases hℓ : ℓ' = Lf
      · subst hℓ
        simp only [bumpTbl, Function.update_self, Pi.add_apply, Δ, Lf]
        by_cases hact : 1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L
        · simp only [hact, true_and, ↓reduceIte, Function.update_apply]
          by_cases hy : y = st0.sum Lf g' <;> simp [hy, st0, Lf]
        · simp [hact, st0]
      · simp [bumpTbl, hℓ, st0, Lf])
  refine symCvp_activeGateLoop c I sgn (codeAt_sym_bump c) rfl (codeAt_sym_bump c 21 (by decide))
    hLpos hLle ⟨hB, hlen, hE, h19, h20, hclen⟩ F
    (LayerBankState.ext rfl rfl (layerPrefix_zero ..).symm)
    (fun g hg hact => LayerBankState.ext rfl rfl
      (layerPrefix_succ_zero hg st0.tbl Lf Δ (by funext y; simp [Δ, hact])))
    fun g hg hact rgG ct hSG h22G hbiG =>
      runReadSum c I (codeAt_sym_bump_read c) hLle hg (by decide) hSG h22G
        fun rg13 hS13 h13_lt25 h13_25 => by
        let sval := st0.sum Lf ⟨g, hg⟩
        have hsval_eq : rg13.getD 25 0 = sval.val :=
          h13_25.trans (congrArg ZMod.val (by rw [hbiG]))
        have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
        have hsval_slot : 2 + sval.val < 2 ^ I.bitWidth + 2 := by
          have := ZMod.val_lt sval
          omega
        exact CatRun.weaken c I (by decide)
          (runRippleCell c I (codeAt_sym_bump c 13 (by decide)) (codeAt_sym_bump_ripple c)
            hLle hg hsval_slot sgn hS13
            (fun _ heq => by
              simp only [eval_add, eval_const, eval_reg, heq 25 (by decide), hsval_eq])
            ((h13_lt25 22 (by omega)).trans h22G))
          fun st hst => by
            rw [hst, hbiG]
            exact bankAdd_tbl_layerPrefix hg st0 Lf Δ sval (signedOne sgn)
              (by funext y; simp [Δ, hact, sval, Lf])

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
  have hsB : I.circuit.numGates ≤ B := hE.setup.r1 ▸ List.getD_le_of_forall_le hB 1
  have hmB : I.circuit.maxFanIn ≤ B := hE.setup.r2 ▸ List.getD_le_of_forall_le hB 2
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let k := I.bitWidth
  let st0 := I.decodeBanks cat
  let Lf : Fin (d + 1) := ⟨L, Nat.lt_succ_of_le hLle⟩
  let Δ (g' : Fin s) : ZMod (2 ^ k) :=
    if 1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L then
      signedOne sgn * ((I.circuit.children g').map (st0.out ⟨L - 1, by omega⟩)).sum
    else 0
  let F (g0 : ℕ) : LayerBankState d s (2 ^ k) := { st0 with sum := layerPrefix st0.sum Lf Δ g0 }
  change CatRun c I B lblAddCh lblAddChExit rg cat 22
    (· = addChildSums I.circuit Lf ⟨L - 1, by omega⟩ sgn st0)
  refine CatRun.weaken c I le_rfl (P := (· = F s)) ?_ fun st hst => by
    rw [hst]
    refine LayerBankState.ext rfl (by
      dsimp only [F]
      rw [layerPrefix_full]
      funext ℓ' g'
      by_cases hℓ : ℓ' = Lf
      · subst hℓ
        simp only [addChildSums, Function.update_self, Δ]
        split_ifs <;> simp [st0, Lf]
      · simp [addChildSums, hℓ, st0, Lf]) rfl
  refine symCvp_activeGateLoop c I sgn (codeAt_sym_addCh c) rfl (codeAt_sym_addCh c 24 (by decide))
    hLpos hLle ⟨hB, hlen, hE, h19, h20, hclen⟩ F
    (LayerBankState.ext rfl (layerPrefix_zero ..).symm rfl)
    (fun g hg hact => LayerBankState.ext rfl
      (layerPrefix_succ_zero hg st0.sum Lf Δ (by simp [Δ, hact])) rfl)
    fun g hg hact rgG ct hSG h22G hbiG => by
      let ch := I.circuit.children ⟨g, hg⟩
      have hch_le : ch.length ≤ m := I.circuit.children_length_le ⟨g, hg⟩ hact.1
      let slotTerm (p : ℕ) : ZMod (2 ^ k) :=
        match ch[p]? with
        | some h => signedOne sgn * st0.out ⟨L - 1, by omega⟩ h
        | none => 0
      have hsum_ch : (∑ q ∈ Finset.range m, slotTerm q) = Δ ⟨g, hg⟩ := by
        have h1 : (ch.map (st0.out ⟨L - 1, by omega⟩)).sum =
            ∑ i : Fin ch.length, st0.out ⟨L - 1, by omega⟩ ch[i.val] := by
          rw [Fin.sum_univ_def]
          exact congrArg List.sum (List.ext_getElem (by simp) fun i _ _ => by simp)
        dsimp only [Δ]
        rw [ite_eq_left hact, h1, Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hch_le]
        have htail0 : ∑ q ∈ Finset.Ico ch.length m, slotTerm q = 0 :=
          Finset.sum_eq_zero fun q hq => by
            simp only [slotTerm, List.getElem?_eq_none (Finset.mem_Ico.mp hq).1]
        rw [htail0, add_zero, ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => by simp [slotTerm]
      exact CatRun.weaken c I le_rfl
        (bankSumLoop c I Lf ⟨g, hg⟩ slotTerm (slot := 1) (codeAt_sym_addCh c 5 (by decide))
          (codeAt_sym_addCh c 6 (by decide)) (codeAt_sym_addCh c 23 (by decide))
          (by decide) le_rfl (by decide) hmB hSG
          (fun _ hlt => (hlt 2 (by decide)).trans hSG.evalRegs.setup.r2)
          fun p hp rgP ctP hSP h23P hltP hbiP => by
            let hTerm (h : ℕ) : ZMod (2 ^ k) :=
              if hh : h < I.circuit.numGates then
                if ch[p]? = some ⟨h, hh⟩ then signedOne sgn * st0.out ⟨L - 1, by omega⟩ ⟨h, hh⟩
                else 0
              else 0
            have hsum_h : (∑ j ∈ Finset.range I.circuit.numGates, hTerm j) = slotTerm p := by
              cases hchp : ch[p]? with
              | none => simp [hTerm, slotTerm, hchp]
              | some v =>
                rw [Finset.sum_eq_single v.val
                  (fun j _ hne => by
                    simp only [hTerm, hchp]
                    split_ifs with hj hmatch
                    · exact absurd (congrArg Fin.val (Option.some.inj hmatch)).symm hne
                    · rfl
                    · rfl)
                  (fun h => absurd (Finset.mem_range.mpr v.isLt) h)]
                simp [hTerm, slotTerm, hchp, v.isLt]
            exact CatRun.weaken c I le_rfl
              (bankSumLoop c I Lf ⟨g, hg⟩ hTerm (slot := 1) (codeAt_sym_addCh c 7 (by decide))
                (codeAt_sym_addCh c 8 (by decide)) (codeAt_sym_addCh c 22 (by decide))
                (by decide) le_rfl (by decide) hsB hSP
                (fun _ hlt => (hlt 1 (by decide)).trans ((hltP 1 (by decide)).trans
                  hSG.evalRegs.setup.r1))
                fun h hh rgH ctH hSH h24H hltH hbiH => by
                  have hlt23 : ∀ i < 23, rgH.getD i 0 = rgG.getD i 0 :=
                    fun i hi => (hltH i (by omega)).trans (hltP i hi)
                  have h22H : rgH.getD 22 0 = g := (hlt23 22 (by decide)).trans h22G
                  have h23H : rgH.getD 23 0 = p := (hltH 23 (by decide)).trans h23P
                  have hs9 := Reaches.inRead (w := I.encode) (cat := ctH) hSH.regs_le hSH.regs_len
                    (codeAt_sym_addCh c 9 (by decide))
                  rw [hSH.evalRegs.setup.eval_childAddr h22H h23H h24H,
                      I.getElem?_encode_child hg hp hh] at hs9
                  by_cases hmatch : ch[p]? = some ⟨h, hh⟩
                  · have hmatch' : (I.circuit.children ⟨g, hg⟩)[p]? = some ⟨h, hh⟩ := hmatch
                    simp only [hmatch', decide_true] at hs9
                    have hsrc_eq : ofBits (cellBits s k ctH (L - 1) h 0) =
                        st0.out ⟨L - 1, by omega⟩ ⟨h, hh⟩ := by
                      have hout := congrFun (congrFun (congrArg LayerBankState.out hbiH)
                        ⟨L - 1, by omega⟩) ⟨h, hh⟩
                      simpa only [decodeBanks_out_eq, hbiP, hbiG, bankAdd_one] using hout
                    have hth : hTerm h = signedOne sgn * ofBits (cellBits s k ctH (L - 1) h 0) := by
                      simp [hTerm, hh, hmatch, hsrc_eq]
                    exact CatRun.prepend c I hs9 (CatRun.weaken c I (by decide)
                      (runAddCell c I (codeAt_sym_addCh_addCell c) (sℓ := L - 1) (ss := 0) (ds := 1)
                        (by omega) hh (Nat.zero_lt_succ _) (Nat.lt_succ_of_le hLle) hg
                        (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (by simp) sgn hSH
                        (fun _ h => by
                          simp only [eval_sub, eval_reg, eval_const,
                            (h 19 (by decide)).trans hSH.r19])
                        (fun _ h => (h 24 (by decide)).trans h24H) (fun _ _ => rfl)
                        (fun _ h => (h 19 (by decide)).trans hSH.r19)
                        (fun _ h => (h 22 (by decide)).trans h22H) (fun _ _ => rfl))
                      fun _ h => h.trans (congrArg _ hth.symm))
                  · have hmatch' : ¬ (I.circuit.children ⟨g, hg⟩)[p]? = some ⟨h, hh⟩ := hmatch
                    simp only [hmatch', decide_false] at hs9
                    exact CatRun.of_noop c I hs9 hSH
                      (by simp [hTerm, hh, hmatch, bankAdd_zero_delta]))
              fun st hst => hst.trans (congrArg _ hsum_h))
        fun st hst => by
          rw [hst, hbiG, hsum_ch]
          exact bankAdd_one_layerPrefix hg st0 Lf Δ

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
  let d := I.circuit.maxDepth
  let s := I.circuit.numGates
  let m := I.circuit.maxFanIn
  let k := I.bitWidth
  let st0 := I.decodeBanks cat
  let Lf : Fin (d + 1) := ⟨L, Nat.lt_succ_of_le hLle⟩
  let Δ (g' : Fin s) : ZMod (2 ^ k) :=
    if 1 ≤ I.circuit.gateDepth g' ∧ I.circuit.gateDepth g' ≤ L then
      signedOne sgn * ∑ a ∈ I.circuit.acceptSet g',
        st0.tbl Lf g' (st0.sum Lf g' - (a : ZMod (2 ^ k)))
    else 0
  let F (g0 : ℕ) : LayerBankState d s (2 ^ k) := { st0 with out := layerPrefix st0.out Lf Δ g0 }
  change CatRun c I B lblAccum lblAfterMid rg cat 22 (· = accumLookup I.circuit Lf sgn st0)
  refine CatRun.weaken c I le_rfl (P := (· = F s)) ?_ fun st hst => by
    rw [hst]
    exact LayerBankState.ext (layerPrefix_full st0.out Lf Δ) rfl rfl
  refine symCvp_activeGateLoop c I sgn (codeAt_sym_accum c) rfl (codeAt_sym_accum c 30 (by decide))
    hLpos hLle ⟨hB, hlen, hE, h19, h20, hclen⟩ F
    (LayerBankState.ext (layerPrefix_zero ..).symm rfl rfl)
    (fun g hg hact => LayerBankState.ext
      (layerPrefix_succ_zero hg st0.out Lf Δ (by simp [Δ, hact])) rfl rfl)
    fun g hg hact rgG ct hSG h22G hbiG =>
      runReadSum c I (codeAt_sym_accum_read c) hLle hg (by decide) hSG h22G
        fun rg13 hS13 h13_lt25 h13_25 => by
        let sval := st0.sum Lf ⟨g, hg⟩
        have hsval_eq : rg13.getD 25 0 = sval.val :=
          h13_25.trans (congrArg ZMod.val (by rw [hbiG]))
        have : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
        let accTerm (a : ℕ) : ZMod (2 ^ k) :=
          if a ∈ I.circuit.acceptSet ⟨g, hg⟩ then
            signedOne sgn * st0.tbl Lf ⟨g, hg⟩ (sval - (a : ZMod (2 ^ k)))
          else 0
        have hsum_acc : (∑ b ∈ Finset.range (m + 1), accTerm b) = Δ ⟨g, hg⟩ := by
          dsimp only [Δ]
          rw [ite_eq_left hact]
          simp only [accTerm, ← Finset.sum_filter, Finset.mul_sum]
          have hsub : (Finset.range (m + 1)).filter (· ∈ I.circuit.acceptSet ⟨g, hg⟩) =
              I.circuit.acceptSet ⟨g, hg⟩ := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
            intro ha
            have := (I.circuit.acceptSet_le ⟨g, hg⟩ hact.1 a ha).trans
              (I.circuit.children_length_le ⟨g, hg⟩ hact.1)
            omega
          rw [hsub]
        exact CatRun.weaken c I (k := 26) (by decide)
          (bankSumLoop c I Lf ⟨g, hg⟩ accTerm (slot := 0) (codeAt_sym_accum c 13 (by decide))
            (codeAt_sym_accum c 14 (by decide)) (codeAt_sym_accum c 29 (by decide))
            (by decide) le_rfl (by decide) hm1B hS13
            (fun _ hlt => by
              simp only [eval_add, eval_reg, eval_const,
                (hlt 2 (by decide)).trans ((h13_lt25 2 (by decide)).trans hSG.evalRegs.setup.r2)])
            fun a ha rgA ctA hSA h26A hltA hbiA => by
              have hlt25 : ∀ i < 25, rgA.getD i 0 = rgG.getD i 0 :=
                fun i hi => (hltA i (by omega)).trans (h13_lt25 i hi)
              have h22A : rgA.getD 22 0 = g := (hlt25 22 (by decide)).trans h22G
              have h25A : rgA.getD 25 0 = sval.val := (hltA 25 (by decide)).trans hsval_eq
              have hs15 := Reaches.inRead (w := I.encode) (cat := ctA) hSA.regs_le hSA.regs_len
                (codeAt_sym_accum c 15 (by decide))
              rw [hSA.evalRegs.setup.eval_acceptAddr h22A h26A,
                I.getElem?_encode_accept hg ha] at hs15
              by_cases hmem : a ∈ I.circuit.acceptSet ⟨g, hg⟩
              · simp only [hmem, decide_true] at hs15
                have ha_lt_2k : a < 2 ^ k :=
                  Nat.lt_of_lt_of_le ha (Nat.lt_pow_succ_log_self (b := 2) (by decide) m)
                let diffVal := (sval - (a : ZMod (2 ^ k))).val
                have hsub_val : (sval.val + 2 ^ k - a) % 2 ^ k = diffVal := by
                  have hcast : (((sval.val + 2 ^ k - a) % 2 ^ k : ℕ) : ZMod (2 ^ k)) =
                      sval - (a : ZMod (2 ^ k)) := by
                    rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
                      ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
                  exact (ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))).symm.trans
                    (congrArg ZMod.val hcast)
                have hdiff_lt : diffVal < 2 ^ k := ZMod.val_lt _
                obtain ⟨hs16, hB17, hlen17, h17_ne, h17_27⟩ :=
                  Reaches.assign_bound (w := I.encode) (cat := ctA) (v := 2 + diffVal)
                    hSA.regs_le hSA.regs_len (codeAt_sym_accum c 16 (by decide))
                    (by
                      simp only [eval_add, eval_const, eval_mod, eval_sub, eval_reg, h25A,
                        hSA.evalRegs.r12, h26A]
                      exact congrArg (2 + ·) hsub_val)
                    (by dsimp only [k, m] at hdiff_lt; omega)
                have h17_lt27 : ∀ i < 27, (rgA.set 27 (2 + diffVal)).getD i 0 = rgA.getD i 0 :=
                  fun i hi => h17_ne i (by omega)
                have hsrc_eq : ofBits (cellBits s k ctA L g (2 + diffVal)) =
                    st0.tbl Lf ⟨g, hg⟩ (sval - (a : ZMod (2 ^ k))) := by
                  have htbl := congrFun (congrFun (congrFun (congrArg LayerBankState.tbl hbiA) Lf)
                    ⟨g, hg⟩) (sval - (a : ZMod (2 ^ k)))
                  simpa only [decodeBanks_tbl_eq, diffVal, hbiG, bankAdd_zero] using htbl
                have hta :
                    accTerm a = signedOne sgn * ofBits (cellBits s k ctA L g (2 + diffVal)) := by
                  simp [accTerm, hmem, hsrc_eq]
                obtain ⟨rg29, ct2, haddRun, hB29, hlen29, hreg29, hcl2, hdec2, hoth2⟩ :=
                  runAddCell c I (codeAt_sym_accum_addCell c) (ss := 2 + diffVal) (ds := 0)
                    (Nat.lt_succ_of_le hLle) hg (by dsimp only [k] at hdiff_lt; omega)
                    (Nat.lt_succ_of_le hLle) hg (Nat.zero_lt_succ _) (by simp) sgn
                    (hSA.of_step (by decide) hB17 hlen17 h17_lt27 rfl)
                    (fun _ h => (h 19 (by decide)).trans ((h17_lt27 19 (by decide)).trans hSA.r19))
                    (fun _ h => (h 22 (by decide)).trans ((h17_lt27 22 (by decide)).trans h22A))
                    (fun _ h => (h 27 (by decide)).trans (h17_27 (by simp)))
                    (fun _ h => (h 19 (by decide)).trans ((h17_lt27 19 (by decide)).trans hSA.r19))
                    (fun _ h => (h 22 (by decide)).trans ((h17_lt27 22 (by decide)).trans h22A))
                    (fun _ _ => rfl)
                exact ⟨rg29, ct2, (hs15.trans hs16).trans haddRun, hB29, hlen29,
                  fun i hi => (hreg29 i (by omega)).trans (h17_lt27 i hi), hcl2,
                  hdec2.trans (congrArg _ hta.symm), hoth2⟩
              · simp only [hmem, decide_false] at hs15
                exact CatRun.of_noop c I hs15 hSA (by simp [accTerm, hmem, bankAdd_zero_delta]))
          fun st hst => by
            rw [hst, hbiG, hsum_acc]
            exact bankAdd_zero_layerPrefix hg st0 Lf Δ

end LayerOps

end Cslib.Complexity.SymCircuitValue
