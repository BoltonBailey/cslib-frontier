/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.Common
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits

/-!
# Fixed-Capacity Four-Russians Subroutine Wrapping and Setup Plumbing

Shared fixed-capacity subroutine tagging (`capSubroutine`), standard-basis wrappers
(`wrapSubroutine`, `wrapSubroutineFullWord`), register-distinctness and allocation-span simulation
lemmas, lowering-context builders (`exists_mixed_lower_ctx`, `exists_fw_lower_ctx`), and
bank/prefix setup certificates reused by fixed-capacity `StateTransitionImpl` and
`Randomized.ObliviousSequenceImpl` elimination.

## Main definitions

* `Cslib.DataStructure.WordRAM.FourRussians.capSubroutine`: tags a `SubroutineCode` over
  `F.toBasis B none none` with lookup-table width caps `(Lc, Lf)`.
* `Cslib.DataStructure.WordRAM.FourRussians.wrapSubroutine`,
  `Cslib.DataStructure.WordRAM.FourRussians.wrapSubroutineFullWord`: compile fixed-capacity
  subroutines to `Basis.standard` with `(Lc, Lf, w)` parameters or full-word `L = w`.

## Main results

* `Cslib.DataStructure.WordRAM.FourRussians.exists_mixed_lower_ctx`,
  `Cslib.DataStructure.WordRAM.FourRussians.exists_fw_lower_ctx`: lowering contexts with
  `ReadsWidth` preservation and overhead bounds.
* `Cslib.DataStructure.WordRAM.FourRussians.sub_span_exec_wrap`,
  `Cslib.DataStructure.WordRAM.FourRussians.sub_span_exec_fw`,
  `Cslib.DataStructure.WordRAM.FourRussians.mixed_wrap_initPrefix`,
  `Cslib.DataStructure.WordRAM.FourRussians.fw_initPrefix_core`: allocation-span and
  initialization-prefix simulation certificates.
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open scoped ENNReal Cslib.WordRAM.FourRussians

@[local grind =] private theorem subLcReg_val (r q m : ℕ) : (subLcReg r q m).val = r := rfl
@[local grind =] private theorem subLfReg_val (r q m : ℕ) : (subLfReg r q m).val = r + 1 := rfl
@[local grind =] private theorem subBaseReg_val (r q m : ℕ) : (subBaseReg r q m).val = r + 2 := rfl
@[local grind =] private theorem subWReg_val (r q m : ℕ) : (subWReg r q m).val = r + 3 := rfl
@[local grind =] private theorem subFrontierReg_val (r q m : ℕ) :
    (subFrontierReg r q m).val = r + 4 := rfl
@[local grind =] private theorem init3_val (r q m : ℕ) (b : Fin 3) :
    (![subLcReg r q m, subLfReg r q m, subWReg r q m] b).val =
      if b.val = 0 then r else if b.val = 1 then r + 1 else r + 3 := by
  fin_cases b <;> rfl

/-! ## §1. Subroutine Tagging and Wrapping -/

/-- Tag a fixed-capacity `SubroutineCode` over `F.toBasis B none none` with `(Lc, Lf)`. -/
@[expose] def capSubroutine {F : MixedOpFamily} {B : Basis} {r_ds k_init : ℕ} (Lc Lf : ℕ)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis B none none) r_ds k_init) :
    Cslib.WordRAM.SubroutineCode (F.toBasis B (some Lc) (some Lf)) r_ds k_init :=
  { allocSpan := capMixedCode Lc Lf P.allocSpan, initSetup := capMixedCode Lc Lf P.initSetup
    code := capMixedCode Lc Lf P.code, frontierReg := P.frontierReg, baseReg := P.baseReg
    initParams := P.initParams, curReg := P.curReg, zeroReg := P.zeroReg, oneReg := P.oneReg
    incCur := capMixedOp Lc Lf P.incCur, input := P.input, output := P.output }

/-- Derive `7 ≤ mScr` from `B.buildScr ≤ mScr`. -/
theorem hm7_of_buildScr {qTab mScr : ℕ} {B : BankSpec qTab} (hmB : B.buildScr ≤ mScr) :
    7 ≤ mScr :=
  Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)

/-- Wrap a `SubroutineCode` over `F.toBasis .standard none none` into `Basis.standard` with
`k_init + 3` initialization parameters `(params, Lc, Lf, w)`. Sets `incCur` directly to standard
`curReg ← curReg + oneReg` so `incCur_eval` holds unconditionally without requiring
`P.incCur.IsStandard`. -/
@[expose] def wrapSubroutine {F : MixedOpFamily} {r_ds k_init qTab nScr : ℕ} (B : BankSpec qTab)
    (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) (k_init + 3) :=
  { allocSpan := wrapAllocSpanBody B mScr (hm7_of_buildScr hmB) P.allocSpan P.frontierReg P.baseReg
    initSetup := .seq (wrapInitPrefixBody B mScr hmB P.allocSpan P.frontierReg)
      (compileMixedSubCode hmS emitOp P.initSetup)
    code := compileMixedSubCode hmS emitOp P.code
    frontierReg := subFrontierReg r_ds qTab mScr, baseReg := subBaseReg r_ds qTab mScr
    initParams := Fin.addCases (fun j => Fin.castAdd _ (P.initParams j))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr]
    curReg := Fin.castAdd _ P.curReg, zeroReg := Fin.castAdd _ P.zeroReg
    oneReg := Fin.castAdd _ P.oneReg
    incCur := Op.bin .add (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.oneReg)
    input := Fin.addCases P.input (fun _ => false), output := Fin.castAdd _ P.output }

/-- Full-word `L = w` wrapper keeping exact `k_init` initialization parameters via `Op.width`; uses
standard `curReg ← curReg + oneReg` for `incCur` (matching `wrapSubroutine`). -/
@[expose] def wrapSubroutineFullWord {F : MixedOpFamily} {r_ds k_init qTab nScr : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k_init :=
  { allocSpan := .seq (initFullWordParamsCode r_ds qTab mScr)
      (wrapAllocSpanBody B mScr (hm7_of_buildScr hmB) P.allocSpan P.frontierReg P.baseReg)
    initSetup := .seq (initFullWordParamsCode r_ds qTab mScr)
      (.seq (wrapInitPrefixBody B mScr hmB P.allocSpan P.frontierReg)
        (compileMixedSubCode hmS emitOp P.initSetup))
    code := compileMixedSubCode hmS emitOp P.code
    frontierReg := subFrontierReg r_ds qTab mScr, baseReg := subBaseReg r_ds qTab mScr
    initParams := fun j => Fin.castAdd _ (P.initParams j)
    curReg := Fin.castAdd _ P.curReg, zeroReg := Fin.castAdd _ P.zeroReg
    oneReg := Fin.castAdd _ P.oneReg
    incCur := Op.bin .add (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.oneReg)
    input := Fin.addCases P.input (fun _ => false), output := Fin.castAdd _ P.output }

/-! ## §2. Register Distinctness, Footprint, and Parameter Helpers -/

/-- Distinctness of the clear registers `(curReg, zeroReg, oneReg, baseReg, frontierReg)` after
wrapping into `r_ds + subAuxCount qTab mScr`. -/
theorem sub_clear_nodup {B : Basis} {r_ds k_init qTab mScr : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init}
    (hclear : [P.curReg, P.zeroReg, P.oneReg, P.baseReg, P.frontierReg].Nodup) :
    [Fin.castAdd (subAuxCount qTab mScr) P.curReg,
      Fin.castAdd (subAuxCount qTab mScr) P.zeroReg,
      Fin.castAdd (subAuxCount qTab mScr) P.oneReg,
      subBaseReg r_ds qTab mScr, subFrontierReg r_ds qTab mScr].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hclear ⊢
  grind [Fin.ext_iff]

/-- Evaluation of the wrapped `incCur` instruction `curReg ← curReg + oneReg`. -/
theorem sub_incCur_eval {r_ds qTab mScr w : ℕ}
    {inc : Op .standard (r_ds + subAuxCount qTab mScr)}
    {cur' one' : Fin (r_ds + subAuxCount qTab mScr)}
    (curReg oneReg : Fin r_ds)
    (hinc : inc = Op.bin .add (Fin.castAdd (subAuxCount qTab mScr) curReg)
      (Fin.castAdd (subAuxCount qTab mScr) curReg) (Fin.castAdd (subAuxCount qTab mScr) oneReg))
    (hcur : cur' = Fin.castAdd (subAuxCount qTab mScr) curReg)
    (hone : one' = Fin.castAdd (subAuxCount qTab mScr) oneReg)
    {x : Data (r_ds + subAuxCount qTab mScr)}
    (h1 : x.regs one' = 1) (hfit : Fits w (x.regs cur' + 1)) :
    inc.eval w x = some (x.set cur' (x.regs cur' + 1)) := by
  subst hinc hcur hone
  simp only [Op.eval_bin, BinOp.eval.eq_def, h1, Data.put_of_fits hfit]

/-- Inclusion of the client memory footprint `[base + tabW, base + tabW + C_space)` inside
`[base, base + space')`. -/
theorem aux_mem_footprint_sub {base tabW C_space space' : ℕ}
    (hle : tabW + C_space ≤ space') :
    (Block.mk (base + tabW) C_space).footprint ⊆ (Block.mk base space').footprint := by
  intro a ha
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢
  omega

/-- Lifted initialization parameters avoid the clear registers under `wrapSubroutineFullWord`. -/
theorem sub_params_not_clear_fw {B : Basis} {r_ds k_init qTab mScr : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init}
    (hnc : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg]) (j : Fin k_init) :
    Fin.castAdd (subAuxCount qTab mScr) (P.initParams j) ∉
      [Fin.castAdd (subAuxCount qTab mScr) P.curReg,
        Fin.castAdd (subAuxCount qTab mScr) P.zeroReg,
        Fin.castAdd (subAuxCount qTab mScr) P.oneReg] := by
  have hj := hnc j
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj ⊢
  grind [Fin.ext_iff]

private theorem wrapPar_aux_eq {r_ds k_init qTab mScr Lc Lf w : ℕ}
    {initP : Fin k_init → Fin r_ds} {params : Fin k_init → ℕ}
    {x : Data (r_ds + subAuxCount qTab mScr)}
    (hpar : ∀ j, x.regs (Fin.addCases (fun i => Fin.castAdd (subAuxCount qTab mScr) (initP i))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] j) =
      Fin.append params ![Lc, Lf, w] j) (b : Fin 3) :
    x.regs (![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] b) =
      ![Lc, Lf, w] b := by
  have h := hpar (Fin.natAdd k_init b)
  rwa [Fin.addCases_right, Fin.append_right] at h

/-- Lifted initialization parameters avoid the clear registers under `wrapSubroutine`. -/
theorem sub_params_not_clear_wrap {B : Basis} {r_ds k_init qTab mScr : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init}
    (hnc : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg]) (j : Fin (k_init + 3)) :
    Fin.addCases (fun i => Fin.castAdd (subAuxCount qTab mScr) (P.initParams i))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] j ∉
      [Fin.castAdd (subAuxCount qTab mScr) P.curReg,
        Fin.castAdd (subAuxCount qTab mScr) P.zeroReg,
        Fin.castAdd (subAuxCount qTab mScr) P.oneReg] := by
  refine Fin.addCases (fun i => by
    simpa only [Fin.addCases_left] using sub_params_not_clear_fw hnc i) (fun b => ?_) j
  simp only [Fin.addCases_right, List.mem_cons, List.not_mem_nil, or_false, not_or]
  grind [Fin.ext_iff]

/-- Frontier register value after `embedData` into the wrapped register file. -/
theorem subFrontier_embedRegs {r_ds qTab mScr : ℕ} (aux : Fin (subAuxCount qTab mScr) → ℕ)
    (y : Data r_ds) :
    (embedData aux y).regs (subFrontierReg r_ds qTab mScr) =
      aux ⟨4, by
        dsimp only [subAuxCount]
        omega⟩ :=
  embedData_regs_natAdd aux y ⟨4, by
    dsimp only [subAuxCount]
    omega⟩

/-- Disjointness from `frontierReg` and injectivity preservation for `wrapSubroutine`. -/
theorem wrap_initParams_props {F : MixedOpFamily} {r_ds k_init qTab nScr mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    (∀ j, (wrapSubroutine B mScr hmB hmS emitOp P).initParams j ≠
      (wrapSubroutine B mScr hmB hmS emitOp P).frontierReg) ∧
    (Function.Injective P.initParams →
      Function.Injective (wrapSubroutine B mScr hmB hmS emitOp P).initParams) := by
  dsimp only [wrapSubroutine]
  refine ⟨fun j => by
      induction j using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] <;>
        grind [Fin.ext_iff],
    fun hinj a b hab => ?_⟩
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    simp only [Fin.addCases_left, Fin.addCases_right] at hab
  · exact congrArg (Fin.castAdd 3) (hinj (Fin.castAdd_injective _ _ hab))
  · grind [Fin.ext_iff]
  · grind [Fin.ext_iff]
  · have hval := congrArg Fin.val hab
    exact congrArg (Fin.natAdd k_init) (Fin.ext (by grind))

/-- Disjointness from `frontierReg` and injectivity preservation for `wrapSubroutineFullWord`. -/
theorem wrap_fw_initParams_props {F : MixedOpFamily} {r_ds k_init qTab nScr mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    (∀ j, (wrapSubroutineFullWord B mScr hmB hmS emitOp P).initParams j ≠
      (wrapSubroutineFullWord B mScr hmB hmS emitOp P).frontierReg) ∧
    (Function.Injective P.initParams →
      Function.Injective (wrapSubroutineFullWord B mScr hmB hmS emitOp P).initParams) :=
  ⟨fun _ => by grind [wrapSubroutineFullWord, Fin.ext_iff],
    fun hinj => (Fin.castAdd_injective _ _).comp hinj⟩

/-- Extract `Fits w Lc` from a bounded wrapped data state holding parameter registers. -/
theorem fits_lc_of_wrapPar {F : MixedOpFamily} {r_ds k_init qTab nScr mScr w Lc Lf : ℕ}
    {B : BankSpec qTab} {hmB : B.buildScr ≤ mScr} {hmS : nScr ≤ mScr}
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    {P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {params : Fin k_init → ℕ} {x₁ : Data (r_ds + subAuxCount qTab mScr)} (hx₁ : x₁.Bounded w)
    (hpar : ∀ j, x₁.regs ((wrapSubroutine B mScr hmB hmS emitOp P).initParams j) =
      Fin.append params ![Lc, Lf, w] j) : Fits w Lc := by
  have h : x₁.regs (subLcReg r_ds qTab mScr) = Lc := wrapPar_aux_eq hpar 0
  exact h ▸ hx₁.1 _

/-! ## §3. Allocation-Span and Prefix-Initialization Certificates -/

/-- `allocSpan` simulation for `wrapSubroutine`. -/
theorem sub_span_exec_wrap {F : MixedOpFamily} {r_ds k_init qTab mScr : ℕ}
    (B : BankSpec qTab) (hm7 : 7 ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (hstd : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base Lc Lf space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    (hw0 : B.w₀ ≤ w)
    (hfit_sp : Fits w (base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))))
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + B.tableWords Lc Lf →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode Lc Lf P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + B.tableWords Lc Lf ∧
        y.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j)
    {x : Data (r_ds + subAuxCount qTab mScr)} (hx : x.Bounded w)
    (hfr : x.regs (subFrontierReg r_ds qTab mScr) = base)
    (hpar : ∀ j, x.regs (Fin.addCases (fun i => Fin.castAdd _ (P.initParams i))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] j) =
      Fin.append params ![Lc, Lf, w] j) :
    ∃ x₁, ExecWithin w (wrapAllocSpanBody B mScr hm7 P.allocSpan P.frontierReg P.baseReg)
        x x₁ (bankSpanTime qTab + spanTime + 6) ∧
      x₁.mem = x.mem ∧ x₁.regs (subBaseReg r_ds qTab mScr) = base ∧
      x₁.regs (subFrontierReg r_ds qTab mScr) =
        base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf)) ∧
      ∀ j, x₁.regs (Fin.addCases (fun i => Fin.castAdd _ (P.initParams i))
        ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] j) =
        Fin.append params ![Lc, Lf, w] j := by
  have hP (i) : x.regs (Fin.castAdd _ (P.initParams i)) = params i := by
    simpa only [Fin.addCases_left, Fin.append_left] using hpar (Fin.castAdd 3 i)
  obtain ⟨y, hy, hm, hb, hf, hyl, hyf, hyw, hyp⟩ := wrapAllocSpanBody_execWithin B hm7 P hstd
    hpar_fr hw0 hfit_sp hx hfr (wrapPar_aux_eq hpar 0) (wrapPar_aux_eq hpar 1) hP hspan
  refine ⟨y, hy, hm, hb, hf, Fin.addCases (fun i => by
      simpa only [Fin.addCases_left, Fin.append_left] using hyp i) (fun b => ?_)⟩
  rw [Fin.addCases_right, Fin.append_right]
  fin_cases b
  · exact hyl
  · exact hyf
  · exact hyw.trans (wrapPar_aux_eq hpar 2)

/-- `allocSpan` simulation for `wrapSubroutineFullWord`. -/
theorem sub_span_exec_fw {F : MixedOpFamily} {r_ds k_init qTab mScr : ℕ}
    (B : BankSpec qTab) (hm7 : 7 ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (hstd : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    (hw0 : B.w₀ ≤ w)
    (hfit_sp : Fits w (base + (B.tableWords 0 w + max space0 (B.scrWords 0 w))))
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + B.tableWords 0 w →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode 0 w P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + B.tableWords 0 w ∧
        y.regs P.frontierReg = base + B.tableWords 0 w + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j)
    {x : Data (r_ds + subAuxCount qTab mScr)} (hx : x.Bounded w)
    (hfr : x.regs (subFrontierReg r_ds qTab mScr) = base)
    (hpar : ∀ j, x.regs (Fin.castAdd (subAuxCount qTab mScr) (P.initParams j)) = params j) :
    ∃ x₁, ExecWithin w (.seq (initFullWordParamsCode r_ds qTab mScr)
          (wrapAllocSpanBody B mScr hm7 P.allocSpan P.frontierReg P.baseReg))
        x x₁ (bankSpanTime qTab + spanTime + 9) ∧
      x₁.mem = x.mem ∧ x₁.regs (subBaseReg r_ds qTab mScr) = base ∧
      x₁.regs (subFrontierReg r_ds qTab mScr) =
        base + (B.tableWords 0 w + max space0 (B.scrWords 0 w)) ∧
      ∀ j, x₁.regs (Fin.castAdd (subAuxCount qTab mScr) (P.initParams j)) = params j := by
  obtain ⟨x0, hx0, hm0, h0l, h0f, _, h0p⟩ := initFullWordParamsCode_execWithin (r_ds := r_ds)
    (qTab := qTab) (mScr := mScr) (w := w) x
  obtain ⟨y, hy, hym, hyb, hyf, _, _, _, hyp⟩ := wrapAllocSpanBody_execWithin B hm7 P hstd hpar_fr
    hw0 hfit_sp (hx0.bounded hx)
    ((h0p _ (by grind [Fin.ext_iff]) (by grind [Fin.ext_iff]) (by grind [Fin.ext_iff])).trans hfr)
    h0l h0f (fun j => (h0p _ (by grind [Fin.ext_iff]) (by grind [Fin.ext_iff])
      (by grind [Fin.ext_iff])).trans (hpar j)) hspan
  exact ⟨y, (hx0.seq hy).mono (by omega), hym.trans hm0, hyb, hyf, hyp⟩

/-- Prefix initialization certificate for `wrapSubroutine`. -/
theorem mixed_wrap_initPrefix {F : MixedOpFamily} {qTab nScr K₀ aMax w₀
    r_ds k_init mScr : ℕ} (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base Lc Lf space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : L.B.w₀ ≤ w) (hprog : ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hfit_sp : Fits w (base + (L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf))))
    (hx₁ : x₁.Bounded w)
    (hb : x₁.regs (wrapSubroutine L.B mScr hmB hmS L.emitOp P).baseReg = base)
    (hfr : x₁.regs (wrapSubroutine L.B mScr hmB hmS L.emitOp P).frontierReg =
      base + (L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf)))
    (hpar : ∀ j, x₁.regs ((wrapSubroutine L.B mScr hmB hmS L.emitOp P).initParams j) =
      Fin.append params ![Lc, Lf, w] j)
    (hz : ∀ a ∈ (Block.mk base (L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf))).footprint,
      x₁.mem a = 0)
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + L.B.tableWords Lc Lf →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode Lc Lf P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + L.B.tableWords Lc Lf ∧
        y.regs P.frontierReg = base + L.B.tableWords Lc Lf + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j) :
    let space' := L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf)
    ∃ y₄, ExecWithin w (wrapInitPrefixBody L.B mScr hmB P.allocSpan P.frontierReg) x₁
        (embedData (subAuxRegs L.B mScr base space' w Lc Lf) y₄)
        (L.B.buildTime Lc Lf + bankSpanTime qTab + spanTime + mScr + 1) ∧
      (L.B.bank base w Lc Lf).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + L.B.tableWords Lc Lf ∧
      y₄.regs P.frontierReg = base + L.B.tableWords Lc Lf + space0 ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk (base + L.B.tableWords Lc Lf) space0).footprint, y₄.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x₁.mem y₄.mem := by
  obtain ⟨y₄, hy₄, hrep, hbd, hb', hf', hp', hzy, hmod⟩ := wrapInitPrefix_execWithin L.B hmB P
    halloc hpar_fr hw0 hprog hfit_sp hx₁ hb hfr (wrapPar_aux_eq hpar 0) (wrapPar_aux_eq hpar 1)
    (wrapPar_aux_eq hpar 2)
    (fun j => by
      simpa only [wrapSubroutine, Fin.addCases_left, Fin.append_left] using hpar (Fin.castAdd 3 j))
    (fun a h1 h2 => hz a (Block.mem_footprint.mpr ⟨h1, h2⟩)) hspan
  refine ⟨y₄, hy₄, hrep, hbd, hb', hf', hp', fun a ha => ?_, hmod⟩
  simp only [Block.mem_footprint, Block.Owns] at ha
  exact hzy a ha.1 (by omega)

/-- Prefix initialization certificate for `wrapSubroutineFullWord`. -/
theorem fw_initPrefix_core {F : MixedOpFamily} {r_ds k_init qTab nScr mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfit_sp : Fits w (base + (B.tableWords 0 w + max space0 (B.scrWords 0 w))))
    (hx₁ : x₁.Bounded w)
    (hb : x₁.regs (wrapSubroutineFullWord B mScr hmB hmS emitOp P).baseReg = base)
    (hfr : x₁.regs (wrapSubroutineFullWord B mScr hmB hmS emitOp P).frontierReg =
      base + (B.tableWords 0 w + max space0 (B.scrWords 0 w)))
    (hpar : ∀ j, x₁.regs
      ((wrapSubroutineFullWord B mScr hmB hmS emitOp P).initParams j) = params j)
    (hz : ∀ a ∈ (Block.mk base (B.tableWords 0 w + max space0 (B.scrWords 0 w))).footprint,
      x₁.mem a = 0)
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + B.tableWords 0 w →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode 0 w P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + B.tableWords 0 w ∧
        y.regs P.frontierReg = base + B.tableWords 0 w + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j) :
    let space' := B.tableWords 0 w + max space0 (B.scrWords 0 w)
    ∃ x0 y₄, ExecWithin w (initFullWordParamsCode r_ds qTab mScr) x₁ x0 3 ∧
      x0.mem = x₁.mem ∧
      ExecWithin w (wrapInitPrefixBody B mScr hmB P.allocSpan P.frontierReg) x0
        (embedData (subAuxRegs B mScr base space' w 0 w) y₄)
        (B.buildTime 0 w + bankSpanTime qTab + spanTime + mScr + 1) ∧
      (B.bank base w 0 w).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + B.tableWords 0 w ∧
      y₄.regs P.frontierReg = base + B.tableWords 0 w + space0 ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk (base + B.tableWords 0 w) space0).footprint, y₄.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x0.mem y₄.mem := by
  obtain ⟨x0, hx0, hm0, h0l, h0f, h0w, h0p⟩ := initFullWordParamsCode_execWithin
    (r_ds := r_ds) (qTab := qTab) (mScr := mScr) (w := w) x₁
  obtain ⟨y₄, hy₄, hrep, hbd, hyb, hyf, hyp, hzy, hmod⟩ := wrapInitPrefix_execWithin B hmB P halloc
    hpar_fr hw0 hprog hfit_sp (hx0.bounded hx₁)
    ((h0p _ (by grind [Fin.ext_iff]) (by grind [Fin.ext_iff]) (by grind [Fin.ext_iff])).trans hb)
    ((h0p _ (by grind [Fin.ext_iff]) (by grind [Fin.ext_iff]) (by grind [Fin.ext_iff])).trans hfr)
    h0l h0f h0w (fun j => (h0p _ (by grind [Fin.ext_iff]) (by grind [Fin.ext_iff])
      (by grind [Fin.ext_iff])).trans (hpar j))
    (fun a h1 h2 => (congrFun hm0 a).trans (hz a (Block.mem_footprint.mpr ⟨h1, h2⟩))) hspan
  refine ⟨x0, y₄, hx0, hm0, hy₄, hrep, hbd, hyb, hyf, hyp, fun a ha => ?_, hmod⟩
  simp only [Block.mem_footprint, Block.Owns] at ha
  exact hzy a ha.1 (by omega)

/-! ## §4. Lowering Contexts and Bank Admissibility -/

/-- Lowering context construction for fixed-capacity `(Lc, Lf)` table elimination. -/
theorem exists_mixed_lower_ctx (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (qTab nScr K₀ aMax cMax w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ aMax w₀)
      (mScr C_bd wMin : ℕ) (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr),
      (¬P.allocSpan.ReadsWidth →
        ¬(wrapSubroutine L.B mScr hmB hmS L.emitOp P).allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth →
        ¬(wrapSubroutine L.B mScr hmB hmS L.emitOp P).initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth →
        ¬(wrapSubroutine L.B mScr hmB hmS L.emitOp P).code.ReadsWidth) ∧
      (∀ Lc Lf, L.B.tableWords Lc Lf ≤ L.B.extraWords Lc Lf ∧
        ((L.B.extraWords Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 4 : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lf : ℕ}, max (aMax * Lf) wMin ≤ w →
        max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧
          (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_lower F hε 4
  refine ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS,
    fun ha hr => ?_, fun ha hi hr => ?_,
    fun hc => compileMixedSubCode_not_readsWidth hmS L.hnw hc, hbd, fun haw =>
      let ⟨haw', hw0B, hprog, hLf⟩ := hpar haw
      ⟨haw', hw0B, hprog, hLf.trans_lt Nat.lt_two_pow_self⟩⟩
  · simp only [wrapSubroutine, wrapAllocSpanBody, Code.ReadsWidth] at hr
    rcases hr with hr | hr | hr | hr | hr | (hr | hr) | hr <;>
      first
      | exact bankSpanCode_not_readsWidth _ _ _ _ _ _ hr
      | exact toBaseCode_not_readsWidth ha ((Code.readsWidth_rename _ _).mp hr)
      | cases hr
  · simp only [wrapSubroutine, wrapInitPrefixBody, Code.ReadsWidth] at hr
    rcases hr with (hr | hr | hr | hr | hr) | hr <;>
      first
      | exact buildBankCode_not_readsWidth L.B _ _ _ _ _ _ hr
      | exact bankSpanCode_not_readsWidth _ _ _ _ _ _ hr
      | exact toBaseCode_not_readsWidth ha ((Code.readsWidth_rename _ _).mp hr)
      | exact clearRangeCode_not_readsWidth _ _ _ hr
      | exact compileMixedSubCode_not_readsWidth hmS L.hnw hi hr
      | cases hr

/-- Lowering context construction for full-word `L = w` table elimination. -/
theorem exists_fw_lower_ctx (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (qTab nScr K₀ w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ 1 w₀)
      (mScr C_bd wMin : ℕ) (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr),
      (¬P.code.ReadsWidth →
        ¬(wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P).code.ReadsWidth) ∧
      (∀ w, L.B.tableWords 0 w ≤ L.B.extraWords 0 w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((L.B.extraWords 0 w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((L.B.buildTime 0 w + bankSpanTime qTab + mScr + 4 : ℕ) : ℝ) ≤
          (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w : ℕ}, wMin ≤ w →
        w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, _, hmS, _, htab, hbd_log, hbounds⟩ :=
    exists_fw_lower F hfull Cw hδ 4
  exact ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hmS,
    fun hc => compileMixedSubCode_not_readsWidth hmS L.hnw hc, htab, hbd_log, hbounds⟩

private theorem bank_cap_fit_ok {qTab : ℕ} (B : BankSpec qTab) {w base space0 Lc Lf : ℕ}
    (hfit : Fits w (base + space0 + B.extraWords Lc Lf)) :
    (∀ t, B.cMax * (B.cap Lc Lf t + 1) ≤ w) ∧
      Fits w (base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))) ∧
      (B.bank base w Lc Lf).Ok w := by
  have hcap : ∀ t, B.cMax * (B.cap Lc Lf t + 1) ≤ w := fun t =>
    (B.cMax_mul_cap_add_one_lt_of_fits_scr
      (hfit.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))) t).le
  have hsp : Fits w (base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))) :=
    hfit.of_le (by
      dsimp only [BankSpec.extraWords]
      omega)
  exact ⟨hcap, hsp, B.bank_ok base w Lc Lf (by fits) hcap⟩

/-- Derive fixed-capacity word-width and bank validity obligations from `Fits` headroom. -/
theorem mixed_setup_ok {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ : ℕ}
    {L : MixedSubLower F qTab nScr K₀ aMax w₀} {wMin w base space0 Lc Lf : ℕ}
    (hbounds : ∀ {w Lf : ℕ}, max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hfit : Fits w (base + space0 + L.B.extraWords Lc Lf)) :
    max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧
      Fits w Lf ∧ (∀ t, L.B.cMax * (L.B.cap Lc Lf t + 1) ≤ w) ∧
      Fits w (base + (L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf))) ∧
      (L.B.bank base w Lc Lf).Ok w :=
  let ⟨haw, hw0, hprog, hflf⟩ := hbounds haw'
  let ⟨hcap, hsp, hok⟩ := bank_cap_fit_ok L.B hfit
  ⟨haw, hw0, hprog, hflf, hcap, hsp, hok⟩

/-- Derive full-word `L = w` word-width and bank validity obligations from `Fits` headroom. -/
theorem fw_setup_ok {F : MixedOpFamily} {qTab nScr K₀ w₀ : ℕ}
    {L : MixedSubLower F qTab nScr K₀ 1 w₀} {wMin w base space0 : ℕ}
    (hbounds : ∀ {w : ℕ}, wMin ≤ w →
      w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hwm : wMin ≤ w)
    (hfit : Fits w (base + space0 + L.B.extraWords 0 w)) :
    w₀ ≤ w ∧ L.B.w₀ ≤ w ∧
      (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ (∀ t, L.B.cMax * (L.B.cap 0 w t + 1) ≤ w) ∧
      Fits w (base + (L.B.tableWords 0 w + max space0 (L.B.scrWords 0 w))) ∧
      (L.B.bank base w 0 w).Ok w :=
  let ⟨hw0', hw0, hprog⟩ := hbounds hwm
  let ⟨hcap, hsp, hok⟩ := bank_cap_fit_ok L.B hfit
  ⟨hw0', hw0, hprog, hcap, hsp, hok⟩

/-- Combine `ENNReal` setup-time bounds from an integer component inequality. -/
theorem rand_setup_time_le {a b c d K : ℕ} {s : ℝ≥0∞} (h : a ≤ b + c + d) :
    (a : ℝ≥0∞) + (K : ℝ≥0∞) * s ≤ (K : ℝ≥0∞) * s + b + c + d := by
  rw [add_comm (a : ℝ≥0∞) _]
  simpa only [add_assoc, Nat.cast_add] using add_le_add_right (Nat.cast_le (α := ℝ≥0∞).mpr h) _

end Cslib.DataStructure.WordRAM.FourRussians
