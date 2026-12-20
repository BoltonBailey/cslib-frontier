/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.ConfigurationReader
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SaksZhou.Base

/-!
# Fair-coin configuration reader, framed input, and table tests

Consolidated tests for fair-coin compact configuration readers, framed-input count blocks, and
table emission.
-/

set_option linter.privateModule false

/-! ## Fair-coin compact-reader tests -/
namespace Section_FairCoinConfigurationReader
namespace CslibFrontierTests.FairCoinConfigurationReader

open Cslib.Turing Turing MultiTapeTM Cslib.ForMathlib.Matrix
open MultiTapeNTM.ConfigurationGraph MultiTapePTM.ConfigurationGraph

/-- With `different = true`, output the coin; otherwise both branches output true. -/
private def machine (different : Bool) : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ _ _ _ bit :=
    .step
      { inputTape := 0
        workTapes := Fin.elim0
        output := some (if different then bit else true)
        state := none }
      Empty.elim Empty.elim

private def stopped (input : List Bool) (bit : Bool) : FiniteCfg 0 Bool Unit :=
  ⟨input, none, 1, Fin.elim0, [bit]⟩

private theorem viewCoinStep_start (different bit : Bool) (input : List Bool) :
    (machine different).viewCoinStep ((machine different).toNTM.initView input) bit =
      stopped input (if different then bit else true) := by
  cases different <;> cases bit <;>
    simp [MultiTapePTM.viewCoinStep, machine, MultiTapePTM.withCoin, MultiTapeMachine.toTM,
      MultiTapeMachine.Action.emptyOracleEquiv,
      MultiTapeNTM.initView, MultiTapePTM.toNTM, MultiTapePTM.branches, MultiTapeMachine.toNTM,
      FiniteCfg.init, FiniteCfg.step, FiniteCfg.summarizeOutput, MultiTapeNTM.outputClass,
      stopped, funext_iff]

private theorem stopped_injective (input : List Bool) : Function.Injective (stopped input) := by
  intro a b h
  have ho := congrArg FiniteCfg.output h
  simpa only [stopped, List.cons.injEq, and_true] using ho

private theorem stopped_ne_start (different bit : Bool) (input : List Bool) :
    stopped input bit ≠ (machine different).toNTM.initView input := by
  intro h
  have hs := congrArg FiniteCfg.state h
  cases hs

private abbrev radixFor (input : List Bool) : ℕ := radix (radixExponent Unit 0) input.length

private noncomputable def readCount (different : Bool) (input : List Bool)
    (x y : FiniteCfg 0 Bool Unit) : ℕ :=
  coinCountWithSymbol (machine different) (radixFor input) input.length
    (vertexID (radixFor input) x) (vertexID (radixFor input) y)
    input[queryIndex (k := 0) (radixFor input) (vertexID (radixFor input) x)]?

private noncomputable def readLiveCount (different : Bool) (input : List Bool)
    (x y : FiniteCfg 0 Bool Unit) : ℕ :=
  liveCoinCountWithSymbol (machine different) (radixFor input) input.length
    (vertexID (radixFor input) x) (vertexID (radixFor input) y)
    input[queryIndex (k := 0) (radixFor input) (vertexID (radixFor input) x)]?

private theorem reader_counts (different : Bool) (input : List Bool) :
    readCount different input ((machine different).toNTM.initView input) (stopped input true) =
        (if different then 1 else 2) ∧
      readCount different input ((machine different).toNTM.initView input)
        ((machine different).toNTM.initView input) = 0 ∧
      readCount different input (stopped input true) (stopped input true) = 2 ∧
      readLiveCount different input (stopped input true) (stopped input true) = 0 := by
  classical
  have hs := MultiTapeNTM.runsInSpace_zero_tapes (machine different).toNTM input 0
  obtain ⟨V, hreach, hclosed, _⟩ := (machine different).exists_finset_reachable hs
  have hinit : (machine different).toNTM.initView input ∈ V := (hreach _).mpr .refl
  have hstop : stopped input true ∈ V := by
    have h := hclosed _ hinit true
    simp only [viewCoinStep_start, ite_self] at h
    exact h
  let x : V := ⟨(machine different).toNTM.initView input, hinit⟩
  let y : V := ⟨stopped input true, hstop⟩
  have hV v hv := (hreach v).mp hv
  have hspace : (machine different).toNTM.RunsInSpace input
      (0 * (Nat.log2 input.length + 1)) := by
    rw [Nat.zero_mul]
    exact hs
  have hxy := coinCountWithSymbol_eq_configMatrix_of_reachable (R := ℕ)
    (machine different) 0 hspace hV x y
  have hxx := coinCountWithSymbol_eq_configMatrix_of_reachable (R := ℕ)
    (machine different) 0 hspace hV x x
  have hyy := coinCountWithSymbol_eq_configMatrix_of_reachable (R := ℕ)
    (machine different) 0 hspace hV y y
  have hlyy := liveCoinCountWithSymbol_eq_liveConfigMatrix_of_reachable (R := ℕ)
    (machine different) 0 hspace hV y y
  change readCount different input _ _ = _ at hxy hxx hyy
  change readLiveCount different input _ _ = _ at hlyy
  rw [hxy, hxx, hyy, hlyy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [MultiTapePTM.configMatrix, coinStepMatrix, Fintype.sum_bool, x, y,
      viewCoinStep_start, (stopped_injective input).eq_iff]
    cases different <;> decide
  · simp [MultiTapePTM.configMatrix, coinStepMatrix, x, viewCoinStep_start,
      stopped_ne_start]
  · simp [MultiTapePTM.configMatrix, coinStepMatrix, MultiTapePTM.viewCoinStep, y, stopped]
  · simp [MultiTapePTM.liveConfigMatrix, liveCoinStepMatrix, y, stopped]

-- The actual encoded reader sees one coin edge, including on the empty input boundary.
example : readCount true [] ((machine true).toNTM.initView []) (stopped [] true) = 1 :=
  (reader_counts true []).1

-- Coincident successor branches contribute two, rather than one Boolean adjacency edge.
example : readCount false [true, false] ((machine false).toNTM.initView [true, false])
    (stopped [true, false] true) = 2 := (reader_counts false [true, false]).1

-- There is no transition back to the initial running view.
example (input : List Bool) :
    readCount true input ((machine true).toNTM.initView input)
      ((machine true).toNTM.initView input) = 0 := (reader_counts true input).2.1

-- Halting is absorbing in the count matrix and has zero outgoing weight in the live matrix.
example : readCount true [] (stopped [] true) (stopped [] true) = 2 ∧
    readLiveCount true [] (stopped [] true) (stopped [] true) = 0 :=
  (reader_counts true []).2.2

-- Out-of-box IDs cannot create a spurious transition for either supplied input symbol.
example (B n v : ℕ) (symbol : Option Bool) :
    coinCountWithSymbol (machine true) B n (vertexBound (k := 0) B) v symbol = 0 :=
  coinCountWithSymbol_eq_zero_of_source_ge _ (le_refl _) _

example (B n u : ℕ) (symbol : Option Bool) :
    coinCountWithSymbol (machine true) B n u (vertexBound (k := 0) B) symbol = 0 :=
  coinCountWithSymbol_eq_zero_of_target_ge _ (le_refl _) _

/-- The runtime query stores only its radix, input length, two IDs, and one supplied symbol. -/
private abbrev encQuery : ℕ × ℕ × ℕ × ℕ × Option Bool ↪ List Bool :=
  encProd encNat (encProd encNat (encProd encNat (encProd encNat (encSilentOption encBool))))

open ComputableInSpaceWithOutput in
-- A concrete query on its exact binary argument encoding has a native linear-space certificate.
example : ComputableInSpaceWithOutput
    (fun a : ℕ × ℕ × ℕ × ℕ × Option Bool =>
      liveCoinCountWithSymbol (machine true) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    encQuery encNat (fun a => (encQuery a).length) := by
  have hr₁ := snd encNat
    (encProd encNat (encProd encNat (encProd encNat (encSilentOption encBool))))
  have hr₂ := budget_comp_linear (snd _ _) hr₁
  have hr₃ := budget_comp_linear (snd _ _) hr₂
  exact liveCoinCountWithSymbol_budget (machine true) (fst _ _)
    (budget_comp_linear (fst _ _) hr₁) (budget_comp_linear (fst _ _) hr₂)
    (budget_comp_linear (fst _ _) hr₃) (budget_comp_linear (snd _ _) hr₃)

end CslibFrontierTests.FairCoinConfigurationReader
end Section_FairCoinConfigurationReader

/-! ## Fair-coin count blocks on actual framed inputs -/
namespace Section_FairCoinInput
namespace CslibFrontierTests.FairCoinInput

open Cslib.Turing Turing MultiTapeTM Cslib.ForMathlib.Matrix CounterProgram Instr Expr
open MultiTapeNTM.ConfigurationGraph MultiTapePTM.ConfigurationGraph

private def symbolProgram : CounterProgram where
  code := readSymbolCode 0 2 5 (reg 0) (reg 1) ++ [halt []]
  registers := 3

-- The first original true bit is read from its data cell, not from a frame marker.
example : symbolProgram.ReachesOut (delimit [true, false]) (symbolProgram.Active 2)
    ⟨0, [2, 0, 0]⟩ ⟨5, [2, 0, 2]⟩ [] := by
  have hcode : symbolProgram.CodeAt 0 (readSymbolCode 0 2 5 (reg 0) (reg 1)) :=
    codeAt_of_code_eq (pre := []) (post := [halt []]) rfl
  simpa [symbolCode] using reachesOut_readSymbolCode (w := [true, false])
    (regs := [2, 0, 0]) hcode rfl (by simp)

-- The second data cell is false, whose ternary code is one.
example : symbolProgram.ReachesOut (delimit [true, false]) (symbolProgram.Active 2)
    ⟨0, [2, 1, 0]⟩ ⟨5, [2, 1, 1]⟩ [] := by
  have hcode : symbolProgram.CodeAt 0 (readSymbolCode 0 2 5 (reg 0) (reg 1)) :=
    codeAt_of_code_eq (pre := []) (post := [halt []]) rfl
  simpa [symbolCode] using reachesOut_readSymbolCode (w := [true, false])
    (regs := [2, 1, 0]) hcode rfl (by simp)

-- An index at the original length returns no symbol, despite the trailing frame marker.
example : symbolProgram.ReachesOut (delimit [true, false]) (symbolProgram.Active 2)
    ⟨0, [2, 2, 1]⟩ ⟨5, [2, 2, 0]⟩ [] := by
  have hcode : symbolProgram.CodeAt 0 (readSymbolCode 0 2 5 (reg 0) (reg 1)) :=
    codeAt_of_code_eq (pre := []) (post := [halt []]) rfl
  simpa [symbolCode] using reachesOut_readSymbolCode (w := [true, false])
    (regs := [2, 2, 1]) hcode rfl (by simp)

-- Empty original input also returns no symbol and overwrites stale scratch data.
example : symbolProgram.ReachesOut (delimit []) (symbolProgram.Active 2)
    ⟨0, [0, 0, 2]⟩ ⟨5, [0, 0, 0]⟩ [] := by
  have hcode : symbolProgram.CodeAt 0 (readSymbolCode 0 2 5 (reg 0) (reg 1)) :=
    codeAt_of_code_eq (pre := []) (post := [halt []]) rfl
  simpa [symbolCode] using reachesOut_readSymbolCode (w := [])
    (regs := [0, 0, 2]) hcode rfl (by simp)

/-- A true input symbol enables acceptance. When `different` is true, only the true coin accepts;
otherwise both coins accept. A false or absent input symbol always emits false. -/
private def machine (different : Bool) : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ symbol _ _ bit :=
    .step
      { inputTape := 0
        workTapes := Fin.elim0
        output := some (symbol.getD false && (if different then bit else true))
        state := none }
      Empty.elim Empty.elim

private def running (input : Bool) : FiniteCfg 0 Bool Unit :=
  ⟨[input], some (), 1, Fin.elim0, []⟩

private def stopped (input output : Bool) : FiniteCfg 0 Bool Unit :=
  ⟨[input], none, 1, Fin.elim0, [output]⟩

private theorem viewCoinStep_running (different input bit : Bool) :
    (machine different).viewCoinStep (running input) bit =
      stopped input (input && (if different then bit else true)) := by
  cases different <;> cases input <;> cases bit <;>
    simp [MultiTapePTM.viewCoinStep, running, FiniteCfg.inputSymbol_eq_getD, machine,
      MultiTapePTM.withCoin, MultiTapeMachine.toTM, MultiTapeMachine.Action.emptyOracleEquiv,
      FiniteCfg.step, FiniteCfg.summarizeOutput, MultiTapeNTM.outputClass, stopped, funext_iff]

private theorem stopped_injective (input : Bool) : Function.Injective (stopped input) := by
  intro a b h
  have ho := congrArg FiniteCfg.output h
  simpa only [stopped, List.cons.injEq, and_true] using ho

private theorem fits_three (v : FiniteCfg 0 Bool Unit) (hinput : v.input.length = 1) :
    Fits 3 (registers v) := by
  intro i
  cases i with
  | inputPos =>
    change v.inputPos.val < 3
    simpa only [hinput] using v.inputPos.isLt
  | control =>
    have h : stateCode v.state < 2 := (Fintype.equivFin (Option Unit) v.state).isLt
    exact h.trans_le (by decide)
  | output => exact outputCode_lt _
  | head i => exact Fin.elim0 i
  | left i => exact Fin.elim0 i
  | right i => exact Fin.elim0 i

private theorem count_input (different input : Bool) :
    coinCountWithSymbol (machine different) 3 1
      (vertexID 3 (running input)) (vertexID 3 (stopped input true))
      [input][queryIndex (k := 0) 3 (vertexID 3 (running input))]? =
        if input then (if different then 1 else 2) else 0 := by
  have hcoin (bit : Bool) := edgeWithSymbol_withCoin_iff (machine different)
    (a := running input) (b := stopped input true) rfl
    (by simp [running, MultiTapeNTM.outputClass])
    (by simp [stopped, MultiTapeNTM.outputClass])
    (fits_three _ rfl) (fits_three _ rfl) bit
  simp only [viewCoinStep_running, (stopped_injective input).eq_iff] at hcoin
  have hfalse := hcoin false
  have htrue := hcoin true
  rw [coinCountWithSymbol]
  cases input <;> cases different <;> simp_all [running]

-- At precision four, the same two compact IDs have numerator zero, eight or sixteen
-- according to the input bit and whether the two coin transitions coincide.
example (different input : Bool) :
    saksZhouBaseCounts (machine different) 4 3 [input]
      ⟨_, vertexID_lt (fits_three (running input) rfl)⟩
      ⟨_, vertexID_lt (fits_three (stopped input true) rfl)⟩ =
        if input then (if different then 8 else 16) else 0 := by
  simp only [saksZhouBaseCounts, List.length_singleton, count_input]
  cases input <;> cases different <;> decide

private noncomputable def source : ℕ := vertexID 3 (running true)

private noncomputable def target : ℕ := vertexID 3 (stopped true true)

-- The original bit is not part of the compact ID; all runs below use these same two IDs.
example (input : Bool) : vertexID 3 (running input) = source ∧
    vertexID 3 (stopped input true) = target := ⟨rfl, rfl⟩

private theorem count_program (different input : Bool) :
    (coinCountProgram (machine different) 1).ReachesOut (delimit [input])
      ((coinCountProgram (machine different) 1).Active 27)
      ⟨0, [1, source, target, 0]⟩
      ⟨6, [1, source, target, if input then (if different then 1 else 2) else 0]⟩ [] := by
  have hbox : vertexBound (k := 0) 3 = 27 := by decide
  have hu : source < 27 := by
    simpa only [source, hbox] using vertexID_lt (fits_three (running true) rfl)
  have hv : target < 27 := by
    simpa only [target, hbox] using vertexID_lt (fits_three (stopped true true) rfl)
  have hbound : ∀ r ∈ [1, source, target, 0], r ≤ 27 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hr := reachesOut_coinCountProgram (machine different) (D := 1) (w := [input])
    hbound (by decide : 2 ≤ 27)
  have hc : coinCountWithSymbol (machine different) (radix 1 [input].length) [input].length
      source target [input][queryIndex (k := 0) (radix 1 [input].length) source]? =
      if input then (if different then 1 else 2) else 0 := count_input different input
  rw [hc] at hr
  simpa only [List.length_singleton] using hr

-- One accepting coin on the true input: the actual framed input reaches a count of one.
example : (coinCountProgram (machine true) 1).ReachesOut (delimit [true])
    ((coinCountProgram (machine true) 1).Active 27)
    ⟨0, [1, source, target, 0]⟩ ⟨6, [1, source, target, 1]⟩ [] := count_program true true

-- Changing only that input bit to false changes the count to zero.
example : (coinCountProgram (machine true) 1).ReachesOut (delimit [false])
    ((coinCountProgram (machine true) 1).Active 27)
    ⟨0, [1, source, target, 0]⟩ ⟨6, [1, source, target, 0]⟩ [] := count_program true false

-- Coincident accepting successors retain multiplicity two in the register result.
example : (coinCountProgram (machine false) 1).ReachesOut (delimit [true])
    ((coinCountProgram (machine false) 1).Active 27)
    ⟨0, [1, source, target, 0]⟩ ⟨6, [1, source, target, 2]⟩ [] := count_program false true

-- The returned label is an actual halt of the concrete program.
example (different : Bool) : (coinCountProgram (machine different) 1).instr 6 = halt [] := rfl

end CslibFrontierTests.FairCoinInput
end Section_FairCoinInput

/-! ## Initialized fair-coin table runs -/
namespace Section_FairCoinTable
namespace CslibFrontierTests.FairCoinTable

open Cslib.Turing Turing MultiTapeTM Cslib.ForMathlib.Matrix CounterProgram Instr
open MultiTapeNTM.ConfigurationGraph MultiTapePTM.ConfigurationGraph

private def machine (different : Bool) : MultiTapePTM 0 Bool Unit where
  initial := ()
  tr _ symbol _ _ bit :=
    .step
      { inputTape := 0
        workTapes := Fin.elim0
        output := some (symbol.getD false && (if different then bit else true))
        state := none }
      Empty.elim Empty.elim

private def running (input : Bool) : FiniteCfg 0 Bool Unit :=
  ⟨[input], some (), 1, Fin.elim0, []⟩

private def stopped (input output : Bool) : FiniteCfg 0 Bool Unit :=
  ⟨[input], none, 1, Fin.elim0, [output]⟩

private theorem viewCoinStep_running (different input bit : Bool) :
    (machine different).viewCoinStep (running input) bit =
      stopped input (input && (if different then bit else true)) := by
  cases different <;> cases input <;> cases bit <;>
    simp [MultiTapePTM.viewCoinStep, running, FiniteCfg.inputSymbol_eq_getD, machine,
      MultiTapePTM.withCoin, MultiTapeMachine.toTM, MultiTapeMachine.Action.emptyOracleEquiv,
      FiniteCfg.step, FiniteCfg.summarizeOutput, MultiTapeNTM.outputClass, stopped, funext_iff]

private theorem stopped_injective (input : Bool) : Function.Injective (stopped input) := by
  intro a b h
  have ho := congrArg FiniteCfg.output h
  simpa only [stopped, List.cons.injEq, and_true] using ho

private theorem fits_three (v : FiniteCfg 0 Bool Unit) (hinput : v.input.length = 1) :
    Fits 3 (registers v) := by
  intro i
  cases i with
  | inputPos =>
    change v.inputPos.val < 3
    simpa only [hinput] using v.inputPos.isLt
  | control =>
    have h : stateCode v.state < 2 := (Fintype.equivFin (Option Unit) v.state).isLt
    exact h.trans_le (by decide)
  | output => exact outputCode_lt _
  | head i => exact Fin.elim0 i
  | left i => exact Fin.elim0 i
  | right i => exact Fin.elim0 i

private noncomputable def source : ℕ := vertexID 3 (running true)

private noncomputable def target : ℕ := vertexID 3 (stopped true true)

private noncomputable def address : ℕ := 2 * (source * 27 + target)

-- Input symbols are absent from the compact IDs, so all runs use the same table address.
example (input : Bool) : vertexID 3 (running input) = source ∧
    vertexID 3 (stopped input true) = target := ⟨rfl, rfl⟩

private theorem count_input (different input : Bool) :
    coinCountWithSymbol (machine different) 3 1 source target
      [input][queryIndex (k := 0) 3 source]? =
        if input then (if different then 1 else 2) else 0 := by
  change coinCountWithSymbol (machine different) 3 1
    (vertexID 3 (running input)) (vertexID 3 (stopped input true))
    [input][queryIndex (k := 0) 3 (vertexID 3 (running input))]? = _
  have hcoin (bit : Bool) := edgeWithSymbol_withCoin_iff (machine different)
    (a := running input) (b := stopped input true) rfl
    (by simp [running, MultiTapeNTM.outputClass])
    (by simp [stopped, MultiTapeNTM.outputClass])
    (fits_three _ rfl) (fits_three _ rfl) bit
  simp only [viewCoinStep_running, (stopped_injective input).eq_iff] at hcoin
  have hfalse := hcoin false
  have htrue := hcoin true
  rw [coinCountWithSymbol]
  cases input <;> cases different <;> simp_all [running]

private theorem table_bits (different input : Bool) :
    (coinTable (machine different) 1 [input]).getD address false = input ∧
      (coinTable (machine different) 1 [input]).getD (address + 1) false =
        (input && !different) := by
  have hbox : vertexBound (k := 0) 3 = 27 := by decide
  have hu : source < vertexBound (k := 0) 3 := vertexID_lt (fits_three (running true) rfl)
  have hv : target < vertexBound (k := 0) 3 := vertexID_lt (fits_three (stopped true true) rfl)
  let u : Fin (vertexBound (k := 0) (radix 1 [input].length)) := ⟨source, hu⟩
  let v : Fin (vertexBound (k := 0) (radix 1 [input].length)) := ⟨target, hv⟩
  have h0 := getD_coinTable (machine different) 1 [input] u v 0
  have h1 := getD_coinTable (machine different) 1 [input] u v 1
  change (coinTable (machine different) 1 [input]).getD
    (2 * (source * vertexBound (k := 0) 3 + target) + 0) false =
      decide (0 < coinCountWithSymbol (machine different) 3 1 source target
        [input][queryIndex (k := 0) 3 source]?) at h0
  change (coinTable (machine different) 1 [input]).getD
    (2 * (source * vertexBound (k := 0) 3 + target) + 1) false =
      decide (1 < coinCountWithSymbol (machine different) 3 1 source target
        [input][queryIndex (k := 0) 3 source]?) at h1
  rw [hbox, count_input] at h0 h1
  cases input <;> cases different <;> simp_all [address]

private theorem initialized_run (different input : Bool) :
    ∃ regs out, (coinTableProgram (machine different) 1).ReachesOut (delimit [input])
      ((coinTableProgram (machine different) 1).Active 27)
      ⟨0, [0, 0, 0, 0]⟩ ⟨22, regs⟩ out ∧
      out.length = 1458 ∧ out.getD address false = input ∧
      out.getD (address + 1) false = (input && !different) := by
  obtain ⟨regs, hr, _⟩ := reachesOut_coinTableProgram (machine different) 1 [input]
    (S := 27) (by simp) (by change 27 ≤ 27; rfl) (by decide)
  exact ⟨regs, coinTable (machine different) 1 [input], hr,
    by rw [length_coinTable]; change 2 * 27 ^ 2 = 1458; norm_num, (table_bits different input).1,
    (table_bits different input).2⟩

-- One accepting coin, with all parameters counted or enumerated from zero registers.
example : ∃ regs out, (coinTableProgram (machine true) 1).ReachesOut (delimit [true])
    ((coinTableProgram (machine true) 1).Active 27)
    ⟨0, [0, 0, 0, 0]⟩ ⟨22, regs⟩ out ∧
    out.length = 1458 ∧ out.getD address false = true ∧
    out.getD (address + 1) false = false := initialized_run true true

-- Changing just the original input bit changes the same table entry to count zero.
example : ∃ regs out, (coinTableProgram (machine true) 1).ReachesOut (delimit [false])
    ((coinTableProgram (machine true) 1).Active 27)
    ⟨0, [0, 0, 0, 0]⟩ ⟨22, regs⟩ out ∧
    out.length = 1458 ∧ out.getD address false = false ∧
    out.getD (address + 1) false = false := initialized_run true false

-- The same entry records two when the two coin successors coincide.
example : ∃ regs out, (coinTableProgram (machine false) 1).ReachesOut (delimit [true])
    ((coinTableProgram (machine false) 1).Active 27)
    ⟨0, [0, 0, 0, 0]⟩ ⟨22, regs⟩ out ∧
    out.length = 1458 ∧ out.getD address false = true ∧
    out.getD (address + 1) false = true := initialized_run false true

-- Empty original input still counts its marker correctly and emits all 8 × 8 entries.
example : ∃ regs out, (coinTableProgram (machine true) 1).ReachesOut (delimit [])
    ((coinTableProgram (machine true) 1).Active 8)
    ⟨0, [0, 0, 0, 0]⟩ ⟨22, regs⟩ out ∧ out.length = 128 := by
  obtain ⟨regs, hr, _⟩ := reachesOut_coinTableProgram (machine true) 1 []
    (S := 8) (by decide) (by decide) (by decide)
  exact ⟨regs, _, hr, by rw [length_coinTable]; decide⟩

-- Exponent zero produces a one-entry ambient box, with the count scratch still bounded by two.
example : ∃ regs out, (coinTableProgram (machine true) 0).ReachesOut (delimit [])
    ((coinTableProgram (machine true) 0).Active 2)
    ⟨0, [0, 0, 0, 0]⟩ ⟨22, regs⟩ out ∧ out.length = 2 := by
  obtain ⟨regs, hr, _⟩ := reachesOut_coinTableProgram (machine true) 0 []
    (S := 2) (by decide) (by decide) (by decide)
  exact ⟨regs, _, hr, by rw [length_coinTable]; decide⟩

-- The final label is a halt; the entire counted table is emitted before reaching it.
example (different : Bool) : (coinTableProgram (machine different) 1).instr 22 = halt [] := rfl

end CslibFrontierTests.FairCoinTable
end Section_FairCoinTable
