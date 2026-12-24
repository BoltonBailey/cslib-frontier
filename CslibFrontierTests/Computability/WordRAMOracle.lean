/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.Oracle

/-!
# Tests and concrete witnesses for Oracle Word-RAM

* **T1 (Embedding):** `IsOracleFree` embedding agrees two-way with `WordRAM.runRand` and
  deterministic `WordRAM.Runs` / `Executes` (`retConst_embeds_two_way`, `retConst_evals`).
* **T2 (Safety, slice overflow, packing bounds & marshalling clock):** faults cleanly on non-`w`-bit
  reply words, oversized reply lengths, `decodeRep = none`, and request/reply slice address
  overflow (`w = 2, base = 3, len = 2`); `FunctionOracleCodec.packed` tests malformed request
  truncation (`[3, 1]` and `[1]`) and `3`-bit replies at `w = 2`; successful calls charge
  `1 + reqLen + repLen` ticks (`reqLen` pre-query `.marshallingReq` ticks, `1` query tick, and
  `repLen` post-query `.marshallingRep` ticks).
* **T3 (Stateful packed `runOracle` query):** exercises `runOracle` with `ProbOracleComp.runWith`
  on a stateful handler, checking the observed operation and non-empty encoded request, handler
  state update, reply words written in RAM, and halted output.
* **T4 (Pre-query request-marshalling clock enforcement):** verifies on a `reqLen = 2 ^ w - 1`
  request (`w = 4`) that neither `runOracleWords` at `T = 2` nor `runOracle` at `T = 3` emits the
  query before tick `1 + reqLen` (leaving stateful oracle handlers untouched), that the call
  completes cleanly at `1 + reqLen + rep.length`, and exercises `isCostBounded_runOracleWords` and
  `isCostBounded_runOracle`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WordRAMOracle

open Cslib Cslib.WordRAM Cslib.Probability

/-! ### T1: Two-way `IsOracleFree` embedding with `runRand` and deterministic `Executes` -/

/-- Two-instruction base Word-RAM program returning `7`. -/
private def retConstBase : Program .standard 1 :=
  [.op (.const 0 7), .halt 0]

/-- Lifted oracle-free `OracleProgram` corresponding to `retConstBase`. -/
private def retConstOracle : OracleProgram .standard 1 Unit :=
  OracleProgram.ofProgram retConstBase

private theorem retConstOracle_isOracleFree : retConstOracle.IsOracleFree :=
  OracleProgram.ofProgram_isOracleFree retConstBase

private theorem retConstOracle_isRandFree : retConstOracle.IsRandFree := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  rcases List.mem_cons.mp hj with rfl | hj
  · trivial
  · rcases List.mem_singleton.mp hj with rfl; trivial

private theorem retConst_embeds_two_way :
    (∃ d, runOracle 4 retConstOracle 2 (.running (.init [])) = pure (OracleCfg.halted 7 d)) ↔
      ∃ n ≤ 2, Executes 4 retConstBase (.init []) 7 n := by
  have h := exists_data_runOracleWith_eq_pure_halted_iff_executes
    (doQuery := queryWithCodec (.packed 4))
    (w := 4) (T := 2) (s := .init []) (v := 7)
    retConstOracle_isOracleFree retConstOracle_isRandFree
  simpa [retConstOracle, runOracle, runOracleCodec] using h

private theorem retConst_evals :
    ∃ d, runOracle 4 retConstOracle 2 (.running (.init [])) = pure (OracleCfg.halted 7 d) := by
  refine retConst_embeds_two_way.mpr
    ⟨2, le_rfl, ⟨⟨1, (Data.init (r := 1) []).set 0 7⟩, 1, ?_, ?_, rfl⟩⟩
  · refine Relation.RelatesInSteps.tail _ _ _ _ (.refl _) ?_
    simp [Next, State.init, step, retConstBase, Op.eval, Data.put, Fits]
  · simp [step, retConstBase]

/-! ### T2: Clean faulting, slice overflow, packing bounds, and marshalling clock -/

private theorem finishOracleStep_faults_on_non_w_bit_word :
    finishOracleStep 4 (State.init (r := 2) []) 0 1 (some [16]) = .faulted := by
  simp [finishOracleStep, OracleReplyValid, Fits]

private theorem finishOracleStep_faults_on_length_overflow :
    finishOracleStep 1 (State.init (r := 2) []) 0 1 (some [0, 0]) = .faulted := by
  simp [finishOracleStep, OracleReplyValid, Fits]

private theorem finishOracleStep_faults_on_none :
    finishOracleStep 4 (State.init (r := 2) []) 0 1 none = .faulted := rfl

private theorem finishOracleStep_faults_on_rep_slice_overflow :
    let s : State 2 := ⟨0, (Data.init (r := 2) []).set 0 3⟩
    finishOracleStep 2 s 0 1 (some [0, 0]) = .faulted := by
  simp [finishOracleStep, OracleReplyValid, SliceInBounds, Fits, Data.set_regs]

private theorem stepOracleWith_faults_on_req_slice_overflow :
    let p : OracleProgram .standard 2 Unit := [.oracle () 0 1 0 1]
    let s : State 2 := ⟨0, ((Data.init (r := 2) []).set 0 3).set 1 2⟩
    stepOracleWith 2 p (queryWithCodec (.packed 2)) (.running s) = pure .faulted := by
  simp [stepOracleWith, SliceInBounds, Data.set_regs]

private theorem packed_codec_faults_at_width_zero :
    (FunctionOracleCodec.packed 0).decodeRep [true] = none := by
  simp

private theorem packBits_three_two : packBits 2 [true, false, true] = [1, 1] := by
  rw [packBits_cons (by decide)]
  simp [BitString.lsbValue]

private theorem packedRepFits_two_three : PackedRepFits 2 3 := by
  refine ⟨by decide, by unfold Fits; decide, by unfold Fits; decide⟩

private theorem not_packedRepFits_one_one : ¬ PackedRepFits 1 1 := by
  intro ⟨_, _, hlen⟩
  unfold Fits at hlen
  omega

private theorem packed_encodeReq_truncated_two :
    (FunctionOracleCodec.packed 2).encodeReq [3, 1] = [true, false] := by
  rw [FunctionOracleCodec.packed_encodeReq_cons]
  decide

private theorem packed_req_boundaries_at_width_two :
    (FunctionOracleCodec.packed 2).encodeReq [] = [] ∧
      (FunctionOracleCodec.packed 2).encodeReq [1] = [] ∧
      (FunctionOracleCodec.packed 2).encodeReq [3, 1] = [true, false] := by
  exact ⟨FunctionOracleCodec.packed_encodeReq_nil 2, by simp, packed_encodeReq_truncated_two⟩

private theorem packed_three_bit_reply_at_width_two :
    ∃ next,
      let s : State 3 := ⟨0, (Data.init (r := 3) []).set 0 1⟩
      finishOracleStep 2 s 0 1 ((FunctionOracleCodec.packed 2).decodeRep [true, false, true]) =
        .marshallingRep 2 next := by
  have hw2 : 0 < (2 : ℕ) := by decide
  have hdec : (FunctionOracleCodec.packed 2).decodeRep [true, false, true] = some [3, 1, 1] := by
    rw [FunctionOracleCodec.packed_decodeRep_eq hw2, List.length_cons, List.length_cons,
      List.length_singleton, packBits_three_two]
  have hval : OracleReplyValid 2 ⟨0, (Data.init (r := 3) []).set 0 1⟩ 0 [3, 1, 1] := by
    refine ⟨by decide, fun v hv => ?_, by simp [SliceInBounds, Data.set_regs]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  dsimp only
  rw [hdec]
  simp only [finishOracleStep, hval, ↓reduceDIte, List.length_cons, List.length_nil]
  exact ⟨_, rfl⟩

private theorem finishOracleStep_charges_marshalling_ticks :
    ∃ next, finishOracleStep 4 (State.init (r := 2) []) 0 1 (some [3]) =
      .marshallingRep 0 next := by
  simp [finishOracleStep, OracleReplyValid, SliceInBounds, Fits, State.init, Data.init]

private theorem runOracleWith_charges_three_ticks :
    let p : OracleProgram .standard 2 Unit := [.oracle () 0 1 0 1]
    let s : State 2 := ⟨0, (Data.init (r := 2) []).set 1 1⟩
    let okQuery : Unit → List ℕ → ProbOracleComp (fun _ : Unit × List ℕ => List ℕ)
        (Option (List ℕ)) := fun _ _ => pure (some [3])
    runOracleWith 4 p okQuery 3 (.running s) =
      pure (.running ⟨1, (writeSlice s.data (s.data.regs 0) [3]).set 1 1⟩) := by
  intro p s okQuery
  have hlen : (readMemSlice s.data.mem (s.data.regs 0) (s.data.regs 1)).length = 1 := by
    simp [s, Data.set_regs]
  have hval : OracleReplyValid 4 s 0 [3] := by
    simp [s, OracleReplyValid, SliceInBounds, Fits, Data.set_regs]
  have hr := runOracleWith_oracle (w := 4) (p := p) (s := s) (doQuery := okQuery)
    (op := ()) (reqPtr := 0) (reqLen := 1) (repPtr := 0) (repLenDst := 1) (rep := [3])
    rfl (by simp [s, SliceInBounds, Data.set_regs]) rfl hval
  simpa [hlen] using hr

private theorem runOracleWith_charges_one_tick_empty :
    let p : OracleProgram .standard 2 Unit := [.oracle () 0 1 0 1]
    let s : State 2 := State.init (r := 2) []
    let emptyQuery : Unit → List ℕ → ProbOracleComp (fun _ : Unit × List ℕ => List ℕ)
        (Option (List ℕ)) := fun _ _ => pure (some [])
    runOracleWith 4 p emptyQuery 1 (.running s) =
      pure (.running ⟨1, (writeSlice s.data (s.data.regs 0) []).set 1 0⟩) := by
  intro p s emptyQuery
  have hlen : (readMemSlice s.data.mem (s.data.regs 0) (s.data.regs 1)).length = 0 := by
    simp [s, State.init, Data.init]
  have hval : OracleReplyValid 4 s 0 [] := by
    simp [s, OracleReplyValid, SliceInBounds, Fits, State.init, Data.init]
  have hr := runOracleWith_oracle (w := 4) (p := p) (s := s) (doQuery := emptyQuery)
    (op := ()) (reqPtr := 0) (reqLen := 1) (repPtr := 0) (repLenDst := 1) (rep := [])
    rfl (by simp [s, SliceInBounds, State.init, Data.init]) rfl hval
  simpa [hlen, s, State.init] using hr

/-! ### T3: Packed oracle call through `runOracle` and a stateful handler -/

private inductive OracleTestOp | alpha | beta
  deriving DecidableEq

private noncomputable def packedEchoHandler :
    OracleTestOp × List Bool → StateT (List (OracleTestOp × List Bool)) PMF (List Bool)
  | (op, req), log =>
    let rep := match op with
      | .beta => [true, false, true]
      | .alpha => []
    PMF.pure (rep, (op, req) :: log)

private def packedStatefulProg : OracleProgram .standard 5 OracleTestOp :=
  [ .base (.op (.const 0 1))
  , .base (.op (.const 1 2))
  , .base (.op (.const 2 4))
  , .oracle .beta 0 1 2 3
  , .base (.op (.load 4 2))
  , .base (.halt 4) ]

private theorem packedStateful_observes_request_state_and_reply :
    ∃ d,
      ProbOracleComp.runWith packedEchoHandler
          (runOracle 3 packedStatefulProg 10 (.running (.init [2, 5]))) [] =
        PMF.pure (.halted 3 d, [(.beta, [true, false])]) ∧
      d.mem 4 = 3 ∧ d.mem 5 = 5 ∧ d.regs 3 = 2 := by
  let d0 : Data 5 := Data.init [2, 5]
  let d1 : Data 5 := d0.set 0 1
  let d2 : Data 5 := d1.set 1 2
  let d3 : Data 5 := d2.set 2 4
  let d4 : Data 5 := (writeSlice d3 4 [3, 5]).set 3 2
  let d5 : Data 5 := d4.set 4 3
  have h1 : Op.eval (B := .standard) 3 (.const 0 1) d0 = some d1 :=
    Data.put_of_fits (by decide : Fits 3 1)
  have h2 : Op.eval (B := .standard) 3 (.const 1 2) d1 = some d2 :=
    Data.put_of_fits (by decide : Fits 3 2)
  have h3 : Op.eval (B := .standard) 3 (.const 2 4) d2 = some d3 :=
    Data.put_of_fits (by decide : Fits 3 4)
  have hreq : SliceInBounds 3 (d3.regs 0) (d3.regs 1) := by
    simp [SliceInBounds, d3, d2, d1, Data.set_regs]
  have hread : readMemSlice d3.mem (d3.regs 0) (d3.regs 1) = [2, 5] := by
    have hrange : List.range 2 = [0, 1] := by decide
    simp [readMemSlice, d3, d2, d1, d0, Data.set_regs, Data.set_mem, Data.init, hrange]
  have henc : (FunctionOracleCodec.packed 3).encodeReq [2, 5] = [true, false] := by
    rw [FunctionOracleCodec.packed_encodeReq_cons]
    decide
  have hdec : (FunctionOracleCodec.packed 3).decodeRep [true, false, true] = some [3, 5] := by
    have hpack : packBits 3 [true, false, true] = [5] := by
      rw [packBits_cons (by decide)]
      simp [BitString.lsbValue]
    rw [FunctionOracleCodec.packed_decodeRep_eq (by decide), hpack]
    rfl
  have hval : OracleReplyValid 3 ⟨3, d3⟩ 2 [3, 5] := by
    refine ⟨by decide, fun v hv => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> decide
    · simp [SliceInBounds, d3, d2, d1, Data.set_regs]
  have hpref :
      runOracle 3 packedStatefulProg 10 (.running (.init [2, 5])) = (do
        let rep ← ProbOracleComp.query (OracleTestOp.beta, [true, false])
        runOracleWith 3 packedStatefulProg (queryWithCodec (.packed 3)) 4
          (finishOracleStep 3 ⟨3, d3⟩ 2 3 ((FunctionOracleCodec.packed 3).decodeRep rep))) := by
    change runOracleWith 3 packedStatefulProg (queryWithCodec (.packed 3)) 10 (.running ⟨0, d0⟩) = _
    rw [show (10 : ℕ) = ((((1 + d3.regs 1) + 4) + 1) + 1) + 1 by
      simp [d3, d2, d1, Data.set_regs]]
    rw [runOracleWith_succ, stepOracleWith_op (x := d1) rfl h1, pure_bind]
    rw [runOracleWith_succ, stepOracleWith_op (x := d2) rfl h2, pure_bind]
    rw [runOracleWith_succ, stepOracleWith_op (x := d3) rfl h3, pure_bind]
    dsimp only
    rw [runOracleWith_add,
      runOracleWith_oracle_query (s := ⟨3, d3⟩) (op := .beta) (reqPtr := 0) (reqLen := 1)
        (repPtr := 2) (repLenDst := 3) rfl hreq, hread]
    simp only [queryWithCodec, henc, ← bind_pure_comp, bind_assoc, pure_bind]
  have hmem4 : d4.mem 4 = 3 := by simp [d4, writeSlice]
  have hmem5 : d4.mem 5 = 5 := by simp [d4, writeSlice]
  have hreg2 : d4.regs 2 = 4 := by simp [d4, d3, d2, d1, Data.set_regs]
  have hload : Op.eval (B := .standard) 3 (.load 4 2) d4 = some d5 := by
    simp [Op.eval_load, hreg2, hmem4, d5]
  have hreg4 : d5.regs 4 = 3 := by simp [d5, Data.set_regs]
  refine ⟨d5, ?_, by simp [d5, hmem4], by simp [d5, hmem5], by simp [d5, d4, Data.set_regs]⟩
  rw [hpref, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  change (PMF.pure ([true, false, true], [(OracleTestOp.beta, [true, false])])).bind _ = _
  rw [PMF.pure_bind, hdec]
  change ProbOracleComp.runWith packedEchoHandler
      (runOracleWith 3 packedStatefulProg (queryWithCodec (.packed 3)) ([3, 5].length + 2)
        (finishOracleStep 3 ⟨3, d3⟩ 2 3 (some [3, 5])))
      [(OracleTestOp.beta, [true, false])] = _
  rw [runOracleWith_add, runOracleWith_finishOracleStep hval, pure_bind]
  change ProbOracleComp.runWith packedEchoHandler
      (runOracleWith 3 packedStatefulProg (queryWithCodec (.packed 3)) 2 (.running ⟨4, d4⟩))
      [(OracleTestOp.beta, [true, false])] = _
  rw [runOracleWith_succ, stepOracleWith_op (x := d5) rfl hload, pure_bind,
    runOracleWith_succ, stepOracleWith_halt rfl, pure_bind, runOracleWith_zero,
    ProbOracleComp.runWith_pure, hreg4]

/-! ### T4: Pre-query request-marshalling clock enforcement -/

/-- Negative witness (`runOracleWords`, `w = 4`, `reqLen = 2 ^ 4 - 1 = 15`): at `T = 2` (and for
every tick budget `1 + t` with `1 ≤ t ≤ 15`), the large request has not finished marshalling, so
`runOracleWords` returns a pure `.marshallingReq` configuration and leaves stateful oracle handlers
untouched (`state = 0`). -/
theorem runOracleWords_largeReq_not_emitted_before_marshalling :
    let p : OracleProgram .standard 2 Unit :=
      [.base (.op (.const 0 15)), .oracle () 1 0 1 0]
    let handler : Unit × List ℕ → StateT ℕ PMF (List ℕ) :=
      fun (_, q) st => PMF.pure ([7], st + q.length)
    let s₁ : State 2 := ⟨1, (Data.init (r := 2) []).set 0 15⟩
    ProbOracleComp.runWith handler (runOracleWords 4 p 2 (.running (.init []))) 0 =
      PMF.pure (.marshallingReq 14 s₁, 0) ∧
    (∀ t, 1 ≤ t → t ≤ 15 →
      ProbOracleComp.runWith handler (runOracleWords 4 p (1 + t) (.running (.init []))) 0 =
        PMF.pure (.marshallingReq (15 - t) s₁, 0)) := by
  intro p handler s₁
  have h1 : Op.eval (B := .standard) 4 (.const 0 15) (Data.init (r := 2) []) = some s₁.data :=
    Data.put_of_fits (by decide : Fits 4 15)
  have hreq : SliceInBounds 4 (s₁.data.regs 1) (s₁.data.regs 0) := by
    simp [s₁, SliceInBounds, Data.set_regs, Data.init]
  have hstep : ∀ t, 1 ≤ t → t ≤ 15 →
      runOracleWords 4 p (1 + t) (.running (.init [])) =
        pure (.marshallingReq (15 - t) s₁) := fun t ht1 ht15 => by
    change runOracleWith 4 p queryWordSlice (1 + t) (.running ⟨0, Data.init []⟩) = _
    rw [show 1 + t = t + 1 by omega, runOracleWith_succ, stepOracleWith_op (x := s₁.data) rfl h1,
      pure_bind]
    simpa [s₁, Data.set_regs] using
      runOracleWith_oracle_of_le (doQuery := queryWordSlice) (p := p) (s := s₁)
        rfl hreq (by omega) (by simp [s₁, Data.set_regs]; omega)
  refine ⟨?_, fun t ht1 ht15 => ?_⟩
  · change ProbOracleComp.runWith handler (runOracleWords 4 p (1 + 1) (.running (.init []))) 0 = _
    rw [hstep 1 le_rfl (by decide), ProbOracleComp.runWith_pure]
  · rw [hstep t ht1 ht15, ProbOracleComp.runWith_pure]

/-- Negative witness (`runOracle` with `packed 4`, `reqLen = 15`): at `T = 3` (after `const 0 15`
and `store 1 0`), `runOracle` is still in `.marshallingReq 14` and leaves the oracle handler state
at `0` rather than observing `15` uncharged request bits. -/
theorem runOracle_packed_largeReq_not_emitted_at_tick_three :
    let p' : OracleProgram .standard 2 Unit :=
      [.base (.op (.const 0 15)), .base (.op (.store 1 0)), .oracle () 1 0 1 0]
    let handler : Unit × List Bool → StateT ℕ PMF (List Bool) :=
      fun (_, q) st => PMF.pure ([], st + q.length)
    ProbOracleComp.runWith handler
        (OracleCfg.result? <$> runOracle 4 p' 3 (.running (.init []))) 0 =
      PMF.pure (none, 0) := by
  intro p' handler
  let d1 : Data 2 := (Data.init (r := 2) []).set 0 15
  let d2 : Data 2 := d1.write 0 15
  have h1 : Op.eval (B := .standard) 4 (.const 0 15) (Data.init (r := 2) []) = some d1 :=
    Data.put_of_fits (by decide : Fits 4 15)
  have h2 : Op.eval (B := .standard) 4 (.store 1 0) d1 = some d2 := by
    simp [Op.eval, d1, d2, Data.set_regs, Data.init]
  have hreq : SliceInBounds 4 (d2.regs 1) (d2.regs 0) := by
    simp [SliceInBounds, d2, d1, Data.write, Data.set_regs, Data.init]
  have hrun : runOracle 4 p' 3 (.running (.init [])) = pure (.marshallingReq 14 ⟨2, d2⟩) := by
    change runOracleWith 4 p' (queryWithCodec (.packed 4)) (((0 + 1) + 1) + 1)
      (.running ⟨0, Data.init []⟩) = _
    rw [runOracleWith_succ, stepOracleWith_op (x := d1) rfl h1, pure_bind,
      runOracleWith_succ, stepOracleWith_op (x := d2) rfl h2, pure_bind,
      runOracleWith_succ,
      stepOracleWith_oracle_succ (s := ⟨2, d2⟩) (k := 14) rfl hreq
        (by simp [d2, d1, Data.write, Data.set_regs]),
      pure_bind, runOracleWith_zero]
  rw [hrun, map_pure, ProbOracleComp.runWith_pure]
  rfl

/-- Positive witness (`runOracleWords`, `w = 4`, `reqLen = 15`, `rep.length = 1`): after the 1-tick
setup (`const 0 15`), the oracle call completes cleanly at `1 + 15 + 1 = 17` ticks (`T = 18`),
updating the oracle handler state to `15`, writing the reply word `7`, and obeying
`isCostBounded_runOracleWords` and `isCostBounded_runOracle`. -/
theorem runOracleWords_largeReq_completes_and_costBounded :
    let p : OracleProgram .standard 2 Unit :=
      [.base (.op (.const 0 15)), .oracle () 1 0 1 0]
    let handler : Unit × List ℕ → StateT ℕ PMF (List ℕ) :=
      fun (_, q) st => PMF.pure ([7], st + q.length)
    let s₁ : State 2 := ⟨1, (Data.init (r := 2) []).set 0 15⟩
    let d₂ : Data 2 := (writeSlice s₁.data 0 [7]).set 0 1
    ProbOracleComp.runWith handler (runOracleWords 4 p 18 (.running (.init []))) 0 =
      PMF.pure (.running ⟨2, d₂⟩, 15) ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun q : Unit × List ℕ => 1 + q.2.length)
      (runOracleWords 4 p 2 (.running (.init []))) 2 ∧
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) fun q : Unit × List Bool => 1 + q.2.length)
      (runOracle 4 p 3 (.running (.init []))) 12 := by
  intro p handler s₁ d₂
  have h1 : Op.eval (B := .standard) 4 (.const 0 15) (Data.init (r := 2) []) = some s₁.data :=
    Data.put_of_fits (by decide : Fits 4 15)
  have hreq : SliceInBounds 4 (s₁.data.regs 1) (s₁.data.regs 0) := by
    simp [s₁, SliceInBounds, Data.set_regs, Data.init]
  have hval : OracleReplyValid 4 s₁ 1 [7] := by
    simp [s₁, OracleReplyValid, SliceInBounds, Fits, Data.set_regs, Data.init]
  refine ⟨?_, isCostBounded_runOracleWords 4 p 2 (.init []),
    isCostBounded_runOracle 4 p 3 (.init [])⟩
  change ProbOracleComp.runWith handler
      (runOracleWith 4 p queryWordSlice 18 (.running ⟨0, Data.init []⟩)) 0 = _
  rw [show (18 : ℕ) = ((1 + s₁.data.regs 0) + 1) + 1 by simp [s₁, Data.set_regs],
    runOracleWith_succ, stepOracleWith_op (x := s₁.data) rfl h1, pure_bind,
    runOracleWith_add, runOracleWith_oracle_query (s := s₁) rfl hreq]
  simp only [queryWordSlice, ← bind_pure_comp, bind_assoc, pure_bind]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
  let req := readMemSlice s₁.data.mem (s₁.data.regs 1) (s₁.data.regs 0)
  change (PMF.pure ([7], 0 + req.length)).bind _ = _
  rw [PMF.pure_bind, show req.length = s₁.data.regs 0 from length_readMemSlice ..]
  have hregs0 : s₁.data.regs 0 = 15 := by simp [s₁, Data.set_regs]
  rw [hregs0]
  change ProbOracleComp.runWith handler
      (runOracleWith 4 p queryWordSlice ([7] : List ℕ).length
        (finishOracleStep 4 s₁ 1 0 (some [7]))) (0 + 15) = _
  rw [runOracleWith_finishOracleStep hval, ProbOracleComp.runWith_pure]
  simp [d₂, s₁]

end CslibFrontierTests.WordRAMOracle
