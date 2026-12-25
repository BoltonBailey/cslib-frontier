/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module

-- Evaluate reedSolomonColumnBasisWords and reedSolomonRowBasisWords.
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedBasis
-- Evaluate the fixed-tape traversal through its internal transition.
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
-- Replay sampleReedSolomonPathStep and evaluate the deterministic reedSolomonPathStep.
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedStep
-- Replay the assembled reedSolomonEncodedOracleCheck and its leaf continuation.
import all CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import all CslibFrontier.Computability.PCP.ReedSolomonLeafCheck -- Unfold reedSolomonLeafOracleCheck.
-- Evaluate ofSourceRows and ofPathFrames and replay the plan's read and assemble.
import all CslibFrontier.Computability.PCP.ReedSolomonLeafRequests
-- Evaluate the codec, reedSolomonWordProofOracle and the word-routing functions.
import all CslibFrontier.Computability.PCP.ReedSolomonFunctionOracle
-- Evaluate subspaceEvalWords through its private subspaceEvalStep.
import all CslibFrontier.Computability.PolyTime.SubspacePolynomial
import CslibFrontier.Probability.PMF.Support

-- This module only supplies regression tests.
set_option linter.privateModule false

namespace CslibFrontierTests.PCPReedSolomonRandomCheck

open Cslib Cslib.PCP
open Module

/-- Replay the fair choices using the same Boolean enumeration as `ProbComp.uniform`. -/
private noncomputable def tapeOracle (q : ℕ) : StateM (List Bool) (unifSpec q) := fun tape =>
  (if h : q = 1 then h.symm ▸ Fintype.equivFin Bool (tape.headD false) else 0, tape.drop 1)

private theorem interpret_uniformBool (tape : List Bool) :
    (OracleComp.interpret tapeOracle (ProbComp.uniform Bool)).run tape =
      (tape.headD false, tape.drop 1) := by
  rw [ProbComp.uniform, PFunctor.FreeM.map_eq_map, OracleComp.interpret_map,
    ProbComp.unifFin, OracleComp.interpret_query]
  rw [StateT.run_map]
  change ((Fintype.equivFin Bool).symm (Fintype.equivFin Bool (tape.headD false)),
    tape.drop 1) = _
  rw [Equiv.symm_apply_apply]

private theorem interpret_sampleList_append (mask suffix : List Bool) :
    (OracleComp.interpret tapeOracle (BitString.sampleList mask.length)).run (mask ++ suffix) =
      (mask, suffix) := by
  induction mask with
  | nil => rfl
  | cons bit mask ih =>
    simp only [List.length_cons, List.cons_append, BitString.sampleList,
      OracleComp.interpret_bind, OracleComp.interpret_pure, StateT.run_bind, StateT.run_pure,
      interpret_uniformBool, List.headD_cons, List.drop_succ_cons, List.drop_zero]
    dsimp only [Bind.bind, Pure.pure, Id.instMonad]
    rw [ih]

private theorem interpret_sampleList (tape : List Bool) :
    (OracleComp.interpret tapeOracle (BitString.sampleList tape.length)).run tape =
      (tape, []) := by
  simpa only [List.append_nil] using interpret_sampleList_append tape []

private theorem interpret_sampleReedSolomonPathStep
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool))
    (row : Bool) (mask suffix : List Bool)
    (hmask : mask.length = reedSolomonMaskLength parent.length row) :
    (OracleComp.interpret tapeOracle (sampleReedSolomonPathStep width table parent)).run
        (row :: (mask ++ suffix)) =
      (reedSolomonPathStep width table parent row mask, suffix) := by
  simp only [sampleReedSolomonPathStep, OracleComp.interpret_bind, OracleComp.interpret_map,
    StateT.run_bind, StateT.run_map, interpret_uniformBool, List.headD_cons, List.drop_succ_cons,
    List.drop_zero]
  change (fun result : List Bool × List Bool =>
    (reedSolomonPathStep width table parent row result.1, result.2))
      ((OracleComp.interpret tapeOracle
        (BitString.sampleList (reedSolomonMaskLength parent.length row))).run (mask ++ suffix)) = _
  rw [← hmask, interpret_sampleList_append]

private def firstRowLabel {F : Type} [Field F] [Algebra (ZMod 2) F]
    {bases : ReedSolomonBases F} {L : Submodule (ZMod 2) F} :
    AdditiveReedSolomonPath bases L → Option F
  | .row _ label _ => some label.val
  | _ => none

-- At the first recursive dimension, the first row-label bit selects parent index 3.
private theorem decode_first_suffix_bit {F : Type} [Field F] [Algebra (ZMod 2) F] {k : ℕ}
    (hk : k = 7) (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) :
    (BinaryField.fieldOfBits (AdditiveReedSolomonPath.basisSpanIndices hv
      (Finset.Ici (⟨k / 2, by omega⟩ : Fin k))) [true, false, false, false]).val =
      v ⟨3, by omega⟩ := by
  subst k
  let indices := Finset.Ici (3 : Fin 7)
  let first : Fin indices.card := ⟨0, by decide⟩
  have hbits (i : Fin indices.card) :
      [true, false, false, false].getD i false = decide (i = first) := by
    revert i
    decide
  rw [BinaryField.fieldOfBits, BinaryField.ofBits]
  erw [Finset.sum_eq_single first]
  · rw [hbits, decide_eq_true rfl, BitString.bitEquiv_symm_true, one_smul,
      AdditiveReedSolomonPath.coe_basisSpanIndices_apply]
    change v (indices.orderEmbOfFin rfl ⟨0, by decide⟩) = v 3
    rw [Finset.orderEmbOfFin_zero]
    congr 1
  · intro i _ hi
    rw [hbits, decide_eq_false hi, BitString.bitEquiv_symm_false, zero_smul]
  · simp

-- The leading true chooses the row branch and the next four bits select its first coefficient.
example {F : Type} [Field F] [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F]
    (bases : ReedSolomonBases F) (L : Submodule (ZMod 2) F) (hk : finrank (ZMod 2) L = 7) :
    firstRowLabel ((OracleComp.interpret tapeOracle (AdditiveReedSolomonPath.sampler bases L)).run
      [true, true, false, false, false]).1 = some (bases L ⟨3, by omega⟩).val := by
  rw [AdditiveReedSolomonPath.sampler.eq_def,
    dite_eq_right (by omega : ¬finrank (ZMod 2) L ≤ 6)]
  simp only [PFunctor.FreeM.bind_eq_bind, PFunctor.FreeM.map_eq_map,
    OracleComp.interpret_bind, StateT.run_bind,
    interpret_uniformBool, List.headD_cons, List.drop_succ_cons, List.drop_zero,
    AdditiveReedSolomonPath.uniformBasisBits]
  dsimp only [Bind.bind, Id.instMonad]
  erw [ite_eq_left (rfl : true = true)]
  have hlength : (Finset.Ici (⟨finrank (ZMod 2) L / 2, by omega⟩ :
      Fin (finrank (ZMod 2) L))).card = [true, false, false, false].length := by
    rw [Fin.card_Ici]
    simp [hk]
  simp only [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_map,
    StateT.run_bind, StateT.run_map, hlength, interpret_sampleList]
  dsimp only [Bind.bind, Functor.map, Id.instMonad, firstRowLabel]
  exact congrArg some (decode_first_suffix_bit hk (Subtype.val ∘ bases L) _)

-- A proof query keeps the two cell coordinates in order after the terminal tag.
example {F : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) (h : 7 ≤ finrank (ZMod 2) L)
    (a : (reedSolomonSplitOfSubmodule bases L h).proofAddresses L) :
    (reedSolomonOracleCodec B bases L).encodeQuery (.inr (.value h a)) =
      (true, false :: false :: (List.ofFn (fun i => BitString.bitEquiv (B.repr a.val.1 i)) ++
        List.ofFn (fun i => BitString.bitEquiv (B.repr a.val.2 i)))) := rfl

-- A legacy row address prefixes the same row tag and field word to its child payload.
example {F : Type} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (bases : ReedSolomonBases F)
    (L : Submodule (ZMod 2) F) (h : 7 ≤ finrank (ZMod 2) L)
    (label : (reedSolomonSplitOfSubmodule bases L h).rowLabels)
    (a : AdditiveReedSolomonProofAddress bases
      ((reedSolomonSplitOfSubmodule bases L h).rowSpace label)) :
    let child := (reedSolomonOracleCodec B bases _).encodeQuery (.inr a)
    (reedSolomonOracleCodec B bases L).encodeQuery (.inr (.row h label a)) =
      (true, [false, true] ++ List.ofFn (BinaryField.basisEquivBits B label.val) ++ child.2) :=
  rfl

-- The four explicit coefficients of X³ + X + 1 select the width-three verifier.
example (basisWords : List (List Bool)) :
    (⟨[true, true, false, true], basisWords⟩ : ReedSolomonModulusInput).verify =
      reedSolomonEncodedOracleCheck 3 (BinaryField.fieldTable 3) basisWords := by
  have hmodulus : BinaryField.modulusBits 3 = [true, true, false, true] := by
    decide +kernel
  rw [← hmodulus]
  exact ReedSolomonModulusInput.verify_modulusBits (by decide) basisWords

-- The proof channel returns a stored row in bit order and the empty reply for a missing address.
example {F : Type} [Field F] [Algebra (ZMod 2) F] (B : Basis (Fin 2) (ZMod 2) F)
    (bases : ReedSolomonBases F) {L : Submodule (ZMod 2) F} (word : L → F) :
    let oracle := reedSolomonWordProofOracle B (bases := bases) word
      (cells := {[]}) (fun _ => ![true, false])
    oracle (true, []) = pure [true, false] ∧ oracle (true, [false]) = pure [] := by
  simp [reedSolomonWordProofOracle, List.ofFn_succ]

open Turing.MultiTapeTM in
-- The named routing row retains the point-then-index layout.
example (point : List Bool) (replyIndex : ℕ) :
    ReedSolomonLeafRoutingRow.enc ⟨point, replyIndex⟩ =
      encProd encBits encUnary (point, replyIndex) := rfl

-- The row order can differ from the request order. A reply can supply multiple points.
example :
    let plan : ReedSolomonLeafRequestPlan :=
      ⟨3, [(false, [true]), (true, [false])],
        [⟨[true, false, false], 2⟩, ⟨[false, true, false], 1⟩, ⟨[false, false, true], 2⟩,
          ⟨[false, true, true], 0⟩, ⟨[true, true, false], 3⟩]⟩
    plan.read.run (fun request =>
      pure (if request.1 then [false, true, true, true] else [true])) =
      pure [([true, false, false], [false, true, true]),
        ([false, true, false], [true, false, false]), ([false, false, true], [false, true, true]),
        ([false, true, true], [false, false, false]),
        ([true, true, false], [false, false, false])] := by
  simp only [ReedSolomonLeafRequestPlan.run_read]
  rfl

-- First occurrence determines the reply index. Equal payloads on opposite channels stay distinct.
example :
    let plan := ReedSolomonLeafRequestPlan.ofSourceRows 2
      [⟨[false, false], some (true, [true])⟩, ⟨[true, false], none⟩,
        ⟨[false, true], some (false, [true])⟩, ⟨[true, true], some (true, [true])⟩]
    plan.requests = [(true, [true]), (false, [true])] ∧
      plan.rows.map (·.replyIndex) = [1, 0, 2, 1] := by
  decide +kernel

-- The low selector bit chooses the first basis vector, and both selected vectors XOR.
example :
    reedSolomonLeafPointWords 3 [[true, false, true], [false, true, true]] =
      [[false, false, false], [true, false, true], [false, true, true], [true, true, false]] := by
  decide +kernel

-- Both parent-span membership and the vertical-coordinate test matter for the channel.
example :
    let pivots : Cslib.Complexity.ZModLinAlg.PivotBasis := [⟨0, [1, 0, 1]⟩]
    let x := [true, false, true]
    let graphY := [false, true, false]
    let outside := [false, false, true]
    reedSolomonTableRequest pivots x graphY graphY = (false, x) ∧
      reedSolomonTableRequest pivots outside graphY graphY =
        (true, [false, false] ++ outside ++ graphY) ∧
      reedSolomonTableRequest pivots x outside graphY =
        (true, [false, false] ++ x ++ outside) := by
  decide +kernel

-- In GF(8), the span of 1 and the basis generator contains those two points
-- but excludes the third basis vector. Evaluation preserves the point order.
example :
    let one := [true, false, false]
    let generator := [false, true, false]
    let outside := [false, false, true]
    let values := BinaryField.subspaceEvalWords (BinaryField.fieldTable 3)
      [one, generator] [one, outside, generator]
    values.length = 3 ∧ values.getD 0 [] = [false, false, false] ∧
      (values.getD 1 []).any id = true ∧ values.getD 2 [] = [false, false, false] := by
  decide +kernel

-- The odd-length parent keeps both suffix vectors in order after the vertical map.
example :
    let table := BinaryField.fieldTable 3
    let parent := [[true, false, false], [false, true, false], [false, false, true]]
    reedSolomonColumnBasisWords table parent = [[false, true, true], [false, true, false]] := by
  decide +kernel

-- A label in the common prefix takes the fallback, while an outside label is kept.
example :
    let word := fun i : Fin 7 => List.ofFn fun j : Fin 7 => decide (j = i)
    let parent := List.ofFn word
    reedSolomonRowBasisWords parent (word 4) = parent.take 5 ++ [word 5] ∧
      reedSolomonRowBasisWords parent (word 6) = parent.take 5 ++ [word 6] := by
  decide +kernel

-- A row mask starts at the split. A column mask starts at the first parent vector.
example :
    let word := fun i : Fin 7 => List.ofFn fun j : Fin 7 => decide (j = i)
    let parent := List.ofFn word
    let row := reedSolomonPathStep 7 [] parent true [false, false, false, true]
    let colParent := [[true, false, false], [false, true, false], [false, false, true]]
    let col := reedSolomonPathStep 3 (BinaryField.fieldTable 3) colParent false [true, false, false]
    row.frame.choice = word 6 ∧ row.child = parent.take 5 ++ [word 6] ∧
      col.frame.choice = [true, false, false] ∧
      col.child = [[false, true, true], [false, true, false]] := by
  decide +kernel

-- At dimension seven the row reads four coefficients and the column reads five.
example :
    let word := fun i : Fin 7 => List.ofFn fun j : Fin 7 => decide (j = i)
    let parent := List.ofFn word
    let suffix := [true, false]
    let step := OracleComp.interpret tapeOracle (sampleReedSolomonPathStep 7 [] parent)
    let row := step.run (true :: ([false, false, false, true] ++ suffix))
    let column := step.run (false :: ([false, false, false, false, true] ++ suffix))
    let shortRow := (replayReedSolomonEncodedPath 7 [] parent).run [true, true]
    row.1.frame.choice = word 6 ∧ row.2 = suffix ∧
      column.1.frame.choice = word 4 ∧ column.2 = suffix ∧
      shortRow.1.frames.map (fun frame => (frame.row, frame.choice)) = [(true, word 3)] ∧
        shortRow.2 = [] := by
  dsimp only
  rw [interpret_sampleReedSolomonPathStep _ _ _ true _ _ (by decide),
    interpret_sampleReedSolomonPathStep _ _ _ false _ _ (by decide)]
  decide +kernel

-- At rank eight the column step reaches a leaf before the two-round clock expires.
-- The spare round must preserve both the path and the unused random tape.
-- Replay uses the same tape consumption. An empty replay tape chooses the zero column label.
example :
    let parent := List.replicate 8 [true]
    let mask := [true, false, false, false, false, false]
    let suffix := [true, false]
    let tape := false :: (mask ++ suffix)
    let expected : ReedSolomonEncodedPath × List Bool :=
      (⟨[⟨parent, false, [true]⟩], List.replicate 4 []⟩, suffix)
    (OracleComp.interpret tapeOracle (sampleReedSolomonEncodedPath 1 [] parent)).run tape =
        expected ∧
      (replayReedSolomonEncodedPath 1 [] parent).run tape = expected ∧
      (replayReedSolomonEncodedPath 1 [] parent).run [] =
        (⟨[⟨parent, false, [false]⟩], List.replicate 4 []⟩, []) := by
  dsimp only
  refine ⟨?_, rfl, rfl⟩
  unfold sampleReedSolomonEncodedPath
  rw [show Nat.clog 2 ((List.replicate 8 [true]).length - 5) = 1 + 1 by decide,
    OracleComp.iterate_succ, OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind,
    ReedSolomonEncodedPath.advance, ite_eq_left (by decide : 6 < (List.replicate 8 [true]).length),
    OracleComp.interpret_bind, StateT.run_bind, OracleComp.interpret_map, StateT.run_map,
    interpret_sampleReedSolomonPathStep _ _ _ false _ _ (by decide)]
  dsimp only [Bind.bind, Id.instMonad, ReedSolomonEncodedPath.extend]
  rw [ReedSolomonEncodedPath.advance, ite_eq_right (by decide), OracleComp.interpret_pure]
  rfl

private def rankSevenWord (i : Fin 7) : List Bool := List.ofFn fun j : Fin 7 => decide (j = i)

private def rankSevenTable : List (List (List Bool)) :=
  BinaryField.powerMulTable [true, true, false, false, false, false, false, true]

private def rankSevenMask : List Bool := [false, true, false, false, false]

private def rankSevenProofAddress : List Bool :=
  [false, false] ++ rankSevenWord 1 ++ [true, true, false, false, true, true, false]

private def rankSevenPlan : ReedSolomonLeafRequestPlan :=
  let path := ((replayReedSolomonEncodedPath 7 rankSevenTable (List.ofFn rankSevenWord)).run
    (false :: rankSevenMask)).1
  ReedSolomonLeafRequestPlan.ofPathFrames 7 rankSevenTable path.frames path.basis

private theorem ofPathFrames_eq_rankSevenPlan :
    ReedSolomonLeafRequestPlan.ofPathFrames 7 rankSevenTable
      (((replayReedSolomonEncodedPath 7 rankSevenTable (List.ofFn rankSevenWord)).run
        (false :: rankSevenMask)).1).frames
      (((replayReedSolomonEncodedPath 7 rankSevenTable (List.ofFn rankSevenWord)).run
        (false :: rankSevenMask)).1).basis = rankSevenPlan := rfl

private theorem interpret_leafOracleCheck_logRequest (tab : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) (tape : List Bool) :
    let logRequest (q : Bool × List Bool) :
        StateT (List (Bool × List Bool)) (StateM (List Bool)) (List Bool) :=
      fun log => pure ([], q :: log)
    let replay := OracleComp.sumHandler (fun n => StateT.lift (tapeOracle n)) logRequest
    let run := ((OracleComp.interpret replay (reedSolomonLeafOracleCheck tab plan)).run []).run tape
    run.1.2 = plan.requests.reverse ∧ run.2 = tape := by
  intro logRequest replay
  have hmapM (reqs log : List (Bool × List Bool)) :
      let run := ((OracleComp.interpret replay
        (reqs.mapM fun q => List.take plan.width <$> ProbOracleComp.query q)).run log).run tape
      run.1.2 = reqs.reverse ++ log ∧ run.2 = tape := by
    induction reqs generalizing log with
    | nil => exact ⟨rfl, rfl⟩
    | cons q reqs ih =>
      simp only [List.mapM_cons, bind_pure_comp, OracleComp.interpret_bind,
        OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_bind, StateT.run_map,
        ProbOracleComp.query, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (q :: log)
  dsimp only [reedSolomonLeafOracleCheck, ReedSolomonLeafRequestPlan.read]
  rw [OracleComp.interpret_map, OracleComp.interpret_map, StateT.run_map, StateT.run_map,
    StateT.run_map, StateT.run_map]
  have h := hmapM plan.requests []
  rw [List.append_nil] at h
  exact h

private theorem listXor_of_all_false (w : ℕ) (words : List (List Bool))
    (h : ∀ v ∈ words, ∀ b ∈ v, b = false) :
    BitString.listXor w words = List.replicate w false := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [BitString.listXor, List.getElem_map, List.getElem_range, List.getElem_replicate]
  have hfold (l : List Bool) (hl : ∀ b ∈ l, b = false) : l.foldl Bool.xor false = false := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, hl x List.mem_cons_self]
      exact ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
  refine hfold _ fun b hb => ?_
  rcases List.mem_map.mp hb with ⟨v, hv, rfl⟩
  cases hget : v[i]? with
  | none => rfl
  | some bit => exact h v hv bit (List.mem_of_getElem? hget)

private theorem fieldMul_of_all_false (tab : List (List (List Bool))) (a b : List Bool)
    (hb : ∀ x ∈ b, x = false) :
    BinaryField.fieldMul tab a b = List.replicate tab.length false := by
  refine listXor_of_all_false _ _ fun v hv => ?_
  rcases List.mem_flatMap.mp hv with ⟨u, _, hu⟩
  rcases List.mem_map.mp hu with ⟨w, _, rfl⟩
  have hbw : b.getD w false = false := by
    rw [List.getD_eq_getElem?_getD]
    cases h : b[w]? with
    | none => rfl
    | some x => exact hb x (List.mem_of_getElem? h)
  rw [hbw]
  simp

private theorem reedSolomonLeafCheck_assemble_all_false (tab : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) (replies : List (List Bool))
    (h : ∀ v ∈ replies, ∀ b ∈ v, b = false) :
    reedSolomonLeafCheck tab plan.width (plan.assemble replies) = true := by
  have hrow (p : List Bool × List Bool) (hp : p ∈ plan.assemble replies) :
      p.2 = List.replicate plan.width false := by
    rcases List.mem_map.mp hp with ⟨r, _, rfl⟩
    have hv : ∀ b ∈ ([] :: replies).getD r.replyIndex [], b = false := by
      intro b hb
      rw [List.getD_eq_getElem?_getD] at hb
      cases hget : ([] :: replies)[r.replyIndex]? with
      | none => simp [hget] at hb
      | some v =>
        rw [hget, Option.getD_some] at hb
        rcases List.mem_cons.mp (List.mem_of_getElem? hget) with rfl | hmem
        · cases hb
        · exact h v hmem _ hb
    apply List.ext_getElem (by simp [BitString.listRow])
    intro i hi _
    simp only [BitString.listRow, Nat.zero_mul, List.drop_zero, List.getElem_take,
      List.getElem_append, List.getElem_replicate]
    split
    · exact hv _ (List.getElem_mem _)
    · rfl
  rw [reedSolomonLeafCheck, List.all_eq_true]
  intro p hp
  rw [decide_eq_true_iff, hrow p hp]
  refine listXor_of_all_false _ _ fun v hv => ?_
  rcases List.mem_map.mp hv with ⟨⟨a, y⟩, hmem, rfl⟩
  dsimp only
  have hy : y = List.replicate plan.width false := hrow (a, y) (List.mem_of_mem_take hmem)
  rw [fieldMul_of_all_false _ _ _ fun b hb => List.eq_of_mem_replicate (hy ▸ hb)]
  intro b hb
  exact List.eq_of_mem_replicate hb

private theorem rankSevenPlan_mem :
    (false, rankSevenWord 1) ∈ rankSevenPlan.requests ∧
      (true, rankSevenProofAddress) ∈ rankSevenPlan.requests := by
  have hmem :
      (rankSevenPlan.requests.foldl
        (fun (p : Bool × Bool) q =>
          (p.1 || q == (false, rankSevenWord 1), p.2 || q == (true, rankSevenProofAddress)))
        (false, false)) = (true, true) := by
    decide +kernel
  have haux (l : List (Bool × List Bool)) (a b : Bool) :
      (l.foldl
        (fun (p : Bool × Bool) q =>
          (p.1 || q == (false, rankSevenWord 1), p.2 || q == (true, rankSevenProofAddress)))
        (a, b)) =
        (a || l.any (· == (false, rankSevenWord 1)),
          b || l.any (· == (true, rankSevenProofAddress))) := by
    induction l generalizing a b with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]
  rw [haux, Bool.false_or, Bool.false_or, Prod.mk.injEq] at hmem
  exact ⟨by simpa [List.any_eq_true] using hmem.1, by simpa [List.any_eq_true] using hmem.2⟩

-- At rank seven, choose the column labelled by x over the table for x^7 + x + 1.
-- Both paths read the graph input and an off-graph proof cell, leaving the last bit untouched.
example :
    let logRequest (q : Bool × List Bool) :
        StateT (List (Bool × List Bool)) (StateM (List Bool)) (List Bool) :=
      fun log => pure ([], q :: log)
    let replay := OracleComp.sumHandler (fun n => StateT.lift (tapeOracle n)) logRequest
    let randomized := reedSolomonEncodedOracleCheck 7 rankSevenTable (List.ofFn rankSevenWord)
    let fixed := reedSolomonEncodedOracleCheckOnTape 7 rankSevenTable (List.ofFn rankSevenWord)
      (false :: rankSevenMask)
    let seesRequests (result : (Bool × List (Bool × List Bool)) × List Bool) :=
      (false, rankSevenWord 1) ∈ result.1.2 ∧
        (true, rankSevenProofAddress) ∈ result.1.2 ∧ result.2 = [true]
    seesRequests (((OracleComp.interpret replay randomized).run []).run
        (false :: (rankSevenMask ++ [true]))) ∧
      seesRequests (((OracleComp.interpret replay fixed).run []).run [true]) := by
  intro logRequest replay randomized fixed seesRequests
  have heq (tbl : List (List (List Bool))) :
      (((OracleComp.interpret replay
          (reedSolomonEncodedOracleCheck 7 tbl (List.ofFn rankSevenWord))).run []).run
        (false :: (rankSevenMask ++ [true]))) =
      (((OracleComp.interpret replay
          (reedSolomonEncodedOracleCheckOnTape 7 tbl (List.ofFn rankSevenWord)
            (false :: rankSevenMask))).run []).run [true]) := by
    rw [reedSolomonEncodedOracleCheck, OracleComp.run_interpret_bind,
      ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift, StateT.run_bind,
      StateT.run_map]
    unfold sampleReedSolomonEncodedPath
    simp only [List.length_ofFn]
    rw [show Nat.clog 2 (7 - 5) = 0 + 1 by decide,
      OracleComp.iterate_succ, OracleComp.iterate_zero, pure_bind, ReedSolomonEncodedPath.advance,
      ite_eq_left (by decide), OracleComp.interpret_map, StateT.run_map,
      interpret_sampleReedSolomonPathStep _ _ _ false rankSevenMask [true] (by decide)]
    dsimp only [Bind.bind, Pure.pure, Id.instMonad, ReedSolomonEncodedPath.extend,
      reedSolomonEncodedOracleCheckOnTape]
    refine congrArg
      (fun p => ((OracleComp.interpret replay (checkEncodedPath 7 tbl p)).run []).run [true]) ?_
    change _ = (((replayAdvance 7 tbl)^[Nat.clog 2 ((List.ofFn rankSevenWord).length - 5)]
      (⟨[], List.ofFn rankSevenWord⟩, false :: rankSevenMask))).1
    rw [List.length_ofFn, show Nat.clog 2 (7 - 5) = 1 by decide, Function.iterate_one]
    simp only [replayAdvance, List.length_ofFn, show 6 < 7 by decide, ↓reduceIte, List.headD_cons,
      List.tail_cons, reedSolomonMaskLength, Bool.false_eq_true,
      show rankSevenMask.take (min (7 / 2 + 2) 7) = rankSevenMask by rfl,
      ReedSolomonEncodedPath.extend]
    rfl
  rw [heq rankSevenTable]
  have hlog := interpret_leafOracleCheck_logRequest rankSevenTable rankSevenPlan [true]
  have hfixed : seesRequests (((OracleComp.interpret replay fixed).run []).run [true]) := by
    dsimp only [seesRequests, fixed, reedSolomonEncodedOracleCheckOnTape, checkEncodedPath,
      encodedPathPlan]
    rw [ofPathFrames_eq_rankSevenPlan, hlog.1, hlog.2]
    exact ⟨List.mem_reverse.mpr rankSevenPlan_mem.1,
      List.mem_reverse.mpr rankSevenPlan_mem.2, rfl⟩
  exact ⟨hfixed, hfixed⟩

private theorem interpret_simulate_leafOracleCheck_log {Op : Type}
    (inputChannel proofChannel : Op) (width : ℕ) (table : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) (transform : List Bool → List Bool → List Bool)
    (reply : Op × List Bool → List Bool) (log : List (Op × List Bool)) :
    let logRequest (q : Op × List Bool) : StateM (List (Op × List Bool)) (List Bool) :=
      fun log => pure (reply q, q :: log)
    let oracle := OracleComp.sumHandler (fun n => pure (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)))
      logRequest
    (OracleComp.interpret oracle
      (ProbOracleComp.simulate (routedReedSolomonReply inputChannel proofChannel width transform)
        (reedSolomonLeafOracleCheck table plan))).run log =
      (reedSolomonLeafCheck table plan.width
          (plan.assemble (plan.requests.map fun q =>
            List.take plan.width (if q.1 then List.take width (reply (proofChannel, q.2))
              else transform q.2 (List.take width (reply (inputChannel, q.2)))))),
        (plan.requests.map fun q => (if q.1 then proofChannel else inputChannel, q.2)).reverse ++
          log) := by
  intro logRequest oracle
  let simRun (reqs : List (Bool × List Bool)) (l : List (Op × List Bool)) :=
    (OracleComp.interpret oracle
      (ProbOracleComp.simulate (routedReedSolomonReply inputChannel proofChannel width transform)
        (reqs.mapM fun q => List.take plan.width <$> ProbOracleComp.query q))).run l
  have hmapM (reqs : List (Bool × List Bool)) (l : List (Op × List Bool)) :
      simRun reqs l =
        (reqs.map fun q =>
            List.take plan.width (if q.1 then List.take width (reply (proofChannel, q.2))
              else transform q.2 (List.take width (reply (inputChannel, q.2)))),
          (reqs.map fun q => (if q.1 then proofChannel else inputChannel, q.2)).reverse ++ l) := by
    induction reqs generalizing l with
    | nil => rfl
    | cons q reqs ih =>
      simp only [simRun, List.mapM_cons, bind_pure_comp, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, OracleComp.interpret_bind,
        OracleComp.interpret_map, StateT.run_bind, StateT.run_map, routedReedSolomonReply]
      cases hq : q.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [OracleComp.interpret_map, OracleComp.interpret_map, StateT.run_map, StateT.run_map,
          ProbOracleComp.query, OracleComp.interpret_query]
        change (List.take plan.width
            (transform q.2 (List.take width (reply (inputChannel, q.2)))) ::
            (simRun reqs ((inputChannel, q.2) :: l)).1,
          (simRun reqs ((inputChannel, q.2) :: l)).2) = _
        rw [ih]
        simp only [List.map_cons, hq, Bool.false_eq_true, ↓reduceIte, List.reverse_cons,
          List.append_assoc, List.singleton_append]
      · simp only [↓reduceIte]
        rw [OracleComp.interpret_map, StateT.run_map, ProbOracleComp.query,
          OracleComp.interpret_query]
        change (List.take plan.width (List.take width (reply (proofChannel, q.2))) ::
            (simRun reqs ((proofChannel, q.2) :: l)).1,
          (simRun reqs ((proofChannel, q.2) :: l)).2) = _
        rw [ih]
        simp only [List.map_cons, hq, ↓reduceIte, List.reverse_cons, List.append_assoc,
          List.singleton_append]
  dsimp only [reedSolomonLeafOracleCheck, ReedSolomonLeafRequestPlan.read]
  rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, OracleComp.interpret_map,
    OracleComp.interpret_map, StateT.run_map, StateT.run_map]
  change (reedSolomonLeafCheck table plan.width (plan.assemble (simRun plan.requests log).1),
    (simRun plan.requests log).2) = _
  rw [hmapM]

private noncomputable def pairedRankSevenTrace (corrupt : Bool) :=
  let check := reedSolomonEncodedOracleCheckOnTapePaired (0 : Fin 3) 1 2 7 rankSevenTable
    (List.ofFn rankSevenWord) (false :: rankSevenMask) 1
  let logRequest (q : Fin 3 × List Bool) : StateM (List (Fin 3 × List Bool)) (List Bool) :=
    fun log => pure (if corrupt && q == (1, rankSevenProofAddress) then [true] else [], q :: log)
  let oracle := OracleComp.sumHandler (fun n => pure (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)))
    logRequest
  (OracleComp.interpret oracle check).run []

private theorem pairedRankSevenTrace_eq (corrupt : Bool) :
    pairedRankSevenTrace corrupt =
      let reply (q : Fin 3 × List Bool) : List Bool :=
        if corrupt && q == (1, rankSevenProofAddress) then [true] else []
      let log1 := (rankSevenPlan.requests.map fun q =>
        (if q.1 then (1 : Fin 3) else 0, q.2)).reverse
      let ok1 := reedSolomonLeafCheck rankSevenTable rankSevenPlan.width
        (rankSevenPlan.assemble (rankSevenPlan.requests.map fun q =>
          List.take rankSevenPlan.width
            (if q.1 then List.take 7 (reply (1, q.2)) else List.take 7 (reply (0, q.2)))))
      if ok1 then
        (reedSolomonLeafCheck rankSevenTable rankSevenPlan.width
          (rankSevenPlan.assemble (rankSevenPlan.requests.map fun q =>
            List.take rankSevenPlan.width
              (if q.1 then List.take 7 (reply (2, q.2))
                else powerShiftWord 7 rankSevenTable 1 q.2 (List.take 7 (reply (0, q.2)))))),
          (rankSevenPlan.requests.map fun q =>
            (if q.1 then (2 : Fin 3) else 0, q.2)).reverse ++ log1)
      else (false, log1) := by
  dsimp only [pairedRankSevenTrace, reedSolomonEncodedOracleCheckOnTapePaired,
    reedSolomonEncodedOracleCheckOnTapeWithChannels, reedSolomonEncodedOracleCheckOnTapeShifted,
    checkEncodedOnTapeWithTransform, reedSolomonEncodedOracleCheckOnTape, checkEncodedPath,
    encodedPathPlan]
  rw [ofPathFrames_eq_rankSevenPlan, OracleComp.interpret_bind, StateT.run_bind]
  dsimp only [Bind.bind, Id.instMonad]
  rw [interpret_simulate_leafOracleCheck_log]
  split
  · rw [interpret_simulate_leafOracleCheck_log, List.append_nil]
  · simp only [List.append_nil]
    rfl

-- The off-graph address is read on both proof channels for the zero word. Corrupting the
-- original proof's reply at that address causes rejection before any read on the shifted channel.
example :
    (pairedRankSevenTrace false).1 = true ∧
    (1, rankSevenProofAddress) ∈ (pairedRankSevenTrace false).2 ∧
    (2, rankSevenProofAddress) ∈ (pairedRankSevenTrace false).2 ∧
    (pairedRankSevenTrace true).1 = false ∧
    (1, rankSevenProofAddress) ∈ (pairedRankSevenTrace true).2 ∧
    ((pairedRankSevenTrace true).2.any fun q => q.1 == 2) = false := by
  have hzero :
      reedSolomonLeafCheck rankSevenTable rankSevenPlan.width
        (rankSevenPlan.assemble (rankSevenPlan.requests.map fun _ => [])) = true :=
    reedSolomonLeafCheck_assemble_all_false _ _ _ fun _ hv _ hb => by
      rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
      cases hb
  have hzeroShift :
      reedSolomonLeafCheck rankSevenTable rankSevenPlan.width
        (rankSevenPlan.assemble (rankSevenPlan.requests.map fun q =>
          List.take rankSevenPlan.width
            (if q.1 then [] else powerShiftWord 7 rankSevenTable 1 q.2 []))) = true := by
    refine reedSolomonLeafCheck_assemble_all_false _ _ _ fun _ hv b hb => ?_
    rcases List.mem_map.mp hv with ⟨⟨tag, addr⟩, _, rfl⟩
    have hb' := List.mem_of_mem_take hb
    cases tag
    · simp only [Bool.false_eq_true, ↓reduceIte, powerShiftWord] at hb'
      have hb'' := List.mem_of_mem_take hb'
      rw [fieldMul_of_all_false _ _ _ (fun _ h => by cases h)] at hb''
      exact List.eq_of_mem_replicate hb''
    · simp at hb'
  have hcorrupt :
      reedSolomonLeafCheck rankSevenTable rankSevenPlan.width
        (rankSevenPlan.assemble (rankSevenPlan.requests.map fun q =>
          List.take rankSevenPlan.width
            (if q.1 then List.take 7 (if q.2 = rankSevenProofAddress then [true] else [])
              else []))) = false := by
    decide +kernel
  have hfalse := pairedRankSevenTrace_eq false
  have htrue := pairedRankSevenTrace_eq true
  dsimp only at hfalse htrue
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.take_nil, ite_self, hzero,
    hzeroShift] at hfalse
  simp only [Bool.true_and, beq_iff_eq, Prod.mk.injEq, Fin.reduceEq, false_and, true_and,
    ↓reduceIte, List.take_nil, hcorrupt, Bool.false_eq_true] at htrue
  rw [hfalse, htrue]
  refine ⟨rfl, ?_, ?_, rfl, ?_, ?_⟩
  · exact List.mem_append_right _ (List.mem_reverse.mpr
      (List.mem_map.mpr ⟨(true, rankSevenProofAddress), rankSevenPlan_mem.2, rfl⟩))
  · exact List.mem_append_left _ (List.mem_reverse.mpr
      (List.mem_map.mpr ⟨(true, rankSevenProofAddress), rankSevenPlan_mem.2, rfl⟩))
  · exact List.mem_reverse.mpr
      (List.mem_map.mpr ⟨(true, rankSevenProofAddress), rankSevenPlan_mem.2, rfl⟩)
  · simp only [List.any_eq_false, List.mem_reverse, List.mem_map, beq_iff_eq]
    rintro _ ⟨⟨tag, _⟩, _, rfl⟩
    cases tag <;> simp

-- Over GF(8) the terminal code has cutoff one. The data channel gives a constant word with
-- an excess reply bit. The pair accepts at exponent zero and rejects at exponent one because
-- the second check then sees X.
example :
    let table := BinaryField.powerMulTable [true, true, false, true]
    let basis := [[true, false, false], [false, true, false], [false, false, true]]
    let oracle := OracleComp.sumHandler (m := Id) (spec₁ := unifSpec)
      (spec₂ := fun _ : Fin 3 × List Bool => List Bool) (fun n => ⟨0, Nat.zero_lt_succ n⟩)
      (fun q : Fin 3 × List Bool => if q.1 = 0 then [true, false, false, true] else [])
    let run : ℕ → Bool := fun exponent => OracleComp.interpret (m := Id) oracle
      (reedSolomonEncodedOracleCheckOnTapePaired 0 1 2 3 table basis [] exponent)
    run 0 = true ∧ run 1 = false := by
  decide +kernel

-- With a three-vector basis, the router uses only the first vector for the vertical map.
-- At the second basis vector, the vertical coordinate is nonzero.
example :
    let table := BinaryField.fieldTable 3
    let x := [false, true, false]
    let parent := [[true, false, false], x, [false, false, true]]
    let graphY := [false, true, true]
    let otherY := [false, false, false]
    reedSolomonTableRequestOfBasis table parent x graphY = (false, x) ∧
      reedSolomonTableRequestOfBasis table parent x otherY =
        (true, [false, false] ++ x ++ otherY) := by
  decide +kernel

-- Pull back a row input to an off-graph cell, a column input to the graph,
-- and existing proof payloads through both branch tags.
example :
    let table := BinaryField.fieldTable 3
    let one := [true, false, false]
    let choice := [false, true, false]
    let parent := [one, choice, [false, false, true]]
    let height := [false, true, true]
    let proof := [false, false] ++ one ++ height
    reedSolomonPullbackRequest table parent true choice (false, one) = (true, proof) ∧
      reedSolomonPullbackRequest table parent false choice (false, height) = (false, choice) ∧
      reedSolomonPullbackRequest table parent true choice (true, proof) =
        (true, [false, true] ++ choice ++ proof) ∧
      reedSolomonPullbackRequest table parent false choice (true, proof) =
        (true, [true, false] ++ choice ++ proof) := by
  decide +kernel

-- The inner column produces an off-graph proof-cell address. The outer row prefixes it.
example :
    let table := BinaryField.fieldTable 3
    let rootLabel := [true, false, false]
    let childColumn := [false, true, false]
    let parent := [rootLabel, childColumn, [false, false, true]]
    let point := [false, false, false]
    let frames : List ReedSolomonPathFrame :=
      [⟨parent, true, rootLabel⟩, ⟨parent, false, childColumn⟩]
    reedSolomonPathRequest table frames point =
      (true, [false, true] ++ rootLabel ++ [false, false] ++ childColumn ++ point) := by
  decide +kernel

private def gf16Tail : List Bool := [true, true, false, false]

private def gf16OneReply (overlong : Bool) : List Bool :=
  if overlong then [true, false, false, false, true] else [true]

-- Cutoff one over GF(16) tests the nonzero constant one and its shift X. Both an
-- overlong data reply and a one-bit data reply extend to an accepting oracle.
example (overlong : Bool) :
    let B := BinaryField.modulusBasis gf16Tail
    let parent := List.ofFn (BinaryField.fieldBits B ∘ B)
    ∃ reply : Fin 3 × List Bool → List Bool,
      (∀ addr, reply (0, addr) = gf16OneReply overlong) ∧
      ∀ tape : List Bool, tape.length = 4 →
        ProbComp.eval ((reedSolomonEncodedOracleCheckOnTapePaired 0 1 2 4
          (BinaryField.powerMulTable (gf16Tail ++ [true])) parent tape 1).run
          (fun q => pure (reply q))) = PMF.pure true := by
  intro B parent
  let F := AdjoinRoot (polyOfBits (gf16Tail ++ [true]))
  have hcard : Nat.card F = 16 := by
    rw [Nat.card_congr B.equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
      Nat.card_eq_fintype_card, ZMod.card]
    rfl
  have hmod : gf16Tail ++ [true] = BinaryField.modulusBits gf16Tail.length := by decide +kernel
  have hp : (1 : Polynomial F).degree < (1 : WithBot ℕ) := Polynomial.degree_one_le.trans_lt
    (by decide)
  have hdecode (x : F) : BinaryField.fieldOfBits B (gf16OneReply overlong) =
      (1 : Polynomial F).eval x := by
    rw [Polynomial.eval_one, BinaryField.fieldOfBits_modulusBasis]
    cases overlong <;>
      simpa [gf16OneReply, gf16Tail] using map_one (AdjoinRoot.mk (polyOfBits (gf16Tail ++ [true])))
  obtain ⟨reply, hdata, haccept⟩ := exists_proofs_canonicalPairedCheck_of_degree_lt
    (tail := gf16Tail) (by decide) hmod (0 : Fin 3) 1 2 (by decide) (by decide) (by decide)
    (cutoff := 1) (by rw [hcard]; decide) 1 hp (fun _ => gf16OneReply overlong) hdecode
  refine ⟨reply, hdata, fun tape htape => ?_⟩
  have h := haccept reply (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) tape htape
  rwa [hcard] at h

-- A row followed by a column keeps the branch tags and labels in root-to-cell order.
example {w : ℕ} (B : Basis (Fin w) (ZMod 2) (BinaryField w))
    (rowLabel columnLabel x y : BinaryField w) :
    let bits := fun v => List.ofFn (BinaryField.basisEquivBits B v)
    reedSolomonProofCellRequest B [.inl rowLabel, .inr columnLabel] x y =
      (true, [false, true] ++ bits rowLabel ++ ([true, false] ++ bits columnLabel ++
        ([false, false] ++ bits x ++ bits y))) := by
  rfl

-- The rank-seven root can read an off-graph cell, while its chosen row needs no proof.
example :
    let basis := (BinaryField.basis (by decide : 7 ≠ 0)).map Submodule.topEquiv.symm
    let v := Subtype.val ∘ basis
    let split := reedSolomonSplitOfBasis v (by decide)
    (0, split.vertical.eval (v 6)) ∈ reedSolomonBasisProofCells basis [] ∧
      reedSolomonBasisProofCells basis [.inl (v 6)] = ∅ := by
  classical
  intro basis v split
  have hv := basis.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  have hlabel : v 6 ∈ split.rowLabels :=
    Submodule.subset_span ⟨6, Finset.mem_Ici.mpr (by decide), rfl⟩
  have hinj := (reedSolomon_row_column_domains_of_basis v hv (by decide)).1
  constructor
  · rw [reedSolomonBasisProofCells_of_large basis (by decide)]
    refine ⟨⟨v 6, hlabel, zero_mem _, rfl⟩, ?_⟩
    intro hgraph
    exact hv.ne_zero 6 (hinj hlabel (zero_mem _) hgraph.2)
  · rw [reedSolomonBasisProofCells_of_large basis (by decide)]
    change (if v 6 ∈ split.rowLabels then
      reedSolomonBasisProofCells (reedSolomonRowBasis v hv (by decide) (v 6)) []
      else ∅) = ∅
    rw [ite_eq_left hlabel]
    exact reedSolomonBasisProofCells_of_small _ (by decide : 7 / 2 + 3 ≤ 6) []

-- Enumerating the two column points gives an off-graph proof request, then a graph request.
example :
    let table := BinaryField.fieldTable 3
    let column := [false, true, false]
    let parent := [[true, false, false], column, [false, false, true]]
    let zero := [false, false, false]
    let height := [false, true, true]
    let plan := ReedSolomonLeafRequestPlan.ofPathFrames 3 table [⟨parent, false, column⟩] [height]
    plan.requests = [(true, [false, false] ++ column ++ zero), (false, column)] ∧
      plan.rows.map (·.point) = [zero, height] ∧ plan.rows.map (·.replyIndex) = [1, 2] := by
  decide +kernel

-- Positive and tail-perturbation witness exercising `exists_canonicalVerifier_bounds` at rank 7:
-- the zero codeword has an accepting `proofReply` of length at most `w = 7` supported on legal
-- proof-cell addresses, and perturbing proof-reply bits at index >= 7 or truncating back to `7`
-- bits preserves the verdict. The all-empty reply also accepts the zero codeword.
example :
    let B := BinaryField.basis (by decide : 7 ≠ 0)
    let L : Submodule (ZMod 2) (BinaryField 7) := ⊤
    let basis : Basis (Fin 7) (ZMod 2) L := B.map Submodule.topEquiv.symm
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let instanceInput : ReedSolomonModulusInput :=
      ⟨BinaryField.modulusBits 7, List.ofFn (encode ∘ Subtype.val ∘ basis)⟩
    let verdict := fun (reply : Bool × List Bool → List Bool) =>
      ProbComp.eval (instanceInput.verify.run (fun q => pure (reply q)))
    verdict (fun _ => []) = PMF.pure true ∧
    ∃ proofReply : List Bool → List Bool,
      (∀ addr, (proofReply addr).length ≤ 7) ∧
      (∀ addr,
        (¬ ∃ path, ∃ cell : reedSolomonBasisProofCells basis path,
          addr = (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2) →
        proofReply addr = []) ∧
      let perturbed := fun addr =>
        proofReply addr ++ List.replicate (7 - (proofReply addr).length) false ++ [true]
      verdict (fun q => if q.1 then proofReply q.2 else []) = PMF.pure true ∧
      verdict (fun q => if q.1 then perturbed q.2 else []) = PMF.pure true ∧
      verdict (fun q => if q.1 then (perturbed q.2).take 7 else []) = PMF.pure true := by
  classical
  intro B L basis encode instanceInput verdict
  obtain ⟨_, _, _, _, hbounds⟩ := ReedSolomonModulusInput.exists_canonicalVerifier_bounds
  obtain ⟨_, _, _, _, hdecodeEq, _, hcomplete, _⟩ := hbounds (by decide : 2 ≤ 7) basis
  have hzeroWord : ∀ {S : Submodule (ZMod 2) (BinaryField 7)},
      (fun _ : S => (0 : BinaryField 7)) ∈ Code.reedSolomon Subtype.val (Nat.card S / 8) :=
    fun {_} => Code.mem_reedSolomon.mpr
      ⟨0, by simp only [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _,
        funext fun _ => Polynomial.eval_zero⟩
  have hzeroAcc : verdict (fun _ => []) = PMF.pure true := by
    rw [show verdict (fun _ => []) = _ from hdecodeEq (fun _ => []),
      ReedSolomonBasisProof.randomCheck_eq_of_agree _ _ (fun _ _ _ => 0)
        (fun _ _ => BinaryField.fieldOfBits_nil B),
      reedSolomonBasisRandomCheck_of_large _ (by decide)]
    have hcomb0 : (reedSolomonSplitOfBasis (Subtype.val ∘ basis) (by decide)).combinedTable
        (fun _ : L => BinaryField.fieldOfBits B []) (fun _ => 0) = fun _ _ => 0 := by
      funext x y
      simp only [ReedSolomonSplit.combinedTable, ReedSolomonSplit.tableSource,
        BinaryField.fieldOfBits_nil]
      split_ifs <;> rfl
    rw [hcomb0]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun row _ => ?_
    cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun _ _ => ?_
    · rw [reedSolomonBasisRandomCheck_of_small _ (by decide : 7 - 7 / 2 ≤ 6),
        decide_eq_true hzeroWord]
    · rw [reedSolomonBasisRandomCheck_of_small _ (by decide : 7 / 2 + 3 ≤ 6),
        decide_eq_true hzeroWord]
  obtain ⟨_, proofReply, _, ⟨hlen, _, hsupp⟩, hacc⟩ := hcomplete 0 hzeroWord
  have hbase : verdict (fun q => if q.1 then proofReply q.2 else []) = PMF.pure true :=
    hacc (fun _ => []) (funext fun _ => BinaryField.fieldOfBits_nil B)
  let perturbed (addr : List Bool) : List Bool :=
    proofReply addr ++ List.replicate (7 - (proofReply addr).length) false ++ [true]
  have hpertBits (addr : List Bool) :
      BinaryField.fieldOfBits B (perturbed addr) = BinaryField.fieldOfBits B (proofReply addr) := by
    refine congrArg (BinaryField.ofBits B) (funext fun u => ?_)
    have hlu : u.val < 7 := u.isLt
    have hlenA := hlen addr
    simp only [perturbed, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append,
      List.length_replicate]
    split_ifs with h1 h2
    · rfl
    · rw [List.getElem?_replicate, ite_eq_left (by omega), Option.getD_some,
        List.getElem?_eq_none (by omega), Option.getD_none]
    · omega
  have hpertEq : verdict (fun q => if q.1 then perturbed q.2 else []) =
      verdict (fun q => if q.1 then proofReply q.2 else []) := by
    rw [show verdict (fun q => if q.1 then perturbed q.2 else []) = _ from hdecodeEq _,
      show verdict (fun q => if q.1 then proofReply q.2 else []) = _ from hdecodeEq _]
    exact congrArg (fun p : ReedSolomonBasisProof basis => p.randomCheck _)
      (funext fun _ => funext fun _ => hpertBits _)
  have htruncEq : verdict (fun q => if q.1 then (perturbed q.2).take 7 else []) =
      verdict (fun q => if q.1 then perturbed q.2 else []) := by
    rw [show verdict (fun q => if q.1 then (perturbed q.2).take 7 else []) = _ from hdecodeEq _,
      show verdict (fun q => if q.1 then perturbed q.2 else []) = _ from hdecodeEq _]
    exact congrArg (fun p : ReedSolomonBasisProof basis => p.randomCheck _)
      (funext fun _ => funext fun _ => BinaryField.fieldOfBits_take B _)
  exact ⟨hzeroAcc, proofReply, hlen, hsupp, hbase, hpertEq.trans hbase,
    htruncEq.trans (hpertEq.trans hbase)⟩

-- Negative witness at rank 7: changing bit 0 (inside the first `w = 7` bits) of a single legal
-- off-graph proof cell reply from the accepting all-empty reply to `[true]` causes rejection,
-- while keeping the input channel fixed to the zero codeword.
example :
    let B := BinaryField.basis (by decide : 7 ≠ 0)
    let L : Submodule (ZMod 2) (BinaryField 7) := ⊤
    let basis : Basis (Fin 7) (ZMod 2) L := B.map Submodule.topEquiv.symm
    let v := Subtype.val ∘ basis
    let split := reedSolomonSplitOfBasis v (by decide : 5 ≤ 7)
    let badAddr := (reedSolomonProofCellRequest B [] 0 (split.vertical.eval (v 6))).2
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let instanceInput : ReedSolomonModulusInput :=
      ⟨BinaryField.modulusBits 7, List.ofFn (encode ∘ Subtype.val ∘ basis)⟩
    let verdict := fun (reply : Bool × List Bool → List Bool) =>
      ProbComp.eval (instanceInput.verify.run (fun q => pure (reply q)))
    let replyBit0 : Bool × List Bool → List Bool :=
      fun q => if q = (true, badAddr) then [true] else []
    verdict replyBit0 ≠ PMF.pure true := by
  classical
  intro B L basis v split badAddr encode instanceInput verdict replyBit0 htrue
  obtain ⟨_, _, _, _, hbounds⟩ := ReedSolomonModulusInput.exists_canonicalVerifier_bounds
  obtain ⟨_, _, _, _, hdecodeEq, _, _, _⟩ := hbounds (by decide : 2 ≤ 7) basis
  have hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  obtain ⟨hinj, _, _, hcols, _, hcolDim⟩ := reedSolomon_row_column_domains_of_basis v hv (by decide)
  have hcell0 : (0, split.vertical.eval (v 6)) ∈ split.proofAddresses L :=
    let hl : v 6 ∈ split.rowLabels :=
      Submodule.subset_span ⟨6, Finset.mem_Ici.mpr (by decide), rfl⟩
    ⟨⟨v 6, hl, zero_mem _, rfl⟩, fun hgraph => hv.ne_zero 6 (hinj hl (zero_mem _) hgraph.2)⟩
  rw [show verdict replyBit0 = _ from hdecodeEq replyBit0,
    ReedSolomonBasisProof.randomCheck_eq_of_agree _ _
      (fun path x y => BinaryField.fieldOfBits B
        (replyBit0 (true, (reedSolomonProofCellRequest B path x y).2)))
      (fun _ _ => rfl),
    reedSolomonBasisRandomCheck_of_large _ (by decide)] at htrue
  refine (by simp : false ∉ (PMF.pure true).support) ?_
  rw [← htrue, PMF.mem_support_bind_iff]
  refine ⟨false, by simp, ?_⟩
  simp only [Bool.false_eq_true, ite_false, PMF.mem_support_bind_iff]
  refine ⟨⟨0, zero_mem _⟩, by simp, ?_⟩
  rw [reedSolomonBasisRandomCheck_of_small _ (by decide : 7 - 7 / 2 ≤ 6),
    PMF.mem_support_pure_iff, eq_comm, decide_eq_false_iff_not]
  intro hmem
  obtain ⟨p, hp, hpeval⟩ := Code.mem_reedSolomon.mp hmem
  have hy0Mem : split.vertical.eval (v 6) ∈ split.columnSpace :=
    (Set.ext_iff.mp (hcols 0 (zero_mem _)) _).mp hcell0.1
  have hcardCol : Nat.card split.columnSpace = 16 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hcolDim]; rfl
  have hp1 : p.eval (split.vertical.eval (v 6)) = 1 := by
    rw [congrFun hpeval ⟨split.vertical.eval (v 6), hy0Mem⟩]
    dsimp only [ReedSolomonSplit.combinedTable, ReedSolomonSplit.tableSource]
    split_ifs with h1 h2
    · exact (hcell0.2 h1).elim
    · simpa only [Option.map_some, Option.getD_some, Sum.elim_inr, replyBit0, badAddr,
        ite_true] using BinaryField.fieldOfBits_one (by decide : 7 ≠ 0)
    · exact (h2 hcell0.1).elim
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  let _ := Fintype.ofFinite split.columnSpace
  have hsub : (Finset.univ.erase ⟨split.vertical.eval (v 6), hy0Mem⟩).image Subtype.val ⊆
      p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    have hneq : (reedSolomonProofCellRequest B [] 0 z.val).2 ≠ badAddr := fun h =>
      (Finset.mem_erase.mp hz).1 (Subtype.ext
        (Prod.mk.inj (Prod.mk.inj (@proofCellPayload_injective (BinaryField 7) _ _ 7 B
          ([], 0, z.val) ([], 0, split.vertical.eval (v 6)) h)).2).2)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def, congrFun hpeval z]
    dsimp only [ReedSolomonSplit.combinedTable, ReedSolomonSplit.tableSource]
    split_ifs <;> simp only [Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
      Sum.elim_inl, Sum.elim_inr, replyBit0, Prod.mk.injEq, Bool.false_eq_true, false_and,
      true_and, hneq, ite_false, BinaryField.fieldOfBits_nil]
  have hc := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
  rw [Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ← Nat.card_eq_fintype_card, hcardCol] at hc
  rw [hcardCol, Polynomial.degree_eq_natDegree hp0] at hp
  exact absurd (by exact_mod_cast hp : p.natDegree < 2) (by omega)

end CslibFrontierTests.PCPReedSolomonRandomCheck
