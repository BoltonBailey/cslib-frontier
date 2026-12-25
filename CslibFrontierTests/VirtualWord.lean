/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Reduction.LocalSelfReducibility.RuntimeEvaluator
import CslibFrontier.Computability.Complexity.Reduction.LocalSelfReducibility.RuntimeGenerate

/-!
# Virtual-word access, runtime accessor, evaluator, and live frame generation tests

Consolidated executable clients and `enc_structure` encoding-preservation checks for `VirtualWord`,
`VirtualWord.Runtime`, `VirtualWord.Evaluator`, and `VirtualWord.Generate`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.VirtualWord

open Turing Turing.MultiTapeTM Cslib.Complexity VirtualWord

/-! ### Encoding preservation (`enc_structure` checked-equality guards) -/

example (cut i : ℕ) (suffix : List Bool) (halt : Bool) :
    VirtualWord.encData ⟨cut, suffix, i⟩ =
      encProd encNat (encProd encBits encNat) (cut, suffix, i) ∧
    VirtualWord.encState ⟨⟨cut, suffix, i⟩, halt⟩ =
      encProd VirtualWord.encData encBool (⟨cut, suffix, i⟩, halt) :=
  ⟨rfl, rfl⟩

example (d : VirtualWord.Data) (x h : List Bool) (c : ℕ) (pl r : Bool) (b : Option Bool) :
    Runtime.encInput ⟨d, x⟩ = encProd VirtualWord.encData encBits (d, x) ∧
    Runtime.encState { header := h, cursor := c, payload := pl, ready := r, bit := b } =
      encProd (encProd encBits encNat) (encProd encBool (encProd encBool (encSilentOption encBool)))
        ((h, c), pl, r, b) :=
  ⟨rfl, rfl⟩

example (rt : Runtime.State) (pos : ℕ) (acc : Bool) :
    Evaluator.encState ⟨rt, pos, acc⟩ =
      encProd Runtime.encState (encProd encNat encBool) (rt, pos, acc) :=
  rfl

/-! ### Direct accessor and uniform runtime accessor -/

private def runtimeFamily (n : ℕ) : {p : Runtime.Input // Runtime.Admissible p} :=
  ⟨⟨⟨n - min n (Nat.clog 2 n), List.replicate (min n (Nat.clog 2 n)) false, n⟩,
      List.replicate n true⟩,
    ⟨by simp only [List.length_replicate]; omega, by simp,
      by simp only [List.length_replicate]; exact min_le_right _ _⟩⟩

example :
    (VirtualWord.machine (localQueryAccessData 0 [] 0)).output [] 1 = [false] ∧
    (VirtualWord.machine (localQueryAccessData 1 [] 0)).output [true] 1 = [true] ∧
    (VirtualWord.machine (localQueryAccessData 1 [] 1)).output [true] 1 = [false] ∧
    (List.range 6).map (fun i =>
      (VirtualWord.machine (localQueryAccessData 5 [false, true, false] i)).output
        [true, true, true, false, true] 1) =
      [[true], [true], [false], [true], [false], [false]] ∧
    (VirtualWord.machine ⟨1, [false, true], 100⟩).output [true, false, false] 1 = [false] ∧
    (List.range 6).map (fun n => Runtime.machine.output (Runtime.encInput (runtimeFamily n).val)
      (2 * (VirtualWord.encData (runtimeFamily n).val.data).length + 2)) =
      [[false], [false], [false], [false], [false], [false]] ∧
    (List.range 6).map (fun i => Runtime.machine.output
      (Runtime.encInput ⟨⟨2, [false, true, false], i⟩, [true, true, true, false, true]⟩)
      (2 * (VirtualWord.encData ⟨2, [false, true, false], i⟩).length + 2)) =
      [[true], [true], [false], [true], [false], [false]] ∧
    Runtime.machine.output (Runtime.encInput ⟨⟨0, [true, false, true], 2⟩, []⟩)
      (2 * (VirtualWord.encData ⟨0, [true, false, true], 2⟩).length + 2) = [true] ∧
    Runtime.machine.output (Runtime.encInput ⟨⟨10, [true], 4⟩, [true]⟩)
      (2 * (VirtualWord.encData ⟨10, [true], 4⟩).length + 2) = [false] ∧
    Runtime.machine.output (Runtime.encInput ⟨⟨10, [true], 10⟩, [true]⟩)
      (2 * (VirtualWord.encData ⟨10, [true], 10⟩).length + 2) = [true] ∧
    Runtime.machine.output (Runtime.encInput ⟨⟨1, [true], 1000000⟩, [true]⟩)
      (2 * (VirtualWord.encData ⟨1, [true], 1000000⟩).length + 2) = [false] := by
  decide

example :
    ¬ Runtime.Admissible ⟨⟨1, [true], 1000000⟩, [true]⟩ ∧
    ¬ Runtime.Admissible ⟨⟨10, [true], 0⟩, [true]⟩ ∧
    ¬ Runtime.Admissible ⟨⟨0, [true, true], 0⟩, []⟩ := by
  simp [Runtime.Admissible]

example (i : ℕ) :
    let d := localQueryAccessData 3 [false, true] i
    (VirtualWord.machine d).output [false, true, false] 1 = [[false, false, true].getD i false] ∧
    Runtime.machine.output (Runtime.encInput ⟨d, [false, true, false]⟩)
      (2 * (VirtualWord.encData d).length + 2) = [[false, false, true].getD i false] :=
  have hq : LocalSelfReductionQuery [false, true, false] [false, false, true] := by decide
  ⟨hq.access_output i, hq.runtime_output i⟩

example :
    (∀ i ≤ 3, Runtime.Admissible ⟨localQueryAccessData 3 [false, true] i, [false, true, false]⟩) ∧
    ¬ Runtime.Admissible ⟨localQueryAccessData 3 [false, true] 4, [false, true, false]⟩ ∧
    Runtime.machine.output
      (Runtime.encInput ⟨localQueryAccessData 3 [false, true] 4, [false, true, false]⟩)
      (2 * (VirtualWord.encData (localQueryAccessData 3 [false, true] 4)).length + 2) =
      [false] := by
  have hq : LocalSelfReductionQuery [false, true, false] [false, false, true] := by decide
  refine ⟨fun i hi => hq.runtime_admissible hi, ?_, hq.runtime_output 4⟩
  simp [Runtime.Admissible, localQueryAccessData]

/-! ### Runtime evaluator -/

private def orStep (p : Bool × Bool) : Bool := p.1 || p.2

private def evalFamily (n : ℕ) (b : Bool) : {p : Runtime.Input // Runtime.Admissible p} :=
  ⟨⟨⟨n - min n (Nat.clog 2 n), List.replicate (min n (Nat.clog 2 n)) b, 0⟩,
      List.replicate n false⟩,
    ⟨by simp only [List.length_replicate]; omega, Nat.zero_le _,
      by simp only [List.length_replicate]; exact min_le_right _ _⟩⟩

example :
    (List.range 6).map (fun n => (Evaluator.machine orStep).output
      (Runtime.encInput (evalFamily n true).val)
      (2 * (encData (evalFamily n true).val.data).length + 2 +
        2 * Evaluator.width (evalFamily n true).val.data)) =
      [[false], [false], [true], [true], [true], [true]] ∧
    (List.range 6).map (fun n => (Evaluator.machine orStep).output
      (Runtime.encInput (evalFamily n false).val)
      (2 * (encData (evalFamily n false).val.data).length + 2 +
        2 * Evaluator.width (evalFamily n false).val.data)) =
      [[false], [false], [false], [false], [false], [false]] ∧
    (Evaluator.machine orStep).output
      (Runtime.encInput ⟨⟨3, [false, false], 0⟩, [false, true, false, false, false]⟩)
      (2 * (encData ⟨3, [false, false], 0⟩).length + 2 + 2 * 5) = [true] ∧
    Evaluator.value (fun p => !(p.1 && p.2)) ⟨⟨2, [true], 0⟩, [true, true]⟩ 3 = true ∧
    (Evaluator.machine fun p => !(p.1 && p.2)).output
      (Runtime.encInput ⟨⟨2, [true], 0⟩, [true, true]⟩)
      (2 * (encData ⟨2, [true], 0⟩).length + 2 + 2 * 3) = [false] ∧
    (Evaluator.machine orStep).output (Runtime.encInput ⟨⟨1, [], 0⟩, [true]⟩)
      (2 * (encData ⟨1, [], 0⟩).length + 2 + 2) = [true] ∧
    (Evaluator.machine orStep).output (Runtime.encInput ⟨⟨0, [false, true], 0⟩, []⟩)
      (2 * (encData ⟨0, [false, true], 0⟩).length + 2 + 4) = [true] ∧
    (Evaluator.machine orStep).output (Runtime.encInput ⟨⟨3, [true], 0⟩, [false]⟩)
      (2 * (encData ⟨3, [true], 0⟩).length + 2 + 8) = [true] := by
  decide

example :
    let d := localQueryAccessData 3 [false, true] 0
    (Evaluator.machine orStep).output (Runtime.encInput ⟨d, [false, true, false]⟩)
      (2 * (encData d).length + 2 + 2 * Evaluator.width d) = [true] :=
  (show LocalSelfReductionQuery [false, true, false] [false, false, true] by decide)
    |>.runtime_evaluate orStep

/-! ### Live frame generation and native logspace consumption -/

private def genCut (x : List Bool) : ℕ := (x.headD false).toNat
private def genSuffix (x : List Bool) : List Bool := (x.take 1).map not
private def genData (x : List Bool) : Data := ⟨genCut x, genSuffix x, genCut x⟩

private theorem genCut_le (x : List Bool) : genCut x ≤ x.length := by
  cases x with
  | nil => decide
  | cons b xs => cases b <;> simp [genCut]

private theorem genData_logSpace : ComputableInLogSpace genData encBits encData := by
  have hh := ComputableInLogSpace.bitsHeadD false
  have hc : ComputableInLogSpace genCut encBits encNat :=
    (ComputableInLogSpace.of_finite (encIn := encBool) Bool.toNat).comp hh
  have hs : ComputableInLogSpace genSuffix encBits encBits :=
    (ComputableInLogSpace.bitsMap not).comp
      (ComputableInLogSpace.of_take_one (encIn := encBits) (encOut := encBits)
        (f := fun x => x.take 1) fun _ => rfl)
  exact (hc.pair (hs.pair hc)).congr fun _ => rfl

example :
    ComputableInLogSpace (fun x => delimit (word x (genCut x) (genSuffix x))) encBits encBits ∧
    ComputableInLogSpace (fun p : Bool × Bool => delimit [p.1, false])
      (encProd encBool encBool) encBits ∧
    word [false, true, true] (genCut [false, true, true]) (genSuffix [false, true, true]) =
      [true] ∧
    word [true, false, true] (genCut [true, false, true]) (genSuffix [true, false, true]) =
      [true, false] ∧
    delimit (word [] (genCut []) (genSuffix [])) = [false] ∧
    delimit (word [true] (genCut [true]) (genSuffix [true])) =
      [true, true, true, false, false] := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · apply Generate.consume ComputableInLogSpace.id genData_logSpace genCut_le
      (ComputableInLogSpace.of_delimit (encIn := encBits) (encOut := encBits)
        (f := delimit) fun _ => rfl) 16 2 1
    · intro x
      have hs : (genSuffix x).length ≤ 1 := by simp [genSuffix]
      have hc : (encNat (genCut x)).length ≤ 1 := by
        cases x with
        | nil => decide
        | cons b xs => cases b <;> norm_num [genCut, encNat_apply]
      simp only [genData, encData_apply, encDataFields, length_encProd, encBits_apply]
      nlinarith
    · intro x
      change (word x (genCut x) (genSuffix x)).length ≤ _
      rw [length_word _ _ _ (genCut_le x)]
      have hs : (genSuffix x).length ≤ 1 := by simp [genSuffix]
      simp only [encBits_apply, pow_one]
      have := genCut_le x
      omega
  · apply consume_localQuery
      (x := fun p : Bool × Bool => [p.1, true]) (cut := fun _ => 1)
      (ComputableInLogSpace.of_finite _) (ComputableInLogSpace.of_finite _)
      (ComputableInLogSpace.const _) (fun _ => by change 1 = 2 - Nat.clog 2 2; decide)
      (fun ⟨a, b⟩ => by cases a <;> cases b <;> decide) (fun _ => by simp)
      (ComputableInLogSpace.of_delimit (encIn := encBits) (encOut := encBits)
        (f := delimit) fun _ => rfl)

end CslibFrontierTests.VirtualWord
