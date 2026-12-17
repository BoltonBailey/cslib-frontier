/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Boolean.Tableau.BitonicTrace
import Mathlib.Tactic.FinCases

/-!
# Tests for `CslibFrontier.Computability.Circuit.Boolean.Tableau.BitonicTrace`

Concrete boundary and functional witnesses for the reused `bitonicLayerParams` and
`xorBitonicSort` interface, `outView`, `inputSymAt`, and
`acceptsAtTime_iff_exists_bitonicTraceWitness`.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Boolean.Tableau.BitonicTrace

open Cslib Cslib.BitonicSort Cslib.Circuits.Boolean.Tableau Turing MultiTapeNTM

/-- A 1-work-tape NTM that writes `true` at cell `0`, moves right then left, and outputs the
read symbol before halting in `3 = 2 ^ 2 - 1` steps. -/
def writeReadNTM : MultiTapeNTM 1 Bool (Fin 3) where
  q₀ := 0
  Tr q _ work a :=
    match q with
    | 0 => a = ⟨0, fun _ => (some (some true), 1), none, some 1⟩
    | 1 => a = ⟨0, fun _ => (none, -1), none, some 2⟩
    | 2 => a = ⟨0, fun _ => (none, 0), work 0, none⟩

/-- A machine with no transitions never has a valid bitonic trace witness. -/
def stuckNTM : MultiTapeNTM 1 Bool Unit where
  q₀ := ()
  Tr _ _ _ _ := False

-- Concrete `bitonicLayerParams` schedule and triangular length for `m = 3, 4`.
example : bitonicLayerParams 3 = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)] := rfl
example : (bitonicLayerParams 4).length = 10 ∧ numBitonicLayers 4 = 10 := ⟨rfl, rfl⟩

-- `xorBitonicSort` sorts an unsorted `8`-element array in ascending order.
example :
    xorBitonicSort (fun n : ℕ => n) 3 true ![5, 1, 7, 3, 6, 2, 8, 0] =
      ![0, 1, 2, 3, 5, 6, 7, 8] := by
  funext i
  fin_cases i <;> decide

-- `outView` and `outViewStep` boundaries on `[]`, `[true]`, `[false]`, and `[true, false]`.
example : outView [] = 0 ∧ outView [true] = 1 ∧ outView [false] = 2 ∧
    outView [true, false] = 2 := by decide
example : outViewStep 0 (some true) = 1 ∧ outViewStep 1 (some false) = 2 := by decide

-- `inputSymAt` boundaries at `0`, in-bounds indices, and `x.length + 1`.
example : inputSymAt [true, false] 0 = none ∧
    inputSymAt [true, false] 1 = some true ∧
    inputSymAt [true, false] 2 = some false ∧
    inputSymAt [true, false] 3 = none := by decide

-- `writeReadNTM` accepts `[]` in `3 = 2 ^ 2 - 1` steps, yielding a valid `BitonicTraceWitness`.
example : ∃ w : BitonicTraceWitness writeReadNTM [] 2, w.Valid (by decide : 1 ≤ 2) := by
  rw [← acceptsAtTime_iff_exists_bitonicTraceWitness writeReadNTM [] (by decide : 1 ≤ 2)]
  let c₀ := writeReadNTM.initCfg []
  let c₁ : Cfg 1 Bool (Fin 3) [] :=
    ⟨some 1, 1, fun _ z => if z = 0 then some true else none, fun _ => 1, []⟩
  let c₂ : Cfg 1 Bool (Fin 3) [] :=
    ⟨some 2, 1, fun _ z => if z = 0 then some true else none, fun _ => 0, []⟩
  let c₃ : Cfg 1 Bool (Fin 3) [] :=
    ⟨none, 1, fun _ z => if z = 0 then some true else none, fun _ => 0, [true]⟩
  have h01 : writeReadNTM.Step c₀ c₁ := by
    refine ⟨⟨0, fun _ => (some (some true), 1), none, some 1⟩, rfl, ?_⟩
    ext _ z <;> simp [c₀, c₁, MultiTapeNTM.initCfg, Cfg.init, Action.apply, Function.update]
  have h12 : writeReadNTM.Step c₁ c₂ := by
    refine ⟨⟨0, fun _ => (none, -1), none, some 2⟩, rfl, ?_⟩
    apply Cfg.ext rfl rfl (funext fun _ => rfl) (funext fun _ => rfl) rfl
  have h23 : writeReadNTM.Step c₂ c₃ := by
    refine ⟨⟨0, fun _ => (none, 0), some true, none⟩, rfl, ?_⟩
    apply Cfg.ext rfl rfl (funext fun _ => rfl) (funext fun _ => rfl) rfl
  let p : writeReadNTM.ComputationPath [] :=
    ⟨⟨3, ![c₀, c₁, c₂, c₃], fun i => by
      fin_cases i
      · exact h01
      · exact h12
      · exact h23⟩, rfl⟩
  exact ⟨p, rfl, rfl, rfl⟩

-- `stuckNTM` has no valid `BitonicTraceWitness` for `m = 1`.
example : ¬ ∃ w : BitonicTraceWitness stuckNTM [] 1, w.Valid (le_refl 1) := by
  rw [← acceptsAtTime_iff_exists_bitonicTraceWitness stuckNTM [] (le_refl 1)]
  rintro ⟨p, htime, -⟩
  have hlen : p.length = 1 := htime
  have hstep := p.step ⟨0, by rw [hlen]; exact Nat.one_pos⟩
  have h0 : p.toFun (⟨0, by rw [hlen]; exact Nat.one_pos⟩ : Fin p.length).castSucc =
      stuckNTM.initCfg [] := p.head_eq
  rw [h0] at hstep
  obtain ⟨_, hfalse, _⟩ := hstep
  exact hfalse

end CslibFrontierTests.Computability.Circuit.Boolean.Tableau.BitonicTrace
