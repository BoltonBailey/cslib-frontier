/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.ElementDistinctnessRAM
meta import CslibFrontier.Algorithms.WordRAM.ElementDistinctnessRAM
import Cslib.Computability.Circuit.Full
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.RoutingNetwork
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BatchPrice
import CslibFrontier.Computability.Circuit.InnerSize
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.BatchVolume
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.Sorting
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.NoPortsVolume
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.UniversalVerifier
import CslibFrontier.Computability.Circuit.Frontier.Compiler.OpenBitNetwork

/-!
# Element distinctness RAM, routing, sorting, and volume tests

Consolidated tests for logarithmic-cost element-distinctness RAM, routing networks, bitonic
sorting, and volume bounds.
-/

set_option linter.privateModule false

/-! ## Logarithmic-cost element-distinctness clients -/
namespace Section_ElementDistinctnessRAM
namespace CslibFrontierTests.ElementDistinctnessRAM

open Cslib Cslib.WordRAM Cslib.Algorithms.WordRAM.ElementDistinctness

private def result (input : List ℕ) : ℕ × Bool :=
  let s := RAM.run paddedRamProgram 250 (RAM.State.init (ToRAM.paddedInput 12 input))
  (s.regs.output, decide (s.isHalted paddedRamProgram))

/-- info: [(1, true), (1, true), (1, true), (0, true)] -/
#guard_msgs in
#eval [result [], result [0], result [0, 1], result [1, 1]]

private def preparedResult (input : List ℕ) : ℕ × Bool :=
  let s := RAM.run ramProgram 350 (RAM.State.init (RAM.Input.encode 5 input))
  (s.regs.output, decide (s.isHalted ramProgram))

/-- info: [(1, true), (1, true), (1, true), (0, true)] -/
#guard_msgs in
#eval [preparedResult [], preparedResult [0], preparedResult [0, 1], preparedResult [1, 1]]

/-- The empty-list time bound is non-vacuous and includes the target's explicit halt path. -/
example : RAM.HaltsWithResultInTime RAM.logCost paddedRamProgram (ToRAM.paddedInput 12 [])
    1 2448 := by
  simpa using haltsWithResultInTime_nodup_padded ⟨[], by simp⟩

/-- A duplicate instance uses the same fixed target program and logarithmic-cost theorem. -/
example : RAM.HaltsWithResultInTime RAM.logCost paddedRamProgram (ToRAM.paddedInput 12 [1, 1])
    0 (2448 * 3 * 2) := by
  simpa [show Nat.log 2 3 = 1 by decide] using
    haltsWithResultInTime_nodup_padded ⟨[1, 1], by simp⟩

/-- The end-to-end theorem includes preparation even for the empty list. -/
example : RAM.HaltsWithResultInTime RAM.logCost ramProgram (RAM.Input.encode 5 []) 1 2735 := by
  simpa using haltsWithResultInTime_nodup ⟨[], by simp⟩

/-- The duplicate case uses the same fixed program with the smaller external scratch prefix. -/
example : RAM.HaltsWithResultInTime RAM.logCost ramProgram (RAM.Input.encode 5 [1, 1])
    0 (2735 * 3 * 2) := by
  simpa [show Nat.log 2 3 = 1 by decide] using haltsWithResultInTime_nodup ⟨[1, 1], by simp⟩

end CslibFrontierTests.ElementDistinctnessRAM
end Section_ElementDistinctnessRAM

/-! ## The incoming records can be distinct while both tags request address zero. One unused -/
namespace Section_ElementDistinctnessRouting
open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness Finset
open Cslib.Circuits Cslib.Circuits.Frontier

private def payload (i : Fin 2) : BitString 1 := fun _ => i = 1

private def word (j : Fin 2) (x : BitString 1) :=
  Fin.append (BitString.indexBits j) x

private def test (tag : Fin 2 → Fin 2) (y : Fin 2 → BitString 1) (S : Finset (Fin 2)) :=
  elementDistinctness _ _ (comparisonInput (fun i => word (tag i) (payload i))
    (fun j => word j (y j)) S)

example : test (fun _ => 0) payload ∅ = true ∧ test (fun _ => 0) payload {1} = true := by
  decide

example : (∑ S : Finset (Fin 2), if test (fun _ => 0) payload S then (-1 : ZMod 2) ^ #S else 0)
    = 0 := by decide

private def twoRows (tag input output : Fin 2 → Bool) : RoutingBit 1 → Bool
  | .tag i _ => tag i
  | .input i _ => input i
  | .output i _ => output i

-- The same network extracted from a circuit for five six-bit records accepts a swap and
-- rejects a repeated destination. Five is strictly between two dyadic list lengths.
example :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (M : OpenBitNetwork (ZMod 2) (RoutingBit 1) V E), M.Trivalent ∧
        M.contraction (twoRows (· == 0) (· == 0) (· == 1)) = 1 ∧
        M.contraction (twoRows (fun _ => false) (· == 0) (· == 0)) = 0 := by
  obtain ⟨C, hc, _⟩ := exists_computes_size_eq_complexity (I := fullInterpretation (k := 2))
    (f := single (elementDistinctness 5 (2 * Nat.clog 2 5)))
  obtain ⟨V, E, iV, iE, dE, M, ht, _, heval⟩ := exists_routingNetwork_of_computes
    (h := 1) (by decide) (by decide) fullInterpretation C C.fanInAtMost_fullSignature hc (ZMod 2)
  refine ⟨V, E, iV, iE, dE, M, ht, ?_, ?_⟩
  · have hswap : TaggedPermutation (twoRows (· == 0) (· == 0) (· == 1)) := by
      unfold TaggedPermutation Function.Bijective Function.Injective Function.Surjective
      decide
    simp [heval, hswap]
  · have hrepeat : ¬TaggedPermutation (twoRows (fun _ => false) (· == 0) (· == 0)) := by
      unfold TaggedPermutation Function.Bijective Function.Injective Function.Surjective
      decide
    simp [heval, hrepeat]

-- The source's maximum batch t = 2n fits the numerical compiler transfer.
example : (1 : ℝ) * (4 * (3 * 2 * 1) : ℕ) ≤ 4 * 1 * 24 := by
  apply BatchPrice.gain_mul_ports_le_four_mul_volume_of_compiler
    (n := 2) (h := 1) (t := 4) (ℓ := 6) (volume := 24) (D := 1) (rounds := 2)
    (x := fun _ => 2) (gain := 1) (boundary := 0) (K := 1) <;> norm_num
  intro j _ _
  refine ⟨1, le_rfl, le_rfl, ?_⟩
  positivity

example : (∑ S : Finset (Fin 2), if test Fin.rev (payload ∘ Fin.rev) S then (-1 : ℤ) ^ #S else 0)
    = 1 := by decide

example : (∑ S : Finset (Fin 2), if test id (payload ∘ Fin.rev) S then (-1 : ℤ) ^ #S else 0)
    = 0 := by decide
end Section_ElementDistinctnessRouting

/-! ## A repeated word can occur at opposite ends of the input. Empty words are all equal, -/
namespace Section_ElementDistinctnessSorting
open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness

private def words (last : BitString 2) : BitString (BitonicSort.arity 2 * 2) :=
  BitString.blocksEquiv.symm ![![true, false], ![false, true], ![false, false], last]

example :
    (sortingCircuit 2 2).eval interpretation (words ![true, false]) 0 = false ∧
    (sortingCircuit 2 2).eval interpretation (words ![true, true]) 0 = true := by
  simp only [eval_sortingCircuit, elementDistinctness]
  decide

example :
    (sortingCircuit 0 0).eval interpretation Fin.elim0 0 = true ∧
    (sortingCircuit 1 0).eval interpretation Fin.elim0 0 = false := by
  simp only [eval_sortingCircuit, elementDistinctness]
  decide

example : batchVolume ℕ 3 0 = 0 :=
  Nat.eq_zero_of_le_zero (batchVolume_le_sorting ℕ (by decide) 0)
end Section_ElementDistinctnessSorting

/-! ## Pin four three-bit records down to two one-bit records. This uses all two available fixed -/
namespace Section_ElementDistinctnessVolumeToSize
open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.ElementDistinctness
  Cslib.Circuits.Frontier

example :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (M : OpenBitNetwork (ZMod 2) (Fin 2) V E), M.Trivalent ∧
        M.contraction ![false, true] = 1 ∧ M.contraction ![true, true] = 0 := by
  obtain ⟨C, hc, _⟩ := exists_computes_size_eq_complexity (I := fullInterpretation (k := 2))
    (f := single (elementDistinctness 4 3))
  obtain ⟨V, E, iV, iE, dE, N, ht, _, heval⟩ :=
    Compiler.exists_trivalent_openBitNetwork C fullInterpretation (ZMod 2)
      C.fanInAtMost_fullSignature
  obtain ⟨M, _, hM, _, h⟩ := exists_pin_distinctness (m := 2) (k := 1)
    (by decide) (by decide) (by decide) N ht fun x => by
      simpa only [hc x, single] using heval x
  refine ⟨V, E, iV, iE, dE, M, hM, ?_, ?_⟩
  · rw [h, show elementDistinctness 2 1 ![false, true] = true by decide]
    rfl
  · rw [h, show elementDistinctness 2 1 ![true, true] = false by decide]
    rfl


open Filter in
example (K : Type) [Field K] (hno : ¬Cslib.PartyTensor.HasPorts K) (A : ℝ) :
    ∀ᶠ m : ℕ in atTop, A * (m * (2 * Nat.clog 2 m) : ℕ) <
      complexity (fullInterpretation (k := 2))
        (single (elementDistinctness m (2 * Nat.clog 2 m))) :=
  eventually_gt_mul_of_log_power (ε := 1 / 4) (by norm_num) (by norm_num)
    (eventually_complexity_of_not_hasPorts K hno (by norm_num)) A

/-- The polynomial-size universal signed verifier evaluates `universalCount` over both `ℤ` and
`ZMod 2`, returning `0` on the empty input word (which is not a framed machine description). -/
example :
    ∃ (ver : (ℓ : ℕ) → Circuit (fullSignature 2 Bool) (ℓ + ℓ ^ 100) 2) (A : ℕ),
      (∀ᶠ ℓ : ℕ in Filter.atTop, ℓ + ℓ ^ 100 + (ver ℓ).size + 1 ≤ ℓ ^ A) ∧
      signedPathCount ℤ (ver 0) Fin.elim0 = 0 ∧
      signedPathCount (ZMod 2) (ver 0) Fin.elim0 = 0 := by
  obtain ⟨ver, A, hpoly, hval⟩ := exists_universalSignedVerifier
  refine ⟨ver, A, hpoly, ?_, ?_⟩
  · rw [hval ℤ 0 Fin.elim0]; decide
  · rw [hval (ZMod 2) 0 Fin.elim0]
    have h0 : Turing.MultiTapeTM.Universal.Signed.universalCount
        (List.ofFn (Fin.elim0 : Fin 0 → Bool)) = 0 := by decide
    rw [h0]
    rfl

end Section_ElementDistinctnessVolumeToSize
