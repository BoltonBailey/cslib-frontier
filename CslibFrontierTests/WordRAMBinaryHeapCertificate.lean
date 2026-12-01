/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Native.Certificate

/-! The retained adaptive insert/tie/decrease/extract client runs through the new single raw
heap program, after actual compact initialization. Each operation pays its canonical-result
identity suffix and
final halt; host
continuations and external argument delivery retain the existing DynamicProgram convention. -/

namespace CslibFrontierTests.WordRAMBinaryHeapCertificate

open Cslib Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure
open Cslib.DataStructure.PriorityQueue
open Cslib.DataStructure.PriorityQueue.BinaryHeap.Native
open Cslib.DataStructure.PriorityQueue.BinaryHeap (space)

noncomputable section

private def sampleClient : (indexedMinPQSpec 4 20).Client (Option (Fin 4 × ℕ)) := do
  (indexedMinPQSpec 4 20).call (.insert 2 8)
  (indexedMinPQSpec 4 20).call (.insert 1 8)
  (indexedMinPQSpec 4 20).call (.decreaseKey 2 0)
  (indexedMinPQSpec 4 20).call .extractMin

private def outsideMemory (a : ℕ) : ℕ := if a = 100 then 7 else 0

-- The same source client as the legacy regression, using the replacement fixed program.
example :
    ∃ y₀ y traces,
      ExecWithin 10 Program.code.initFresh ⟨Program.code.initRegs 4 10, outsideMemory⟩ y₀
        (2 * Initialize.realizes_reserve.factor + Initialize.realizes_metadata.factor) ∧
      y₀.mem 100 = 7 ∧
      (certificate (n := 4) (base := 10) (show Fits 10 (10 + space 4) by decide)
        (show Fits 10 20 by decide)).rep (IndexedMinPQ.empty 4) y₀ ∧
      Executes ((dynamicProgram 4 20).ExecOp 10) sampleClient y₀ (some (2, 0)) y traces ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        (indexedMinPQSpec 4 20).totalCost (fun _ o => operationTime o + 2)
          (IndexedMinPQ.empty 4) ((indexedMinPQSpec 4 20).clientHistory
            (IndexedMinPQ.empty 4) sampleClient) := by
  have hS : Fits 10 (10 + space 4) := by decide
  have hK : Fits 10 20 := by decide
  have hm : ∀ a, Fits 10 (outsideMemory a) := fun a => by unfold outsideMemory; split <;> decide
  have hz : ∀ a, (Block.mk 10 (space 4)).Owns a → outsideMemory a = 0 := by
    intro a ha
    have hne : a ≠ 100 := by dsimp only [Block.Owns, space] at ha; omega
    simp only [outsideMemory, ite_eq_right hne]
  obtain ⟨y₀, he, hm', _, hr₀⟩ := Representation.initFresh_rep
    (show Fits 10 4 by decide) hK ⟨Program.code.initRegs 4 10, outsideMemory⟩
    (Program.code.initRegs_bounded (by decide) (by decide) hm)
    (Program.code.initRegs_frontierReg 4 10) (Program.code.initRegs_nReg 4 10) hS hz
  have hhist : (indexedMinPQSpec 4 20).clientHistory (IndexedMinPQ.empty 4) sampleClient =
      [.insert 2 8, .insert 1 8, .decreaseKey 2 0, .extractMin] := rfl
  have hv : (indexedMinPQSpec 4 20).ValidHistory (IndexedMinPQ.empty 4)
      ((indexedMinPQSpec 4 20).clientHistory (IndexedMinPQ.empty 4) sampleClient) := by
    rw [hhist]
    simp [IndexedMinPQ.valid, IndexedMinPQ.step, IndexedMinPQ.empty]
  have hres : (indexedMinPQSpec 4 20).clientResult (IndexedMinPQ.empty 4) sampleClient =
      some (2, 0) := by decide
  obtain ⟨y, traces, hex, _, hcost⟩ := run_client_bound hS hK sampleClient hr₀ hv
  rw [hres] at hex
  refine ⟨y₀, y, traces, he, ?_, (certificate_rep_iff hS hK _ _).mpr hr₀, hex, hcost⟩
  rw [hm']
  rfl

/-- Lookup reads the retained first payload slot, independently of the extraction-key slot. -/
example (regs : Fin Program.registers → ℕ) (v : Fin 4)
    (hf : regs Program.code.outFlag = 1) (hv : regs Program.code.outV = 7) :
    nativeObservation (K := 20) (.getKey v) regs = some (some 7) := by
  simp only [nativeObservation, WordRAM.PQCode.nativeResultType, ResultType.decode,
    Function.comp_apply, WordRAM.PQCode.nativeResultBank, ↓reduceIte, hf, one_ne_zero,
    zero_add, hv, Option.map_some, Option.some.injEq]
  exact cast_eq _ _

/-- A noncanonical presence tag cannot be interpreted as a successful native lookup. -/
example (regs : Fin Program.registers → ℕ) (v : Fin 4)
    (hf : regs Program.code.outFlag = 2) :
    nativeObservation (K := 20) (.getKey v) regs = none := by
  simp only [nativeObservation, WordRAM.PQCode.nativeResultType, ResultType.decode,
    Function.comp_apply, WordRAM.PQCode.nativeResultBank, ↓reduceIte, hf,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Option.map_none]

/-- Extraction rejects an out-of-range handle even when its presence flag is well formed. -/
example (regs : Fin Program.registers → ℕ)
    (hf : regs Program.code.outFlag = 1) (hv : regs Program.code.outV = 4) :
    nativeObservation (n := 4) (K := 20) .extractMin regs = none := by
  simp only [nativeObservation, WordRAM.PQCode.nativeResultType, ResultType.decode,
    Function.comp_apply, WordRAM.PQCode.nativeResultBank, ↓reduceIte, hf, one_ne_zero,
    zero_add, hv, Nat.lt_irrefl, ↓reduceDIte, Option.bind_eq_bind, Option.bind_none,
    Option.map_none]

-- The domain is meaningful: decreasing an absent handle is not an admissible history.
example : ¬(indexedMinPQSpec 4 20).ValidHistory (IndexedMinPQ.empty 4) [.decreaseKey 2 0] := by
  simp [IndexedMinPQ.valid, IndexedMinPQ.empty]

/-- Non-vacuity of `BinaryHeap.Native.run_ops_exact_fresh` and `run_ops_exact_reusable` sharing
`PQCode.RunsOps` and `IndexedMinPQ.num*` with `FibonacciHeap`. -/
example :
    let ops : List (IndexedMinPQ.Op 4) :=
      [.insert 2 8, .insert 1 8, .decreaseKey 2 0, .getKey 2, .extractMin, .isEmpty]
    (∃ pc₀ x₀ t_init z t_ops,
      Runs 10 Program.code.initFreshProg ⟨0, ⟨Program.code.initRegs 4 10, outsideMemory⟩⟩
        ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step 10 Program.code.initFreshProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Program.code.RunsOps (K_max := 20) (space 4) 10 10 (IndexedMinPQ.empty 4) x₀ ops z t_ops ∧
      x₀.mem 100 = 7 ∧
      t_ops ≤ 146 * Backend.factor Program.family + 54) ∧
    (∃ pc₀ x₀ t_init z t_ops,
      Runs 10 Program.code.initClearProg ⟨0, ⟨Program.code.initRegs 4 10, fun _ => 77⟩⟩
        ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step 10 Program.code.initClearProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Program.code.RunsOps (K_max := 20) (space 4) 10 10 (IndexedMinPQ.empty 4) x₀ ops z t_ops ∧
      x₀.mem 100 = 77 ∧
      t_ops ≤ 146 * Backend.factor Program.family + 54) := by
  intro ops
  have hS : Fits 10 (10 + space 4) := by decide
  have hK : Fits 10 20 := by decide
  have hv : (indexedMinPQSpec 4 20).ValidHistory (IndexedMinPQ.empty 4) ops := by
    simp [ops, StateTransitionSpec.ValidHistory, IndexedMinPQ.valid, IndexedMinPQ.step,
      IndexedMinPQ.empty]
  have hlog : Nat.log 2 4 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
  have hnot : 100 ∉ (Block.mk 10 (space 4)).footprint := by
    rw [Block.mem_footprint, Block.Owns]; dsimp only [space]; omega
  constructor
  · have hm : ∀ a, Fits 10 (outsideMemory a) := fun a => by unfold outsideMemory; split <;> decide
    have hz : ∀ a ∈ (Block.mk 10 (space 4)).footprint, outsideMemory a = 0 := by
      intro a ha
      rw [Block.mem_footprint, Block.Owns] at ha
      have hne : a ≠ 100 := by dsimp only [space] at ha; omega
      simp only [outsideMemory, ite_eq_right hne]
    obtain ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hmod₀, hruns, _, ht_ops⟩ :=
      run_ops_exact_fresh hS hK hm hz ops hv
    refine ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hruns, hmod₀ 100 hnot, ?_⟩
    simp only [ops, IndexedMinPQ.numQueries, IndexedMinPQ.numInserts,
      IndexedMinPQ.numDecreaseKeys, IndexedMinPQ.numExtractMins, hlog] at ht_ops
    omega
  · obtain ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hmod₀, hruns, _, ht_ops⟩ :=
      run_ops_exact_reusable hS hK (fun _ => show Fits 10 77 by decide) ops hv
    refine ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hruns, hmod₀ 100 hnot, ?_⟩
    simp only [ops, IndexedMinPQ.numQueries, IndexedMinPQ.numInserts,
      IndexedMinPQ.numDecreaseKeys, IndexedMinPQ.numExtractMins, hlog] at ht_ops
    omega

end

end CslibFrontierTests.WordRAMBinaryHeapCertificate
