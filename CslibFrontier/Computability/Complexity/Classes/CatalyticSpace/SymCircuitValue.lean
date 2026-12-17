/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.ThresholdLayer
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.Encoding
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.Driver

/-!
# Bounded-depth normalized symmetric-circuit value problem in `CL`

This module formalizes Slice 3B of tracked issue `#473`: compiling the prime-free 4-call iterative
catalytic symmetric-layer stack machine (`Cslib.Catalytic.symLayerIterStep` from
`CslibFrontier.Computability.Catalytic.ThresholdLayer`) into a native `CatalyticCounterProgram`
over `Turing.MultiTapeTM` to prove that the logarithmic-depth normalized symmetric-circuit value
language lies in deterministic catalytic logarithmic space:

* `Cslib.Complexity.symCircuitValueLang_mem_CL`:
  `symCircuitValueLang c ∈ CL encBits` for every logarithmic depth factor `c : ℕ`.

The binary input format `Cslib.Complexity.encSymCircuitValue` encodes a normalized
`SymCircuitValueInstance` as a unary header `1^d 0 1^s 0 1^m 0 1^n 0 1^out 0` followed by five
flat bit arrays (thermometer gate depths, one-hot leaf specifications, slot-indexed one-hot child
lists preserving multiplicity, accepting Hamming-weight bitvectors, and the `n`-bit input). Every
`SymLayerCircuit` (and hence every `Circuit Unbounded.extSignature n 1` covering `majority`,
`threshold`, `modGate q`, `AND`, `OR`, and `NOT` via `SymLayerCircuit.ofExtCircuit`) normalizes
cleanly into `SymCircuitValueInstance` while preserving exact evaluation.

The catalytic counter program adapts the catalytic-space framework of Buhrman, Cleve, Koucký, Loff,
and Speelman [BuhrmanCleveKouckyLoffSpeelman2014] to the prime-free indirect-address `ZMod (2 ^ k)`
layer engine (`k = minBitWidth m = ⌊log₂ m⌋ + 1`, `2 ^ k ≤ 2 * m + 2`), validating arbitrary input
bitstrings without touching the catalytic tape on malformed inputs, saving the initial top-level
output cell `ρ := (out d outGate).val`, running `symLayerIterStep` forward (`+`), reading the output
bit `ρ' ≠ ρ`, and running `symLayerIterStep` backward (`-`) to restore the catalytic tape
bit-for-bit.

**Scope:** This module proves `symCircuitValueLang c ∈ CL encBits` directly on `MultiTapeTM` via
`CatalyticCounterProgram.mem_CL`. Logspace uniformity reductions from `L`-uniform `TC¹` and
`L`-uniform `AC¹[q]` into `symCircuitValueLang c` remain tracked downstream in `#473`.

## Main definitions

* `Cslib.Complexity.SymCircuitValueInstance`: normalized symmetric-circuit value instance with
  canonicalized unused fields on leaf and internal gates (re-exported from `Encoding.lean`).
* `Cslib.Complexity.SymCircuitValueInstance.ofSymLayerCircuit`: canonical normalizer from any
  `SymLayerCircuit` instance (re-exported from `Encoding.lean`).
* `Cslib.Complexity.encSymCircuitValue`: injective unary-header plus flat bit-table encoding of
  `SymCircuitValueInstance` into `List Bool` (re-exported from `Encoding.lean`).
* `Cslib.Complexity.symCircuitValueLang`: bounded-depth normalized symmetric-circuit value
  language `symCircuitValueLang c : Set (List Bool)` accepting valid encodings with
  `maxDepth ≤ c * (Nat.log2 w.length + 1)` that evaluate to `true` (re-exported from
  `Encoding.lean`).

## Main results

* `Cslib.Complexity.SymCircuitValueInstance.eval_ofSymLayerCircuit`: normalization preserves exact
  circuit evaluation (re-exported from `Encoding.lean`).
* `Cslib.Complexity.encSymCircuitValue_mem_symCircuitValueLang_iff`,
  `Cslib.Complexity.ofSymLayerCircuit_mem_symCircuitValueLang_iff`: exact membership
  characterization for valid and normalized circuit instances (re-exported from `Encoding.lean`).
* `Cslib.Complexity.symCircuitValueLang_mem_CL`: **`symCircuitValueLang c ∈ CL encBits`** for
  every `c : ℕ`.

## Implementation notes

The proof is organized into six cohesive submodules under `SymCircuitValue/`:

* `Encoding.lean`: normalized instances, flat binary encoding, section offsets, and language.
* `Validation.lean`: structural bit-level validity records (`ValidWord`, `ValidCAAt`) and
  instance reconstruction.
* `Program.lean`: the 254-instruction `symCvpProgram`, block placements, and low-level catalytic
  cell primitives.
* `Verify.lean`: header parsing, setup, structural validation loops, and `kSetupBlock`.
* `LayerOps.lean`: exact bank-level specs for `applyLeaves`, `bumpTbl`, `addChildSums`, and
  `accumLookup`.
* `Driver.lean`: iterative base-19 stack simulation, forward/backward driver, and valid-word
  execution.

This umbrella module re-exports the public encoding and language API while keeping all counter
program and validation internals private to the proof of `symCircuitValueLang_mem_CL`.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/

public section

namespace Cslib.Complexity

open SymCircuitValue SymCircuitValueInstance

/-- **Main Slice 3B theorem**: for every logarithmic depth factor `c : ℕ`, the bounded-depth
normalized symmetric-circuit value language lies in deterministic catalytic logarithmic space
(`symCircuitValueLang c ∈ CL encBits`), compiled directly onto `Turing.MultiTapeTM` via
`CatalyticCounterProgram.mem_CL` (adapting [BuhrmanCleveKouckyLoffSpeelman2014] to the prime-free
4-call `ZMod (2 ^ k)` layer engine). -/
theorem symCircuitValueLang_mem_CL (c : ℕ) :
    symCircuitValueLang c ∈ CL Turing.MultiTapeTM.encBits := by
  refine (symCvpProgram c).mem_CL (10 * c + 6) symCatPoly fun w τ hτ => ?_
  set B := symCvpBound c w.length
  have hcodeLen : (symCvpProgram c).code.length = lblCodeLen := symCvpProgram_code_length c
  have hrej_of_notValid : (¬ ∃ d s m n out, ValidWord c w d s m n out) →
      (open scoped Classical in decide (w ∈ symCircuitValueLang c)) = false := fun hnv => by
    open scoped Classical in
    rw [decide_eq_false_iff_not]
    rintro ⟨I, rfl, hdepth, _⟩
    exact hnv ⟨I.circuit.maxDepth, I.circuit.numGates, I.circuit.maxFanIn, I.circuit.numInputs,
      I.outGate.val, validWord_of_instance I hdepth⟩
  -- Phase 1: parse the unary header and run `setupBlock` (rejecting malformed words immediately).
  rcases reaches_hdr_setup c w τ with
    ⟨rgV, d, s, m, n, out, hrunH, hBV, hlenV, hout_s, hlenW, hhdrW, hdcap, hS⟩ |
    ⟨hnv, cEnd, hrunR, hHalt⟩
  · have hhdr_le : depthOffset d s m n out ≤ w.length := by
      rw [hlenW]
      simp only [encodedLength, inputOffset, acceptOffset, childOffset, leafOffset]
      omega
    obtain ⟨_, _, hL1⟩ := symCvp_poly_bounds (c := c) (L := w.length)
    simp only [depthOffset] at hhdr_le
    have hm1B : m + 1 ≤ B := by omega
    have hn2B : n + 2 ≤ B := by omega
    have huniq : ∀ d' s' m' n' out', ValidWord c w d' s' m' n' out' →
        d' = d ∧ s' = s ∧ m' = m ∧ n' = n ∧ out' = out := fun _ _ _ _ _ hv =>
      validWord_header_unique hhdrW hv
    have hrej_at : ∀ {rgR : List ℕ},
        (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
          ((symCvpProgram c).initCfg τ) ⟨lblRej, rgR, τ⟩ →
        (∀ x ∈ rgR, x ≤ B) → rgR.length = 30 → (ValidWord c w d s m n out → False) →
        ∃ cEnd, (symCvpProgram c).Reaches w ((symCvpProgram c).Running B)
            ((symCvpProgram c).initCfg τ) cEnd ∧
          (∀ x ∈ cEnd.regs, x ≤ B) ∧ cEnd.regs.length = 30 ∧
          cEnd.label ≤ (symCvpProgram c).code.length ∧ cEnd.cat = τ ∧
          (symCvpProgram c).instr cEnd.label =
            .halt (open scoped Classical in decide (w ∈ symCircuitValueLang c)) := by
      intro rgR htoRej hBR hlenR hnot
      obtain ⟨cEnd, hEnd, hrest⟩ := rej_halt_cfg c (w := w) (cat := τ) hBR hlenR
      have hnv : ¬ ∃ d' s' m' n' out', ValidWord c w d' s' m' n' out' := by
        rintro ⟨d', s', m', n', out', hv⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := huniq d' s' m' n' out' hv
        exact hnot hv
      exact ⟨cEnd, htoRej.trans hEnd, hrest.regs_le, hrest.regs_length,
        hcodeLen.symm ▸ hrest.label_le, hrest.cat_eq,
        by rw [hrej_of_notValid hnv]; exact hrest.instr_halt⟩
    -- Phase 2: run `valDepth`, `valLeaf`, and `valCA`; assemble `ValidWord` on success.
    rcases reaches_valDepth c hlenW rgV τ hBV hlenV hS with
      ⟨hDMono, rgL, hrunD, hBL, hlenL, hSL⟩ | ⟨hnD, rgR, hrunD, hBR, hlenR⟩
    · rcases reaches_valLeaf c hlenW hn2B rgL τ hBL hlenL hSL with
        ⟨hLeafCnt, rgCA, hrunL, hBCA, hlenCA, hSCA⟩ | ⟨hnL, rgR, hrunL, hBR, hlenR⟩
      · rcases reaches_valCA c hlenW hm1B rgCA τ hBCA hlenCA hSCA with
          ⟨hCAOk, rgK, hrunCA, hBK, hlenK, hSK⟩ | ⟨hnCA, rgR, hrunCA, hBR, hlenR⟩
        · have hVW : ValidWord c w d s m n out :=
            { out_lt := hout_s
              len_eq := hlenW
              hdr_eq := hhdrW
              depth_cap := hdcap
              depth_mono := hDMono
              leaf_count := hLeafCnt
              child_zero := fun g hg h0 => ((hCAOk g hg).leaf_valid h0).child_zero
              child_pos_unique := fun g hg hpos => ((hCAOk g hg).internal_valid hpos).child_unique
              child_pos_prefix := fun g hg hpos => ((hCAOk g hg).internal_valid hpos).child_prefix
              child_pos_depth := fun g hg hpos => ((hCAOk g hg).internal_valid hpos).child_depth
              acc_zero := fun g hg h0 => ((hCAOk g hg).leaf_valid h0).acc_zero
              acc_pos_le := fun g hg hpos => ((hCAOk g hg).internal_valid hpos).acc_le }
          -- Phase 3: hand off the validated word to `symCircuitValue_valid_run`.
          obtain ⟨cEnd, htail, hHalt⟩ :=
            symCircuitValue_valid_run c hτ hVW rgK hBK hlenK hSK
          exact ⟨cEnd, (((hrunH.trans hrunD).trans hrunL).trans hrunCA).trans htail,
            hHalt.regs_le, hHalt.regs_length, hcodeLen.symm ▸ hHalt.label_le, hHalt.cat_eq,
            hHalt.instr_halt⟩
        · exact hrej_at (((hrunH.trans hrunD).trans hrunL).trans hrunCA) hBR hlenR fun hv =>
            hnCA fun g hg => hv.validCAAt hg
      · exact hrej_at ((hrunH.trans hrunD).trans hrunL) hBR hlenR fun hv => hnL hv.leaf_count
    · exact hrej_at (hrunH.trans hrunD) hBR hlenR fun hv => hnD hv.depth_mono
  · exact ⟨cEnd, hrunR, hHalt.regs_le, hHalt.regs_length, hcodeLen.symm ▸ hHalt.label_le,
      hHalt.cat_eq, by rw [hrej_of_notValid hnv]; exact hHalt.instr_halt⟩

end Cslib.Complexity
