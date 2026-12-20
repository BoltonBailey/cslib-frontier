/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.ThresholdLayer
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.Encoding
public import CslibFrontier.Computability.Complexity.Classes.LogCFL
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL.Inclusions
import CslibFrontier.Computability.Circuit.Boolean.UniformTC
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.SymCircuitValue.Driver
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.LogSpace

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
`CatalyticCounterProgram.mem_CL`, and establishes the uniform catalytic-space circuit inclusions
`LogspaceUniformTC 1 ⊆ CL encBits`, `LogspaceUniformACMod q 1 ⊆ CL encBits`,
`LogspaceUniformAC 1 ⊆ CL encBits`, and `LogCFL encBits ⊆ CL encBits` by an explicit logspace
layering reduction from arbitrary unlayered `Unbounded.extSignature` circuits into
`symCircuitValueLang`.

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
* `Cslib.Complexity.LogspaceUniformTC_one_subset_CL`: **`LogspaceUniformTC 1 ⊆ CL encBits`**.
* `Cslib.Complexity.LogspaceUniformACMod_one_subset_CL`:
  **`LogspaceUniformACMod q 1 ⊆ CL encBits`**.
* `Cslib.Complexity.LogspaceUniformAC_one_subset_CL`: **`LogspaceUniformAC 1 ⊆ CL encBits`**.
* `Cslib.Complexity.LogCFL_subset_CL`: **`LogCFL encBits ⊆ CL encBits`**.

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
* [H. Venkateswaran, *Properties that characterize LOGCFL*][Venkateswaran1991]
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

/-! ### Explicit logspace layering of `Unbounded.extSignature` circuits -/

section UniformExtToCL

open Cslib.Catalytic Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

private theorem mul_add_mod_eq {a b m : ℕ} (hb : b < m) : (a * m + b) % m = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private theorem extWireCount_pos {n : ℕ} (c : Circuit Unbounded.extSignature n 1) :
    0 < n + c.size := by
  have h := Wire.toNat_lt (c.outputs 0)
  omega

private def extEncodedLen {n : ℕ} (c : Circuit Unbounded.extSignature n 1) : ℕ :=
  (Unbounded.encExtCircuit 1 ⟨n, c⟩).length

private theorem extArity_le_encodedLen {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (i : Fin c.size) : (c.program.lines i).op.arity ≤ extEncodedLen c := by
  let g := (c.program.lines i).code
  have hg : g ∈ c.code.1 := by
    change g ∈ c.program.code
    rw [Program.code_eq_ofFn_lines]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have hrow := length_le_encList_of_mem (Circuit.encGate Unbounded.encExtOp) hg
  have hwires := length_le_length_encList encNat g.2
  change Unbounded.extSignature.Arity (c.program.lines i).op ≤ _
  rw [← Line.length_code_snd]
  change g.2.length ≤ _
  rw [extEncodedLen, Circuit.encCircuit_apply, length_encProd, Circuit.encCode, length_encProd]
  rw [Circuit.encGate, length_encProd] at hrow
  dsimp only [Circuit.encGate] at *
  omega

private def layeredD (k n : ℕ) : ℕ :=
  k * (Nat.log2 n + 1)

private def layeredW {n : ℕ} (c : Circuit Unbounded.extSignature n 1) : ℕ :=
  n + c.size

private theorem mod_layeredW_sub_lt {n : ℕ} (c : Circuit Unbounded.extSignature n 1) {g : ℕ}
    (hw : ¬ g % layeredW c < n) : g % layeredW c - n < c.size := by
  have hlt : g % layeredW c < layeredW c := Nat.mod_lt g (extWireCount_pos c)
  have hW : layeredW c = n + c.size := rfl
  omega

private theorem wire_toNat_lt_layeredW {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (u : Wire n c.size) : u.toNat < layeredW c :=
  Wire.toNat_lt u

private def layeredS {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (k : ℕ) : ℕ :=
  (layeredD k n + 1) * layeredW c

private def layeredM {n : ℕ} (c : Circuit Unbounded.extSignature n 1) : ℕ :=
  extEncodedLen c + 1

private def layeredPrevGate {n : ℕ} (c : Circuit Unbounded.extSignature n 1) {D : ℕ}
    {g : ℕ} (hg : g < (D + 1) * layeredW c) {w : ℕ} (hw : w < layeredW c) :
    Fin ((D + 1) * layeredW c) :=
  ⟨(g / layeredW c - 1) * layeredW c + w, by
    have hℓ_lt : g / layeredW c < D + 1 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hg (Nat.mul_comm _ _))
    have hℓ_le : g / layeredW c - 1 ≤ D := by omega
    nlinarith⟩

/-- Explicit depth-`D` layered `SymLayerCircuit` duplicating every wire of an arbitrary (possibly
unlayered) `Unbounded.extSignature` circuit `c` across layers `0..D`. Gate `ℓ * (n + c.size) + w`
sits at fixed depth `ℓ`, avoiding any logspace DAG-depth computation. -/
private def layeredExtCircuit {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (D : ℕ)
    (extraF : ℕ → Finset ℕ) (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) : SymLayerCircuit where
  numInputs := n
  numGates := (D + 1) * layeredW c
  maxDepth := D
  maxFanIn := layeredM c
  gateDepth idx := idx.val / layeredW c
  leafSpec idx :=
    if idx.val / layeredW c = 0 then
      if h : idx.val % layeredW c < n then .input ⟨idx.val % layeredW c, h⟩ else .const false
    else .const false
  children idx :=
    if _ : idx.val / layeredW c = 0 then []
    else if hw : idx.val % layeredW c < n then
      [layeredPrevGate c (D := D) idx.isLt (Nat.mod_lt idx.val (extWireCount_pos c))]
    else
      let line := c.program.lines ⟨idx.val % layeredW c - n, mod_layeredW_sub_lt c hw⟩
      (List.finRange line.op.arity).map fun a =>
        layeredPrevGate c (D := D) idx.isLt (wire_toNat_lt_layeredW c (line.wires a))
  acceptSet idx :=
    if idx.val / layeredW c = 0 then ∅
    else if hw : idx.val % layeredW c < n then {1}
    else extOpAcceptSet extraF
      (c.program.lines ⟨idx.val % layeredW c - n, mod_layeredW_sub_lt c hw⟩).op
  gateDepth_le idx := by
    have hℓ_lt : idx.val / layeredW c < D + 1 :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    omega
  child_depth_lt idx hpos h hh := by
    have hW : 0 < layeredW c := extWireCount_pos c
    have hne : idx.val / layeredW c ≠ 0 := by omega
    simp only [hne, ↓reduceDIte] at hh
    split_ifs at hh with hw
    · simp only [List.mem_singleton] at hh
      subst hh
      dsimp only [layeredPrevGate]
      rw [Nat.mul_add_div_of_lt _ (Nat.mod_lt idx.val hW)]
      omega
    · rw [List.mem_map] at hh
      obtain ⟨a, _, rfl⟩ := hh
      dsimp only [layeredPrevGate]
      rw [Nat.mul_add_div_of_lt _ (wire_toNat_lt_layeredW c _)]
      omega
  children_length_le idx hpos := by
    have hne : idx.val / layeredW c ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    split_ifs with hw
    · simp only [List.length_singleton, layeredM]; omega
    · simp only [List.length_map, List.length_finRange, layeredM]
      exact (extArity_le_encodedLen c _).trans (Nat.le_succ _)
  acceptSet_le idx hpos a ha := by
    have hne : idx.val / layeredW c ≠ 0 := by omega
    by_cases hw : idx.val % layeredW c < n
    · simp only [hne, hw, ↓reduceIte, ↓reduceDIte, Finset.mem_singleton] at ha ⊢
      simp only [List.length_singleton, ha, le_rfl]
    · simp only [hne, hw, ↓reduceIte, ↓reduceDIte, List.length_map, List.length_finRange] at ha ⊢
      exact extOpAcceptSet_le hF _ a ha

private def layeredGate {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (D : ℕ)
    (extraF : ℕ → Finset ℕ) (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (ℓ : ℕ) (hℓ : ℓ ≤ D) (u : Wire n c.size) :
    Fin (layeredExtCircuit c D extraF hF).numGates :=
  ⟨ℓ * layeredW c + u.toNat, by
    change ℓ * layeredW c + u.toNat < (D + 1) * layeredW c
    have hu : u.toNat < layeredW c := Wire.toNat_lt u
    nlinarith⟩

private theorem layeredPrev_le {n : ℕ} {c : Circuit Unbounded.extSignature n 1} {D : ℕ}
    {extraF : ℕ → Finset ℕ} {hF : ∀ m, ∀ a ∈ extraF m, a ≤ m}
    (idx : Fin (layeredExtCircuit c D extraF hF).numGates) :
    idx.val / layeredW c - 1 ≤ D := by
  have hle := (layeredExtCircuit c D extraF hF).gateDepth_le idx
  change idx.val / layeredW c ≤ D at hle
  omega

private theorem layeredExtCircuit_children_input {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (D : ℕ) {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    {idx : Fin (layeredExtCircuit c D extraF hF).numGates}
    (hℓ : idx.val / layeredW c ≠ 0) (hw : idx.val % layeredW c < n) :
    (layeredExtCircuit c D extraF hF).children idx =
      [layeredGate c D extraF hF (idx.val / layeredW c - 1) (layeredPrev_le idx)
        (.input ⟨idx.val % layeredW c, hw⟩)] := by
  simp only [layeredExtCircuit, hℓ, hw, ↓reduceDIte]
  exact congrArg (fun x => [x]) (Fin.ext (by simp [layeredPrevGate, layeredGate, Wire.toNat_input]))

private theorem layeredExtCircuit_children_gate {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (D : ℕ) {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    {idx : Fin (layeredExtCircuit c D extraF hF).numGates}
    (hℓ : idx.val / layeredW c ≠ 0) (hw : ¬ idx.val % layeredW c < n)
    {j : Fin c.size} (hj : idx.val % layeredW c - n = j.val) :
    (layeredExtCircuit c D extraF hF).children idx =
      (List.finRange (c.program.lines j).op.arity).map fun a =>
        layeredGate c D extraF hF (idx.val / layeredW c - 1) (layeredPrev_le idx)
          ((c.program.lines j).wires a) := by
  simp only [layeredExtCircuit, hℓ, hw, ↓reduceDIte]
  have hjeq : (⟨idx.val % layeredW c - n, mod_layeredW_sub_lt c hw⟩ : Fin c.size) = j :=
    Fin.ext hj
  subst hjeq
  exact List.map_congr_left fun a _ => Fin.ext (by simp [layeredPrevGate, layeredGate])

private theorem layeredExtCircuit_acceptSet_input {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (D : ℕ) {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    {idx : Fin (layeredExtCircuit c D extraF hF).numGates}
    (hℓ : idx.val / layeredW c ≠ 0) (hw : idx.val % layeredW c < n) :
    (layeredExtCircuit c D extraF hF).acceptSet idx = {1} := by
  simp only [layeredExtCircuit, hℓ, hw, ↓reduceIte, ↓reduceDIte]

private theorem layeredExtCircuit_acceptSet_gate {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (D : ℕ) {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    {idx : Fin (layeredExtCircuit c D extraF hF).numGates}
    (hℓ : idx.val / layeredW c ≠ 0) (hw : ¬ idx.val % layeredW c < n)
    {j : Fin c.size} (hj : idx.val % layeredW c - n = j.val) :
    (layeredExtCircuit c D extraF hF).acceptSet idx =
      extOpAcceptSet extraF (c.program.lines j).op := by
  simp only [layeredExtCircuit, hℓ, hw, ↓reduceIte, ↓reduceDIte]
  exact congrArg (fun k : Fin c.size => extOpAcceptSet extraF (c.program.lines k).op) (Fin.ext hj)

private theorem evalGate_layeredExtCircuit_wire {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (D : ℕ) {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin n → Bool) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ D) (u : Wire n c.size), c.program.wireDepths u ≤ ℓ →
      (layeredExtCircuit c D extraF hF).evalGate x (layeredGate c D extraF hF ℓ hℓ u) =
        c.program.trace (Unbounded.extInterpretation g) x u
  | 0, hℓ, .input i, _ => by
    let idx := layeredGate c D extraF hF 0 hℓ (.input i)
    have hdiv : idx.val / layeredW c = 0 := Nat.mul_add_div_of_lt _ (Wire.toNat_lt (.input i))
    have hmod : idx.val % layeredW c = i.val :=
      (mul_add_mod_eq (a := 0) (Wire.toNat_lt (k := c.size) (.input i))).trans (Wire.toNat_input i)
    rw [SymLayerCircuit.evalGate_of_depth_zero (layeredExtCircuit c D extraF hF) x hdiv]
    simp only [layeredExtCircuit, hdiv, ↓reduceIte, hmod, i.isLt, ↓reduceDIte, LeafSource.eval,
      Program.trace, Wire.elim_input]
  | 0, _, .gate j, hd => by
    have hpos := c.program.depths_pos j
    rw [Program.wireDepths_gateWire] at hd
    omega
  | ℓ + 1, hℓ, .input i, _ => by
    let idx := layeredGate c D extraF hF (ℓ + 1) hℓ (.input i)
    have hdiv : idx.val / layeredW c = ℓ + 1 := Nat.mul_add_div_of_lt _ (Wire.toNat_lt (.input i))
    have hmod : idx.val % layeredW c = i.val :=
      (mul_add_mod_eq (a := ℓ + 1) (Wire.toNat_lt (k := c.size) (.input i))).trans
        (Wire.toNat_input i)
    have hpos : 1 ≤ (layeredExtCircuit c D extraF hF).gateDepth idx := by
      change 1 ≤ idx.val / layeredW c; omega
    have hch := layeredExtCircuit_children_input c D hF (idx := idx) (by omega)
      (by rw [hmod]; exact i.isLt)
    have hacc := layeredExtCircuit_acceptSet_input c D hF (idx := idx) (by omega)
      (by rw [hmod]; exact i.isLt)
    have hprev : layeredGate c D extraF hF (idx.val / layeredW c - 1) (layeredPrev_le idx)
        (.input ⟨idx.val % layeredW c, by rw [hmod]; exact i.isLt⟩) =
        layeredGate c D extraF hF ℓ (by omega) (.input i) :=
      Fin.ext (by simp [layeredGate, hdiv, hmod, Wire.toNat_input])
    have hih := evalGate_layeredExtCircuit_wire c D hF hg x ℓ (by omega) (.input i)
      (by simp [Program.wireDepths])
    rw [SymLayerCircuit.evalGate_of_depth_pos (layeredExtCircuit c D extraF hF) x hpos]
    unfold SymLayerCircuit.childWeight
    rw [hch, hprev, hacc, List.map_singleton, List.sum_singleton, hih]
    cases c.program.trace (Unbounded.extInterpretation g) x (.input i) <;> rfl
  | ℓ + 1, hℓ, .gate j, hd => by
    let idx := layeredGate c D extraF hF (ℓ + 1) hℓ (.gate j)
    have hdiv : idx.val / layeredW c = ℓ + 1 := Nat.mul_add_div_of_lt _ (Wire.toNat_lt (.gate j))
    have hmod : idx.val % layeredW c = n + j.val :=
      (mul_add_mod_eq (a := ℓ + 1) (Wire.toNat_lt (n := n) (.gate j))).trans (Wire.toNat_gate j)
    have hpos : 1 ≤ (layeredExtCircuit c D extraF hF).gateDepth idx := by
      change 1 ≤ idx.val / layeredW c; omega
    have hj : idx.val % layeredW c - n = j.val := by rw [hmod, Nat.add_sub_cancel_left]
    have hacc := layeredExtCircuit_acceptSet_gate c D hF (idx := idx) (by omega) (by omega) hj
    have hch := layeredExtCircuit_children_gate c D hF (idx := idx) (by omega) (by omega) hj
    have hch' : (layeredExtCircuit c D extraF hF).children idx =
        (List.finRange (c.program.lines j).op.arity).map fun a =>
          layeredGate c D extraF hF ℓ (by omega) ((c.program.lines j).wires a) :=
      hch.trans <| List.map_congr_left fun a _ =>
        Fin.ext (by simp [layeredGate, hdiv])
    exact SymLayerCircuit.evalGate_extGate_eq_trace (layeredExtCircuit c D extraF hF) c hg x hpos
      j (layeredGate c D extraF hF ℓ (by omega)) hacc hch' fun a => by
        have hlt := c.program.wireDepths_lines_lt j a
        rw [Program.wireDepths_gateWire] at hd
        exact evalGate_layeredExtCircuit_wire c D hF hg x ℓ (by omega)
          ((c.program.lines j).wires a) (by omega)

private def layeredInstance {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (D : ℕ)
    (extraF : ℕ → Finset ℕ) (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) (x : Fin n → Bool) :
    SymCircuitValueInstance where
  circuit := layeredExtCircuit c D extraF hF
  input := x
  outGate := layeredGate c D extraF hF D le_rfl (c.outputs 0)
  leafSpec_of_pos := fun idx hpos => by
    have hne : idx.val / layeredW c ≠ 0 := by
      change 1 ≤ idx.val / layeredW c at hpos; omega
    simp only [layeredExtCircuit, hne, ↓reduceIte]
  children_of_zero := fun idx h0 => by
    change idx.val / layeredW c = 0 at h0
    simp only [layeredExtCircuit, h0, ↓reduceDIte]
  acceptSet_of_zero := fun idx h0 => by
    change idx.val / layeredW c = 0 at h0
    simp only [layeredExtCircuit, h0, ↓reduceIte]

private theorem eval_layeredInstance {n : ℕ} (c : Circuit Unbounded.extSignature n 1) {D : ℕ}
    (hD : c.depth ≤ D) {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (x : Fin n → Bool) :
    (layeredInstance c D extraF hF x).eval = c.eval (Unbounded.extInterpretation g) x 0 :=
  evalGate_layeredExtCircuit_wire c D hF hg x D le_rfl (c.outputs 0)
    ((c.outputDepths_le_depth 0).trans hD)

private theorem maxDepth_layeredInstance_le {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (k : ℕ) (extraF : ℕ → Finset ℕ) (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) (x : Fin n → Bool) :
    let I := layeredInstance c (layeredD k n) extraF hF x
    I.circuit.maxDepth ≤ k * (Nat.log2 (encSymCircuitValue I).length + 1) := by
  intro I
  have hn_le : n ≤ (encSymCircuitValue I).length := by
    change n ≤ I.encode.length
    rw [SymCircuitValueInstance.length_encode]
    simp only [I, encodedLength, inputOffset, layeredInstance, layeredExtCircuit]
    omega
  have hlog : Nat.log2 n ≤ Nat.log2 (encSymCircuitValue I).length := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right hn_le
  exact Nat.mul_le_mul_left k (Nat.succ_le_succ hlog)

/-! #### Logspace emission of the flat binary encoding of `layeredInstance` -/

private def extSourceLine {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (i : ℕ) :
    Unbounded.ExtOp × List ℕ :=
  c.program.code.getD i (.ac (.and 0), [])

private theorem extSourceLine_spec {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (i : ℕ) :
    let g := extSourceLine c i
    g.2.length = g.1.arity ∧ ∀ j ∈ g.2, j < n + c.size := by
  by_cases hi : i < c.size
  · have he := c.program.getD_code ⟨i, hi⟩ (.ac (.and 0), [])
    unfold extSourceLine
    rw [he]
    exact ⟨Line.length_code_snd _, by simp [Line.code, Wire.toNat_lt]⟩
  · have hlen : c.program.code.length ≤ i := (Program.length_code c.program).le.trans (by omega)
    unfold extSourceLine
    rw [List.getD_eq_default _ _ hlen]
    simp [Unbounded.ExtOp.arity, Unbounded.Op.arity]

private theorem extWire_getD_le {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (i j : ℕ) :
    (extSourceLine c i).2.getD j 0 ≤ n + c.size := by
  by_cases hj : j < (extSourceLine c i).2.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact ((extSourceLine_spec c i).2 _ (List.getElem_mem hj)).le
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hj)]
    omega

@[local fun_prop]
private theorem extCode_fl {α : Type} {enc : α ↪ List Bool}
    {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C)
    {n : α → ℕ} (hn : ComputableInLogSpace n enc encUnary) :
    ComputableInLogSpace (fun x => (C (n x)).code) enc (Circuit.encCode Unbounded.encExtOp) :=
  (((ComputableInLogSpace.of_eq (encIn := Unbounded.encExtCircuit 1)
    (encMid := encProd encUnary (Circuit.encCode Unbounded.encExtOp))
    (f := fun t => (t.1, t.2.code)) fun _ => rfl).comp' hC).snd').comp' hn

@[local fun_prop]
private theorem extEncodedLen_fl {α : Type} {enc : α ↪ List Bool}
    {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C)
    {n : α → ℕ} (hn : ComputableInLogSpace n enc encUnary) :
    ComputableInLogSpace (fun x => extEncodedLen (C (n x))) enc encUnary :=
  (ComputableInLogSpace.bitsLength.comp' hC.encoding_comp).comp' hn

@[local fun_prop]
private theorem extSize_fl {α : Type} {enc : α ↪ List Bool}
    {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C)
    {n : α → ℕ} (hn : ComputableInLogSpace n enc encUnary) :
    ComputableInLogSpace (fun x => (C (n x)).size) enc encUnary :=
  (ComputableInLogSpace.listLength.comp' (extCode_fl hC hn).fst').congr_fun fun _ =>
    (Circuit.length_code_fst _).symm

private theorem extWire_polyBounded {α : Type} {enc : α ↪ List Bool}
    {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C)
    {n f : α → ℕ} (hn : ComputableInLogSpace n enc encUnary)
    (hf : ∀ x, f x ≤ n x + (C (n x)).size) : PolyBounded (fun x => (enc x).length) f := by
  have h₁ : PolyBounded (fun x => (enc x).length) n := by simpa using hn.polyBounded_length
  have h₂ : PolyBounded (fun x => (enc x).length) (fun x => extEncodedLen (C (n x))) := by
    simpa using (extEncodedLen_fl hC hn).polyBounded_length
  have hsize : ∀ x, (C (n x)).size ≤ extEncodedLen (C (n x)) := fun x =>
    Circuit.size_le_length_encCircuit (σ := Unbounded.extSignature) Unbounded.encExtOp
      ⟨n x, C (n x)⟩
  growth_poly [hf, hsize]

private theorem extOutWire_fl {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C) :
    ComputableInLogSpace (fun w : List Bool => ((C w.length).outputs 0).toNat)
      encBits encUnary := by
  have ho : ComputableInLogSpace (fun w : List Bool => (C w.length).code.2.headD 0)
      encBits encNat := by
    have _ := extCode_fl hC ComputableInLogSpace.bitsLength
    logspace
  exact (ho.congr_fun fun w => by simp [Circuit.code, List.ofFn_succ]).toUnary_of_polyBounded
    (extWire_polyBounded hC ComputableInLogSpace.bitsLength fun w => (Wire.toNat_lt _).le)

private theorem extSourceLine_fl {α : Type} {enc : α ↪ List Bool}
    {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C)
    {n i : α → ℕ} (hn : ComputableInLogSpace n enc encUnary)
    (hi : ComputableInLogSpace i enc encUnary) :
    ComputableInLogSpace (fun x => extSourceLine (C (n x)) (i x)) enc
      (Circuit.encGate Unbounded.encExtOp) :=
  ((ComputableInLogSpace.optionGetD _).comp'
    (ComputableInLogSpace.getElem?' (extCode_fl hC hn).fst' hi)).congr_fun
      fun _ => (List.getD_eq_getElem?_getD ..).symm

private theorem extOpAccept_eq_arith (extraF : ℕ → Finset ℕ) (op : Unbounded.ExtOp) (a : ℕ) :
    decide (a ∈ extOpAcceptSet extraF op) =
      let k := op.toNat
      if k = 0 then decide (a = 0)
      else if k % 3 = 1 then decide (a = (k - 1) / 3)
      else if k % 3 = 2 then decide (1 ≤ a) && decide (a ≤ (k - 1) / 3)
      else decide (a ∈ extraF ((k - 1) / 3)) := by
  rcases op with (_ | m | m) | m
  · simp [extOpAcceptSet, unboundedOpAcceptSet, notAcceptSet, Unbounded.ExtOp.toNat]
  · dsimp only [Unbounded.ExtOp.toNat, extOpAcceptSet, unboundedOpAcceptSet, andAcceptSet]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show (3 * m + 1 - 1) / 3 = m by omega]
    simp only [Finset.mem_singleton]
  · dsimp only [Unbounded.ExtOp.toNat, extOpAcceptSet, unboundedOpAcceptSet, orAcceptSet,
      thresholdAcceptSet]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show (3 * m + 2 - 1) / 3 = m by omega, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true]
    omega
  · dsimp only [Unbounded.ExtOp.toNat, extOpAcceptSet]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show (3 * m + 3 - 1) / 3 = m by omega]
    rfl

@[local fun_prop]
private theorem layeredD_fl {α : Type} {enc : α ↪ List Bool} (k : ℕ) {n : α → ℕ}
    (hn : ComputableInLogSpace n enc encUnary) :
    ComputableInLogSpace (fun x => layeredD k (n x)) enc encUnary := by
  unfold layeredD
  fun_prop

@[local fun_prop]
private theorem layeredW_fl {α : Type} {enc : α ↪ List Bool}
    {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C)
    {n : α → ℕ} (hn : ComputableInLogSpace n enc encUnary) :
    ComputableInLogSpace (fun x => layeredW (C (n x))) enc encUnary := by
  unfold layeredW
  have _ := extSize_fl hC hn
  fun_prop

@[local fun_prop]
private theorem layeredS_fl {α : Type} {enc : α ↪ List Bool}
    {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C) (k : ℕ)
    {n : α → ℕ} (hn : ComputableInLogSpace n enc encUnary) :
    ComputableInLogSpace (fun x => layeredS (C (n x)) k) enc encUnary := by
  unfold layeredS
  have _ := layeredD_fl k hn
  have _ := layeredW_fl hC hn
  fun_prop

@[local fun_prop]
private theorem layeredM_fl {α : Type} {enc : α ↪ List Bool}
    {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C)
    {n : α → ℕ} (hn : ComputableInLogSpace n enc encUnary) :
    ComputableInLogSpace (fun x => layeredM (C (n x))) enc encUnary := by
  unfold layeredM
  have _ := extEncodedLen_fl hC hn
  fun_prop

private theorem headerBits_fl {α : Type} {enc : α ↪ List Bool} {d s m n out : α → ℕ}
    (hd : ComputableInLogSpace d enc encUnary) (hs : ComputableInLogSpace s enc encUnary)
    (hm : ComputableInLogSpace m enc encUnary) (hn : ComputableInLogSpace n enc encUnary)
    (hout : ComputableInLogSpace out enc encUnary) :
    ComputableInLogSpace
      (fun x => SymCircuitValueInstance.headerBits (d x) (s x) (m x) (n x) (out x))
      enc encBits := by
  logspace [SymCircuitValueInstance.headerBits]

private theorem layeredHeader_fl {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C) (k : ℕ)
    {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) :
    ComputableInLogSpace
      (fun w : List Bool =>
        let I := layeredInstance (C w.length) (layeredD k w.length) extraF hF (fun i => w[i])
        SymCircuitValueInstance.headerBits I.circuit.maxDepth I.circuit.numGates
          I.circuit.maxFanIn I.circuit.numInputs I.outGate.val)
      encBits encBits := by
  dsimp only [layeredInstance, layeredExtCircuit, layeredGate]
  have _ := extOutWire_fl hC
  exact headerBits_fl (by logspace) (by logspace) (by logspace) (by logspace) (by logspace)

private theorem layeredDepthBits_fl {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C) (k : ℕ)
    {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) :
    ComputableInLogSpace
      (fun w : List Bool =>
        (layeredInstance (C w.length) (layeredD k w.length) extraF hF (fun i => w[i])).depthBits)
      encBits encBits := by
  have hcnt : ComputableInLogSpace
      (fun w : List Bool => layeredS (C w.length) k * layeredD k w.length) encBits encUnary := by
    logspace
  have hcb : ComputableInLogSpace
      (fun p : List Bool × ℕ =>
        decide (p.2 % layeredD k p.1.length <
          (p.2 / layeredD k p.1.length) / layeredW (C p.1.length)))
      (encProd encBits encUnary) encBool := by
    logspace
  refine (hcnt.mapToBits_range hcb).congr_fun fun w => ?_
  dsimp only [SymCircuitValueInstance.depthBits, layeredInstance, layeredExtCircuit]
  refine List.ext_getElem (by simp [layeredS]) fun idx h₁ h₂ => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]

private def layeredLeafEval (n t ℓ wire : ℕ) : Bool :=
  if ℓ = 0 then
    if wire < n then decide (2 + wire = t) else decide (0 = t)
  else false

private theorem layeredLeafBits_fl {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C) (k : ℕ)
    {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) :
    ComputableInLogSpace
      (fun w : List Bool =>
        (layeredInstance (C w.length) (layeredD k w.length) extraF hF (fun i => w[i])).leafBits)
      encBits encBits := by
  have hcnt : ComputableInLogSpace
      (fun w : List Bool => layeredS (C w.length) k * (w.length + 2)) encBits encUnary := by
    logspace
  have hcb : ComputableInLogSpace
      (fun p : List Bool × ℕ =>
        layeredLeafEval p.1.length (p.2 % (p.1.length + 2))
          ((p.2 / (p.1.length + 2)) / layeredW (C p.1.length))
          ((p.2 / (p.1.length + 2)) % layeredW (C p.1.length)))
      (encProd encBits encUnary) encBool := by
    logspace [layeredLeafEval]
  refine (hcnt.mapToBits_range hcb).congr_fun fun w => ?_
  dsimp only [SymCircuitValueInstance.leafBits, layeredInstance, layeredExtCircuit]
  refine List.ext_getElem (by simp [layeredS]) fun idx h₁ h₂ => ?_
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, layeredLeafEval]
  split_ifs <;> rfl

private def layeredChildEval (n W h slot ℓ wire len child : ℕ) : Bool :=
  if ℓ = 0 then false
  else if wire < n then decide (slot = 0) && decide (h = (ℓ - 1) * W + wire)
  else decide (slot < len) && decide (h = (ℓ - 1) * W + child)

private theorem layeredChildEval_fl {α : Type} {enc : α ↪ List Bool}
    {n W h slot ℓ wire len child : α → ℕ}
    (hn : ComputableInLogSpace n enc encUnary) (hW : ComputableInLogSpace W enc encUnary)
    (hh : ComputableInLogSpace h enc encUnary) (hslot : ComputableInLogSpace slot enc encUnary)
    (hℓ : ComputableInLogSpace ℓ enc encUnary) (hwire : ComputableInLogSpace wire enc encUnary)
    (hlen : ComputableInLogSpace len enc encUnary)
    (hchild : ComputableInLogSpace child enc encUnary) :
    ComputableInLogSpace
      (fun x => layeredChildEval (n x) (W x) (h x) (slot x) (ℓ x) (wire x) (len x) (child x))
      enc encBool := by
  logspace [layeredChildEval]

private def layeredChildBit {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (k idx : ℕ) : Bool :=
  let W := layeredW c
  let S := layeredS c k
  let M := layeredM c
  let q := idx / S
  let g := q / M
  let wire := g % W
  let line := extSourceLine c (wire - n)
  layeredChildEval n W (idx % S) (q % M) (g / W) wire line.2.length (line.2.getD (q % M) 0)

private theorem layeredChildBit_fl {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C) (k : ℕ) :
    ComputableInLogSpace (fun p : List Bool × ℕ => layeredChildBit (C p.1.length) k p.2)
      (encProd encBits encUnary) encBool := by
  have hn : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length)
      (encProd encBits encUnary) encUnary := by logspace
  have hslot : ComputableInLogSpace
      (fun p : List Bool × ℕ => (p.2 / layeredS (C p.1.length) k) % layeredM (C p.1.length))
      (encProd encBits encUnary) encUnary := by logspace
  have hidx : ComputableInLogSpace
      (fun p : List Bool × ℕ =>
        ((p.2 / layeredS (C p.1.length) k) / layeredM (C p.1.length)) %
          layeredW (C p.1.length) - p.1.length)
      (encProd encBits encUnary) encUnary := by logspace
  have hrow := extSourceLine_fl hC hn hidx
  have hchildNat : ComputableInLogSpace
      (fun p : List Bool × ℕ =>
        (extSourceLine (C p.1.length)
          (((p.2 / layeredS (C p.1.length) k) / layeredM (C p.1.length)) %
            layeredW (C p.1.length) - p.1.length)).2.getD
          ((p.2 / layeredS (C p.1.length) k) % layeredM (C p.1.length)) 0)
      (encProd encBits encUnary) encNat :=
    ((ComputableInLogSpace.optionGetD 0).comp'
      (ComputableInLogSpace.getElem?' hrow.snd' hslot)).congr_fun
      fun _ => (List.getD_eq_getElem?_getD ..).symm
  have hchild := hchildNat.toUnary_of_polyBounded
    (extWire_polyBounded hC hn fun _ => extWire_getD_le ..)
  exact layeredChildEval_fl hn (by logspace) (by logspace) hslot (by logspace) (by logspace)
    (ComputableInLogSpace.listLength.comp' hrow.snd') hchild

private theorem layeredChildBits_eq {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (k : ℕ)
    {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) (x : Fin n → Bool) :
    (layeredInstance c (layeredD k n) extraF hF x).childBits =
      (List.range (layeredS c k * layeredM c * layeredS c k)).map (layeredChildBit c k) := by
  let G := layeredExtCircuit c (layeredD k n) extraF hF
  have hS : 0 < layeredS c k := Nat.mul_pos (Nat.succ_pos _) (extWireCount_pos c)
  have hlen_eq : (layeredInstance c (layeredD k n) extraF hF x).childBits.length =
      ((List.range (layeredS c k * layeredM c * layeredS c k)).map
        (layeredChildBit c k)).length := by
    simp only [SymCircuitValueInstance.childBits, List.length_ofFn, List.length_map,
      List.length_range, layeredInstance, layeredExtCircuit, layeredS]
  refine List.ext_getElem hlen_eq fun idx h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range]
  have hidx : idx < layeredS c k * layeredM c * layeredS c k := by
    simpa only [List.length_map, List.length_range] using h₂
  have hq : idx / layeredS c k < layeredS c k * layeredM c :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (Nat.mul_comm _ _))
  have hg : idx / layeredS c k / layeredM c < G.numGates :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm _ _))
  have hget : (layeredInstance c (layeredD k n) extraF hF x).childBits[idx]'h₁ =
      decide ((G.children ⟨idx / layeredS c k / layeredM c, hg⟩)[idx / layeredS c k % layeredM c]? =
        some ⟨idx % layeredS c k, Nat.mod_lt _ hS⟩) := by
    simp only [SymCircuitValueInstance.childBits, List.getElem_ofFn]; rfl
  rw [hget]
  dsimp only [layeredChildBit, layeredChildEval]
  set slot := idx / layeredS c k % layeredM c
  set g := idx / layeredS c k / layeredM c
  set ℓ := g / layeredW c
  set wire := g % layeredW c
  by_cases hℓ : ℓ = 0
  · have hch : G.children ⟨g, hg⟩ = [] := by
      simp only [G, layeredExtCircuit, show g / layeredW c = 0 from hℓ, ↓reduceDIte]
    rw [hch]
    simp only [List.getElem?_nil, reduceCtorEq, decide_false, hℓ, ↓reduceIte]
  · by_cases hw : wire < n
    · rw [layeredExtCircuit_children_input c _ hF (idx := ⟨g, hg⟩) hℓ hw]
      simp only [List.getElem?_singleton, hℓ, hw, ↓reduceIte]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.and_eq_true, Option.ite_none_right_eq_some,
        Option.some.injEq, Fin.ext_iff, layeredGate, Wire.toNat_input]
      exact ⟨fun ⟨hs, he⟩ => ⟨hs, he.symm⟩, fun ⟨hs, he⟩ => ⟨hs, he.symm⟩⟩
    · have hj : wire - n < c.size := mod_layeredW_sub_lt c hw
      have hline : extSourceLine c (wire - n) = (c.program.lines ⟨wire - n, hj⟩).code :=
        c.program.getD_code ⟨wire - n, hj⟩ _
      rw [layeredExtCircuit_children_gate c _ hF (idx := ⟨g, hg⟩) hℓ hw (j := ⟨wire - n, hj⟩) rfl]
      simp only [hℓ, hw, ↓reduceIte, hline, Line.length_code_snd]
      rw [Bool.eq_iff_iff]
      by_cases hsl : slot < (c.program.lines ⟨wire - n, hj⟩).op.arity
      · rw [List.getElem?_eq_getElem (by simpa using hsl)]
        simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq, Fin.ext_iff,
          layeredGate, hsl, decide_true, Bool.true_and, decide_eq_true_eq, Line.code,
          List.getD_eq_getElem?_getD, List.getElem?_ofFn, ↓reduceDIte, Option.getD_some]
        exact eq_comm
      · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hsl)]
        simp [hsl]

private theorem layeredChildBits_fl {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C) (k : ℕ)
    {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) :
    ComputableInLogSpace
      (fun w : List Bool =>
        (layeredInstance (C w.length) (layeredD k w.length) extraF hF (fun i => w[i])).childBits)
      encBits encBits := by
  have hcnt : ComputableInLogSpace
      (fun w : List Bool =>
        layeredS (C w.length) k * layeredM (C w.length) * layeredS (C w.length) k)
      encBits encUnary := by logspace
  exact (hcnt.mapToBits_range (layeredChildBit_fl hC k)).congr_fun fun w =>
    layeredChildBits_eq (C w.length) k hF (fun i => w[i])

private def layeredAcceptEval (extraF : ℕ → Finset ℕ) (n a ℓ wire code : ℕ) : Bool :=
  if ℓ = 0 then false
  else if wire < n then decide (a = 1)
  else if code = 0 then decide (a = 0)
  else if code % 3 = 1 then decide (a = (code - 1) / 3)
  else if code % 3 = 2 then decide (1 ≤ a) && decide (a ≤ (code - 1) / 3)
  else decide (a ∈ extraF ((code - 1) / 3))

private theorem layeredAcceptEval_fl {α : Type} {enc : α ↪ List Bool} {extraF : ℕ → Finset ℕ}
    {n a ℓ wire code : α → ℕ}
    (hacc : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.2 ∈ extraF p.1))
      (encProd encUnary encUnary) encBool)
    (hn : ComputableInLogSpace n enc encUnary) (ha : ComputableInLogSpace a enc encUnary)
    (hℓ : ComputableInLogSpace ℓ enc encUnary) (hwire : ComputableInLogSpace wire enc encUnary)
    (hcode : ComputableInLogSpace code enc encUnary) :
    ComputableInLogSpace
      (fun x => layeredAcceptEval extraF (n x) (a x) (ℓ x) (wire x) (code x))
      enc encBool := by
  have _ : ComputableInLogSpace (fun x => decide (a x ∈ extraF ((code x - 1) / 3)))
      enc encBool :=
    hacc.comp' (show ComputableInLogSpace (fun x => ((code x - 1) / 3, a x))
      enc (encProd encUnary encUnary) by logspace)
  logspace [layeredAcceptEval]

private def layeredAcceptBit {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (extraF : ℕ → Finset ℕ) (idx : ℕ) : Bool :=
  let W := layeredW c
  let M := layeredM c
  let g := idx / (M + 1)
  let wire := g % W
  layeredAcceptEval extraF n (idx % (M + 1)) (g / W) wire (extSourceLine c (wire - n)).1.toNat

private theorem layeredAcceptBit_fl {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C)
    {extraF : ℕ → Finset ℕ}
    (hacc : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.2 ∈ extraF p.1))
      (encProd encUnary encUnary) encBool) :
    ComputableInLogSpace (fun p : List Bool × ℕ => layeredAcceptBit (C p.1.length) extraF p.2)
      (encProd encBits encUnary) encBool := by
  have hn : ComputableInLogSpace (fun p : List Bool × ℕ => p.1.length)
      (encProd encBits encUnary) encUnary := by logspace
  have hidx : ComputableInLogSpace
      (fun p : List Bool × ℕ =>
        (p.2 / (layeredM (C p.1.length) + 1)) % layeredW (C p.1.length) - p.1.length)
      (encProd encBits encUnary) encUnary := by logspace
  have hrow := extSourceLine_fl hC hn hidx
  have hcode : ComputableInLogSpace
      (fun p : List Bool × ℕ =>
        (extSourceLine (C p.1.length)
          ((p.2 / (layeredM (C p.1.length) + 1)) % layeredW (C p.1.length) - p.1.length)).1.toNat)
      (encProd encBits encUnary) encUnary :=
    (ComputableInLogSpace.of_eq (encIn := Unbounded.encExtOp) (encMid := encUnary)
      fun _ => rfl).comp' hrow.fst'
  exact layeredAcceptEval_fl hacc hn (by logspace) (by logspace) (by logspace) hcode

private theorem layeredAcceptBits_eq {n : ℕ} (c : Circuit Unbounded.extSignature n 1) (k : ℕ)
    {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m) (x : Fin n → Bool) :
    (layeredInstance c (layeredD k n) extraF hF x).acceptBits =
      (List.range (layeredS c k * (layeredM c + 1))).map (layeredAcceptBit c extraF) := by
  let G := layeredExtCircuit c (layeredD k n) extraF hF
  have hlen_eq : (layeredInstance c (layeredD k n) extraF hF x).acceptBits.length =
      ((List.range (layeredS c k * (layeredM c + 1))).map (layeredAcceptBit c extraF)).length := by
    simp only [SymCircuitValueInstance.acceptBits, List.length_ofFn, List.length_map,
      List.length_range, layeredInstance, layeredExtCircuit, layeredS]
  refine List.ext_getElem hlen_eq fun idx h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range]
  have hidx : idx < layeredS c k * (layeredM c + 1) := by
    simpa only [List.length_map, List.length_range] using h₂
  have hg : idx / (layeredM c + 1) < G.numGates :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hidx (Nat.mul_comm _ _))
  have hget : (layeredInstance c (layeredD k n) extraF hF x).acceptBits[idx]'h₁ =
      decide (idx % (layeredM c + 1) ∈ G.acceptSet ⟨idx / (layeredM c + 1), hg⟩) := by
    simp only [SymCircuitValueInstance.acceptBits, List.getElem_ofFn]; rfl
  rw [hget]
  dsimp only [layeredAcceptBit, layeredAcceptEval]
  set g := idx / (layeredM c + 1)
  set a := idx % (layeredM c + 1)
  set ℓ := g / layeredW c
  set wire := g % layeredW c
  by_cases hℓ : ℓ = 0
  · have hacc : G.acceptSet ⟨g, hg⟩ = ∅ := by
      simp only [G, layeredExtCircuit, show g / layeredW c = 0 from hℓ, ↓reduceIte]
    rw [hacc]
    simp only [Finset.notMem_empty, decide_false, hℓ, ↓reduceIte]
  · by_cases hw : wire < n
    · rw [layeredExtCircuit_acceptSet_input c _ hF (idx := ⟨g, hg⟩) hℓ hw]
      simp only [Finset.mem_singleton, hℓ, hw, ↓reduceIte]
    · have hj : wire - n < c.size := mod_layeredW_sub_lt c hw
      have hline : extSourceLine c (wire - n) = (c.program.lines ⟨wire - n, hj⟩).code :=
        c.program.getD_code ⟨wire - n, hj⟩ _
      rw [layeredExtCircuit_acceptSet_gate c _ hF (idx := ⟨g, hg⟩) hℓ hw (j := ⟨wire - n, hj⟩) rfl]
      simp only [hℓ, hw, ↓reduceIte, hline, Line.code_fst]
      exact extOpAccept_eq_arith extraF _ a

private theorem layeredAcceptBits_fl {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C) (k : ℕ)
    {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hacc : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.2 ∈ extraF p.1))
      (encProd encUnary encUnary) encBool) :
    ComputableInLogSpace
      (fun w : List Bool =>
        (layeredInstance (C w.length) (layeredD k w.length) extraF hF (fun i => w[i])).acceptBits)
      encBits encBits := by
  have hcnt : ComputableInLogSpace
      (fun w : List Bool => layeredS (C w.length) k * (layeredM (C w.length) + 1))
      encBits encUnary := by logspace
  exact (hcnt.mapToBits_range (layeredAcceptBit_fl hC hacc)).congr_fun fun w =>
    layeredAcceptBits_eq (C w.length) k hF (fun i => w[i])

private theorem append6_fl {α : Type} {enc : α ↪ List Bool} {f1 f2 f3 f4 f5 f6 : α → List Bool}
    (h1 : ComputableInLogSpace f1 enc encBits) (h2 : ComputableInLogSpace f2 enc encBits)
    (h3 : ComputableInLogSpace f3 enc encBits) (h4 : ComputableInLogSpace f4 enc encBits)
    (h5 : ComputableInLogSpace f5 enc encBits) (h6 : ComputableInLogSpace f6 enc encBits) :
    ComputableInLogSpace (fun x => f1 x ++ f2 x ++ f3 x ++ f4 x ++ f5 x ++ f6 x) enc encBits := by
  logspace

private theorem layeredEncode_fl {C : (n : ℕ) → Circuit Unbounded.extSignature n 1}
    (hC : Circuit.IsLogspaceUniform Unbounded.encExtOp C) (k : ℕ)
    {extraF : ℕ → Finset ℕ} (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hacc : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.2 ∈ extraF p.1))
      (encProd encUnary encUnary) encBool) :
    ComputableInLogSpace
      (fun w : List Bool =>
        encSymCircuitValue
          (layeredInstance (C w.length) (layeredD k w.length) extraF hF (fun i => w[i])))
      encBits encBits := by
  have h1 := layeredHeader_fl hC k hF
  have h2 := layeredDepthBits_fl hC k hF
  have h3 := layeredLeafBits_fl hC k hF
  have h4 := layeredChildBits_fl hC k hF
  have h5 := layeredAcceptBits_fl hC k hF hacc
  have h6 : ComputableInLogSpace
      (fun w : List Bool =>
        (layeredInstance (C w.length) (layeredD k w.length) extraF hF
          (fun i => w[i])).inputBits)
      encBits encBits :=
    (show ComputableInLogSpace (fun w : List Bool => w) encBits encBits by logspace).congr_fun
      fun w => by
        change (List.ofFn fun i : Fin w.length => w[i]) = w
        exact List.ofFn_getElem
  refine (append6_fl h1 h2 h3 h4 h5 h6).congr_fun fun w => ?_
  simp only [encSymCircuitValue, Function.Embedding.coeFn_mk, SymCircuitValueInstance.encode]

private theorem logspaceUniformDepthClass_ext_one_subset_CL
    {g : ∀ m, Cslib.BooleanFunction m} {extraF : ℕ → Finset ℕ}
    (hF : ∀ m, ∀ a ∈ extraF m, a ≤ m)
    (hg : ∀ m (v : Cslib.BitString m), g m v = decide (Cslib.BitString.weight v ∈ extraF m))
    (hacc : ComputableInLogSpace (fun p : ℕ × ℕ => decide (p.2 ∈ extraF p.1))
      (encProd encUnary encUnary) encBool) :
    LogspaceUniformDepthClass (Unbounded.extInterpretation g) Unbounded.encExtOp
      (fun n => (Nat.log 2 n + 1) ^ 1) ⊆ CL encBits := by
  rintro L ⟨C, hC, k, hCk⟩
  refine LogSpaceReducible.mem_CL (B := symCircuitValueLang k)
    ⟨_, layeredEncode_fl hC k hF hacc, fun w => ?_⟩ (symCircuitValueLang_mem_CL k)
  let x : Fin w.length → Bool := fun i => w[i]
  change w ∈ L ↔ _
  rw [encSymCircuitValue_mem_symCircuitValueLang_iff k _ (maxDepth_layeredInstance_le ..),
    eval_layeredInstance (C w.length)
      (by simpa [layeredD, Nat.log2_eq_log_two] using (hCk w.length).2) hF hg x]
  have hcomp := congrFun ((hCk w.length).1 x) 0
  change (C w.length).eval (Unbounded.extInterpretation g) x 0 = L.slice w.length x at hcomp
  rw [hcomp, Language.slice_eq_true_iff]
  simp [x]

end UniformExtToCL

/-! ### Uniform catalytic-space circuit inclusions (`TC¹`, `AC¹[q]`, `AC¹`, `LogCFL ⊆ CL`) -/

/-- **`L`-uniform `TC¹ ⊆ CL`** [BuhrmanCleveKouckyLoffSpeelman2014]: every language decided by a
logspace-uniform family of logarithmic-depth unbounded-fan-in majority circuits lies in
deterministic catalytic logarithmic space. -/
theorem LogspaceUniformTC_one_subset_CL :
    Cslib.Circuits.Boolean.LogspaceUniformTC 1 ⊆ CL Turing.MultiTapeTM.encBits :=
  logspaceUniformDepthClass_ext_one_subset_CL Cslib.Catalytic.majorityAcceptSet_le
    Cslib.Catalytic.eval_majority_eq_decide_mem <| by
    have hmaj : Turing.MultiTapeTM.ComputableInLogSpace
        (fun p : ℕ × ℕ => decide (p.2 ≤ p.1) && decide ((p.1 + 1) / 2 ≤ p.2))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBool := by logspace
    refine hmaj.congr_fun fun p => ?_
    rw [Bool.eq_iff_iff]
    simp only [Cslib.Catalytic.majorityAcceptSet, Cslib.Catalytic.thresholdAcceptSet,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true]
    omega

/-- **`L`-uniform `AC¹[q] ⊆ CL`** [BuhrmanCleveKouckyLoffSpeelman2014]: for every modulus `q`,
every language decided by a logspace-uniform family of logarithmic-depth unbounded-fan-in
`MOD_q` circuits lies in deterministic catalytic logarithmic space. -/
theorem LogspaceUniformACMod_one_subset_CL (q : ℕ) :
    Cslib.Circuits.Boolean.LogspaceUniformACMod q 1 ⊆ CL Turing.MultiTapeTM.encBits :=
  logspaceUniformDepthClass_ext_one_subset_CL (Cslib.Catalytic.modAcceptSet_le q)
    (Cslib.Catalytic.eval_modGate_eq_decide_mem q) <| by
    have hmod : Turing.MultiTapeTM.ComputableInLogSpace
        (fun p : ℕ × ℕ => decide (p.2 ≤ p.1) && decide (0 < p.2 % q))
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary)
        Turing.MultiTapeTM.encBool := by logspace
    refine hmod.congr_fun fun p => ?_
    rw [Bool.eq_iff_iff]
    simp only [Cslib.Catalytic.modAcceptSet, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_range, Bool.and_eq_true]
    omega

/-- **`L`-uniform `AC¹ ⊆ CL`** [BuhrmanCleveKouckyLoffSpeelman2014]: every language decided by a
logspace-uniform family of logarithmic-depth unbounded-fan-in Boolean circuits lies in
deterministic catalytic logarithmic space. -/
theorem LogspaceUniformAC_one_subset_CL :
    Cslib.Circuits.Boolean.LogspaceUniformAC 1 ⊆ CL Turing.MultiTapeTM.encBits :=
  (Cslib.Circuits.Boolean.LogspaceUniformAC_subset_LogspaceUniformTC 1).trans
    LogspaceUniformTC_one_subset_CL

/-- **`LogCFL ⊆ CL`**: every language decided by a logarithmic-space, polynomial-time auxiliary
pushdown automaton lies in deterministic catalytic logarithmic space, via Venkateswaran's
`LogCFL ⊆ L`-uniform `AC¹` (`Cslib.Circuits.Boolean.LogCFL_subset_LogspaceUniformAC_one`) and
`L`-uniform `AC¹ ⊆ CL` ([Venkateswaran1991]; [BuhrmanCleveKouckyLoffSpeelman2014]). -/
theorem LogCFL_subset_CL :
    LogCFL Turing.MultiTapeTM.encBits ⊆ CL Turing.MultiTapeTM.encBits :=
  Cslib.Circuits.Boolean.LogCFL_subset_LogspaceUniformAC_one.trans
    LogspaceUniformAC_one_subset_CL

end Cslib.Complexity
