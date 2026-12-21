/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Space.PolyLog
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue
import CslibFrontier.Computability.Circuit.Boolean.CodeSubstitution
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.NondeterministicLogSpace
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Space
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.NisanSpace
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Savitch
import CslibFrontier.Computability.Complexity.Classes.Padding.Language
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Tabulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.Space
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Unconditional separations around `PolyL` and completeness of `CVP` for `L`-uniform `NC`

Structural complexity separations and collapse equivalences around deterministic polylogarithmic
space (`Cslib.Complexity.PolyL`) and `L`-uniform `NC` (`Cslib.Circuits.Boolean.LogspaceUniformNC`,
`Cslib.Circuits.Boolean.LogspaceUniformNCAll`) [Book][Book1974], [Book][Book1976],
[Arora and Barak][AroraBarak09], [Papadimitriou][Papadimitriou94], [Sipser][Sipser2013]:

* **Strict containment above `NL`**: `NL ⊂ PolyL` (`Cslib.Complexity.NL_ssubset_PolyL`), combining
  Savitch's theorem (`NL ⊆ DSPACE(log² n)`) with `DSPACE(log² n) ⊂ DSPACE(log³ n) ⊆ PolyL`.
* **Logspace closure and no complete problems**: `DSPACE(log^k n)` (`k ≥ 1`) and `PolyL` are closed
  under logspace many-one reductions (`Cslib.Complexity.LogSpaceReducible.mem_DSPACE_log2_pow`,
  `.mem_PolyL`) via small-space recomputation, so no class with a `LogSpaceComplete` problem on
  `encBits` equals `PolyL` (`Cslib.Complexity.ne_PolyL_of_logSpaceComplete`).
* **Unconditional non-equalities**: `P ≠ PolyL` (`Cslib.Complexity.P_ne_PolyL`, via
  `Cslib.Complexity.circuitValueBits`), `Σₖᵖ ≠ PolyL` and `Πₖᵖ ≠ PolyL` (`NP ≠ PolyL`,
  `coNP ≠ PolyL`), and `LogspaceUniformNCAll ⊂ P ∨ LogspaceUniformNCAll ⊂ PolyL`. Whether
  `PH ≠ PolyL` unconditionally remains open; `PH = PolyL` rules out any finite-level `PH` collapse
  (`Cslib.Complexity.PH_ne_PolyL_of_collapse`, `Cslib.Complexity.SigmaP_ssubset_PH_of_PH_eq_PolyL`).
* **Exponential padding**: `P ⊆ PolyL → EXP = PSPACE`
  (`Cslib.Complexity.EXP_eq_PSPACE_of_P_subset_PolyL`), padding `DTIME(2^{n^d})` instances to
  length `2^{n^d}` in polynomial space and composing with a `DSPACE(log^K N)` decider.
* **`CVP` completeness for `L`-uniform `NC`**: `P ⊆ LogspaceUniformNC k`,
  `P ⊆ LogspaceUniformNCAll`, and `P = LogspaceUniformNCAll` hold iff `circuitValueBits` lies in
  the target class, by hardwiring the length-dependent tableau prefix via a streaming logspace
  query machine.

## Main definitions

* `Cslib.Complexity.circuitValueBits`: the encoded bit-string Circuit Value Problem
  `encCircuitValue '' CircuitValue`.

## Main results

* `Cslib.Complexity.NL_ssubset_PolyL`: `NL ⊂ PolyL`.
* `Cslib.Complexity.BPL_ssubset_PolyL`: `BPL ⊂ PolyL` via Nisan's theorem and the space hierarchy
  theorem.
* `Cslib.Complexity.compl_mem_PolyL`: `PolyL` is closed under complement.
* `Cslib.Complexity.LogSpaceReducible.mem_DSPACE_log2_pow`,
  `Cslib.Complexity.LogSpaceReducible.mem_PolyL`: logspace reduction closure of `DSPACE(log^k n)`
  (`k ≥ 1`) and `PolyL`.
* `Cslib.Complexity.exists_subset_DSPACE_log2_pow_of_logSpaceComplete`,
  `Cslib.Complexity.ne_PolyL_of_logSpaceComplete`: any class with a `LogSpaceComplete` problem
  collapses into a fixed `DSPACE(log^K n)` level under `⊆ PolyL`, hence differs from `PolyL`.
* `Cslib.Complexity.circuitValueBits_mem_P`, `Cslib.Complexity.circuitValueBits_logSpaceComplete`:
  `circuitValueBits` is `LogSpaceComplete` for `P` on `encBits`.
* `Cslib.Complexity.exists_P_subset_DSPACE_log2_pow_of_P_subset_PolyL`: uniform collapse of `P`
  into a fixed `DSPACE(log^K n)` level under `P ⊆ PolyL`.
* `Cslib.Complexity.P_ne_PolyL`, `Cslib.Complexity.NP_ne_PolyL`, `Cslib.Complexity.coNP_ne_PolyL`,
  `Cslib.Complexity.SigmaP_ne_PolyL`, `Cslib.Complexity.PiP_ne_PolyL`,
  `Cslib.Complexity.PH_ne_PolyL_of_collapse`, `Cslib.Complexity.SigmaP_ssubset_PH_of_PH_eq_PolyL`,
  and `Cslib.Complexity.LUniformNCAll_ssubset_P_or_ssubset_PolyL`: unconditional non-equalities
  and strict-containment disjunction.
* `Cslib.Complexity.EXP_eq_PSPACE_of_P_subset_PolyL`: `P ⊆ PolyL → EXP = PSPACE`.
* `Cslib.Complexity.P_subset_LUniformNC_iff_circuitValueBits_mem`,
  `Cslib.Complexity.P_subset_LUniformNCAll_iff_circuitValueBits_mem`, and
  `Cslib.Complexity.P_eq_LUniformNCAll_iff_circuitValueBits_mem`: `P ⊆ LogspaceUniformNC k`,
  `P ⊆ LogspaceUniformNCAll`, and `P = LogspaceUniformNCAll` iff `circuitValueBits` lies in the
  class.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [R. V. Book, *Comparing complexity classes*][Book1974]
* [R. V. Book, *Translational lemmas, polynomial time, and $(\log n)^j$-space*][Book1976]
* [R. E. Ladner, *The circuit value problem is log space complete for P*][Ladner1975]
* [N. Nisan, *Pseudorandom generators for space-bounded computation*][Nisan1992]
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
* [W. J. Savitch, *Relationships between nondeterministic and deterministic tape
  complexities*][Savitch1970]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

public section

namespace Cslib.Complexity

open Filter Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### `NL ⊂ PolyL`, complement closure, and logspace reduction closure -/

/-- **Strict inclusion `NL ⊂ PolyL`** from Savitch's theorem and the space hierarchy theorem
[Savitch1970], [Arora and Barak][AroraBarak09]. -/
theorem NL_ssubset_PolyL : NL encBits ⊂ PolyL encBits :=
  Set.ssubset_of_subset_of_ssubset NL_subset_DSPACE_log2_sq <|
    Set.ssubset_of_ssubset_of_subset (DSPACE_log2_pow_ssubset_DSPACE_log2_pow_succ 1)
      (DSPACE_log2_pow_subset_PolyL 3)

/-- **`PolyL` is closed under complement** via `Cslib.Complexity.compl_mem_DSPACE`. -/
theorem compl_mem_PolyL {α : Type} {enc : α ↪ List Bool} {A : Set α} (h : A ∈ PolyL enc) :
    Aᶜ ∈ PolyL enc :=
  let ⟨k, hk⟩ := mem_PolyL.mp h
  mem_PolyL.mpr ⟨k, compl_mem_DSPACE hk⟩

/-- **`DSPACE(log₂ n ^ k)` (`k ≥ 1`) is closed under logspace many-one reductions** via small-space
composition (`Turing.MultiTapeTM.ComputableInTimeAndSpace.comp_space`). -/
theorem LogSpaceReducible.mem_DSPACE_log2_pow {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β} {k : ℕ} (hk : 1 ≤ k)
    (hAB : LogSpaceReducible encA encB A B)
    (hB : B ∈ DSPACE encB (fun n => Nat.log2 n ^ k)) :
    A ∈ DSPACE encA (fun n => Nat.log2 n ^ k) := by
  obtain ⟨f, hf, hred⟩ := hAB
  obtain ⟨C, d, hlen⟩ := hf.polyBounded_length.exists_le
  obtain ⟨tf, cf, htf⟩ := hf
  obtain ⟨c₁, c₂, tg, hdec⟩ := mem_DSPACE_iff.mp hB
  obtain ⟨g, hg, hgB⟩ := decidableInTimeAndSpace_iff.mp hdec
  obtain ⟨c, hcomp⟩ := htf.comp_space hg
  set K := Nat.size (C + 1) + 2 * d + 1
  set M := cf + c₁ * K ^ k * 2 ^ k + 2 + K
  set M₀ := cf + c₁ * K ^ k + c₂ + 2 + K + 1
  refine mem_DSPACE_iff.mpr ⟨c * M, c * M₀, _, decidableInTimeAndSpace_iff.mpr
    ⟨g ∘ f, hcomp.mono (fun _ => le_rfl) fun a => ?_, fun a => (hred a).trans (hgB (f a))⟩⟩
  set L := Nat.log2 (encA a).length
  have hL_pow : L ≤ L ^ k := Nat.le_self_pow (by omega) L
  have hmid_enc : (encNat ((encB (f a)).length + 1)).length ≤ K * (L + 1) :=
    length_encNat_le_of_le_mul_pow <| by
      rw [Nat.add_one_mul]
      exact Nat.add_le_add (hlen a) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  have hc1 : c₁ * Nat.log2 (encB (f a)).length ^ k ≤ c₁ * K ^ k * 2 ^ k * L ^ k + c₁ * K ^ k :=
    ((Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left
      ((Nat.le_succ _).trans ((log2_succ_le_length_encNat _).trans hmid_enc)) k)).trans_eq
        (by rw [mul_pow, ← Nat.mul_assoc])).trans
      (Nat.mul_add_one_pow_le_two_pow (c₁ * K ^ k) k L)
  have hin_enc : (encNat ((encA a).length + 1)).length ≤ L + 2 :=
    length_encNat_le_log2_add_two le_rfl
  rw [Nat.mul_assoc c M, ← Nat.mul_add]
  refine Nat.mul_le_mul_left c ?_
  dsimp only [M, M₀, L] at *
  nlinarith

private theorem exists_pos_mem_DSPACE_log2_pow_of_mem_PolyL {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hA : A ∈ PolyL enc) :
    ∃ K : ℕ, 1 ≤ K ∧ A ∈ DSPACE enc (fun n => Nat.log2 n ^ K) := by
  obtain ⟨k, hk⟩ := Cslib.Complexity.mem_PolyL.mp hA
  refine ⟨max k 1, le_max_right k 1, DSPACE_mono_of_le_mul_add (C := 1) (fun n => ?_) hk⟩
  rcases k with _ | k <;> simp

/-- **`PolyL` is closed under logspace many-one reductions**, for arbitrary encodings. -/
theorem LogSpaceReducible.mem_PolyL {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β}
    (hAB : LogSpaceReducible encA encB A B) (hB : B ∈ PolyL encB) :
    A ∈ PolyL encA :=
  let ⟨K, hK1, hBK⟩ := exists_pos_mem_DSPACE_log2_pow_of_mem_PolyL hB
  DSPACE_log2_pow_subset_PolyL K (hAB.mem_DSPACE_log2_pow hK1 hBK)

/-- If a `LogSpaceComplete` problem `B` for `C` lies in `PolyL`, then `C` collapses uniformly into
a single fixed `DSPACE(log₂ n ^ K)` level across all encodings. -/
theorem exists_subset_DSPACE_log2_pow_of_logSpaceComplete
    {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)} {β : Type} {encB : β ↪ List Bool}
    {B : Set β} (hB : LogSpaceComplete C encB B) (hPoly : B ∈ PolyL encB) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ {α : Type} (enc : α ↪ List Bool), C enc ⊆ DSPACE enc (fun n => Nat.log2 n ^ K) :=
  let ⟨K, hK1, hBK⟩ := exists_pos_mem_DSPACE_log2_pow_of_mem_PolyL hPoly
  ⟨K, hK1, fun enc A hA => (hB.2 enc A hA).mem_DSPACE_log2_pow hK1 hBK⟩

/-- **Absence of `LogSpaceComplete` problems in `PolyL`**: any class `C` with a `LogSpaceComplete`
problem on `encBits` differs from `PolyL encBits` [Book][Book1974], [Book][Book1976]. -/
theorem ne_PolyL_of_logSpaceComplete {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    {B : Set (List Bool)} (hB : LogSpaceComplete C encBits B) :
    C encBits ≠ PolyL encBits := fun hEq => by
  obtain ⟨K, hK1, hsub⟩ := exists_subset_DSPACE_log2_pow_of_logSpaceComplete hB (hEq ▸ hB.1)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK1
  exact (DSPACE_log2_pow_ssubset_DSPACE_log2_pow_succ k).2
    ((DSPACE_log2_pow_subset_PolyL (k + 2)).trans (hEq.symm ▸ hsub encBits))

/-! ### Bit-string Circuit Value Problem (`circuitValueBits`) and `P ≠ PolyL` -/

/-- The bit-string Circuit Value Problem: images of accepting instances under `encCircuitValue`. -/
@[expose] def circuitValueBits : Set (List Bool) :=
  encCircuitValue '' CircuitValue

/-- Transport a `PartialDecoder` across an encoding-preserving bijection. -/
private def pdecMap {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}
    (D : PartialDecoder enc) (toFun : α → β) (invFun : β → α)
    (right_inv : ∀ b, toFun (invFun b) = b) (hEnc : ∀ a, enc' (toFun a) = enc a) :
    PartialDecoder enc' where
  decode w := (D.decode w).map toFun
  decode_eq_some_iff w b := by
    simp only [Option.map_eq_some_iff, D.decode_eq_some_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact (hEnc a).trans ha
    · intro hb
      exact ⟨invFun b, (hEnc (invFun b)).symm.trans ((right_inv b).symm ▸ hb), right_inv b⟩
  computable := D.computable.of_enc_eq fun w => by
    cases D.decode w <;> simp [hEnc]

/-- Decoded raw single-output De Morgan circuit `(numInputs, gates, outputs)`. -/
private structure RawCircuit where
  /-- Number of circuit inputs `n` (encoded in unary). -/
  numInputs : ℕ
  /-- List of raw gate specifications `(op, wires)`. -/
  gates : List (Op × List ℕ)
  /-- List of output wire indices. -/
  outputs : List ℕ

/-- Bit-for-bit encoding of `RawCircuit` matching `encProd encUnary encCode`: framed unary
`numInputs`, framed `encList encGate` `gates`, then `encList encNat` `outputs`. -/
private enc_structure encRawCircuit : RawCircuit where
  numInputs : encUnary, gates : (encList encGate), outputs : (encList encNat)

/-- Decoded raw Circuit Value Problem instance `(circuit, bits)`. -/
private structure CVRaw where
  /-- Decoded single-output circuit code and input arity. -/
  circuit : RawCircuit
  /-- Candidate input bitstring. -/
  bits : List Bool

/-- Bit-for-bit encoding of `CVRaw` matching `encProd (encProd encUnary encCode) encBits`: framed
`encRawCircuit` `circuit`, then `encBits` `bits`. -/
private enc_structure encCVRaw : CVRaw where
  circuit : encRawCircuit, bits : encBits

private def pdecCVRaw : PartialDecoder encCVRaw :=
  pdecMap
    (PartialDecoder.pair
      (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.unary) Boolean.partialDecoderCode)
      (PartialDecoder.ofDecoder Decoder.bits))
    (fun ((n, (gs, outs)), bits) => ⟨⟨n, gs, outs⟩, bits⟩)
    (fun r => ((r.circuit.numInputs, (r.circuit.gates, r.circuit.outputs)), r.bits))
    (fun _ => rfl)
    (fun ((_, (_, _)), _) => rfl)

/-- Polynomial-time well-formedness check for a raw single-output De Morgan circuit. -/
private def isValidCodeBool (c : RawCircuit) : Bool :=
  codeCheck signature c.numInputs c.gates &&
  decide (c.outputs.length = 1) &&
  c.outputs.all fun o => decide (o < c.numInputs + c.gates.length)

private theorem isValidCodeBool_eq_true_iff (c : RawCircuit) :
    isValidCodeBool c = true ↔
      (Circuit.ofCode c.numInputs 1 (c.gates, c.outputs) :
        Option (Circuit signature c.numInputs 1)).isSome := by
  simp [Circuit.isSome_ofCode_iff, isValidCodeBool, codeCheck_eq_true_iff, and_assoc]

@[local fun_prop]
private theorem computableInPolyTime_isValidCodeBool :
    ComputableInPolyTime isValidCodeBool encRawCircuit encBool := by
  have _ := Circuits.computableInPolyTime_codeCheck (σ := signature) (eOp := encOp)
    (ComputableInPolyTime.of_finite _) (encRawCircuit_numInputs_polyTime .id')
    (encRawCircuit_gates_polyTime .id')
  polytime [isValidCodeBool]

private def evalCVBits (w : List Bool) : Bool :=
  (pdecCVRaw.decode w).elim false fun r =>
    decide (r.bits.length = r.circuit.numInputs) &&
    isValidCodeBool r.circuit &&
    evalOutput r.bits r.circuit.gates (r.circuit.outputs.headD 0)

private theorem evalCVBits_eq_true_iff (w : List Bool) :
    evalCVBits w = true ↔ w ∈ circuitValueBits := by
  unfold evalCVBits circuitValueBits
  cases hdec : pdecCVRaw.decode w with
  | none =>
    simp only [Option.elim_none, Bool.false_eq_true, false_iff, Set.mem_image, not_exists, not_and]
    exact fun ⟨n, c, x⟩ _ hx => (pdecCVRaw.decode_eq_none_iff w).mp hdec
      ⟨⟨⟨n, c.code.1, c.code.2⟩, List.ofFn x⟩, hx⟩
  | some r =>
    obtain ⟨⟨n, gs, outs⟩, bits⟩ := r
    have henc : encCVRaw ⟨⟨n, gs, outs⟩, bits⟩ = w := (pdecCVRaw.decode_eq_some_iff w _).mp hdec
    simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq, isValidCodeBool_eq_true_iff]
    constructor
    · rintro ⟨⟨rfl, hsome⟩, heval⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      have hcode : c.code = (gs, outs) := Circuit.code_of_ofCode_eq_some hc
      refine ⟨⟨_, c, fun i => bits[i.val]⟩, ?_, by
        dsimp only [encCircuitValue_apply]
        rw [hcode, List.ofFn_getElem]
        exact henc⟩
      rw [mem_CircuitValue, Circuit.eval_eq_evalOutput]
      change evalOutput (List.ofFn fun i => bits[i.val]) c.code.1 (c.code.2.headD 0) = true
      rwa [List.ofFn_getElem, hcode]
    · rintro ⟨⟨n', c', x'⟩, hmem, hx⟩
      have hEq : (⟨⟨n, gs, outs⟩, bits⟩ : CVRaw) = ⟨⟨n', c'.code.1, c'.code.2⟩, List.ofFn x'⟩ :=
        encCVRaw.injective (henc.trans hx.symm)
      cases hEq
      rw [mem_CircuitValue, Circuit.eval_eq_evalOutput] at hmem
      exact ⟨⟨List.length_ofFn, by rw [Circuit.ofCode_code]; rfl⟩, hmem⟩

/-- **`circuitValueBits ∈ P encBits`**: checking canonical encoding, well-formedness, arity match,
and evaluating the circuit runs in deterministic polynomial time. -/
theorem circuitValueBits_mem_P : circuitValueBits ∈ P encBits :=
  ⟨evalCVBits, ComputableInPolyTime.optionElimWithInput pdecCVRaw.computable (.const false)
    (by polytime), fun w => (evalCVBits_eq_true_iff w).symm⟩

/-- **`circuitValueBits` is `LogSpaceComplete` for `P` on `encBits`** [Ladner1975]. -/
theorem circuitValueBits_logSpaceComplete : LogSpaceComplete @P encBits circuitValueBits := by
  refine ⟨circuitValueBits_mem_P, fun _ enc A hA => ?_⟩
  exact (CircuitValue.logSpaceReducible_of_mem_P hA).trans
    ⟨encCircuitValue, ComputableInLogSpace.of_eq fun _ => rfl,
      fun x => ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, h⟩ => encCircuitValue.injective h ▸ hy⟩⟩

/-- **Uniform collapse under `P ⊆ PolyL`**: if `P encBits ⊆ PolyL encBits`, then `P` collapses
uniformly (across all types and encodings) into a single fixed level `DSPACE(log₂ n ^ K)`. -/
theorem exists_P_subset_DSPACE_log2_pow_of_P_subset_PolyL
    (h : P encBits ⊆ PolyL encBits) :
    ∃ K : ℕ, 1 ≤ K ∧
      ∀ {α : Type} (enc : α ↪ List Bool), P enc ⊆ DSPACE enc (fun n => Nat.log2 n ^ K) :=
  exists_subset_DSPACE_log2_pow_of_logSpaceComplete circuitValueBits_logSpaceComplete
    (h circuitValueBits_mem_P)

/-- **Unconditional non-equality `P ≠ PolyL`** [Book][Book1974], [Book][Book1976]. -/
theorem P_ne_PolyL : P encBits ≠ PolyL encBits :=
  ne_PolyL_of_logSpaceComplete circuitValueBits_logSpaceComplete

/-- **`L`-uniform `NC` is strictly contained in at least one of `P` and `PolyL`**, combining
`LogspaceUniformNCAll ⊆ P ∩ PolyL` (`Cslib.Circuits.Boolean.LogspaceUniformNCAll_subset_P`,
`Cslib.Circuits.Boolean.LogspaceUniformNCAll_subset_PolyL`) with `P ≠ PolyL` (`P_ne_PolyL`). -/
theorem LUniformNCAll_ssubset_P_or_ssubset_PolyL :
    LogspaceUniformNCAll ⊂ P encBits ∨ LogspaceUniformNCAll ⊂ PolyL encBits := by
  by_cases hP : LogspaceUniformNCAll = P encBits
  · right
    exact Set.ssubset_iff_subset_ne.mpr ⟨LogspaceUniformNCAll_subset_PolyL, hP ▸ P_ne_PolyL⟩
  · left
    exact Set.ssubset_iff_subset_ne.mpr ⟨LogspaceUniformNCAll_subset_P, hP⟩

/-! ### `LogSpaceComplete` problems for `Σₖᵖ` and unconditional `Σₖᵖ ≠ PolyL`, `NP ≠ PolyL` -/

/-- Logspace computability of `1^N ↦ ⟨N, Tableau.circuit tm N (timeBound C d N)⟩`. -/
private theorem computableInLogSpace_tableauCircuit {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) (C d : ℕ) :
    ComputableInLogSpace
      (fun N : ℕ =>
        (⟨N, Tableau.circuit tm N (CircuitValue.timeBound C d N)⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) :=
  ((ComputableInLogSpace.of_undelimit (f := fun x : CircuitValueInstance =>
      (⟨x.arity, x.circuit⟩ : Σ n, Circuit signature n 1)) (encIn := encCircuitValue)
      (encOut := encCircuit 1) fun _ => by
        simp only [encCircuitValue_apply, encCircuit_apply, encProd_apply,
          undelimit_delimit_append]).comp
    ((CircuitValue.computableInLogSpace_tableauInstance tm C d).comp
      (computableInLogSpace_delimit encUnary))).congr_fun fun N => by
    have hlen : (encUnary N).length = N := List.length_replicate
    dsimp only [Function.comp_apply, CircuitValue.tableauInstance]
    rw [hlen]

/-- Evaluating a fixed `Polynomial ℕ` in unary is computable in logarithmic space. -/
private theorem computableInLogSpace_polynomial_eval (p : Polynomial ℕ) :
    ComputableInLogSpace (fun n : ℕ => p.eval n) encUnary encUnary := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simpa only [Polynomial.eval_add] using ComputableInLogSpace.unaryAdd ihp ihq
  | monomial k c =>
    refine (ComputableInLogSpace.unaryMulConst c
      (ComputableInLogSpace.unaryPowConst k .id)).congr_fun fun n => ?_
    simp only [Polynomial.eval_monomial, Nat.mul_comm]

/-- Decoded raw `k`-alternating Partial-Input Circuit Satisfiability instance `(blockLens,
circuit, prefixBits)`. -/
private structure AltCVRaw where
  /-- Unary quantifier block lengths `ns`. -/
  blockLens : List ℕ
  /-- Decoded single-output circuit code and input arity `N`. -/
  circuit : RawCircuit
  /-- Hardwired prefix bits `u`. -/
  prefixBits : List Bool

/-- Purely private flat encoding of `AltCVRaw`: framed `encList encUnary` `blockLens`, framed
`encRawCircuit` `circuit`, then `encBits` `prefixBits`. -/
private enc_structure encAltCV : AltCVRaw where
  blockLens : (encList encUnary), circuit : encRawCircuit, prefixBits : encBits

private def pdecAltCV : PartialDecoder encAltCV :=
  pdecMap
    (PartialDecoder.pair (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.unary))
      (PartialDecoder.pair
        (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.unary) Boolean.partialDecoderCode)
        (PartialDecoder.ofDecoder Decoder.bits)))
    (fun (ns, ((n, (gs, outs)), u)) => ⟨ns, ⟨n, gs, outs⟩, u⟩)
    (fun r => (r.blockLens, ((r.circuit.numInputs, (r.circuit.gates, r.circuit.outputs)),
      r.prefixBits)))
    (fun _ => rfl)
    (fun (_, ((_, (_, _)), _)) => rfl)

/-- Extract block `i` of length `ns[i]` from `ns.length` length-`L` blocks and concatenate. -/
private def extractSlices (L : ℕ) (ns : List ℕ) (W : List Bool) : List Bool :=
  (ns.zipIdx).flatMap fun p => (W.drop (p.2 * L)).take p.1

private theorem extractSlices_cons_of_le {L m : ℕ} (hm : m ≤ L) (ms : List ℕ) (w v : List Bool)
    (hw : w.length = L) :
    extractSlices L (m :: ms) (w ++ v) = w.take m ++ extractSlices L ms v := by
  unfold extractSlices
  rw [List.zipIdx_cons, List.flatMap_cons, List.zipIdx_succ, List.flatMap_map]
  simp only [Nat.zero_mul, List.drop_zero, List.take_append_of_le_length (hw.symm ▸ hm)]
  refine congrArg (w.take m ++ ·) (List.flatMap_congr fun p _ => ?_)
  rw [List.drop_append, hw, Nat.succ_mul, Nat.add_comm (p.2 * L) L, Nat.add_sub_cancel_left,
    List.drop_eq_nil_of_le (by omega), List.nil_append]

private theorem alternation_extractSlices {L : ℕ} {ns : List ℕ} (hns : ∀ m ∈ ns, m ≤ L)
    (q : Bool) (P : List Bool → Prop) :
    Alternation q (List.replicate ns.length L) (fun W => P (extractSlices L ns W)) ↔
      Alternation q ns P := by
  induction ns generalizing q P with
  | nil => simp [extractSlices]
  | cons m ms ih =>
    have hm : m ≤ L := hns m (List.mem_cons_self ..)
    have hms : ∀ a ∈ ms, a ≤ L := fun a ha => hns a (List.mem_cons_of_mem _ ha)
    have htake {w : List Bool} (hw : w.length = L) (q' : Bool) :
        Alternation q' (List.replicate ms.length L)
          (fun v => P (extractSlices L (m :: ms) (w ++ v))) ↔
          Alternation q' ms (fun u => P (w.take m ++ u)) :=
      (alternation_congr fun v => by rw [extractSlices_cons_of_le hm ms w v hw]).trans (ih hms q' _)
    have hpad {w : List Bool} (hw : w.length = m) :
        (w ++ List.replicate (L - m) false).length = L ∧
        (w ++ List.replicate (L - m) false).take m = w :=
      ⟨by rw [List.length_append, hw, List.length_replicate, Nat.add_sub_of_le hm],
       by rw [List.take_append_of_le_length hw.ge, ← hw, List.take_length]⟩
    cases q
    · simp only [List.length_cons, List.replicate_succ, alternation_false_cons]
      refine ⟨fun h w hw => ?_, fun h w hw =>
        (htake hw true).mpr (h (w.take m) (by simp [hw, hm]))⟩
      obtain ⟨hlen, htk⟩ := hpad hw
      simpa only [htk] using (htake hlen true).mp (h _ hlen)
    · simp only [List.length_cons, List.replicate_succ, alternation_true_cons]
      refine ⟨fun ⟨w, hw, h⟩ => ⟨w.take m, by simp [hw, hm], (htake hw false).mp h⟩,
        fun ⟨w, hw, h⟩ => ?_⟩
      obtain ⟨hlen, htk⟩ := hpad hw
      exact ⟨_, hlen, (htake hlen false).mpr (htk.symm ▸ h)⟩

@[local fun_prop]
private theorem computableInPolyTime_extractSlices {α : Type} {encIn : α ↪ List Bool}
    {L : α → ℕ} {ns : α → List ℕ} {W : α → List Bool}
    (hL : ComputableInPolyTime L encIn encUnary)
    (hns : ComputableInPolyTime ns encIn (encList encUnary))
    (hW : ComputableInPolyTime W encIn encBits) :
    ComputableInPolyTime (fun x => extractSlices (L x) (ns x) (W x)) encIn encBits := by
  unfold extractSlices
  exact ComputableInPolyTime.flatMapToBitsWithInput (by fun_prop) (by fun_prop)

/-- The `k`-alternating Partial-Input Circuit Satisfiability problem on `encBits`,
`LogSpaceComplete` for `SigmaP k`. -/
private def altCircuitSATBits (k : ℕ) : Set (List Bool) :=
  {word | ∃ (ns : List ℕ) (N : ℕ) (code : List (Op × List ℕ) × List ℕ) (u : List Bool),
    encAltCV ⟨ns, ⟨N, code.1, code.2⟩, u⟩ = word ∧
    ns.length = k ∧
    u.length + ns.sum = N ∧
    (Circuit.ofCode N 1 code : Option (Circuit signature N 1)).isSome ∧
    Alternation true ns fun w => evalOutput (u ++ w) code.1 (code.2.headD 0) = true}

private def altCircuitVerifier (k : ℕ) (x : List Bool × List Bool) : Bool :=
  (pdecAltCV.decode x.1).elim false fun r =>
    decide (r.blockLens.length = k) &&
    decide (r.prefixBits.length + r.blockLens.sum = r.circuit.numInputs) &&
    isValidCodeBool r.circuit &&
    evalOutput (r.prefixBits ++ extractSlices x.1.length r.blockLens x.2)
      r.circuit.gates (r.circuit.outputs.headD 0)

private theorem length_mem_le_encAltCV {ns : List ℕ} {N : ℕ} {code : List (Op × List ℕ) × List ℕ}
    {u : List Bool} {m : ℕ} (hm : m ∈ ns) :
    m ≤ (encAltCV ⟨ns, ⟨N, code.1, code.2⟩, u⟩).length := by
  have h1 : m ≤ (encList encUnary ns).length := by
    simpa only [encUnary_apply, List.length_replicate] using length_le_encList_of_mem encUnary hm
  simp only [encAltCV_apply, encAltCVFields, length_encProd]
  omega

private theorem computableInPolyTime_altCircuitVerifier (k : ℕ) :
    ComputableInPolyTime (altCircuitVerifier k) (encProd encBits encBits) encBool :=
  ComputableInPolyTime.optionElimWithInput
    (pdecAltCV.computable.comp (ComputableInPolyTime.fst encBits encBits))
    (.const false) (by polytime)

private theorem altCircuitSATBits_mem_SigmaP (k : ℕ) :
    altCircuitSATBits k ∈ SigmaP k encBits := by
  refine ⟨List.replicate k Polynomial.X, altCircuitVerifier k, List.length_replicate,
    computableInPolyTime_altCircuitVerifier k, fun word => ?_⟩
  have hconst_and : ∀ (q : Bool) (ns' : List ℕ) (b : Bool) (P : List Bool → Prop),
      Alternation q ns' (fun W => b = true ∧ P W) ↔ b = true ∧ Alternation q ns' P := by
    intro q ns' b P
    induction ns' generalizing q P with
    | nil => simp
    | cons m ms ih =>
      cases b <;> cases q
      · exact ⟨fun h => absurd ((ih true _).mp (h (List.replicate m false) List.length_replicate)).1
          Bool.false_ne_true, fun h => absurd h.1 Bool.false_ne_true⟩
      · exact ⟨fun ⟨_, _, h⟩ => absurd ((ih false _).mp h).1 Bool.false_ne_true,
          fun h => absurd h.1 Bool.false_ne_true⟩
      · simp [alternation_false_cons]
      · simp [alternation_true_cons]
  rw [encBits_apply, List.map_replicate, Polynomial.eval_X]
  unfold altCircuitSATBits altCircuitVerifier
  cases hdec : pdecAltCV.decode word with
  | none =>
    simp only [Set.mem_ofPred_eq, hdec, Option.elim_none]
    exact ⟨fun ⟨ns, N, code, u, henc, _⟩ =>
        ((pdecAltCV.decode_eq_none_iff word).mp hdec ⟨⟨ns, ⟨N, code.1, code.2⟩, u⟩, henc⟩).elim,
      fun h => absurd ((hconst_and true _ false fun _ => True).mp
        ((alternation_congr fun _ => by simp).mp h)).1 Bool.false_ne_true⟩
  | some r =>
    obtain ⟨ns, ⟨N, gs, outs⟩, u⟩ := r
    have henc : encAltCV ⟨ns, ⟨N, gs, outs⟩, u⟩ = word :=
      (pdecAltCV.decode_eq_some_iff word _).mp hdec
    simp only [Set.mem_ofPred_eq, hdec, Option.elim_some]
    rw [(alternation_congr fun _ => eq_iff_iff.mp (Bool.and_eq_true _ _)).trans (hconst_and ..)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, isValidCodeBool_eq_true_iff]
    have hsl := fun (hlen : ns.length = k) => hlen ▸ alternation_extractSlices
      (fun m hm => henc ▸ length_mem_le_encAltCV (code := (gs, outs)) hm) true
      (fun w => evalOutput (u ++ w) gs (outs.headD 0) = true)
    exact ⟨fun ⟨ns', N', ⟨gs', outs'⟩, u', henc', hlen, hsum, hvalid, halt⟩ => by
        cases encAltCV.injective (henc'.trans henc.symm)
        exact ⟨⟨⟨hlen, hsum⟩, hvalid⟩, (hsl hlen).mpr halt⟩,
      fun ⟨⟨⟨hlen, hsum⟩, hvalid⟩, halt⟩ =>
        ⟨ns, N, (gs, outs), u, henc, hlen, hsum, hvalid, (hsl hlen).mp halt⟩⟩

private theorem computableInLogSpace_map_poly {α : Type} {enc : α ↪ List Bool}
    (ps : List (Polynomial ℕ)) :
    ComputableInLogSpace (fun a : α => ps.map fun p => p.eval (enc a).length) enc
      (encList encUnary) := by
  have hlenEnc : ComputableInLogSpace (fun a : α => (enc a).length) enc encUnary :=
    ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.of_eq fun _ => rfl)
  induction ps with
  | nil => exact ComputableInLogSpace.const []
  | cons p ps ih =>
    exact ComputableInLogSpace.listCons ((computableInLogSpace_polynomial_eval p).comp hlenEnc) ih

private theorem altCircuitSATBits_logSpaceHard (k : ℕ) :
    LogSpaceHard (SigmaP k) encBits (altCircuitSATBits k) := by
  intro α enc A ⟨ps, V, hpsLen, hVpoly, hVer⟩
  obtain ⟨t, _, ht, -, tapes, State, hfin, tm, htm⟩ := hVpoly
  have := Fintype.ofFinite State
  classical
  obtain ⟨C, d, htle⟩ := polynomiallyBounded_iff_le.mp ht
  let nsOf (a : α) : List ℕ := ps.map fun p => p.eval (enc a).length
  let NOf (a : α) : ℕ := (delimit (enc a)).length + (nsOf a).sum
  let circOf (a : α) : Σ n, Circuit signature n 1 :=
    ⟨NOf a, Tableau.circuit tm (NOf a) (CircuitValue.timeBound C d (NOf a))⟩
  let red (a : α) : List Bool :=
    encAltCV ⟨nsOf a, ⟨NOf a, (circOf a).2.code.1, (circOf a).2.code.2⟩, delimit (enc a)⟩
  have hframe : ComputableInLogSpace (fun a : α => delimit (enc a)) enc encBits :=
    ComputableInLogSpace.of_delimit fun _ => rfl
  have hsumLog : ComputableInLogSpace (fun a : α => (nsOf a).sum) enc encUnary :=
    ((computableInLogSpace_polynomial_eval ps.sum).comp
      (ComputableInLogSpace.bitsLength.comp
        (ComputableInLogSpace.of_eq (encIn := enc) (encMid := encBits) (f := fun a : α => enc a)
          fun _ => rfl))).congr_fun
      fun a => by
        simpa only [Function.comp_apply, nsOf, Polynomial.coe_evalRingHom] using
          (map_list_sum (Polynomial.evalRingHom (enc a).length) ps).symm
  have hredLog : ComputableInLogSpace red enc encBits :=
    (ComputableInLogSpace.pair (computableInLogSpace_map_poly ps)
      (ComputableInLogSpace.pair ((computableInLogSpace_tableauCircuit tm C d).comp
        (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.bitsLength.comp hframe) hsumLog))
        hframe)).congr fun _ => rfl
  have hlen_alt : ∀ (q : Bool) (ms : List ℕ) (P Q : List Bool → Prop),
      (∀ w, w.length = ms.sum → (P w ↔ Q w)) → (Alternation q ms P ↔ Alternation q ms Q) := by
    intro q ms P Q hPQ
    induction ms generalizing q P Q with
    | nil => simpa only [alternation_nil, List.sum_nil] using hPQ [] rfl
    | cons m ms ih =>
      cases q
      · exact forall₂_congr fun w hw => ih true _ _ fun v hv =>
          hPQ (w ++ v) (by simp [hw, hv])
      · exact exists_congr fun w => and_congr_right fun hw => ih false _ _ fun v hv =>
          hPQ (w ++ v) (by simp [hw, hv])
  have hev_iff (a : α) (w : List Bool) (hw : w.length = (nsOf a).sum) :
      V (a, w) = true ↔
        evalOutput (delimit (enc a) ++ w) (circOf a).2.code.1
          ((circOf a).2.code.2.headD 0) = true := by
    have hN_eq : (encProd enc encBits (a, w)).length = NOf a := by
      simp only [NOf, encProd_apply, encBits_apply, List.length_append, hw]
    have hev := CircuitValue.eval_tableau_of_computesFun tm C d htm htle (a, w)
    rw [Circuit.eval_eq_evalOutput,
      show List.ofFn (fun i : Fin (encProd enc encBits (a, w)).length =>
          (encProd enc encBits (a, w))[i]) = encProd enc encBits (a, w) from List.ofFn_getElem,
      hN_eq] at hev
    simpa only [circOf, Circuit.code, List.ofFn_succ, List.ofFn_zero, List.headD_cons,
      encProd_apply, encBits_apply] using Iff.of_eq (congrArg (· = true) hev.symm)
  refine ⟨red, hredLog, fun a => (hVer a).trans ⟨fun halt =>
      ⟨nsOf a, NOf a, (circOf a).2.code, delimit (enc a), rfl, by simp [nsOf, hpsLen], rfl,
        by simp only [Circuit.ofCode_code, Option.isSome_some],
        (hlen_alt true (nsOf a) _ _ (hev_iff a)).mp halt⟩,
    fun ⟨_, _, ⟨_, _⟩, _, henc', _, _, _, halt⟩ => by
      cases encAltCV.injective henc'
      exact (hlen_alt true (nsOf a) _ _ (hev_iff a)).mpr halt⟩⟩

/-- **Unconditional non-equality `Σₖᵖ ≠ PolyL`** for every `k : ℕ`: `altCircuitSATBits k` is
`LogSpaceComplete` for `SigmaP k`, while `PolyL` has no `LogSpaceComplete` problem. -/
theorem SigmaP_ne_PolyL (k : ℕ) : SigmaP k encBits ≠ PolyL encBits :=
  ne_PolyL_of_logSpaceComplete ⟨altCircuitSATBits_mem_SigmaP k, altCircuitSATBits_logSpaceHard k⟩

/-- **Unconditional non-equality `Πₖᵖ ≠ PolyL`** for every `k : ℕ`, by complement closure of
`PolyL` and `Πₖᵖ = coΣₖᵖ`. -/
theorem PiP_ne_PolyL (k : ℕ) : PiP k encBits ≠ PolyL encBits := fun hEq =>
  SigmaP_ne_PolyL k <| Set.ext fun A =>
    compl_mem_PiP_iff.symm.trans <| (eq_iff_iff.mp (congrArg (Aᶜ ∈ ·) hEq)).trans
      ⟨fun hc => compl_compl A ▸ compl_mem_PolyL hc, compl_mem_PolyL⟩

/-- **Unconditional non-equality `NP ≠ PolyL`** (`k = 1` of `SigmaP_ne_PolyL`). -/
theorem NP_ne_PolyL : NP encBits ≠ PolyL encBits :=
  SigmaP_one (enc := encBits) ▸ SigmaP_ne_PolyL 1

/-- **Unconditional non-equality `coNP ≠ PolyL`** (`k = 1` of `PiP_ne_PolyL`). -/
theorem coNP_ne_PolyL : coNP encBits ≠ PolyL encBits :=
  PiP_one_eq_coNP (enc := encBits) ▸ PiP_ne_PolyL 1

/-- If `PH` collapses to any finite level `Σₖᵖ`, then `PH ≠ PolyL`. -/
theorem PH_ne_PolyL_of_collapse {k : ℕ} (h : PH encBits = SigmaP k encBits) :
    PH encBits ≠ PolyL encBits :=
  h ▸ SigmaP_ne_PolyL k

/-- Contrapositively, if `PH = PolyL`, then `Σₖᵖ ⊂ PH` for every `k`. -/
theorem SigmaP_ssubset_PH_of_PH_eq_PolyL (h : PH encBits = PolyL encBits) (k : ℕ) :
    SigmaP k encBits ⊂ PH encBits :=
  Set.ssubset_iff_subset_ne.mpr ⟨SigmaP_subset_PH k, fun hEq => PH_ne_PolyL_of_collapse hEq.symm h⟩

/-! ### Exponential padding: `P ⊆ PolyL → EXP = PSPACE` -/

private theorem exists_polySpace_expPad (d : ℕ) :
    ∃ t c, ComputableInTimeAndSpace
      (fun x : List Bool => delimit x ++ List.replicate (2 ^ (x.length ^ d)) true)
      encBits encBits t fun x => c * (x.length ^ d + Nat.log2 x.length + 1) := by
  let S (x : List Bool) : ℕ := x.length ^ d + Nat.log2 x.length + 1
  have hpow : ComputableInSpaceWithOutput (fun x : List Bool => x.length ^ d) encBits encNat S :=
    ((ComputableInLogSpace.unaryPowConst d
      ComputableInLogSpace.bitsLength).unaryToBinary_inSpace).mono_le
      fun _ => Nat.le_succ_of_le (Nat.le_add_left _ _)
  obtain ⟨_, c₁, htwo, -⟩ :=
    ComputableInSpaceWithOutput.budget_twoPow hpow
      (.of_le fun _ => Nat.le_succ_of_le (Nat.le_add_right _ _))
  obtain ⟨_, c₂, hnat⟩ := exists_computableInTimeAndSpace_natToUnary
  obtain ⟨c₃, hrep⟩ := htwo.comp_space hnat
  have hrepO : ComputableInO (fun x : List Bool => 2 ^ (x.length ^ d)) encBits encUnary _ S :=
    ComputableInO.of_bounds hrep (.refl _) ⟨c₃ * (2 * c₁ + c₂ + 6), fun x => by
      have h1 : (encNat (x.length + 1)).length ≤ Nat.log2 x.length + 2 :=
        length_encNat_le_log2_add_two le_rfl
      have h2 : (encNat (2 ^ (x.length ^ d))).length = x.length ^ d + 1 := length_encNat_two_pow _
      have h3 : (encNat ((encNat (2 ^ (x.length ^ d))).length + 1)).length ≤ x.length ^ d + 2 :=
        h2 ▸ length_encNat_le_self _
      dsimp only [Function.comp_apply, id_eq, encBits_apply, S] at *
      rw [h2] at h3 ⊢
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left c₃ (by nlinarith)⟩
  obtain ⟨t₀, c₀, hdel⟩ := ComputableInLogSpace.delimit
  have hdelO : ComputableInO delimit encBits encBits t₀ S :=
    ComputableInO.of_bounds hdel (.refl _) ⟨c₀, fun x =>
      Nat.mul_le_mul_left c₀ (Nat.add_le_add_right (Nat.le_succ_of_le (Nat.le_add_left _ _)) 1)⟩
  obtain ⟨c, h⟩ := hdelO.append hrepO
    (g := fun x : List Bool => delimit x ++ List.replicate (2 ^ (x.length ^ d)) true)
    (encOut := encBits) fun _ => rfl
  exact ⟨_, 3 * c, h.mono (fun _ => le_rfl) fun x => by
    rw [Nat.mul_comm 3 c, Nat.mul_assoc]
    refine Nat.mul_le_mul_left c ?_
    dsimp only [S]
    omega⟩

private theorem expPadded_mem_P_of_mem_DTIME {A : Set (List Bool)} {d : ℕ}
    (hA : A ∈ DTIME encBits (fun n => 2 ^ n ^ d)) :
    expPadded A d ∈ P encBits := by
  classical
  have hguardPoly :
      ComputableInPolyTime (fun p : ℕ × ℕ => decide (0 < p.2) && decide (p.1 ^ d ≤ Nat.log 2 p.2))
        (encProd encNat encNat) encBool := by
    have _ : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.log 2 p.2) (encProd encNat encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.binary_log_two.comp (.snd encNat encNat))
    polytime
  have hguard : ComputableInOWithOutput
      (fun y : List Bool => decide (2 ^ ((undelimit y).length ^ d) ≤ y.length))
      encBits encBool (fun y => y.length) (fun y => y.length) := by
    refine ((hguardPoly.natPair_inO.comp
      ((ComputableInOWithOutput.lengthNat.comp ComputableInOWithOutput.undelimit).prod
        ComputableInOWithOutput.lengthNat)).of_enc_eq (encOut := encBool) fun y =>
          congrArg encBool <| by
            rcases Nat.eq_zero_or_pos y.length with h0 | hN
            · simp [h0, Nat.not_le.mpr (Nat.two_pow_pos _)]
            · simp [hN, Nat.le_log_iff_pow_le one_lt_two hN.ne']).mono 5 (fun y => ?_) (fun y => ?_)
    all_goals
      have := length_undelimit_le y
      simp only [Function.comp_apply]
      omega
  have hdec :=
    hguard.ite ((computableInO_indicator_of_mem_DTIME hA).comp ComputableInOWithOutput.undelimit)
      (ComputableInOWithOutput.const (encIn := encBits) (encMid := encBool) false)
  rw [show expPadded A d = {y | (if decide (2 ^ ((undelimit y).length ^ d) ≤ y.length)
      then indicator A (undelimit y) else false) = true} from Set.ext fun y => by
    by_cases hg : 2 ^ ((undelimit y).length ^ d) ≤ y.length <;> simp [hg, indicator]]
  refine mem_P_iff_exists_mem_DTIME.mpr ⟨1, DTIME_mono_of_le_mul_add (t₁ := fun n => 4 * n) (C := 4)
    (fun n => by simp only [pow_one]; omega) (setOf_mem_DTIME_of_computableInO hdec fun y => ?_)⟩
  simp only [encBits_apply]
  split_ifs with hg
  · have := of_decide_eq_true hg; omega
  · omega

/-- **Translation / padding consequence**: if `P ⊆ PolyL`, then `EXP = PSPACE`
[Book][Book1974], [Book][Book1976]. -/
theorem EXP_eq_PSPACE_of_P_subset_PolyL (h : P encBits ⊆ PolyL encBits) :
    EXP encBits = PSPACE encBits := by
  refine Set.Subset.antisymm ?_ PSPACE_subset_EXP
  obtain ⟨K, _, hPsub⟩ := exists_P_subset_DSPACE_log2_pow_of_P_subset_PolyL h
  intro A hA
  obtain ⟨d, hd⟩ := mem_EXP_iff.mp hA
  obtain ⟨c₁, c₂, tg, hdec⟩ :=
    mem_DSPACE_iff.mp (hPsub encBits (expPadded_mem_P_of_mem_DTIME hd))
  obtain ⟨g, hg, hgB⟩ := decidableInTimeAndSpace_iff.mp hdec
  obtain ⟨tf, cf, hpad⟩ := exists_polySpace_expPad d
  obtain ⟨c, hcomp⟩ := hpad.comp_space hg
  refine mem_PSPACE_of_computableInTimeAndSpace (f := g ∘ fun x : List Bool =>
      delimit x ++ List.replicate (2 ^ (x.length ^ d)) true) ?_ hcomp fun x => ?_
  · refine (PolyBounded.of_polynomiallyBounded (fun x : List Bool => (encBits x).length)
      (bound := fun n : ℕ => c * (cf * (n ^ d + n + 1) +
        (c₁ * (n ^ d + n + 3) ^ K + c₂) + (n + 2) + (n ^ d + n + 3) + 1)) (by fun_prop)).mono
      fun x => ?_
    set n := x.length
    set y := delimit x ++ List.replicate (2 ^ (n ^ d)) true
    have hy_enc : (encNat (y.length + 1)).length ≤ n ^ d + n + 3 :=
      length_encNat_le_of_lt_two_pow <| by
        have hlt := Nat.lt_two_pow_self (n := n)
        have h1 : 2 ^ (n + 2) ≤ 2 ^ (n ^ d + n + 2) := Nat.pow_le_pow_right two_pos (by omega)
        have h2 : 2 ^ (n ^ d) ≤ 2 ^ (n ^ d + n + 2) := Nat.pow_le_pow_right two_pos (by omega)
        have hylen : y.length = 2 * n + 1 + 2 ^ (n ^ d) := by enc_len [y, n]
        rw [hylen, show n ^ d + n + 3 = (n ^ d + n + 2) + 1 by omega, pow_succ']
        rw [pow_succ', pow_succ'] at h1
        omega
    have hy_log : Nat.log2 y.length ≤ n ^ d + n + 3 :=
      (Nat.le_succ _).trans ((log2_succ_le_length_encNat _).trans hy_enc)
    have hx_enc : (encNat (n + 1)).length ≤ n + 2 :=
      (length_encNat_le_self (n + 1)).trans (Nat.le_succ _)
    have hlogn : Nat.log2 n ≤ n := Nat.log2_le_self n
    have hc1 := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hy_log K)
    simp only [encBits_apply]
    refine Nat.mul_le_mul_left c ?_
    dsimp only [y, n] at hy_enc hc1 hx_enc hlogn ⊢
    nlinarith
  · simpa only [Function.comp_apply, ← hgB] using
      (delimit_append_replicate_mem_expPadded_iff (d := d) le_rfl).symm

/-! ### `P ⊆ LogspaceUniformNCAll ↔ circuitValueBits ∈ LogspaceUniformNCAll` -/

open ComputableInLogSpace in
/-- **Logspace uniformity of prefix-hardwired circuits**: if `1^n ↦ r n` and `1^N ↦ ⟨N, U N⟩` are
computable in logarithmic space, then so is `1^n ↦ ⟨n, prefixCircuit (r n) (U (|r n| + n))⟩`. -/
private theorem computableInLogSpace_prefixCircuit_family
    {r : ℕ → List Bool} (hr : ComputableInLogSpace r encUnary encBits)
    {U : ∀ N, Circuit signature N 1}
    (hU : ComputableInLogSpace (fun N => (⟨N, U N⟩ : Σ N, Circuit signature N 1))
      encUnary (encCircuit 1)) :
    ComputableInLogSpace
      (fun n => (⟨n, prefixCircuit (r n) (U ((r n).length + n))⟩ : Σ n, Circuit signature n 1))
      encUnary (encCircuit 1) := by
  have hcode : ComputableInLogSpace (fun n => (U ((r n).length + n)).code) encUnary encCode :=
    (of_dropDelimited (f := fun c : Σ N, Circuit signature N 1 => c.2.code) (encIn := encCircuit 1)
      (encOut := encCode) fun _ => (dropDelimited_delimit_append _ _).symm).comp
      (hU.comp' ((bitsLength.comp' hr).unaryAdd .id))
  obtain ⟨rew, hrew_eq, hrew⟩ : ∃ rew : ℕ → ℕ → ℕ,
      (∀ n w, w < (r n).length + n + (U ((r n).length + n)).size → rew n w = prefixWire (r n) n w) ∧
      ComputableInLogSpace (fun p : ℕ × ℕ => rew p.1 p.2) (encProd encUnary encNat) encNat := by
    let B (n : ℕ) : ℕ := (r n).length + n + (U ((r n).length + n)).size
    have hB : ComputableInLogSpace B encUnary encUnary :=
      ((bitsLength.comp' hr).unaryAdd .id).unaryAdd
        ((listLength.comp' hcode.fst').congr_fun fun _ => (Circuit.length_code_fst _).symm)
    let clamp (p : ℕ × ℕ) : ℕ := if (encNat p.2).length ≤ (encNat (B p.1)).length then p.2 else 0
    have hFst := fst encUnary encNat
    have hclamp : ComputableInLogSpace clamp (encProd encUnary encNat) encNat :=
      ite_decide (unaryLe (bitsLength.comp' (snd encUnary encNat).encoding_comp)
        (bitsLength.comp' (hB.comp' hFst).unaryToBinary.encoding_comp)) (.snd _ _) (.const 0)
    obtain ⟨_, C, -, hC⟩ := (hB.comp' hFst).unaryToBinary_inSpace
    let f : ℕ × ℕ × ℕ × Bool → ℕ := fun (rLen, n, w, b) =>
      if w < rLen then n + if b then 1 else 0
      else if w < rLen + n then w - rLen else n + 2 + (w - (rLen + n))
    refine ⟨fun n w => prefixWire (r n) n (clamp (n, w)),
      fun n w hw => by simp only [clamp, length_encNat_mono (n := B n) hw.le, ↓reduceIte], ?_⟩
    refine (comp_logSpace_of_length_log (g := f)
      (((bitsLength.comp' (hr.comp' hFst)).unaryToBinary).pair (hFst.unaryToBinary.pair
        (hclamp.pair ((optionGetD false).comp'
          (computableInLogSpace_bitsGetElem?.comp' ((hr.comp' hFst).pair hclamp))))))
      ⟨6 * C + 4, fun ⟨n, w⟩ => ?_⟩ (by space [f])).congr_fun fun _ =>
        by simp only [prefixWire, f, List.getD_eq_getElem?_getD]
    have hcl : (encNat (clamp (n, w))).length ≤ (encNat (B n)).length := by
      by_cases h : w.bits.length ≤ (B n).bits.length <;> simp [clamp, h]
    have hBlen : _ ≤ C * (Nat.log2 (encProd encUnary encNat (n, w)).length + 1) := hC (n, w)
    have := length_encNat_mono (n := B n) (Nat.le_add_right_of_le (Nat.le_add_right (r n).length n))
    have := length_encNat_mono (m := n) (n := B n) (Nat.le_add_right_of_le (Nat.le_add_left _ _))
    simp only [length_encProd, encBool_apply, List.length_singleton] at hBlen ⊢
    nlinarith
  let mkG (n : ℕ) (g : Op × List ℕ) : Op × List ℕ := (g.1, g.2.map (rew n))
  have hgateRew : ComputableInLogSpace (fun p : ℕ × (Op × List ℕ) => mkG p.1 p.2)
      (encProd encUnary encGate) encGate :=
    pair (fst' (.snd encUnary encGate)) ((snd' (.snd encUnary encGate)).mapWithInput
      (f := fun (x : ℕ × (Op × List ℕ)) (w : ℕ) => rew x.1 w)
      (hrew.comp' (pair ((fst encUnary encGate).comp' (.fst _ _)) (.snd _ _))))
  have hgates' := listAppend (const (encIn := encUnary) (encMid := encList encGate)
    [(Op.const false, []), (Op.const true, [])]) (hcode.fst'.mapWithInput (f := mkG) hgateRew)
  refine (((ComputableInLogSpace.id (encIn := encUnary)).pair
    (hgates'.pair (hcode.snd'.mapWithInput (f := rew) hrew))).congr_fun
    (g := fun n => (n, prefixCode (r n) n (U ((r n).length + n)).code)) fun n => ?_).congr
    fun n => by rw [encCircuit_apply, code_prefixCircuit]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine congrArg (_ ++ ·) (List.map_congr_left fun g hg => ?_)
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp (by rwa [Circuit.code, Program.code_eq_ofFn_lines] at hg)
    exact Prod.ext rfl (List.map_congr_left fun _ hw =>
      match List.mem_ofFn.mp hw with | ⟨_, hk⟩ => hk ▸ (hrew_eq n _ (Wire.toNat_lt _)).symm)
  · exact List.map_congr_left fun _ hw =>
      match List.mem_ofFn.mp hw with | ⟨_, hi⟩ => hi ▸ (hrew_eq n _ (Wire.toNat_lt _)).symm

/-- **`P ⊆ LogspaceUniformNC k ↔ circuitValueBits ∈ LogspaceUniformNC k`** for every `k : ℕ`:
hardwiring the length-dependent tableau prefix into an `L`-uniform `NCᵏ` circuit family for
`circuitValueBits` decides every `A ∈ P encBits` in `LogspaceUniformNC k`
[Arora and Barak][AroraBarak09], [Ladner1975]. -/
theorem P_subset_LUniformNC_iff_circuitValueBits_mem (k : ℕ) :
    P encBits ⊆ LogspaceUniformNC k ↔ circuitValueBits ∈ LogspaceUniformNC k := by
  refine ⟨fun h => h circuitValueBits_mem_P, ?_⟩
  rintro ⟨U, hUgen, c, hU⟩ A ⟨f, hfpoly, hAf⟩
  obtain ⟨t, _, ht, -, tapes, State, hfin, tm, htm⟩ := hfpoly
  have := Fintype.ofFinite State
  classical
  obtain ⟨C, d, htle⟩ := polynomiallyBounded_iff_le.mp ht
  let pref (n : ℕ) : List Bool :=
    delimit (encCircuit 1 ⟨n, Tableau.circuit tm n (CircuitValue.timeBound C d n)⟩)
  have hpref : ComputableInLogSpace pref encUnary encBits :=
    (ComputableInLogSpace.of_delimit (encIn := encCircuit 1) (encOut := encBits)
      (f := fun c => delimit (encCircuit 1 c)) fun _ => rfl).comp
      (computableInLogSpace_tableauCircuit tm C d)
  obtain ⟨_, K, -, hK⟩ := (((ComputableInLogSpace.bitsLength.comp' hpref).unaryAdd .id).unaryAdd
    (.const 1)).unaryToBinary_inSpace
  refine ⟨fun n => prefixCircuit (pref n) (U ((pref n).length + n)),
    computableInLogSpace_prefixCircuit_family hpref hUgen, c * K ^ k + 1, fun n => ⟨?_, ?_⟩⟩
  · intro x
    funext j
    fin_cases j
    change (prefixCircuit (pref n) (U ((pref n).length + n))).eval interpretation x 0 =
      Language.slice A n x
    rw [eval_prefixCircuit, congrFun ((hU _).1 _) 0, Bool.eq_iff_iff]
    refine (Language.slice_eq_true_iff (L := circuitValueBits)).trans
      ((?_ : _ ∈ circuitValueBits ↔ List.ofFn x ∈ A).trans
        (Language.slice_eq_true_iff (L := A)).symm)
    have hword : List.ofFn (Fin.append (fun i : Fin (pref n).length => (pref n)[i.val]) x) =
        encCircuitValue (CircuitValue.tableauInstance tm C d (List.ofFn x)) := by
      rw [List.ofFn_fin_append, List.ofFn_getElem, encCircuitValue_apply,
        CircuitValue.tableauInstance, encProd_apply, encBits_apply]
      dsimp only [pref]
      rw [encCircuit_apply, show List.ofFn (fun i : Fin (List.ofFn x).length => (List.ofFn x)[i]) =
        List.ofFn x from List.ofFn_getElem, List.length_ofFn]
    rw [hword, circuitValueBits, encCircuitValue.injective.mem_set_image,
      mem_CircuitValue, hAf (List.ofFn x)]
    simpa only [CircuitValue.tableauInstance, encBits_apply] using Iff.of_eq <|
      congrArg (· = true) (CircuitValue.eval_tableau_of_computesFun tm C d htm htle (List.ofFn x))
  · have hlog : Nat.log 2 ((pref n).length + n) + 1 ≤ K * (Nat.log 2 n + 1) := by
      simpa only [encUnary_apply, List.length_replicate, Nat.log2_eq_log_two] using
        (log2_succ_le_length_encNat ((pref n).length + n)).trans (hK n)
    rw [Nat.add_mul, one_mul, Nat.mul_assoc]
    exact (depth_prefixCircuit_le (pref n) (U ((pref n).length + n))).trans
      (Nat.add_le_add ((hU ((pref n).length + n)).2.trans (Nat.mul_le_mul_left c
        ((Nat.pow_le_pow_left hlog k).trans_eq (mul_pow ..))))
        (Nat.one_le_pow k _ (Nat.succ_pos _)))

/-- **`P ⊆ LogspaceUniformNCAll ↔ circuitValueBits ∈ LogspaceUniformNCAll`**
[Arora and Barak][AroraBarak09], [Ladner1975]. -/
theorem P_subset_LUniformNCAll_iff_circuitValueBits_mem :
    P encBits ⊆ LogspaceUniformNCAll ↔ circuitValueBits ∈ LogspaceUniformNCAll :=
  ⟨fun h => h circuitValueBits_mem_P, fun hCV _ hA =>
    let ⟨k, hk⟩ := mem_LogspaceUniformNCAll.mp hCV
    mem_LogspaceUniformNCAll.mpr ⟨k, (P_subset_LUniformNC_iff_circuitValueBits_mem k).mpr hk hA⟩⟩

/-- **`P = LogspaceUniformNCAll ↔ circuitValueBits ∈ LogspaceUniformNCAll`**, combining
`Cslib.Circuits.Boolean.LogspaceUniformNCAll_subset_P` with
`P_subset_LUniformNCAll_iff_circuitValueBits_mem`
[Arora and Barak][AroraBarak09], [Ladner1975]. -/
theorem P_eq_LUniformNCAll_iff_circuitValueBits_mem :
    P encBits = LogspaceUniformNCAll ↔ circuitValueBits ∈ LogspaceUniformNCAll :=
  ⟨fun h => h.subset circuitValueBits_mem_P, fun h =>
    Set.Subset.antisymm (P_subset_LUniformNCAll_iff_circuitValueBits_mem.mpr h)
      LogspaceUniformNCAll_subset_P⟩

/-! ### Additional separation around `PolyL`: `BPL ⊂ PolyL` -/

/-- **Strict inclusion `BPL ⊂ PolyL`** from Nisan's theorem (`BPL ⊆ DSPACE(log₂² n)`) and the
space hierarchy theorem (`DSPACE(log₂² n) ⊂ DSPACE(log₂³ n) ⊆ PolyL`) [Nisan1992],
[Arora and Barak][AroraBarak09]. -/
theorem BPL_ssubset_PolyL : BPL encBits ⊂ PolyL encBits :=
  Set.ssubset_of_subset_of_ssubset BPL_subset_DSPACE_log2_sq <|
    Set.ssubset_of_ssubset_of_subset (DSPACE_log2_pow_ssubset_DSPACE_log2_pow_succ 1)
      (DSPACE_log2_pow_subset_PolyL 3)

end Cslib.Complexity
