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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LogSpace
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

/-! ### Auxiliary arithmetic bounds -/

private theorem length_encNat_succ_le_mul_log2 {m n C d : ℕ} (h : m ≤ C * (n + 1) ^ d) :
    (encNat (m + 1)).length ≤ (Nat.size (C + 1) + 2 * d + 1) * (Nat.log2 n + 1) :=
  length_encNat_le_of_le_mul_pow <| by
    rw [Nat.add_one_mul]
    exact Nat.add_le_add h (Nat.one_le_pow _ _ (Nat.succ_pos n))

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
    length_encNat_succ_le_mul_log2 (hlen a)
  have hc1 : c₁ * Nat.log2 (encB (f a)).length ^ k ≤ c₁ * K ^ k * 2 ^ k * L ^ k + c₁ * K ^ k :=
    ((Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left
      ((Nat.le_succ _).trans ((log2_succ_le_length_encNat _).trans hmid_enc)) k)).trans_eq
        (by rw [mul_pow, ← Nat.mul_assoc])).trans
      (Nat.mul_add_one_pow_le_two_pow (c₁ * K ^ k) k L)
  have hin_enc : (encNat ((encA a).length + 1)).length ≤ L + 2 :=
    length_encNat_le_log2_add_two le_rfl
  have hinner : cf * (L + 1) + (c₁ * Nat.log2 (encB (f a)).length ^ k + c₂) +
      (encNat ((encA a).length + 1)).length + (encNat ((encB (f a)).length + 1)).length + 1 ≤
      M * L ^ k + M₀ := by
    have hcf := Nat.mul_le_mul_left cf hL_pow
    have hKL := Nat.mul_le_mul_left K hL_pow
    have hcf1 : cf * (L + 1) = cf * L + cf := Nat.mul_succ cf L
    have hKL1 : K * (L + 1) = K * L + K := Nat.mul_succ K L
    dsimp only [M, M₀]
    simp only [Nat.add_mul]
    omega
  exact (Nat.mul_le_mul_left c hinner).trans_eq (by rw [Nat.mul_add, Nat.mul_assoc])

private theorem exists_pos_mem_DSPACE_log2_pow_of_mem_PolyL {α : Type} {enc : α ↪ List Bool}
    {A : Set α} (hA : A ∈ PolyL enc) :
    ∃ K : ℕ, 1 ≤ K ∧ A ∈ DSPACE enc (fun n => Nat.log2 n ^ K) := by
  obtain ⟨k, hk⟩ := Cslib.Complexity.mem_PolyL.mp hA
  refine ⟨max k 1, le_max_right k 1, DSPACE_mono_of_le_mul_add (C := 1) (fun n => ?_) hk⟩
  rcases k with _ | k
  · simp only [pow_zero, Nat.max_eq_right (Nat.zero_le 1), pow_one, one_mul, Nat.le_add_left]
  · rw [Nat.max_eq_left (Nat.succ_pos k), one_mul]
    exact Nat.le_add_right _ _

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
    · rintro ⟨⟨hlen, hsome⟩, heval⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hsome
      have hcode : c.code = (gs, outs) := Circuit.code_of_ofCode_eq_some hc
      let x : BitString n := fun i => bits[i.val]'(by omega)
      have hx : List.ofFn x = bits := List.ext_getElem (by simp [hlen]) fun _ _ _ => by simp [x]
      refine ⟨⟨n, c, x⟩, ?_, by rw [encCircuitValue_apply, hcode, hx]; exact henc⟩
      rw [mem_CircuitValue, Circuit.eval_eq_evalOutput]
      change evalOutput (List.ofFn x) c.code.1 (c.code.2.headD 0) = true
      rwa [hx, hcode]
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
      encUnary (encCircuit 1) := by
  have hraw : ComputableInLogSpace
      (fun N : ℕ => CircuitValue.tableauInstance tm C d (encUnary N)) encUnary encCircuitValue :=
    (CircuitValue.computableInLogSpace_tableauInstance tm C d).comp
      (computableInLogSpace_delimit encUnary)
  have hproj : ComputableInLogSpace
      (fun x : CircuitValueInstance =>
        (⟨x.arity, x.circuit⟩ : Σ n, Circuit signature n 1)) encCircuitValue (encCircuit 1) :=
    ComputableInLogSpace.of_undelimit fun _ => by
      simp only [encCircuitValue_apply, encCircuit_apply, encProd_apply, undelimit_delimit_append]
  refine (hproj.comp hraw).congr_fun fun N => ?_
  have hlen : (encUnary N).length = N := by simp only [encUnary_apply, List.length_replicate]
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
  rw [List.zipIdx_cons, List.flatMap_cons]
  simp only [Nat.zero_mul, List.drop_zero, List.take_append_of_le_length (hw.symm ▸ hm)]
  suffices ∀ (k : ℕ) (l : List ℕ),
      (l.zipIdx (k + 1)).flatMap (fun p => ((w ++ v).drop (p.2 * L)).take p.1) =
        (l.zipIdx k).flatMap (fun p => (v.drop (p.2 * L)).take p.1) from
    congrArg (w.take m ++ ·) (this 0 ms)
  intro k l
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.zipIdx_cons, List.flatMap_cons, List.flatMap_cons, ih (k + 1),
      List.drop_append, hw, Nat.succ_mul, Nat.add_comm (k * L) L, Nat.add_sub_cancel_left,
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
    have hpad {w : List Bool} (hw : w.length = m) :
        (w ++ List.replicate (L - m) false).length = L ∧
        ∀ v, extractSlices L (m :: ms) ((w ++ List.replicate (L - m) false) ++ v) =
          w ++ extractSlices L ms v := by
      have hlen : (w ++ List.replicate (L - m) false).length = L := by
        rw [List.length_append, List.length_replicate, hw]; omega
      refine ⟨hlen, fun v => ?_⟩
      rw [extractSlices_cons_of_le hm ms _ v hlen, List.take_append_of_le_length (by omega),
        ← hw, List.take_length]
    cases q
    · simp only [List.length_cons, List.replicate_succ, alternation_false_cons]
      refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
      · obtain ⟨hlen, hcongr⟩ := hpad hw
        exact (ih hms true (fun u => P (w ++ u))).mp
          ((alternation_congr fun v => by rw [hcongr v]).mp (h _ hlen))
      · exact (alternation_congr fun v => by rw [extractSlices_cons_of_le hm ms w v hw]).mpr
          ((ih hms true (fun u => P (w.take m ++ u))).mpr
            (h (w.take m) (by rw [List.length_take, hw, Nat.min_eq_left hm])))
    · simp only [List.length_cons, List.replicate_succ, alternation_true_cons]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, h⟩
        refine ⟨w.take m, by rw [List.length_take, hw, Nat.min_eq_left hm], ?_⟩
        exact (ih hms false (fun u => P (w.take m ++ u))).mp
          ((alternation_congr fun v => by rw [extractSlices_cons_of_le hm ms w v hw]).mp h)
      · rintro ⟨w, hw, h⟩
        obtain ⟨hlen, hcongr⟩ := hpad hw
        exact ⟨_, hlen, (alternation_congr fun v => by rw [hcongr v]).mpr
          ((ih hms false (fun u => P (w ++ u))).mpr h)⟩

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
  have hnot_false : ∀ (q : Bool) (ns' : List ℕ), ¬ Alternation q ns' (fun _ => False) := by
    intro q ns'
    induction ns' generalizing q with
    | nil => simp
    | cons m ms ih =>
      cases q
      · exact fun h => ih true (h (List.replicate m false) List.length_replicate)
      · exact fun ⟨_, _, h⟩ => ih false h
  rw [encBits_apply, List.map_replicate, Polynomial.eval_X]
  unfold altCircuitSATBits altCircuitVerifier
  cases hdec : pdecAltCV.decode word with
  | none =>
    simp only [Set.mem_ofPred_eq, hdec, Option.elim_none]
    exact ⟨fun ⟨ns, N, code, u, henc, _⟩ =>
        ((pdecAltCV.decode_eq_none_iff word).mp hdec ⟨⟨ns, ⟨N, code.1, code.2⟩, u⟩, henc⟩).elim,
      fun h => (hnot_false true _ ((alternation_congr fun _ =>
        eq_iff_iff.mp Bool.false_eq_true).mp h)).elim⟩
  | some r =>
    obtain ⟨ns, ⟨N, gs, outs⟩, u⟩ := r
    have henc : encAltCV ⟨ns, ⟨N, gs, outs⟩, u⟩ = word :=
      (pdecAltCV.decode_eq_some_iff word _).mp hdec
    have hconst_and (b : Bool) (P : List Bool → Prop) :
        Alternation true (List.replicate k word.length) (fun W => b = true ∧ P W) ↔
          b = true ∧ Alternation true (List.replicate k word.length) P := by
      cases b <;> simp [hnot_false]
    simp only [Set.mem_ofPred_eq, hdec, Option.elim_some]
    rw [(alternation_congr fun _ => eq_iff_iff.mp (Bool.and_eq_true _ _)).trans (hconst_and _ _)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, isValidCodeBool_eq_true_iff]
    constructor
    · rintro ⟨ns', N', ⟨gs', outs'⟩, u', henc', hlen, hsum, hvalid, halt⟩
      have hEq : (⟨ns', ⟨N', gs', outs'⟩, u'⟩ : AltCVRaw) = ⟨ns, ⟨N, gs, outs⟩, u⟩ :=
        encAltCV.injective (henc'.trans henc.symm)
      cases hEq
      refine ⟨⟨⟨hlen, hsum⟩, hvalid⟩, hlen ▸ (alternation_extractSlices
        (fun m hm => henc ▸ length_mem_le_encAltCV (code := (gs, outs)) hm) true
        (fun w => evalOutput (u ++ w) gs (outs.headD 0) = true)).mpr halt⟩
    · rintro ⟨⟨⟨hlen, hsum⟩, hvalid⟩, halt⟩
      exact ⟨ns, N, (gs, outs), u, henc, hlen, hsum, hvalid,
        (alternation_extractSlices
          (fun m hm => henc ▸ length_mem_le_encAltCV (code := (gs, outs)) hm) true
          (fun w => evalOutput (u ++ w) gs (outs.headD 0) = true)).mp (hlen ▸ halt)⟩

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

private theorem computableInLogSpace_sum_poly {α : Type} {enc : α ↪ List Bool}
    (ps : List (Polynomial ℕ)) :
    ComputableInLogSpace (fun a : α => (ps.map fun p => p.eval (enc a).length).sum) enc
      encUnary := by
  have hlenEnc : ComputableInLogSpace (fun a : α => (enc a).length) enc encUnary :=
    ComputableInLogSpace.bitsLength.comp (ComputableInLogSpace.of_eq fun _ => rfl)
  induction ps with
  | nil => exact ComputableInLogSpace.const 0
  | cons p ps ih =>
    refine (ComputableInLogSpace.unaryAdd
      ((computableInLogSpace_polynomial_eval p).comp hlenEnc) ih).congr_fun fun a => ?_
    simp only [Function.comp_apply, List.map_cons, List.sum_cons]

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
  have hredLog : ComputableInLogSpace red enc encBits := by
    have hcirc : ComputableInLogSpace circOf enc (encCircuit 1) :=
      (computableInLogSpace_tableauCircuit tm C d).comp
        (ComputableInLogSpace.unaryAdd (ComputableInLogSpace.bitsLength.comp hframe)
          (computableInLogSpace_sum_poly ps))
    refine (ComputableInLogSpace.pair (computableInLogSpace_map_poly ps)
      (ComputableInLogSpace.pair hcirc hframe)).congr fun a => ?_
    simp only [red, nsOf, encAltCV_apply, encAltCVFields, encRawCircuit_apply, encRawCircuitFields,
      encCircuit_apply, encCode, encProd_apply, circOf, encBits_apply]
  have hlen_alt : ∀ (q : Bool) (ms : List ℕ) (P Q : List Bool → Prop),
      (∀ w, w.length = ms.sum → (P w ↔ Q w)) → (Alternation q ms P ↔ Alternation q ms Q) := by
    intro q ms P Q hPQ
    induction ms generalizing q P Q with
    | nil => simpa only [alternation_nil, List.sum_nil] using hPQ [] rfl
    | cons m ms ih =>
      cases q
      · exact forall₂_congr fun w hw => ih true _ _ fun v hv =>
          hPQ (w ++ v) (by rw [List.length_append, hw, hv, List.sum_cons])
      · exact exists_congr fun w => and_congr_right fun hw => ih false _ _ fun v hv =>
          hPQ (w ++ v) (by rw [List.length_append, hw, hv, List.sum_cons])
  have hev_iff (a : α) (w : List Bool) (hw : w.length = (nsOf a).sum) :
      V (a, w) = true ↔
        evalOutput (delimit (enc a) ++ w) (circOf a).2.code.1
          ((circOf a).2.code.2.headD 0) = true := by
    have hN_eq : (encProd enc encBits (a, w)).length = NOf a := by
      simp only [NOf, encProd_apply, encBits_apply, List.length_append, hw]
    have hev := CircuitValue.eval_tableau_of_computesFun tm C d htm htle (a, w)
    have hofFn : List.ofFn (fun i : Fin (encProd enc encBits (a, w)).length =>
        (encProd enc encBits (a, w))[i]) = delimit (enc a) ++ w :=
      List.ext_getElem (by simp) (by simp [encProd_apply, encBits_apply])
    rw [Circuit.eval_eq_evalOutput, hofFn, hN_eq] at hev
    rw [← hev]
    simp [circOf, Circuit.code]
  refine ⟨red, hredLog, fun a => ?_⟩
  rw [hVer a]
  constructor
  · exact fun halt => ⟨nsOf a, NOf a, (circOf a).2.code, delimit (enc a), rfl,
      by simp [nsOf, hpsLen], rfl, by rw [Circuit.ofCode_code]; rfl,
      (hlen_alt true (nsOf a) _ _ (hev_iff a)).mp halt⟩
  · rintro ⟨ns', N', ⟨gs', outs'⟩, u', henc', -, -, -, halt⟩
    cases encAltCV.injective henc'
    exact (hlen_alt true (nsOf a) _ _ (hev_iff a)).mpr halt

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

/-- State of the polynomial-space query machine emitting `frame x ++ 1^{2 ^ (|x| ^ d)}` across
three phases (`0`: emit `frame x`; `1`: compute `2 ^ (|x| ^ d)`; `2`: emit `1^{2 ^ (|x| ^ d)}`). -/
private structure PadState where
  phase : ℕ
  cnt : ℕ
  acc : ℕ

private enc_structure encPadState : PadState where
  phase : encNat,
  cnt : encNat,
  acc : encNat

private def padQueryMachine (d : ℕ) : QueryMachine PadState where
  init := ⟨0, 0, 0⟩
  query s := s.cnt
  next p :=
    let s := p.1
    if s.phase = 0 then
      match p.2 with
      | some _ => ⟨0, s.cnt + 1, 0⟩
      | none => ⟨1, s.cnt ^ d, 1⟩
    else if s.phase = 1 then
      if s.cnt = 0 then ⟨2, 0, s.acc⟩
      else ⟨1, s.cnt - 1, 2 * s.acc⟩
    else if s.acc = 0 then s
    else ⟨2, 0, s.acc - 1⟩
  emit p :=
    let s := p.1
    if s.phase = 0 then
      match p.2 with
      | some b => [true, b]
      | none => [false]
    else if s.phase = 1 then []
    else if s.acc = 0 then []
    else [true]
  halted s := decide (s.phase = 2) && decide (s.acc = 0)
  finish _ := []

private theorem padQueryMachine_run_phase0 (d : ℕ) (x : List Bool) (j : ℕ) (hj : j ≤ x.length) :
    (padQueryMachine d).run x j = ⟨0, j, 0⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [QueryMachine.run_succ, ih (by omega), QueryMachine.step]
    have hlt : j < x.length := by omega
    simp [padQueryMachine, QueryMachine.read, List.getElem?_eq_getElem hlt]

private theorem padQueryMachine_run_phase1 (d : ℕ) (x : List Bool) (j : ℕ)
    (hj : j ≤ x.length ^ d) :
    (padQueryMachine d).run x (x.length + 1 + j) = ⟨1, x.length ^ d - j, 2 ^ j⟩ := by
  induction j with
  | zero =>
    rw [Nat.add_zero, QueryMachine.run_succ, padQueryMachine_run_phase0 d x x.length le_rfl,
      QueryMachine.step]
    simp [padQueryMachine, QueryMachine.read]
  | succ j ih =>
    rw [← Nat.add_assoc, QueryMachine.run_succ, ih (by omega), QueryMachine.step]
    have hne : x.length ^ d - j ≠ 0 := by omega
    simp [padQueryMachine, hne, show x.length ^ d - j - 1 = x.length ^ d - (j + 1) by omega,
      pow_succ']

private theorem padQueryMachine_run_phase2 (d : ℕ) (x : List Bool) (j : ℕ)
    (hj : j ≤ 2 ^ (x.length ^ d)) :
    (padQueryMachine d).run x (x.length + 1 + x.length ^ d + 1 + j) =
      ⟨2, 0, 2 ^ (x.length ^ d) - j⟩ := by
  induction j with
  | zero =>
    rw [Nat.add_zero, QueryMachine.run_succ,
      padQueryMachine_run_phase1 d x (x.length ^ d) le_rfl, QueryMachine.step]
    simp [padQueryMachine]
  | succ j ih =>
    rw [← Nat.add_assoc, QueryMachine.run_succ, ih (by omega), QueryMachine.step]
    have hne : 2 ^ (x.length ^ d) - j ≠ 0 := by omega
    simp [padQueryMachine, hne,
      show 2 ^ (x.length ^ d) - j - 1 = 2 ^ (x.length ^ d) - (j + 1) by omega]

private theorem padQueryMachine_output (d : ℕ) (x : List Bool)
    (hpre : ∀ i < x.length + 1 + x.length ^ d + 1 + 2 ^ (x.length ^ d),
      (padQueryMachine d).halted ((padQueryMachine d).run x i) = false) :
    delimit x ++ List.replicate (2 ^ (x.length ^ d)) true =
      (padQueryMachine d).output x (x.length + 1 + x.length ^ d + 1 + 2 ^ (x.length ^ d)) := by
  let M := padQueryMachine d
  rw [M.output_eq_of_not_halted x hpre, show M.finish _ = [] from rfl, List.append_nil,
    show x.length + 1 + x.length ^ d + 1 + 2 ^ (x.length ^ d) =
      (x.length + 1) + (x.length ^ d + 1) + 2 ^ (x.length ^ d) by omega,
    List.range_add, List.map_append, List.flatten_append,
    List.range_add, List.map_append, List.flatten_append]
  simp only [List.map_map, Function.comp_def, M]
  have hpart0 :
      ((List.range (x.length + 1)).map fun i =>
        (padQueryMachine d).emit ((padQueryMachine d).run x i,
          (padQueryMachine d).read x ((padQueryMachine d).run x i))).flatten = delimit x := by
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, padQueryMachine_run_phase0 d x x.length le_rfl,
      show (padQueryMachine d).emit (⟨0, x.length, 0⟩,
        (padQueryMachine d).read x ⟨0, x.length, 0⟩) = [false] by
        simp [padQueryMachine, QueryMachine.read], delimit_eq_doubled]
    have hdoub : ((List.range x.length).map fun i =>
        (padQueryMachine d).emit ((padQueryMachine d).run x i,
          (padQueryMachine d).read x ((padQueryMachine d).run x i))) =
        x.map fun b => [true, b] := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hi' : i < x.length := by simpa using hi
      rw [List.getElem_map, List.getElem_range, List.getElem_map,
        padQueryMachine_run_phase0 d x i hi'.le]
      simp [padQueryMachine, QueryMachine.read, List.getElem?_eq_getElem hi']
    rw [hdoub, ← List.flatMap_def]
    rfl
  have hpart1 :
      ((List.range (x.length ^ d + 1)).map fun j =>
        (padQueryMachine d).emit ((padQueryMachine d).run x (x.length + 1 + j),
          (padQueryMachine d).read x ((padQueryMachine d).run x (x.length + 1 + j)))).flatten =
        [] := List.flatten_eq_nil_iff.mpr fun _ hl => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    rw [padQueryMachine_run_phase1 d x j (Nat.lt_succ_iff.mp (List.mem_range.mp hj))]
    rfl
  have hpart2 :
      ((List.range (2 ^ (x.length ^ d))).map fun j =>
        (padQueryMachine d).emit
          ((padQueryMachine d).run x (x.length + 1 + (x.length ^ d + 1) + j),
          (padQueryMachine d).read x
            ((padQueryMachine d).run x (x.length + 1 + (x.length ^ d + 1) + j)))).flatten =
        List.replicate (2 ^ (x.length ^ d)) true := by
    have hmap :
        ((List.range (2 ^ (x.length ^ d))).map fun j =>
          (padQueryMachine d).emit
            ((padQueryMachine d).run x (x.length + 1 + (x.length ^ d + 1) + j),
            (padQueryMachine d).read x
              ((padQueryMachine d).run x (x.length + 1 + (x.length ^ d + 1) + j)))) =
        List.replicate (2 ^ (x.length ^ d)) [true] := by
      refine List.ext_getElem (by simp) fun j hj _ => ?_
      have hj' : j < 2 ^ (x.length ^ d) := by simpa using hj
      rw [List.getElem_map, List.getElem_range, List.getElem_replicate,
        show x.length + 1 + (x.length ^ d + 1) + j = x.length + 1 + x.length ^ d + 1 + j by omega,
        padQueryMachine_run_phase2 d x j hj'.le]
      simp [padQueryMachine, show 2 ^ (x.length ^ d) - j ≠ 0 by omega]
    rw [hmap, List.flatten_replicate_singleton]
  rw [hpart0, hpart1, List.append_nil, hpart2]

private theorem exists_polySpace_expPad (d : ℕ) :
    ∃ t c, ComputableInTimeAndSpace
      (fun x : List Bool => delimit x ++ List.replicate (2 ^ (x.length ^ d)) true)
      encBits encBits t fun x => c * (x.length ^ d + Nat.log2 x.length + 1) := by
  let M := padQueryMachine d
  let T (x : List Bool) : ℕ := x.length + 1 + x.length ^ d + 1 + 2 ^ (x.length ^ d)
  have hhalt (x : List Bool) : M.halted (M.run x (T x)) = true := by
    rw [show M.run x (T x) = ⟨2, 0, 0⟩ by
      simpa only [T, Nat.sub_self] using padQueryMachine_run_phase2 d x (2 ^ (x.length ^ d)) le_rfl]
    rfl
  have hpre (x : List Bool) (i : ℕ) (hi : i < T x) : M.halted (M.run x i) = false := by
    dsimp only [T] at hi
    by_cases h0 : i ≤ x.length
    · rw [padQueryMachine_run_phase0 d x i h0]
      rfl
    · by_cases h1 : i ≤ x.length + 1 + x.length ^ d
      · rw [show i = x.length + 1 + (i - (x.length + 1)) by omega,
          padQueryMachine_run_phase1 d x _ (by omega)]
        rfl
      · rw [show i = x.length + 1 + x.length ^ d + 1 + (i - (x.length + 1 + x.length ^ d + 1)) by
            omega, padQueryMachine_run_phase2 d x _ (by omega)]
        simp only [M, padQueryMachine, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
  have hsize : ∃ c, ∀ (x : List Bool), ∀ i ≤ T x,
      (encPadState (M.run x i)).length ≤ c * (x.length ^ d + Nat.log2 x.length + 1) := by
    refine ⟨20, fun x i hi => ?_⟩
    dsimp only [T] at hi
    have h2 : (encNat 2).length = 2 := by decide
    have h1 : (encNat 1).length = 1 := by decide
    have h0' : (encNat 0).length = 0 := by decide
    by_cases h0 : i ≤ x.length
    · rw [padQueryMachine_run_phase0 d x i h0]
      have := length_encNat_le_log2 h0
      enc_len [encPadState_apply, encPadStateFields, h0']
    · by_cases h1' : i ≤ x.length + 1 + x.length ^ d
      · rw [show i = x.length + 1 + (i - (x.length + 1)) by omega,
          padQueryMachine_run_phase1 d x _ (by omega)]
        have hcnt := (length_encNat_mono (Nat.sub_le (x.length ^ d) (i - (x.length + 1)))).trans
          (length_encNat_le_self _)
        have hacc : (encNat (2 ^ (i - (x.length + 1)))).length ≤ x.length ^ d + 1 := by
          rw [length_encNat_two_pow]
          omega
        enc_len [encPadState_apply, encPadStateFields, h1]
      · rw [show i = x.length + 1 + x.length ^ d + 1 + (i - (x.length + 1 + x.length ^ d + 1)) by
            omega, padQueryMachine_run_phase2 d x _ (by omega)]
        have hacc : (encNat (2 ^ (x.length ^ d) -
            (i - (x.length + 1 + x.length ^ d + 1)))).length ≤ x.length ^ d + 1 :=
          (length_encNat_mono (Nat.sub_le _ _)).trans (by rw [length_encNat_two_pow])
        enc_len [encPadState_apply, encPadStateFields, h2, h0']
  exact M.computableInSpace (enc := encBits) (encOut := encBits) (encS := encPadState)
    (f := fun x : List Bool => delimit x ++ List.replicate (2 ^ (x.length ^ d)) true)
    (by space [M, padQueryMachine]) (by space [M, padQueryMachine])
    (by space [M, padQueryMachine]) (by space [M, padQueryMachine])
    (by space [M, padQueryMachine]) T hhalt (fun x => padQueryMachine_output d x (hpre x))
    (fun x => x.length ^ d + Nat.log2 x.length + 1) (fun x => by simp only [encBits_apply]; omega)
    hsize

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
  have hguardEq (m N : ℕ) :
      (decide (0 < N) && decide (m ^ d ≤ Nat.log 2 N)) = decide (2 ^ (m ^ d) ≤ N) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have : 1 ≤ 2 ^ (m ^ d) := Nat.one_le_two_pow
      omega
    · simp only [hN, true_and, Nat.le_log_iff_pow_le one_lt_two hN.ne']
  have hguard : ComputableInOWithOutput
      (fun y : List Bool => decide (2 ^ ((undelimit y).length ^ d) ≤ y.length))
      encBits encBool (fun y => y.length) (fun y => y.length) := by
    have hcomp := (hguardPoly.natPair_inO.comp
      ((ComputableInOWithOutput.lengthNat.comp ComputableInOWithOutput.undelimit).prod
        ComputableInOWithOutput.lengthNat)).of_enc_eq
      (encOut := encBool)
      (g := fun y : List Bool => decide (2 ^ ((undelimit y).length ^ d) ≤ y.length))
      fun y => congrArg encBool (hguardEq (undelimit y).length y.length).symm
    refine hcomp.mono 5 (fun y => ?_) (fun y => ?_)
    all_goals have := length_undelimit_le y; simp only [Function.comp_apply]; omega
  have hdec :=
    hguard.ite ((computableInO_indicator_of_mem_DTIME hA).comp ComputableInOWithOutput.undelimit)
    (ComputableInOWithOutput.const (encIn := encBits) (encMid := encBool) false)
  have hset : expPadded A d =
      {y | (if decide (2 ^ ((undelimit y).length ^ d) ≤ y.length)
        then indicator A (undelimit y) else false) = true} := by
    ext y
    by_cases hg : 2 ^ ((undelimit y).length ^ d) ≤ y.length <;> simp [hg, indicator]
  rw [hset]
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
  · have hpoly : PolynomiallyBounded fun n : ℕ =>
        c * (cf * (n ^ d + n + 1) +
          (c₁ * (n ^ d + n + 3) ^ K + c₂) + (n + 2) + (n ^ d + n + 3) + 1) := by fun_prop
    refine (PolyBounded.of_polynomiallyBounded (fun x : List Bool => (encBits x).length)
      hpoly).mono fun x => ?_
    set n := x.length
    set y := delimit x ++ List.replicate (2 ^ (n ^ d)) true
    have hylen : y.length = 2 * n + 1 + 2 ^ (n ^ d) := by
      simp only [y, n, List.length_append, length_delimit, List.length_replicate]
    have hy_lt : y.length + 1 < 2 ^ (n ^ d + n + 3) := by
      have h2n : 2 * n + 2 < 2 ^ (n + 2) := by
        have := Nat.lt_two_pow_self (n := n)
        rw [pow_succ', pow_succ']
        omega
      have h1 : 2 ^ (n + 2) ≤ 2 ^ (n ^ d + n + 2) := Nat.pow_le_pow_right two_pos (by omega)
      have h2 : 2 ^ (n ^ d) ≤ 2 ^ (n ^ d + n + 2) := Nat.pow_le_pow_right two_pos (by omega)
      rw [hylen, show n ^ d + n + 3 = (n ^ d + n + 2) + 1 by omega, pow_succ']
      omega
    have hy_enc : (encNat (y.length + 1)).length ≤ n ^ d + n + 3 :=
      length_encNat_le_of_lt_two_pow hy_lt
    have hy_log : Nat.log2 y.length ≤ n ^ d + n + 3 :=
      (Nat.le_succ _).trans ((log2_succ_le_length_encNat _).trans hy_enc)
    have hx_enc : (encNat (n + 1)).length ≤ n + 2 :=
      (length_encNat_le_self (n + 1)).trans (Nat.le_succ _)
    have hcf := Nat.mul_le_mul_left cf
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.log2_le_self n) (n ^ d)) 1)
    have hc1 := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hy_log K)
    simp only [encBits_apply]
    refine Nat.mul_le_mul_left c ?_
    dsimp only [y, n] at hy_enc hc1 hx_enc hcf ⊢
    omega
  · simpa only [Function.comp_apply, ← hgB] using
      (delimit_append_replicate_mem_expPadded_iff (d := d) le_rfl).symm

/-! ### `P ⊆ LogspaceUniformNCAll ↔ circuitValueBits ∈ LogspaceUniformNCAll` -/

/-- Wire-rewriting formula of `prefixWire` parameterized by the already-looked-up prefix bit `b` at
wire `i` (when `i < rLen`). -/
private def prefixWireBit (rLen n i : ℕ) (b : Bool) : ℕ :=
  if i < rLen then n + if b then 1 else 0
  else if i < rLen + n then i - rLen else n + 2 + (i - (rLen + n))

private theorem prefixWireBit_eq_prefixWire (r : List Bool) (n i : ℕ) :
    prefixWireBit r.length n i (r.getD i false) = prefixWire r n i := rfl

/-- Raw payload `(numInputs, prefixBits, gates)` of a gate-rewriting query-machine input. -/
private structure RewriteRaw where
  /-- Number of remaining circuit inputs `n` (encoded in unary). -/
  numInputs : ℕ
  /-- Hardwired prefix bits `r`. -/
  prefixBits : List Bool
  /-- Gate list `c.code.1` to rewrite. -/
  gates : List (Op × List ℕ)

/-- Bit-for-bit encoding of `RewriteRaw` matching `encProd encUnary (encProd encBits (encList
encGate))`: framed unary `numInputs`, framed `encBits` `prefixBits`, then `encList encGate`
`gates`. -/
private enc_structure encRewriteRaw : RewriteRaw logspace where
  numInputs : encUnary, prefixBits : encBits, gates : (encList encGate)

/-- Well-formed inputs `⟨n, r, c.code.1⟩` for the logspace gate-rewriting query machine. -/
private abbrev RewriteInput :=
  {p : RewriteRaw //
    ∃ (N : ℕ) (c : Circuit signature N 1),
      p.gates = c.code.1 ∧ N = p.prefixBits.length + p.numInputs}

private abbrev encRewriteInput : RewriteInput ↪ List Bool :=
  (Function.Embedding.subtype _).trans encRewriteRaw

/-- State of the streaming logspace query machine that rewrites every gate of `c.code.1` via
`prefixWire r n` and emits `doubled (frame (encGate g'))` for each rewritten gate `g'`. -/
private structure RewriteState where
  n : ℕ
  rLen : ℕ
  offN : ℕ
  pos : ℕ
  inData : Bool
  gateBuf : List Bool
  mode : ℕ
  opNat : ℕ
  w0 : ℕ
  w1 : ℕ

private enc_structure encRewriteState : RewriteState where
  n : encNat,
  rLen : encNat,
  offN : encNat,
  pos : encNat,
  inData : encBool,
  gateBuf : encBits,
  mode : encNat,
  opNat : encNat,
  w0 : encNat,
  w1 : encNat

/-- Reconstruct a De Morgan gate's wire list from `opNat` and the two wire slots. -/
private def mkRewrittenGate (opNat w0 w1 : ℕ) : Op × List ℕ :=
  if opNat = 0 then (.const false, [])
  else if opNat = 1 then (.const true, [])
  else if opNat = 2 then (.not, [w0])
  else if opNat = 3 then (.and, [w0, w1])
  else (.or, [w0, w1])

private def rewriteQueryMachine : QueryMachine RewriteState where
  init := ⟨0, 0, 0, 0, false, [], 3, 0, 0, 0⟩
  query s :=
    if s.mode = 0 then s.pos
    else if s.mode = 1 then s.offN + 2 * s.w0 + 1
    else s.offN + 2 * s.w1 + 1
  next p :=
    let s := p.1
    if s.mode = 0 then
      match p.2 with
      | none => { s with mode := 3 }
      | some b =>
        if s.inData then
          { s with pos := s.pos + 1, inData := false, gateBuf := s.gateBuf ++ [b] }
        else if b then
          { s with pos := s.pos + 1, inData := true }
        else
          let opNat := (undelimit s.gateBuf).length
          let rest := dropDelimited s.gateBuf
          let w0 := ofBits (undelimit rest)
          let w1 := ofBits (undelimit (dropDelimited rest))
          { s with pos := s.pos + 1, gateBuf := [], mode := 1, opNat := opNat, w0 := w0, w1 := w1 }
    else if s.mode = 1 then
      let w0' := prefixWireBit s.rLen s.n s.w0 (p.2.getD false)
      { s with mode := 2, w0 := w0' }
    else if s.mode = 2 then
      { s with mode := 0 }
    else s
  emit p :=
    let s := p.1
    if s.mode = 2 then
      let w1' := prefixWireBit s.rLen s.n s.w1 (p.2.getD false)
      doubled (delimit (encGate (mkRewrittenGate s.opNat s.w0 w1')))
    else []
  halted s := decide (s.mode = 3)
  finish _ := []

@[local fun_prop]
private theorem prefixWireBit_inSpace {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {rLen n i : α → ℕ} {b : α → Bool}
    (hr : ComputableInSpaceWithOutput rLen encIn encNat Bs)
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hi : ComputableInSpaceWithOutput i encIn encNat Bs)
    (hb : ComputableInSpaceWithOutput b encIn encBool Bs) :
    ComputableInSpaceWithOutput
      (fun x => prefixWireBit (rLen x) (n x) (i x) (b x)) encIn encNat Bs := by
  space [prefixWireBit]

private theorem encRewriteInput_eq (p : RewriteInput) :
    encRewriteInput p = delimit (encUnary p.val.numInputs) ++ delimit p.val.prefixBits ++
      encList encGate p.val.gates := by
  simp only [encRewriteInput, Function.Embedding.trans_apply, Function.Embedding.subtype_apply,
    encRewriteRaw_apply, encRewriteRawFields, encProd_apply, encBits_apply, List.append_assoc]

private theorem length_encRewriteInput (p : RewriteInput) :
    (encRewriteInput p).length =
      2 * p.val.numInputs + 1 +
        (2 * p.val.prefixBits.length + 1 + (encList encGate p.val.gates).length) := by
  rw [encRewriteInput_eq]
  enc_len

/-- Register invariant of `rewriteQueryMachine` on input `p` with buffer bound `bufB` and mode
bound `modeB`. -/
private structure RewriteState.Bounded (p : RewriteInput) (bufB modeB : ℕ)
    (s : RewriteState) : Prop where
  n_eq : s.n = p.val.numInputs
  rLen_eq : s.rLen = p.val.prefixBits.length
  offN_eq : s.offN = 2 * p.val.numInputs + 1
  pos_le : s.pos ≤ (encRewriteInput p).length
  gateBuf_le : s.gateBuf.length ≤ bufB
  mode_le : s.mode ≤ modeB
  opNat_le : s.opNat ≤ 4
  w0_le : s.w0 ≤ 4 * (encRewriteInput p).length + 4
  w1_le : s.w1 ≤ 4 * (encRewriteInput p).length + 4

private theorem decode_encGate_of_valid {r : List Bool} {n : ℕ} {g : Op × List ℕ}
    (hg : g.2.length = signature.Arity g.1) :
    (undelimit (encGate g)).length = g.1.toNat ∧
    mkRewrittenGate (undelimit (encGate g)).length
      (prefixWire r n (ofBits (undelimit (dropDelimited (encGate g)))))
      (prefixWire r n (ofBits (undelimit (dropDelimited (dropDelimited (encGate g)))))) =
    (g.1, g.2.map (prefixWire r n)) := by
  rcases g with ⟨op, ws⟩
  have hlen : (undelimit (encGate (op, ws))).length = op.toNat := by
    simp [encGate, encOp]
  refine ⟨hlen, ?_⟩
  rw [hlen, show dropDelimited (encGate (op, ws)) = encList encNat ws by
    simp only [encGate, encProd_apply, dropDelimited_delimit_append]]
  cases op with
  | const b =>
    obtain rfl : ws = [] := List.eq_nil_of_length_eq_zero hg
    cases b <;> simp [mkRewrittenGate, Op.toNat]
  | not =>
    rcases ws with _ | ⟨a, _ | _⟩
    · cases hg
    · simp [mkRewrittenGate, Op.toNat, encList_cons, encList_nil, undelimit_delimit, ofBits,
        encNat_apply, Nat.foldr_bit_bits]
    · cases hg
  | and | or =>
    rcases ws with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · cases hg
    · cases hg
    · simp [mkRewrittenGate, Op.toNat, encList_cons, encList_nil,
        undelimit_delimit_append, dropDelimited_delimit_append, undelimit_delimit, ofBits,
        encNat_apply, Nat.foldr_bit_bits]
    · cases hg

private theorem length_encGate_le_of_rewriteInput (p : RewriteInput) {g : Op × List ℕ}
    (hg : g ∈ p.val.gates) :
    (encGate g).length ≤ 19 + 4 * Nat.log2 (encRewriteInput p).length ∧
    g.2.length = signature.Arity g.1 ∧
    ∀ w ∈ g.2, w < 2 * (encRewriteInput p).length := by
  obtain ⟨N, c, hc, hN⟩ := p.property
  rw [hc] at hg
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (by rwa [Circuit.code, Program.code_eq_ofFn_lines] at hg)
  dsimp only
  set line := c.program.lines j
  have hop : (encOp line.op).length ≤ 4 := by
    cases line.op with | const b => cases b <;> decide | _ => decide
  have hlen_p := length_encRewriteInput p
  have hs_le : c.size ≤ (encRewriteInput p).length := by
    have h1 := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) c.code.1
    rw [Circuit.length_code_fst, ← hc] at h1
    omega
  have hwire (w : Wire N c.size) : w.toNat < 2 * (encRewriteInput p).length := by
    have := Wire.toNat_lt w
    omega
  have hargs : (encList encNat line.code.2).length ≤
      2 * (2 * (Nat.log2 (encRewriteInput p).length + 2) + 1) := by
    refine (length_encList_le encNat line.code.2
      (b := Nat.log2 (encRewriteInput p).length + 2) fun i hi => ?_).trans
      (Nat.mul_le_mul_right _ (by rw [Line.length_code_snd]; cases line.op <;> simp))
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hi
    have := length_encNat_le_log2 (hwire (line.wires k)).le
    have := Nat.log2_two_mul_le (encRewriteInput p).length
    omega
  have hlen : (encGate line.code).length =
      2 * (encOp line.op).length + 1 + (encList encNat line.code.2).length := by
    simp [encGate, Line.code_fst]
  refine ⟨by omega, Line.length_code_snd line, fun w hw => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
  exact hwire (line.wires k)

/-- Scanning the `2 * bits.length` framed-data positions of `delimit bits` in `rewriteQueryMachine`
buffers `bits.take j` after `2 * j` steps. -/
private theorem rewriteQueryMachine_scan_bits {w bits : List Bool} {n rLen offN pos0 opN w0 w1 : ℕ}
    (hread : ∀ k < 2 * bits.length + 1, w[pos0 + k]? = (delimit bits)[k]?) :
    let s0 : RewriteState := ⟨n, rLen, offN, pos0, false, [], 0, opN, w0, w1⟩
    ∀ j ≤ bits.length,
      rewriteQueryMachine.runFrom w s0 (2 * j) =
        ⟨n, rLen, offN, pos0 + 2 * j, false, bits.take j, 0, opN, w0, w1⟩ ∧
      (∀ _ : j < bits.length,
        rewriteQueryMachine.runFrom w s0 (2 * j + 1) =
          ⟨n, rLen, offN, pos0 + 2 * j + 1, true, bits.take j, 0, opN, w0, w1⟩) := by
  intro s0 j hj
  induction j with
  | zero =>
    refine ⟨rfl, fun h0 => ?_⟩
    rw [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, QueryMachine.step]
    have hr0 : w[pos0]? = some true := by
      simpa only [Nat.add_zero] using (hread 0 (by omega)).trans (getElem?_delimit_two_mul h0)
    simp [rewriteQueryMachine, QueryMachine.read, s0, hr0]
  | succ j ih =>
    obtain ⟨_, h2j1⟩ := ih (by omega)
    have hstep : rewriteQueryMachine.runFrom w s0 (2 * (j + 1)) =
        ⟨n, rLen, offN, pos0 + 2 * (j + 1), false, bits.take (j + 1), 0, opN, w0, w1⟩ := by
      conv_lhs => rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega]
      rw [QueryMachine.runFrom_succ, h2j1 (by omega), QueryMachine.step]
      have hjL : j < bits.length := by omega
      have hr1 : w[pos0 + 2 * j + 1]? = some bits[j] := by
        have h1 := (hread (2 * j + 1) (by omega)).trans (getElem?_delimit_two_mul_add_one hjL)
        rwa [← Nat.add_assoc, List.getElem?_eq_getElem hjL] at h1
      simp only [rewriteQueryMachine, QueryMachine.read, OfNat.zero_ne_ofNat, decide_false,
        Bool.false_eq_true, ↓reduceIte, hr1, (List.take_succ_eq_append_getElem hjL).symm]
      rw [show pos0 + 2 * j + 1 + 1 = pos0 + 2 * (j + 1) by omega]
    refine ⟨hstep, fun hj1 => ?_⟩
    rw [QueryMachine.runFrom_succ, hstep, QueryMachine.step]
    have hr2 : w[pos0 + 2 * (j + 1)]? = some true :=
      (hread (2 * (j + 1)) (by omega)).trans (getElem?_delimit_two_mul hj1)
    simp [rewriteQueryMachine, QueryMachine.read, hr2]

private theorem decoded_gate_wires_le {g : Op × List ℕ} {B : ℕ}
    (hg_wires : ∀ w ∈ g.2, w < B) :
    ofBits (undelimit (dropDelimited (encGate g))) ≤ B ∧
    ofBits (undelimit (dropDelimited (dropDelimited (encGate g)))) ≤ B := by
  have hdrop : dropDelimited (encGate g) = encList encNat g.2 := by
    simp only [encGate, encProd_apply, dropDelimited_delimit_append]
  have hdropf (v : List Bool) : dropDelimited (delimit v) = [] := by
    simpa only [List.append_nil] using dropDelimited_delimit_append v []
  rcases hlist : g.2 with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rw [hdrop, hlist]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have ha := (hg_wires a (hlist ▸ List.mem_cons_self ..)).le
    rw [hdrop, hlist]
    simp only [encList_cons, encList_nil, List.append_nil, undelimit_delimit, hdropf, ofBits,
      encNat_apply, Nat.foldr_bit_bits]
    exact ⟨ha, Nat.zero_le _⟩
  · have ha := (hg_wires a (hlist ▸ List.mem_cons_self ..)).le
    have hb := (hg_wires b (hlist ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))).le
    rw [hdrop, hlist]
    simp only [encList_cons, undelimit_delimit_append, dropDelimited_delimit_append, ofBits,
      encNat_apply, Nat.foldr_bit_bits]
    exact ⟨ha, hb⟩

private theorem rewriteInput_read_gate (p : RewriteInput) {pre suf : List (Op × List ℕ)}
    {g : Op × List ℕ} (hsplit : p.val.gates = pre ++ g :: suf) (k : ℕ)
    (hk : k < 2 * (encGate g).length + 1) :
    (encRewriteInput p)[(2 * p.val.numInputs + 1) + (2 * p.val.prefixBits.length + 1) +
      (encList encGate pre).length + k]? = (delimit (encGate g))[k]? := by
  have hlenN : (delimit (encUnary p.val.numInputs)).length = 2 * p.val.numInputs + 1 := by enc_len
  have hlenR : (delimit p.val.prefixBits).length = 2 * p.val.prefixBits.length + 1 :=
    length_delimit _
  rw [encRewriteInput_eq, hsplit, encList_append, encList_cons, List.append_assoc,
    List.getElem?_append_right (by omega),
    show (2 * p.val.numInputs + 1) + (2 * p.val.prefixBits.length + 1) +
      (encList encGate pre).length + k - (delimit (encUnary p.val.numInputs)).length =
      (2 * p.val.prefixBits.length + 1) + (encList encGate pre).length + k by omega,
    List.getElem?_append_right (by omega),
    show (2 * p.val.prefixBits.length + 1) + (encList encGate pre).length + k -
      (delimit p.val.prefixBits).length = (encList encGate pre).length + k by omega,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_delimit]; exact hk)]

private theorem rewriteInput_prefixWireBit (p : RewriteInput) (i : ℕ) :
    prefixWireBit p.val.prefixBits.length p.val.numInputs i
      (((encRewriteInput p)[(2 * p.val.numInputs + 1) + 2 * i + 1]?).getD false) =
      prefixWire p.val.prefixBits p.val.numInputs i := by
  unfold prefixWireBit prefixWire
  by_cases hi : i < p.val.prefixBits.length
  · have hlenN : (delimit (encUnary p.val.numInputs)).length = 2 * p.val.numInputs + 1 := by enc_len
    have hlenR : (delimit p.val.prefixBits).length = 2 * p.val.prefixBits.length + 1 :=
      length_delimit _
    have hbit : (((encRewriteInput p)[(2 * p.val.numInputs + 1) + 2 * i + 1]?).getD false) =
        p.val.prefixBits.getD i false := by
      rw [encRewriteInput_eq, List.append_assoc, List.getElem?_append_right (by omega),
        show (2 * p.val.numInputs + 1) + 2 * i + 1 - (delimit (encUnary p.val.numInputs)).length =
          2 * i + 1 by omega,
        List.getElem?_append_left (by omega), getElem?_delimit_two_mul_add_one hi,
        List.getElem?_eq_getElem hi, Option.getD_some, List.getD_eq_getElem _ _ hi]
    simp only [hi, ↓reduceIte, hbit]
  · simp only [hi, ↓reduceIte]

/-- Scanning `frame (encGate g)` in `rewriteQueryMachine` takes `2 * (encGate g).length + 3` steps,
emits `doubled (frame (encGate (g.1, g.2.map (prefixWire r n))))`, and preserves register bounds. -/
private theorem rewriteQueryMachine_scan_gate (p : RewriteInput) {pre suf : List (Op × List ℕ)}
    {g : Op × List ℕ} (hsplit : p.val.gates = pre ++ g :: suf) (opN w0Prev w1Prev : ℕ)
    (hopN : opN ≤ 4) (hw0Prev : w0Prev ≤ 4 * (encRewriteInput p).length + 4)
    (hw1Prev : w1Prev ≤ 4 * (encRewriteInput p).length + 4) :
    let w := encRewriteInput p
    let n := p.val.numInputs
    let r := p.val.prefixBits
    let offN := 2 * n + 1
    let pos0 := offN + (2 * r.length + 1) + (encList encGate pre).length
    let L := (encGate g).length
    let s0 : RewriteState := ⟨n, r.length, offN, pos0, false, [], 0, opN, w0Prev, w1Prev⟩
    let g' : Op × List ℕ := (g.1, g.2.map (prefixWire r n))
    (∀ t < 2 * L + 3, rewriteQueryMachine.halted (rewriteQueryMachine.runFrom w s0 t) = false) ∧
    rewriteQueryMachine.runFrom w s0 (2 * L + 3) =
      ⟨n, r.length, offN, pos0 + 2 * L + 1, false, [], 0, g.1.toNat,
        prefixWire r n (ofBits (undelimit (dropDelimited (encGate g)))),
        ofBits (undelimit (dropDelimited (dropDelimited (encGate g))))⟩ ∧
    ((List.range (2 * L + 3)).map fun t =>
      rewriteQueryMachine.emit
        (rewriteQueryMachine.runFrom w s0 t,
          rewriteQueryMachine.read w (rewriteQueryMachine.runFrom w s0 t))).flatten =
      doubled (delimit (encGate g')) ∧
    ∀ t ≤ 2 * L + 3, (rewriteQueryMachine.runFrom w s0 t).Bounded p L 2 := by
  intro w n r offN pos0 L s0 g'
  obtain ⟨_, hg_arity, hg_wires⟩ :=
    length_encGate_le_of_rewriteInput p (g := g) (by rw [hsplit]; simp)
  have hw_len : w.length = offN + (2 * r.length + 1) + (encList encGate pre).length +
      (2 * L + 1) + (encList encGate suf).length := by
    have := length_encRewriteInput p
    rw [hsplit] at this
    enc_len [w, n, r, offN, L, encList_append, encList_cons] at this ⊢
  have hpos_end : pos0 + 2 * L + 1 ≤ (encRewriteInput p).length := by
    dsimp only [w, pos0] at hw_len ⊢
    omega
  set w0Raw := ofBits (undelimit (dropDelimited (encGate g)))
  set w1Raw := ofBits (undelimit (dropDelimited (dropDelimited (encGate g))))
  obtain ⟨hw0_le, hw1_le⟩ :
      w0Raw ≤ 2 * (encRewriteInput p).length ∧ w1Raw ≤ 2 * (encRewriteInput p).length :=
    decoded_gate_wires_le hg_wires
  have hw0_bd : w0Raw ≤ 4 * (encRewriteInput p).length + 4 := by omega
  have hw1_bd : w1Raw ≤ 4 * (encRewriteInput p).length + 4 := by omega
  have hpw_le : prefixWire r n w0Raw ≤ 4 * (encRewriteInput p).length + 4 := by
    dsimp only [w, offN] at hw_len
    unfold prefixWire
    split_ifs <;> omega
  have hop_le : g.1.toNat ≤ 4 := by
    cases g.1 with | const b => cases b <;> decide | _ => decide
  have hread_gate := rewriteInput_read_gate p hsplit
  have hscan := rewriteQueryMachine_scan_bits (w := w) (bits := encGate g)
    (n := n) (rLen := r.length) (offN := offN) (pos0 := pos0) (opN := opN)
    (w0 := w0Prev) (w1 := w1Prev) hread_gate
  have hpw_read : ∀ i, prefixWireBit r.length n i ((w[offN + 2 * i + 1]?).getD false) =
      prefixWire r n i := rewriteInput_prefixWireBit p
  obtain ⟨hopEq, hmkEq⟩ := decode_encGate_of_valid (r := r) (n := n) hg_arity
  have h2L : rewriteQueryMachine.runFrom w s0 (2 * L) =
      ⟨n, r.length, offN, pos0 + 2 * L, false, encGate g, 0, opN, w0Prev, w1Prev⟩ :=
    List.take_length (l := encGate g) ▸ (hscan L le_rfl).1
  have h2L1 : rewriteQueryMachine.runFrom w s0 (2 * L + 1) =
      ⟨n, r.length, offN, pos0 + 2 * L + 1, false, [], 1, g.1.toNat, w0Raw, w1Raw⟩ := by
    rw [QueryMachine.runFrom_succ, h2L, QueryMachine.step]
    have hrend : w[pos0 + 2 * L]? = some false :=
      (hread_gate (2 * L) (Nat.lt_succ_self _)).trans (getElem?_delimit_two_mul_length (encGate g))
    simp only [rewriteQueryMachine, QueryMachine.read, OfNat.zero_ne_ofNat, decide_false,
      Bool.false_eq_true, ↓reduceIte, hrend, hopEq]
    rfl
  have h2L2 : rewriteQueryMachine.runFrom w s0 (2 * L + 2) =
      ⟨n, r.length, offN, pos0 + 2 * L + 1, false, [], 2, g.1.toNat,
        prefixWire r n w0Raw, w1Raw⟩ := by
    rw [QueryMachine.runFrom_succ, h2L1, QueryMachine.step]
    simp [rewriteQueryMachine, QueryMachine.read, hpw_read]
  have h2L3 : rewriteQueryMachine.runFrom w s0 (2 * L + 3) =
      ⟨n, r.length, offN, pos0 + 2 * L + 1, false, [], 0, g.1.toNat,
        prefixWire r n w0Raw, w1Raw⟩ := by
    rw [QueryMachine.runFrom_succ, h2L2, QueryMachine.step]
    simp [rewriteQueryMachine]
  have hmode_pre (t : ℕ) (ht : t < 2 * L + 2) :
      (rewriteQueryMachine.runFrom w s0 t).mode ≤ 1 := by
    by_cases hlt : t ≤ 2 * L
    · rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
      · exact (hscan j (by omega)).1 ▸ Nat.zero_le 1
      · exact (hscan j (by omega)).2 (by omega) ▸ Nat.zero_le 1
    · rw [show t = 2 * L + 1 by omega, h2L1]
  refine ⟨fun t ht => ?_, h2L3, ?_, fun t ht => ?_⟩
  · by_cases hlt : t < 2 * L + 2
    · exact decide_eq_false (Nat.ne_of_lt (Nat.lt_of_le_of_lt (hmode_pre t hlt) (by decide)))
    · rw [show t = 2 * L + 2 by omega, h2L2]
      rfl
  · rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
      List.flatten_singleton, h2L2,
      List.flatten_eq_nil_iff.mpr fun _ hl => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
        exact ite_eq_right (Nat.ne_of_lt (Nat.lt_of_le_of_lt (hmode_pre t (List.mem_range.mp ht))
          (by decide))),
      List.nil_append]
    simp only [rewriteQueryMachine, QueryMachine.read, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      ↓reduceIte, hpw_read, ← hopEq, w0Raw, w1Raw, hmkEq]
    rfl
  · by_cases hlt : t ≤ 2 * L
    · rcases Nat.even_or_odd' t with ⟨j, rfl | rfl⟩
      · rw [(hscan j (by omega)).1]
        exact ⟨rfl, rfl, rfl, (by omega : pos0 + 2 * j ≤ pos0 + 2 * L + 1).trans hpos_end,
          List.length_take_le' _ _, Nat.zero_le 2, hopN, hw0Prev, hw1Prev⟩
      · rw [(hscan j (by omega)).2 (by omega)]
        exact ⟨rfl, rfl, rfl, (by omega : pos0 + 2 * j + 1 ≤ pos0 + 2 * L + 1).trans hpos_end,
          List.length_take_le' _ _, Nat.zero_le 2, hopN, hw0Prev, hw1Prev⟩
    · rcases (by omega : t = 2 * L + 1 ∨ t = 2 * L + 2 ∨ t = 2 * L + 3) with rfl | rfl | rfl
      · rw [h2L1]
        exact ⟨rfl, rfl, rfl, hpos_end, Nat.zero_le _, Nat.le_succ 1, hop_le, hw0_bd, hw1_bd⟩
      · rw [h2L2]
        exact ⟨rfl, rfl, rfl, hpos_end, Nat.zero_le _, le_rfl, hop_le, hpw_le, hw1_bd⟩
      · rw [h2L3]
        exact ⟨rfl, rfl, rfl, hpos_end, Nat.zero_le _, Nat.zero_le 2, hop_le, hpw_le, hw1_bd⟩

private def rewriteStart (p : RewriteInput) : RewriteState :=
  ⟨p.val.numInputs, p.val.prefixBits.length, 2 * p.val.numInputs + 1,
    2 * p.val.numInputs + 1 + (2 * p.val.prefixBits.length + 1), false, [], 0, 0, 0, 0⟩

private def rewriteGateSteps (gs : List (Op × List ℕ)) : ℕ :=
  (gs.map fun g => 2 * (encGate g).length + 3).sum

private theorem rewriteStart_inSpace :
    ComputableInSpaceWithOutput rewriteStart encRewriteInput encRewriteState
      (fun p => Nat.log2 (encRewriteInput p).length + 1) := by
  have _ :
    ComputableInSpaceWithOutput (fun p : RewriteInput => p.val.numInputs) encRewriteInput encNat
      (fun p => Nat.log2 (encRewriteInput p).length + 1) :=
    (ComputableInLogSpace.unaryToBinary_inSpace
      (encRewriteRaw_numInputs_logSpace.restrict _)).mono_le fun _ => Nat.le_succ _
  have _ :
    ComputableInSpaceWithOutput (fun p : RewriteInput => p.val.prefixBits.length) encRewriteInput
      encNat (fun p => Nat.log2 (encRewriteInput p).length + 1) :=
    (ComputableInLogSpace.unaryToBinary_inSpace
      (ComputableInLogSpace.bitsLength.comp
        (encRewriteRaw_prefixBits_logSpace.restrict _))).mono_le fun _ => Nat.le_succ _
  space [rewriteStart]

/-- Prefix invariant of `rewriteQueryMachine` across any gate-list prefix `pre` of
`p.val.gates`. -/
private theorem rewriteQueryMachine_prefix_spec (p : RewriteInput) (pre suf : List (Op × List ℕ))
    (hsplit : p.val.gates = pre ++ suf) :
    let w := encRewriteInput p
    let n := p.val.numInputs
    let r := p.val.prefixBits
    let offN := 2 * n + 1
    let posEnd := offN + (2 * r.length + 1) + (encList encGate pre).length
    (∀ t < rewriteGateSteps pre,
      rewriteQueryMachine.halted (rewriteQueryMachine.runFrom w (rewriteStart p) t) = false) ∧
    (∃ opN w0 w1,
      rewriteQueryMachine.runFrom w (rewriteStart p) (rewriteGateSteps pre) =
        ⟨n, r.length, offN, posEnd, false, [], 0, opN, w0, w1⟩ ∧
      opN ≤ 4 ∧ w0 ≤ 4 * w.length + 4 ∧ w1 ≤ 4 * w.length + 4) ∧
    ((List.range (rewriteGateSteps pre)).map fun t =>
      rewriteQueryMachine.emit
        (rewriteQueryMachine.runFrom w (rewriteStart p) t,
          rewriteQueryMachine.read w (rewriteQueryMachine.runFrom w (rewriteStart p) t))).flatten =
      (pre.map fun g => doubled (delimit (encGate (g.1, g.2.map (prefixWire r n))))).flatten ∧
    ∀ t ≤ rewriteGateSteps pre,
      (rewriteQueryMachine.runFrom w (rewriteStart p) t).Bounded p
        (19 + 4 * Nat.log2 w.length) 2 := by
  induction pre using List.reverseRecOn generalizing suf with
  | nil =>
    have hpos_le : (rewriteStart p).pos ≤ (encRewriteInput p).length := by
      have := length_encRewriteInput p
      dsimp only [rewriteStart]
      omega
    refine ⟨fun _ h => absurd h (Nat.not_lt_zero _),
      ⟨0, 0, 0, by simp [rewriteGateSteps, rewriteStart], by decide, Nat.zero_le _, Nat.zero_le _⟩,
      by simp [rewriteGateSteps], fun t ht => ?_⟩
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    exact ⟨rfl, rfl, rfl, hpos_le, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      Nat.zero_le _⟩
  | append_singleton pre g ih =>
    have hsplit' : p.val.gates = pre ++ (g :: suf) := by
      simpa only [List.append_assoc, List.singleton_append] using hsplit
    obtain ⟨hpre_nh, ⟨opN, w0, w1, hpre_st, hopN, hw0, hw1⟩, hpre_em, hpre_bd⟩ :=
      ih (g :: suf) hsplit'
    obtain ⟨hg_nh, hg_st, hg_em, hg_bd⟩ :=
      rewriteQueryMachine_scan_gate p hsplit' opN w0 w1 hopN hw0 hw1
    set L := (encGate g).length
    have hgs_eq : rewriteGateSteps (pre ++ [g]) = rewriteGateSteps pre + (2 * L + 3) := by
      simp only [rewriteGateSteps, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, L]
    have hpos_eq : (2 * p.val.numInputs + 1) + (2 * p.val.prefixBits.length + 1) +
        (encList encGate (pre ++ [g])).length =
        (2 * p.val.numInputs + 1) + (2 * p.val.prefixBits.length + 1) +
          (encList encGate pre).length + 2 * L + 1 := by
      enc_len [encList_append, encList_cons, encList_nil, L]
    have hL_bd : L ≤ 19 + 4 * Nat.log2 (encRewriteInput p).length :=
      (length_encGate_le_of_rewriteInput p (by rw [hsplit']; simp)).1
    refine ⟨fun t ht => ?_, ?_, ?_, fun t ht => ?_⟩
    · rw [hgs_eq] at ht
      by_cases hlt : t < rewriteGateSteps pre
      · exact hpre_nh t hlt
      · rw [show t = rewriteGateSteps pre + (t - rewriteGateSteps pre) by omega,
          QueryMachine.runFrom_add, hpre_st]
        exact hg_nh (t - rewriteGateSteps pre) (by omega)
    · rw [hgs_eq, QueryMachine.runFrom_add, hpre_st, hg_st]
      have hbd_end := hg_bd (2 * L + 3) le_rfl
      rw [hg_st] at hbd_end
      exact ⟨_, _, _, by rw [hpos_eq], hbd_end.opNat_le, hbd_end.w0_le, hbd_end.w1_le⟩
    · rw [hgs_eq, List.range_add, List.map_append, List.flatten_append, hpre_em,
        List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton, ← hg_em,
        List.map_map]
      exact congrArg (_ ++ ·) (congrArg List.flatten (List.map_congr_left fun t _ => by
        dsimp only [Function.comp_apply]
        rw [QueryMachine.runFrom_add, hpre_st]))
    · rw [hgs_eq] at ht
      by_cases hlt : t ≤ rewriteGateSteps pre
      · exact hpre_bd t hlt
      · rw [show t = rewriteGateSteps pre + (t - rewriteGateSteps pre) by omega,
          QueryMachine.runFrom_add, hpre_st]
        have hbd := hg_bd (t - rewriteGateSteps pre) (by omega)
        exact { hbd with gateBuf_le := hbd.gateBuf_le.trans hL_bd }

private theorem length_encRewriteState_le (p : RewriteInput) (s : RewriteState)
    (hs : s.Bounded p (19 + 4 * Nat.log2 (encRewriteInput p).length) 3) :
    (encRewriteState s).length ≤ 120 * (Nat.log2 (encRewriteInput p).length + 1) := by
  set w := encRewriteInput p
  have hplen : w.length = 2 * p.val.numInputs + 1 +
      (2 * p.val.prefixBits.length + 1 + (encList encGate p.val.gates).length) :=
    length_encRewriteInput p
  have h4w : (encNat (4 * w.length + 4)).length ≤ Nat.log2 w.length + 5 :=
    length_encNat_le_of_lt_two_pow <| by
      rw [show Nat.log2 w.length + 5 = (Nat.log2 w.length + 1) + 4 by omega, pow_add]
      have := Nat.lt_log2_self (n := w.length)
      omega
  have e1 := length_encNat_le_log2 (by omega : p.val.numInputs ≤ w.length)
  have e2 := length_encNat_le_log2 (by omega : p.val.prefixBits.length ≤ w.length)
  have e3 := length_encNat_le_log2 (by omega : 2 * p.val.numInputs + 1 ≤ w.length)
  have e4 : (encNat s.pos).length ≤ Nat.log2 w.length + 1 := length_encNat_le_log2 hs.pos_le
  have e5 := hs.gateBuf_le
  have e6 : (encNat s.mode).length ≤ 2 := (length_encNat_mono hs.mode_le).trans (by decide)
  have e7 : (encNat s.opNat).length ≤ 3 := (length_encNat_mono hs.opNat_le).trans (by decide)
  have e8 := (length_encNat_mono hs.w0_le).trans h4w
  have e9 := (length_encNat_mono hs.w1_le).trans h4w
  enc_len [encRewriteState_apply, encRewriteStateFields, hs.n_eq, hs.rLen_eq, hs.offN_eq]

/-- The gate-rewriting body `(⟨n, r, gates⟩ ↦ (gates.map ...).flatten)` is computable in
logarithmic space on `RewriteInput`. -/
private theorem computableInLogSpace_rewriteGatesBody :
    ComputableInLogSpace
      (fun p : RewriteInput =>
        (p.val.gates.map fun g =>
          doubled (delimit (encGate
            (g.1, g.2.map (prefixWire p.val.prefixBits p.val.numInputs))))).flatten)
      encRewriteInput encBits := by
  let time (p : RewriteInput) : ℕ := rewriteGateSteps p.val.gates + 1
  have hspec (p : RewriteInput) := rewriteQueryMachine_prefix_spec p p.val.gates [] (by simp)
  have hfinal (p : RewriteInput) :
      rewriteQueryMachine.halted
          (rewriteQueryMachine.runFrom (encRewriteInput p) (rewriteStart p) (time p)) = true ∧
      (rewriteQueryMachine.runFrom (encRewriteInput p) (rewriteStart p) (time p)).Bounded p
        (19 + 4 * Nat.log2 (encRewriteInput p).length) 3 := by
    obtain ⟨-, ⟨opN, w0, w1, hst, hopN, hw0, hw1⟩, -, -⟩ := hspec p
    have hpos_len : 2 * p.val.numInputs + 1 + (2 * p.val.prefixBits.length + 1) +
        (encList encGate p.val.gates).length = (encRewriteInput p).length :=
      (Nat.add_assoc ..).trans (length_encRewriteInput p).symm
    rw [show time p = rewriteGateSteps p.val.gates + 1 from rfl, QueryMachine.runFrom_succ, hst,
      QueryMachine.step]
    simp only [rewriteQueryMachine, QueryMachine.read, hpos_len, List.getElem?_eq_none le_rfl,
      OfNat.zero_ne_ofNat, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, ⟨rfl, rfl, rfl, le_rfl, Nat.zero_le _, le_rfl, hopN, hw0, hw1⟩⟩
  have hpre (p : RewriteInput) (t : ℕ) (ht : t < time p) :
      rewriteQueryMachine.halted
        (rewriteQueryMachine.runFrom (encRewriteInput p) (rewriteStart p) t) = false := by
    obtain ⟨hnh, ⟨_, _, _, hst, -⟩, -, -⟩ := hspec p
    by_cases hlt : t < rewriteGateSteps p.val.gates
    · exact hnh t hlt
    · rw [Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.le_of_not_lt hlt), hst]
      rfl
  have _ := ComputableInSpaceWithOutput.of_inO Internal.DecoderWords.undelimit_degree.inO_one
  have _ := ComputableInSpaceWithOutput.of_inO Internal.DecoderWords.dropDelimited_degree.inO_one
  have _ := (ComputableInSpaceWithOutput.budget_comp_linear doubled_inSpace
    (ComputableInSpaceWithOutput.delimit encGate)).budget_comp_linear
    (by space [mkRewrittenGate] : ComputableInSpaceWithOutput
      (fun p : RewriteState × Option Bool =>
        mkRewrittenGate p.1.opNat p.1.w0 (prefixWireBit p.1.rLen p.1.n p.1.w1 (p.2.getD false)))
      (QueryMachine.encStateRead encRewriteState) encGate
      (fun p => (QueryMachine.encStateRead encRewriteState p).length))
  exact rewriteQueryMachine.computableInSpaceFrom (enc := encRewriteInput) (encOut := encBits)
    (encS := encRewriteState) (f := fun p : RewriteInput =>
      (p.val.gates.map fun g =>
        doubled (delimit (encGate
          (g.1, g.2.map (prefixWire p.val.prefixBits p.val.numInputs))))).flatten)
    (by space [rewriteQueryMachine]) (by space [rewriteQueryMachine])
    (by space [rewriteQueryMachine]) (by space [rewriteQueryMachine])
    (by space [rewriteQueryMachine])
    time (fun p => Nat.log2 (encRewriteInput p).length + 1) rewriteStart_inSpace
    (fun p => (hfinal p).1)
    (fun p => by
      obtain ⟨-, ⟨_, _, _, hst, -⟩, hem, -⟩ := hspec p
      rw [QueryMachine.outputFrom, QueryMachine.output_eq_of_not_halted _ _ (hpre p)]
      change _ = ((List.range (rewriteGateSteps p.val.gates + 1)).map fun t =>
        rewriteQueryMachine.emit
          (rewriteQueryMachine.runFrom (encRewriteInput p) (rewriteStart p) t,
            rewriteQueryMachine.read (encRewriteInput p)
              (rewriteQueryMachine.runFrom (encRewriteInput p) (rewriteStart p) t))).flatten ++ []
      rw [List.append_nil, List.range_succ, List.map_append, List.flatten_append,
        List.map_singleton, List.flatten_singleton, hem, hst]
      simp [rewriteQueryMachine])
    (fun _ => le_rfl)
    ⟨120, fun p t ht => by
      by_cases hlt : t ≤ rewriteGateSteps p.val.gates
      · have hbd := (hspec p).2.2.2 t hlt
        exact length_encRewriteState_le p _ { hbd with mode_le := Nat.le_succ_of_le hbd.mode_le }
      · exact length_encRewriteState_le p _
          (Nat.le_antisymm ht (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)) ▸ (hfinal p).2)⟩

private def prefixHdrBits : List Bool :=
  doubled (delimit (encGate (Op.const false, []))) ++
  doubled (delimit (encGate (Op.const true, [])))

/-- Bit decomposition of `encCircuit 1 ⟨n, prefixCircuit r c⟩`. -/
private theorem encCircuit_prefixCircuit_eq (r : List Bool) (n : ℕ)
    (c : Circuit signature (r.length + n) 1) :
    encCircuit 1 ⟨n, prefixCircuit r c⟩ =
      ((delimit (encUnary n) ++ prefixHdrBits) ++
        (c.code.1.map fun g =>
          doubled (delimit (encGate (g.1, g.2.map (prefixWire r n))))).flatten) ++
      ([false] ++ delimit (encNat (prefixWire r n (c.code.2.headD 0)))) := by
  have houts_eq : c.code.2 = [c.code.2.headD 0] := by simp [Circuit.code]
  have hgs_eq :
      doubled (encList encGate (c.code.1.map fun g => (g.1, g.2.map (prefixWire r n)))) =
        (c.code.1.map fun g =>
          doubled (delimit (encGate (g.1, g.2.map (prefixWire r n))))).flatten := by
    simp only [encList, Function.Embedding.coeFn_mk, List.flatMap_def, doubled_flatten,
      List.map_map, Function.comp_def]
  have hframe_gates :
      delimit (encList encGate ([(Op.const false, []), (Op.const true, [])] ++
          c.code.1.map fun g => (g.1, g.2.map (prefixWire r n)))) =
        prefixHdrBits ++
        (c.code.1.map fun g =>
          doubled (delimit (encGate (g.1, g.2.map (prefixWire r n))))).flatten ++
        [false] := by
    rw [delimit_eq_doubled, List.cons_append, List.cons_append, List.nil_append, encList_cons,
      encList_cons, doubled_append, doubled_append, hgs_eq]
    simp only [prefixHdrBits, List.append_assoc]
  rw [encCircuit_apply, code_prefixCircuit, prefixCode, encCode, encProd_apply, encProd_apply]
  conv_lhs => rw [houts_eq]
  rw [hframe_gates]
  simp only [List.map_cons, List.map_nil, encList_cons, encList_nil, List.append_nil,
    List.append_assoc]

private theorem computableInLogSpace_prefixOutWire
    {r : ℕ → List Bool} (hr : ComputableInLogSpace r encUnary encBits)
    {U : ∀ N, Circuit signature N 1}
    (hUN : ComputableInLogSpace
      (fun n => (⟨(r n).length + n, U ((r n).length + n)⟩ : Σ N, Circuit signature N 1))
      encUnary (encCircuit 1))
    (houtW : ComputableInLogSpace (fun n => (U ((r n).length + n)).code.2.headD 0)
      encUnary encNat) :
    ComputableInLogSpace
      (fun n : ℕ => prefixWire (r n) n ((U ((r n).length + n)).code.2.headD 0))
      encUnary encNat := by
  have htuple : ComputableInLogSpace
      (fun n : ℕ => ((r n).length, n, (U ((r n).length + n)).code.2.headD 0,
        ((r n)[(U ((r n).length + n)).code.2.headD 0]?).getD false))
      encUnary (encProd encNat (encProd encNat (encProd encNat encBool))) := by
    have _ := ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.bitsLength.comp hr)
    have _ := ComputableInLogSpace.unaryToBinary (encIn := encUnary) ComputableInLogSpace.id
    have _ := computableInLogSpace_bitsGetElem?.comp' (ComputableInLogSpace.pair hr houtW)
    logspace
  obtain ⟨A, d, hlenUN⟩ := hUN.polyBounded_length.exists_le
  obtain ⟨Ar, dr, hlenR_p⟩ := hr.polyBounded_length.exists_le
  have hlen_log : ∃ C, ∀ n : ℕ,
      (encProd encNat (encProd encNat (encProd encNat encBool))
        ((r n).length, n, (U ((r n).length + n)).code.2.headD 0,
          ((r n)[(U ((r n).length + n)).code.2.headD 0]?).getD false)).length ≤
      C * (Nat.log2 (encUnary n).length + 1) := by
    set K₁ := Nat.size Ar + 2 * dr + 1
    set K₂ := Nat.size (2 * A) + 2 * d + 1
    refine ⟨2 * K₁ + 2 * K₂ + 8, fun n => ?_⟩
    have h1 : (encNat (r n).length).length ≤ K₁ * (Nat.log2 n + 1) :=
      length_encNat_le_of_le_mul_pow (by simpa [encUnary_apply, encBits_apply] using hlenR_p n)
    have h2 : (encNat n).length ≤ Nat.log2 n + 1 := length_encNat_le_log2 le_rfl
    have h3 : (encNat ((U ((r n).length + n)).code.2.headD 0)).length ≤ K₂ * (Nat.log2 n + 1) := by
      rw [show (U ((r n).length + n)).code.2.headD 0 =
        ((U ((r n).length + n)).outputs 0).toNat by simp [Circuit.code]]
      have hlt := Wire.toNat_lt ((U ((r n).length + n)).outputs 0)
      have hNle := Circuit.le_length_encCircuit (σ := signature) encOp
        (⟨(r n).length + n, U ((r n).length + n)⟩ : Σ N, Circuit signature N 1)
      have hSle := Circuit.size_le_length_encCircuit (σ := signature) encOp
        (⟨(r n).length + n, U ((r n).length + n)⟩ : Σ N, Circuit signature N 1)
      have hUle : (Circuit.encCircuit (σ := signature) encOp 1
          (⟨(r n).length + n, U ((r n).length + n)⟩ : Σ N, Circuit signature N 1)).length ≤
          A * (n + 1) ^ d := by
        simpa only [encUnary_apply, List.length_replicate] using hlenUN n
      exact length_encNat_le_of_le_mul_pow (by dsimp only at hNle hSle; rw [Nat.mul_assoc]; omega)
    simp only [length_encProd, encBool_apply, List.length_singleton, encUnary_apply,
      List.length_replicate, Nat.add_mul, Nat.mul_assoc]
    omega
  refine (comp_logSpace_of_length_log htuple hlen_log
    (by space : ComputableInSpaceWithOutput
      (fun q : ℕ × ℕ × ℕ × Bool => prefixWireBit q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encProd encNat (encProd encNat (encProd encNat encBool))) encNat
      (fun q => (encProd encNat (encProd encNat (encProd encNat encBool)) q).length))).congr_fun
    fun n => ?_
  dsimp only [Function.comp_apply]
  rw [← List.getD_eq_getElem?_getD, prefixWireBit_eq_prefixWire]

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
  have hUN : ComputableInLogSpace
      (fun n => (⟨(r n).length + n, U ((r n).length + n)⟩ : Σ N, Circuit signature N 1))
      encUnary (encCircuit 1) := by
    have _ := ComputableInLogSpace.bitsLength.comp hr
    logspace
  have hcode : ComputableInLogSpace (fun n => (U ((r n).length + n)).code) encUnary encCode :=
    (ComputableInLogSpace.of_dropDelimited
      (f := fun c : Σ N, Circuit signature N 1 => c.2.code)
      (encIn := encCircuit 1) (encOut := encCode) fun c => by
        simp only [encCircuit_apply, encProd_apply, dropDelimited_delimit_append]).comp hUN
  have houtW : ComputableInLogSpace (fun n => (U ((r n).length + n)).code.2.headD 0)
      encUnary encNat := by logspace
  have hrwIn : ComputableInLogSpace
      (fun n : ℕ =>
        (⟨⟨n, r n, (U ((r n).length + n)).code.1⟩,
          ⟨(r n).length + n, U ((r n).length + n), rfl, rfl⟩⟩ : RewriteInput))
      encUnary encRewriteInput :=
    (by logspace : ComputableInLogSpace
      (fun n => (n, r n, (U ((r n).length + n)).code.1))
      encUnary (encProd encUnary (encProd encBits (encList encGate)))).congr fun _ => rfl
  have _ := computableInLogSpace_rewriteGatesBody.comp hrwIn
  have _ := computableInLogSpace_prefixOutWire hr hUN houtW
  have hbits : ComputableInLogSpace
      (fun n =>
        ((delimit (encUnary n) ++ prefixHdrBits) ++
          ((U ((r n).length + n)).code.1.map fun g =>
            doubled (delimit (encGate (g.1, g.2.map (prefixWire (r n) n))))).flatten) ++
        ([false] ++
          delimit (encNat (prefixWire (r n) n ((U ((r n).length + n)).code.2.headD 0)))))
      encUnary encBits := by
    logspace
  exact hbits.congr fun n => by
    rw [encBits_apply]
    exact encCircuit_prefixCircuit_eq (r n) n (U ((r n).length + n))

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
  obtain ⟨Ap, dp, hprefLen⟩ := hpref.polyBounded_length.exists_le
  set K := Nat.size (Ap + 2) + 2 * (dp + 1) + 1
  have hlog_bound (n : ℕ) : Nat.log 2 ((pref n).length + n) + 1 ≤ K * (Nat.log 2 n + 1) := by
    have hp : (pref n).length ≤ Ap * (n + 1) ^ dp := by
      simpa only [encUnary_apply, List.length_replicate, encBits_apply] using hprefLen n
    have hsum : (pref n).length + n ≤ (Ap + 1) * (n + 1) ^ (dp + 1) := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add
        (hp.trans (Nat.mul_le_mul_left Ap (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ dp))))
        ((Nat.le_succ n).trans (Nat.le_self_pow (Nat.succ_ne_zero dp) (n + 1)))
    simpa only [Nat.log2_eq_log_two] using
      (log2_succ_le_length_encNat _).trans (length_encNat_succ_le_mul_log2 hsum)
  refine ⟨fun n => prefixCircuit (pref n) (U ((pref n).length + n)),
    computableInLogSpace_prefixCircuit_family hpref hUgen, c * K ^ k + 1, fun n => ⟨?_, ?_⟩⟩
  · intro x
    funext j
    fin_cases j
    let L_CV : Language Bool := circuitValueBits
    let L_A : Language Bool := A
    have hUs : (U ((pref n).length + n)).eval interpretation
        (Fin.append (fun i => (pref n)[i.val]) x) 0 =
        L_CV.slice ((pref n).length + n) (Fin.append (fun i => (pref n)[i.val]) x) :=
      congrFun ((hU ((pref n).length + n)).1 (Fin.append (fun i => (pref n)[i.val]) x)) 0
    change (prefixCircuit (pref n) (U ((pref n).length + n))).eval interpretation x 0 =
      L_A.slice n x
    rw [eval_prefixCircuit, hUs, Bool.eq_iff_iff,
      Language.slice_eq_true_iff, Language.slice_eq_true_iff]
    have hword :
        List.ofFn (Fin.append (fun i : Fin (pref n).length => (pref n)[i.val]) x) =
          encCircuitValue (CircuitValue.tableauInstance tm C d (List.ofFn x)) := by
      rw [List.ofFn_fin_append, List.ofFn_getElem, encCircuitValue_apply,
        CircuitValue.tableauInstance, encProd_apply, encBits_apply]
      dsimp only [pref]
      rw [encCircuit_apply,
        (List.ext_getElem List.length_ofFn fun _ _ _ => List.getElem_ofFn _ :
          List.ofFn (fun i : Fin (List.ofFn x).length => (List.ofFn x)[i]) = List.ofFn x),
        List.length_ofFn]
    change _ ∈ circuitValueBits ↔ _ ∈ A
    rw [hword, circuitValueBits, encCircuitValue.injective.mem_set_image,
      mem_CircuitValue, hAf (List.ofFn x)]
    simpa only [CircuitValue.tableauInstance, encBits_apply] using Iff.of_eq <|
      congrArg (· = true) (CircuitValue.eval_tableau_of_computesFun tm C d htm htle (List.ofFn x))
  · rw [Nat.add_mul, one_mul, Nat.mul_assoc]
    exact (depth_prefixCircuit_le (pref n) (U ((pref n).length + n))).trans
      (Nat.add_le_add ((hU ((pref n).length + n)).2.trans (Nat.mul_le_mul_left c
        ((Nat.pow_le_pow_left (hlog_bound n) k).trans_eq (mul_pow ..))))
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
