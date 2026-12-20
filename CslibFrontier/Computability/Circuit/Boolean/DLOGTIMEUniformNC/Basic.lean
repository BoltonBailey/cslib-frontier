/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformAC0
public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC0
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Circuit.Encoding.LogSpace
import CslibFrontier.Computability.Circuit.Topology
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.Space

/-!
# Ruzzo `U_E` `DLOGTIME`-uniform `NC`, `AC`, `AC[q]`, and `TC` hierarchies

This module generalizes `DLOGTIMEUniformAC0` (`UniformAC0.lean`) and `DLOGTIMEUniformTC0`
(`UniformTC0.lean`) to arbitrary polylogarithmic depth exponents `i : ℕ` via the parametric class
`DLOGTIMEUniformDCL` over the library's canonical binary direct connection encoding
`encTC0DCLQuery`, defines Ruzzo's extended-connection (`U_E`) `DLOGTIME`-uniform `NCⁱ` hierarchy
(`NCECLQuery`, `extendedConnectionLanguage`, `DLOGTIMEUniformNC`) over the De Morgan basis
(informal attribution after [Ruzzo1981], [BarringtonImmermanStraubing1990], and [Vollmer1999];
full texts not inspected locally and section/definition locators not verified), establishes the
uniform basis embeddings (`DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformTC i` and
`DLOGTIMEUniformACMod q i`), and proves that every `DLOGTIME`-uniform class embeds into the
corresponding `L`-uniform class (`DLOGTIMEUniformNC i ⊆ LogspaceUniformNC i`,
`DLOGTIMEUniformAC i ⊆ LogspaceUniformAC i`, `DLOGTIMEUniformACMod q i ⊆ LogspaceUniformACMod q i`,
`DLOGTIMEUniformTC i ⊆ LogspaceUniformTC i`) via
`Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`.

## Main definitions

* `Cslib.Circuits.Boolean.DLOGTIMEUniformDCL`: parametric `DLOGTIME`-uniform polylogarithmic-depth
  class over binary direct connection queries `encTC0DCLQuery`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC`, `DLOGTIMEUniformACMod`, `DLOGTIMEUniformTC`:
  `DLOGTIME`-uniform `ACⁱ`, `ACⁱ[q]`, and `TCⁱ`.
* `Cslib.Circuits.Boolean.childWire`, `Cslib.Circuits.Boolean.walkWire`: single-step and
  path-indexed ancestor navigation in a fan-in-2 De Morgan circuit.
* `Cslib.Circuits.Boolean.NCECLQuery`, `Cslib.Circuits.Boolean.encNCECLQuery`,
  `Cslib.Circuits.Boolean.extendedConnectionLanguage`: Ruzzo `U_E` binary extended-connection
  query structure and language.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC`: Ruzzo `U_E` `DLOGTIME`-uniform `NCⁱ`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformDCL.mono`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformDCL.subset_polylogDepth`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_mono`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_subset_NC`: depth monotonicity and non-uniform
  inclusions.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformAC_zero`, `DLOGTIMEUniformTC_zero`: exact coincidence
  with `DLOGTIMEUniformAC0` and `DLOGTIMEUniformTC0`.
* `Cslib.Circuits.Boolean.parity_mem_DLOGTIMEUniformACMod_two_zero`,
  `Cslib.Circuits.Boolean.headD_mem_DLOGTIMEUniformNC_zero`: concrete input-reading non-vacuity
  witnesses.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_subset_DLOGTIMEUniformAC`,
  `DLOGTIMEUniformAC_subset_DLOGTIMEUniformTC`,
  `DLOGTIMEUniformAC_subset_DLOGTIMEUniformACMod`: uniform basis embeddings.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformNC_subset_LogspaceUniformNC`,
  `DLOGTIMEUniformAC_subset_LogspaceUniformAC`,
  `DLOGTIMEUniformACMod_subset_LogspaceUniformACMod`,
  `DLOGTIMEUniformTC_subset_LogspaceUniformTC`: `DLOGTIME`-uniformity implies `L`-uniformity.

## References

* [W. L. Ruzzo, *On Uniform Circuit Complexity*, JCSS 22(3):365–383][Ruzzo1981]
  (not inspected locally; section/definition locators not verified)
* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
  (not inspected locally; section/definition locators not verified)
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
  (not inspected locally; section/definition locators not verified)
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Part 1: Parametric `DLOGTIME`-uniform `ACⁱ`, `ACⁱ[q]`, and `TCⁱ` -/

/-- Parametric **`DLOGTIME`-uniform polylogarithmic-depth circuit class** over a signature `σ`,
interpretation `I`, and binary direct-connection language `dcl`: polynomial gate count and fan-in,
depth `O((⌊log₂ n⌋ + 1) ^ i)`, and `dcl C ∈ DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformDCL {σ : Signature} (I : Interpretation σ Bool)
    (dcl : (∀ n, Circuit σ n 1) → Set TC0DCLQuery) (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit σ n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    dcl C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes I (single (L.slice n)) ∧
      (C n).depth ≤ d * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- `DLOGTIMEUniformDCL` is monotone in the depth exponent. -/
theorem DLOGTIMEUniformDCL.mono {σ : Signature} {I : Interpretation σ Bool}
    {dcl : (∀ n, Circuit σ n 1) → Set TC0DCLQuery} {i j : ℕ} (hij : i ≤ j) :
    DLOGTIMEUniformDCL I dcl i ⊆ DLOGTIMEUniformDCL I dcl j := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  exact ⟨C, d, s, hs, hDCL, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hij)),
    (hC n).2.2⟩⟩

/-- Forgetting `DLOGTIME` uniformity and fan-in yields `PolylogDepth`. -/
theorem DLOGTIMEUniformDCL.subset_polylogDepth {σ : Signature} {I : Interpretation σ Bool}
    {dcl : (∀ n, Circuit σ n 1) → Set TC0DCLQuery} (i : ℕ) :
    DLOGTIMEUniformDCL I dcl i ⊆ PolylogDepth I i := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact PolylogDepth.mem_iff.2 ⟨d, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

/-- **`DLOGTIME`-uniform `ACⁱ`** (after [BarringtonImmermanStraubing1990], [Vollmer1999];
locators not verified): polynomial-size/fan-in, `O((⌊log₂ n⌋ + 1) ^ i)`-depth single-output
`Unbounded.signature` circuit families whose binary direct connection language lies in
`Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformAC (i : ℕ) : Set (Language Bool) :=
  DLOGTIMEUniformDCL Unbounded.interpretation ac0DirectConnectionLanguage i

/-- **`DLOGTIME`-uniform `ACⁱ[q]`**: polynomial-size/fan-in, `O((⌊log₂ n⌋ + 1) ^ i)`-depth
single-output `Unbounded.extSignature` circuit families (interpreted with `modGate q`) whose binary
direct connection language lies in `Complexity.DTIME encTC0DCLQuery id`.
(Note: moduli `q = 0` and `q = 1` are degenerate under `modGate q`; the intended modular-counting
regime is `q ≥ 2`.) -/
@[expose] def DLOGTIMEUniformACMod (q i : ℕ) : Set (Language Bool) :=
  DLOGTIMEUniformDCL (Unbounded.extInterpretation (modGate q)) directConnectionLanguage i

/-- **`DLOGTIME`-uniform `TCⁱ`** (after [BarringtonImmermanStraubing1990], [Vollmer1999];
locators not verified): polynomial-size/fan-in, `O((⌊log₂ n⌋ + 1) ^ i)`-depth single-output
`Unbounded.extSignature` circuit families (interpreted with `majority`) whose binary direct
connection language lies in `Complexity.DTIME encTC0DCLQuery id`. -/
@[expose] def DLOGTIMEUniformTC (i : ℕ) : Set (Language Bool) :=
  DLOGTIMEUniformDCL (Unbounded.extInterpretation majority) directConnectionLanguage i

/-- `DLOGTIMEUniformAC 0` coincides with `DLOGTIMEUniformAC0`. -/
theorem DLOGTIMEUniformAC_zero : DLOGTIMEUniformAC 0 = DLOGTIMEUniformAC0 := by
  ext L
  simp [DLOGTIMEUniformAC, DLOGTIMEUniformDCL, DLOGTIMEUniformAC0]

/-- `DLOGTIMEUniformTC 0` coincides with `DLOGTIMEUniformTC0`. -/
theorem DLOGTIMEUniformTC_zero : DLOGTIMEUniformTC 0 = DLOGTIMEUniformTC0 := by
  ext L
  simp [DLOGTIMEUniformTC, DLOGTIMEUniformDCL, DLOGTIMEUniformTC0]

private theorem DLOGTIMEUniformAC_subset_ext (g : ∀ m, BooleanFunction m) (i : ℕ) :
    DLOGTIMEUniformAC i ⊆
      DLOGTIMEUniformDCL (Unbounded.extInterpretation g) directConnectionLanguage i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  exact ⟨fun n => (C n).mapOp Unbounded.toExt, d, s, hs,
    by rwa [directConnectionLanguage_mapOp_toExt], fun n => ⟨(hC n).1.mapOp,
      by simpa only [Circuit.depth_mapOp] using (hC n).2.1,
      by simpa only [Circuit.size_mapOp] using (hC n).2.2.1,
      by simpa only [Circuit.fanInAtMost_mapOp] using (hC n).2.2.2⟩⟩

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ TCⁱ`**. -/
theorem DLOGTIMEUniformAC_subset_DLOGTIMEUniformTC (i : ℕ) :
    DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformTC i :=
  DLOGTIMEUniformAC_subset_ext majority i

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ ACⁱ[q]`**. -/
theorem DLOGTIMEUniformAC_subset_DLOGTIMEUniformACMod (q i : ℕ) :
    DLOGTIMEUniformAC i ⊆ DLOGTIMEUniformACMod q i :=
  DLOGTIMEUniformAC_subset_ext (modGate q) i

/-- **Parity lies in `DLOGTIME`-uniform `AC⁰[2]`**: a single `MOD_2` gate of fan-in `n`, reusing
`directConnectionLanguage_oneGate_mem_DTIME` directly. -/
theorem parity_mem_DLOGTIMEUniformACMod_two_zero :
    Language.ofSlices parity ∈ DLOGTIMEUniformACMod 2 0 := by
  refine ⟨fun n => Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id, 1, (· + 1),
    by fun_prop, directConnectionLanguage_oneGate_mem_DTIME, fun n => ⟨fun x => funext fun _ => ?_,
      by simpa only [pow_zero, mul_one] using
        (Circuit.depth_oneGate (σ := Unbounded.extSignature) (.gate n) id).le,
      by simp, ⟨trivial, Nat.le_succ n⟩⟩⟩
  rw [Language.slice_ofSlices]
  exact congrFun (modGate_two_eq_parity n) x

/-! ### Part 2: Ruzzo `U_E` `DLOGTIME`-uniform `NCⁱ` -/

/-- One-step child navigation in a fan-in-2 De Morgan circuit: from gate wire `w = n + g`
(`g < C.size`), `dir = false` selects child `0` (for `.not`, `.and`, `.or`) and `dir = true`
selects child `1` (for `.and`, `.or`). Input wires, constants, and out-of-range wires yield `none`.
-/
@[expose] def childWire {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (dir : Bool) : Option ℕ :=
  if h : n ≤ w ∧ w - n < C.size then
    let line := C.program.lines ⟨w - n, h.2⟩
    if hj : dir.toNat < signature.Arity line.op then
      some (line.wires ⟨dir.toNat, hj⟩).toNat
    else none
  else none

/-- Every wire returned by `childWire C w dir` is strictly smaller than `w` (topological order)
and strictly smaller than `n + C.size`. -/
theorem childWire_lt {n : ℕ} (C : Circuit signature n 1) {w u : ℕ} {dir : Bool}
    (h : childWire C w dir = some u) : u < w ∧ u < n + C.size := by
  dsimp only [childWire] at h
  split_ifs at h with hw hj
  obtain rfl := Option.some.inj h
  have hord := C.isOrdered_topology ⟨w - n, hw.2⟩ ⟨dir.toNat, hj⟩
  simp only [Circuit.topology, Wire.toNat_gate] at hord
  exact ⟨by omega, Wire.toNat_lt _⟩

/-- Path-indexed ancestor navigation in a fan-in-2 De Morgan circuit: follows `path` from wire `w`
(`false` = child `0`, `true` = child `1`), returning `some w` on `[]` whenever `w < n + C.size`. -/
@[expose] def walkWire {n : ℕ} (C : Circuit signature n 1) : ℕ → List Bool → Option ℕ
  | w, [] => if w < n + C.size then some w else none
  | w, dir :: rest => (childWire C w dir).bind fun w' => walkWire C w' rest

/-- Walking an empty path from wire `w` returns `some w` iff `w < n + C.size`. -/
@[simp] theorem walkWire_nil {n : ℕ} (C : Circuit signature n 1) (w : ℕ) :
    walkWire C w [] = if w < n + C.size then some w else none := rfl

/-- Walking a nonempty path `dir :: rest` steps once with `childWire` and continues along `rest`. -/
@[simp] theorem walkWire_cons {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (dir : Bool)
    (rest : List Bool) :
    walkWire C w (dir :: rest) = (childWire C w dir).bind fun w' => walkWire C w' rest := rfl

/-- Every wire returned by `walkWire C w p` is strictly smaller than `n + C.size`. -/
theorem walkWire_lt {n : ℕ} (C : Circuit signature n 1) {w y : ℕ} {p : List Bool}
    (h : walkWire C w p = some y) : y < n + C.size := by
  induction p generalizing w with
  | nil => grind [walkWire_nil]
  | cons dir rest ih =>
    rcases Option.bind_eq_some_iff.mp h with ⟨_, -, h'⟩
    exact ih h'

/-- Walking a concatenated path `p₁ ++ p₂` is equivalent to walking `p₁` then `p₂`. -/
theorem walkWire_append {n : ℕ} (C : Circuit signature n 1) (w : ℕ) (p₁ p₂ : List Bool) :
    walkWire C w (p₁ ++ p₂) = (walkWire C w p₁).bind fun u => walkWire C u p₂ := by
  induction p₁ generalizing w with
  | nil =>
    by_cases hw : w < n + C.size
    · simp [hw]
    · cases p₂ with
      | nil => simp [hw]
      | cons dir rest =>
        simp [hw, childWire, show ¬ (n ≤ w ∧ w - n < C.size) by omega]
  | cons dir rest ih =>
    cases hc : childWire C w dir <;> simp [hc, ih]

private theorem walkWire_child_iff {n : ℕ} (C : Circuit signature n 1) (g j v : ℕ) :
    ((j = 0 ∧ walkWire C (n + g) [false] = some v) ∨
      (j = 1 ∧ walkWire C (n + g) [true] = some v)) ↔
      ∃ (hg : g < C.size) (hj : j < signature.Arity (C.program.lines ⟨g, hg⟩).op),
        ((C.program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat = v := by
  have hstep (dir : Bool) : walkWire C (n + g) [dir] = some v ↔
      ∃ (hg : g < C.size) (hj : dir.toNat < signature.Arity (C.program.lines ⟨g, hg⟩).op),
        ((C.program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat = v := by
    rw [walkWire_cons, childWire]
    suffices ∀ m, m = g →
        (((if h : n ≤ n + g ∧ m < C.size then
          if hj : dir.toNat < signature.Arity (C.program.lines ⟨m, h.2⟩).op then
            some ((C.program.lines ⟨m, h.2⟩).wires ⟨dir.toNat, hj⟩).toNat else none else none).bind
          fun w' => walkWire C w' []) = some v ↔
          ∃ (hg : g < C.size) (hj : dir.toNat < signature.Arity (C.program.lines ⟨g, hg⟩).op),
            ((C.program.lines ⟨g, hg⟩).wires ⟨dir.toNat, hj⟩).toNat = v) from
      this (n + g - n) (Nat.add_sub_cancel_left n g)
    rintro _ rfl
    simp only [Nat.le_add_right, true_and]
    split_ifs with h hj <;> simp [Wire.toNat_lt, *]
  rw [hstep false, hstep true]
  refine ⟨by rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h, fun ⟨hg, hj, hw⟩ => ?_⟩
  have := Boolean.arity_le_two (C.program.lines ⟨g, hg⟩).op
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact Or.inl ⟨rfl, hg, hj, hw⟩
  · exact Or.inr ⟨rfl, hg, hj, hw⟩

/-- A query to the Ruzzo `U_E` extended connection language (`ECL`) of a single-output fan-in-2
De Morgan circuit family (after [Ruzzo1981], [Vollmer1999]; locators not verified). All numeric
fields are encoded in **binary** (`encNat`), and `path` is a binary ancestor path of length
`O(log n)`:

* `tag = 0` (output wire): `gate = ((C inputLen).outputs 0).toNat`, `path = []`, `target = 0`.
* `tag = 1` (gate op): `gate < (C inputLen).size`, `path = []`, `target = Op.toNat op(gate)`.
* `tag = 2` (extended ancestor): `path.length ≤ pathBound inputLen` and
  `walkWire (C inputLen) gate path = some target`.
* `tag ≥ 3`: rejected. -/
structure NCECLQuery where
  /-- Query selector (`0` = output wire, `1` = gate op code, `2` = extended ancestor), in binary. -/
  tag : ℕ
  /-- Circuit input length `n`, in binary (`encNat`). -/
  inputLen : ℕ
  /-- Wire index (for `tag ∈ {0, 2}`) or gate index `g` (for `tag = 1`), in binary (`encNat`). -/
  gate : ℕ
  /-- Bounded ancestor path (`false` = child `0`, `true` = child `1`), in raw bits (`encBits`). -/
  path : List Bool
  /-- Target output/op/ancestor value `y`, in binary (`encNat`). -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `NCECLQuery`: every numeric field in binary (`encNat`) and `path` in raw
bits (`encBits`), framed by `enc_structure`. -/
enc_structure encNCECLQuery : NCECLQuery where
  tag : encNat,
  inputLen : encNat,
  gate : encNat,
  path : encBits,
  target : encNat

/-- **Ruzzo `U_E` extended connection language (`ECL`)** of a single-output De Morgan circuit family
with path-length horizon `pathBound : ℕ → ℕ` (after [Ruzzo1981], [Vollmer1999]; locators not
verified). -/
@[expose] def extendedConnectionLanguage (C : ∀ n, Circuit signature n 1) (pathBound : ℕ → ℕ) :
    Set NCECLQuery :=
  {q | match q.tag with
    | 0 => q.gate = ((C q.inputLen).outputs 0).toNat ∧ q.path = [] ∧ q.target = 0
    | 1 => ∃ hg : q.gate < (C q.inputLen).size,
        q.path = [] ∧
        (((C q.inputLen).program.lines ⟨q.gate, hg⟩).op).toNat = q.target
    | 2 => q.path.length ≤ pathBound q.inputLen ∧
        walkWire (C q.inputLen) q.gate q.path = some q.target
    | _ => False}

/-- **Ruzzo `U_E` `DLOGTIME`-uniform `NCⁱ`** (after [Ruzzo1981], [Vollmer1999]; locators not
verified): languages over `Bool` decided by a family of single-output fan-in-2 De Morgan circuits
of polynomial size `s n`, depth `O((⌊log₂ n⌋ + 1) ^ i)`, and extended connection language up to
path horizon `c_path * (⌊log₂ n⌋ + 1) ≥ Nat.size (s n) + 1` decidable in deterministic linear time
`DTIME encNCECLQuery id`. -/
@[expose] def DLOGTIMEUniformNC (i : ℕ) : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit signature n 1) (d c_path : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    (∀ n, Nat.size (s n) + 1 ≤ c_path * (Nat.log 2 n + 1)) ∧
    extendedConnectionLanguage C (fun n => c_path * (Nat.log 2 n + 1)) ∈
      Complexity.DTIME encNCECLQuery id ∧
    ∀ n, (C n).Computes interpretation (single (L.slice n)) ∧
      (C n).depth ≤ d * (Nat.log 2 n + 1) ^ i ∧ (C n).size ≤ s n}

/-- `DLOGTIMEUniformNC` is monotone in the depth exponent. -/
theorem DLOGTIMEUniformNC_mono {i j : ℕ} (hij : i ≤ j) :
    DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformNC j := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  exact ⟨C, d, cp, s, hs, hcp, hECL, fun n => ⟨(hC n).1,
    (hC n).2.1.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hij)), (hC n).2.2⟩⟩

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ NCⁱ`**. -/
theorem DLOGTIMEUniformNC_subset_NC (i : ℕ) : DLOGTIMEUniformNC i ⊆ NC i := by
  rintro L ⟨C, d, cp, s, hs, -, -, hC⟩
  exact PolylogDepth.mem_iff.2 ⟨d, s, hs, fun n => ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2⟩⟩

private def headDNC0Circuit : ∀ n, Circuit signature n 1
  | 0 => Circuit.oneGate (σ := signature) (.const false) Fin.elim0
  | m + 1 => Circuit.oneGate (σ := signature) .and (fun _ => ⟨0, Nat.zero_lt_succ m⟩)

private def headDNC0Dec (q : NCECLQuery) : Bool :=
  if decide (q.tag = 0) then
    decide (q.gate = q.inputLen) && decide (q.path.length = 0) && decide (q.target = 0)
  else if decide (q.tag = 1) then
    decide (q.gate = 0) && decide (q.path.length = 0) &&
      ((decide (q.inputLen = 0) && decide (q.target = 0)) ||
       (decide (0 < q.inputLen) && decide (q.target = 3)))
  else if decide (q.tag = 2) then
    (decide (q.path.length = 0) && decide (q.gate < q.inputLen + 1) &&
      decide (q.target = q.gate)) ||
    (decide (q.path.length = 1) && decide (0 < q.inputLen) &&
      decide (q.gate = q.inputLen) && decide (q.target = 0))
  else false

/-- **First-bit language lies in `DLOGTIME`-uniform `NC⁰`**: concrete input-reading non-vacuity
witness for `DLOGTIMEUniformNC 0`. At length `0` the single gate is `.const false`; at length
`m + 1` the single gate is `.and` on `(input 0, input 0)`, so the circuit reads input bit `0`
(`[] ∉ L`, `[false] ∉ L`, `[true] ∈ L`) and its Ruzzo `U_E` extended connection language is
decidable in strict linear time `DTIME encNCECLQuery id`. -/
theorem headD_mem_DLOGTIMEUniformNC_zero :
    ({w : List Bool | w.headD false = true} : Language Bool) ∈ DLOGTIMEUniformNC 0 := by
  have hlenP : ComputableInDegree (fun q : NCECLQuery => q.path.length) encNCECLQuery encNat 1 1 :=
    ((ComputableInOWithOutput.lengthNat.computableInDegree DegreeBounded.self DegreeBounded.self
      le_rfl).comp (by degree)).mono (by decide) (by decide)
  have hdec : ComputableInDegree headDNC0Dec encNCECLQuery encBool 1 1 := by degree [headDNC0Dec]
  have hC_size (n : ℕ) : (headDNC0Circuit n).size = 1 := by cases n <;> rfl
  have hC_child (n g : ℕ) (dir : Bool) :
      childWire (headDNC0Circuit n) g dir = if 0 < n ∧ g = n then some 0 else none := by
    by_cases h : g = n
    · subst h
      cases g with
      | zero => cases dir <;> rfl
      | succ m =>
        rw [ite_eq_left (by omega), childWire, dite_eq_left ⟨le_rfl, by simp [hC_size]⟩]
        generalize_proofs hp
        rw [show (⟨m + 1 - (m + 1), hp⟩ : Fin (headDNC0Circuit (m + 1)).size) =
            ⟨0, by simp [hC_size]⟩ from Fin.ext (Nat.sub_self _)]
        cases dir <;> rfl
    · have := hC_size n
      rw [ite_eq_right (by omega), childWire, dite_eq_right (by omega)]
  have hecl : extendedConnectionLanguage headDNC0Circuit (fun n => 2 * (Nat.log 2 n + 1)) =
      {q | headDNC0Dec q = true} := by
    ext ⟨tag, n, g, path, y⟩
    simp only [extendedConnectionLanguage, Set.mem_ofPred_eq, headDNC0Dec]
    match tag with
    | 0 => cases n <;> simp [headDNC0Circuit, Circuit.oneGate, Wire.toNat_gate, and_assoc]
    | 1 =>
      have hop0 : (((headDNC0Circuit n).program.lines ⟨0, by simp [hC_size]⟩).op).toNat =
          if n = 0 then 0 else 3 := by cases n <;> rfl
      cases n <;> cases g <;> simp only [hC_size, hop0, Nat.zero_lt_one, exists_true_left,
        Nat.succ_lt_succ_iff, Nat.not_lt_zero, List.length_eq_zero_iff] <;> grind
    | 2 =>
      simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases path with _ | ⟨d₁, _ | ⟨d₂, rest⟩⟩
      · grind [walkWire_nil]
      · have : 1 ≤ 2 * (Nat.log 2 n + 1) := by omega
        grind [walkWire_cons, walkWire_nil]
      · grind [walkWire_cons]
    | tag + 3 => simp
  refine ⟨headDNC0Circuit, 1, 2, fun _ => 1, by fun_prop,
    fun _ => (show Nat.size 1 + 1 ≤ 2 by decide).trans (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)),
    hecl ▸ Complexity.setOf_mem_DTIME_of_computableInO hdec.inO_one fun _ => le_rfl,
    fun n => ⟨fun x => funext fun j => ?_, ?_, by cases n <;> rfl⟩⟩
  · fin_cases j
    rw [single, Bool.eq_iff_iff, Language.slice_eq_true_iff
      (L := ({w : List Bool | w.headD false = true} : Language Bool))]
    change _ ↔ (List.ofFn x).headD false = true
    cases n <;> simp [headDNC0Circuit, interpretation]
  · cases n <;> simpa only [headDNC0Circuit, pow_zero, mul_one] using
      (Circuit.depth_oneGate (σ := signature) _ _).le

/-! ### Part 3: `DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformAC i` -/

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ ACⁱ`**: translating a fan-in-2 De Morgan circuit family via
`Unbounded.deMorganToUnbounded` reduces its binary `AC` direct connection language in linear time
to length-`≤ 1` queries of its Ruzzo `U_E` extended connection language. -/
theorem DLOGTIMEUniformNC_subset_DLOGTIMEUniformAC (i : ℕ) :
    DLOGTIMEUniformNC i ⊆ DLOGTIMEUniformAC i := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  have hECL_deg := (Complexity.computableInO_indicator_of_mem_DTIME hECL).computableInDegree
    DegreeBounded.self DegreeBounded.self le_rfl
  let indE := MultiTapeTM.indicator (extendedConnectionLanguage C fun n => cp * (Nat.log 2 n + 1))
  let decAC (q : TC0DCLQuery) : Bool :=
    if decide (q.tag = 0) then
      decide (q.arg1 = 0) && decide (q.arg2 = 0) && indE ⟨0, q.inputLen, q.arg0, [], 0⟩
    else if decide (q.tag = 1) then decide (q.arg2 = 0) &&
      ((decide (q.arg1 = 0) && indE ⟨1, q.inputLen, q.arg0, [], 2⟩) ||
       (decide (q.arg1 = 1) &&
         (indE ⟨1, q.inputLen, q.arg0, [], 1⟩ || indE ⟨1, q.inputLen, q.arg0, [], 3⟩)) ||
       (decide (q.arg1 = 2) &&
         (indE ⟨1, q.inputLen, q.arg0, [], 0⟩ || indE ⟨1, q.inputLen, q.arg0, [], 4⟩)))
    else if decide (q.tag = 2) then
      (decide (q.arg1 = 0) && indE ⟨2, q.inputLen, q.inputLen + q.arg0, [false], q.arg2⟩) ||
      (decide (q.arg1 = 1) && indE ⟨2, q.inputLen, q.inputLen + q.arg0, [true], q.arg2⟩)
    else false
  have hdecAC : ComputableInDegree decAC encTC0DCLQuery encBool 1 1 := by degree [decAC]
  have hDCL_eq :
      ac0DirectConnectionLanguage (fun n => (C n).mapOp Unbounded.deMorganToUnbounded) =
        {q | decAC q = true} := by
    ext ⟨tag, n, a0, a1, a2⟩
    have h1_le : 1 ≤ cp * (Nat.log 2 n + 1) := (Nat.le_add_left 1 _).trans (hcp n)
    simp only [ac0DirectConnectionLanguage, Set.mem_ofPred_eq, decAC]
    match tag with
    | 0 => simp [indE, indicator_eq_true_iff, extendedConnectionLanguage, Circuit.mapOp_outputs,
        and_comm]
    | 1 =>
      by_cases hg : a0 < (C n).size
      · have hop (op : Op) : (AC0GateKind.ofOp (Unbounded.deMorganToUnbounded op)).toNat =
            match op with | .not => 0 | .const true | .and => 1 | .const false | .or => 2 := by
          rcases op with (_ | _) | _ | _ | _ <;> rfl
        simp only [Nat.one_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, indE, indicator_eq_true_iff,
          extendedConnectionLanguage, Set.mem_ofPred_eq, Circuit.size_mapOp, Circuit.mapOp_program,
          Program.lines_mapOp, Line.mapOp_op, hop, true_and]
        rcases h : ((C n).program.lines ⟨a0, hg⟩).op with (_ | _) | _ | _ | _ <;>
          simp only [show ∀ hg', ((C n).program.lines ⟨a0, hg'⟩).op = _ from fun _ => h,
            hg, exists_true_left, Op.toNat] <;> grind
      · simp [hg, indE, indicator_eq_true_iff, extendedConnectionLanguage]
    | 2 =>
      simp only [Nat.reduceEqDiff, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, indE, indicator_eq_true_iff,
        extendedConnectionLanguage, Set.mem_ofPred_eq, Circuit.size_mapOp, Circuit.mapOp_program,
        List.length_singleton, h1_le, true_and, walkWire_child_iff]
      exact exists_congr fun hg =>
        exists_wires_mapOp Unbounded.deMorganToUnbounded (C n).program ⟨a0, hg⟩ a1 a2
    | tag + 3 => simp
  refine ⟨fun n => (C n).mapOp Unbounded.deMorganToUnbounded, d, fun n => s n + 2, by fun_prop,
    hDCL_eq ▸ Complexity.setOf_mem_DTIME_of_computableInO hdecAC.inO_one fun _ => le_rfl,
    fun n => ⟨(hC n).1.mapOp, by simpa only [Circuit.depth_mapOp] using (hC n).2.1,
      ((Circuit.size_mapOp ..).trans_le (hC n).2.2).trans (Nat.le_add_right _ 2),
      Circuit.FanInAtMost.mono
        ((Circuit.fanInAtMost_mapOp (c := C n) (φ := Unbounded.deMorganToUnbounded) (r := 2)).mpr
          (Circuit.fanInAtMost_of_arity_le Boolean.arity_le_two (C n))) (Nat.le_add_left 2 (s n))⟩⟩

/-! ### Part 4: `DLOGTIME`-uniformity implies `L`-uniformity -/

private theorem findCode_eq_some_of_first {p : ℕ → Bool} {B k : ℕ}
    (hk : k < B) (hpre : ∀ j < k, p j = false) (ht : p k = true) :
    Cslib.findCode p 0 B = some k := by
  rw [Cslib.findCode_eq, List.find?_eq_some_iff_getElem]
  exact ⟨ht, k, by simpa using hk, by simp, fun j hj => by
    simpa [List.getElem_range'] using hpre j hj⟩

private theorem findCode_eq_some_of_iff {p : ℕ → Bool} {B k : ℕ}
    (hk : k < B) (hiff : ∀ j, p j = true ↔ j = k) :
    Cslib.findCode p 0 B = some k :=
  findCode_eq_some_of_first hk
    (fun j hj => Bool.eq_false_iff.mpr fun h => Nat.ne_of_lt hj ((hiff j).mp h))
    ((hiff k).mpr rfl)

private theorem findCode_zero_inSpace {α : Type} {enc : α ↪ List Bool}
    {p : α → ℕ → Bool} {B : α → ℕ}
    (hp : ComputableInSpaceWithOutput (fun q : α × ℕ => p q.1 q.2) (encProd enc encNat) encBool
      fun q => (encProd enc encNat q).length)
    (hB : ComputableInSpaceWithOutput B enc encNat fun a => (enc a).length) :
    ComputableInSpaceWithOutput (fun a => Cslib.findCode (p a) 0 (B a)) enc (encSilentOption encNat)
      fun a => (enc a).length :=
  budget_comp_linear (ComputableInSpaceWithOutput.findCode hp)
    (by space : ComputableInSpaceWithOutput (fun a => (a, 0, B a)) enc
      (encProd enc (encProd encNat encNat)) fun a => (enc a).length)

private theorem computableInLogSpace_of_dclQueries {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (C : ∀ n, Circuit σ n 1) (dec : TC0DCLQuery → Bool) (numKinds A e : ℕ)
    (kind : σ.Op → ℕ) (opCode : ℕ → ℕ → ℕ)
    (hdec_sp : ComputableInSpaceWithOutput dec encTC0DCLQuery encBool
      fun q => (encTC0DCLQuery q).length)
    (hopCode_sp : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => opCode p.1 p.2)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length)
    (hsz : ∀ n, (C n).size ≤ A * (n + 1) ^ e + 2)
    (hfan : ∀ n, (C n).FanInAtMost (A * (n + 1) ^ e + 2))
    (hkind_lt : ∀ op, kind op < numKinds)
    (henc : ∀ op, encOp op = encUnary (opCode (kind op) (σ.Arity op)))
    (hop_le : ∀ n k ar, k < numKinds → ar ≤ A * (n + 1) ^ e + 2 →
      opCode k ar + ar + 2 ≤ 4 * (A * (n + 1) ^ e + 2) + 5)
    (hout_spec : ∀ n w, dec ⟨0, n, w, 0, 0⟩ = true ↔ w = ((C n).outputs 0).toNat)
    (hkind_spec : ∀ n g k, dec ⟨1, n, g, k, 0⟩ = true ↔
      ∃ hg : g < (C n).size, kind ((C n).program.lines ⟨g, hg⟩).op = k)
    (hwire_spec : ∀ n g j v, dec ⟨2, n, g, j, v⟩ = true ↔
      ∃ (hg : g < (C n).size) (hj : j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op),
        (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat = v) :
    Circuit.IsLogspaceUniform encOp C := by
  let bound (n : ℕ) : ℕ := A * (n + 1) ^ e + 2
  let kindOpt (n g : ℕ) : Option ℕ := Cslib.findCode (fun k => dec ⟨1, n, g, k, 0⟩) 0 numKinds
  let childOpt (n g j : ℕ) : Option ℕ := Cslib.findCode (fun v => dec ⟨2, n, g, j, v⟩) 0 (n + g)
  let numG (n : ℕ) : ℕ := (Cslib.findCode (fun g => (kindOpt n g).isNone) 0 (bound n + 1)).getD 0
  let outW (n : ℕ) : ℕ := (Cslib.findCode (fun w => dec ⟨0, n, w, 0, 0⟩) 0 (n + bound n)).getD 0
  let arity (n g : ℕ) : ℕ :=
    (Cslib.findCode (fun j => (childOpt n g j).isNone) 0 (bound n + 1)).getD 0
  have hkindOpt (n g : ℕ) : kindOpt n g =
      if hg : g < (C n).size then some (kind ((C n).program.lines ⟨g, hg⟩).op) else none := by
    split_ifs with hg
    · exact findCode_eq_some_of_iff (hkind_lt _) fun k => by
        simp only [hkind_spec, hg, exists_true_left, eq_comm]
    · exact (Cslib.findCode_eq ..).trans
        (List.find?_eq_none.mpr fun k _ hk => hg ((hkind_spec n g k).mp hk).1)
  have hnumG (n : ℕ) : (C n).size = numG n := (congrArg (Option.getD · 0) (findCode_eq_some_of_first
    (Nat.lt_succ_of_le (hsz n)) (fun g hg => by simp [hkindOpt, hg]) (by simp [hkindOpt]))).symm
  have houtW (n : ℕ) : ((C n).outputs 0).toNat = outW n := (congrArg (Option.getD · 0)
    (findCode_eq_some_of_iff
      (lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.add_le_add_left (hsz n) n))
      (hout_spec n))).symm
  have hchild (n : ℕ) (g : Fin (C n).size) (j : ℕ) :
      childOpt n g.val j = if hj : j < σ.Arity ((C n).program.lines g).op then
        some (((C n).program.lines g).wires ⟨j, hj⟩).toNat else none := by
    split_ifs with hj
    · exact findCode_eq_some_of_iff
        (by simpa only [Circuit.topology, Wire.toNat_gate] using (C n).isOrdered_topology g ⟨j, hj⟩)
        fun v => ⟨fun hv => ((hwire_spec n g.val j v).mp hv).2.2.symm,
          fun hv => (hwire_spec n g.val j v).mpr ⟨g.isLt, hj, hv.symm⟩⟩
    · exact (Cslib.findCode_eq ..).trans
        (List.find?_eq_none.mpr fun v _ hv => hj ((hwire_spec n g.val j v).mp hv).2.1)
  have harity (n : ℕ) (g : Fin (C n).size) : σ.Arity ((C n).program.lines g).op = arity n g.val :=
    (congrArg (Option.getD · 0) (findCode_eq_some_of_first (Nat.lt_succ_of_le
      (Program.fanInAtMost_iff.mp (hfan n) g)) (fun j hj => by simp [hchild n g j, hj])
      (by simp [hchild n g _]))).symm
  have hkindOpt_sp : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => kindOpt p.1 p.2)
      (encProd encNat encNat) (encSilentOption encNat) _ := findCode_zero_inSpace
    (p := fun (p : ℕ × ℕ) k => dec ⟨1, p.1, p.2, k, 0⟩) (B := fun _ => numKinds)
    (by space) (budget_const numKinds)
  have hchild_sp : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => childOpt p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) (encSilentOption encNat) _ := findCode_zero_inSpace
    (p := fun (p : (ℕ × ℕ) × ℕ) v => dec ⟨2, p.1.1, p.1.2, p.2, v⟩) (B := fun p => p.1.1 + p.1.2)
    (by space) (by space)
  have harity_sp : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => arity p.1 p.2)
      (encProd encNat encNat) encNat _ :=
    budget_optionGetD 0 (findCode_zero_inSpace
      (p := fun (p : ℕ × ℕ) j => (childOpt p.1 p.2 j).isNone)
      (B := fun p => bound p.1 + 1) (by space) (by space [bound]))
  exact Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots encOp C
    numG (fun n => 4 * bound n + 5) outW (fun n g => opCode ((kindOpt n g).getD 0) (arity n g))
    arity (fun n g j => (childOpt n g j).getD 0)
    ((show PolynomiallyBounded bound by fun_prop).mono_of_le
      fun n => (hnumG n).symm.trans_le (hsz n))
    (by fun_prop) hnumG houtW
    (fun n g => by simp [henc, hkindOpt, g.isLt, ← harity n g]) harity
    (fun n g j => by simp [hchild n g j.val, j.isLt])
    (fun n g hg => by
      simpa only [hkindOpt n g, dite_eq_left (hnumG n ▸ hg), Option.getD_some,
        ← harity n ⟨g, hnumG n ▸ hg⟩] using
        hop_le n _ _ (hkind_lt _) (Program.fanInAtMost_iff.mp (hfan n) ⟨g, hnumG n ▸ hg⟩))
    (budget_optionGetD 0 (findCode_zero_inSpace (p := fun n g => (kindOpt n g).isNone)
      (B := fun n => bound n + 1) (by space) (by space [bound])))
    (by space [bound])
    (budget_optionGetD 0 (findCode_zero_inSpace (p := fun n w => dec ⟨0, n, w, 0, 0⟩)
      (B := fun n => n + bound n) (by space) (by space [bound])))
    (budget_comp_linear hopCode_sp (budget_prod (budget_optionGetD 0 hkindOpt_sp) harity_sp))
    harity_sp (budget_optionGetD 0 hchild_sp)

/-- **`DLOGTIME`-uniform `NCⁱ ⊆ L`-uniform `NCⁱ`**: simulates the `DTIME id` extended-connection
decider in `O(log n)` workspace via `ComputableInSpaceWithOutput.findCode` and emits `encCircuit 1`
via
`Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`. -/
theorem DLOGTIMEUniformNC_subset_LogspaceUniformNC (i : ℕ) :
    DLOGTIMEUniformNC i ⊆ LogspaceUniformNC i := by
  rintro L ⟨C, d, cp, s, hs, hcp, hECL, hC⟩
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  let indE := MultiTapeTM.indicator (extendedConnectionLanguage C fun n => cp * (Nat.log 2 n + 1))
  have hindE :=
    ComputableInSpaceWithOutput.of_inO (Complexity.computableInO_indicator_of_mem_DTIME hECL)
  let dec (q : TC0DCLQuery) : Bool :=
    if decide (q.tag = 0) then indE ⟨0, q.inputLen, q.arg0, [], 0⟩
    else if decide (q.tag = 1) then indE ⟨1, q.inputLen, q.arg0, [], q.arg1⟩
    else if decide (q.tag = 2) then
      (decide (q.arg1 = 0) && indE ⟨2, q.inputLen, q.inputLen + q.arg0, [false], q.arg2⟩) ||
      (decide (q.arg1 = 1) && indE ⟨2, q.inputLen, q.inputLen + q.arg0, [true], q.arg2⟩)
    else false
  have hgen := computableInLogSpace_of_dclQueries Boolean.encOp C dec 5 A e Op.toNat (fun k _ => k)
    (by space [dec]) (by space)
    (fun n => ((hC n).2.2.trans (hAe n)).trans (Nat.le_add_right _ 2))
    (fun n => Circuit.FanInAtMost.mono (Circuit.fanInAtMost_of_arity_le Boolean.arity_le_two (C n))
      (Nat.le_add_left 2 _))
    (by rintro ((_ | _) | _ | _ | _) <;> decide) (fun _ => rfl) (fun _ _ _ _ _ => by omega)
    (fun n w => by simp [dec, indE, indicator_eq_true_iff, extendedConnectionLanguage])
    (fun n g k => by simp [dec, indE, indicator_eq_true_iff, extendedConnectionLanguage])
    (fun n g j v => by
      have h1_le : 1 ≤ cp * (Nat.log 2 n + 1) := (Nat.le_add_left 1 _).trans (hcp n)
      simp only [dec, Nat.reduceEqDiff, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, indE, indicator_eq_true_iff, extendedConnectionLanguage,
        Set.mem_ofPred_eq, List.length_singleton, h1_le, true_and, walkWire_child_iff])
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

private theorem DLOGTIMEUniformDCL_subset_LogspaceUniform {σ : Signature}
    (I : Interpretation σ Bool) (encOp : σ.Op ↪ List Bool) (numKinds : ℕ)
    (kind : σ.Op → ℕ) (opCode : ℕ → ℕ → ℕ) (dcl : (∀ n, Circuit σ n 1) → Set TC0DCLQuery) (i : ℕ)
    (hopCode_sp : ComputableInSpaceWithOutput (fun p : ℕ × ℕ => opCode p.1 p.2)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length)
    (hkind_lt : ∀ op, kind op < numKinds)
    (henc : ∀ op, encOp op = encUnary (opCode (kind op) (σ.Arity op)))
    (hop_le : ∀ n k ar, k < numKinds → ar ≤ n → opCode k ar + ar + 2 ≤ 4 * n + 5)
    (hout : ∀ C n w, ⟨0, n, w, 0, 0⟩ ∈ dcl C ↔ w = ((C n).outputs 0).toNat)
    (hkind : ∀ C n g k, ⟨1, n, g, k, 0⟩ ∈ dcl C ↔
      ∃ hg : g < (C n).size, kind ((C n).program.lines ⟨g, hg⟩).op = k)
    (hwire : ∀ C n g j v, ⟨2, n, g, j, v⟩ ∈ dcl C ↔
      ∃ (hg : g < (C n).size) (hj : j < σ.Arity ((C n).program.lines ⟨g, hg⟩).op),
        (((C n).program.lines ⟨g, hg⟩).wires ⟨j, hj⟩).toNat = v) :
    DLOGTIMEUniformDCL I dcl i ⊆
      LogspaceUniformDepthClass I encOp fun n => (Nat.log 2 n + 1) ^ i := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  obtain ⟨A, e, hAe⟩ := polynomiallyBounded_iff_le.mp hs
  have hgen := computableInLogSpace_of_dclQueries encOp C (MultiTapeTM.indicator (dcl C))
    numKinds A e kind opCode
    (ComputableInSpaceWithOutput.of_inO (Complexity.computableInO_indicator_of_mem_DTIME hDCL))
    hopCode_sp
    (fun n => ((hC n).2.2.1.trans (hAe n)).trans (Nat.le_add_right _ 2))
    (fun n => Circuit.FanInAtMost.mono (hC n).2.2.2 ((hAe n).trans (Nat.le_add_right _ 2)))
    hkind_lt henc (fun n k ar hk har => hop_le _ k ar hk har)
    (fun n w => indicator_eq_true_iff.trans (hout C n w))
    (fun n g k => indicator_eq_true_iff.trans (hkind C n g k))
    (fun n g j v => indicator_eq_true_iff.trans (hwire C n g j v))
  exact ⟨C, hgen, d, fun n => ⟨(hC n).1, (hC n).2.1⟩⟩

/-- **`DLOGTIME`-uniform `ACⁱ ⊆ L`-uniform `ACⁱ`**. -/
theorem DLOGTIMEUniformAC_subset_LogspaceUniformAC (i : ℕ) :
    DLOGTIMEUniformAC i ⊆ LogspaceUniformAC i :=
  DLOGTIMEUniformDCL_subset_LogspaceUniform Unbounded.interpretation Unbounded.encOp 3
    (fun op => (AC0GateKind.ofOp op).toNat) (fun k ar => if k = 0 then 0 else 2 * ar + k)
    ac0DirectConnectionLanguage i (by space)
    (by rintro (_ | _ | _) <;> simp [AC0GateKind.ofOp, AC0GateKind.toNat])
    (by rintro (_ | _ | _) <;> rfl) (fun _ _ _ _ _ => by split_ifs <;> omega)
    (fun _ _ _ => by simp [ac0DirectConnectionLanguage])
    (fun _ _ _ _ => by simp [ac0DirectConnectionLanguage]) (fun _ _ _ _ _ => Iff.rfl)

private theorem DLOGTIMEUniformExt_subset_LogspaceUniform (g : ∀ m, BooleanFunction m) (i : ℕ) :
    DLOGTIMEUniformDCL (Unbounded.extInterpretation g) directConnectionLanguage i ⊆
      LogspaceUniformDepthClass (Unbounded.extInterpretation g) Unbounded.encExtOp fun n =>
        (Nat.log 2 n + 1) ^ i :=
  DLOGTIMEUniformDCL_subset_LogspaceUniform (Unbounded.extInterpretation g)
    Unbounded.encExtOp 4 (fun op => (TC0GateKind.ofExtOp op).toNat)
    (fun k ar => if k = 0 then 0 else 3 * ar + k) directConnectionLanguage i (by space)
    (by rintro ((_ | _ | _) | _) <;> simp [TC0GateKind.ofExtOp, TC0GateKind.toNat])
    (by rintro ((_ | _ | _) | _) <;> rfl) (fun _ _ _ _ _ => by split_ifs <;> omega)
    (fun _ _ _ => by simp [directConnectionLanguage])
    (fun _ _ _ _ => by simp [directConnectionLanguage]) (fun _ _ _ _ _ => Iff.rfl)

/-- **`DLOGTIME`-uniform `ACⁱ[q] ⊆ L`-uniform `ACⁱ[q]`**. -/
theorem DLOGTIMEUniformACMod_subset_LogspaceUniformACMod (q i : ℕ) :
    DLOGTIMEUniformACMod q i ⊆ LogspaceUniformACMod q i :=
  DLOGTIMEUniformExt_subset_LogspaceUniform (modGate q) i

/-- **`DLOGTIME`-uniform `TCⁱ ⊆ L`-uniform `TCⁱ`**. -/
theorem DLOGTIMEUniformTC_subset_LogspaceUniformTC (i : ℕ) :
    DLOGTIMEUniformTC i ⊆ LogspaceUniformTC i :=
  DLOGTIMEUniformExt_subset_LogspaceUniform majority i

end Cslib.Circuits.Boolean
