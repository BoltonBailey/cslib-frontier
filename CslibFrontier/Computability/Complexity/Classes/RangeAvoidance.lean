/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Complexity.Classes.TFNP.Subclasses
public import CslibFrontier.Computability.Complexity.Classes.TFSigma2P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Range Avoidance (`Empty`) and `APEPP`

**Range Avoidance** — named `Empty` in [Korten, Section 2, Definition 3][Korten2021] — is the
total search problem: given a stretching Boolean circuit `C : {0, 1} ^ n → {0, 1} ^ m` with
`n < m`, find an `m`-bit string outside the range of `C`. Totality follows from the dual weak
pigeonhole principle (`2 ^ n < 2 ^ m`), and verifying a candidate `y` requires checking
`C(u) ≠ y` for all `n`-bit inputs `u`, placing `RangeAvoidance` in `TFΣ₂^P`
[Korten, Section 2, Observation 1][Korten2021].

Admitted instances (`Cslib.Complexity.RangeAvoidanceInstance`) are encoded as the validity subtype
of `Cslib.Complexity.RangeAvoidanceData` enforcing both `inputLen < outputLen` and the exact De
Morgan circuit contract (`Circuit.ofCode inputLen outputLen code` is `some`), so every admitted
instance decodes to a well-formed De Morgan circuit with exactly `inputLen` inputs and `outputLen`
outputs (`Cslib.Complexity.RangeAvoidanceInstance.toCircuit`,
`Cslib.Complexity.RangeAvoidance_iff_toCircuit`) without silent padding of malformed codes.

The class **`APEPP`** (*Abundant Polynomial Empty Pigeonhole Principle*) consists of the search
problems polynomial-time search-reducible to `RangeAvoidance`
[Kleinberg, Korten, Mitropolsky and Papadimitriou][KleinbergKortenMitropolskyPapadimitriou2021],
[Korten, Section 2][Korten2021]. Defining `APEPP` directly by reduction to `RangeAvoidance`
makes `RangeAvoidance` complete for `APEPP` immediately by reflexivity; the companion module
`CslibFrontier.Computability.Complexity.Classes.RangeAvoidance.Uniform` compiles uniform
polynomial-time stretching families into admitted `RangeAvoidanceInstance` values with exact
widths and explicit polynomial circuit-size bounds, characterizing `APEPP` via uniform stretching
families.

No algorithmic upper bound (`APEPP ⊆ FPSearch`) or circuit lower bound is claimed here.

## Main definitions

* `Cslib.Complexity.avoidRel`: the generic range-avoidance search relation for a family of maps
  `F : α × List Bool → List Bool` from `{0, 1} ^ (n a)` to `{0, 1} ^ (m a)`.
* `Cslib.Complexity.RangeAvoidanceData`, `Cslib.Complexity.encRangeAvoidanceData`: raw named-field
  data `(inputLen, outputLen, code)` and its `enc_structure` binary encoding.
* `Cslib.Complexity.RangeAvoidanceData.IsValid`, `Cslib.Complexity.RangeAvoidanceInstance`,
  `Cslib.Complexity.encRangeAvoidance`: admitted stretching De Morgan circuit instances enforcing
  `inputLen < outputLen` and exact `Circuit.ofCode` well-formedness.
* `Cslib.Complexity.RangeAvoidanceInstance.toCircuit`,
  `Cslib.Complexity.RangeAvoidanceInstance.ofCircuit`: round-trip bridge with typed stretching
  De Morgan circuits `Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n m`.
* `Cslib.Complexity.RangeAvoidance`: the canonical circuit-presented range-avoidance search
  problem (`Empty` in [Korten][Korten2021]).
* `Cslib.Complexity.APEPP`: search problems polynomial-time search-reducible to `RangeAvoidance`.

## Main results

* `Cslib.Complexity.exists_avoid`, `Cslib.Complexity.isTotalSearch_avoidRel`: totality of
  `avoidRel` whenever `n a < m a` (dual weak pigeonhole counting).
* `Cslib.Complexity.avoidRel_mem_TFSigma2P`: membership of a polynomial-time stretching family in
  `TFΣ₂^P`.
* `Cslib.Complexity.isTotalSearch_RangeAvoidance`: `RangeAvoidance` is a total search problem.
* `Cslib.Complexity.RangeAvoidance_mem_TFSigma2P`: `RangeAvoidance ∈ TFSigma2P`
  [Korten, Section 2, Observation 1][Korten2021].
* `Cslib.Complexity.RangeAvoidance_iff_toCircuit`, `Cslib.Complexity.RangeAvoidance_ofCircuit_iff`:
  characterization via `Cslib.Circuits.Circuit.eval` on every admitted instance and on typed
  stretching De Morgan circuits.
* `Cslib.Complexity.SearchReducible.mem_APEPP`, `Cslib.Complexity.RangeAvoidance_mem_APEPP`,
  `Cslib.Complexity.APEPP.isTotalSearch`, `Cslib.Complexity.RangeAvoidance_searchComplete_APEPP`:
  closure, totality, and completeness of `RangeAvoidance` for `APEPP`.

## References

* [R. Kleinberg, O. Korten, D. Mitropolsky, C. Papadimitriou, *Total Functions in the Polynomial
  Hierarchy*][KleinbergKortenMitropolskyPapadimitriou2021]
* [O. Korten, *The Hardest Explicit Construction*, Section 2][Korten2021]
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type}

/-! ### Generic range-avoidance relation and counting totality -/

/-- The generic **range-avoidance** search relation for a family of maps
`F : α × List Bool → List Bool` from `{0, 1} ^ (n a)` to `{0, 1} ^ (m a)`: a candidate `y` is a
solution iff `y.length = m a` and no `n a`-bit string `u` satisfies `F (a, u) = y`. -/
def avoidRel (n m : α → ℕ) (F : α × List Bool → List Bool) (a : α) (y : List Bool) : Prop :=
  y.length = m a ∧ ∀ u : List Bool, u.length = n a → F (a, u) ≠ y

/-- **Dual weak pigeonhole principle** (finite counting): whenever `n a < m a`, there is an
`m a`-bit string outside the image of `F (a, ·)` on `{0, 1} ^ (n a)`. -/
theorem exists_avoid {n m : α → ℕ} {F : α × List Bool → List Bool} {a : α}
    (h : n a < m a) : ∃ y, avoidRel n m F a y := by
  classical
  let dom : Finset (Fin (n a) → Bool) := Finset.univ
  let cod : Finset (Fin (m a) → Bool) := Finset.univ
  let img : Finset (List Bool) := dom.image fun x => F (a, List.ofFn x)
  let tgt : Finset (List Bool) := cod.image List.ofFn
  have himg : img.card ≤ 2 ^ n a := by
    calc img.card ≤ dom.card := Finset.card_image_le
      _ = 2 ^ n a := by simp [dom]
  have htgt : tgt.card = 2 ^ m a := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
    simp [cod]
  have hlt : img.card < tgt.card := by
    rw [htgt]
    exact lt_of_le_of_lt himg (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  obtain ⟨y, hy_tgt, hy_not_img⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy_tgt
  refine ⟨List.ofFn v, List.length_ofFn, fun u hu hFu => hy_not_img ?_⟩
  refine Finset.mem_image.mpr ⟨fun i => u[i.val]'(i.isLt.trans_eq hu.symm), Finset.mem_univ _, ?_⟩
  have hu_eq : List.ofFn (fun i : Fin (n a) => u[i.val]'(i.isLt.trans_eq hu.symm)) = u :=
    (List.ofFn_congr hu.symm _).trans List.ofFn_getElem
  rw [hu_eq, hFu]

/-- `avoidRel n m F` is a total search problem whenever `n a < m a` for every instance `a`. -/
theorem isTotalSearch_avoidRel {n m : α → ℕ} {F : α × List Bool → List Bool}
    (h : ∀ a, n a < m a) : IsTotalSearch (avoidRel n m F) :=
  fun a => exists_avoid (h a)

/-- Any polynomial-time stretching family defines a `TFΣ₂^P` search problem. -/
theorem avoidRel_mem_TFSigma2P {enc : α ↪ List Bool} {n m : α → ℕ}
    {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encPair enc encBits) encBits)
    (hstretch : ∀ a, n a < m a) :
    avoidRel n m F ∈ TFSigma2P enc := by
  obtain ⟨pm, hpm⟩ := (polyBounded hm).exists_polynomial
  refine mem_TFSigma2P_of_exists_univWidth pm (fun a => ?_) hn
    (fun x : (α × List Bool) × List Bool =>
      decide (x.1.2.length = m x.1.1) && decide (F (x.1.1, x.2) ≠ x.1.2))
    (by fun_prop) (fun a y => ?_)
  · obtain ⟨y, hy⟩ := exists_avoid (F := F) (hstretch a)
    exact ⟨y, hy.1 ▸ hpm a, hy⟩
  · constructor
    · intro ⟨hlen, hne⟩ u hu
      simp [hlen, hne u hu]
    · intro h
      have h0 := h (List.replicate (n a) false) List.length_replicate
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
      refine ⟨h0.1, fun u hu => ?_⟩
      have hu' := h u hu
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu'
      exact hu'.2

/-! ### Circuit-presented Range Avoidance (`Empty`) -/

/-- Raw data fields of a circuit range-avoidance instance: input width, output width, and De Morgan
circuit code. -/
structure RangeAvoidanceData where
  /-- The input bit-length `n`. -/
  inputLen : ℕ
  /-- The output bit-length `m`. -/
  outputLen : ℕ
  /-- The De Morgan circuit code. -/
  code : CircuitCode

/-- Structure encoding of `RangeAvoidanceData`: `inputLen` in unary, `outputLen` in unary, and
`code` via `Cslib.Circuits.Boolean.encCode`. -/
enc_structure encRangeAvoidanceData : RangeAvoidanceData where
  inputLen : encUnary, outputLen : encUnary, code : encCode

/-- Validity contract of [Korten, Section 2, Definition 3][Korten2021]: `inputLen < outputLen` and
`code` decodes to a well-formed De Morgan circuit with exactly `inputLen` inputs and `outputLen`
outputs. -/
def RangeAvoidanceData.IsValid (d : RangeAvoidanceData) : Prop :=
  d.inputLen < d.outputLen ∧
    (Circuit.ofCode d.inputLen d.outputLen d.code :
      Option (Circuit signature d.inputLen d.outputLen)).isSome

/-- An admitted instance of circuit **Range Avoidance** (`Empty` in
[Korten, Section 2, Definition 3][Korten2021]): a `RangeAvoidanceData` record satisfying both
`inputLen < outputLen` and exact `Circuit.ofCode` well-formedness. -/
abbrev RangeAvoidanceInstance : Type := {d : RangeAvoidanceData // d.IsValid}

/-- Explicit binary encoding of admitted `RangeAvoidanceInstance` values as the subtype
restriction of `encRangeAvoidanceData`. -/
def encRangeAvoidance : RangeAvoidanceInstance ↪ List Bool where
  toFun a := encRangeAvoidanceData a.val
  inj' _ _ h := Subtype.val_injective (encRangeAvoidanceData.injective h)

@[fun_prop]
theorem computableInPolyTime_RangeAvoidanceInstance_val :
    ComputableInPolyTime (Subtype.val : RangeAvoidanceInstance → RangeAvoidanceData)
      encRangeAvoidance encRangeAvoidanceData :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Decode an admitted `RangeAvoidanceInstance` to its typed stretching De Morgan circuit. -/
def RangeAvoidanceInstance.toCircuit (a : RangeAvoidanceInstance) :
    Circuit signature a.val.inputLen a.val.outputLen :=
  (Circuit.ofCode a.val.inputLen a.val.outputLen a.val.code).get a.property.2

/-- The code of `a.toCircuit` recovers `a.val.code` identically. -/
@[simp]
theorem RangeAvoidanceInstance.code_toCircuit (a : RangeAvoidanceInstance) :
    a.toCircuit.code = a.val.code :=
  Circuit.code_of_ofCode_eq_some (Option.get_mem a.property.2)

/-- Construct an admitted `RangeAvoidanceInstance` from a typed stretching De Morgan circuit. -/
def RangeAvoidanceInstance.ofCircuit {n m : ℕ} (h : n < m)
    (c : Circuit signature n m) : RangeAvoidanceInstance :=
  ⟨⟨n, m, c.code⟩, h, by simp⟩

@[simp]
theorem RangeAvoidanceInstance.toCircuit_ofCircuit {n m : ℕ} (h : n < m)
    (c : Circuit signature n m) :
    (RangeAvoidanceInstance.ofCircuit h c).toCircuit = c := by
  simp [RangeAvoidanceInstance.toCircuit, RangeAvoidanceInstance.ofCircuit]

/-- **Range Avoidance** (`Empty` in [Korten, Section 2, Definition 3][Korten2021]): given an
admitted stretching De Morgan circuit instance `a`, find an `a.val.outputLen`-bit string outside
the range of `evalCircuitCode a.val.outputLen a.val.code` on `{0, 1} ^ a.val.inputLen`. -/
def RangeAvoidance : RangeAvoidanceInstance → List Bool → Prop :=
  avoidRel (fun a => a.val.inputLen) (fun a => a.val.outputLen)
    fun p => evalCircuitCode p.1.val.outputLen p.1.val.code p.2

/-- `RangeAvoidance` is a total search problem. -/
theorem isTotalSearch_RangeAvoidance : IsTotalSearch RangeAvoidance :=
  isTotalSearch_avoidRel fun a => a.property.1

/-- **Observation 1 of [Korten, Section 2][Korten2021]**: `RangeAvoidance ∈ TFΣ₂^P`. -/
theorem RangeAvoidance_mem_TFSigma2P : RangeAvoidance ∈ TFSigma2P encRangeAvoidance :=
  avoidRel_mem_TFSigma2P (by fun_prop) (by fun_prop) (by fun_prop) fun a => a.property.1

/-- Every admitted `RangeAvoidanceInstance` evaluates exactly according to its decoded De Morgan
circuit `a.toCircuit`, with no padding of mismatched output lists. -/
theorem RangeAvoidance_iff_toCircuit (a : RangeAvoidanceInstance) (y : List Bool) :
    RangeAvoidance a y ↔
      y.length = a.val.outputLen ∧
        ∀ x : Fin a.val.inputLen → Bool, List.ofFn (a.toCircuit.eval interpretation x) ≠ y := by
  have hcode : a.val.code = a.toCircuit.code := a.code_toCircuit.symm
  constructor
  · rintro ⟨hlen, hne⟩
    refine ⟨hlen, fun x => ?_⟩
    have h' := hne (List.ofFn x) List.length_ofFn
    simpa only [hcode, evalCircuitCode_code] using h'
  · rintro ⟨hlen, hne⟩
    refine ⟨hlen, fun u hu => ?_⟩
    let x : Fin a.val.inputLen → Bool := fun i => u[i.val]'(i.isLt.trans_eq hu.symm)
    have hx : List.ofFn x = u :=
      (List.ofFn_congr hu.symm x).trans List.ofFn_getElem
    dsimp only
    rw [← hx, hcode, evalCircuitCode_code]
    exact hne x

/-- On a typed stretching De Morgan circuit `c : Circuit signature n m`, `RangeAvoidance` asks for
an `m`-bit string outside the range of `c.eval interpretation`. -/
theorem RangeAvoidance_ofCircuit_iff {n m : ℕ} (h : n < m) (c : Circuit signature n m)
    (y : List Bool) :
    RangeAvoidance (RangeAvoidanceInstance.ofCircuit h c) y ↔
      y.length = m ∧ ∀ x : Fin n → Bool, List.ofFn (c.eval interpretation x) ≠ y := by
  rw [RangeAvoidance_iff_toCircuit, RangeAvoidanceInstance.toCircuit_ofCircuit]
  rfl

/-! ### `APEPP` -/

/-- **APEPP** (*Abundant Polynomial Empty Pigeonhole Principle*): the class of search problems
polynomial-time search-reducible to `RangeAvoidance`
[Kleinberg, Korten, Mitropolsky and Papadimitriou][KleinbergKortenMitropolskyPapadimitriou2021],
[Korten, Section 2][Korten2021]. -/
def APEPP (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | SearchReducible enc encRangeAvoidance R RangeAvoidance}

theorem mem_APEPP {enc : α ↪ List Bool} {R : α → List Bool → Prop} :
    R ∈ APEPP enc ↔ SearchReducible enc encRangeAvoidance R RangeAvoidance :=
  Iff.rfl

/-- `APEPP` is closed downward under polynomial-time search reductions. -/
theorem SearchReducible.mem_APEPP {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {R : α → List Bool → Prop} {T : β → List Bool → Prop}
    (hRT : SearchReducible encA encB R T) (hT : T ∈ APEPP encB) : R ∈ APEPP encA :=
  hRT.trans hT

/-- Every search problem in `APEPP` is total. -/
theorem APEPP.isTotalSearch {enc : α ↪ List Bool} {R : α → List Bool → Prop}
    (hR : R ∈ APEPP enc) : IsTotalSearch R :=
  hR.isTotalSearch isTotalSearch_RangeAvoidance

/-- `RangeAvoidance` belongs to `APEPP`. -/
theorem RangeAvoidance_mem_APEPP : RangeAvoidance ∈ APEPP encRangeAvoidance :=
  SearchReducible.refl encRangeAvoidance RangeAvoidance

/-- `RangeAvoidance` is complete for `APEPP` under polynomial-time search reductions (directly
from the reduction-based definition of `APEPP`). -/
theorem RangeAvoidance_searchComplete_APEPP :
    SearchComplete @APEPP encRangeAvoidance RangeAvoidance :=
  ⟨RangeAvoidance_mem_APEPP, fun _ _ _ hR => hR⟩

end Cslib.Complexity
