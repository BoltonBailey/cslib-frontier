/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Catalytic.ThresholdLayer
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Normalized symmetric-circuit value instances and flat binary encoding

This module defines the normalized symmetric-circuit value problem instance
`Cslib.Complexity.SymCircuitValueInstance`, its flat unary-header plus five-table binary encoding
`Cslib.Complexity.encSymCircuitValue`, and the logarithmic-depth language
`Cslib.Complexity.symCircuitValueLang`.

The binary input format encodes a normalized `SymCircuitValueInstance` as a unary header
`1^d 0 1^s 0 1^m 0 1^n 0 1^out 0` followed by five flat bit arrays:

1. `depthBits` (`s * d` bits): thermometer-encoded gate depths,
2. `leafBits` (`s * (n + 2)` bits): one-hot leaf specifications on leaf gates,
3. `childBits` (`s * m * s` bits): slot-indexed one-hot child lists preserving multiplicity,
4. `acceptBits` (`s * (m + 1)` bits): accepting Hamming-weight bitvectors, and
5. `inputBits` (`n` bits): the Boolean input assignment.

## Main definitions

* `Cslib.Complexity.SymCircuitValueInstance`: normalized symmetric-circuit value instance with
  canonicalized unused fields on leaf and internal gates.
* `Cslib.Complexity.SymCircuitValueInstance.ofSymLayerCircuit`: canonical normalizer from any
  `SymLayerCircuit` instance.
* `Cslib.Complexity.encSymCircuitValue`: injective unary-header plus flat bit-table encoding of
  `SymCircuitValueInstance` into `List Bool`.
* `Cslib.Complexity.symCircuitValueLang`: bounded-depth normalized symmetric-circuit value
  language `symCircuitValueLang c : Set (List Bool)` accepting valid encodings with
  `maxDepth ≤ c * (Nat.log2 w.length + 1)` that evaluate to `true`.

## Main results

* `Cslib.Complexity.SymCircuitValueInstance.eval_ofSymLayerCircuit`: normalization preserves exact
  circuit evaluation.
* `Cslib.Complexity.SymCircuitValueInstance.encode_injective`: injectivity of the flat binary
  encoding.
* `Cslib.Complexity.encSymCircuitValue_mem_symCircuitValueLang_iff`,
  `Cslib.Complexity.ofSymLayerCircuit_mem_symCircuitValueLang_iff`: exact membership
  characterizations for normalized and arbitrary `SymLayerCircuit` instances.

## Implementation notes

Section starting offsets (`depthOffset`, `leafOffset`, `childOffset`, `acceptOffset`,
`inputOffset`) are defined as reducible `abbrev`s so downstream verification and counter-program
proofs share a single normal form without unfolding wrappers or repeating offset arithmetic.
-/

public section

namespace Cslib.Complexity

open Cslib.Catalytic

/-! ### Normalized symmetric-circuit value instances -/

/-- A normalized instance of the symmetric-circuit value problem: a `SymLayerCircuit` whose unused
fields are canonicalized (`leafSpec = .const false` on internal gates; `children = []` and
`acceptSet = ∅` on leaf gates), paired with an input assignment `input` and output gate
`outGate`. -/
structure SymCircuitValueInstance where
  /-- Underlying depth-bounded skip-layer symmetric-gate circuit. -/
  circuit : SymLayerCircuit
  /-- Boolean input assignment `x : Fin circuit.numInputs → Bool`. -/
  input : Fin circuit.numInputs → Bool
  /-- Designated output gate. -/
  outGate : Fin circuit.numGates
  /-- Canonical leaf specification on internal gates (`1 ≤ gateDepth g`). -/
  leafSpec_of_pos : ∀ g, 1 ≤ circuit.gateDepth g → circuit.leafSpec g = .const false
  /-- Canonical empty child list on leaf gates (`gateDepth g = 0`). -/
  children_of_zero : ∀ g, circuit.gateDepth g = 0 → circuit.children g = []
  /-- Canonical empty accepting weight set on leaf gates (`gateDepth g = 0`). -/
  acceptSet_of_zero : ∀ g, circuit.gateDepth g = 0 → circuit.acceptSet g = ∅

namespace SymCircuitValueInstance

/-- Boolean value of a `SymCircuitValueInstance` at its designated output gate. -/
@[expose] def eval (I : SymCircuitValueInstance) : Bool :=
  I.circuit.evalGate I.input I.outGate

/-- Canonical normalizer turning any `(C, x, outGate)` into a `SymCircuitValueInstance` while
preserving `numInputs`, `numGates`, `maxDepth`, `maxFanIn`, `gateDepth`, and `evalGate`. -/
@[expose] def ofSymLayerCircuit (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (outGate : Fin C.numGates) : SymCircuitValueInstance where
  circuit :=
    { numInputs := C.numInputs
      numGates := C.numGates
      maxDepth := C.maxDepth
      maxFanIn := C.maxFanIn
      gateDepth := C.gateDepth
      leafSpec := fun g => if C.gateDepth g = 0 then C.leafSpec g else .const false
      children := fun g => if C.gateDepth g = 0 then [] else C.children g
      acceptSet := fun g => if C.gateDepth g = 0 then ∅ else C.acceptSet g
      gateDepth_le := C.gateDepth_le
      child_depth_lt := fun g hg h hh => by
        simp only [show ¬ C.gateDepth g = 0 by omega, ↓reduceIte] at hh
        exact C.child_depth_lt g hg h hh
      children_length_le := fun g hg => by
        simp only [show ¬ C.gateDepth g = 0 by omega, ↓reduceIte]
        exact C.children_length_le g hg
      acceptSet_le := fun g hg a ha => by
        simp only [show ¬ C.gateDepth g = 0 by omega, ↓reduceIte] at ha ⊢
        exact C.acceptSet_le g hg a ha }
  input := x
  outGate := outGate
  leafSpec_of_pos := fun g hg => by
    dsimp only at hg ⊢
    simp [show ¬ C.gateDepth g = 0 by omega]
  children_of_zero := fun g hg => by
    dsimp only at hg ⊢
    simp [hg]
  acceptSet_of_zero := fun g hg => by
    dsimp only at hg ⊢
    simp [hg]

private theorem evalGateAux_ofSymLayerCircuit (C : SymLayerCircuit)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates) :
    ∀ (fuel : ℕ) (g : Fin C.numGates), C.gateDepth g ≤ fuel →
      (ofSymLayerCircuit C x outGate).circuit.evalGateAux x fuel g = C.evalGateAux x fuel g
  | 0, g, hle => by
    simp [SymLayerCircuit.evalGateAux, ofSymLayerCircuit, show C.gateDepth g = 0 by omega]
  | fuel + 1, g, hle => by
    by_cases hg : C.gateDepth g = 0
    · simp [SymLayerCircuit.evalGateAux, ofSymLayerCircuit, hg]
    · have h1 : (ofSymLayerCircuit C x outGate).circuit.evalGateAux x (fuel + 1) g =
          decide (((C.children g).map fun h =>
            if (ofSymLayerCircuit C x outGate).circuit.evalGateAux x fuel h then 1 else 0).sum ∈
            C.acceptSet g) := by
        simp only [SymLayerCircuit.evalGateAux, ofSymLayerCircuit, hg, ↓reduceIte]
        rfl
      rw [h1, SymLayerCircuit.evalGateAux.eq_def]
      simp only [hg, ↓reduceIte]
      congr 3
      exact List.map_congr_left fun h hh => by
        rw [evalGateAux_ofSymLayerCircuit C x outGate fuel h
          (Nat.le_of_lt_succ ((C.child_depth_lt g (Nat.pos_of_ne_zero hg) h hh).trans_le hle))]

/-- Normalization preserves exact circuit evaluation on every `SymLayerCircuit`. -/
theorem eval_ofSymLayerCircuit (C : SymLayerCircuit) (x : Fin C.numInputs → Bool)
    (outGate : Fin C.numGates) :
    (ofSymLayerCircuit C x outGate).eval = C.evalGate x outGate :=
  evalGateAux_ofSymLayerCircuit C x outGate C.maxDepth outGate (C.gateDepth_le outGate)

/-! ### Leaf-source codes and binary section layout -/

/-- Flat integer tag (`0..n+1`) of a `LeafSource n`: `0 = const false`, `1 = const true`,
`2 + i = input i`. -/
@[expose] def leafCode {n : ℕ} : LeafSource n → ℕ
  | .const false => 0
  | .const true => 1
  | .input i => 2 + i.val

theorem leafCode_lt {n : ℕ} (ls : LeafSource n) : leafCode ls < n + 2 := by
  rcases ls with i | (_ | _) <;> simp only [leafCode] <;> omega

theorem leafCode_injective {n : ℕ} : Function.Injective (@leafCode n) := by
  rintro (i | _ | _) (j | _ | _) h <;> simp only [leafCode] at h
  all_goals first | rfl | omega | exact congrArg LeafSource.input (Fin.ext (by omega))

/-- Starting bit offset of `depthBits` (also the length of `headerBits d s m n out`). -/
abbrev depthOffset (d s m n out : ℕ) : ℕ :=
  d + s + m + n + out + 5

/-- Starting bit offset of `leafBits`. -/
abbrev leafOffset (d s m n out : ℕ) : ℕ :=
  depthOffset d s m n out + s * d

/-- Starting bit offset of `childBits`. -/
abbrev childOffset (d s m n out : ℕ) : ℕ :=
  leafOffset d s m n out + s * (n + 2)

/-- Starting bit offset of `acceptBits`. -/
abbrev acceptOffset (d s m n out : ℕ) : ℕ :=
  childOffset d s m n out + s * m * s

/-- Starting bit offset of `inputBits`. -/
abbrev inputOffset (d s m n out : ℕ) : ℕ :=
  acceptOffset d s m n out + s * (m + 1)

/-- Total length formula from header parameters `(d, s, m, n, out)`. -/
@[expose] def encodedLength (d s m n out : ℕ) : ℕ :=
  inputOffset d s m n out + n

/-- Unary header `1^d 0 1^s 0 1^m 0 1^n 0 1^out 0` of length `depthOffset d s m n out`. -/
@[expose] def headerBits (d s m n out : ℕ) : List Bool :=
  List.replicate d true ++ [false] ++ List.replicate s true ++ [false] ++
    List.replicate m true ++ [false] ++ List.replicate n true ++ [false] ++
    List.replicate out true ++ [false]

@[simp] theorem length_headerBits (d s m n out : ℕ) :
    (headerBits d s m n out).length = depthOffset d s m n out := by
  simp only [headerBits, depthOffset, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]
  omega

section InstanceTables

variable (I : SymCircuitValueInstance)

/-- Thermometer gate-depth table (`s * d` bits): bit `g * d + j` is `decide (j < gateDepth g)`. -/
@[expose] def depthBits : List Bool :=
  List.ofFn fun idx : Fin (I.circuit.numGates * I.circuit.maxDepth) =>
    let g := idx.val / I.circuit.maxDepth
    let j := idx.val % I.circuit.maxDepth
    have hg : g < I.circuit.numGates :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    decide (j < I.circuit.gateDepth ⟨g, hg⟩)

/-- One-hot leaf-source table (`s * (n + 2)` bits): for leaf gates (`gateDepth g = 0`), bit
`g * (n + 2) + t` is `decide (leafCode (leafSpec g) = t)`; for internal gates, all `false`. -/
@[expose] def leafBits : List Bool :=
  List.ofFn fun idx : Fin (I.circuit.numGates * (I.circuit.numInputs + 2)) =>
    let g := idx.val / (I.circuit.numInputs + 2)
    let t := idx.val % (I.circuit.numInputs + 2)
    have hg : g < I.circuit.numGates :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    if I.circuit.gateDepth ⟨g, hg⟩ = 0 then
      decide (leafCode (I.circuit.leafSpec ⟨g, hg⟩) = t)
    else false

/-- Slot-indexed one-hot child table (`s * m * s` bits): bit `(g * m + p) * s + h` is
`decide ((children g)[p]? = some h)`. -/
@[expose] def childBits : List Bool :=
  List.ofFn fun idx : Fin (I.circuit.numGates * I.circuit.maxFanIn * I.circuit.numGates) =>
    have hs : 0 < I.circuit.numGates := Fin.pos I.outGate
    let h := idx.val % I.circuit.numGates
    let q := idx.val / I.circuit.numGates
    let p := q % I.circuit.maxFanIn
    let g := q / I.circuit.maxFanIn
    have hq : q < I.circuit.numGates * I.circuit.maxFanIn :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    have hg : g < I.circuit.numGates :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hq (Nat.mul_comm _ _))
    decide ((I.circuit.children ⟨g, hg⟩)[p]? = some ⟨h, Nat.mod_lt _ hs⟩)

/-- Accepting Hamming-weight table (`s * (m + 1)` bits): bit `g * (m + 1) + a` is
`decide (a ∈ acceptSet g)`. -/
@[expose] def acceptBits : List Bool :=
  List.ofFn fun idx : Fin (I.circuit.numGates * (I.circuit.maxFanIn + 1)) =>
    let g := idx.val / (I.circuit.maxFanIn + 1)
    let a := idx.val % (I.circuit.maxFanIn + 1)
    have hg : g < I.circuit.numGates :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))
    decide (a ∈ I.circuit.acceptSet ⟨g, hg⟩)

/-- Input assignment table (`n` bits): bit `i` is `I.input i`. -/
@[expose] def inputBits : List Bool :=
  List.ofFn I.input

/-- Flat binary encoding of a normalized `SymCircuitValueInstance`: unary header
`1^d 0 1^s 0 1^m 0 1^n 0 1^out 0` followed by `depthBits`, `leafBits`, `childBits`, `acceptBits`,
and `inputBits`. -/
@[expose] def encode : List Bool :=
  headerBits I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
      I.outGate.val ++
    I.depthBits ++ I.leafBits ++ I.childBits ++ I.acceptBits ++ I.inputBits

theorem length_encode :
    I.encode.length =
      encodedLength I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn I.circuit.numInputs
        I.outGate.val := by
  simp [encode, encodedLength, inputOffset, acceptOffset, childOffset, leafOffset,
    depthBits, leafBits, childBits, acceptBits, inputBits, Nat.add_assoc]

end InstanceTables

/-- The unary header `headerBits` is prefix-free: equal strings with `headerBits` prefixes must
have identical parameters and tails. -/
theorem headerBits_prefix_inj {d₁ s₁ m₁ n₁ o₁ d₂ s₂ m₂ n₂ o₂ : ℕ} {t₁ t₂ : List Bool}
    (h : headerBits d₁ s₁ m₁ n₁ o₁ ++ t₁ = headerBits d₂ s₂ m₂ n₂ o₂ ++ t₂) :
    d₁ = d₂ ∧ s₁ = s₂ ∧ m₁ = m₂ ∧ n₁ = n₂ ∧ o₁ = o₂ ∧ t₁ = t₂ := by
  let rec uinj : ∀ {a b : ℕ} {r₁ r₂ : List Bool},
      List.replicate a true ++ false :: r₁ = List.replicate b true ++ false :: r₂ →
      a = b ∧ r₁ = r₂
    | 0, 0, _, _, h => ⟨rfl, by simpa using h⟩
    | a + 1, b + 1, _, _, h =>
        (uinj (by simpa [List.replicate_succ] using h)).imp_left (congrArg Nat.succ)
    | 0, _ + 1, _, _, h | _ + 1, 0, _, _, h => by simp [List.replicate_succ] at h
  simp only [headerBits, List.append_assoc, List.singleton_append] at h
  obtain ⟨hd, h⟩ := uinj h
  obtain ⟨hs, h⟩ := uinj h
  obtain ⟨hm, h⟩ := uinj h
  obtain ⟨hn, h⟩ := uinj h
  obtain ⟨ho, ht⟩ := uinj h
  exact ⟨hd, hs, hm, hn, ho, ht⟩

/-! ### Section-level random access into `encode` -/

section GetElemEncode

variable (I : SymCircuitValueInstance)

private theorem getElem?_encode_slice {a b c : List Bool} {n k : ℕ}
    (hl : I.encode = a ++ b ++ c) (hk : k < b.length) (hn : n = a.length + k) :
    I.encode[n]? = some (b[k]'hk) := by
  rw [hl, hn, List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hk]

theorem getElem?_encode_depth {g j : ℕ}
    (hg : g < I.circuit.numGates) (hj : j < I.circuit.maxDepth) :
    I.encode[depthOffset I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn
        I.circuit.numInputs I.outGate.val + g * I.circuit.maxDepth + j]? =
      some (decide (j < I.circuit.gateDepth ⟨g, hg⟩)) := by
  refine (I.getElem?_encode_slice (b := I.depthBits) (k := g * I.circuit.maxDepth + j)
    (by rw [encode, List.append_assoc, List.append_assoc, List.append_assoc])
    (by rw [depthBits, List.length_ofFn]; nlinarith)
    (by rw [length_headerBits, Nat.add_assoc])).trans ?_
  simp only [depthBits, List.getElem_ofFn, Nat.mul_add_div_of_lt g hj,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

theorem getElem?_encode_leaf {g t : ℕ}
    (hg : g < I.circuit.numGates) (ht : t < I.circuit.numInputs + 2) :
    I.encode[leafOffset I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn
        I.circuit.numInputs I.outGate.val + g * (I.circuit.numInputs + 2) + t]? =
      some (if I.circuit.gateDepth ⟨g, hg⟩ = 0 then
        decide (leafCode (I.circuit.leafSpec ⟨g, hg⟩) = t) else false) := by
  refine (I.getElem?_encode_slice (b := I.leafBits) (k := g * (I.circuit.numInputs + 2) + t)
    (by rw [encode, List.append_assoc, List.append_assoc])
    (by rw [leafBits, List.length_ofFn]; nlinarith)
    (by simp only [List.length_append, length_headerBits, depthBits, List.length_ofFn,
      Nat.add_assoc])).trans ?_
  simp only [leafBits, List.getElem_ofFn, Nat.mul_add_div_of_lt g ht,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]

theorem getElem?_encode_child {g p h : ℕ}
    (hg : g < I.circuit.numGates) (hp : p < I.circuit.maxFanIn) (hh : h < I.circuit.numGates) :
    I.encode[childOffset I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn
        I.circuit.numInputs I.outGate.val + (g * I.circuit.maxFanIn + p) * I.circuit.numGates +
        h]? =
      some (decide ((I.circuit.children ⟨g, hg⟩)[p]? = some ⟨h, hh⟩)) := by
  refine (I.getElem?_encode_slice (b := I.childBits)
    (k := (g * I.circuit.maxFanIn + p) * I.circuit.numGates + h)
    (by rw [encode, List.append_assoc])
    (by rw [childBits, List.length_ofFn]
        have : g * I.circuit.maxFanIn + p < I.circuit.numGates * I.circuit.maxFanIn := by nlinarith
        nlinarith)
    (by simp only [List.length_append, length_headerBits, depthBits, leafBits, List.length_ofFn,
      Nat.add_assoc])).trans ?_
  simp only [childBits, List.getElem_ofFn, Nat.mul_add_div_of_lt _ hh,
    Nat.mul_add_div_of_lt _ hp, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hp]

theorem getElem?_encode_accept {g a : ℕ}
    (hg : g < I.circuit.numGates) (ha : a < I.circuit.maxFanIn + 1) :
    I.encode[acceptOffset I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn
        I.circuit.numInputs I.outGate.val + g * (I.circuit.maxFanIn + 1) + a]? =
      some (decide (a ∈ I.circuit.acceptSet ⟨g, hg⟩)) := by
  refine (I.getElem?_encode_slice (b := I.acceptBits)
    (k := g * (I.circuit.maxFanIn + 1) + a) rfl
    (by rw [acceptBits, List.length_ofFn]; nlinarith)
    (by simp only [List.length_append, length_headerBits, depthBits, leafBits, childBits,
      List.length_ofFn, Nat.add_assoc])).trans ?_
  simp only [acceptBits, List.getElem_ofFn, Nat.mul_add_div_of_lt g ha,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]

theorem getElem?_encode_input {i : ℕ} (hi : i < I.circuit.numInputs) :
    I.encode[inputOffset I.circuit.maxDepth I.circuit.numGates I.circuit.maxFanIn
        I.circuit.numInputs I.outGate.val + i]? = some (I.input ⟨i, hi⟩) := by
  refine (I.getElem?_encode_slice (b := I.inputBits) (k := i) (List.append_nil _).symm
    (by rw [inputBits, List.length_ofFn]; exact hi)
    (by simp only [List.length_append, length_headerBits, depthBits, leafBits, childBits,
      acceptBits, List.length_ofFn, Nat.add_assoc])).trans ?_
  simp only [inputBits, List.getElem_ofFn]

end GetElemEncode

/-- `SymCircuitValueInstance.encode` is strictly injective. -/
theorem encode_injective : Function.Injective encode := by
  intro I₁ I₂ heq
  obtain ⟨hd, hs, hm, hn, hout, _⟩ := headerBits_prefix_inj
    (by simpa only [encode, List.append_assoc] using heq)
  rcases I₁ with ⟨⟨n₁, s₁, d₁, m₁, gd₁, ls₁, ch₁, acc₁, gdl₁, cdl₁, cll₁, asl₁⟩, x₁, o₁,
    lsp₁, chz₁, asz₁⟩
  rcases I₂ with ⟨⟨n₂, s₂, d₂, m₂, gd₂, ls₂, ch₂, acc₂, gdl₂, cdl₂, cll₂, asl₂⟩, x₂, o₂,
    lsp₂, chz₂, asz₂⟩
  dsimp only at hd hs hm hn hout lsp₁ lsp₂ chz₁ chz₂ asz₁ asz₂
  subst hd hs hm hn
  obtain rfl : o₁ = o₂ := Fin.ext hout
  set I₁ : SymCircuitValueInstance :=
    ⟨⟨n₁, s₁, d₁, m₁, gd₁, ls₁, ch₁, acc₁, gdl₁, cdl₁, cll₁, asl₁⟩, x₁, o₁, lsp₁, chz₁, asz₁⟩
  set I₂ : SymCircuitValueInstance :=
    ⟨⟨n₁, s₁, d₁, m₁, gd₂, ls₂, ch₂, acc₂, gdl₂, cdl₂, cll₂, asl₂⟩, x₂, o₁, lsp₂, chz₂, asz₂⟩
  have hbit {k : ℕ} {b₁ b₂ : Bool} (h1 : I₁.encode[k]? = some b₁) (h2 : I₂.encode[k]? = some b₂) :
      b₁ = b₂ := by
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hgd : gd₁ = gd₂ := funext fun g => by
    have hlt {j : ℕ} (hj : j < d₁) : j < gd₁ g ↔ j < gd₂ g := decide_eq_decide.mp <|
      hbit (getElem?_encode_depth I₁ g.isLt hj) (getElem?_encode_depth I₂ g.isLt hj)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Nat.lt_irrefl _ ((hlt (lt_of_lt_of_le h (gdl₂ g))).mpr h)
    · exact Nat.lt_irrefl _ ((hlt (lt_of_lt_of_le h (gdl₁ g))).mp h)
  have hls : ls₁ = ls₂ := funext fun g => by
    by_cases hg0 : gd₁ g = 0
    · have h := hbit (getElem?_encode_leaf I₁ g.isLt (leafCode_lt (ls₁ g)))
        (getElem?_encode_leaf I₂ g.isLt (leafCode_lt (ls₁ g)))
      simp only [I₁, I₂, hg0, hgd ▸ hg0, ↓reduceIte, decide_true] at h
      exact leafCode_injective (of_decide_eq_true h.symm).symm
    · rw [lsp₁ g (by omega), lsp₂ g (hgd ▸ by omega)]
  have hch : ch₁ = ch₂ := funext fun g => by
    by_cases hg0 : gd₁ g = 0
    · rw [chz₁ g hg0, chz₂ g (hgd ▸ hg0)]
    · refine List.ext_getElem? fun p => ?_
      by_cases hp : p < m₁
      · exact Option.ext fun v => by
          simpa only [Option.mem_def] using decide_eq_decide.mp <|
            hbit (getElem?_encode_child I₁ g.isLt hp v.isLt)
              (getElem?_encode_child I₂ g.isLt hp v.isLt)
      · rw [List.getElem?_eq_none ((cll₁ g (by omega)).trans (by omega)),
          List.getElem?_eq_none ((cll₂ g (hgd ▸ by omega)).trans (by omega))]
  have hacc : acc₁ = acc₂ := funext fun g => by
    by_cases hg0 : gd₁ g = 0
    · rw [asz₁ g hg0, asz₂ g (hgd ▸ hg0)]
    · ext a
      by_cases ha : a < m₁ + 1
      · exact decide_eq_decide.mp <|
          hbit (getElem?_encode_accept I₁ g.isLt ha) (getElem?_encode_accept I₂ g.isLt ha)
      · exact iff_of_false
          (fun h => absurd ((asl₁ g (by omega) a h).trans (cll₁ g (by omega))) (by omega))
          (fun h =>
            absurd ((asl₂ g (hgd ▸ by omega) a h).trans (cll₂ g (hgd ▸ by omega))) (by omega))
  have hx : x₁ = x₂ := funext fun i =>
    hbit (getElem?_encode_input I₁ i.isLt) (getElem?_encode_input I₂ i.isLt)
  subst hgd hls hch hacc hx
  rfl

end SymCircuitValueInstance

/-! ### Encoding embedding and bounded-depth language -/

/-- Named binary encoding of `SymCircuitValueInstance` (`1^d 0 1^s 0 1^m 0 1^n 0 1^out 0` header
followed by flat thermometer depth, one-hot leaf, slot-indexed child, accepting-weight, and input
bit arrays). -/
@[expose] def encSymCircuitValue : SymCircuitValueInstance ↪ List Bool :=
  ⟨SymCircuitValueInstance.encode, SymCircuitValueInstance.encode_injective⟩

/-- Bounded-depth normalized symmetric-circuit value language parameterized by logarithmic depth
factor `c : ℕ`: accepts binary words `w` validly encoding a `SymCircuitValueInstance` with
`maxDepth ≤ c * (Nat.log2 w.length + 1)` that evaluates to `true`. -/
@[expose] def symCircuitValueLang (c : ℕ) : Set (List Bool) :=
  {w | ∃ I : SymCircuitValueInstance,
    encSymCircuitValue I = w ∧
    I.circuit.maxDepth ≤ c * (Nat.log2 w.length + 1) ∧
    I.eval = true}

/-- Slice-3C-ready membership characterization for any encoded `SymCircuitValueInstance` satisfying
the logarithmic depth bound. -/
theorem encSymCircuitValue_mem_symCircuitValueLang_iff (c : ℕ) (I : SymCircuitValueInstance)
    (hdepth : I.circuit.maxDepth ≤ c * (Nat.log2 (encSymCircuitValue I).length + 1)) :
    encSymCircuitValue I ∈ symCircuitValueLang c ↔ I.eval = true :=
  ⟨fun ⟨_, hI', _, hev⟩ => encSymCircuitValue.injective hI' ▸ hev, fun hev => ⟨I, rfl, hdepth, hev⟩⟩

/-- Direct membership characterization for any `SymLayerCircuit` (including `majority`, `threshold`,
`modGate q`, `AND`, `OR`, and `NOT` circuits bridged via `SymLayerCircuit.ofExtCircuit`). -/
theorem ofSymLayerCircuit_mem_symCircuitValueLang_iff (c : ℕ) (C : SymLayerCircuit)
    (x : Fin C.numInputs → Bool) (outGate : Fin C.numGates)
    (hdepth : C.maxDepth ≤
      c * (Nat.log2 (encSymCircuitValue (.ofSymLayerCircuit C x outGate)).length + 1)) :
    encSymCircuitValue (.ofSymLayerCircuit C x outGate) ∈ symCircuitValueLang c ↔
      C.evalGate x outGate = true := by
  rw [encSymCircuitValue_mem_symCircuitValueLang_iff c _ hdepth,
    SymCircuitValueInstance.eval_ofSymLayerCircuit]

end Cslib.Complexity
