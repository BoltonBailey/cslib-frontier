/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.TreeEval.Ary.Basic
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import Mathlib.Data.List.GetD

/-!
# Binary Tree-Evaluation reduction for unbounded-fan-in `{NOT, AND, OR, XOR}` circuits

This module provides the binary Tree Evaluation reduction layer following
[SibgatullinWilliams2026] and [Shalunov2025]. It defines
the canonical unbounded-fan-in `{NOT, AND, OR, XOR}` circuit value problem
(`UnboundedXorCircuitValue`, on `UnboundedXorCircuitValueInstance`, using `Unbounded.extSignature`,
`Unbounded.extInterpretation (modGate 2)`, and `Unbounded.encExtCircuit 1`) and reduces evaluating
any `g`-gate circuit on `n` inputs with block width `b ≥ 1` to a height-`≤ g / b` **binary
(`d = 2`)** Tree Evaluation instance of value width `b` (`circuitSubtree`).

## Source → Lean mapping

* **Circuit value problem & encoding**: `UnboundedXorCircuitValueInstance`,
  `UnboundedXorCircuitValue`, and `encUnboundedXorCircuitValue` formalize single-output
  unbounded-fan-in `{NOT, AND, OR, XOR}` circuits (`Unbounded.extSignature` under
  `Unbounded.extInterpretation (modGate 2)`, where `modGate 2` is parity and arity-0 `AND`/`OR`
  encode constants `true`/`false`), paired with an input `BitString n`.
* **De Morgan embedding**: `deMorganToUnboundedXor` embeds canonical fan-in-2 De Morgan operations
  (`Boolean.signature`) into `Unbounded.extSignature` while preserving semantics
  (`preserves_deMorganToUnboundedXor`); `Evaluator` lifts this from `CircuitValueInstance` to
  `UnboundedXorCircuitValueInstance` via `embedDeMorganInstance`.
* **Binary Tree Evaluation reduction**: `circuitSubtree`, `evalBlockStep`, and `nodeCoords`
  realize the `b`-gate block-partition reduction to height-`≤ g / b` binary `TreeEval.Ary.Tree`
  without any fan-in or wire-count bound (`eval_circuitSubtree_output`, `nodeAt_circuitSubtree`).
* **Scope**: the explicit 4-operation streaming interface (`opKindOfNat`,
  `opInit`, `opStep`) and binary-tree indexing are formalization choices supporting the reduction.

## Mathematical construction

Partition the gates `0, …, g - 1` into contiguous blocks `B_j = {j * b, …, j * b + b - 1}`.
Because `AND`, `OR`, and `XOR` (`modGate 2`) are associative and commutative on `Bool` (and `NOT`
reads a single wire), the contribution of inputs and earlier blocks `B_0, …, B_{i-1}` to every gate
in `B_j` compresses to a single bit per gate (`b` bits per block). Define the height-`i` binary
subtree `circuitSubtree n gates x b j i` (`0 ≤ i ≤ j`):
* at `i = 0` (leaf): folds input wires `< n` into each gate of `B_j`, and when `j = 0` completes
  intra-block wires of `B_0`;
* at `i > 0` (internal binary gate): child `0` is `(j, i - 1)` (accumulator `acc_{j, i - 1}`) and
  child `1` is `(i - 1, i - 1)` (completed block values `V_{i - 1}`). The local gate folds all
  wires from `B_{i - 1}` into `acc_{j, i - 1}`, and when `i = j` finishes intra-block wires of
  `B_j` in program order to produce `V_j`.

Consequently, rooting the binary tree at `(g_out / b, g_out / b)` yields a perfect binary tree of
height `g_out / b ≤ g / b` and value length `b` whose root bit `g_out % b` equals the circuit's
output (`eval_circuitSubtree_output`), regardless of gate fan-ins or wire count.

## Main definitions

* `Cslib.Complexity.UnboundedCircuitSpace.UnboundedXorCircuitValueInstance`,
  `UnboundedXorCircuitValue`, `encUnboundedXorCircuitValue`: the unbounded-fan-in
  `{NOT, AND, OR, XOR}` circuit value instance record, problem set, and binary encoding.
* `Cslib.Complexity.UnboundedCircuitSpace.opKindOfNat`, `opInit`, `opStep`: uniform 4-operation
  streaming accumulator interface for `{NOT, AND, OR, XOR}`.
* `Cslib.Complexity.UnboundedCircuitSpace.evalBlockStepList`, `evalBlockStep`: unified one-pass
  local block transition covering both leaf and internal nodes.
* `Cslib.Complexity.UnboundedCircuitSpace.circuitSubtree`, `nodeCoords`: binary Tree Evaluation
  instance and root-to-node coordinate walk.

## Main results

* `Cslib.Complexity.UnboundedCircuitSpace.eval_circuitSubtree_output`: exact root-bit agreement
  with `Circuit.eval (Unbounded.extInterpretation (modGate 2))`.
* `Cslib.Complexity.UnboundedCircuitSpace.nodeAt_circuitSubtree`: exact correspondence between
  `Tree.nodeAt` along a binary path and `nodeCoords`.

## References

* [D. Sibgatullin and R. Williams, *Space-Efficient Simulations Beyond Multitape Turing Machines*,
  ECCC TR26-223, 2026][SibgatullinWilliams2026]
* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*,
  arXiv:2504.20950, 2025][Shalunov2025]
-/

public section

namespace Cslib.Complexity.UnboundedCircuitSpace

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString
open Cslib.TreeEval.Ary
open Turing.MultiTapeTM

/-! ### 1. Canonical `{NOT, AND, OR, XOR}` Circuit Value Problem -/

/-- An instance of **unbounded-fan-in `{NOT, AND, OR, XOR}` circuit value**: an input arity,
a single-output circuit over `Unbounded.extSignature` of that arity, and an input bit-string
of length `arity`. -/
@[ext]
structure UnboundedXorCircuitValueInstance where
  /-- The number of input wires. -/
  arity : ℕ
  /-- The single-output `{NOT, AND, OR, XOR}` circuit on `arity` inputs. -/
  circuit : Circuit Unbounded.extSignature arity 1
  /-- The input bit-string of length `arity`. -/
  input : BitString arity

/-- **Unbounded-fan-in `{NOT, AND, OR, XOR}` circuit value problem**: single-output circuits over
`Unbounded.extSignature` evaluated with `modGate 2` (unbounded-fan-in XOR / parity) paired with an
input of their arity whose output is `true`. -/
@[expose] def UnboundedXorCircuitValue : Set UnboundedXorCircuitValueInstance :=
  {x | x.circuit.eval (Unbounded.extInterpretation (modGate 2)) x.input 0 = true}

/-- Canonical binary encoding of `UnboundedXorCircuitValueInstance`: the framed binary circuit
encoding `Unbounded.encExtCircuit 1` followed by the raw input bit string. -/
@[expose] def encUnboundedXorCircuitValue : UnboundedXorCircuitValueInstance ↪ List Bool :=
  ⟨fun x =>
    encProd (Unbounded.encExtCircuit 1) encBits (⟨x.arity, x.circuit⟩, List.ofFn x.input), by
    rintro ⟨n, c, x⟩ ⟨n', c', x'⟩ h
    obtain ⟨hc, hx⟩ := Prod.ext_iff.1 ((encProd (Unbounded.encExtCircuit 1) encBits).injective h)
    obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.1 hc
    obtain rfl := eq_of_heq hc
    obtain rfl := List.ofFn_injective hx
    rfl⟩

theorem encUnboundedXorCircuitValue_apply (x : UnboundedXorCircuitValueInstance) :
    encUnboundedXorCircuitValue x =
      encProd (Unbounded.encExtCircuit 1) encBits (⟨x.arity, x.circuit⟩, List.ofFn x.input) :=
  rfl

/-- Embedding of fan-in-2 De Morgan circuits (`Boolean.signature`) into unbounded-fan-in
`{NOT, AND, OR, XOR}` circuits (`Unbounded.extSignature`), preserving exact gate count. -/
@[expose] def deMorganToUnboundedXor : Boolean.signature.Hom Unbounded.extSignature :=
  Unbounded.toExt.comp Unbounded.deMorganToUnbounded

instance preserves_deMorganToUnboundedXor :
    deMorganToUnboundedXor.Preserves Boolean.interpretation
      (Unbounded.extInterpretation (modGate 2)) :=
  ⟨fun op x => Unbounded.preserves_deMorganToUnbounded.interpret_eq op x⟩

/-! ### 2. Streaming accumulator semantics for `{NOT, AND, OR, XOR}` -/

/-- Classify an `Unbounded.ExtOp.toNat` code into `0 = NOT`, `1 = AND`, `2 = OR`, `3 = XOR`. -/
@[expose] def opKindOfNat (code : ℕ) : ℕ :=
  if code = 0 then 0 else (code - 1) % 3 + 1

/-- Initial accumulator bit for operation kind `k`: `true` for `AND` (`k = 1`), `false` for
`NOT` (`k = 0`), `OR` (`k = 2`), and `XOR` (`k = 3`). -/
@[expose] def opInit (k : ℕ) : Bool :=
  decide (k = 1)

/-- One streaming fold step combining accumulator `acc` with wire value `bit` under kind `k`. -/
@[expose] def opStep (k : ℕ) (acc bit : Bool) : Bool :=
  if k = 0 then !bit
  else if k = 1 then acc && bit
  else if k = 2 then acc || bit
  else xor acc bit

@[simp] theorem opKindOfNat_not : opKindOfNat (Unbounded.ExtOp.ac .not).toNat = 0 := rfl

@[simp] theorem opKindOfNat_and (m : ℕ) :
    opKindOfNat (Unbounded.ExtOp.ac (.and m)).toNat = 1 := by
  dsimp only [opKindOfNat, Unbounded.ExtOp.toNat]
  split_ifs <;> omega

@[simp] theorem opKindOfNat_or (m : ℕ) :
    opKindOfNat (Unbounded.ExtOp.ac (.or m)).toNat = 2 := by
  dsimp only [opKindOfNat, Unbounded.ExtOp.toNat]
  split_ifs <;> omega

@[simp] theorem opKindOfNat_gate (m : ℕ) :
    opKindOfNat (Unbounded.ExtOp.gate m).toNat = 3 := by
  dsimp only [opKindOfNat, Unbounded.ExtOp.toNat]
  split_ifs <;> omega

private theorem opStep_comm {k : ℕ} (hk : k ≠ 0) (a b₁ b₂ : Bool) :
    opStep k (opStep k a b₁) b₂ = opStep k (opStep k a b₂) b₁ := by
  simp only [opStep, hk, ↓reduceIte]
  split_ifs <;> cases a <;> cases b₁ <;> cases b₂ <;> rfl

/-- Fold a gate's wire list over wires satisfying predicate `pred`. -/
private def evalGateRegion (k : ℕ) (ws : List ℕ) (init : Bool)
    (pred : ℕ → Bool) (val : ℕ → Bool) : Bool :=
  ws.foldl (fun acc w => if pred w then opStep k acc (val w) else acc) init

@[local simp]
private theorem evalGateRegion_nil (k : ℕ) (init : Bool) (pred val : ℕ → Bool) :
    evalGateRegion k [] init pred val = init := rfl

@[local simp]
private theorem evalGateRegion_cons (k : ℕ) (w : ℕ) (rest : List ℕ) (init : Bool)
    (pred val : ℕ → Bool) :
    evalGateRegion k (w :: rest) init pred val =
      evalGateRegion k rest (if pred w then opStep k init (val w) else init) pred val := rfl

private theorem evalGateRegion_opStep_comm {k : ℕ} (hk : k ≠ 0) (ws : List ℕ)
    (init b : Bool) (pred : ℕ → Bool) (val : ℕ → Bool) :
    evalGateRegion k ws (opStep k init b) pred val =
      opStep k (evalGateRegion k ws init pred val) b := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    simp only [evalGateRegion_cons]
    split_ifs
    · rw [opStep_comm hk, ih]
    · exact ih init

private theorem evalGateRegion_union_of_ne_zero {k : ℕ} (hk : k ≠ 0) (ws : List ℕ)
    (init : Bool) (p₁ p₂ : ℕ → Bool) (val : ℕ → Bool)
    (hdisj : ∀ w ∈ ws, ¬ (p₁ w = true ∧ p₂ w = true)) :
    evalGateRegion k ws (evalGateRegion k ws init p₁ val) p₂ val =
      evalGateRegion k ws init (fun w => p₁ w || p₂ w) val := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    have hw := hdisj w List.mem_cons_self
    have hrest : ∀ u ∈ rest, ¬ (p₁ u = true ∧ p₂ u = true) :=
      fun u hu => hdisj u (List.mem_cons_of_mem w hu)
    simp only [evalGateRegion_cons]
    cases h1 : p₁ w <;> cases h2 : p₂ w
    · simpa using ih init hrest
    · simpa [evalGateRegion_opStep_comm hk] using ih (opStep k init (val w)) hrest
    · simpa using ih (opStep k init (val w)) hrest
    · exact absurd ⟨h1, h2⟩ hw

/-- Disjoint regions combine cleanly for every `{NOT, AND, OR, XOR}` gate: folding `p₁` then `p₂`
equals a single pass over `p₁ || p₂`. -/
private theorem evalGateRegion_union (op : Unbounded.ExtOp) (ws : List ℕ)
    (har : ws.length = op.arity) (init : Bool) (p₁ p₂ : ℕ → Bool) (val : ℕ → Bool)
    (hdisj : ∀ w ∈ ws, ¬ (p₁ w = true ∧ p₂ w = true)) :
    evalGateRegion (opKindOfNat op.toNat) ws
      (evalGateRegion (opKindOfNat op.toNat) ws init p₁ val) p₂ val =
      evalGateRegion (opKindOfNat op.toNat) ws init (fun w => p₁ w || p₂ w) val := by
  cases op with
  | ac op' =>
    cases op' with
    | not =>
      rcases ws with _ | ⟨w₀, _ | ⟨_, _⟩⟩
      · cases har
      · have hd := hdisj w₀ List.mem_cons_self
        clear har
        cases h1 : p₁ w₀ <;> cases h2 : p₂ w₀ <;> simp_all
      · cases har
    | and _ | or _ => exact evalGateRegion_union_of_ne_zero (by simp) ws init p₁ p₂ val hdisj
  | gate _ => exact evalGateRegion_union_of_ne_zero (by simp) ws init p₁ p₂ val hdisj

private theorem evalGateRegion_congr {k : ℕ} {ws : List ℕ} {init : Bool}
    {p₁ p₂ : ℕ → Bool} {v₁ v₂ : ℕ → Bool}
    (hp : ∀ w ∈ ws, p₁ w = p₂ w)
    (hv : ∀ w ∈ ws, p₁ w = true → v₁ w = v₂ w) :
    evalGateRegion k ws init p₁ v₁ = evalGateRegion k ws init p₂ v₂ := by
  induction ws generalizing init with
  | nil => rfl
  | cons w rest ih =>
    simp only [evalGateRegion_cons, hp w List.mem_cons_self]
    refine (congrArg (evalGateRegion k rest · p₁ v₁) ?_).trans
      (ih (fun u hu => hp u (List.mem_cons_of_mem w hu))
        (fun u hu => hv u (List.mem_cons_of_mem w hu)))
    split_ifs with h
    · rw [hv w List.mem_cons_self ((hp w List.mem_cons_self).trans h)]
    · rfl

private theorem foldl_bool_hom (op : Bool → Bool → Bool) (val : ℕ → Bool) (f : List ℕ → Bool)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hnil : ∀ a, op a (f []) = a)
    (hcons : ∀ w rest, f (w :: rest) = op (val w) (f rest))
    (ws : List ℕ) (a : Bool) :
    ws.foldl (fun acc w => op acc (val w)) a = op a (f ws) := by
  induction ws generalizing a with
  | nil => simp [hnil]
  | cons w rest ih => simp [ih, hcons, hassoc]

private theorem countP_eq_card_fin (ws : List ℕ) (val : ℕ → Bool) :
    ws.countP val = (Finset.univ.filter fun a : Fin ws.length => val ws[a.val] = true).card := by
  conv_lhs => rw [show ws = List.ofFn fun a : Fin ws.length => ws[a.val] from
    List.ext_getElem (by simp) fun _ _ _ => by simp]
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange ws.length).filter _)]
  congr 1
  ext a
  simp

/-- Folding over all wires of a valid `{NOT, AND, OR, XOR}` gate agrees with
`Unbounded.extInterpretation (modGate 2)`. -/
private theorem evalGateRegion_all_eq_interpretation (op : Unbounded.ExtOp) (ws : List ℕ)
    (har : ws.length = op.arity) (val : ℕ → Bool) :
    evalGateRegion (opKindOfNat op.toNat) ws (opInit (opKindOfNat op.toNat))
      (fun _ => true) val =
      Unbounded.extInterpretation (modGate 2) op
        (fun a => ws[a.val]?.elim false val) := by
  cases op with
  | ac op' =>
    cases op' with
    | not =>
      rcases ws with _ | ⟨w₀, _ | ⟨_, _⟩⟩
      · cases har
      · simp [opInit, opStep]
      · cases har
    | and m =>
      change ws.length = m at har
      cases har
      simp only [evalGateRegion, opKindOfNat_and, opInit, opStep, decide_true, ↓reduceIte,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_and, Fin.is_lt,
        List.getElem?_eq_getElem, Option.elim_some, show (1 : ℕ) ≠ 0 by omega]
      rw [foldl_bool_hom (· && ·) val (·.all val) Bool.and_assoc Bool.and_true
        (fun _ _ => List.all_cons), Bool.true_and, Bool.eq_iff_iff, List.all_eq_true,
        decide_eq_true_iff]
      exact ⟨fun h a => h _ (List.getElem_mem a.isLt),
        fun h w hw => let ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hw; heq ▸ h ⟨i, hi⟩⟩
    | or m =>
      change ws.length = m at har
      cases har
      simp only [evalGateRegion, opKindOfNat_or, opInit, opStep, decide_false,
        Unbounded.extInterpretation_ac, Unbounded.interpretation_or, Fin.is_lt,
        List.getElem?_eq_getElem, Option.elim_some, show ¬ (2 : ℕ) = 0 by omega,
        show ¬ (2 : ℕ) = 1 by omega, ↓reduceIte]
      rw [foldl_bool_hom (· || ·) val (·.any val) Bool.or_assoc Bool.or_false
        (fun _ _ => List.any_cons), Bool.false_or, Bool.eq_iff_iff, List.any_eq_true,
        decide_eq_true_iff]
      exact ⟨fun ⟨w, hw, hvw⟩ =>
          let ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hw; ⟨⟨i, hi⟩, heq ▸ hvw⟩,
        fun ⟨a, ha⟩ => ⟨ws[a.val], List.getElem_mem a.isLt, ha⟩⟩
  | gate m =>
    change ws.length = m at har
    cases har
    simp only [evalGateRegion, opKindOfNat_gate, opInit, opStep, decide_false,
      Unbounded.extInterpretation_gate, modGate, Fin.is_lt, List.getElem?_eq_getElem,
      Option.elim_some, show ¬ (3 : ℕ) = 0 by omega, show ¬ (3 : ℕ) = 1 by omega,
      show ¬ (3 : ℕ) = 2 by omega, ↓reduceIte]
    rw [foldl_bool_hom xor val (fun l => decide (l.countP val % 2 ≠ 0)) Bool.xor_assoc
      (fun _ => by simp) (fun w rest => by
        cases h : val w <;> simp only [List.countP_cons, h, Bool.false_eq_true, ↓reduceIte] <;>
          rcases Nat.mod_two_eq_zero_or_one (rest.countP val) with h2 | h2 <;>
          simp [Nat.add_mod, h2]), Bool.false_xor, countP_eq_card_fin]

/-! ### 3. Unified one-pass block transition and binary `TreeEval` instance -/

/-- Unified one-pass evaluation of gate `j * b + t` within block transition `(j, i)`. -/
@[expose] def evalBlockGate (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (out : List Bool) (t : ℕ) : Bool :=
  if h : j * b + t < gates.length then
    let g := gates[j * b + t]
    let k := opKindOfNat g.1.toNat
    let init := if i = 0 then opInit k else acc t
    g.2.foldl (fun cur w =>
      if i = 0 ∧ w < n then
        opStep k cur (x.getD w false)
      else if 0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b then
        opStep k cur (V (w - (n + (i - 1) * b)))
      else if i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t then
        opStep k cur (out.getD (w - (n + j * b)) false)
      else
        cur) init
  else
    false

/-- Prefix of the block output list after computing the first `len` gates of block `j`. -/
@[expose] def evalBlockPrefix (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (len : ℕ) : List Bool :=
  (List.range len).foldl (fun out t => out ++ [evalBlockGate n gates x b j i acc V out t]) []

theorem evalBlockPrefix_succ (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (len : ℕ) :
    evalBlockPrefix n gates x b j i acc V (len + 1) =
      evalBlockPrefix n gates x b j i acc V len ++
        [evalBlockGate n gates x b j i acc V (evalBlockPrefix n gates x b j i acc V len) len] := by
  simp only [evalBlockPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_evalBlockPrefix (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) (len : ℕ) :
    (evalBlockPrefix n gates x b j i acc V len).length = len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [evalBlockPrefix_succ, ih]

private theorem getD_evalBlockPrefix_of_lt (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) {t len : ℕ} (ht : t < len) :
    (evalBlockPrefix n gates x b j i acc V len).getD t false =
      evalBlockGate n gates x b j i acc V (evalBlockPrefix n gates x b j i acc V t) t := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [evalBlockPrefix_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
    · rw [List.getD_append _ _ _ _ (length_evalBlockPrefix .. ▸ hlt)]
      exact ih hlt
    · rw [List.getD_append_right _ _ _ _ (length_evalBlockPrefix ..).le]
      simp [length_evalBlockPrefix]

/-- Full `b`-bit list produced by unified block transition `(j, i)`. -/
@[expose] def evalBlockStepList (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) : List Bool :=
  evalBlockPrefix n gates x b j i acc V b

/-- Unified `b`-bit block transition function. -/
@[expose] def evalBlockStep (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) (acc V : ℕ → Bool) : Fin b → Bool :=
  fun t => (evalBlockStepList n gates x b j i acc V).getD t.val false

/-- Binary (`d = 2`) gate function at internal node `(j, i)` (`i ≥ 1`). -/
@[expose] def circuitGate (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j i : ℕ) : Cslib.TreeEval.Ary.Gate 2 b :=
  fun children =>
    evalBlockStep n gates x b j i
      (fun t => if h : t < b then children 0 ⟨t, h⟩ else false)
      (fun t => if h : t < b then children 1 ⟨t, h⟩ else false)

/-- Height-`i` binary Tree Evaluation subtree rooted at coordinates `(j, i)` (`i ≤ j`). -/
@[expose] def circuitSubtree (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b : ℕ) : (j i : ℕ) → i ≤ j → Tree 2 b i
  | j, 0, _ =>
    .leaf (evalBlockStep n gates x b j 0 (fun _ => false) (fun _ => false))
  | j, i' + 1, hij =>
    .node (circuitGate n gates x b j (i' + 1)) fun a =>
      if a.val = 0 then circuitSubtree n gates x b j i' (by omega)
      else circuitSubtree n gates x b i' i' le_rfl

/-- Walk a binary path from root `(j_out, j_out)`: child `0` keeps `j` and decrements `i`,
child `1` jumps to `(i - 1, i - 1)`. -/
@[expose] def nodeCoords (j_out : ℕ) (path : List ℕ) : ℕ × ℕ :=
  path.foldl (fun ji c => (if c = 0 then ji.1 else ji.2 - 1, ji.2 - 1)) (j_out, j_out)

/-- Along any valid binary path `path` of length `≤ j_out`, `nodeAt` of the root subtree lands on
the exact leaf or internal gate indexed by `nodeCoords j_out (path.map Fin.val)`. -/
private theorem nodeAt_circuitSubtree_gen (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b : ℕ) :
    ∀ {j i : ℕ} (hij : i ≤ j) (path : List (Fin 2)),
      let ji := (path.map Fin.val).foldl
        (fun p c => (if c = 0 then p.1 else p.2 - 1, p.2 - 1)) (j, i)
      (circuitSubtree n gates x b j i hij).nodeAt path =
        if path.length < i then
          .gate (circuitGate n gates x b ji.1 ji.2)
        else if path.length = i then
          .leaf (evalBlockStep n gates x b ji.1 0 (fun _ => false) (fun _ => false))
        else
          .none := by
  intro j i
  induction i generalizing j with
  | zero =>
    intro hij path
    cases path <;> simp [circuitSubtree, Tree.nodeAt]
  | succ i' ih =>
    intro hij path
    cases path with
    | nil => simp [circuitSubtree]
    | cons a rest =>
      simp only [circuitSubtree, Tree.nodeAt_node_cons, List.map_cons, List.foldl_cons,
        List.length_cons, Nat.add_sub_cancel]
      by_cases ha : a.val = 0
      · simp only [ha, ↓reduceIte]
        simpa only [Nat.succ_lt_succ_iff, Nat.succ.injEq] using ih (j := j) (by omega) rest
      · simp only [ha, ↓reduceIte]
        simpa only [Nat.succ_lt_succ_iff, Nat.succ.injEq] using ih (j := i') le_rfl rest

theorem nodeAt_circuitSubtree (n : ℕ) (gates : List (Unbounded.ExtOp × List ℕ))
    (x : List Bool) (b j_out : ℕ) (path : List (Fin 2)) :
    let ji := nodeCoords j_out (path.map Fin.val)
    (circuitSubtree n gates x b j_out j_out le_rfl).nodeAt path =
      if path.length < j_out then
        .gate (circuitGate n gates x b ji.1 ji.2)
      else if path.length = j_out then
        .leaf (evalBlockStep n gates x b ji.1 0 (fun _ => false) (fun _ => false))
      else
        .none :=
  nodeAt_circuitSubtree_gen n gates x b le_rfl path

/-- Coordinate invariant along any path: `ji.2 = j_out - path.length` and `ji.2 ≤ ji.1 ≤ j_out`. -/
theorem nodeCoords_bounds (j_out : ℕ) (path : List ℕ) :
    (nodeCoords j_out path).2 = j_out - path.length ∧
      (nodeCoords j_out path).2 ≤ (nodeCoords j_out path).1 ∧
      (nodeCoords j_out path).1 ≤ j_out := by
  suffices ∀ (l : List ℕ) (j i : ℕ), i ≤ j → j ≤ j_out →
      let p := l.foldl (fun ji c => (if c = 0 then ji.1 else ji.2 - 1, ji.2 - 1)) (j, i)
      p.2 = i - l.length ∧ p.2 ≤ p.1 ∧ p.1 ≤ j_out from this path j_out j_out le_rfl le_rfl
  intro l
  induction l with
  | nil => exact fun _ _ hij hj => ⟨by simp, hij, hj⟩
  | cons c rest ih =>
    intro j i hij hj
    obtain ⟨h1, h2, h3⟩ := ih (if c = 0 then j else i - 1) (i - 1)
      (by split_ifs <;> omega) (by split_ifs <;> omega)
    exact ⟨by simp only [List.length_cons, List.foldl_cons, h1]; omega, h2, h3⟩

/-! ### 4. Exact correctness of the binary Tree-Evaluation reduction -/

private theorem evalBlockGate_eq_evalGateRegion (n : ℕ)
    (gates : List (Unbounded.ExtOp × List ℕ)) (x : List Bool) (b j i : ℕ)
    (acc V : ℕ → Bool) (out : List Bool) (t : ℕ) (val : ℕ → Bool)
    (hv : j * b + t < gates.length)
    (hval : ∀ w ∈ gates[j * b + t].2,
      (i = 0 ∧ w < n → x.getD w false = val w) ∧
      (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b → V (w - (n + (i - 1) * b)) = val w) ∧
      (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t → out.getD (w - (n + j * b)) false = val w)) :
    evalBlockGate n gates x b j i acc V out t =
      evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
        (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc t)
        (fun w =>
          decide ((i = 0 ∧ w < n) ∨
            (0 < i ∧ n + (i - 1) * b ≤ w ∧ w < n + i * b) ∨
            (i = j ∧ n + j * b ≤ w ∧ w < n + j * b + t)))
        val := by
  simp only [evalBlockGate, hv, ↓reduceDIte, evalGateRegion]
  generalize (if i = 0 then opInit (opKindOfNat gates[j * b + t].1.toNat) else acc t) = a
  generalize gates[j * b + t].2 = ws at hval ⊢
  induction ws generalizing a with
  | nil => rfl
  | cons w rest ih =>
    obtain ⟨h1, h2, h3⟩ := hval w List.mem_cons_self
    simp only [List.foldl_cons]
    refine (congrArg (List.foldl _ · rest) ?_).trans
      (ih _ fun u hu => hval u (List.mem_cons_of_mem w hu))
    split_ifs <;> grind

/-- Unified prefix invariant for `evalBlockPrefix` at any level `i ≤ j`: folds either input wires
(`i = 0`) or block `i - 1` (`0 < i`), and completes intra-block wires whenever `i = j`. -/
private theorem evalBlockPrefix_correct {gates : List (Unbounded.ExtOp × List ℕ)}
    {x : List Bool} {b j i : ℕ} (hij : i ≤ j)
    (hwf : Program.IsCodeFrom Unbounded.extSignature x.length 0 gates)
    (accFn vFn : ℕ → Bool)
    (hacc : 0 < i → ∀ t < b, accFn t =
      if hv : j * b + t < gates.length then
        evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
          (opInit (opKindOfNat gates[j * b + t].1.toNat))
          (fun w => decide (w < x.length + (i - 1) * b))
          (fun w => (evalCode (Unbounded.extInterpretation (modGate 2)) false x gates).getD w false)
      else false)
    (hvFn : 0 < i → ∀ t < b, vFn t =
      if (i - 1) * b + t < gates.length then
        (evalCode (Unbounded.extInterpretation (modGate 2)) false x gates).getD
          (x.length + ((i - 1) * b + t)) false
      else false) :
    let trace := evalCode (Unbounded.extInterpretation (modGate 2)) false x gates
    ∀ (len : ℕ), len ≤ b → ∀ t < len,
      (evalBlockPrefix x.length gates x b j i accFn vFn len).getD t false =
        if hv : j * b + t < gates.length then
          if i < j then
            evalGateRegion (opKindOfNat gates[j * b + t].1.toNat) gates[j * b + t].2
              (opInit (opKindOfNat gates[j * b + t].1.toNat))
              (fun w => decide (w < x.length + i * b))
              (fun w => trace.getD w false)
          else
            trace.getD (x.length + (j * b + t)) false
        else false := by
  intro trace len hlen
  have hmul : 0 < i → i * b = (i - 1) * b + b := by
    cases i <;> simp [Nat.add_mul]
  have hmul2 : i * b ≤ j * b := Nat.mul_le_mul_right b hij
  induction len with
  | zero => exact fun _ ht => by omega
  | succ len ih =>
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | heq
    · rw [evalBlockPrefix_succ, List.getD_append _ _ _ _ (length_evalBlockPrefix .. ▸ hlt)]
      exact ih (by omega) t hlt
    · subst t
      rw [getD_evalBlockPrefix_of_lt _ _ _ _ _ _ _ _ (Nat.lt_succ_self len)]
      by_cases hv : ¬ j * b + len < gates.length
      · simp only [evalBlockGate, hv, ↓reduceDIte]
      replace hv : j * b + len < gates.length := not_not.mp hv
      simp only [hv, ↓reduceDIte]
      have hgate_wf := hwf.getElem (j * b + len) hv
      rw [evalBlockGate_eq_evalGateRegion x.length gates x b j i accFn vFn _ len
        (fun w => trace.getD w false) hv fun w _ =>
          ⟨fun h => (getD_evalCode_of_lt _ _ _ _ h.2).symm,
            fun h => by
              have := hmul h.1
              rw [hvFn h.1 _ (by omega), ite_eq_left (by omega)]
              exact congrArg (trace.getD · false) (by omega),
            fun h => by
              rw [ih (by omega) _ (by omega), dite_eq_left (by omega), ite_eq_right (by omega)]
              exact congrArg (trace.getD · false) (by omega)⟩]
      trans evalGateRegion (opKindOfNat gates[j * b + len].1.toNat) gates[j * b + len].2
        (opInit (opKindOfNat gates[j * b + len].1.toNat))
        (fun w => decide (w < x.length + i * b ∨
          (i = j ∧ x.length + j * b ≤ w ∧ w < x.length + j * b + len)))
        (fun w => trace.getD w false)
      · by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte, Nat.zero_mul, Nat.add_zero]
          exact evalGateRegion_congr (fun w _ => by simp) (fun _ _ _ => rfl)
        · have hipos : 0 < i := Nat.pos_of_ne_zero hi0
          have := hmul hipos
          simp only [hi0, ↓reduceIte, hacc hipos len (by omega), hv, ↓reduceDIte]
          rw [evalGateRegion_union gates[j * b + len].1 gates[j * b + len].2 hgate_wf.1]
          · exact evalGateRegion_congr (fun w _ => by
              simp only [← Bool.decide_or, decide_eq_decide]
              by_cases he : i = j
              · subst he; omega
              · omega) (fun _ _ _ => rfl)
          · exact fun w _ hboth => by
              simp only [decide_eq_true_eq, false_and, false_or] at hboth
              by_cases he : i = j
              · subst he; omega
              · omega
      · split_ifs with hlt_j
        · exact evalGateRegion_congr
            (fun w _ => by simp only [decide_eq_decide]; omega) (fun _ _ _ => rfl)
        · have hij_eq : i = j := by omega
          subst hij_eq
          refine (evalGateRegion_congr (p₂ := fun _ => true)
            (fun w hw => decide_eq_true (by
              have := hgate_wf.2 w hw
              omega))
            (fun _ _ _ => rfl)).trans ?_
          rw [evalGateRegion_all_eq_interpretation _ _ hgate_wf.1,
            getD_evalCode _ _ _ hwf (List.getElem?_eq_getElem hv)]

/-- **Main algebraic correctness of the binary Tree Evaluation reduction**:
for any well-formed `{NOT, AND, OR, XOR}` gate list `gates` on `x.length` inputs and positive
block width `b`, every subtree `(j, i)` (`i ≤ j`) evaluates to:
* for `i < j`: the partial fold `acc_{j, i}` over wires `< x.length + i * b`;
* for `i = j`: the exact `evalCode` gate values of block `j`. -/
private theorem eval_circuitSubtree {gates : List (Unbounded.ExtOp × List ℕ)}
    {x : List Bool} {b : ℕ}
    (hwf : Program.IsCodeFrom Unbounded.extSignature x.length 0 gates) :
    let trace := evalCode (Unbounded.extInterpretation (modGate 2)) false x gates
    ∀ (j i : ℕ) (hij : i ≤ j) (t : Fin b),
      (circuitSubtree x.length gates x b j i hij).eval t =
        if hv : j * b + t.val < gates.length then
          if i < j then
            evalGateRegion (opKindOfNat gates[j * b + t.val].1.toNat) gates[j * b + t.val].2
              (opInit (opKindOfNat gates[j * b + t.val].1.toNat))
              (fun w => decide (w < x.length + i * b))
              (fun w => trace.getD w false)
          else
            trace.getD (x.length + (j * b + t.val)) false
        else false := by
  intro trace j i
  induction i generalizing j with
  | zero =>
    intro hij t
    simpa only [circuitSubtree, Tree.eval_leaf, evalBlockStep, evalBlockStepList] using
      evalBlockPrefix_correct hij hwf (fun _ => false) (fun _ => false)
        (fun h => by omega) (fun h => by omega) b le_rfl t.val t.isLt
  | succ i' ih =>
    intro hij t
    simp only [circuitSubtree, Tree.eval_node, circuitGate, evalBlockStep, evalBlockStepList]
    refine evalBlockPrefix_correct hij hwf _ _
      (fun _ u hu => ?_) (fun _ u hu => ?_) b le_rfl t.val t.isLt
    · simp only [hu, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Nat.add_sub_cancel,
        ih j (by omega) ⟨u, hu⟩, show i' < j by omega]
      rfl
    · simp only [hu, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        ih i' le_rfl ⟨u, hu⟩, lt_self_iff_false]
      split_ifs <;> rfl

/-- **Exact circuit evaluation via binary Tree Evaluation**: whenever the output wire of `c` is a
gate wire `n + g_out`, evaluating the height-`(g_out / b)` binary tree `circuitSubtree` at bit
`g_out % b` equals `c.eval (Unbounded.extInterpretation (modGate 2)) x 0`. -/
theorem eval_circuitSubtree_output {n : ℕ} (c : Circuit Unbounded.extSignature n 1)
    (x : BitString n) {b : ℕ} (hb : 0 < b) {g_out : ℕ}
    (hout : (c.outputs 0).toNat = n + g_out) :
    (circuitSubtree n c.code.1 (List.ofFn x) b (g_out / b) (g_out / b) le_rfl).eval
      ⟨g_out % b, Nat.mod_lt _ hb⟩ =
      c.eval (Unbounded.extInterpretation (modGate 2)) x 0 := by
  have hwf : Program.IsCodeFrom Unbounded.extSignature (List.ofFn x).length 0 c.code.1 := by
    rw [List.length_ofFn, ← Program.isSome_ofCode_iff, Circuit.code, Program.ofCode_code]
    rfl
  have hg_lt : g_out < c.code.1.length := by
    have := (c.outputs 0).toNat_lt
    rw [Circuit.code, Program.length_code]
    omega
  have hev := eval_circuitSubtree hwf (g_out / b) (g_out / b) le_rfl ⟨g_out % b, Nat.mod_lt _ hb⟩
  simp only [List.length_ofFn, Nat.div_add_mod' g_out b, hg_lt, ↓reduceDIte, lt_self_iff_false,
    ↓reduceIte] at hev
  rw [hev, Circuit.eval_eq_getD, hout]

end Cslib.Complexity.UnboundedCircuitSpace
