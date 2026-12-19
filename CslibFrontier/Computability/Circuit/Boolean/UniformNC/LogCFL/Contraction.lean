/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuit
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL.Gadgets

import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Tactic.Linarith

/-!
# Balanced tree-contraction semi-unbounded circuit compiler

Compiles an `R`-round balanced tree-contraction specification (`BalancedContraction.Spec`) on `n`
input bits and `S` vertices (with `sp.start < S`) into an explicit semi-unbounded negation-normal
circuit `acCircuit` over `Unbounded.signature`. A single pair of index functions (`acOpTagArity`,
`acWireAt`) defines both the gate list of `acCircuit` and the slot-level accessors consumed by
`CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL.Inclusions`.

## Main definitions

* `Cslib.Circuits.Boolean.BalancedContraction.Spec`: base truth-table, start-vertex, and
  accepting-vertex specification for balanced tree contraction.
* `Cslib.Circuits.Boolean.BalancedContraction.roundOpTagArity`,
  `Cslib.Circuits.Boolean.BalancedContraction.roundWireAt`,
  `Cslib.Circuits.Boolean.BalancedContraction.acOpTagArity`,
  `Cslib.Circuits.Boolean.BalancedContraction.acWireAt`,
  `Cslib.Circuits.Boolean.BalancedContraction.acNumGates`,
  `Cslib.Circuits.Boolean.BalancedContraction.acMaxSlot`,
  `Cslib.Circuits.Boolean.BalancedContraction.acOutWire`: single-source-of-truth circuit layout.
* `Cslib.Circuits.Boolean.BalancedContraction.acCircuit`: the compiled `Circuit Unbounded.signature
  n 1`.

## Main results

* `Cslib.Circuits.Boolean.BalancedContraction.size_acCircuit`,
  `Cslib.Circuits.Boolean.BalancedContraction.outputs_acCircuit`,
  `Cslib.Circuits.Boolean.BalancedContraction.acCircuit_line_spec`,
  `Cslib.Circuits.Boolean.BalancedContraction.acSlot_bound`: gate count, output wire, per-line
  op/arity/wire specification, and unary-slot width bound.
* `Cslib.Circuits.Boolean.BalancedContraction.depth_acCircuit_le`:
  `(acCircuit n S R sp hstart).depth ≤ 2 * R + 5`.
* `Cslib.Circuits.Boolean.BalancedContraction.eval_acCircuit_eq_true_iff`: exact equivalence with
  `(balancedCircuit ...).Eval .output`.
* `Cslib.Circuits.Boolean.BalancedContraction.isSemiUnboundedNNF_acCircuit`: semi-unbounded
  negation-normal form.
-/

public section

namespace Cslib.Circuits.Boolean.BalancedContraction

open Cslib.Circuits

/-! ### Contraction specification and layout offsets -/

/-- Specification of the base `P₀`, base `Q₀`, start vertex, and accepting-vertex predicate for a
balanced tree-contraction circuit on `n` input bits and `S` vertices. -/
structure Spec where
  /-- Input bit index read by base `P(0, u, v)`. -/
  pQuery : ℕ → ℕ → ℕ
  /-- Truth table of base `P(0, u, v)` as a function of the single bit `x[pQuery u v]`. -/
  pTruth : ℕ → ℕ → Bool → Bool
  /-- First input bit index read by base `Q(0, u, v, x, y)`. -/
  qQuery1 : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Second input bit index read by base `Q(0, u, v, x, y)`. -/
  qQuery2 : ℕ → ℕ → ℕ → ℕ → ℕ
  /-- Truth table of base `Q(0, u, v, x, y)` as a function of `(x[qQuery1], x[qQuery2])`. -/
  qTruth : ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool
  /-- Start vertex index `< S`. -/
  start : ℕ
  /-- Accepting-vertex predicate on `0 ≤ v < S`. -/
  accept : ℕ → Bool

/-- Base-layer gate count (`S²` gates for `P₀` plus `6 * S⁴` gates for `Q₀`). -/
@[expose] def baseSize (S : ℕ) : ℕ := S * S + 6 * ((S * S) * (S * S))

/-- Round-local offset of the `OR` layer for `P(r + 1, u, v)` (`S⁴` `AND` gates precede it). -/
@[expose] def offOrP (S : ℕ) : ℕ := (S * S) * (S * S)

/-- Round-local offset of the `Q`-composition `AND` layer (`S²` `OR` gates for `P` precede it). -/
@[expose] def offQC (S : ℕ) : ℕ := offOrP S + S * S

/-- Round-local offset of the left-`P` `Q`-extension `AND` layer. -/
@[expose] def offQL (S : ℕ) : ℕ := offQC S + offOrP S * (S * S)

/-- Round-local offset of the right-`P` `Q`-extension `AND` layer. -/
@[expose] def offQR (S : ℕ) : ℕ := offQL S + offOrP S * S

/-- Round-local offset of the `OR` layer for `Q(r + 1, u, v, x, y)`. -/
@[expose] def offOrQ (S : ℕ) : ℕ := offQR S + offOrP S * S

/-- Total gates in one balanced contraction round. -/
@[expose] def acRoundSize (S : ℕ) : ℕ := offOrQ S + offOrP S

/-- Gate offset where the `S + 1`-gate output layer begins after `R` rounds. -/
@[expose] def acOutOffset (S R : ℕ) : ℕ := baseSize S + R * acRoundSize S

/-- Total number of gates in `acCircuit`. -/
@[expose] def acNumGates (S R : ℕ) : ℕ := acOutOffset S R + S + 1

/-- Maximum number of `unaryOpSlotChunk` slots per gate of `acCircuit`. -/
@[expose] def acMaxSlot (S : ℕ) : ℕ := 3 * (S * S + 2 * S) + 12

/-- Gate index computing `P(r, u, v)` in `acCircuit`. -/
@[expose] def acPGateIdx (S r u v : ℕ) : ℕ :=
  if r = 0 then u * S + v
  else baseSize S + (r - 1) * acRoundSize S + offOrP S + (u * S + v)

/-- Gate index computing `Q(r, u, v, x, y)` in `acCircuit`. -/
@[expose] def acQGateIdx (S r u v x y : ℕ) : ℕ :=
  if r = 0 then S * S + quadIdx S u v x y * 6 + 5
  else baseSize S + (r - 1) * acRoundSize S + offOrQ S + quadIdx S u v x y

/-- Wire index computing `P(r, u, v)` in `acCircuit`. -/
@[expose] def acPWire (n S r u v : ℕ) : ℕ := n + acPGateIdx S r u v

/-- Wire index computing `Q(r, u, v, x, y)` in `acCircuit`. -/
@[expose] def acQWire (n S r u v x y : ℕ) : ℕ := n + acQGateIdx S r u v x y

/-- Output wire index of `acCircuit`. -/
@[expose] def acOutWire (n S R : ℕ) : ℕ := n + acOutOffset S R + S

@[local grind =] private theorem baseSize_eq (S : ℕ) : baseSize S = S * S + 6 * offOrP S := rfl
@[local grind =] private theorem offQC_eq (S : ℕ) : offQC S = offOrP S + S * S := rfl
@[local grind =] private theorem offQL_eq (S : ℕ) : offQL S = offQC S + offOrP S * (S * S) := rfl
@[local grind =] private theorem offQR_eq (S : ℕ) : offQR S = offQL S + offOrP S * S := rfl
@[local grind =] private theorem offOrQ_eq (S : ℕ) : offOrQ S = offQR S + offOrP S * S := rfl
@[local grind =] private theorem acRoundSize_eq (S : ℕ) : acRoundSize S = offOrQ S + offOrP S := rfl
@[local grind =] private theorem acOutOffset_eq (S R : ℕ) :
    acOutOffset S R = baseSize S + R * acRoundSize S := rfl
@[local grind =] private theorem acNumGates_eq (S R : ℕ) :
    acNumGates S R = acOutOffset S R + S + 1 := rfl
@[local grind =] private theorem acPWire_eq (n S r u v : ℕ) :
    acPWire n S r u v = n + acPGateIdx S r u v := rfl
@[local grind =] private theorem acQWire_eq (n S r u v x y : ℕ) :
    acQWire n S r u v x y = n + acQGateIdx S r u v x y := rfl
@[local grind =] private theorem acOutWire_eq (n S R : ℕ) :
    acOutWire n S R = n + acOutOffset S R + S := rfl

private theorem acPWire_zero (n S u v : ℕ) : acPWire n S 0 u v = n + (u * S + v) := rfl

private theorem acPWire_succ (n S r u v : ℕ) :
    acPWire n S (r + 1) u v =
      n + (baseSize S + r * acRoundSize S + (offOrP S + (u * S + v))) := by
  simp only [acPWire, acPGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, Nat.add_assoc]

private theorem acQWire_zero (n S u v x y : ℕ) :
    acQWire n S 0 u v x y = n + (S * S + quadIdx S u v x y * 6 + 5) := rfl

private theorem acQWire_succ (n S r u v x y : ℕ) :
    acQWire n S (r + 1) u v x y =
      n + (baseSize S + r * acRoundSize S + (offOrQ S + quadIdx S u v x y)) := by
  simp only [acQWire, acQGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, Nat.add_assoc]

private theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < c) (hb : b < d) :
    a * d + b < c * d :=
  Nat.mul_comm d a ▸ Nat.mul_add_lt_mul_of_lt_of_lt ha hb

private theorem div_lt_offOrP {S a b : ℕ} (h : a < offOrP S * b) : a / b < offOrP S :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

private theorem offOrP_pos {S : ℕ} (hS : 1 ≤ S) : 0 < offOrP S :=
  Nat.mul_pos (Nat.mul_pos hS hS) (Nat.mul_pos hS hS)

private theorem quadIdx_lt_offOrP {S u v x y : ℕ}
    (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    quadIdx S u v x y < offOrP S :=
  quadIdx_lt hu hv hx hy

private theorem acPGateIdx_lt_round {S r u v : ℕ} (hu : u < S) (hv : v < S) :
    acPGateIdx S r u v < baseSize S + r * acRoundSize S := by
  have huv := mul_add_lt_mul hu hv
  cases r with
  | zero =>
    simp only [acPGateIdx, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    grind
  | succ r =>
    simp only [acPGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hr : (r + 1) * acRoundSize S = r * acRoundSize S + acRoundSize S := by
      rw [Nat.add_mul, Nat.one_mul]
    grind

private theorem acQGateIdx_lt_round {S r u v x y : ℕ}
    (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    acQGateIdx S r u v x y < baseSize S + r * acRoundSize S := by
  have hq := quadIdx_lt_offOrP hu hv hx hy
  cases r with
  | zero =>
    simp only [acQGateIdx, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
    grind
  | succ r =>
    simp only [acQGateIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hr : (r + 1) * acRoundSize S = r * acRoundSize S + acRoundSize S := by
      rw [Nat.add_mul, Nat.one_mul]
    grind

private theorem ac_round_lt_out {S R r rem : ℕ} (hr : r < R) (hrem : rem < acRoundSize S) :
    baseSize S + r * acRoundSize S + rem < acOutOffset S R := by
  have hstep : (r + 1) * acRoundSize S ≤ R * acRoundSize S := Nat.mul_le_mul_right _ hr
  rw [Nat.add_mul, Nat.one_mul] at hstep
  grind

/-! ### Single-source-of-truth gate specification -/

/-- `(tag, arity)` for round-local gate offset `rem < acRoundSize S`. -/
@[expose] def roundOpTagArity (S rem : ℕ) : ℕ × ℕ :=
  if rem < offOrP S then (1, 2)
  else if rem < offQC S then (2, S * S)
  else if rem < offOrQ S then (1, 2)
  else (2, S * S + S + S)

/-- Incoming wire `wIdx` for round `r`, round-local gate offset `rem < acRoundSize S`. -/
@[expose] def roundWireAt (n S r rem wIdx : ℕ) : ℕ :=
  let rBase := n + baseSize S + r * acRoundSize S
  if rem < offOrP S then
    if wIdx = 0 then
      acQWire n S r (quadU S rem) (quadV S rem) (quadX S rem) (quadY S rem)
    else acPWire n S r (quadX S rem) (quadY S rem)
  else if rem < offQC S then
    rBase + (rem - offOrP S) * (S * S) + wIdx
  else if rem < offQL S then
    let idx := rem - offQC S
    let q := idx / (S * S)
    let ab := idx % (S * S)
    if wIdx = 0 then acQWire n S r (quadU S q) (quadV S q) (ab / S) (ab % S)
    else acQWire n S r (ab / S) (ab % S) (quadX S q) (quadY S q)
  else if rem < offQR S then
    let idx := rem - offQL S
    let q := idx / S
    let w := idx % S
    if wIdx = 0 then acPWire n S r (quadU S q) w
    else acQWire n S r w (quadV S q) (quadX S q) (quadY S q)
  else if rem < offOrQ S then
    let idx := rem - offQR S
    let q := idx / S
    let w := idx % S
    if wIdx = 0 then acQWire n S r (quadU S q) w (quadX S q) (quadY S q)
    else acPWire n S r w (quadV S q)
  else
    let q := rem - offOrQ S
    if wIdx < S * S then rBase + offQC S + q * (S * S) + wIdx
    else if wIdx < S * S + S then rBase + offQL S + q * S + (wIdx - S * S)
    else rBase + offQR S + q * S + (wIdx - (S * S + S))

/-- `(tag, arity)` for gate `i` of `acCircuit`. -/
@[expose] def acOpTagArity (n S R : ℕ) (sp : Spec) (i : ℕ) : ℕ × ℕ :=
  if i < S * S then
    oneBitTagArity n (sp.pQuery (i / S) (i % S))
      (sp.pTruth (i / S) (i % S) false) (sp.pTruth (i / S) (i % S) true)
  else if i < baseSize S then
    let i' := i - S * S
    let q := i' / 6
    let u := quadU S q
    let v := quadV S q
    let x := quadX S q
    let y := quadY S q
    twoBitTagArity n (sp.qQuery1 u v x y) (sp.qQuery2 u v x y)
      (sp.qTruth u v x y false false) (sp.qTruth u v x y false true)
      (sp.qTruth u v x y true false) (sp.qTruth u v x y true true) (i' % 6)
  else if i < acOutOffset S R then
    roundOpTagArity S ((i - baseSize S) % acRoundSize S)
  else
    let j := i - acOutOffset S R
    if j < S then if sp.accept j then (1, 2) else (2, 0) else (2, S)

/-- Incoming wire index `wIdx` for gate `i` of `acCircuit`. -/
@[expose] def acWireAt (n S R : ℕ) (sp : Spec) (i wIdx : ℕ) : ℕ :=
  if i < S * S then
    sp.pQuery (i / S) (i % S)
  else if i < baseSize S then
    let i' := i - S * S
    let q := i' / 6
    let u := quadU S q
    let v := quadV S q
    let x := quadX S q
    let y := quadY S q
    twoBitWireAt n (S * S + q * 6) (sp.qQuery1 u v x y) (sp.qQuery2 u v x y) (i' % 6) wIdx
  else if i < acOutOffset S R then
    let i' := i - baseSize S
    roundWireAt n S (i' / acRoundSize S) (i' % acRoundSize S) wIdx
  else
    let j := i - acOutOffset S R
    if j < S then acPWire n S R sp.start j else n + acOutOffset S R + wIdx

private def acGateCode (n S R : ℕ) (sp : Spec) (i : ℕ) : Unbounded.Op × List ℕ :=
  mkGate (acOpTagArity n S R sp i).1 (acOpTagArity n S R sp i).2 (acWireAt n S R sp i)

private def acGates (n S R : ℕ) (sp : Spec) : List (Unbounded.Op × List ℕ) :=
  (List.range (acNumGates S R)).map (acGateCode n S R sp)

/-! ### Well-formedness, NNF, slot bound, and circuit construction -/

private theorem acOpTagArity_nnf (n S R : ℕ) (sp : Spec) (i : ℕ) :
    isSemiUnbNNFTag n (acOpTagArity n S R sp i).1 (acOpTagArity n S R sp i).2
      (acWireAt n S R sp i) := by
  unfold acOpTagArity acWireAt
  split_ifs
  · exact oneBitTagArity_nnf ..
  · exact twoBitTagArity_nnf ..
  · unfold roundOpTagArity isSemiUnbNNFTag
    split_ifs <;> grind
  · unfold isSemiUnbNNFTag
    grind

/-- Every gate of `acCircuit` fits in `acMaxSlot S` unary-op serialization slots. -/
theorem acSlot_bound (n S R : ℕ) (sp : Spec) (i : ℕ) :
    opNumOfTag (acOpTagArity n S R sp i).1 (acOpTagArity n S R sp i).2 +
      (acOpTagArity n S R sp i).2 + 2 ≤ acMaxSlot S := by
  have har : (acOpTagArity n S R sp i).2 ≤ S * S + 2 * S + 2 := by
    unfold acOpTagArity
    split_ifs
    · exact (oneBitTagArity_arity_le ..).trans (by omega)
    · exact (twoBitTagArity_arity_le ..).trans (by omega)
    · unfold roundOpTagArity
      split_ifs <;> grind
    · grind
  dsimp only [opNumOfTag, acMaxSlot]
  split_ifs <;> omega

private theorem roundWireAt_lt {n S r rem wIdx : ℕ}
    (hrem : rem < acRoundSize S) (hw : wIdx < (roundOpTagArity S rem).2) :
    roundWireAt n S r rem wIdx < n + (baseSize S + r * acRoundSize S + rem) := by
  have hS : 0 < S := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    simp only [acRoundSize, offOrQ, offQR, offQL, offQC, offOrP, mul_zero, add_zero,
      Nat.not_lt_zero] at hrem
  have hpW {u v : ℕ} (hu : u < S) (hv : v < S) :
      acPWire n S r u v < n + (baseSize S + r * acRoundSize S + rem) := by
    have := acPGateIdx_lt_round (r := r) hu hv
    grind
  have hqW {u v x y : ℕ} (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
      acQWire n S r u v x y < n + (baseSize S + r * acRoundSize S + rem) := by
    have := acQGateIdx_lt_round (r := r) hu hv hx hy
    grind
  unfold roundOpTagArity at hw
  unfold roundWireAt
  split_ifs with hr1 hw0 hr2 hr3 hw1 hr4 hw2 hr5 hw3 hw4 hw5
  · exact hqW (quadU_lt hr1) (quadV_lt hS) (quadX_lt hS) (quadY_lt hS)
  · exact hpW (quadX_lt hS) (quadY_lt hS)
  · simp only [hr1, hr2, ↓reduceIte] at hw
    have : (rem - offOrP S) * (S * S) + wIdx < offOrP S :=
      mul_add_lt_mul (show rem - offOrP S < S * S by grind) hw
    grind
  · have hq := div_lt_offOrP (show rem - offQC S < offOrP S * (S * S) by grind)
    have hab : (rem - offQC S) % (S * S) < S * S := Nat.mod_lt _ (Nat.mul_pos hS hS)
    exact hqW (quadU_lt hq) (quadV_lt hS) (Nat.div_lt_of_lt_mul hab) (Nat.mod_lt _ hS)
  · have hab : (rem - offQC S) % (S * S) < S * S := Nat.mod_lt _ (Nat.mul_pos hS hS)
    exact hqW (Nat.div_lt_of_lt_mul hab) (Nat.mod_lt _ hS) (quadX_lt hS) (quadY_lt hS)
  · exact hpW (quadU_lt (div_lt_offOrP (show rem - offQL S < offOrP S * S by grind)))
      (Nat.mod_lt _ hS)
  · exact hqW (Nat.mod_lt _ hS) (quadV_lt hS) (quadX_lt hS) (quadY_lt hS)
  · exact hqW (quadU_lt (div_lt_offOrP (show rem - offQR S < offOrP S * S by grind)))
      (Nat.mod_lt _ hS) (quadX_lt hS) (quadY_lt hS)
  · exact hpW (Nat.mod_lt _ hS) (quadV_lt hS)
  · have := mul_add_lt_mul (show rem - offOrQ S < offOrP S by grind) hw4
    grind
  · have := mul_add_lt_mul (show rem - offOrQ S < offOrP S by grind)
      (show wIdx - S * S < S by omega)
    grind
  · simp only [hr1, hr2, hr5, ↓reduceIte] at hw
    have := mul_add_lt_mul (show rem - offOrQ S < offOrP S by grind)
      (show wIdx - (S * S + S) < S by omega)
    grind

private theorem isCodeFrom_acGates {n S R : ℕ} {sp : Spec} (hstart : sp.start < S) :
    Program.IsCodeFrom Unbounded.signature n 0 (acGates n S R sp) := by
  have hS : 1 ≤ S := by omega
  refine Program.isCodeFrom_of_getElem fun i hi => ?_
  simp only [acGates, List.length_map, List.length_range] at hi
  simp only [acGates, List.getElem_map, List.getElem_range, Nat.add_zero]
  refine mkGate_wf (fun h0 => ((acOpTagArity_nnf n S R sp i).2 h0).1) fun wIdx hw => ?_
  unfold acOpTagArity at hw
  unfold acWireAt
  dsimp only at hw ⊢
  split_ifs at hw ⊢ with h1 h2 h3 hjS
  · exact (oneBit_wire_lt hw).trans_le (Nat.le_add_right n i)
  · have hlt := twoBit_wire_lt (base := S * S + (i - S * S) / 6 * 6) hw
    have := Nat.div_add_mod (i - S * S) 6
    omega
  · have hrs : 0 < acRoundSize S := by
      have := offOrP_pos hS
      grind
    have hlt := roundWireAt_lt (n := n) (r := (i - baseSize S) / acRoundSize S)
      (Nat.mod_lt _ hrs) hw
    have hdiv : (i - baseSize S) / acRoundSize S * acRoundSize S +
        (i - baseSize S) % acRoundSize S = i - baseSize S := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (i - baseSize S) (acRoundSize S)
    omega
  · have := acPGateIdx_lt_round (r := R) hstart hjS
    grind
  · grind
  · grind

/-- The compiled semi-unbounded NNF balanced tree-contraction circuit on `n` input bits, `S`
vertices (with `sp.start < S`), and `R` contraction rounds. -/
def acCircuit (n S R : ℕ) (sp : Spec) (hstart : sp.start < S) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.ofCode n 1 (acGates n S R sp, [acOutWire n S R])).get <| by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨isCodeFrom_acGates hstart, rfl, fun w hw => ?_⟩
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [acGates, List.length_map, List.length_range]
    grind

private theorem code_acCircuit (n S R : ℕ) (sp : Spec) (hstart : sp.start < S) :
    (acCircuit n S R sp hstart).code = (acGates n S R sp, [acOutWire n S R]) :=
  Circuit.code_of_ofCode_eq_some (Option.some_get _).symm

/-- `acCircuit` has exactly `acNumGates S R` gates. -/
theorem size_acCircuit (n S R : ℕ) (sp : Spec) (hstart : sp.start < S) :
    (acCircuit n S R sp hstart).size = acNumGates S R := by
  rw [← Circuit.length_code_fst, code_acCircuit]
  simp only [acGates, List.length_map, List.length_range]

/-- The output wire of `acCircuit` has wire number `acOutWire n S R`. -/
theorem outputs_acCircuit (n S R : ℕ) (sp : Spec) (hstart : sp.start < S) :
    ((acCircuit n S R sp hstart).outputs 0).toNat = acOutWire n S R := by
  have h := congrArg Prod.snd (code_acCircuit n S R sp hstart)
  simp only [Circuit.code, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.cons.injEq,
    and_true] at h
  exact h

private theorem getElem?_acGates {n S R : ℕ} {sp : Spec} {i : ℕ} (hi : i < acNumGates S R) :
    (acGates n S R sp)[i]? = some (acGateCode n S R sp i) := by
  simp only [acGates, List.getElem?_map, List.getElem?_range hi, Option.map_some]

/-- Exact operation, arity, and wire-number specification for every gate line of `acCircuit`. -/
theorem acCircuit_line_spec (n S R : ℕ) (sp : Spec) (hstart : sp.start < S)
    (g : Fin (acCircuit n S R sp hstart).size) :
    let p := acOpTagArity n S R sp g.val
    ((acCircuit n S R sp hstart).program.lines g).op = opOfTag p.1 p.2 ∧
    Unbounded.signature.Arity ((acCircuit n S R sp hstart).program.lines g).op = p.2 ∧
    ∀ j : Fin (Unbounded.signature.Arity ((acCircuit n S R sp hstart).program.lines g).op),
      (((acCircuit n S R sp hstart).program.lines g).wires j).toNat =
        acWireAt n S R sp g.val j.val := by
  have hline : ((acCircuit n S R sp hstart).program.lines g).code =
      acGateCode n S R sp g.val := by
    have hget : (acCircuit n S R sp hstart).code.1[g.val]? = some (acGateCode n S R sp g.val) :=
      (congrArg Prod.fst (code_acCircuit n S R sp hstart)) ▸
        getElem?_acGates (size_acCircuit n S R sp hstart ▸ g.isLt)
    rw [Circuit.code, Program.code_eq_ofFn_lines, List.getElem?_ofFn] at hget
    simp only [g.isLt, ↓reduceDIte, Option.some.injEq] at hget
    exact hget
  have hop : ((acCircuit n S R sp hstart).program.lines g).op =
      opOfTag (acOpTagArity n S R sp g.val).1 (acOpTagArity n S R sp g.val).2 :=
    congrArg Prod.fst hline
  have har : Unbounded.signature.Arity ((acCircuit n S R sp hstart).program.lines g).op =
      (acOpTagArity n S R sp g.val).2 := by
    rw [hop]
    exact arity_opOfTag (fun h0 => ((acOpTagArity_nnf n S R sp g.val).2 h0).1)
  refine ⟨hop, har, fun j => ?_⟩
  have hget := congrArg (fun l => l[j.val]?) (congrArg Prod.snd hline)
  have hj : j.val < (acOpTagArity n S R sp g.val).2 := har ▸ j.isLt
  simp only [Line.code, acGateCode, mkGate, List.getElem?_ofFn, j.isLt, ↓reduceDIte,
    List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hget
  exact hget

/-- Every gate of `acCircuit` is semi-unbounded (`and` arity `≤ 2`) and in negation-normal form
(`.not` gates read input wires directly). -/
theorem isSemiUnboundedNNF_acCircuit (n S R : ℕ) (sp : Spec) (hstart : sp.start < S)
    (k : Fin (acCircuit n S R sp hstart).size) :
    match ((acCircuit n S R sp hstart).program.lines k).op with
    | .and m => m ≤ 2
    | .not => ∀ a, ∃ i : Fin n, ((acCircuit n S R sp hstart).program.lines k).wires a = .input i
    | .or _ => True := by
  obtain ⟨hop, _, hwire⟩ := acCircuit_line_spec n S R sp hstart k
  obtain ⟨hAnd, hNot⟩ := acOpTagArity_nnf n S R sp k.val
  generalize ((acCircuit n S R sp hstart).program.lines k) = line at hop hwire ⊢
  rcases line with ⟨op, wires⟩
  dsimp only at hop hwire ⊢
  cases op with
  | or _ => trivial
  | and m =>
    unfold opOfTag at hop
    by_cases h0 : (acOpTagArity n S R sp k.val).1 = 0
    · simp only [h0, ↓reduceIte] at hop
      cases hop
    · by_cases h1 : (acOpTagArity n S R sp k.val).1 = 1
      · simp only [h1, ↓reduceIte] at hop
        injection hop with hm
        exact hm ▸ hAnd h1
      · simp only [h0, h1, ↓reduceIte] at hop
        cases hop
  | not =>
    unfold opOfTag at hop
    by_cases h0 : (acOpTagArity n S R sp k.val).1 = 0
    · intro a
      have hwlt : (wires a).toNat < n := by
        rw [hwire a, Nat.lt_one_iff.mp a.isLt]
        exact (hNot h0).2
      cases hw : wires a with
      | input i => exact ⟨i, rfl⟩
      | gate g =>
        rw [hw, Wire.toNat_gate] at hwlt
        omega
    · by_cases h1 : (acOpTagArity n S R sp k.val).1 = 1 <;>
        simp only [h0, h1, ↓reduceIte] at hop <;> cases hop

/-! ### Region lookup lemmas for `acGates` -/

private theorem getElem?_acGates_baseP {n S R : ℕ} {sp : Spec} {u v : ℕ} (hu : u < S) (hv : v < S) :
    (acGates n S R sp)[u * S + v]? =
      some (mkGate (oneBitTagArity n (sp.pQuery u v) (sp.pTruth u v false) (sp.pTruth u v true)).1
        (oneBitTagArity n (sp.pQuery u v) (sp.pTruth u v false) (sp.pTruth u v true)).2
        fun _ => sp.pQuery u v) := by
  have hlt := mul_add_lt_mul hu hv
  rw [getElem?_acGates (by grind)]
  unfold acGateCode acOpTagArity acWireAt
  simp only [hlt, ↓reduceIte, Nat.mul_add_div_of_lt _ hv, Nat.mul_add_mod_of_lt hv]

private theorem getElem?_acGates_baseQ {n S R : ℕ} {sp : Spec} {u v x y off : ℕ}
    (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) (hoff : off < 6) :
    (acGates n S R sp)[S * S + quadIdx S u v x y * 6 + off]? =
      some (mkGate
        (twoBitTagArity n (sp.qQuery1 u v x y) (sp.qQuery2 u v x y)
          (sp.qTruth u v x y false false) (sp.qTruth u v x y false true)
          (sp.qTruth u v x y true false) (sp.qTruth u v x y true true) off).1
        (twoBitTagArity n (sp.qQuery1 u v x y) (sp.qQuery2 u v x y)
          (sp.qTruth u v x y false false) (sp.qTruth u v x y false true)
          (sp.qTruth u v x y true false) (sp.qTruth u v x y true true) off).2
        (twoBitWireAt n (S * S + quadIdx S u v x y * 6)
          (sp.qQuery1 u v x y) (sp.qQuery2 u v x y) off)) := by
  have hq := quadIdx_lt_offOrP hu hv hx hy
  have hsub : S * S + quadIdx S u v x y * 6 + off - S * S = quadIdx S u v x y * 6 + off := by omega
  rw [getElem?_acGates (by grind)]
  unfold acGateCode acOpTagArity acWireAt
  simp only [show ¬ S * S + quadIdx S u v x y * 6 + off < S * S by omega,
    show S * S + quadIdx S u v x y * 6 + off < baseSize S by grind, ↓reduceIte, hsub,
    Nat.mul_add_div_of_lt _ hoff, Nat.mul_add_mod_of_lt hoff,
    quadU_quadIdx hv hx hy, quadV_quadIdx hv hx hy, quadX_quadIdx hx hy, quadY_quadIdx hy]

private theorem getElem?_acGates_round {n S R r rem : ℕ} {sp : Spec}
    (hr : r < R) (hrem : rem < acRoundSize S) :
    (acGates n S R sp)[baseSize S + r * acRoundSize S + rem]? =
      some (mkGate (roundOpTagArity S rem).1 (roundOpTagArity S rem).2
        (roundWireAt n S r rem)) := by
  have hlt := ac_round_lt_out hr hrem
  have hsub : baseSize S + r * acRoundSize S + rem - baseSize S = r * acRoundSize S + rem := by
    omega
  rw [getElem?_acGates (by grind)]
  unfold acGateCode acOpTagArity acWireAt
  simp only [show ¬ baseSize S + r * acRoundSize S + rem < S * S by grind,
    show ¬ baseSize S + r * acRoundSize S + rem < baseSize S by omega, hlt, ↓reduceIte, hsub,
    Nat.mul_add_div_of_lt _ hrem, Nat.mul_add_mod_of_lt hrem]

private theorem getElem?_acGates_andP {n S R : ℕ} {sp : Spec} {r u v j : ℕ}
    (hr : r < R) (hu : u < S) (hv : v < S) (hj : j < S * S) :
    (acGates n S R sp)[baseSize S + r * acRoundSize S + ((u * S + v) * (S * S) + j)]? =
      some (mkGate 1 2 fun wIdx =>
        if wIdx = 0 then acQWire n S r u v (j / S) (j % S)
        else acPWire n S r (j / S) (j % S)) := by
  have hS : 0 < S := by omega
  have hrem : (u * S + v) * (S * S) + j < offOrP S := mul_add_lt_mul (mul_add_lt_mul hu hv) hj
  have hqeq : (u * S + v) * (S * S) + j = quadIdx S u v (j / S) (j % S) := by
    have hdiv := Nat.div_add_mod j S
    rw [Nat.mul_comm] at hdiv
    dsimp only [quadIdx]
    nlinarith
  rw [getElem?_acGates_round hr (by grind)]
  unfold roundOpTagArity roundWireAt
  simp only [hrem, ↓reduceIte]
  simp only [hqeq,
    quadU_quadIdx hv (Nat.div_lt_of_lt_mul hj) (Nat.mod_lt _ hS),
    quadV_quadIdx hv (Nat.div_lt_of_lt_mul hj) (Nat.mod_lt _ hS),
    quadX_quadIdx (Nat.div_lt_of_lt_mul hj) (Nat.mod_lt _ hS),
    quadY_quadIdx (Nat.mod_lt _ hS)]

private theorem getElem?_acGates_orP {n S R : ℕ} {sp : Spec} {r u v : ℕ}
    (hr : r < R) (hu : u < S) (hv : v < S) :
    (acGates n S R sp)[baseSize S + r * acRoundSize S + (offOrP S + (u * S + v))]? =
      some (mkGate 2 (S * S) fun j =>
        n + baseSize S + r * acRoundSize S + (u * S + v) * (S * S) + j) := by
  have huv := mul_add_lt_mul hu hv
  rw [getElem?_acGates_round hr (by grind)]
  unfold roundOpTagArity roundWireAt
  simp only [show ¬ offOrP S + (u * S + v) < offOrP S by omega,
    show offOrP S + (u * S + v) < offQC S by grind, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem getElem?_acGates_andQC {n S R : ℕ} {sp : Spec} {r u v x y j : ℕ}
    (hr : r < R) (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) (hj : j < S * S) :
    (acGates n S R sp)[baseSize S + r * acRoundSize S +
        (offQC S + (quadIdx S u v x y * (S * S) + j))]? =
      some (mkGate 1 2 fun wIdx =>
        if wIdx = 0 then acQWire n S r u v (j / S) (j % S)
        else acQWire n S r (j / S) (j % S) x y) := by
  set d := quadIdx S u v x y * (S * S) + j
  have hlt : d < offOrP S * (S * S) := mul_add_lt_mul (quadIdx_lt_offOrP hu hv hx hy) hj
  rw [getElem?_acGates_round hr (by grind)]
  unfold roundOpTagArity roundWireAt
  simp only [show ¬ offQC S + d < offOrP S by grind, show ¬ offQC S + d < offQC S by omega,
    show offQC S + d < offQL S by grind, show offQC S + d < offOrQ S by grind,
    ↓reduceIte, Nat.add_sub_cancel_left, d, Nat.mul_add_div_of_lt _ hj, Nat.mul_add_mod_of_lt hj,
    quadU_quadIdx hv hx hy, quadV_quadIdx hv hx hy, quadX_quadIdx hx hy, quadY_quadIdx hy]

private theorem getElem?_acGates_andQL {n S R : ℕ} {sp : Spec} {r u v x y w : ℕ}
    (hr : r < R) (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) (hw : w < S) :
    (acGates n S R sp)[baseSize S + r * acRoundSize S +
        (offQL S + (quadIdx S u v x y * S + w))]? =
      some (mkGate 1 2 fun wIdx =>
        if wIdx = 0 then acPWire n S r u w else acQWire n S r w v x y) := by
  set d := quadIdx S u v x y * S + w
  have hlt : d < offOrP S * S := mul_add_lt_mul (quadIdx_lt_offOrP hu hv hx hy) hw
  rw [getElem?_acGates_round hr (by grind)]
  unfold roundOpTagArity roundWireAt
  simp only [show ¬ offQL S + d < offOrP S by grind, show ¬ offQL S + d < offQC S by grind,
    show ¬ offQL S + d < offQL S by omega, show offQL S + d < offQR S by grind,
    show offQL S + d < offOrQ S by grind, ↓reduceIte, Nat.add_sub_cancel_left, d,
    Nat.mul_add_div_of_lt _ hw, Nat.mul_add_mod_of_lt hw,
    quadU_quadIdx hv hx hy, quadV_quadIdx hv hx hy, quadX_quadIdx hx hy, quadY_quadIdx hy]

private theorem getElem?_acGates_andQR {n S R : ℕ} {sp : Spec} {r u v x y w : ℕ}
    (hr : r < R) (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) (hw : w < S) :
    (acGates n S R sp)[baseSize S + r * acRoundSize S +
        (offQR S + (quadIdx S u v x y * S + w))]? =
      some (mkGate 1 2 fun wIdx =>
        if wIdx = 0 then acQWire n S r u w x y else acPWire n S r w v) := by
  set d := quadIdx S u v x y * S + w
  have hlt : d < offOrP S * S := mul_add_lt_mul (quadIdx_lt_offOrP hu hv hx hy) hw
  rw [getElem?_acGates_round hr (by grind)]
  unfold roundOpTagArity roundWireAt
  simp only [show ¬ offQR S + d < offOrP S by grind, show ¬ offQR S + d < offQC S by grind,
    show ¬ offQR S + d < offQL S by grind, show ¬ offQR S + d < offQR S by omega,
    show offQR S + d < offOrQ S by grind, ↓reduceIte, Nat.add_sub_cancel_left, d,
    Nat.mul_add_div_of_lt _ hw, Nat.mul_add_mod_of_lt hw,
    quadU_quadIdx hv hx hy, quadV_quadIdx hv hx hy, quadX_quadIdx hx hy, quadY_quadIdx hy]

private theorem getElem?_acGates_orQ {n S R : ℕ} {sp : Spec} {r u v x y : ℕ}
    (hr : r < R) (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    let q := quadIdx S u v x y
    let rBase := n + baseSize S + r * acRoundSize S
    (acGates n S R sp)[baseSize S + r * acRoundSize S + (offOrQ S + q)]? =
      some (mkGate 2 (S * S + S + S) fun wIdx =>
        if wIdx < S * S then rBase + offQC S + q * (S * S) + wIdx
        else if wIdx < S * S + S then rBase + offQL S + q * S + (wIdx - S * S)
        else rBase + offQR S + q * S + (wIdx - (S * S + S))) := by
  intro q rBase
  have hq : q < offOrP S := quadIdx_lt_offOrP hu hv hx hy
  rw [getElem?_acGates_round hr (by grind)]
  unfold roundOpTagArity roundWireAt
  simp only [show ¬ offOrQ S + q < offOrP S by grind,
    show ¬ offOrQ S + q < offQC S by grind, show ¬ offOrQ S + q < offQL S by grind,
    show ¬ offOrQ S + q < offQR S by grind, show ¬ offOrQ S + q < offOrQ S by omega,
    ↓reduceIte, Nat.add_sub_cancel_left, q, rBase]

private theorem getElem?_acGates_andAcc {n S R : ℕ} {sp : Spec} {v : ℕ} (hv : v < S) :
    (acGates n S R sp)[acOutOffset S R + v]? =
      some (mkGate (if sp.accept v then 1 else 2) (if sp.accept v then 2 else 0)
        fun _ => acPWire n S R sp.start v) := by
  rw [getElem?_acGates (by grind)]
  unfold acGateCode acOpTagArity acWireAt
  simp only [show ¬ acOutOffset S R + v < S * S by grind,
    show ¬ acOutOffset S R + v < baseSize S by grind,
    show ¬ acOutOffset S R + v < acOutOffset S R by omega,
    ↓reduceIte, Nat.add_sub_cancel_left, hv]
  cases sp.accept v <;> rfl

private theorem getElem?_acGates_out {n S R : ℕ} {sp : Spec} :
    (acGates n S R sp)[acOutOffset S R + S]? =
      some (mkGate 2 S fun v => n + acOutOffset S R + v) := by
  rw [getElem?_acGates (by grind)]
  unfold acGateCode acOpTagArity acWireAt
  simp only [show ¬ acOutOffset S R + S < S * S by grind,
    show ¬ acOutOffset S R + S < baseSize S by grind,
    show ¬ acOutOffset S R + S < acOutOffset S R by omega,
    ↓reduceIte, Nat.add_sub_cancel_left, lt_irrefl]

/-! ### Depth bound (`≤ 2 * R + 5`) -/

private theorem depth_acRound_le {n S R : ℕ} {sp : Spec} (hstart : sp.start < S) :
    let wd := evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
      (List.replicate n 0) (acGates n S R sp)
    ∀ r ≤ R,
      (∀ u < S, ∀ v < S, wd.getD (acPWire n S r u v) 0 ≤ 2 * r + 3) ∧
      (∀ u < S, ∀ v < S, ∀ x < S, ∀ y < S, wd.getD (acQWire n S r u v x y) 0 ≤ 2 * r + 3) := by
  intro wd r hr
  have hS : 0 < S := by omega
  have hwf := isCodeFrom_acGates (n := n) (R := R) (sp := sp) hstart
  have hand2 {idx D : ℕ} {w : ℕ → ℕ} (hg : (acGates n S R sp)[idx]? = some (mkGate 1 2 w))
      (h0 : wd.getD (w 0) 0 ≤ D) (h1 : wd.getD (w 1) 0 ≤ D) : wd.getD (n + idx) 0 ≤ D + 1 :=
    wireDepthsCode_mkGate_le hwf hg fun j hj => by
      rcases j with _ | _ | j
      · exact h0
      · exact h1
      · omega
  induction r with
  | zero =>
    exact ⟨fun u hu v hv => (depth_oneBit_le hwf (getElem?_acGates_baseP hu hv)).trans (by decide),
      fun u hu v hv x hx y hy =>
        depth_twoBit_le hwf fun off hoff => getElem?_acGates_baseQ hu hv hx hy hoff⟩
  | succ r ih =>
    obtain ⟨ihP, ihQ⟩ := ih (Nat.le_of_succ_le hr)
    refine ⟨fun u hu v hv => ?_, fun u hu v hv x hx y hy => ?_⟩
    · rw [acPWire_succ]
      exact (wireDepthsCode_mkGate_le (D := 2 * r + 4) hwf (getElem?_acGates_orP hr hu hv)
        fun j hj => by
          simpa only [Nat.add_assoc] using hand2 (getElem?_acGates_andP hr hu hv hj)
            (ihQ u hu v hv (j / S) (Nat.div_lt_of_lt_mul hj) (j % S) (Nat.mod_lt _ hS))
            (ihP (j / S) (Nat.div_lt_of_lt_mul hj) (j % S) (Nat.mod_lt _ hS))).trans (by omega)
    · rw [acQWire_succ]
      exact (wireDepthsCode_mkGate_le (D := 2 * r + 4) hwf (getElem?_acGates_orQ hr hu hv hx hy)
        fun j hj => by
          split_ifs with hj1 hj2
          · simpa only [Nat.add_assoc] using hand2 (getElem?_acGates_andQC hr hu hv hx hy hj1)
              (ihQ u hu v hv (j / S) (Nat.div_lt_of_lt_mul hj1) (j % S) (Nat.mod_lt _ hS))
              (ihQ (j / S) (Nat.div_lt_of_lt_mul hj1) (j % S) (Nat.mod_lt _ hS) x hx y hy)
          · have hw : j - S * S < S := by omega
            simpa only [Nat.add_assoc] using hand2 (getElem?_acGates_andQL hr hu hv hx hy hw)
              (ihP u hu (j - S * S) hw) (ihQ (j - S * S) hw v hv x hx y hy)
          · have hw : j - (S * S + S) < S := by omega
            simpa only [Nat.add_assoc] using hand2 (getElem?_acGates_andQR hr hu hv hx hy hw)
              (ihQ u hu (j - (S * S + S)) hw x hx y hy) (ihP (j - (S * S + S)) hw v hv)).trans
        (by omega)

/-- `acCircuit` has depth at most `2 * R + 5`. -/
theorem depth_acCircuit_le (n S R : ℕ) (sp : Spec) (hstart : sp.start < S) :
    (acCircuit n S R sp hstart).depth ≤ 2 * R + 5 := by
  rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
  intro j
  rw [Fin.eq_zero j, ← Circuit.getD_evalCode_depthInterpretation, outputs_acCircuit,
    congrArg Prod.fst (code_acCircuit n S R sp hstart)]
  have hwf := isCodeFrom_acGates (n := n) (R := R) (sp := sp) hstart
  have hP := (depth_acRound_le (n := n) (sp := sp) hstart R le_rfl).1
  have hout := wireDepthsCode_mkGate_le (D := 2 * R + 4) hwf getElem?_acGates_out fun v hv => by
    have hget := getElem?_acGates_andAcc (n := n) (R := R) (sp := sp) hv
    cases hacc : sp.accept v
    · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hget
      simpa only [Nat.add_assoc] using
        wireDepthsCode_mkGate_le (D := 2 * R + 3) hwf hget fun _ hj => by omega
    · simp only [hacc, ↓reduceIte] at hget
      simpa only [Nat.add_assoc] using
        wireDepthsCode_mkGate_le (D := 2 * R + 3) hwf hget fun _ _ => hP sp.start hstart v hv
  simpa only [acOutWire, Nat.add_assoc] using hout

/-! ### Exact equivalence with `balancedCircuit` -/

private theorem balancedCircuit_eval_andTrue {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R : ℕ} :
    (balancedCircuit st acc stay pp R).Eval .andTrue := by
  rw [(balancedCircuit st acc stay pp R).eval_andUnary rfl,
    (balancedCircuit st acc stay pp R).eval_leaf rfl]

private theorem balancedCircuit_eval_orP_zero {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R : ℕ} (u v : V) :
    (balancedCircuit st acc stay pp R).Eval (.orP ⟨0, Nat.succ_pos R⟩ u v) ↔
      u = v ∨ stay u v := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  refine ⟨fun ⟨c, hch, _⟩ => ?_, fun h => ⟨.andTrue, h, balancedCircuit_eval_andTrue⟩⟩
  cases c <;> simp only [balancedCircuit, BalancedGate.orChild] at hch
  exact hch

private theorem balancedCircuit_eval_orQ_zero {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R : ℕ} (u v x y : V) :
    (balancedCircuit st acc stay pp R).Eval (.orQ ⟨0, Nat.succ_pos R⟩ u v x y) ↔
      (u = x ∧ v = y) ∨ pp u x y v := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  refine ⟨fun ⟨c, hch, _⟩ => ?_, fun h => ⟨.andTrue, h, balancedCircuit_eval_andTrue⟩⟩
  cases c <;> simp only [balancedCircuit, BalancedGate.orChild] at hch
  exact hch

private theorem balancedCircuit_eval_orP_succ {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R r : ℕ} (hr : r + 1 < R + 1) (u v : V) :
    (balancedCircuit st acc stay pp R).Eval (.orP ⟨r + 1, hr⟩ u v) ↔
      ∃ x y,
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ u v x y) ∧
        (balancedCircuit st acc stay pp R).Eval (.orP ⟨r, by omega⟩ x y) := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  refine ⟨fun ⟨c, hch, hev⟩ => ?_, fun ⟨x, y, hq, hp⟩ => ⟨.andPPlug ⟨r, by omega⟩ u v x y,
    ⟨rfl, rfl, rfl⟩, ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mpr ⟨hq, hp⟩⟩⟩
  cases c <;> simp only [balancedCircuit, BalancedGate.orChild] at hch
  rename_i r' _ _ x y
  rcases hch with ⟨hr', rfl, rfl⟩
  exact ⟨x, y, by simpa only [show r'.castSucc = ⟨r, by omega⟩ from Fin.ext hr'] using
    ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mp hev⟩

private theorem balancedCircuit_eval_orQ_succ {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R r : ℕ} (hr : r + 1 < R + 1)
    (u v x y : V) :
    (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r + 1, hr⟩ u v x y) ↔
      (∃ a b,
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ u v a b) ∧
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ a b x y)) ∨
      (∃ w,
        (balancedCircuit st acc stay pp R).Eval (.orP ⟨r, by omega⟩ u w) ∧
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ w v x y)) ∨
      (∃ w,
        (balancedCircuit st acc stay pp R).Eval (.orQ ⟨r, by omega⟩ u w x y) ∧
        (balancedCircuit st acc stay pp R).Eval (.orP ⟨r, by omega⟩ w v)) := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  constructor
  · rintro ⟨c, hch, hev⟩
    cases c <;> simp only [balancedCircuit, BalancedGate.orChild] at hch
    all_goals
      rcases hch with ⟨hr', rfl, rfl, rfl, rfl⟩
      have hbin := ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mp hev
      rw [show (_ : Fin R).castSucc = ⟨r, by omega⟩ from Fin.ext hr'] at hbin
    · exact Or.inl ⟨_, _, hbin⟩
    · exact Or.inr (Or.inl ⟨_, hbin⟩)
    · exact Or.inr (Or.inr ⟨_, hbin⟩)
  · rintro (⟨a, b, h⟩ | ⟨w, h⟩ | ⟨w, h⟩)
    · exact ⟨.andQComp ⟨r, by omega⟩ u v a b x y, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mpr h⟩
    · exact ⟨.andQLeft ⟨r, by omega⟩ u w v x y, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mpr h⟩
    · exact ⟨.andQRight ⟨r, by omega⟩ u w v x y, ⟨rfl, rfl, rfl, rfl, rfl⟩,
        ((balancedCircuit st acc stay pp R).eval_andBinary rfl).mpr h⟩

private theorem balancedCircuit_eval_output_iff {V : Type*} {st : V} {acc : V → Prop}
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {R : ℕ} :
    (balancedCircuit st acc stay pp R).Eval .output ↔
      ∃ v, acc v ∧ (balancedCircuit st acc stay pp R).Eval (.orP (Fin.last R) st v) := by
  rw [(balancedCircuit st acc stay pp R).eval_or rfl]
  refine ⟨fun ⟨c, hch, hev⟩ => ?_, fun ⟨v, hacc, hp⟩ =>
    ⟨.andAccept v, hacc, ((balancedCircuit st acc stay pp R).eval_andUnary rfl).mpr hp⟩⟩
  cases c <;> simp only [balancedCircuit, BalancedGate.orChild] at hch
  exact ⟨_, hch, ((balancedCircuit st acc stay pp R).eval_andUnary rfl).mp hev⟩

private theorem exists_pair_lt_sq_iff {S : ℕ} (hS : 1 ≤ S) {Q : ℕ → Prop}
    {P : Fin S → Fin S → Prop}
    (hQP : ∀ j (hj : j < S * S),
      Q j ↔ P ⟨j / S, Nat.div_lt_of_lt_mul hj⟩ ⟨j % S, Nat.mod_lt _ hS⟩) :
    (∃ j < S * S, Q j) ↔ ∃ a b : Fin S, P a b := by
  refine ⟨fun ⟨j, hj, h⟩ => ⟨_, _, (hQP j hj).mp h⟩, fun ⟨a, b, h⟩ => ?_⟩
  have hj := mul_add_lt_mul a.isLt b.isLt
  refine ⟨a.val * S + b.val, hj, (hQP _ hj).mpr ?_⟩
  have ha : (⟨(a.val * S + b.val) / S, Nat.div_lt_of_lt_mul hj⟩ : Fin S) = a :=
    Fin.ext (Nat.mul_add_div_of_lt _ b.isLt)
  have hb : (⟨(a.val * S + b.val) % S, Nat.mod_lt _ hS⟩ : Fin S) = b :=
    Fin.ext (Nat.mul_add_mod_of_lt b.isLt)
  rwa [ha, hb]

private theorem exists_fin_lt_iff {S : ℕ} {Q : ℕ → Prop} {P : Fin S → Prop}
    (hQP : ∀ w (hw : w < S), Q w ↔ P ⟨w, hw⟩) :
    (∃ w < S, Q w) ↔ ∃ w : Fin S, P w :=
  ⟨fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, (hQP w hw).mp h⟩,
    fun ⟨w, h⟩ => ⟨w.val, w.isLt, (hQP w.val w.isLt).mpr h⟩⟩

private theorem exists_lt_add3_iff {m1 m2 m3 : ℕ} {P : ℕ → Prop} :
    (∃ j < m1 + m2 + m3, P j) ↔
      (∃ j < m1, P j) ∨ (∃ j < m2, P (m1 + j)) ∨ (∃ j < m3, P (m1 + m2 + j)) := by
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases h1 : j < m1
    · exact Or.inl ⟨j, h1, h⟩
    · by_cases h2 : j < m1 + m2
      · exact Or.inr (Or.inl ⟨j - m1, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩)
      · exact Or.inr (Or.inr ⟨j - (m1 + m2), by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩)
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, by omega, h⟩
    · exact ⟨m1 + j, by omega, h⟩
    · exact ⟨m1 + m2 + j, by omega, h⟩

private theorem eval_acRoundQ_iff {n S R r : ℕ} {sp : Spec} (hstart : sp.start < S)
    (x : BitString n) {stay : Fin S → Fin S → Prop} {pp : Fin S → Fin S → Fin S → Fin S → Prop}
    (hr : r + 1 < R + 1)
    (ihP : ∀ u v : Fin S,
      (evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
          (acPWire n S r u.val v.val) false = true ↔
        (balancedCircuit (⟨sp.start, hstart⟩ : Fin S) (fun v => sp.accept v.val = true)
          stay pp R).Eval (.orP ⟨r, by omega⟩ u v))
    (ihQ : ∀ u v a b : Fin S,
      (evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
          (acQWire n S r u.val v.val a.val b.val) false = true ↔
        (balancedCircuit (⟨sp.start, hstart⟩ : Fin S) (fun v => sp.accept v.val = true)
          stay pp R).Eval (.orQ ⟨r, by omega⟩ u v a b))
    (u v a b : Fin S) :
    (evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)).getD
        (acQWire n S (r + 1) u.val v.val a.val b.val) false = true ↔
      (balancedCircuit (⟨sp.start, hstart⟩ : Fin S) (fun v => sp.accept v.val = true)
        stay pp R).Eval (.orQ ⟨r + 1, hr⟩ u v a b) := by
  have hS : 1 ≤ S := by omega
  have hwf := isCodeFrom_acGates (n := n) (R := R) (sp := sp) hstart
  have hrl : r < R := Nat.lt_of_succ_lt_succ hr
  rw [acQWire_succ,
    evalCode_mkOr_iff x hwf (getElem?_acGates_orQ hrl u.isLt v.isLt a.isLt b.isLt),
    exists_lt_add3_iff, balancedCircuit_eval_orQ_succ hr]
  refine or_congr (exists_pair_lt_sq_iff hS fun j hj => ?_)
    (or_congr (exists_fin_lt_iff fun w hw => ?_) (exists_fin_lt_iff fun w hw => ?_))
  · simp only [hj, ↓reduceIte]
    simpa only [Nat.add_assoc, ↓reduceIte, Nat.one_ne_zero,
      ihQ u v ⟨j / S, Nat.div_lt_of_lt_mul hj⟩ ⟨j % S, Nat.mod_lt _ hS⟩,
      ihQ ⟨j / S, Nat.div_lt_of_lt_mul hj⟩ ⟨j % S, Nat.mod_lt _ hS⟩ a b] using
      evalCode_mkAnd2_iff x hwf (getElem?_acGates_andQC hrl u.isLt v.isLt a.isLt b.isLt hj)
  · simp only [show ¬ S * S + w < S * S by omega, show S * S + w < S * S + S by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    simpa only [Nat.add_assoc, ↓reduceIte, Nat.one_ne_zero, ihP u ⟨w, hw⟩, ihQ ⟨w, hw⟩ v a b] using
      evalCode_mkAnd2_iff x hwf (getElem?_acGates_andQL hrl u.isLt v.isLt a.isLt b.isLt hw)
  · simp only [show ¬ S * S + S + w < S * S by omega, show ¬ S * S + S + w < S * S + S by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    simpa only [Nat.add_assoc, ↓reduceIte, Nat.one_ne_zero, ihQ u ⟨w, hw⟩ a b, ihP ⟨w, hw⟩ v] using
      evalCode_mkAnd2_iff x hwf (getElem?_acGates_andQR hrl u.isLt v.isLt a.isLt b.isLt hw)

/-- Exact Boolean equivalence between `acCircuit` and `balancedCircuit`. -/
theorem eval_acCircuit_eq_true_iff (n S R : ℕ) (sp : Spec)
    (hstart : sp.start < S) (x : BitString n)
    (stay : Fin S → Fin S → Prop) (pp : Fin S → Fin S → Fin S → Fin S → Prop)
    (hP0 : ∀ u v : Fin S,
      (if (List.ofFn x).getD (sp.pQuery u.val v.val) false
        then sp.pTruth u.val v.val true else sp.pTruth u.val v.val false) = true ↔
        u = v ∨ stay u v)
    (hQ0 : ∀ u v a b : Fin S,
      (if (List.ofFn x).getD (sp.qQuery1 u.val v.val a.val b.val) false then
          (if (List.ofFn x).getD (sp.qQuery2 u.val v.val a.val b.val) false
            then sp.qTruth u.val v.val a.val b.val true true
            else sp.qTruth u.val v.val a.val b.val true false)
        else
          (if (List.ofFn x).getD (sp.qQuery2 u.val v.val a.val b.val) false
            then sp.qTruth u.val v.val a.val b.val false true
            else sp.qTruth u.val v.val a.val b.val false false)) = true ↔
        (u = a ∧ v = b) ∨ pp u a b v) :
    (acCircuit n S R sp hstart).eval Unbounded.interpretation x 0 = true ↔
      (balancedCircuit (⟨sp.start, hstart⟩ : Fin S) (fun v => sp.accept v.val = true)
        stay pp R).Eval .output := by
  have hS : 1 ≤ S := by omega
  let B := balancedCircuit (⟨sp.start, hstart⟩ : Fin S) (fun v => sp.accept v.val = true) stay pp R
  set ev := evalCode Unbounded.interpretation false (List.ofFn x) (acGates n S R sp)
  have hwf := isCodeFrom_acGates (n := n) (R := R) (sp := sp) hstart
  have hround : ∀ r (hr : r < R + 1),
      (∀ u v : Fin S,
        ev.getD (acPWire n S r u.val v.val) false = true ↔ B.Eval (.orP ⟨r, hr⟩ u v)) ∧
      (∀ u v a b : Fin S,
        ev.getD (acQWire n S r u.val v.val a.val b.val) false = true ↔
          B.Eval (.orQ ⟨r, hr⟩ u v a b)) := by
    intro r hr
    induction r with
    | zero =>
      exact ⟨fun u v => by
          rw [acPWire_zero, eval_oneBit x hwf (getElem?_acGates_baseP u.isLt v.isLt),
            balancedCircuit_eval_orP_zero]
          exact hP0 u v,
        fun u v a b => by
          rw [acQWire_zero, eval_twoBit x hwf fun off hoff =>
              getElem?_acGates_baseQ u.isLt v.isLt a.isLt b.isLt hoff,
            balancedCircuit_eval_orQ_zero]
          exact hQ0 u v a b⟩
    | succ r ih =>
      obtain ⟨ihP, ihQ⟩ := ih (by omega)
      have hrl : r < R := by omega
      refine ⟨fun u v => ?_, eval_acRoundQ_iff hstart x hr ihP ihQ⟩
      rw [acPWire_succ, evalCode_mkOr_iff x hwf (getElem?_acGates_orP hrl u.isLt v.isLt),
        balancedCircuit_eval_orP_succ hr]
      refine exists_pair_lt_sq_iff hS fun j hj => ?_
      simpa only [ev, B, Nat.add_assoc, ↓reduceIte, Nat.one_ne_zero,
        ihQ u v ⟨j / S, Nat.div_lt_of_lt_mul hj⟩ ⟨j % S, Nat.mod_lt _ hS⟩,
        ihP ⟨j / S, Nat.div_lt_of_lt_mul hj⟩ ⟨j % S, Nat.mod_lt _ hS⟩] using
        evalCode_mkAnd2_iff x hwf (getElem?_acGates_andP hrl u.isLt v.isLt hj)
  rw [Circuit.eval_eq_getD _ Unbounded.interpretation false x 0, outputs_acCircuit,
    congrArg Prod.fst (code_acCircuit n S R sp hstart),
    show acOutWire n S R = n + (acOutOffset S R + S) by grind,
    evalCode_mkOr_iff x hwf getElem?_acGates_out, balancedCircuit_eval_output_iff]
  refine exists_fin_lt_iff fun v hv => ?_
  have hget := getElem?_acGates_andAcc (n := n) (R := R) (sp := sp) hv
  cases hacc : sp.accept v
  · simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hget
    rw [Nat.add_assoc, evalCode_mkOr_iff x hwf hget]
    simp
  · simp only [hacc, ↓reduceIte] at hget
    rw [Nat.add_assoc, evalCode_mkAnd2_iff x hwf hget, and_self,
      (hround R (Nat.lt_succ_self R)).1 ⟨sp.start, hstart⟩ ⟨v, hv⟩]
    exact ⟨fun h => ⟨rfl, h⟩, fun ⟨_, h⟩ => h⟩

end Cslib.Circuits.Boolean.BalancedContraction
