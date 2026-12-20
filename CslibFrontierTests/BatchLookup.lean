/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.BatchLookup
meta import CslibFrontier.Computability.Circuit.Boolean.BatchLookup
import CslibFrontier.Computability.Circuit.Boolean.KeyedSort
meta import CslibFrontier.Computability.Circuit.Evaluation
meta import CslibFrontierTests.CircuitMaterialize

/-!
# Batched lookup, shared OR lookup, and record broadcast circuit tests

Consolidated exhaustive compiled `#eval` and boundary tests for batched lookup, shared OR
lookup, and record broadcast circuits. Exhaustive checks evaluate 64-lane compiled circuits,
which `eval64_laneBit_eq_eval` and `chunkInputs64_laneBit` prove equal to
`Circuit.eval interpretation` on every input.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Merged.BatchLookup

namespace CslibFrontierTests.BatchLookup

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open bitonicSortTraceCircuit CslibFrontierTests.CircuitMaterialize

example {k v : ℕ} (table : BitString k → BitString v) (requests : ℕ)
    (x : BitString (requests * k)) :
    (batchLookupCircuit table requests).eval interpretation x = blockMap table requests x := by
  simp

example {k v : ℕ} (table : BitString k → BitString v) (requests : ℕ) :
    complexity interpretation (blockMap table requests) ≤
      48 * (requests + 2 ^ k) * (Nat.clog 2 (requests + 2 ^ k) + 1) ^ 2 * (k + v + 1) :=
  complexity_blockMap_le_lookup table requests

example {k v requests padding d : ℕ} (table : BitString k → BitString v)
    (h : requests + (2 ^ k + padding) = BitonicSort.arity d) (cost : signature.Op → ℕ) :
    (batchLookupCircuit.withPadding table h).program.cost cost =
      (routeValuesCircuit Fin.castSucc (Fin.last k) d v).program.cost cost +
        cost (.const false) + cost (.const true) :=
  batchLookupCircuit.cost_program_withPadding table h cost

-- The substitution uses two constant gates even for an empty output.
example : (substituteCircuit (Fin.elim0 : Fin 0 → Fin 0 ⊕ Bool)).size = 2 := by
  simp

example (table : BitString 2 → BitString 1) : (batchLookupCircuit table 3).size = 1327 := by
  rw [batchLookupCircuit, batchLookupCircuit.size_withPadding]
  rfl

example (table : BitString 0 → BitString 0) : (batchLookupCircuit table 0).size = 3 := by
  rw [batchLookupCircuit, batchLookupCircuit.size_withPadding]
  rfl

-- All 16 Boolean tables on two-bit keys and all 64 triples of queries: 1024 cases.
-- `batchLookupCircuit` composes `outputs`, `routeValuesCircuit`, and `substituteCircuit`, so
-- compiling the table-independent router once checks all 16 tables at once; we also run a
-- direct `batchLookupCircuit` check to exercise the full wrapper.
/-- info: true -/
#guard_msgs in
#eval
  let h : 3 + (2 ^ 2 + 1) = BitonicSort.arity 3 := rfl
  let route := compileBoolCircuit
    (routeValuesCircuit (Fin.castSucc : Fin 2 → Fin 3) (Fin.last 2) 3 1)
  let qInputs := chunkInputs64 6 0
  let directOk :=
    let table : BitString 2 → BitString 1 := fun key _ =>
      (5 : Nat).testBit ((key 0).toNat + 2 * (key 1).toNat)
    (compileBoolCircuit (batchLookupCircuit table 3)).allInputs64 fun raw outs lane =>
      Nat.all 3 fun req _ =>
        laneBit outs[req]! lane == (5 : Nat).testBit ((raw >>> (2 * req)) &&& 3)
  directOk && Nat.all 16 fun tableBits _ =>
    let table : BitString 2 → BitString 1 := fun key _ =>
      tableBits.testBit ((key 0).toNat + 2 * (key 1).toNat)
    let sub := compileBoolCircuit (substituteCircuit (batchOrCircuit.substitution
      (fun source => Sum.inr ∘ (BitString.equivFin 2).symm source)
      (fun source => Sum.inr ∘ table ((BitString.equivFin 2).symm source))
      (fun (request : Fin 3) (bit : Fin 2) => Sum.inl (finProdFinEquiv (request, bit))) h))
    let outs := route.eval64 (sub.eval64 qInputs)
    Nat.all 64 fun raw _ =>
      Nat.all 3 fun req _ =>
        let addr := (raw >>> (2 * req)) &&& 3
        laneBit outs[req]! raw == tableBits.testBit addr

-- All 16 two-bit-valued tables on a one-bit key and all query triples: 128 cases.
/-- info: true -/
#guard_msgs in
#eval
  let h : 3 + (2 ^ 1 + 3) = BitonicSort.arity 3 := rfl
  let route := compileBoolCircuit
    (routeValuesCircuit (Fin.castSucc : Fin 1 → Fin 2) (Fin.last 1) 3 2)
  let qInputs := chunkInputs64 3 0
  let directOk :=
    let table : BitString 1 → BitString 2 := fun key bit =>
      (6 : Nat).testBit (2 * (key 0).toNat + bit.val)
    (compileBoolCircuit (batchLookupCircuit table 3)).allInputs64 fun raw outs lane =>
      Nat.all 3 fun req _ =>
        let k := (raw.testBit req).toNat
        laneBit outs[2 * req]! lane == (6 : Nat).testBit (2 * k) &&
          laneBit outs[2 * req + 1]! lane == (6 : Nat).testBit (2 * k + 1)
  directOk && Nat.all 16 fun rawTable _ =>
    let table : BitString 1 → BitString 2 := fun key bit =>
      rawTable.testBit (2 * (key 0).toNat + bit.val)
    let sub := compileBoolCircuit (substituteCircuit (batchOrCircuit.substitution
      (fun source => Sum.inr ∘ (BitString.equivFin 1).symm source)
      (fun source => Sum.inr ∘ table ((BitString.equivFin 1).symm source))
      (fun (request : Fin 3) (bit : Fin 1) => Sum.inl (finProdFinEquiv (request, bit))) h))
    let outs := route.eval64 (sub.eval64 qInputs)
    Nat.all 8 fun raw _ =>
      Nat.all 3 fun req _ =>
        let k := (raw.testBit req).toNat
        laneBit outs[2 * req]! raw == rawTable.testBit (2 * k) &&
          laneBit outs[2 * req + 1]! raw == rawTable.testBit (2 * k + 1)

-- Uniqueness is needed only to copy one source; destinations with several sources get their OR.
-- Check all 4096 four-record inputs against a direct search through the original rows.
/-- info: true -/
#guard_msgs in
#eval
  let c := compileBoolCircuit (routeValuesCircuit (Fin.castSucc : Fin 1 → Fin 2) (Fin.last 1) 2 1)
  c.allInputs64 fun raw outs lane =>
    Nat.all 4 fun j _ =>
      !raw.testBit (3 * j + 1) ||
        (laneBit outs[j]! lane == Nat.any 4 fun i _ =>
          raw.testBit (3 * i) == raw.testBit (3 * j) &&
            !raw.testBit (3 * i + 1) && raw.testBit (3 * i + 2))

-- Extra padding must not introduce another source, even for the all-zero address.
/-- info: true -/
#guard_msgs in
#eval
  let table : BitString 2 → BitString 2 := fun x => ![x 1, !x 0]
  let c := compileBoolCircuit (batchLookupCircuit.withPadding table
    (by decide : 3 + (2 ^ 2 + 9) = BitonicSort.arity 4))
  c.allInputs64 fun raw outs lane =>
    Nat.all 3 fun req _ =>
      let b0 := raw.testBit (2 * req)
      let b1 := raw.testBit (2 * req + 1)
      laneBit outs[2 * req]! lane == b1 && laneBit outs[2 * req + 1]! lane == !b0

-- The one-address table (empty keys) supports arbitrary repetitions and zero requests.
/-- info: true -/
#guard_msgs in
#eval
  Nat.all 4 fun raw _ =>
    [0, 1, 3].all fun requests =>
      let table : BitString 0 → BitString 2 := fun _ bit => raw.testBit bit.val
      let c := compileBoolCircuit (batchLookupCircuit table requests)
      let outs := c.eval64 #[]
      Nat.all requests fun req _ =>
        laneBit outs[2 * req]! 0 == raw.testBit 0 &&
          laneBit outs[2 * req + 1]! 0 == raw.testBit 1

-- Empty value fields and zero requests still produce the correct empty output.
/-- info: (true, true) -/
#guard_msgs in
#eval
  (((batchLookupCircuit (fun _ : BitString 2 => (Fin.elim0 : BitString 0)) 3).evalVector
      interpretation (fun _ => false)).toArray.isEmpty,
    ((batchLookupCircuit (fun x : BitString 2 => x) 0).evalVector
      interpretation Fin.elim0).toArray.isEmpty)

-- Actual gate counts agree with the exact formula; constants of different values have different
-- weights here, so accidentally duplicating or dropping one is visible.
/-- info: (1327, 18, #[true, false, true]) -/
#guard_msgs in
#eval
  let cost : signature.Op → ℕ := fun
    | .const false => 7
    | .const true => 11
    | .not => 5
    | .and => 2
    | .or => 3
  let ρ : Fin 3 → Fin 1 ⊕ Bool := ![.inr true, .inr false, .inr true]
  ((batchLookupCircuit (fun x : BitString 2 => fun _ : Fin 1 => x 0) 3).size,
    (substituteCircuit ρ).program.cost cost,
    ((substituteCircuit ρ).evalVector interpretation (fun _ => false)).toArray)

end CslibFrontierTests.BatchLookup

end CslibFrontierTests.Merged.BatchLookup

namespace CslibFrontierTests.Merged.BatchOr

namespace CslibFrontierTests.BatchOr

open Cslib Cslib.Circuits Cslib.Circuits.Boolean CslibFrontierTests.CircuitMaterialize

-- Two one-bit source keys, two two-bit values, and three one-bit queries: all 512 inputs.
/-- info: true -/
#guard_msgs in
#eval
  let sourceKeys : Fin 2 → Fin 1 → Fin 9 ⊕ Bool := fun i _ => .inl ⟨i.val, by lia⟩
  let sourceValues : Fin 2 → Fin 2 → Fin 9 ⊕ Bool := fun i bit =>
    .inl ⟨2 + 2 * i.val + bit.val, by lia⟩
  let queryKeys : Fin 3 → Fin 1 → Fin 9 ⊕ Bool := fun i _ => .inl ⟨6 + i.val, by lia⟩
  let c := compileBoolCircuit (batchOrCircuit sourceKeys sourceValues queryKeys)
  c.allInputs64 fun raw outs lane =>
    Nat.all 3 fun j _ => Nat.all 2 fun bit _ =>
      let qk := raw.testBit (6 + j)
      laneBit outs[2 * j + bit]! lane == Nat.any 2 fun i _ =>
        raw.testBit i == qk && raw.testBit (2 + 2 * i + bit)

-- Empty source arrays return false; padding destinations never become sources.
/-- info: true -/
#guard_msgs in
#eval
  let queryKeys : Fin 3 → Fin 1 → Fin 3 ⊕ Bool := fun i _ => .inl i
  let c := compileBoolCircuit (batchOrCircuit.withPadding
    (Fin.elim0 : Fin 0 → Fin 1 → Fin 3 ⊕ Bool)
    (Fin.elim0 : Fin 0 → Fin 2 → Fin 3 ⊕ Bool) queryKeys
    (by decide : 3 + (0 + 5) = BitonicSort.arity 3))
  c.allInputs64 fun _ outs lane =>
    Nat.all 6 fun idx _ => !laneBit outs[idx]! lane

-- Empty keys match every source. All value assignments remain independent across bits.
/-- info: true -/
#guard_msgs in
#eval
  let sourceValues : Fin 2 → Fin 2 → Fin 4 ⊕ Bool := fun i bit =>
    .inl (finProdFinEquiv (i, bit))
  let c := compileBoolCircuit (batchOrCircuit (fun _ : Fin 2 => (Fin.elim0 : Fin 0 → Fin 4 ⊕ Bool))
    sourceValues (fun _ : Fin 3 => (Fin.elim0 : Fin 0 → Fin 4 ⊕ Bool)))
  c.allInputs64 fun raw outs lane =>
    Nat.all 3 fun j _ => Nat.all 2 fun bit _ =>
      laneBit outs[2 * j + bit]! lane == (raw.testBit bit || raw.testBit (2 + bit))

-- Empty outputs and the entirely empty layout still have their charged preparation gates.
/-- info: (true, true, 3) -/
#guard_msgs in
#eval
  let noRequests := batchOrCircuit (fun _ : Fin 2 => (fun _ : Fin 1 => Sum.inr false))
    (fun _ : Fin 2 => (fun _ : Fin 1 => Sum.inr true))
    (Fin.elim0 : Fin 0 → Fin 1 → Fin 0 ⊕ Bool)
  let noValues := batchOrCircuit (fun _ : Fin 2 => (fun _ : Fin 1 => Sum.inr false))
    (fun _ : Fin 2 => (Fin.elim0 : Fin 0 → Fin 0 ⊕ Bool))
    (fun _ : Fin 3 => (fun _ : Fin 1 => Sum.inr false))
  let empty := batchOrCircuit (Fin.elim0 : Fin 0 → Fin 0 → Fin 0 ⊕ Bool)
    (Fin.elim0 : Fin 0 → Fin 0 → Fin 0 ⊕ Bool)
    (Fin.elim0 : Fin 0 → Fin 0 → Fin 0 ⊕ Bool)
  ((noRequests.evalVector interpretation Fin.elim0).toArray.isEmpty,
    (noValues.evalVector interpretation Fin.elim0).toArray.isEmpty, empty.size)

end CslibFrontierTests.BatchOr

end CslibFrontierTests.Merged.BatchOr

namespace CslibFrontierTests.Merged.Broadcast

namespace CslibFrontierTests.Broadcast

open Cslib Cslib.Circuits Cslib.Circuits.Boolean CslibFrontierTests.CircuitMaterialize
open broadcastCircuit (header value)

private def weights : signature.Op → ℕ
  | .const false => 11
  | .const true => 13
  | .not => 7
  | .and => 3
  | .or => 5

-- Overlapping, repeated, and empty selectors for `Formula.equalBits`, and their weighted gate
-- costs.
example (x₀ : BitString 0) :
    (∀ x : BitString 3,
      (Formula.equalBits ![2, 0, 2] ![0, 0, 0]).eval interpretation x = true ↔ x 2 = x 0) ∧
    (Formula.equalBits (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0).eval interpretation x₀ = true ∧
    (Formula.equalBits (![2, 0, 2] : Fin 3 → Fin 3) ![0, 0, 0]).cost weights = 97 ∧
    (Formula.equalBits (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0).cost weights = 13 := by
  refine ⟨by decide +kernel, rfl, ?_, rfl⟩
  rw [Formula.cost_equalBits]
  simp only [weights]

private def key : Fin 1 → Fin 2 := fun _ => 0

-- A source sees only the preceding prefix; both destinations see the OR of both source values.
/-- info: true -/
#guard_msgs in
#eval ((broadcastCircuit key 1 4 2).evalVector interpretation
  ![false, false, true, false, false, false, false, true,
    false, true, false, false, false, true, false, true]).toArray ==
  #[false, false, true, false, false, false, true, true,
    false, true, true, true, false, true, true, true]

-- Destination payloads do not seed the scan, even when every input value is true.
/-- info: #[false, true, false, false, true, true, false, false] -/
#guard_msgs in
#eval ((broadcastCircuit key 1 2 2).evalVector interpretation
  ![false, true, true, true, true, true, true, true]).toArray

-- Metadata is first, tag second, key third; the missing key has no source.
private def metadataInput : BitString 15 :=
  ![true, false, false, true, false,
    false, true, false, false, true,
    true, true, true, true, true]

private def metadataKey : Fin 1 → Fin 3 := fun _ => 2

/-- info: true -/
#guard_msgs in
#eval ((broadcastCircuit metadataKey 1 3 2).evalVector interpretation metadataInput).toArray ==
  #[true, false, false, true, false, false, true, false,
    true, false, true, true, true, false, false]

-- The source-copy theorem applies to a concrete satisfiable sorted/unique-source contract.
example : value ((broadcastCircuit metadataKey 1 3 2).eval interpretation metadataInput)
    (1 : Fin 3) = value (headerWidth := 3) metadataInput (0 : Fin 3) := by
  apply eval_broadcastCircuit_value_of_unique_source (count := 3) (width := 2)
    metadataKey 1 metadataInput
    (source := 0) (destination := 1)
  · intro a b hab
    apply Pi.toLex_monotone
    revert a b
    decide +kernel
  all_goals decide +kernel

-- Empty keys give one segment, ordered only by tag.
/-- info: #[false, true, true, true, true, true] -/
#guard_msgs in
#eval ((broadcastCircuit (Fin.elim0 : Fin 0 → Fin 1) 0 3 1).evalVector interpretation
  ![false, true, true, false, true, false]).toArray

-- Empty value fields preserve every input bit while retaining shared key-test costs; weighted
-- costs and sizes match across empty/non-empty counts, widths, and keys.
example :
    (∀ x : BitString 8, (broadcastCircuit key 1 4 0).eval interpretation x = x) ∧
      (broadcastCircuit key 1 4 0).program.cost weights = 134 ∧
      (broadcastCircuit key 1 0 3).program.cost weights = 33 ∧
      (broadcastCircuit key 1 0 0).program.cost weights = 0 ∧
      (broadcastCircuit key 1 4 2).program.cost weights = 300 ∧
      (broadcastCircuit key 1 4 2).size = 56 ∧
      (broadcastCircuit (Fin.elim0 : Fin 0 → Fin 1) 0 3 2).program.cost weights = 167 := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro x
    funext i
    obtain ⟨⟨record, bit⟩, rfl⟩ := (finProdFinEquiv (m := 4) (n := 2)).surjective i
    simpa only [header, BitString.block, Function.comp_apply, Fin.castAdd_zero,
      Fin.cast_refl, id_eq] using
      congrFun (eval_broadcastCircuit_header (width := 0) key 1 x record) bit
  · rw [cost_program_broadcastCircuit]
    simp only [weights]
    rfl
  · rw [cost_program_broadcastCircuit]
    simp only [weights]
    rfl
  · rw [cost_program_broadcastCircuit]
    simp only [weights]
    rfl
  · rw [size_broadcastCircuit]
    rfl
  · rw [cost_program_broadcastCircuit]
    simp only [weights]
    rfl

/-- info: #[] -/
#guard_msgs in
#eval ((broadcastCircuit key 1 0 3).evalVector interpretation Fin.elim0).toArray

-- A header key/tag projection is an ordinary wiring circuit; no new sorting wrapper is needed.
private def sortKey {h k : ℕ} (key : Fin k → Fin h) (tag : Fin h) (width : ℕ) :
    Circuit signature (h + width) (k + 1) :=
  Circuit.wiring signature (Fin.snoc (α := fun _ => Fin (h + width))
    (Fin.castAdd width ∘ key) (Fin.castAdd width tag))

example {h k width depth : ℕ} (key : Fin k → Fin h) (tag : Fin h)
    (x : BitString (BitonicSort.arity depth * (h + width)))
    (destination : Fin (BitonicSort.arity depth))
    (htag : header ((keyedSortCircuit (sortKey key tag width) depth true).eval interpretation x)
      destination tag = true) (bit : Fin width) :
    let sorted := (keyedSortCircuit (sortKey key tag width) depth true).eval interpretation x
    value ((broadcastCircuit key tag (BitonicSort.arity depth) width).eval interpretation sorted)
      destination bit = true ↔
      ∃ source, header sorted source ∘ key = header sorted destination ∘ key ∧
        header sorted source tag = false ∧ value sorted source bit = true := by
  dsimp only
  apply eval_broadcastCircuit_value_eq_true_iff key tag _ _ destination htag bit
  simpa only [sortKey, Circuit.eval_wiring, Fin.comp_snoc, Function.comp_assoc,
    Function.comp_apply, header] using
    monotone_keyedSortCircuit (sortKey key tag width) depth x

-- Compare the whole unsorted scan with a direct existential over constant-key intervals.
-- Also check the all-source OR specification whenever the input is sorted and tagged destination.
private meta def checkAll {h k : ℕ} (key : Fin k → Fin h) (tag : Fin h) (count width : ℕ) : Bool :=
  let stride := h + width
  let keyIdx := Array.ofFn fun i : Fin k => (key i).val
  let tagIdx := tag.val
  let circuit := compileBoolCircuit (broadcastCircuit key tag count width)
  circuit.allInputs64 fun raw outs lane =>
    let keys : Array Nat := Array.ofFn fun r : Fin count =>
      keyIdx.foldl (fun acc ki => acc * 2 + (raw.testBit (r.val * stride + ki)).toNat) 0
    let ordered := Nat.all (count - 1) fun a _ =>
      let ka := keys[a]! * 2 + (raw.testBit (a * stride + tagIdx)).toNat
      let kb := keys[a + 1]! * 2 + (raw.testBit ((a + 1) * stride + tagIdx)).toNat
      ka ≤ kb
    Nat.all count fun r _ =>
      let rKey := keys[r]!
      let rTag := raw.testBit (r * stride + tagIdx)
      (Nat.all h fun bit _ =>
        laneBit outs[r * stride + bit]! lane == raw.testBit (r * stride + bit)) &&
      (Nat.all width fun bit _ =>
        let expected := Nat.any (r + 1) fun s _ =>
          !raw.testBit (s * stride + tagIdx) && raw.testBit (s * stride + h + bit) &&
            Nat.all (r + 1 - s) fun off _ => keys[s + off]! == rKey
        let allSources := Nat.any count fun s _ =>
          keys[s]! == rKey && !raw.testBit (s * stride + tagIdx) &&
            raw.testBit (s * stride + h + bit)
        laneBit outs[r * stride + h + bit]! lane == expected &&
          (!(ordered && rTag) || expected == allSources))

-- Three 4096-input families plus 64 empty-key inputs: 12,352 circuit evaluations.
/-- info: true -/
#guard_msgs in
#eval checkAll key 1 3 2 && checkAll key 1 4 1 &&
  checkAll (![2, 2] : Fin 2 → Fin 3) 1 3 1 &&
  checkAll (Fin.elim0 : Fin 0 → Fin 1) 0 3 1

end CslibFrontierTests.Broadcast

end CslibFrontierTests.Merged.Broadcast
