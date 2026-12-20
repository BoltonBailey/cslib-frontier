/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Routing
meta import CslibFrontier.Computability.Circuit.Boolean.Routing
meta import CslibFrontierTests.CircuitMaterialize

/-!
# Two-sort routing clients

Check computed restoration keys, repeated requests, fixed output positions, empty fields,
aliased selectors, and exact weighted costs. Exhaustive checks test destination semantics,
header preservation and restoration-key ordering against the original input. They evaluate the
64-lane compiled circuit, which `eval64_laneBit_eq_eval` and `chunkInputs64_laneBit` prove equal
to `Circuit.eval interpretation` on every input.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Routing

open Cslib Cslib.Circuits Cslib.Circuits.Boolean broadcastCircuit Finset
open CslibFrontierTests.CircuitMaterialize

private def key : Fin 1 → Fin 3 := ![0]
private def order : Circuit signature 3 2 :=
  (Formula.input 1).not.toCircuit.append (Circuit.wiring signature ![2])
private def input : BitString (4 * (3 + 1)) :=
  ![false, false, false, true, false, true, true, false,
    false, true, false, false, true, false, false, false]

private theorem order_lt (i j : Fin 4) :
    toLex (order.eval interpretation (header input i)) <
      toLex (order.eval interpretation (header input j)) ↔
      (![2, 1, 0, 2] : Fin 4 → ℕ) i < (![2, 1, 0, 2] : Fin 4 → ℕ) j := by
  revert i j
  change ∀ i j : Fin 4, Pi.Lex (· < ·) (· < ·)
    (order.eval interpretation (header input i)) (order.eval interpretation (header input j)) ↔ _
  unfold Pi.Lex
  decide +kernel

private def weights : signature.Op → ℕ
  | .const false => 11
  | .const true => 13
  | .not => 7
  | .and => 3
  | .or => 5

-- The computed ordering key negates the tag once for every record.
private theorem size_order : order.size = 1 := by decide +kernel

private theorem cost_order : order.program.cost weights = 7 := by decide +kernel

example : (routeCircuit key 1 order 2 1).size = 643 := by
  have h := four_mul_size_routeCircuit key 1 order 2 1
  rw [size_order] at h
  omega

example : (routeCircuit key 1 order 0 1).size = 7 := by
  have h := four_mul_size_routeCircuit key 1 order 0 1
  rw [size_order] at h
  omega

example : (routeCircuit key 1 order 2 1).program.cost weights = 2765 := by
  have h := four_mul_cost_program_routeCircuit key 1 order 2 1 weights
  have hc : (compareSwapCircuit
      (Fin.castAdd (3 + 1) : Fin (1 + 1) → Fin (1 + 1 + (3 + 1)))).program.cost weights = 210 := by
    decide +kernel
  rw [cost_order, hc] at h
  simp only [weights] at h
  omega

example : (routeCircuit key 1 order 2 0).program.cost weights = 2418 := by
  have h := four_mul_cost_program_routeCircuit key 1 order 2 0 weights
  have hc : (compareSwapCircuit
      (Fin.castAdd (3 + 0) : Fin (1 + 1) → Fin (1 + 1 + (3 + 0)))).program.cost weights = 188 := by
    decide +kernel
  rw [cost_order, hc] at h
  simp only [weights] at h
  omega

example : (routeCircuit key 1 order 0 0).program.cost weights = 18 := by
  have h := four_mul_cost_program_routeCircuit key 1 order 0 0 weights
  rw [cost_order] at h
  simp only [weights] at h
  omega

example : (routeCircuit key 1 order 2 0).size = 554 := by
  have h := four_mul_size_routeCircuit key 1 order 2 0
  rw [size_order] at h
  omega

-- Both destinations request the same source, but their identifiers restore distinct positions.
private def destination : Fin 2 → Fin 4 := ![2, 1]

example (request : Fin 2) :
    value ((routeCircuit key 1 order 2 1).eval interpretation input) (Fin.castAdd 2 request) =
      value input 0 := by
  apply eval_routeCircuit_value_of_unique_source (depth := 2) (width := 1)
    key 1 order input (0 : Fin 4) (destination request) (Fin.castAdd 2 request)
  · change ∀ i : Fin 4, order.eval interpretation (header input i) =
      order.eval interpretation (header input (destination request)) → i = destination request
    revert request
    decide +kernel
  · classical
    change #{i : Fin 4 | toLex (order.eval interpretation (header input i)) <
      toLex (order.eval interpretation (header input (destination request)))} = request.val
    simp only [order_lt]
    revert request
    decide +kernel
  · revert request
    decide +kernel
  · rfl
  · revert request
    decide +kernel
  · change ∀ i : Fin 4, header input i ∘ key = header input (0 : Fin 4) ∘ key →
      header input i 1 = false → i = 0
    decide +kernel

private def destinationFirst {h k : ℕ} (tag : Fin h) (id : Fin k → Fin h) :
    Circuit signature h (1 + k) :=
  (Formula.input tag).not.toCircuit.append (Circuit.wiring signature id)

-- Empty ordering keys do not imply unique restoration positions when there are several records.
example : ¬ ∃ i : Fin 2, ∀ j : Fin 2,
    (Fin.elim0 : BitString 0) = Fin.elim0 → j = i := by decide +kernel

example : (routeCircuit (Fin.elim0 : Fin 0 → Fin 1) 0
    (Circuit.wiring signature Fin.elim0 : Circuit signature 1 0) 1 0).size = 30 := by
  have h := four_mul_size_routeCircuit (Fin.elim0 : Fin 0 → Fin 1) 0
    (Circuit.wiring signature Fin.elim0 : Circuit signature 1 0) 1 0
  simp only [Circuit.size_wiring] at h
  omega

-- Check preserved headers, sorted restoration keys, every destination bit, and every
-- uniquely keyed header's literal output rank. Sources retain prefix accumulation.
private meta def checkAll {h k o : ℕ} (key : Fin k → Fin h) (tag : Fin h)
    (order : Circuit signature h o) (depth width : ℕ) : Bool :=
  let count := BitonicSort.arity depth
  let stride := h + width
  let hMask := (1 <<< h) - 1
  let keyIdx := Array.ofFn fun i : Fin k => (key i).val
  let tagIdx := tag.val
  let orderC := compileBoolCircuit order
  let orderOuts := orderC.eval64 (chunkInputs64 h 0)
  -- Big-endian lex integer code for each of the `2 ^ h` possible headers (`h ≤ 3`).
  let orderCode : Array Nat := Array.ofFn fun rawH : Fin (1 <<< h) =>
    (List.range o).foldl (fun acc b => acc * 2 + (laneBit orderOuts[b]! rawH.val).toNat) 0
  let circuit := compileBoolCircuit (routeCircuit key tag order depth width)
  circuit.allInputs64 fun raw outs lane =>
    let inH : Array Nat := Array.ofFn fun i : Fin count => (raw >>> (i.val * stride)) &&& hMask
    let outH : Array Nat := Array.ofFn fun i : Fin count =>
      (List.range h).foldl (fun acc b =>
        acc ||| ((laneBit outs[i.val * stride + b]! lane).toNat <<< b)) 0
    let retained := (outH.toList.mergeSort (· ≤ ·)) == (inH.toList.mergeSort (· ≤ ·))
    let ordered := Nat.all count fun a _ =>
      Nat.all count fun b _ =>
        !(a ≤ b) || orderCode[outH[a]!]! ≤ orderCode[outH[b]!]!
    let values := Nat.all count fun d _ =>
      let dh := outH[d]!
      !dh.testBit tagIdx || Nat.all width fun bit _ =>
        let expected := Nat.any count fun s _ =>
          let sh := inH[s]!
          !sh.testBit tagIdx && raw.testBit (s * stride + h + bit) &&
            keyIdx.all fun ki => sh.testBit ki == dh.testBit ki
        laneBit outs[d * stride + h + bit]! lane == expected
    let restored := Nat.all count fun d _ =>
      let code := orderCode[inH[d]!]!
      let eqCnt := (List.range count).countP fun i => orderCode[inH[i]!]! == code
      if eqCnt == 1 then
        let rank := (List.range count).countP fun i => orderCode[inH[i]!]! < code
        rank < count && outH[rank]! == inH[d]!
      else true
    retained && ordered && values && restored

-- 4096 general four-record inputs and 516 smaller boundary cases.
/-- info: true -/
#guard_msgs in
#eval checkAll (![0] : Fin 1 → Fin 2) 1 (destinationFirst 1 ![0]) 2 1 &&
  checkAll key 1 order 1 1 &&
  checkAll key 1 order 1 0 &&
  checkAll (Fin.elim0 : Fin 0 → Fin 2) 1 (destinationFirst 1 ![0]) 1 1 &&
  checkAll (![1, 1] : Fin 2 → Fin 2) 1 (destinationFirst 1 ![0]) 1 1 &&
  checkAll (![0] : Fin 1 → Fin 2) 1
    (Circuit.wiring signature Fin.elim0 : Circuit signature 2 0) 1 1 &&
  checkAll (Fin.elim0 : Fin 0 → Fin 1) 0
    (Circuit.wiring signature Fin.elim0 : Circuit signature 1 0) 0 1

end CslibFrontierTests.Routing

