/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Counts of a raw circuit code bounded by its encoding

`Cslib.Circuits.Circuit.length_add_sum_le_length_encCode` bounds the gate count, the output count
and the total argument count of a raw code `(gates, outputs)` together by the length of its
encoding `Circuit.encCode encOp`. The code need not come from a circuit, so the bound applies to
untyped codes read from an input as well as to the code of a typed circuit.

## Main results

* `Cslib.Circuits.Circuit.length_add_sum_le_length_encCode`: the gate, output and argument
  counts of a raw code are at most the length of its encoding.
-/

public section

namespace Cslib.Circuits.Circuit

open Turing.MultiTapeTM

/-- The gate count, output count and total argument count of a raw code together are at most the
length of its encoding. -/
theorem length_add_sum_le_length_encCode {Op : Type} (encOp : Op ↪ List Bool)
    (cd : List (Op × List ℕ) × List ℕ) :
    cd.1.length + cd.2.length + (cd.1.map fun g => g.2.length).sum ≤
      (encCode encOp cd).length := by
  have h1 := length_le_length_encList (encGate encOp) cd.1
  have h2 := length_le_length_encList encNat cd.2
  have h3 : (cd.1.map fun g => g.2.length).sum ≤ (encList (encGate encOp) cd.1).length := by
    refine le_trans (List.sum_le_sum fun g _ => ?_) (sum_length_le_length_encList _ cd.1)
    change g.2.length ≤ (encGate encOp g).length
    have := length_le_length_encList encNat g.2
    have : (encGate encOp g).length = 2 * (encOp g.1).length + 1 + (encList encNat g.2).length :=
      length_encProd _ _ g
    omega
  have : (encCode encOp cd).length =
      2 * (encList (encGate encOp) cd.1).length + 1 + (encList encNat cd.2).length :=
    length_encProd _ _ cd
  omega

end Cslib.Circuits.Circuit
