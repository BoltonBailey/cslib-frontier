/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.WireTable
meta import CslibFrontier.Computability.Circuit.WireTable

set_option linter.privateModule false
set_option linter.hashCommand false

/-!
# Tests for decidable topology ordering and materialized wire tables

Executable `#guard` regressions and proof-level client checks exercising
`Cslib.Circuits.Circuit.Topology.instDecidableIsOrdered`, `Cslib.Circuits.wireTable`, and
`Cslib.Circuits.getElem_wireTable` purely at the circuit layer:

1. Positive and negative `Circuit.Topology.IsOrdered` decision cases (empty, zero-input, nullary,
   mixed-arity DAG, ordered chains up to 64 gates, self-loop, mutual 2-cycle, forward-dependency
   reverse-numbered chains, and late out-of-order arguments).
2. Ordered single-pass `wireTable` execution on branching 2-read chains up to 64 gates (past the
   exponential threshold of unmemoized `step^[n + s]`), nullary-gate topologies with local steps
   reading all preceding wires, and mixed-arity ordered DAGs.
3. Unordered fallback `wireTable` execution on forward-dependency chains (both Boolean XOR and
   additive depth-counting) and a 2-cycle, strictly separating `n + s` synchronous rounds from a
   single forward pass.
4. Proof-level `getElem_wireTable` exercises on both an ordered local step and an unordered
   forward-dependency topology.
-/

namespace CslibFrontierTests.Computability.Circuit.WireTable

open Cslib.Circuits

/-! ### Circuit topology fixtures -/

private def orderedChainTopology (s : ℕ) : Circuit.Topology 2 1 s where
  arity _ := 2
  wires g k :=
    if g.val = 0 then .input ⟨k.val, k.isLt⟩
    else .gate ⟨g.val - 1, by omega⟩
  outputs _ :=
    if h : 0 < s then .gate ⟨s - 1, Nat.sub_lt h (by decide)⟩ else .input 0

private def unorderedForwardTopology (s : ℕ) : Circuit.Topology 2 1 s where
  arity _ := 2
  wires g k :=
    if h : g.val + 1 < s then
      if k.val = 0 then .gate ⟨g.val + 1, h⟩ else .input 0
    else .input ⟨k.val, k.isLt⟩
  outputs _ :=
    if h : 0 < s then .gate ⟨0, h⟩ else .input 0

private def forwardMatchOrderedTopology (s : ℕ) : Circuit.Topology 2 1 s where
  arity _ := 2
  wires g k :=
    if h : 0 < g.val then
      if k.val = 0 then .gate ⟨g.val - 1, by omega⟩ else .input 0
    else .input ⟨k.val, k.isLt⟩
  outputs _ :=
    if h : 0 < s then .gate ⟨s - 1, Nat.sub_lt h (by decide)⟩ else .input 0

private def nullaryTopology (s : ℕ) : Circuit.Topology 1 1 s where
  arity _ := 0
  wires _ k := k.elim0
  outputs _ := .input 0

private def zeroInputNullaryTopology : Circuit.Topology 0 0 4 where
  arity _ := 0
  wires _ k := k.elim0
  outputs o := o.elim0

private def mixedArityOrderedDAG : Circuit.Topology 3 4 5 where
  arity
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 2
  wires
    | ⟨0, _⟩, k => k.elim0
    | ⟨1, _⟩, _ => .input ⟨2, by decide⟩
    | ⟨2, _⟩, ⟨0, _⟩ => .input ⟨0, by decide⟩
    | ⟨2, _⟩, ⟨1, _⟩ => .gate ⟨0, by decide⟩
    | ⟨3, _⟩, ⟨0, _⟩ => .input ⟨1, by decide⟩
    | ⟨3, _⟩, ⟨1, _⟩ => .gate ⟨1, by decide⟩
    | ⟨3, _⟩, ⟨2, _⟩ => .gate ⟨2, by decide⟩
    | ⟨4, _⟩, ⟨0, _⟩ => .gate ⟨3, by decide⟩
    | ⟨4, _⟩, ⟨1, _⟩ => .gate ⟨0, by decide⟩
  outputs
    | ⟨0, _⟩ => .input ⟨0, by decide⟩
    | ⟨1, _⟩ => .gate ⟨1, by decide⟩
    | ⟨2, _⟩ => .gate ⟨3, by decide⟩
    | ⟨3, _⟩ => .gate ⟨4, by decide⟩

private def selfLoopTopology : Circuit.Topology 1 1 1 where
  arity _ := 1
  wires _ _ := .gate ⟨0, by decide⟩
  outputs _ := .gate ⟨0, by decide⟩

private def twoCycleTopology : Circuit.Topology 0 2 2 where
  arity _ := 1
  wires
    | ⟨0, _⟩, _ => .gate ⟨1, by decide⟩
    | ⟨1, _⟩, _ => .gate ⟨0, by decide⟩
  outputs o := .gate o

private def lateOutOfOrderTopology : Circuit.Topology 2 1 4 where
  arity _ := 2
  wires
    | ⟨0, _⟩, k => .input ⟨k.val, k.isLt⟩
    | ⟨1, _⟩, _ => .gate ⟨0, by decide⟩
    | ⟨2, _⟩, _ => .gate ⟨1, by decide⟩
    | ⟨3, _⟩, ⟨0, _⟩ => .gate ⟨2, by decide⟩
    | ⟨3, _⟩, ⟨1, _⟩ => .gate ⟨3, by decide⟩
  outputs _ := .gate ⟨3, by decide⟩

/-! ### Decidable `Circuit.Topology.IsOrdered` checks -/

#guard decide (orderedChainTopology 0).IsOrdered
#guard decide (orderedChainTopology 1).IsOrdered
#guard decide (orderedChainTopology 7).IsOrdered
#guard decide (orderedChainTopology 32).IsOrdered
#guard decide (orderedChainTopology 64).IsOrdered
#guard decide (forwardMatchOrderedTopology 0).IsOrdered
#guard decide (forwardMatchOrderedTopology 1).IsOrdered
#guard decide (forwardMatchOrderedTopology 12).IsOrdered
#guard decide (nullaryTopology 8).IsOrdered
#guard decide zeroInputNullaryTopology.IsOrdered
#guard decide mixedArityOrderedDAG.IsOrdered
#guard decide (unorderedForwardTopology 0).IsOrdered
#guard decide (unorderedForwardTopology 1).IsOrdered

#guard !decide selfLoopTopology.IsOrdered
#guard !decide twoCycleTopology.IsOrdered
#guard !decide (unorderedForwardTopology 2).IsOrdered
#guard !decide (unorderedForwardTopology 12).IsOrdered
#guard !decide lateOutOfOrderTopology.IsOrdered

/-! ### Ordered single-pass `wireTable` checks -/

private def chainStep (s : ℕ) (f : Wire 2 s → ℕ) : Wire 2 s → ℕ
  | .input i => i.val + 1
  | .gate g =>
    let τ := orderedChainTopology s
    (f (τ.wires g ⟨0, Nat.zero_lt_two⟩) + f (τ.wires g ⟨1, Nat.one_lt_two⟩) + g.val + 1) % 65521

private def chainGateRef (s : ℕ) : Vector ℕ s :=
  let rec go : (rem g : ℕ) → g + rem = s → Vector ℕ g → Vector ℕ s
    | 0, _, h, acc => acc.cast h
    | rem + 1, g, h, acc =>
      let val :=
        if hg : g = 0 then (1 + 2 + 1) % 65521
        else
          let prev := acc[g - 1]'(by omega)
          (prev + prev + g + 1) % 65521
      go rem (g + 1) (by omega) (acc.push val)
  go s 0 (Nat.zero_add _) ⟨Array.emptyWithCapacity s, rfl⟩

private def checkOrderedChain (s : ℕ) (checkDirectIter : Bool) : Bool :=
  let τ := orderedChainTopology s
  let step := chainStep s
  let tbl := wireTable τ step 0
  let ref := chainGateRef s
  let inputsOk := (List.finRange 2).all fun i =>
    tbl[(Wire.input i : Wire 2 s).toNat]'(Wire.input i : Wire 2 s).toNat_lt == i.val + 1
  let gatesOk := (List.finRange s).all fun g =>
    tbl[(Wire.gate g : Wire 2 s).toNat]'(Wire.gate g : Wire 2 s).toNat_lt == ref[g.val]
  let iterOk :=
    if checkDirectIter then
      let iter := step^[2 + s] (fun _ => 0)
      (List.finRange (2 + s)).all fun idx =>
        tbl[idx.val] == iter (Wire.ofNat idx.val idx.isLt)
    else true
  decide τ.IsOrdered && inputsOk && gatesOk && iterOk

private def nullaryPrefixSumStep (s : ℕ) (f : Wire 1 s → ℕ) : Wire 1 s → ℕ
  | .input _ => 1
  | .gate g =>
    (List.finRange (1 + g.val)).foldl
      (fun acc i => acc + f (Wire.ofNat i.val (by omega))) 0

private def checkNullaryLocal (s : ℕ) (checkDirectIter : Bool) : Bool :=
  let τ := nullaryTopology s
  let step := nullaryPrefixSumStep s
  let tbl := wireTable τ step 0
  let gatesOk := (List.finRange s).all fun g =>
    tbl[(Wire.gate g : Wire 1 s).toNat]'(Wire.gate g : Wire 1 s).toNat_lt == 2 ^ g.val
  let iterOk :=
    if checkDirectIter then
      let iter := step^[1 + s] (fun _ => 0)
      (List.finRange (1 + s)).all fun idx =>
        tbl[idx.val] == iter (Wire.ofNat idx.val idx.isLt)
    else true
  decide τ.IsOrdered && tbl[0] == 1 && gatesOk && iterOk

private def mixedDagStep (f : Wire 3 5 → ℕ) : Wire 3 5 → ℕ
  | .input i => i.val + 2
  | .gate g =>
    (List.finRange (mixedArityOrderedDAG.arity g)).foldl
      (fun acc k => acc + f (mixedArityOrderedDAG.wires g k)) (g.val + 1)

private def checkMixedDag : Bool :=
  let tbl := wireTable mixedArityOrderedDAG mixedDagStep 0
  let iter := mixedDagStep^[3 + 5] (fun _ => 0)
  (List.finRange (3 + 5)).all fun idx =>
    tbl[idx.val] == iter (Wire.ofNat idx.val idx.isLt)

#guard checkOrderedChain 0 true
#guard checkOrderedChain 1 true
#guard checkOrderedChain 4 true
#guard checkOrderedChain 7 true
#guard checkOrderedChain 32 false
#guard checkOrderedChain 64 false
#guard checkNullaryLocal 4 true
#guard checkNullaryLocal 8 false
#guard checkMixedDag

/-! ### Unordered fallback `wireTable` checks (synchronous rounds vs single pass) -/

private def xorStep {u : ℕ} (τ : Circuit.Topology 2 1 u) (x : Fin 2 → Bool)
    (f : Wire 2 u → Bool) : Wire 2 u → Bool
  | .input i => x i
  | .gate g =>
    let a := if h0 : 0 < τ.arity g then f (τ.wires g ⟨0, h0⟩) else false
    let b := if h1 : 1 < τ.arity g then f (τ.wires g ⟨1, h1⟩) else false
    xor a b

private def addDepthStep {u : ℕ} (τ : Circuit.Topology 2 1 u)
    (f : Wire 2 u → ℕ) : Wire 2 u → ℕ
  | .input i => if i.val = 0 then 0 else 10
  | .gate g =>
    let a := if h0 : 0 < τ.arity g then f (τ.wires g ⟨0, h0⟩) else 0
    let b := if h1 : 1 < τ.arity g then f (τ.wires g ⟨1, h1⟩) else 0
    a + b + 1

private def checkUnorderedForwardFallback (u : ℕ) (checkDirectIter : Bool) : Bool :=
  let τOrd := forwardMatchOrderedTopology u
  let τUnord := unorderedForwardTopology u
  let xTrue : Fin 2 → Bool := fun i => i.val == 1
  let xFalse : Fin 2 → Bool := fun _ => false
  -- On `xTrue = ![false, true]`, a single forward pass reads `init = false` for `.gate 1` at
  -- `.gate 0` and outputs `false`, whereas `2 + u` synchronous rounds propagate `true` from
  -- `.input 1` through `.gate (u - 1)` down to `.gate 0`.
  let xorUnordTrue := wireTable τUnord (xorStep τUnord xTrue) false
  let xorUnordFalse := wireTable τUnord (xorStep τUnord xFalse) false
  let xorOrdTrue := wireTable τOrd (xorStep τOrd xTrue) false
  -- Similarly, `addDepthStep` produces `1` at `.gate 0` in a single forward pass, whereas
  -- synchronous rounds produce `10 + (u - g)` at every gate `g`.
  let addUnord := wireTable τUnord (addDepthStep τUnord) 0
  let addOrd := wireTable τOrd (addDepthStep τOrd) 0
  let xorOk := (List.finRange u).all fun g =>
    let mirror : Fin u := ⟨u - 1 - g.val, by omega⟩
    let wU : Wire 2 u := .gate g
    let wO : Wire 2 u := .gate mirror
    xorUnordTrue[wU.toNat]'wU.toNat_lt == true &&
      xorUnordFalse[wU.toNat]'wU.toNat_lt == false &&
      xorUnordTrue[wU.toNat]'wU.toNat_lt == xorOrdTrue[wO.toNat]'wO.toNat_lt
  let addOk := (List.finRange u).all fun g =>
    let mirror : Fin u := ⟨u - 1 - g.val, by omega⟩
    let wU : Wire 2 u := .gate g
    let wO : Wire 2 u := .gate mirror
    addUnord[wU.toNat]'wU.toNat_lt == 10 + (u - g.val) &&
      addUnord[wU.toNat]'wU.toNat_lt == addOrd[wO.toNat]'wO.toNat_lt
  let iterOk :=
    if checkDirectIter then
      let iterXor := (xorStep τUnord xTrue)^[2 + u] (fun _ => false)
      let iterAdd := (addDepthStep τUnord)^[2 + u] (fun _ => 0)
      (List.finRange (2 + u)).all fun idx =>
        let w := Wire.ofNat idx.val idx.isLt
        xorUnordTrue[idx.val] == iterXor w && addUnord[idx.val] == iterAdd w
    else true
  decide τOrd.IsOrdered && !decide τUnord.IsOrdered && xorOk && addOk && iterOk

private def twoCycleStep (f : Wire 0 2 → ℕ) : Wire 0 2 → ℕ
  | .gate g => f (twoCycleTopology.wires g ⟨0, Nat.zero_lt_one⟩) + 1

private def checkTwoCycleFallback : Bool :=
  -- A single forward pass from `init = 0` would produce `[1, 2]`, whereas 2 synchronous rounds
  -- produce `[2, 2]`.
  let tbl := wireTable twoCycleTopology twoCycleStep 0
  let iter := twoCycleStep^[0 + 2] (fun _ => 0)
  !decide twoCycleTopology.IsOrdered &&
    tbl.toList == [2, 2] &&
    (List.finRange 2).all fun idx => tbl[idx.val] == iter (Wire.ofNat idx.val idx.isLt)

#guard checkUnorderedForwardFallback 4 true
#guard checkUnorderedForwardFallback 12 false
#guard checkTwoCycleFallback

/-! ### Proof-level `getElem_wireTable` client exercises -/

/-- On an ordered chain topology, `chainStep` is local, so `getElem_wireTable` identifies every
table entry with `(chainStep 2)^[2 + 2] (fun _ => 0)`. -/
example (w : Wire 2 2) :
    (wireTable (orderedChainTopology 2) (chainStep 2) 0)[w.toNat]'w.toNat_lt =
      (chainStep 2)^[2 + 2] (fun _ => 0) w := by
  refine getElem_wireTable (orderedChainTopology 2) (chainStep 2) 0 (fun hOrd A B v hAB => ?_) w
  cases v with
  | input i => rfl
  | gate g =>
    dsimp only [chainStep]
    rw [hAB _ (hOrd g ⟨0, Nat.zero_lt_two⟩), hAB _ (hOrd g ⟨1, Nat.one_lt_two⟩)]

/-- On an unordered forward-dependency topology, `getElem_wireTable` requires no `IsLocal` proof
and identifies every entry with the synchronous `2 + 3`-round iterate. -/
example (w : Wire 2 3) :
    ¬ (unorderedForwardTopology 3).IsOrdered ∧
      (wireTable (unorderedForwardTopology 3)
          (xorStep (unorderedForwardTopology 3) (fun i => decide (i.val = 1))) false)[w.toNat]'
          w.toNat_lt =
        (xorStep (unorderedForwardTopology 3) (fun i => decide (i.val = 1)))^[2 + 3]
          (fun _ => false) w := by
  have hNotOrd : ¬ (unorderedForwardTopology 3).IsOrdered := by decide
  exact ⟨hNotOrd,
    getElem_wireTable (unorderedForwardTopology 3)
      (xorStep (unorderedForwardTopology 3) (fun i => decide (i.val = 1))) false
      (fun h => absurd h hNotOrd) w⟩

end CslibFrontierTests.Computability.Circuit.WireTable
