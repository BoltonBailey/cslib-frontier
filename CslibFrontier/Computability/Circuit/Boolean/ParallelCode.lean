/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Native code for circuit families on disjoint inputs

`parallelFamilyCode n m codes` runs an arbitrary list of `n`-input, `m`-output circuit codes on
consecutive disjoint input blocks and concatenates their output blocks.  The fold mirrors
`Circuit.parallelFamily`: it retains each member's internal sharing and never compiles a truth
table.

## Main definitions

* `Cslib.Circuits.Boolean.parallelCode` combines two codes on disjoint inputs.
* `Cslib.Circuits.Boolean.parallelFamilyCode`: raw code for a list of disjoint-input circuits.

## Main results

* `Cslib.Circuits.Boolean.parallelCode_code` identifies the code of a binary parallel circuit.
* `Cslib.Circuits.Boolean.computableInPolyTime_parallelCode` generates a binary parallel code
  from the two codes and their binary input widths.
* `Cslib.Circuits.Boolean.parallelFamilyCode_code`: exact agreement with
  `Circuit.parallelFamily` for every finite family.
* `Cslib.Circuits.Boolean.computableInPolyTime_parallelFamilyCodeStep`: polynomial-time
  generation of the fold step used by the compiler.

These code-composition results are original infrastructure.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM ComputableInPolyTime

local notation "Code" => List (Op × List ℕ) × List ℕ

/-- Run two raw circuit codes on consecutive disjoint input blocks. -/
@[expose] def parallelCode (leftInputs rightInputs : ℕ) (left right : Code) : Code :=
  appendCode (leftInputs + rightInputs)
    (compCode (leftInputs + rightInputs) left ([], List.range leftInputs))
    (compCode (leftInputs + rightInputs) right
      ([], (List.range rightInputs).map (leftInputs + ·)))

/-- The parallel code has the gates of both codes. -/
@[simp] theorem length_parallelCode (n p : ℕ) (a b : List (Op × List ℕ) × List ℕ) :
    (parallelCode n p a b).1.length = a.1.length + b.1.length := by
  simp [parallelCode]

/-- The parallel code has the outputs of both codes. -/
@[simp] theorem length_parallelCode_outputs (n p : ℕ) (a b : List (Op × List ℕ) × List ℕ) :
    (parallelCode n p a b).2.length = a.2.length + b.2.length := by
  simp [parallelCode]

/-- Binary composition agrees with the encoding of the typed parallel circuit. -/
theorem parallelCode_code {n m p q : ℕ}
    (left : Circuit signature n m) (right : Circuit signature p q) :
    parallelCode n p left.code right.code = (left.parallel right).code := by
  rw [parallelCode, Circuit.parallel]
  rw [show ([], List.range n) = (Circuit.wiring signature (Fin.castAdd p)).code by
    symm
    simpa using Circuit.code_wiring_eq_map
      (σ := signature) (f := Fin.castAdd p) (g := id) (fun _ => rfl)]
  rw [show ([], (List.range p).map (n + ·)) =
      (Circuit.wiring signature (Fin.natAdd n)).code by
    symm
    simpa using Circuit.code_wiring_eq_map
      (σ := signature) (f := Fin.natAdd n) (g := (n + ·)) (fun _ => rfl)]
  rw [compCode_code, compCode_code, appendCode_code]

/-- Relocate each side directly. The formulas also agree on out-of-range references
because composition treats every such reference as a gate wire. -/
theorem parallelCode_eq_shift (n p : ℕ) (l r : Code) :
    parallelCode n p l r =
      appendCode (n + p) (Circuit.shiftCode n p l) (Circuit.shiftCode 0 n r) := by
  have left : Circuit.compCodeWire (Op := Op) (n + p) ([], List.range n) =
      Circuit.shiftCodeWire n p := by
    funext i
    by_cases hi : i < n <;>
      simp [Circuit.compCodeWire, Circuit.shiftCodeWire, List.getD_eq_getElem?_getD, hi]
    omega
  have right : Circuit.compCodeWire (Op := Op) (n + p) ([], (List.range p).map (n + ·)) =
      Circuit.shiftCodeWire 0 n := by
    funext i
    by_cases hi : i < p <;>
      simp [Circuit.compCodeWire, Circuit.shiftCodeWire, List.getD_eq_getElem?_getD, hi] <;> omega
  simp only [parallelCode, compCode, Circuit.compCode, List.nil_append, left, right,
    Circuit.shiftCode]

/-- Emit a disjoint-input parallel composition from its two codes and binary input widths. -/
@[fun_prop] theorem computableInPolyTime_parallelCode {α : Type} {enc : α ↪ List Bool}
    {n p : α → ℕ} {l r : α → List (Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n enc encNat) (hp : ComputableInPolyTime p enc encNat)
    (hl : ComputableInPolyTime l enc encCode) (hr : ComputableInPolyTime r enc encCode) :
    ComputableInPolyTime (fun a => parallelCode (n a) (p a) (l a) (r a)) enc encCode := by
  simp only [parallelCode_eq_shift]
  exact computableInPolyTime_appendCode (by polytime)
    (Circuit.computableInPolyTime_shiftCode hn hp hl)
    (Circuit.computableInPolyTime_shiftCode (const 0) hn hr)

/-- Extend a disjoint-input parallel-family prefix by one raw circuit code. The parameter pair is
the common input and output width. -/
@[expose] def parallelFamilyCodeStep (par : ℕ × ℕ) (state : ℕ × Code) (code : Code) :
    ℕ × Code :=
  let k := state.1
  let inputCount := (k + 1) * par.1
  let outputCount := (k + 1) * par.2
  let combined := parallelCode (k * par.1) par.1 state.2 code
  (k + 1,
    compCode inputCount ([], List.range outputCount)
      (compCode inputCount combined ([], List.range inputCount)))

/-- The compiler's single extension step is polynomial-time computable under the fold encoding. -/
@[fun_prop] theorem computableInPolyTime_parallelFamilyCodeStep :
    ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × (ℕ × Code)) × Code) =>
        parallelFamilyCodeStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encCode)) encCode)
      (encProd encUnary encCode) := by
  let stepEnc := encProd (encProd (encProd encUnary encUnary) (encProd encUnary encCode)) encCode
  have := range_binary
  have hin : ComputableInPolyTime (fun p : ((ℕ × ℕ) × (ℕ × Code)) × Code =>
      (p.1.2.1 + 1) * p.1.1.1) stepEnc encNat := by polytime
  dsimp only [parallelFamilyCodeStep]
  refine ComputableInPolyTime.prod (by polytime)
    (computableInPolyTime_compCode hin (by polytime)
      (computableInPolyTime_compCode hin ?_ (by polytime)))
  polytime

/-- Run a list of raw `n`-input, `m`-output circuit codes on consecutive disjoint input blocks,
preserving the list order in the output blocks. -/
@[expose] def parallelFamilyCode (n m : ℕ) (codes : List Code) : Code :=
  (codes.foldl (parallelFamilyCodeStep (n, m)) (0, ([], []))).2

/-- Folding the shared extension step over a typed family records its length and produces exactly
the typed parallel-family code. -/
theorem foldl_parallelFamilyCodeStep_code {k n m : ℕ}
    (cs : Fin k → Circuit signature n m) :
    (List.ofFn fun j => (cs j).code).foldl
      (parallelFamilyCodeStep (n, m)) (0, ([], [])) =
      (k, (Circuit.parallelFamily cs).code) := by
  induction k with
  | zero => simp [Circuit.parallelFamily, Circuit.code_wiring]
  | succ k ih =>
    rw [List.ofFn_succ_last, List.foldl_append, ih (fun j => cs j.castSucc)]
    simp only [List.foldl_cons, List.foldl_nil, parallelFamilyCodeStep]
    have hout : (Circuit.wiring signature (Fin.cast (Nat.succ_mul k m))).code =
        ([], List.range ((k + 1) * m)) := by
      simpa [Nat.succ_eq_add_one, Nat.succ_mul] using Circuit.code_wiring_eq_map
        (σ := signature) (f := Fin.cast (Nat.succ_mul k m)) (g := id) fun _ => rfl
    have hin : (Circuit.wiring signature (Fin.cast (Nat.succ_mul k n).symm)).code =
        ([], List.range ((k + 1) * n)) := by
      simpa [Nat.succ_eq_add_one, Nat.succ_mul] using Circuit.code_wiring_eq_map
        (σ := signature) (f := Fin.cast (Nat.succ_mul k n).symm) (g := id) fun _ => rfl
    rw [← hout, ← hin, parallelCode_code, compCode_code, compCode_code]
    rfl

/-- Compiling the codes of a typed finite family gives exactly the code of its disjoint-input
parallel composition, including the empty family. -/
theorem parallelFamilyCode_code {k n m : ℕ} (cs : Fin k → Circuit signature n m) :
    parallelFamilyCode n m (List.ofFn fun j => (cs j).code) =
      (Circuit.parallelFamily cs).code := by
  unfold parallelFamilyCode
  rw [foldl_parallelFamilyCodeStep_code]

end Cslib.Circuits.Boolean
