/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.CNF
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time circuit compilation

A backward reachability scan identifies the gates that feed the outputs. Compile those
gates to a Boolean CSP and then to CNF. The unary shift accounts for unused input and
auxiliary wires in exact counting.

## Main definitions

* `Cslib.Complexity.CircuitCounting.encCircuitRel`: binary encoding of
  `Compiler.CircuitRel σ m = σ.Op ⊕ Fin m`.

## Main results

* `Cslib.Complexity.CircuitCounting.computableInPolyTime_toCSP`,
  `Cslib.Complexity.CircuitCounting.computableInPolyTime_toCNF`,
  `Cslib.Complexity.CircuitCounting.computableInPolyTime_freeShift`,
  `Cslib.Complexity.CircuitCounting.computableInPolyTime_toSatCNF`:
  polynomial-time compilation of circuits into reachable-wire CSP and CNF with exact multiplicity
  shift.
-/

namespace Cslib.Complexity.CircuitCounting

open Cslib.Circuits Cslib.Circuits.Frontier Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- Binary encoding of the circuit constraint relation alphabet `Compiler.CircuitRel σ m`. -/
public abbrev encCircuitRel {σ : Signature} (encOp : σ.Op ↪ List Bool) (m : ℕ) :
    Compiler.CircuitRel σ m ↪ List Bool :=
  encSum encOp (encFinEnum (Fin m))

variable {σ : Signature}

private abbrev RawCode (σ : Signature) := ℕ × (List (σ.Op × List ℕ) × List ℕ)

private abbrev encRaw (encOp : σ.Op ↪ List Bool) : RawCode σ ↪ List Bool :=
  encProd encUnary (Circuit.encCode encOp)

private theorem computableInPolyTime_reachStep (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × ((σ.Op × List ℕ) × ℕ) =>
        Compiler.reachStep p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encNat)) (encProd (Circuit.encGate encOp) encUnary))
      (encList encNat) := by
  polytime [Compiler.reachStep]

@[local fun_prop]
private theorem computableInPolyTime_reachWiresRaw (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun r : RawCode σ => Compiler.reachWiresCode r.1 r.2)
      (encRaw encOp) (encList encNat) := by
  have hgates : ComputableInPolyTime (fun r : RawCode σ => r.2.1)
      (encRaw encOp) (encList (Circuit.encGate encOp)) := by polytime
  refine foldlWith_of_bounded_growth (by polytime) (by polytime) (by polytime)
    (computableInPolyTime_reachStep encOp)
    (growth := fun r => (encList (Circuit.encGate encOp) r.2.1).length)
    hgates.polyBounded_length fun r seen ⟨g, j⟩ hmem => ?_
  dsimp only [Compiler.reachStep]
  split_ifs
  · rw [encList_append, List.length_append]
    have hmem_g : g ∈ r.2.1 :=
      List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_reverse.mp hmem))
    have hg_le := length_le_encList_of_mem (Circuit.encGate encOp) hmem_g
    have harg_le : (encList encNat g.2).length ≤ (Circuit.encGate encOp g).length := by
      rw [Circuit.encGate, length_encProd]
      omega
    omega
  · omega

/-- Testing whether the indexed gate `gj` of a raw circuit `r` drives a reachable wire takes
polynomial time. This is the gate predicate shared by `Compiler.toCSPCode` and
`Compiler.reachGateCountCode`. -/
@[local fun_prop]
private theorem computableInPolyTime_reachGateTest (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime
      (fun p : RawCode σ × ((σ.Op × List ℕ) × ℕ) =>
        (Compiler.reachWiresCode p.1.1 p.1.2).any (· == p.1.1 + p.2.2))
      (encProd (encRaw encOp) (encProd (Circuit.encGate encOp) encUnary)) encBool := by
  polytime

private theorem computableInPolyTime_toCSPRaw (encOp : σ.Op ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (fun r : RawCode σ => Compiler.toCSPCode m r.1 r.2)
      (encRaw encOp) (encCSP (encCircuitRel encOp m) encNat) := by
  polytime [Compiler.toCSPCode]

private theorem computableInPolyTime_reachGateCountRaw (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun r : RawCode σ => Compiler.reachGateCountCode r.1 r.2)
      (encRaw encOp) encUnary := by
  polytime [Compiler.reachGateCountCode]

/-- Compiling a circuit over `σ` to its reachable-wire Boolean CSP `Compiler.toCSP c.2` takes
polynomial time. -/
public theorem computableInPolyTime_toCSP (encOp : σ.Op ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (fun c : Σ n, Circuit σ n m => Compiler.toCSP c.2)
      (Circuit.encCircuit encOp m) (encCSP (encCircuitRel encOp m) encNat) :=
  (computableInPolyTime_toCSPRaw encOp m).comp (Circuit.computableInPolyTime_arity_code encOp m)

/-- Compiling a circuit over a finite Boolean signature to its exact-multiplicity frontier CNF
formula `Compiler.toCNF c.2 I acc` takes polynomial time, obtained by composing
`computableInPolyTime_toCSP` with `CSP.computableInPolyTime_toCNFBounded_of_finite`. -/
public theorem computableInPolyTime_toCNF [Finite σ.Op] (encOp : σ.Op ↪ List Bool)
    (I : Interpretation σ Bool) {m : ℕ} (acc : Fin m → Bool → Bool) :
    ComputableInPolyTime (fun c : Σ n, Circuit σ n m => Compiler.toCNF c.2 I acc)
      (Circuit.encCircuit encOp m) encCNF := by
  let _ : Fintype σ.Op := Fintype.ofFinite σ.Op
  let K : ℕ := Finset.univ.sup σ.Arity
  have hbounded : ComputableInPolyTime
      (fun c : Σ n, Circuit σ n m =>
        (Compiler.toCSP c.2).toCNFBounded (K + 1) (Compiler.circuitSem I acc))
      (Circuit.encCircuit encOp m) encCNF :=
    (CSP.computableInPolyTime_toCNFBounded_of_finite
      (encCircuitRel encOp m) encNat (K + 1) (Compiler.circuitSem I acc)).comp
      (computableInPolyTime_toCSP encOp m)
  refine hbounded.of_enc_eq fun c => congrArg encCNF ?_
  have hfan : c.2.FanInAtMost K :=
    Program.fanInAtMost_iff.mpr fun j => Finset.le_sup (Finset.mem_univ _)
  exact (CSP.toCNFBounded_eq_toCNF fun _ hcon =>
    Compiler.length_scope_le_of_mem_toCSP hfan hcon).symm

/-- Computing the unread-input / unconstrained-wire shift `Compiler.freeShift c.2 I acc` in unary
takes polynomial time. -/
public theorem computableInPolyTime_freeShift [Finite σ.Op] (encOp : σ.Op ↪ List Bool)
    (I : Interpretation σ Bool) {m : ℕ} (acc : Fin m → Bool → Bool) :
    ComputableInPolyTime (fun c : Σ n, Circuit σ n m => Compiler.freeShift c.2 I acc)
      (Circuit.encCircuit encOp m) encUnary := by
  have hraw := Circuit.computableInPolyTime_arity_code encOp m
  have := hraw.fst'
  have := (computableInPolyTime_reachGateCountRaw encOp).comp hraw
  have : ComputableInPolyTime (fun c : Σ n, Circuit σ n m => Compiler.toCNFCode I acc c.1 c.2.code)
      (Circuit.encCircuit encOp m) encCNF := computableInPolyTime_toCNF encOp I acc
  polytime [Compiler.freeShift, Compiler.freeShiftCode]

/-- Compiling a 1-output circuit over a finite Boolean signature to `Compiler.toSatCNF c.2 I` takes
polynomial time. -/
public theorem computableInPolyTime_toSatCNF [Finite σ.Op] (encOp : σ.Op ↪ List Bool)
    (I : Interpretation σ Bool) :
    ComputableInPolyTime (fun c : Σ n, Circuit σ n 1 => Compiler.toSatCNF c.2 I)
      (Circuit.encCircuit encOp 1) encCNF :=
  computableInPolyTime_toCNF encOp I (fun _ b => b)

end Cslib.Complexity.CircuitCounting
