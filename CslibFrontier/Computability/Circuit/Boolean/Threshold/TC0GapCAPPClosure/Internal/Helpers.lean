/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.ReplicationDepth
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Shared Circuit-Replication and Encoding-Length Helpers for `TC⁰`-GapCAPP Closure

Internal helpers shared across both `TC0GapCAPPClosure.SparseBootstrapping` and
`TC0GapCAPPClosure.WinWinDerand`:

* `card_filter_eq_true_add_eq_false`: cardinality partition of a finite domain by a Boolean
  predicate.
* `replicateGate` and its evaluation, depth, size, total fan-in, and polynomial-time compilation
  lemmas (instantiated as both `ampMajorityCircuit` and `orAmp`).
* `size_add_totalFanIn_le_length_encCode` and `length_encExtCircuit_le`: lower and upper bounds
  relating circuit size and total fan-in to binary encoding length.
-/

public section

namespace Cslib.Circuits.Boolean.Threshold.TC0GapCAPPClosure.Internal

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
open scoped Finset

/-- Partitioning a finite type by `g x = true` and `g x = false` sums to `Fintype.card ι`. -/
theorem card_filter_eq_true_add_eq_false {ι : Type*} [Fintype ι] (g : ι → Bool) :
    #{x : ι | g x = true} + #{x : ι | g x = false} = Fintype.card ι := by
  simpa only [Finset.card_univ, Bool.not_eq_true] using
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι)) (fun x => g x = true)

/-- Compose `σ.Arity op` independent copies of a single-output circuit `C` into a top `op` gate. -/
@[expose] def replicateGate {σ : Signature} {n : ℕ} (C : Circuit σ n 1) (op : σ.Op) :
    Circuit σ (σ.Arity op * n) 1 :=
  (Circuit.oneGate (σ := σ) op (Fin.cast (mul_one (σ.Arity op)).symm)).comp
    (C.replicate (σ.Arity op))

/-- Evaluating `replicateGate C op` applies `op` to the outputs of `C` on each input block. -/
theorem eval_replicateGate {σ : Signature} {U : Type*} (I : Interpretation σ U) {n : ℕ}
    (C : Circuit σ n 1) (op : σ.Op) (x : Fin (σ.Arity op * n) → U) :
    (replicateGate C op).eval I x 0 = I op fun j => C.eval I (BitString.block x j) 0 := by
  simp only [replicateGate, Circuit.eval_comp, Circuit.eval_oneGate]
  congr 1
  funext j
  have hcast : Fin.cast (mul_one (σ.Arity op)).symm j = finProdFinEquiv (j, (0 : Fin 1)) :=
    Fin.ext (by simp [finProdFinEquiv])
  rw [hcast, Circuit.eval_replicate_apply]

/-- `replicateGate` increases circuit depth by at most `1`. -/
@[circuit_bound]
theorem depth_replicateGate_le {σ : Signature} {n : ℕ} (C : Circuit σ n 1) (op : σ.Op) :
    (replicateGate C op).depth ≤ C.depth + 1 := by
  circuit_bound [replicateGate]

/-- Gate count of `replicateGate C op`. -/
theorem size_replicateGate {σ : Signature} {n : ℕ} (C : Circuit σ n 1) (op : σ.Op) :
    (replicateGate C op).size = σ.Arity op * C.size + 1 := by
  simp only [replicateGate, Circuit.size_comp, Circuit.size_replicate, Circuit.size_oneGate]

/-- Total incoming wire count of `replicateGate C op`. -/
theorem totalFanIn_replicateGate {σ : Signature} {n : ℕ} (C : Circuit σ n 1) (op : σ.Op) :
    (replicateGate C op).totalFanIn = σ.Arity op * C.totalFanIn + σ.Arity op := by
  simp only [replicateGate, Circuit.totalFanIn_comp, Circuit.totalFanIn_oneGate]
  rw [Circuit.totalFanIn, Circuit.cost_program_replicate]
  rfl

/-- Polynomial-time code construction for `replicateGate` over `Unbounded.extSignature`. -/
theorem computableInPolyTime_replicateGate {α : Type} {enc : α ↪ List Bool}
    {op : α → Unbounded.ExtOp} {n : α → ℕ}
    {C : (a : α) → Circuit Unbounded.extSignature (n a) 1}
    (hop : ComputableInPolyTime op enc Unbounded.encExtOp)
    (hn : ComputableInPolyTime n enc encUnary)
    (hC : ComputableInPolyTime (fun a => (C a).code) enc (Circuit.encCode Unbounded.encExtOp)) :
    ComputableInPolyTime
      (fun a => (⟨Unbounded.extSignature.Arity (op a) * n a, replicateGate (C a) (op a)⟩ :
        Σ m, Circuit Unbounded.extSignature m 1))
      enc (Unbounded.encExtCircuit 1) := by
  let encExtC := Circuit.encCode Unbounded.encExtOp
  have htoNat : ComputableInPolyTime (fun a => (op a).toNat) enc encUnary :=
    Unbounded.computableInPolyTime_extOp_toNat.comp hop
  have ht : ComputableInPolyTime (fun a => Unbounded.extSignature.Arity (op a)) enc encUnary := by
    refine (by polytime : ComputableInPolyTime (fun a =>
        if decide ((op a).toNat = 0) = true then 1 else ((op a).toNat - 1) / 3)
      enc encUnary).of_enc_eq fun a => congrArg encUnary ?_
    rcases op a with (_ | m | m) | m <;>
      simp [Unbounded.ExtOp.arity, Unbounded.Op.arity, Unbounded.ExtOp.toNat] <;> omega
  have htnU : ComputableInPolyTime (fun a => Unbounded.extSignature.Arity (op a) * n a)
      enc encUnary := by
    polytime
  have hrep := Circuit.computableInPolyTime_code_replicate (by polytime) ht hC
  have hrange : ComputableInPolyTime
      (fun a => List.range (Unbounded.extSignature.Arity (op a))) enc (encList encNat) :=
    ComputableInPolyTime.range_binary.comp ht
  have hgate : ComputableInPolyTime
      (fun a => (Circuit.oneGate (σ := Unbounded.extSignature) (op a)
        (Fin.cast (mul_one (Unbounded.extSignature.Arity (op a))).symm)).code)
      enc encExtC :=
    (by polytime : ComputableInPolyTime
      (fun a => ([(op a, List.range (Unbounded.extSignature.Arity (op a)))],
        [Unbounded.extSignature.Arity (op a)])) enc encExtC).of_enc_eq fun a =>
      congrArg encExtC <| by
        simp only [Circuit.code_oneGate, mul_one, List.cons.injEq, Prod.mk.injEq, true_and,
          and_true]
        exact List.ext_getElem (by simp) fun i _ _ => by simp
  have hcode : ComputableInPolyTime (fun a => (replicateGate (C a) (op a)).code) enc encExtC :=
    Circuit.computableInPolyTime_code_comp (by polytime) hgate hrep
  exact (htnU.prod hcode).of_enc_eq fun _ => rfl

/-- The sum of gate count and total incoming wire count is bounded by the encoded circuit length. -/
theorem size_add_totalFanIn_le_length_encCode {σ : Signature.{0}} {n m : ℕ}
    (c : Circuit σ n m) (encOp : σ.Op ↪ List Bool) :
    c.size + c.totalFanIn ≤ (Circuit.encCode encOp c.code).length := by
  have hprog : ∀ {g : ℕ} (p : Program σ n g),
      g + p.cost σ.Arity ≤ (encList (Circuit.encGate encOp) p.code).length := by
    intro g p
    induction p with
    | empty => simp [Program.code_empty]
    | @gate g p line ih =>
      rw [Program.cost_gate, Program.code_gate, encList_append, List.length_append,
        encList_cons, List.length_append, length_delimit]
      have hws : σ.Arity line.op ≤ (encList encNat line.code.2).length := by
        simpa only [Line.length_code_snd] using length_le_length_encList encNat line.code.2
      have hgl : (Circuit.encGate encOp line.code).length =
          2 * (encOp line.code.1).length + 1 + (encList encNat line.code.2).length := by
        enc_len [Circuit.encGate]
      omega
  have hp : c.size + c.totalFanIn ≤ (encList (Circuit.encGate encOp) c.code.1).length :=
    hprog c.program
  have hcl : (Circuit.encCode encOp c.code).length =
      2 * (encList (Circuit.encGate encOp) c.code.1).length + 1 +
        (encList encNat c.code.2).length := by
    enc_len [Circuit.encCode]
  omega

/-- Cubic upper bound on `Unbounded.encExtCircuit 1` encoding length from arity, size, and total
fan-in. -/
theorem length_encExtCircuit_le (c : Σ n, Circuit Unbounded.extSignature n 1) :
    (Unbounded.encExtCircuit 1 c).length ≤
      35 * (c.2.size + 2) * (c.2.totalFanIn + 1) * (c.1 + c.2.size + 2) := by
  have h := Unbounded.length_encExtCircuit_le_of_fanInAtMost c.2 c.2.fanInAtMost_totalFanIn
  have hpos : 1 ≤ (c.2.size + 2) * (c.2.totalFanIn + 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

end Cslib.Circuits.Boolean.Threshold.TC0GapCAPPClosure.Internal
