/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Check
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import Cslib.Foundations.Data.BitString
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Synchronous gate-level netlists and their step maps

A synchronous netlist (`Cslib.Digital.Netlist`) has `inputs` input bits, `regs` D flip-flops on
one common clock, and gates `AND`, `OR`, `XOR`, `XNOR` (two operands), `NOT` (one operand) and
four-input lookup tables `LUT4` with a 16-bit truth table (`Cslib.Digital.Op.lut4`, the logic
cell of the iCE40 FPGAs), the operations of the signature `Cslib.Digital.signature`. Every gate
computes a Boolean function of at most four operands, so the same circuits could be written over
`Cslib.Circuits.fullSignature 4 Bool`; the netlist keeps its own signature with named operations
because the netlist text names the cell types and the linearity analysis
(`Cslib.Digital.Netlist.signalKinds`) reads the operations by name.

The signals of a netlist are numbered:

* `0` to `inputs - 1`: the inputs;
* `inputs` to `inputs + regs - 1`: the outputs `Q` of the flip-flops, in order;
* `inputs + regs + j`: the output of gate `j`.

The gates are a list of operations with the numbers of the signals they read, and each
flip-flop's input `D` is a signal number: together they are a circuit code of CSLib's circuit
library (`Cslib.Circuits.Circuit.code`) on the `inputs + regs` signals of the inputs and the
flip-flop outputs, with one output per flip-flop (`Cslib.Digital.Netlist.code`). The netlist is
*well formed* (`Cslib.Digital.Netlist.WellFormed`) when this code is the code of a circuit: every
gate reads only inputs, flip-flop outputs and earlier gates, so the combinational logic has no
loop, and every `D` is an existing signal. The reader of netlist text
(`Cslib.Digital.Text.parse`) sorts the gates and rejects a combinational loop.

**Semantics.** One clock cycle is the step map
`Cslib.Digital.Netlist.step : BitString inputs → BitString regs → BitString regs`: with the
inputs `u` and the state `x`, the gates are evaluated in order by the library's evaluation of
circuit codes (`Cslib.Circuits.evalCode`), and flip-flop `i` takes the value of its `D` signal.
The state after `t` cycles with constant inputs `u` is `(N.step u)^[t] x`. The step map is
total, also for a netlist that is not well formed: gate `j` sees only the signals numbered below
its own, `inputs + regs + j`, so an operand that reads gate `j` itself, a later gate (a forward
read) or a number beyond the last signal reads `false`, and so does a missing operand (a gate
with fewer operands than its arity) and a flip-flop whose `D` is beyond the last signal. None of
this happens in a well-formed netlist, whose step map is the evaluation of its circuit
(`Cslib.Digital.Netlist.step_eq_eval`).

**Congruence.** A set of signals `S` is closed under operands when every operand of a gate in `S`
is in `S`; then, in one cycle, the signals in `S` depend only on the inputs and flip-flop outputs
in `S` (`Cslib.Digital.Netlist.getD_signals_congr_of_closed`), for any netlist. The cone of
influence (`Cslib.Digital.Netlist.getD_signals_congr`) and the support certificate of
glitch-extended probes (`Cslib.Digital.Netlist.getD_signals_eq_of_supportCheck`) are instances.

## Main definitions

* `Cslib.Digital.Op`, `Cslib.Digital.signature`, `Cslib.Digital.interpretation`,
  `Cslib.Digital.lutIndex`: the gates.
* `Cslib.Digital.Netlist`, `Cslib.Digital.Netlist.WellFormed`, `Cslib.Digital.Netlist.circuit`.
* `Cslib.Digital.Netlist.signals`, `Cslib.Digital.Netlist.step`: the semantics.

## Main results

* `Cslib.Digital.Netlist.step_eq_eval`: the step map of a well-formed netlist is the evaluation of
  its circuit, on the inputs followed by the state.
* `Cslib.Digital.Netlist.getD_signals_congr_of_closed`: on a set of signals closed under operands,
  the signals depend only on the inputs and flip-flop outputs in the set.
-/

@[expose] public section

namespace Cslib.Digital

open Cslib.Circuits

/-- The gates of a netlist. -/
inductive Op where
  /-- `Y = !A`. -/
  | not
  /-- `Y = A && B`. -/
  | and
  /-- `Y = A || B`. -/
  | or
  /-- `Y = A ⊕ B`. -/
  | xor
  /-- `Y = !(A ⊕ B)`. -/
  | xnor
  /-- A four-input lookup table, as the `SB_LUT4` cell of the iCE40 FPGAs: with operands
  `I0, I1, I2, I3`, `Y` is bit `I0 + 2 I1 + 4 I2 + 8 I3` of `init` (`Cslib.Digital.lutIndex`). -/
  | lut4 (init : BitVec 16)
  deriving DecidableEq, Repr

/-- The gate signature: `NOT` is unary, a lookup table has four operands, the others two. -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .not => 1
    | .and | .or | .xor | .xnor => 2
    | .lut4 _ => 4

/-- The row of a four-input lookup table read by the operand values `y`: `y 0` is the least
significant bit, as for the pins `I0` to `I3` of `SB_LUT4`. -/
def lutIndex (y : Fin 4 → Bool) : ℕ :=
  (y 0).toNat + 2 * (y 1).toNat + 4 * (y 2).toNat + 8 * (y 3).toNat

/-- The Boolean meaning of the gates. -/
def interpretation : Interpretation signature Bool
  | .not, y => !y 0
  | .and, y => y 0 && y 1
  | .or, y => y 0 || y 1
  | .xor, y => y 0 ^^ y 1
  | .xnor, y => !(y 0 ^^ y 1)
  | .lut4 init, y => init.getLsbD (lutIndex y)

/-- A synchronous gate-level netlist: `inputs` inputs, one D flip-flop per entry of `next` (the
signal number of its input `D`), and the gates, each an operation with the numbers of the signals
it reads, with signals numbered as in the module documentation. -/
structure Netlist where
  /-- The number of inputs. -/
  inputs : ℕ
  /-- The signal number of the input `D` of each flip-flop. -/
  next : List ℕ
  /-- The gates, with the numbers of the signals they read. -/
  gates : List (Op × List ℕ)
  deriving DecidableEq, Repr

namespace Netlist

variable (N : Netlist)

/-- The number of flip-flops. -/
abbrev regs : ℕ := N.next.length

/-- The number of signals: inputs, flip-flop outputs and gate outputs. -/
def signalCount : ℕ := N.inputs + N.regs + N.gates.length

/-- The combinational logic as a circuit code on the `inputs + regs` signals of the inputs and the
flip-flop outputs: the gates, and the inputs `D` of the flip-flops as outputs. -/
def code : List (signature.Op × List ℕ) × List ℕ := (N.gates, N.next)

/-- **Well-formedness**: every gate has as many operands as its arity and reads only signals
numbered below its own (the gates are in topological order, so there is no combinational loop),
and every flip-flop input is an existing signal. -/
def WellFormed : Bool :=
  codeCheck signature (N.inputs + N.regs) N.gates && N.next.all (· < N.signalCount)

/-- A netlist is well formed exactly when its code is the code of a circuit. -/
theorem wellFormed_iff : N.WellFormed = true ↔
    (Circuit.ofCode (N.inputs + N.regs) N.regs N.code : Option (Circuit signature _ _)).isSome := by
  rw [Circuit.isSome_ofCode_iff, WellFormed, Bool.and_eq_true, codeCheck_eq_true_iff,
    List.all_eq_true]
  simp [code, signalCount, Nat.add_assoc]

/-- The circuit of a well-formed netlist: its combinational logic, from the inputs and the state
to the next state. -/
def circuit (h : N.WellFormed = true) : Circuit signature (N.inputs + N.regs) N.regs :=
  (Circuit.ofCode _ _ N.code).get ((N.wellFormed_iff).1 h)

/-- Evaluate `gates` sequentially into a growing `Array Bool`, appending each gate output. -/
private def evalGatesArr (init : Array Bool) (gates : List (Op × List ℕ)) : Array Bool :=
  gates.foldl (init := init) fun vals g =>
    vals.push (interpretation g.1 fun a => g.2[a.val]?.elim false (vals.getD · false))

private theorem array_getD_eq_toList_getD (a : Array Bool) (idx : ℕ) :
    a.getD idx false = a.toList.getD idx false := by
  simp only [Array.getD, List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_eq_getElem (by simpa [Array.length_toList] using h)]
    rfl
  · rw [List.getElem?_eq_none (by simpa [Array.length_toList] using Nat.le_of_not_lt h)]
    rfl

private theorem toList_evalGatesArr (init : Array Bool) (gates : List (Op × List ℕ)) :
    (evalGatesArr init gates).toList = evalCode interpretation false init.toList gates := by
  induction gates generalizing init with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨op, args⟩
    simp only [evalGatesArr, evalCode, List.foldl_cons, evalCodeStep]
    rw [← evalGatesArr, ih, Array.toList_push]
    congr 4
    funext a
    cases args[a.val]? with
    | none => rfl
    | some w => exact array_getD_eq_toList_getD init w

/-- The values of all signals in one clock cycle, from the inputs `u` and the state `x`. -/
def signals (u : BitString N.inputs) (x : BitString N.regs) : List Bool :=
  evalCode interpretation false (List.ofFn u ++ List.ofFn x) N.gates

/-- Compiler implementation of `Netlist.signals` evaluating gates sequentially in an
`Array Bool`. -/
@[no_expose] def signalsArrImpl (u : BitString N.inputs) (x : BitString N.regs) : List Bool :=
  (evalGatesArr (Array.ofFn u ++ Array.ofFn x) N.gates).toList

/-- Proved compiler replacement of `Netlist.signals` by `Netlist.signalsArrImpl`. -/
@[csimp] theorem signals_eq_signalsArrImpl : @Netlist.signals = @Netlist.signalsArrImpl := by
  funext N u x
  simp only [signals, signalsArrImpl, toList_evalGatesArr, Array.toList_append, Array.toList_ofFn]

/-- **The step map**: the state after one clock cycle, from the inputs `u` and the state `x`.
Flip-flop `i` takes the value of its input `D`. -/
def step (u : BitString N.inputs) (x : BitString N.regs) : BitString N.regs :=
  fun i => (N.signals u x).getD (N.next.getD i 0) false

/-- Materialized next-state vector for one clock cycle, evaluating all gates once in an
`Array Bool` and collecting all `N.regs` flip-flop `D` signals into a `Vector Bool N.regs`. -/
@[no_expose] def stepVec (u : BitString N.inputs) (x : BitString N.regs) : Vector Bool N.regs :=
  let sigs := evalGatesArr (Array.ofFn u ++ Array.ofFn x) N.gates
  let nextVec : Vector ℕ N.regs := ⟨N.next.toArray, by simp only [List.size_toArray, regs]⟩
  Vector.ofFn fun i : Fin N.regs => sigs.getD nextVec[i] false

/-- Compiler implementation of `Netlist.step` that binds the materialized `Netlist.stepVec` state
before projecting flip-flop indices, preventing per-register gate recomputation under arity
lifting. -/
@[macro_inline] def stepArrImpl (u : BitString N.inputs) (x : BitString N.regs) :
    BitString N.regs :=
  have st : Vector Bool N.regs := N.stepVec u x
  fun i => st[i.val]

/-- Proved compiler replacement of `Netlist.step` by `Netlist.stepArrImpl`. -/
@[csimp] theorem step_eq_stepArrImpl : @Netlist.step = @Netlist.stepArrImpl := by
  funext N u x i
  simp only [step, stepArrImpl, stepVec, Vector.getElem_ofFn]
  change (N.signals u x).getD (N.next.getD i 0) false =
    (evalGatesArr (Array.ofFn u ++ Array.ofFn x) N.gates).getD N.next[i.val] false
  have hnext : N.next.getD i 0 = N.next[i.val] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rw [hnext]
  simp only [signals, array_getD_eq_toList_getD, toList_evalGatesArr, Array.toList_append,
    Array.toList_ofFn]

/-- **The step map is the evaluation of the netlist's circuit** on the inputs followed by the
state. -/
theorem step_eq_eval (h : N.WellFormed = true) (u : BitString N.inputs) (x : BitString N.regs) :
    N.step u x = (N.circuit h).eval interpretation (Fin.append u x) := by
  have hc : (N.circuit h).code = N.code :=
    Circuit.code_of_ofCode_eq_some (Option.some_get _).symm
  funext i
  rw [Circuit.eval_eq_getD _ _ false, List.ofFn_fin_append]
  have h1 : (N.circuit h).code.1 = N.gates := by rw [hc]; rfl
  have h2 : ((N.circuit h).outputs i).toNat = N.next.getD i 0 := by
    have := congrArg (fun l => l.getD i 0) (congrArg Prod.snd hc)
    simpa [Circuit.code, code, List.getD_eq_getElem?_getD] using this
  rw [h1, h2]
  rfl

/-- The gates `gs`, starting at signal `E.length`, keep a set `S` of signals closed under
operands: two evaluations that agree on `S` before the gates agree on `S` after them. -/
private theorem getD_evalCode_congr (S : ℕ → Prop) (gs : List (Op × List ℕ)) :
    ∀ E E' : List Bool, E.length = E'.length →
      (∀ i g, gs[i]? = some g → S (E.length + i) → ∀ w ∈ g.2, S w) →
      (∀ j, S j → E.getD j false = E'.getD j false) →
      ∀ j, S j → (evalCode interpretation false E gs).getD j false =
        (evalCode interpretation false E' gs).getD j false := by
  induction gs with
  | nil => exact fun _ _ _ _ hE => hE
  | cons g gs ih =>
    intro E E' hlen hS hE
    obtain ⟨op, args⟩ := g
    refine ih _ _ (by simp [evalCodeStep, hlen])
      (fun i g hg hi => hS (i + 1) g hg ?_) fun j hj => ?_
    · have hl : (evalCodeStep interpretation false (E, (op, args))).length + i =
          E.length + (i + 1) := by simp [evalCodeStep]; omega
      rwa [hl] at hi
    simp only [evalCodeStep, List.getD_append_singleton, ← hlen]
    split_ifs with h1 h2
    · exact hE j hj
    · subst h2
      have hargs := hS 0 (op, args) rfl (by simpa using hj)
      congr 1
      funext a
      rcases h : args[a.val]? with _ | w
      · rfl
      · exact hE w (hargs w (List.mem_of_getElem? h))
    · rfl

variable {N}

/-- **One cycle, on a set closed under operands**: if every operand of a gate in `S` is in `S`,
the signals in `S` depend only on the inputs and flip-flop outputs in `S`. The netlist need not
be well formed. -/
theorem getD_signals_congr_of_closed (S : ℕ → Prop)
    (hS : ∀ i g, N.gates[i]? = some g → S (N.inputs + N.regs + i) → ∀ w ∈ g.2, S w)
    {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ i : Fin N.inputs, S i → u i = u' i)
    (hx : ∀ i : Fin N.regs, S (N.inputs + i) → x i = x' i) :
    ∀ j, S j → (N.signals u x).getD j false = (N.signals u' x').getD j false := by
  refine getD_evalCode_congr S N.gates _ _ (by simp) (by simpa using hS) fun j hj => ?_
  simp only [List.getD_ofFn_append]
  split_ifs with h1 h2
  · exact hu ⟨j, h1⟩ hj
  · exact hx ⟨j - N.inputs, h2⟩ (by rwa [Nat.add_sub_cancel' (not_lt.1 h1)])
  · rfl

end Netlist

end Cslib.Digital
