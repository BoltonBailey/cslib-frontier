/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Balanced
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InPlace
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Computability.Circuit.Encoding.FamilyLookup
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Writer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space
import Mathlib.Data.List.GetD

/-!
# Compositional logspace-uniform circuit combinators

A typed circuit family `C : (a : α) → P a → Circuit σ (n a) (m a)` has a *linear-space code
specification* (`Circuit.LinearSpaceCodeOn P C enc encOp`) when its input count, output count, gate
count, indexed gate `C.code.1[i]?`, and indexed output wire `C.code.2.getD i 0` agree on `{a | P a}`
with functions computable in deterministic work space linear in the binary encoding lengths of the
parameter and wire/gate index. Total families use the abbreviation `Circuit.LinearSpaceCode`.

For bounded-arity signatures (`∀ op, σ.Arity op ≤ K`), `LinearSpaceCodeOn` composes directly over
the standard typed circuit constructors without leaving the typed `Circuit` representation:

* pure wirings (`wiring`, `id`), single gates (`oneGate`), and formulas
  (`formula_input`, `formula_gate`);
* parameter reindexing (`comp_param`, `mono`) and computable branching (`dite`);
* shared-input append (`append`), sequential composition (`comp`), prefix-indexed and uniform
  families (`appendFamily`, `pi_of_prefix`, `pi_uniform`);
* uniform-step sequential chains (`stepChain`) with gate-produced outputs (`Circuit.GateOutputs`),
  generalizing `CarryLookahead.scan` and repeated squaring; and
* exact half-split balanced trees (`Circuit.balanced`) with uniform leaf size and gate-output
  combiner, resolved in binary space by a single fixed-bound tail iteration
  (`ComputableInSpaceWithOutput.budget_iterate`).

Any single-output family `C : ∀ n, Circuit σ n 1` with `LinearSpaceCode C encNat encOp` and
polynomially bounded size is logspace-uniform (`LinearSpaceCode.computableInLogSpace`), emitting
`Circuit.encCircuit encOp 1 ⟨n, C n⟩` from `1^n` through `WriterSpec`.

## Main definitions

* `Cslib.Circuits.Circuit.appendFamily`: bundle `k` shared-input circuits of `m` outputs into one
  `k * m`-output circuit.
* `Cslib.Circuits.Circuit.stepChain`: sequential composition of `t` indexed endomorphism circuits.
* `Cslib.Circuits.Circuit.GateOutputs`: predicate stating that every output wire is produced by a
  gate (no direct input-to-output pass-through).
* `Cslib.Circuits.Circuit.LinearSpaceCodeOn`, `Cslib.Circuits.Circuit.LinearSpaceCode`:
  linear-workspace gate- and output-index specifications for typed circuit families.

## Main results

* `Cslib.Circuits.Circuit.block_eval_appendFamily`, `Cslib.Circuits.Circuit.size_appendFamily`,
  `Cslib.Circuits.Circuit.size_appendFamily_uniform`,
  `Cslib.Circuits.Circuit.depth_appendFamily_le`: semantics, size, and depth of `appendFamily`.
* `Cslib.Circuits.Circuit.eval_stepChain_zero`, `Cslib.Circuits.Circuit.eval_stepChain_succ`,
  `Cslib.Circuits.Circuit.size_stepChain`, `Cslib.Circuits.Circuit.depth_stepChain_le`:
  semantics, size, and depth of `stepChain`.
* `Cslib.Circuits.Circuit.LinearSpaceCodeOn.append`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.comp`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.appendFamily`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.pi_of_prefix`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.pi_uniform`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.stepChain`,
  `Cslib.Circuits.Circuit.LinearSpaceCodeOn.balanced`: compositional linear-space certificates.
* `Cslib.Circuits.Circuit.LinearSpaceCode.computableInLogSpace`,
  `Cslib.Circuits.Circuit.computableInLogSpace_encCircuit_of_chunks`,
  `Cslib.Circuits.Circuit.unaryOpSlotChunk`,
  `Cslib.Circuits.Circuit.unaryOpSlotChunk_inSpace`,
  `Cslib.Circuits.Circuit.flatten_unaryOpSlotChunk`,
  `Cslib.Circuits.Circuit.flatten_unaryOpSlotChunks`,
  `Cslib.Circuits.Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`: logspace uniformity
  bridges to `Circuit.encCircuit`.
-/

public section

namespace Cslib.Circuits

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.Complexity.CircuitValue

namespace Circuit

/-! ### Typed combinators: `appendFamily` and `stepChain` -/

section Combinators

variable {σ : Signature} {U : Type*}

/-- Bundle `k` shared-input circuits of `m` outputs each into a single `k * m`-output circuit. -/
def appendFamily {n m : ℕ} : {k : ℕ} → (Fin k → Circuit σ n m) → Circuit σ n (k * m)
  | 0, _ => wiring σ (fun i => Fin.elim0 (Fin.cast (Nat.zero_mul m) i))
  | k + 1, cs =>
    (wiring σ (Fin.cast (Nat.succ_mul k m))).comp
      ((appendFamily (fun j => cs j.castSucc)).append (cs (Fin.last k)))

/-- Block `j` of `appendFamily cs` evaluates to `(cs j).eval I x`. -/
theorem block_eval_appendFamily (I : Interpretation σ U) {n m k : ℕ}
    (cs : Fin k → Circuit σ n m) (x : Fin n → U) (j : Fin k) :
    BitString.block ((appendFamily cs).eval I x) j = (cs j).eval I x := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    funext i
    simp only [BitString.block_apply, appendFamily, eval_comp, eval_wiring, eval_append,
      Function.comp_apply]
    refine j.lastCases ?_ fun j' => ?_
    · rw [show Fin.cast (Nat.succ_mul k m) (finProdFinEquiv (Fin.last k, i)) =
          Fin.natAdd (k * m) i from Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]),
        Fin.append_right]
    · rw [show Fin.cast (Nat.succ_mul k m) (finProdFinEquiv (j'.castSucc, i)) =
          Fin.castAdd m (finProdFinEquiv (j', i)) from Fin.ext (by simp [finProdFinEquiv]),
        Fin.append_left]
      exact congrFun (ih (fun t => cs t.castSucc) j') i

/-- The gate count of `appendFamily cs` is the sum of the component gate counts. -/
theorem size_appendFamily {n m k : ℕ} (cs : Fin k → Circuit σ n m) :
    (appendFamily cs).size = ∑ j : Fin k, (cs j).size := by
  induction k with
  | zero => simp [appendFamily]
  | succ k ih =>
    simp only [appendFamily, size_comp, size_wiring, size_append, add_zero,
      ih (fun j => cs j.castSucc), Fin.sum_univ_castSucc]

/-- When every component has size `s`, `appendFamily cs` has `k * s` gates. -/
theorem size_appendFamily_uniform {n m k s : ℕ} (cs : Fin k → Circuit σ n m)
    (hs : ∀ j, (cs j).size = s) : (appendFamily cs).size = k * s := by
  simp [size_appendFamily, hs]

/-- The depth of `appendFamily cs` is bounded by any uniform bound on its components. -/
theorem depth_appendFamily_le {n m k D : ℕ} (cs : Fin k → Circuit σ n m)
    (hD : ∀ j, (cs j).depth ≤ D) : (appendFamily cs).depth ≤ D :=
  match k, cs, hD with
  | 0, _, _ => by simp [appendFamily]
  | k + 1, cs, hD => (depth_comp_le _ _).trans <| by
      simpa [depth_wiring] using (depth_append_le _ _).trans
        (max_le (depth_appendFamily_le (fun j => cs j.castSucc) fun j => hD j.castSucc)
          (hD (Fin.last k)))

private theorem code_appendFamily {n m k : ℕ} (cs : Fin k → Circuit σ n m) :
    (appendFamily cs).code = appendCodes n (List.ofFn fun j => (cs j).code) := by
  induction k with
  | zero => simp [appendFamily, code_wiring]
  | succ k ih =>
    rw [appendFamily, code_comp,
      show (wiring σ (Fin.cast (Nat.succ_mul k m))).code = ([], List.range ((k + 1) * m)) by
        simpa using code_wiring_eq_map (σ := σ) (f := Fin.cast (Nat.succ_mul k m))
          (g := _root_.id) fun _ => rfl,
      compCode_range_left n ((k + 1) * m) _ (by simp [Circuit.code, Nat.succ_mul]),
      code_append, ih (fun j => cs j.castSucc), List.ofFn_succ_last, appendCodes_append_singleton]

/-- Compose `t` indexed endomorphism circuits `step 0, …, step (t - 1)` in sequence. -/
@[expose] def stepChain {m : ℕ} (step : ℕ → Circuit σ m m) : ℕ → Circuit σ m m
  | 0 => wiring σ _root_.id
  | t + 1 => (step t).comp (stepChain step t)

/-- Base evaluation of `stepChain`. -/
@[simp] theorem eval_stepChain_zero (I : Interpretation σ U) {m : ℕ}
    (step : ℕ → Circuit σ m m) (x : Fin m → U) :
    (stepChain step 0).eval I x = x := by
  simp [stepChain]

/-- Inductive evaluation of `stepChain`. -/
@[simp] theorem eval_stepChain_succ (I : Interpretation σ U) {m : ℕ}
    (step : ℕ → Circuit σ m m) (t : ℕ) (x : Fin m → U) :
    (stepChain step (t + 1)).eval I x = (step t).eval I ((stepChain step t).eval I x) := by
  simp [stepChain]

/-- Exact size of `stepChain` when every stage `< t` has size `S`. -/
theorem size_stepChain {m t S : ℕ} (step : ℕ → Circuit σ m m)
    (hs : ∀ s < t, (step s).size = S) : (stepChain step t).size = t * S := by
  induction t with
  | zero => simp [stepChain]
  | succ t ih =>
    rw [stepChain, size_comp, ih (fun s h => hs s (Nat.lt_succ_of_lt h)),
      hs t (Nat.lt_succ_self t), Nat.succ_mul]

/-- Depth bound for `stepChain` when every stage `< t` has depth at most `D`. -/
theorem depth_stepChain_le {m t D : ℕ} (step : ℕ → Circuit σ m m)
    (hD : ∀ s < t, (step s).depth ≤ D) : (stepChain step t).depth ≤ t * D := by
  induction t with
  | zero => simp [stepChain]
  | succ t ih =>
    exact (depth_comp_le _ _).trans <| (add_comm _ _).trans_le <| Nat.succ_mul t D ▸
      Nat.add_le_add (ih fun s h => hD s (Nat.lt_succ_of_lt h)) (hD t (Nat.lt_succ_self t))

/-- Every output wire of `c` is produced by a gate (no input-to-output pass-through). -/
@[expose] def GateOutputs {n m : ℕ} (c : Circuit σ n m) : Prop :=
  ∀ j : Fin m, n ≤ (c.outputs j).toNat

/-- In serialized form, `GateOutputs c` means every valid output wire index is at least `n`. -/
theorem GateOutputs.getD_ge {n m : ℕ} {c : Circuit σ n m} (h : c.GateOutputs) {i : ℕ}
    (hi : i < m) : n ≤ c.code.2.getD i 0 := by
  simpa [Circuit.code, List.getD_eq_getElem?_getD, hi] using h ⟨i, hi⟩

/-- `Circuit.oneGate` always has gate-produced output. -/
theorem GateOutputs.oneGate {n : ℕ} (op : σ.Op) (args : Fin (σ.Arity op) → Fin n) :
    (Circuit.oneGate op args).GateOutputs :=
  fun _ => by simp [Circuit.oneGate, Wire.toNat_gate]

/-- `Circuit.append` preserves `GateOutputs`. -/
theorem GateOutputs.append {n m p : ℕ} {c : Circuit σ n m} {d : Circuit σ n p}
    (hc : c.GateOutputs) (hd : d.GateOutputs) : (c.append d).GateOutputs :=
  Fin.addCases (fun i => by simpa [Circuit.append, Wire.toNat_castAdd] using hc i) fun i => by
    have := hd i
    simp only [Circuit.append, Fin.append_right, Function.comp_apply, Program.appendedWire_toNat,
      Program.appendWireCode]
    split_ifs <;> omega

/-- `d.comp c` has `GateOutputs` whenever `d` does. -/
theorem GateOutputs.comp {n m p : ℕ} {d : Circuit σ m p} {c : Circuit σ n m}
    (hd : d.GateOutputs) : (d.comp c).GateOutputs := fun j => by
  have := hd j
  simp only [Circuit.comp, Function.comp_apply, Program.appendedWire_toNat, Program.appendWireCode]
  split_ifs <;> omega

private theorem GateOutputs.wiring_comp {n m p : ℕ} (f : Fin p → Fin m) {c : Circuit σ n m}
    (hc : c.GateOutputs) : ((Circuit.wiring σ f).comp c).GateOutputs := fun j => by
  simpa [Circuit.comp, Circuit.wiring, Program.appendedWire_toNat, Program.appendWireCode] using
    hc (f j)

/-- A gate formula `(Formula.gate op args).toCircuit` always has `GateOutputs`. -/
theorem GateOutputs.formula_gate {n : ℕ} (op : σ.Op) (args : Fin (σ.Arity op) → Formula σ n) :
    (Formula.gate op args).toCircuit.GateOutputs :=
  GateOutputs.comp (GateOutputs.oneGate op _root_.id)

/-- `Circuit.pi` preserves `GateOutputs`. -/
theorem GateOutputs.pi {n k : ℕ} {cs : Fin k → Circuit σ n 1}
    (h : ∀ j, (cs j).GateOutputs) : (Circuit.pi cs).GateOutputs := by
  induction k with
  | zero => exact fun j => j.elim0
  | succ k ih => exact GateOutputs.append (ih fun j => h j.castSucc) (h (Fin.last k))

/-- `Circuit.appendFamily` preserves `GateOutputs`. -/
theorem GateOutputs.appendFamily {n m k : ℕ} {cs : Fin k → Circuit σ n m}
    (h : ∀ j, (cs j).GateOutputs) : (Circuit.appendFamily cs).GateOutputs :=
  match k, cs, h with
  | 0, _, _ => fun j => Fin.elim0 (Fin.cast (Nat.zero_mul m) j)
  | _ + 1, _, h => GateOutputs.wiring_comp _
      (GateOutputs.append (GateOutputs.appendFamily fun j => h j.castSucc) (h (Fin.last _)))

end Combinators

/-! ### Bounded-arity wire mapping and code lookup lemmas -/

section Helpers

private theorem length_code_snd {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.code.2.length = m := by
  simp [Circuit.code]

private theorem shiftCodeWire_inSpace :
    ComputableInSpaceWithOutput (fun q : (ℕ × ℕ) × ℕ => shiftCodeWire q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encNat) encNat) encNat
      (fun q => (encProd (encProd encNat encNat) encNat q).length) := by
  space [shiftCodeWire]

/-- Unroll `List.map f l` up to `K` entries in linear workspace without an arity-sized loop. -/
def mapTake (K : ℕ) (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  match K with
  | 0 => []
  | K + 1 => if l.isEmpty then [] else f (l.headD 0) :: mapTake K f l.tail

/-- When `l.length ≤ K`, `mapTake K f l` agrees with `l.map f`. -/
theorem mapTake_eq_map {K : ℕ} (f : ℕ → ℕ) {l : List ℕ} (hl : l.length ≤ K) :
    mapTake K f l = l.map f := by
  induction K generalizing l with
  | zero => cases l with | nil => rfl | cons _ _ => simp at hl
  | succ K ih =>
    cases l with
    | nil => rfl
    | cons _ _ => simpa [mapTake] using ih (by simpa using Nat.le_of_succ_le_succ hl)

/-- Unrolled `mapTake K` preserves `ComputableInSpaceWithOutput` under any budget-preserving
elementwise
map. -/
theorem budget_mapTake (K : ℕ) {α : Type} {enc : α ↪ List Bool}
    {Bs : α → ℕ} {f : α → ℕ → ℕ} {l : α → List ℕ}
    (hf : ∀ {w : α → ℕ}, ComputableInSpaceWithOutput w enc encNat Bs →
      ComputableInSpaceWithOutput (fun a => f a (w a)) enc encNat Bs)
    (hl : ComputableInSpaceWithOutput l enc (encList encNat) Bs) :
    ComputableInSpaceWithOutput (fun a => mapTake K (f a) (l a)) enc (encList encNat) Bs := by
  induction K generalizing l with
  | zero => exact budget_const []
  | succ K ih =>
    exact budget_ite (budget_isEmpty hl) (budget_const [])
      (budget_cons (hf (budget_headD 0 hl)) (ih (budget_tail hl)))

private theorem budget_mapGate {α β Op : Type} {encB : β ↪ List Bool} {encOp : Op ↪ List Bool}
    (K : ℕ) (enc : α ↪ List Bool) (f : β → ℕ → ℕ) (par : α → β) (g : α → Option (Op × List ℕ))
    (hf : ComputableInSpaceWithOutput (fun p : β × ℕ => f p.1 p.2) (encProd encB encNat) encNat
      fun p => (encProd encB encNat p).length)
    (hpar : ComputableInSpaceWithOutput par enc encB fun a => (enc a).length)
    (hg : ComputableInSpaceWithOutput g enc (encSilentOption (encGate encOp))
      fun a => (enc a).length) :
    ComputableInSpaceWithOutput
      (fun a => (g a).map fun gate => (gate.1, mapTake K (f (par a)) gate.2))
      enc (encSilentOption (encGate encOp)) (fun a => (enc a).length) := by
  have hbranch : ComputableInSpaceWithOutput
      (fun q : β × (Op × List ℕ) => some (q.2.1, mapTake K (f q.1) q.2.2))
      (encProd encB (encGate encOp)) (encSilentOption (encGate encOp))
      (fun q => (encProd encB (encGate encOp) q).length) :=
    budget_optionSome (budget_prod (fst' (snd _ _))
      (budget_mapTake K (fun hw => budget_comp_linear hf (budget_prod (fst _ _) hw))
        (snd' (snd _ _))))
  refine (budget_comp_linear (optionElimSnd (encP := encB) (encA := encGate encOp)
    (encE := encSilentOption (encGate encOp)) (budget_const none) hbranch)
    (budget_prod hpar hg)).of_enc_eq fun a => ?_
  cases g a <;> rfl

/-- Over a signature with arity bounded by `K`, every serialized gate of `c` has at most `K`
input wires. -/
theorem gate_arity_le {σ : Signature} {n m K : ℕ}
    (hArity : ∀ op : σ.Op, σ.Arity op ≤ K) (c : Circuit σ n m) {i : ℕ}
    {g : σ.Op × List ℕ} (hg : c.code.1[i]? = some g) : g.2.length ≤ K := by
  have hmem : g ∈ c.code.1 := List.mem_of_getElem? hg
  rw [Circuit.code, Program.code_eq_ofFn_lines] at hmem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
  simpa using hArity (c.program.lines j).op

private theorem map_mapTake_gate {σ : Signature} {n m K : ℕ}
    (hArity : ∀ op : σ.Op, σ.Arity op ≤ K) (c : Circuit σ n m) (f : ℕ → ℕ) (i : ℕ) :
    (c.code.1[i]?.map fun g => (g.1, mapTake K f g.2)) =
      c.code.1[i]?.map fun g => (g.1, g.2.map f) := by
  rcases h : c.code.1[i]? with _ | g
  · rfl
  · simp [mapTake_eq_map _ (gate_arity_le hArity c h)]

private theorem shiftCodeWire_shiftCodeWire (n a b w : ℕ) :
    shiftCodeWire n a (shiftCodeWire n b w) = shiftCodeWire n (a + b) w := by
  simp only [shiftCodeWire]
  split_ifs <;> omega

private theorem getElem?_append_code_fst {σ : Signature} {n m p : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n p) (i : ℕ) :
    (c.append d).code.1[i]? =
      if i < c.size then c.code.1[i]?
      else d.code.1[i - c.size]?.map fun g => (g.1, g.2.map (shiftCodeWire n c.size)) := by
  simp [code_append, appendCode, List.getElem?_append]

private theorem getD_append_code_snd {σ : Signature} {n m p : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n p) (i : ℕ) :
    (c.append d).code.2.getD i 0 =
      if i < m then c.code.2.getD i 0
      else if i < m + p then shiftCodeWire n c.size (d.code.2.getD (i - m) 0)
      else 0 := by
  simp only [code_append, appendCode, List.getD_eq_getElem?_getD, List.getElem?_append,
    length_code_snd, length_code_fst]
  split_ifs with hi hi2
  · rfl
  · simp [List.getElem?_eq_getElem ((length_code_snd d).symm ▸ (show i - m < p by omega))]
  · simp [List.getElem?_eq_none ((length_code_snd d).symm ▸ (show p ≤ i - m by omega))]

private theorem getElem?_comp_code_fst {σ : Signature} {n m p : ℕ}
    (d : Circuit σ m p) (c : Circuit σ n m) (i : ℕ) :
    (d.comp c).code.1[i]? =
      if i < c.size then c.code.1[i]?
      else d.code.1[i - c.size]?.map fun g => (g.1, g.2.map (compCodeWire n c.code)) := by
  simp [code_comp, compCode, List.getElem?_append]

private theorem getD_comp_code_snd {σ : Signature} {n m p : ℕ}
    (d : Circuit σ m p) (c : Circuit σ n m) (i : ℕ) :
    (d.comp c).code.2.getD i 0 =
      if i < p then compCodeWire n c.code (d.code.2.getD i 0) else 0 := by
  split_ifs with hi
  · simp [code_comp, compCode, length_code_snd, hi]
  · simp [code_comp, compCode, length_code_snd, Nat.le_of_not_lt hi]

private theorem getD_appendCodes_snd {Op : Type*} (n m : ℕ)
    {codes : List (List (Op × List ℕ) × List ℕ)} {pref : ℕ → ℕ}
    (hg : IsCodePrefix codes Prod.fst pref)
    (hout : ∀ c ∈ codes, c.2.length = m) (i : ℕ) :
    (appendCodes n codes).2.getD i 0 =
      if h : 0 < m ∧ i / m < codes.length then
        shiftCodeWire n (pref (i / m)) (codes[i / m].2.getD (i % m) 0)
      else 0 := by
  obtain ⟨he, ho⟩ := getElem?_appendCodes_snd n hg (p := fun j => j * m)
    ⟨Nat.zero_mul _, fun j hj => by rw [Nat.succ_mul, hout _ (List.getElem_mem hj)]⟩ i
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [he _ h.2 (Nat.div_mul_le_self i m) (Nat.succ_mul (i / m) m ▸ Nat.lt_div_mul_add h.1),
      ← Nat.mod_eq_sub_div_mul, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem ((hout _ (List.getElem_mem h.2)).symm ▸ Nat.mod_lt i h.1)]
    rfl
  · rw [ho (Nat.le_of_not_lt fun hlt => by
      have hm : 0 < m := Nat.pos_of_ne_zero fun hz => by simp [hz] at hlt
      exact h ⟨hm, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩)]
    rfl

end Helpers

/-! ### `LinearSpaceCodeOn` and compositional rules -/

/-- A circuit family `C : (a : α) → P a → Circuit σ (n a) (m a)` has a *linear-space code
specification on `P`* when its input/output widths and total linear-space gate/output/size
functions agree with `C a h` on every `a` satisfying `P a`. -/
structure LinearSpaceCodeOn {σ : Signature} {α : Type} (P : α → Prop)
    {n m : α → ℕ} (C : (a : α) → P a → Circuit σ (n a) (m a))
    (enc : α ↪ List Bool) (encOp : σ.Op ↪ List Bool) : Prop where
  /-- Input wire count computable in linear space. -/
  input_inSpace : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length
  /-- Output wire count computable in linear space. -/
  outputCount_inSpace : ComputableInSpaceWithOutput m enc encNat fun a => (enc a).length
  /-- Gate count agreeing with `(C a h).size` on `P`. -/
  size_inSpace : ∃ s : α → ℕ,
    ComputableInSpaceWithOutput s enc encNat (fun a => (enc a).length) ∧
    ∀ a (h : P a), s a = (C a h).size
  /-- Indexed gate lookup agreeing with `(C a h).code.1[i]?` on `P`. -/
  gate_inSpace : ∃ g : α × ℕ → Option (σ.Op × List ℕ),
    ComputableInSpaceWithOutput g (encProd enc encNat) (encSilentOption (encGate encOp))
      (fun p => (encProd enc encNat p).length) ∧
    ∀ a (h : P a) i, g (a, i) = (C a h).code.1[i]?
  /-- Indexed output wire lookup agreeing with `(C a h).code.2.getD i 0` on `P`. -/
  out_inSpace : ∃ o : α × ℕ → ℕ,
    ComputableInSpaceWithOutput o (encProd enc encNat) encNat
      (fun p => (encProd enc encNat p).length) ∧
    ∀ a (h : P a) i, o (a, i) = (C a h).code.2.getD i 0

/-- Linear-space code specification for a total circuit family
`C : (a : α) → Circuit σ (n a) (m a)`. -/
abbrev LinearSpaceCode {σ : Signature} {α : Type}
    {n m : α → ℕ} (C : (a : α) → Circuit σ (n a) (m a))
    (enc : α ↪ List Bool) (encOp : σ.Op ↪ List Bool) : Prop :=
  LinearSpaceCodeOn (fun _ => True) (fun a _ => C a) enc encOp

namespace LinearSpaceCodeOn

variable {σ : Signature} {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
  {encOp : σ.Op ↪ List Bool}

/-- Transfer `LinearSpaceCodeOn` across circuits with equal serialized codes on `P`. -/
theorem of_code_eq {P : α → Prop} {n m : α → ℕ}
    {C₁ C₂ : (a : α) → P a → Circuit σ (n a) (m a)}
    (hC : LinearSpaceCodeOn P C₁ enc encOp)
    (heq : ∀ a (h : P a), (C₁ a h).code = (C₂ a h).code) :
    LinearSpaceCodeOn P C₂ enc encOp := by
  obtain ⟨hn, hm, ⟨s, hs, hseq⟩, ⟨g, hg, hgeq⟩, ⟨o, ho, hoeq⟩⟩ := hC
  refine ⟨hn, hm, ⟨s, hs, fun a h => ?_⟩, ⟨g, hg, fun a h i => ?_⟩, ⟨o, ho, fun a h i => ?_⟩⟩
  · rw [hseq a h, ← length_code_fst, heq a h, length_code_fst]
  · rw [hgeq a h i, heq a h]
  · rw [hoeq a h i, heq a h]

/-- Reindex a `LinearSpaceCodeOn` family along a linear-space map `f : α → β`. -/
theorem comp_param {P : α → Prop} {Q : β → Prop} {n m : β → ℕ}
    {C : (b : β) → Q b → Circuit σ (n b) (m b)}
    (hC : LinearSpaceCodeOn Q C encB encOp)
    {f : α → β} (hf : ComputableInSpaceWithOutput f enc encB fun a => (enc a).length)
    (hPQ : ∀ a, P a → Q (f a)) :
    LinearSpaceCodeOn P (fun a h => C (f a) (hPQ a h)) enc encOp := by
  obtain ⟨hn, hm, ⟨s, hs, hseq⟩, ⟨g, hg, hgeq⟩, ⟨o, ho, hoeq⟩⟩ := hC
  exact ⟨by space, by space,
    ⟨fun a => s (f a), by space, fun a h => hseq (f a) (hPQ a h)⟩,
    ⟨fun p => g (f p.1, p.2), by space, fun a h i => hgeq (f a) (hPQ a h) i⟩,
    ⟨fun p => o (f p.1, p.2), by space, fun a h i => hoeq (f a) (hPQ a h) i⟩⟩

/-- Restrict the domain predicate `P` to a stronger predicate `P'`. -/
theorem mono {P P' : α → Prop} {n m : α → ℕ}
    {C : (a : α) → P a → Circuit σ (n a) (m a)}
    (hC : LinearSpaceCodeOn P C enc encOp) (hP : ∀ a, P' a → P a) :
    LinearSpaceCodeOn P' (fun a h => C a (hP a h)) enc encOp :=
  hC.comp_param (of_inO ComputableInDegree.id'.inO_one) hP

/-- Pure wire relabeling `Circuit.wiring σ (sel a h)` with a linear-space wire selector. -/
theorem wiring {P : α → Prop} {n m : α → ℕ}
    (sel : (a : α) → P a → Fin (m a) → Fin (n a))
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (hm : ComputableInSpaceWithOutput m enc encNat fun a => (enc a).length)
    (f : α × ℕ → ℕ)
    (hf : ComputableInSpaceWithOutput f (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hfeq : ∀ a (h : P a) (i : Fin (m a)), f (a, i.val) = (sel a h i).val) :
    LinearSpaceCodeOn P (fun a h => Circuit.wiring σ (sel a h)) enc encOp := by
  refine ⟨hn, hm, ⟨fun _ => 0, by space, fun _ _ => rfl⟩,
    ⟨fun _ => none, by space, fun _ _ _ => by simp [code_wiring]⟩,
    ⟨fun p => if p.2 < m p.1 then f p else 0, by space, fun a h i => ?_⟩⟩
  simp only [code_wiring, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs with hi
  · simpa using hfeq a h ⟨i, hi⟩
  · rfl

/-- The identity circuit `Circuit.id σ (n a)` has a linear-space code specification. -/
theorem id {P : α → Prop} {n : α → ℕ}
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length) :
    LinearSpaceCodeOn P (fun a _ => Circuit.id σ (n a)) enc encOp :=
  wiring (fun _ _ => _root_.id) hn hn (fun p => p.2) (snd _ _) (fun _ _ _ => rfl)

/-- A single-gate circuit `Circuit.oneGate op (args a h)` with a fixed operation `op`. -/
theorem oneGate {P : α → Prop} {n : α → ℕ} (op : σ.Op)
    (args : (a : α) → P a → Fin (σ.Arity op) → Fin (n a))
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (f : Fin (σ.Arity op) → α → ℕ)
    (hf : ∀ j, ComputableInSpaceWithOutput (f j) enc encNat fun a => (enc a).length)
    (hfeq : ∀ a (h : P a) j, f j a = (args a h j).val) :
    LinearSpaceCodeOn P (fun a h => Circuit.oneGate op (args a h)) enc encOp := by
  have hlist : ∀ (k : ℕ) (g : Fin k → α → ℕ),
      (∀ j, ComputableInSpaceWithOutput (g j) enc encNat fun a => (enc a).length) →
      ComputableInSpaceWithOutput (fun a => List.ofFn fun j => g j a) enc (encList encNat)
        (fun a => (enc a).length) := fun k => by
    induction k with
    | zero => exact fun _ _ => budget_const []
    | succ k ih =>
      exact fun g hg => (budget_cons (hg 0) (ih (fun j => g j.succ) fun j => hg j.succ)).of_enc_eq
        fun _ => by rw [List.ofFn_succ]
  have hgate0 : ComputableInSpaceWithOutput (fun p : α × ℕ => (op, List.ofFn fun j => f j p.1))
      (encProd enc encNat) (encGate encOp) fun p => (encProd enc encNat p).length :=
    budget_prod (budget_const op)
      (budget_comp_linear (g := fun a => List.ofFn fun j => f j a)
        (hlist (σ.Arity op) f hf) (fst _ _))
  refine ⟨hn, by space, ⟨fun _ => 1, by space, fun _ _ => rfl⟩,
    ⟨fun p => if p.2 = 0 then some (op, List.ofFn fun j => f j p.1) else none, by space,
      fun a h i => by
        rw [code_oneGate]
        rcases i with _ | i <;> simp [hfeq a h]⟩,
    ⟨fun p => if p.2 = 0 then n p.1 else 0, by space, fun a h i => by
      rw [code_oneGate]
      rcases i with _ | i <;> simp⟩⟩

/-- Computable dependent conditional `dite` of two `LinearSpaceCodeOn` families. -/
theorem dite {P : α → Prop} {n m : α → ℕ} {cond : α → Bool}
    (hcond : ComputableInSpaceWithOutput cond enc encBool fun a => (enc a).length)
    {c₁ : (a : α) → P a ∧ cond a = true → Circuit σ (n a) (m a)}
    {c₂ : (a : α) → P a ∧ cond a = false → Circuit σ (n a) (m a)}
    (h₁ : LinearSpaceCodeOn (fun a => P a ∧ cond a = true) c₁ enc encOp)
    (h₂ : LinearSpaceCodeOn (fun a => P a ∧ cond a = false) c₂ enc encOp) :
    LinearSpaceCodeOn P
      (fun a h => if hc : cond a = true then c₁ a ⟨h, hc⟩
        else c₂ a ⟨h, Bool.eq_false_iff.mpr hc⟩)
      enc encOp := by
  obtain ⟨hn, hm, ⟨s₁, hs₁, hs₁eq⟩, ⟨g₁, hg₁, hg₁eq⟩, ⟨o₁, ho₁, ho₁eq⟩⟩ := h₁
  obtain ⟨_, _, ⟨s₂, hs₂, hs₂eq⟩, ⟨g₂, hg₂, hg₂eq⟩, ⟨o₂, ho₂, ho₂eq⟩⟩ := h₂
  refine ⟨hn, hm,
    ⟨fun a => if cond a then s₁ a else s₂ a, by space, fun a h => by
      by_cases hc : cond a = true <;> simp [hc, hs₁eq, hs₂eq, h]⟩,
    ⟨fun p => if cond p.1 then g₁ p else g₂ p, by space, fun a h i => by
      by_cases hc : cond a = true <;> simp [hc, hg₁eq, hg₂eq, h]⟩,
    ⟨fun p => if cond p.1 then o₁ p else o₂ p, by space, fun a h i => by
      by_cases hc : cond a = true <;> simp [hc, ho₁eq, ho₂eq, h]⟩⟩

/-- Shared-input `Circuit.append` preserves `LinearSpaceCodeOn` over bounded-arity signatures. -/
theorem append {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {n m p : α → ℕ}
    {c : (a : α) → P a → Circuit σ (n a) (m a)}
    {d : (a : α) → P a → Circuit σ (n a) (p a)}
    (hc : LinearSpaceCodeOn P c enc encOp)
    (hd : LinearSpaceCodeOn P d enc encOp) :
    LinearSpaceCodeOn P (fun a h => (c a h).append (d a h)) enc encOp := by
  obtain ⟨hn, hm, ⟨sc, hsc, hsceq⟩, ⟨gc, hgc, hgceq⟩, ⟨oc, hoc, hoceq⟩⟩ := hc
  obtain ⟨_, hp, ⟨sd, hsd, hsdeq⟩, ⟨gd, hgd, hgdeq⟩, ⟨od, hod, hodeq⟩⟩ := hd
  have hgdMap := budget_mapGate K (encProd enc encNat) (fun p w => shiftCodeWire p.1 p.2 w)
    (fun q => (n q.1, sc q.1)) (fun q => gd (q.1, q.2 - sc q.1))
    shiftCodeWire_inSpace (by space) (by space)
  refine ⟨hn, by space,
    ⟨fun a => sc a + sd a, by space, fun a h => by simp [hsceq a h, hsdeq a h]⟩,
    ⟨fun q => if q.2 < sc q.1 then gc q
        else (gd (q.1, q.2 - sc q.1)).map fun g =>
          (g.1, mapTake K (shiftCodeWire (n q.1) (sc q.1)) g.2),
      by space, fun a h i => by
        simp [getElem?_append_code_fst, hsceq a h, hgceq a h, hgdeq a h, map_mapTake_gate hArity]⟩,
    ⟨fun q => if q.2 < m q.1 then oc q
        else if q.2 < m q.1 + p q.1 then shiftCodeWire (n q.1) (sc q.1) (od (q.1, q.2 - m q.1))
        else 0,
      by space [shiftCodeWire], fun a h i => by
        simp only [getD_append_code_snd, hsceq a h, hoceq a h, hodeq a h]⟩⟩

/-- Sequential composition `Circuit.comp` preserves `LinearSpaceCodeOn` over bounded-arity
signatures. -/
theorem comp {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {n m p : α → ℕ}
    {d : (a : α) → P a → Circuit σ (m a) (p a)}
    {c : (a : α) → P a → Circuit σ (n a) (m a)}
    (hd : LinearSpaceCodeOn P d enc encOp)
    (hc : LinearSpaceCodeOn P c enc encOp) :
    LinearSpaceCodeOn P (fun a h => (d a h).comp (c a h)) enc encOp := by
  obtain ⟨hn, hm, ⟨sc, hsc, hsceq⟩, ⟨gc, hgc, hgceq⟩, ⟨oc, hoc, hoceq⟩⟩ := hc
  obtain ⟨_, hp, ⟨sd, hsd, hsdeq⟩, ⟨gd, hgd, hgdeq⟩, ⟨od, hod, hodeq⟩⟩ := hd
  let wireFn (q : α × ℕ) : ℕ :=
    if q.2 < m q.1 then oc q else n q.1 + sc q.1 + (q.2 - m q.1)
  have hwire : ComputableInSpaceWithOutput wireFn (encProd enc encNat) encNat
      fun q => (encProd enc encNat q).length := by space [wireFn]
  have hwire_eq (a : α) (h : P a) (w : ℕ) :
      wireFn (a, w) = compCodeWire (n a) (c a h).code w := by
    simp only [wireFn, compCodeWire, length_code_snd, length_code_fst, hoceq a h w, hsceq a h]
  have hgdMap := budget_mapGate K (encProd enc encNat) (fun a w => wireFn (a, w)) Prod.fst
    (fun q => gd (q.1, q.2 - sc q.1)) hwire (by space) (by space)
  refine ⟨hn, hp,
    ⟨fun a => sc a + sd a, by space, fun a h => by simp [hsceq a h, hsdeq a h]⟩,
    ⟨fun q => if q.2 < sc q.1 then gc q
        else (gd (q.1, q.2 - sc q.1)).map fun g => (g.1, mapTake K (fun w => wireFn (q.1, w)) g.2),
      by space, fun a h i => by
        simp [getElem?_comp_code_fst, hsceq a h, hgceq a h, hgdeq a h,
          map_mapTake_gate hArity, hwire_eq a h]⟩,
    ⟨fun q => if q.2 < p q.1 then wireFn (q.1, od q) else 0, by space [wireFn], fun a h i => by
      simp only [getD_comp_code_snd, hwire_eq a h, hodeq a h]⟩⟩

private theorem appendFamily_of_prefix {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n m : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) (m a)}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (pref locate : α × ℕ → ℕ)
    (hpref : ComputableInSpaceWithOutput pref (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hloc : ComputableInSpaceWithOutput locate (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hpref0 : ∀ a, P a → pref (a, 0) = 0)
    (hpref_step : ∀ a (h : P a) j (hj : j < k a),
      pref (a, j + 1) = pref (a, j) + (cs a h ⟨j, hj⟩).size)
    (hloc_spec : ∀ a, P a → ∀ i, i < pref (a, k a) →
      locate (a, i) < k a ∧ pref (a, locate (a, i)) ≤ i ∧ i < pref (a, locate (a, i) + 1)) :
    LinearSpaceCodeOn P (fun a h => Circuit.appendFamily (cs a h)) enc encOp := by
  obtain ⟨hn', hm', _, ⟨gc, hgc, hgceq⟩, ⟨oc, hoc, hoceq⟩⟩ := hcs
  have hn := budget_comp_linear (g := fun p : α × ℕ => n p.1) (f := fun a => (a, 0)) hn' (by space)
  have hm := budget_comp_linear (g := fun p : α × ℕ => m p.1) (f := fun a => (a, 0)) hm' (by space)
  have hgcMap := budget_mapGate K (encProd enc encNat) (fun p w => shiftCodeWire p.1 p.2 w)
    (fun q => (n q.1, pref (q.1, locate q)))
    (fun q => gc ((q.1, locate q), q.2 - pref (q.1, locate q)))
    shiftCodeWire_inSpace (by space) (by space)
  have hgate_pref (a : α) (h : P a) :
      IsCodePrefix (List.ofFn fun j => (cs a h j).code) Prod.fst (fun j => pref (a, j)) :=
    ⟨hpref0 a h, fun j hj => by simpa [hj] using hpref_step a h j (by simpa using hj)⟩
  refine ⟨hn, by space,
    ⟨fun a => pref (a, k a), by space, fun a h => by
      rw [← length_code_fst, code_appendFamily,
        length_appendCodes_eq_pref (n a) (hgate_pref a h), List.length_ofFn]⟩,
    ⟨fun q => if q.2 < pref (q.1, k q.1) then
        (gc ((q.1, locate q), q.2 - pref (q.1, locate q))).map fun g =>
          (g.1, mapTake K (shiftCodeWire (n q.1) (pref (q.1, locate q))) g.2)
        else none,
      by space, fun a h i => by
        dsimp only
        have hcodes := getElem?_appendCodes_fst (n a) (hgate_pref a h) i
        rw [code_appendFamily]
        split_ifs with hi
        · obtain ⟨hj, hlo, hhi⟩ := hloc_spec a h i hi
          rw [hcodes.1 _ (by simpa using hj) hlo hhi, List.getElem_ofFn,
            hgceq _ ⟨h, hj⟩ _, map_mapTake_gate hArity]
        · exact (hcodes.2 (by simpa using Nat.le_of_not_lt hi)).symm⟩,
    ⟨fun q => if 0 < m q.1 ∧ q.2 / m q.1 < k q.1 then
        shiftCodeWire (n q.1) (pref (q.1, q.2 / m q.1)) (oc ((q.1, q.2 / m q.1), q.2 % m q.1))
        else 0,
      by space [shiftCodeWire], fun a h i => by
        dsimp only
        rw [code_appendFamily, getD_appendCodes_snd (n a) (m a) (hgate_pref a h)
          (fun _ hc => (List.mem_ofFn.mp hc).elim fun _ h => h ▸ length_code_snd _) i]
        simp only [List.length_ofFn]
        split_ifs with hc
        · simp only [List.getElem_ofFn, hoceq (a, i / m a) ⟨h, hc.2⟩ (i % m a)]
        · rfl⟩⟩

/-- Shared-input `Circuit.appendFamily` with uniform component gate counts. -/
theorem appendFamily {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n m : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) (m a)}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) (j₁ j₂ : Fin (k a)), (cs a h j₁).size = (cs a h j₂).size) :
    LinearSpaceCodeOn P (fun a h => Circuit.appendFamily (cs a h)) enc encOp := by
  obtain ⟨s, hs, hseq⟩ := hcs.size_inSpace
  refine appendFamily_of_prefix hArity hk hcs
    (fun p => p.2 * s (p.1, 0)) (fun p => p.2 / s (p.1, 0)) (by space) (by space)
    (fun _ _ => Nat.zero_mul _) (fun a h j hj => by
      rw [Nat.succ_mul, hseq (a, 0) ⟨h, Nat.zero_lt_of_lt hj⟩,
        hsize a h ⟨j, hj⟩ ⟨0, Nat.zero_lt_of_lt hj⟩]) fun a _ i hi => by
    have hpos : 0 < s (a, 0) := Nat.pos_of_ne_zero fun hz => by simp [hz] at hi
    exact ⟨(Nat.div_lt_iff_lt_mul hpos).mpr hi, Nat.mul_comm _ _ ▸ Nat.mul_div_le i _,
      Nat.succ_mul .. ▸ Nat.mul_comm (i / _) _ ▸
        (Nat.lt_mul_div_succ i hpos).trans_eq (Nat.mul_succ ..)⟩

private theorem pi_of_appendFamily {P : α → Prop} {k n : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) 1}
    (hfam : LinearSpaceCodeOn P (fun a h => Circuit.appendFamily (cs a h)) enc encOp) :
    LinearSpaceCodeOn P (fun a h => Circuit.pi (cs a h)) enc encOp := by
  obtain ⟨hn', _, ⟨s, hs, hseq⟩, ⟨g, hg, hgeq⟩, ⟨o, ho, hoeq⟩⟩ := hfam
  refine ⟨hn', hk,
    ⟨s, hs, fun a h => by rw [hseq a h, ← length_code_fst, code_appendFamily, ← code_pi,
      length_code_fst]⟩,
    ⟨g, hg, fun a h i => by rw [hgeq a h i, code_appendFamily, ← code_pi]⟩,
    ⟨o, ho, fun a h i => by rw [hoeq a h i, code_appendFamily, ← code_pi]⟩⟩

/-- Shared-input `Circuit.pi` with arbitrary linear-space prefix sums `pref` and block locator
`locate`. -/
theorem pi_of_prefix {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) 1}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (pref locate : α × ℕ → ℕ)
    (hpref : ComputableInSpaceWithOutput pref (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hloc : ComputableInSpaceWithOutput locate (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length)
    (hpref0 : ∀ a, P a → pref (a, 0) = 0)
    (hpref_step : ∀ a (h : P a) j (hj : j < k a),
      pref (a, j + 1) = pref (a, j) + (cs a h ⟨j, hj⟩).size)
    (hloc_spec : ∀ a, P a → ∀ i, i < pref (a, k a) →
      locate (a, i) < k a ∧ pref (a, locate (a, i)) ≤ i ∧ i < pref (a, locate (a, i) + 1)) :
    LinearSpaceCodeOn P (fun a h => Circuit.pi (cs a h)) enc encOp :=
  pi_of_appendFamily hk
    (appendFamily_of_prefix hArity hk hcs pref locate hpref hloc hpref0 hpref_step hloc_spec)

/-- Shared-input `Circuit.pi` with uniform component gate counts. -/
theorem pi_uniform {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {cs : (a : α) → P a → Fin (k a) → Circuit σ (n a) 1}
    (hcs : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => cs p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) (j₁ j₂ : Fin (k a)), (cs a h j₁).size = (cs a h j₂).size) :
    LinearSpaceCodeOn P (fun a h => Circuit.pi (cs a h)) enc encOp :=
  pi_of_appendFamily hk (appendFamily hArity hk hcs hsize)

private theorem pi_const_fin {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {n : α → ℕ} (k : ℕ)
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    {cs : Fin k → (a : α) → P a → Circuit σ (n a) 1}
    (hcs : ∀ j, LinearSpaceCodeOn P (cs j) enc encOp) :
    LinearSpaceCodeOn P (fun a h => Circuit.pi fun j => cs j a h) enc encOp := by
  induction k with
  | zero =>
    exact wiring (fun _ _ => Fin.elim0) hn (budget_const 0) (fun _ => 0) (budget_const 0)
      (fun _ _ j => j.elim0)
  | succ k ih => exact append hArity (ih (fun j => hcs j.castSucc)) (hcs (Fin.last k))

/-- Input formula `(Formula.input (w a h)).toCircuit` has a linear-space code specification. -/
theorem formula_input {P : α → Prop} {n : α → ℕ}
    (w : (a : α) → P a → Fin (n a))
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (f : α → ℕ)
    (hf : ComputableInSpaceWithOutput f enc encNat fun a => (enc a).length)
    (hfeq : ∀ a (h : P a), f a = (w a h).val) :
    LinearSpaceCodeOn P (fun a h => (Formula.input (σ := σ) (w a h)).toCircuit) enc encOp :=
  wiring (fun a h _ => w a h) hn (budget_const 1) (fun p => f p.1)
    (budget_comp_linear hf (fst _ _)) (fun a h _ => hfeq a h)

/-- Gate formula `(Formula.gate op (args a h)).toCircuit` preserves `LinearSpaceCodeOn`. -/
theorem formula_gate {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {n : α → ℕ} (op : σ.Op)
    (args : (a : α) → P a → Fin (σ.Arity op) → Formula σ (n a))
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (hargs : ∀ j, LinearSpaceCodeOn P (fun a h => (args a h j).toCircuit) enc encOp) :
    LinearSpaceCodeOn P (fun a h => (Formula.gate op (args a h)).toCircuit) enc encOp :=
  comp hArity
    (oneGate op (fun _ _ => _root_.id) (budget_const (σ.Arity op)) (fun j _ => j.val)
      (fun j => budget_const j.val) (fun _ _ _ => rfl))
    (pi_const_fin hArity (σ.Arity op) hn hargs)

/-! ### Uniform-step sequential chains (`stepChain`) -/

section StepChain

private theorem getD_stepChain_snd {σ : Signature} {m t S : ℕ}
    (step : ℕ → Circuit σ m m) (hsize : ∀ s < t, (step s).size = S)
    (hgate : ∀ s < t, (step s).GateOutputs) :
    ∀ s ≤ t, ∀ w < m,
      (Circuit.stepChain step s).code.2.getD w 0 =
        if s = 0 then w
        else m + (s - 1) * S + ((step (s - 1)).code.2.getD w 0 - m) := by
  rintro (_ | s) hs w hw
  · simp [Circuit.stepChain, code_wiring, hw]
  · have hge := (hgate s (Nat.lt_of_succ_le hs)).getD_ge hw
    have hsz := size_stepChain step (t := s) fun r hr => hsize r (hr.trans (Nat.lt_of_succ_le hs))
    rw [Circuit.stepChain, getD_comp_code_snd, ite_eq_left hw, compCodeWire, length_code_snd,
      length_code_fst, hsz, ite_eq_right (Nat.not_lt.mpr hge)]
    simp

private theorem getElem?_stepChain_fst {σ : Signature} {m t S : ℕ}
    (step : ℕ → Circuit σ m m) (hsize : ∀ s < t, (step s).size = S) :
    ∀ s ≤ t, ∀ j,
      (Circuit.stepChain step s).code.1[j]? =
        if j < s * S then
          ((step (j / S)).code.1[j % S]?).map fun g =>
            (g.1, g.2.map (compCodeWire m (Circuit.stepChain step (j / S)).code))
        else none := by
  intro s
  induction s with
  | zero => exact fun _ _ => by simp [Circuit.stepChain, code_wiring]
  | succ s ih =>
    intro hs j
    have hmul : (s + 1) * S = s * S + S := Nat.succ_mul s S
    rw [Circuit.stepChain, getElem?_comp_code_fst,
      size_stepChain step fun r hr => hsize r (by omega)]
    split_ifs with hj hj2 hj2
    · rw [ih (by omega) j, ite_eq_left hj]
    · omega
    · have hq : j / S = s := Nat.div_eq_of_lt_le (Nat.le_of_not_lt hj) hj2
      rw [hq, ← hq, ← Nat.mod_eq_sub_div_mul, hq]
    · simp [length_code_fst, hsize s (by omega), show S ≤ j - s * S by omega]

/-- Uniform-step `Circuit.stepChain` with gate-output stages preserves `LinearSpaceCodeOn` over
bounded-arity signatures. -/
theorem stepChain {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {m t : α → ℕ}
    (ht : ComputableInSpaceWithOutput t enc encNat fun a => (enc a).length)
    {step : (a : α) → P a → ℕ → Circuit σ (m a) (m a)}
    (hstep : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < t p.1)
      (fun p h => step p.1 h.1 p.2) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) s, s < t a → (step a h s).size = (step a h 0).size)
    (hstep_gate : ∀ a (h : P a) s, s < t a → (step a h s).GateOutputs) :
    LinearSpaceCodeOn P (fun a h => Circuit.stepChain (step a h) (t a)) enc encOp := by
  obtain ⟨hm', _, ⟨sStep, hsStep, hsStepEq⟩, ⟨gStep, hgStep, hgStepEq⟩,
    ⟨oStep, hoStep, hoStepEq⟩⟩ := hstep
  have hm := budget_comp_linear (g := fun p : α × ℕ => m p.1) (f := fun a => (a, 0)) hm' (by space)
  let s0 (a : α) : ℕ := sStep (a, 0)
  have hS : ComputableInSpaceWithOutput s0 enc encNat fun a => (enc a).length := by space [s0]
  have hsize' (a : α) (h : P a) (r : ℕ) (hr : r < t a) : (step a h r).size = s0 a :=
    (hsize a h r hr).trans (hsStepEq (a, 0) ⟨h, Nat.zero_lt_of_lt hr⟩).symm
  let wireFn (q : (α × ℕ) × ℕ) : ℕ :=
    if q.2 < m q.1.1 then
      if q.1.2 = 0 then q.2
      else m q.1.1 + (q.1.2 - 1) * s0 q.1.1 + (oStep ((q.1.1, q.1.2 - 1), q.2) - m q.1.1)
    else m q.1.1 + q.1.2 * s0 q.1.1 + (q.2 - m q.1.1)
  have hwire : ComputableInSpaceWithOutput wireFn (encProd (encProd enc encNat) encNat) encNat
      fun q => (encProd (encProd enc encNat) encNat q).length := by space [wireFn]
  have hwire_eq (a : α) (h : P a) (s : ℕ) (hs : s ≤ t a) (w : ℕ) :
      wireFn ((a, s), w) = compCodeWire (m a) (Circuit.stepChain (step a h) s).code w := by
    simp only [wireFn, compCodeWire, length_code_snd, length_code_fst,
      size_stepChain (step a h) fun r hr => hsize' a h r (hr.trans_le hs)]
    by_cases hw : w < m a
    · simp only [hw, ↓reduceIte,
        getD_stepChain_snd (step a h) (hsize' a h) (hstep_gate a h) s hs w hw]
      split_ifs with hs0
      · rfl
      · rw [hoStepEq (a, s - 1) ⟨h, show s - 1 < t a by omega⟩ w]
    · simp only [hw, ↓reduceIte]
  have hgMap := budget_mapGate K (encProd enc encNat) (fun p w => wireFn (p, w))
    (fun q => (q.1, q.2 / s0 q.1)) (fun q => gStep ((q.1, q.2 / s0 q.1), q.2 % s0 q.1))
    hwire (by space) (by space)
  refine ⟨hm, hm,
    ⟨fun a => t a * s0 a, by space, fun a h => (size_stepChain _ (hsize' a h)).symm⟩,
    ⟨fun q => if q.2 < t q.1 * s0 q.1 then
        (gStep ((q.1, q.2 / s0 q.1), q.2 % s0 q.1)).map fun g =>
          (g.1, mapTake K (fun w => wireFn ((q.1, q.2 / s0 q.1), w)) g.2)
        else none,
      by space, fun a h i => by
        dsimp only
        rw [getElem?_stepChain_fst (step a h) (hsize' a h) (t a) le_rfl i]
        split_ifs with hi
        · have hs_lt : i / s0 a < t a :=
            (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun hz => by simp [hz] at hi)).mpr hi
          simp [hgStepEq (a, i / s0 a) ⟨h, hs_lt⟩ (i % s0 a), map_mapTake_gate hArity,
            hwire_eq a h (i / s0 a) hs_lt.le]
        · rfl⟩,
    ⟨fun q => if q.2 < m q.1 then wireFn ((q.1, t q.1), q.2) else 0, by space [wireFn],
      fun a h i => by
        dsimp only
        split_ifs with hi
        · simp [hwire_eq a h (t a) le_rfl i, compCodeWire, length_code_snd, hi]
        · exact (List.getD_eq_default _ _ (length_code_snd _ ▸ Nat.le_of_not_lt hi)).symm⟩⟩

end StepChain

/-! ### Balanced trees (`Circuit.balanced`) with uniform leaf size -/

section Balanced

/-- Exact gate count of a nonempty balanced tree of `len` leaves of size `leafS` and operator size
`opS`. -/
private def balTreeSize (leafS opS len : ℕ) : ℕ :=
  len * leafS + (len - 1) * opS

private theorem take_one_drop_ofFn {β : Type*} {k : ℕ} (f : Fin k → β) {start : ℕ}
    (hs : start < k) : ((List.ofFn f).drop start).take 1 = [f ⟨start, hs⟩] :=
  List.ext_getElem (by grind) fun idx hidx _ => by
    obtain rfl : idx = 0 := by grind
    simp

private theorem size_balanced_slice {σ : Signature} {n r k leafS opS : ℕ}
    (op : Circuit σ (r + r) r) (unit : Circuit σ n r) (leaf : Fin k → Circuit σ n r)
    (hleafS : ∀ j, (leaf j).size = leafS) (hopS : op.size = opS)
    {start len : ℕ} (hlen : 1 ≤ len) (hbound : start + len ≤ k) :
    (Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).size =
      balTreeSize leafS opS len := by
  have hsub_len : (((List.ofFn leaf).drop start).take len).length = len := by grind
  have hmap :
      (((List.ofFn leaf).drop start).take len).map Circuit.size = List.replicate len leafS :=
    List.eq_replicate_iff.mpr ⟨by grind, fun _ hs => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop (List.mem_of_mem_take hc))
      exact hleafS t⟩
  rw [size_balanced op unit (by grind), hsub_len, hopS, hmap, List.sum_replicate,
    smul_eq_mul, balTreeSize]

private theorem balanced_slice_split {σ : Signature} {n r k : ℕ}
    (op : Circuit σ (r + r) r) (unit : Circuit σ n r) (leaf : Fin k → Circuit σ n r)
    {start len : ℕ} (hlen : 2 ≤ len) (hbound : start + len ≤ k) :
    Circuit.balanced op unit (((List.ofFn leaf).drop start).take len) =
      op.comp
        ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take (len / 2))).append
          (Circuit.balanced op unit
            (((List.ofFn leaf).drop (start + len / 2)).take (len - len / 2)))) := by
  have hsub_len : (((List.ofFn leaf).drop start).take len).length = len := by grind
  simp only [Circuit.balanced]
  rw [List.balancedFold_of_two_le (by omega), hsub_len, List.take_take,
    Nat.min_eq_left (by omega), List.drop_take, List.drop_drop]

private theorem size_pred_halves {len : ℕ} (hlen : 2 ≤ len) :
    (len / 2 - 1).size + 1 ≤ (len - 1).size ∧
    (len - len / 2 - 1).size + 1 ≤ (len - 1).size := by
  have hpos : 0 < (len - 1).size := Nat.pos_of_ne_zero fun h => by
    have := Nat.size_eq_zero.mp h
    omega
  have hbound (m : ℕ) (hm : m ≤ (len - 1) / 2) : m.size + 1 ≤ (len - 1).size := by
    have := Nat.lt_size_self (len - 1)
    have : 2 ^ (len - 1).size = 2 * 2 ^ ((len - 1).size - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    have := Nat.size_le.mpr (show m < 2 ^ ((len - 1).size - 1) by omega)
    omega
  exact ⟨hbound _ (by omega), hbound _ (by omega)⟩

/-- Closed-form relocated output wire `j` of a nonempty subtree `(start, len)` when every output
of `op` is a gate wire (`≥ r + r`). -/
private def balSubOut (n r leafS opS : ℕ) (oLeaf : ℕ × ℕ → ℕ) (oOp : ℕ → ℕ)
    (start len shift j : ℕ) : ℕ :=
  if len ≤ 1 then shiftCodeWire n shift (oLeaf (start, j))
  else
    let lS := balTreeSize leafS opS (len / 2)
    let rS := balTreeSize leafS opS (len - len / 2)
    n + shift + lS + rS + (oOp j - (r + r))

private theorem balSubOut_spec {σ : Signature} {n r k leafS opS : ℕ}
    (op : Circuit σ (r + r) r) (unit : Circuit σ n r) (leaf : Fin k → Circuit σ n r)
    (hleafS : ∀ j, (leaf j).size = leafS) (hopS : op.size = opS) (hop_gate : op.GateOutputs)
    (oLeaf : ℕ × ℕ → ℕ) (oOp : ℕ → ℕ)
    (hoLeaf : ∀ s (hs : s < k), ∀ j, oLeaf (s, j) = (leaf ⟨s, hs⟩).code.2.getD j 0)
    (hoOp : ∀ j, oOp j = op.code.2.getD j 0)
    {start len shift j : ℕ} (hlen : 1 ≤ len) (hbound : start + len ≤ k) (hj : j < r) :
    balSubOut n r leafS opS oLeaf oOp start len shift j =
      shiftCodeWire n shift
        ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).code.2.getD j 0) := by
  dsimp only [balSubOut]
  split_ifs with h1
  · obtain rfl : len = 1 := by omega
    simp [take_one_drop_ofFn leaf (by omega : start < k), Circuit.balanced,
      hoLeaf start (by omega) j]
  · have hL := size_balanced_slice op unit leaf hleafS hopS
      (start := start) (len := len / 2) (by omega) (by omega)
    have hR := size_balanced_slice op unit leaf hleafS hopS
      (start := start + len / 2) (len := len - len / 2) (by omega) (by omega)
    have hge := hop_gate.getD_ge hj
    rw [balanced_slice_split op unit leaf (by omega) hbound, getD_comp_code_snd, ite_eq_left hj,
      compCodeWire, length_code_snd, length_code_fst, size_append, hL, hR, hoOp j]
    simp only [shiftCodeWire]
    split_ifs <;> omega

private abbrev BalNavState (α : Type) := Option (α × ℕ × ℕ × ℕ × ℕ)

private abbrev encBalX {α : Type} (enc : α ↪ List Bool) : α × ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encProd enc (encProd encNat (encProd encNat (encProd encNat encNat)))

private def balNavStep {α : Type} (leafS opS : α → ℕ) : BalNavState α → BalNavState α
  | none => none
  | some (a, start, len, rem, shift) =>
    if len ≤ 1 then some (a, start, len, rem, shift)
    else
      let lLen := len / 2
      let rLen := len - lLen
      let lS := balTreeSize (leafS a) (opS a) lLen
      let rS := balTreeSize (leafS a) (opS a) rLen
      if rem < lS then some (a, start, lLen, rem, shift)
      else if rem < lS + rS then some (a, start + lLen, rLen, rem - lS, shift + lS)
      else some (a, start, len, rem, shift)

private theorem balNavStep_bounds {α : Type} (k leafS opS : α → ℕ) (a : α) (i : ℕ) :
    ∀ steps, ∃ st' len' rem' sh',
      (balNavStep leafS opS)^[steps] (some (a, 0, k a, i, 0)) = some (a, st', len', rem', sh') ∧
      st' + len' ≤ k a ∧ rem' + sh' = i
  | 0 => ⟨0, k a, i, 0, rfl, by omega, by omega⟩
  | steps + 1 => by
    obtain ⟨st', len', rem', sh', heq, hst, hsum⟩ := balNavStep_bounds k leafS opS a i steps
    rw [Function.iterate_succ_apply', heq, balNavStep]
    dsimp only
    split_ifs <;> first
      | exact ⟨st', len', rem', sh', rfl, hst, hsum⟩
      | exact ⟨st', len' / 2, rem', sh', rfl, by omega, hsum⟩
      | exact ⟨st' + len' / 2, len' - len' / 2, rem' - _, sh' + _, rfl, by omega, by omega⟩

private def balInternalWire {α : Type} (n r leafS opS : α → ℕ)
    (oLeaf : (α × ℕ) × ℕ → ℕ) (oOp : α × ℕ → ℕ) (p : (α × ℕ × ℕ × ℕ) × ℕ) : ℕ :=
  let lLen := p.1.2.2.1 / 2
  let rLen := p.1.2.2.1 - lLen
  let lS := balTreeSize (leafS p.1.1) (opS p.1.1) lLen
  let rS := balTreeSize (leafS p.1.1) (opS p.1.1) rLen
  if p.2 < r p.1.1 then
    balSubOut (n p.1.1) (r p.1.1) (leafS p.1.1) (opS p.1.1)
      (fun q => oLeaf ((p.1.1, q.1), q.2)) (fun j => oOp (p.1.1, j))
      p.1.2.1 lLen p.1.2.2.2 p.2
  else if p.2 < r p.1.1 + r p.1.1 then
    balSubOut (n p.1.1) (r p.1.1) (leafS p.1.1) (opS p.1.1)
      (fun q => oLeaf ((p.1.1, q.1), q.2)) (fun j => oOp (p.1.1, j))
      (p.1.2.1 + lLen) rLen (p.1.2.2.2 + lS) (p.2 - r p.1.1)
  else n p.1.1 + p.1.2.2.2 + lS + rS + (p.2 - (r p.1.1 + r p.1.1))

private def balDecodeGate {α Op : Type} (K : ℕ) (n r leafS opS : α → ℕ)
    (gLeaf : (α × ℕ) × ℕ → Option (Op × List ℕ)) (gOp : α × ℕ → Option (Op × List ℕ))
    (oLeaf : (α × ℕ) × ℕ → ℕ) (oOp : α × ℕ → ℕ) (st : BalNavState α) :
    Option (Op × List ℕ) :=
  st.elim none fun x =>
    if x.2.2.1 ≤ 1 then
      (gLeaf ((x.1, x.2.1), x.2.2.2.1)).map fun g =>
        (g.1, mapTake K (shiftCodeWire (n x.1) x.2.2.2.2) g.2)
    else
      let lS := balTreeSize (leafS x.1) (opS x.1) (x.2.2.1 / 2)
      let rS := balTreeSize (leafS x.1) (opS x.1) (x.2.2.1 - x.2.2.1 / 2)
      (gOp (x.1, x.2.2.2.1 - (lS + rS))).map fun g =>
        (g.1, mapTake K
          (fun w => balInternalWire n r leafS opS oLeaf oOp
            ((x.1, x.2.1, x.2.2.1, x.2.2.2.2), w)) g.2)

private theorem balNavStep_spec {σ : Signature} {α : Type} {K : ℕ}
    (hArity : ∀ op : σ.Op, σ.Arity op ≤ K) {n r k leafS opS : α → ℕ}
    (a : α) (op : Circuit σ (r a + r a) (r a)) (unit : Circuit σ (n a) (r a))
    (leaf : Fin (k a) → Circuit σ (n a) (r a))
    (hleafS : ∀ j, (leaf j).size = leafS a) (hopS : op.size = opS a)
    (hop_gate : op.GateOutputs)
    {gLeaf : (α × ℕ) × ℕ → Option (σ.Op × List ℕ)} {gOp : α × ℕ → Option (σ.Op × List ℕ)}
    {oLeaf : (α × ℕ) × ℕ → ℕ} {oOp : α × ℕ → ℕ}
    (hgLeaf : ∀ s (hs : s < k a) i, gLeaf ((a, s), i) = (leaf ⟨s, hs⟩).code.1[i]?)
    (hgOp : ∀ i, gOp (a, i) = op.code.1[i]?)
    (hoLeaf : ∀ s (hs : s < k a) j, oLeaf ((a, s), j) = (leaf ⟨s, hs⟩).code.2.getD j 0)
    (hoOp : ∀ j, oOp (a, j) = op.code.2.getD j 0) :
    ∀ steps start len rem shift,
      1 ≤ len → start + len ≤ k a → rem < balTreeSize (leafS a) (opS a) len →
      (len - 1).size ≤ steps →
      balDecodeGate K n r leafS opS gLeaf gOp oLeaf oOp
        ((balNavStep leafS opS)^[steps] (some (a, start, len, rem, shift))) =
      ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take len)).code.1[rem]?).map
        fun g => (g.1, g.2.map (shiftCodeWire (n a) shift)) := by
  have hleaf (steps start rem shift : ℕ) (hst : start < k a) :
      balDecodeGate K n r leafS opS gLeaf gOp oLeaf oOp
        ((balNavStep leafS opS)^[steps] (some (a, start, 1, rem, shift))) =
      ((Circuit.balanced op unit (((List.ofFn leaf).drop start).take 1)).code.1[rem]?).map
        fun g => (g.1, g.2.map (shiftCodeWire (n a) shift)) := by
    rw [Function.iterate_fixed (by simp [balNavStep])]
    simp [balDecodeGate, take_one_drop_ofFn leaf hst, Circuit.balanced, hgLeaf start hst,
      map_mapTake_gate hArity]
  intro steps
  induction steps with
  | zero =>
    intro start len rem shift hlen hbound _ hsteps
    have := Nat.size_eq_zero.mp (Nat.eq_zero_of_le_zero hsteps)
    exact (show len = 1 by omega) ▸ hleaf 0 start rem shift (by omega)
  | succ steps ih =>
    intro start len rem shift hlen hbound hrem hsteps
    by_cases h1 : len ≤ 1
    · exact (show len = 1 by omega) ▸ hleaf (steps + 1) start rem shift (by omega)
    · have hhalves := size_pred_halves (by omega : 2 ≤ len)
      have hL := size_balanced_slice op unit leaf hleafS hopS
        (start := start) (len := len / 2) (by omega) (by omega)
      have hR := size_balanced_slice op unit leaf hleafS hopS
        (start := start + len / 2) (len := len - len / 2) (by omega) (by omega)
      rw [Function.iterate_succ_apply, balNavStep,
        balanced_slice_split op unit leaf (by omega) hbound,
        getElem?_comp_code_fst, size_append, hL, hR]
      simp only [h1, ↓reduceIte]
      by_cases hlt1 : rem < balTreeSize (leafS a) (opS a) (len / 2)
      · rw [ite_eq_left hlt1, ite_eq_left (by omega),
          getElem?_append_code_fst, hL, ite_eq_left hlt1]
        exact ih start (len / 2) rem shift (by omega) (by omega) hlt1 (by omega)
      · by_cases hlt2 : rem < balTreeSize (leafS a) (opS a) (len / 2) +
            balTreeSize (leafS a) (opS a) (len - len / 2)
        · rw [ite_eq_right hlt1, ite_eq_left hlt2, ite_eq_left hlt2, getElem?_append_code_fst, hL,
            ite_eq_right hlt1, Option.map_map]
          refine (ih (start + len / 2) (len - len / 2) _ _ (by omega) (by omega) (by omega)
            (by omega)).trans (congrArg (Option.map · _) (funext fun g => Prod.ext rfl (by
              simp [List.map_map, Function.comp_def, shiftCodeWire_shiftCodeWire])))
        · rw [ite_eq_right hlt1, ite_eq_right hlt2, ite_eq_right hlt2,
            Function.iterate_fixed (by simp [balNavStep, h1, hlt1, hlt2]), Option.map_map]
          simp only [balDecodeGate, Option.elim_some, h1, ↓reduceIte, hgOp, map_mapTake_gate hArity]
          refine congrArg (Option.map · _) (funext fun g => Prod.ext rfl ?_)
          simp only [Function.comp_apply, List.map_map]
          refine List.map_congr_left fun w _ => ?_
          simp only [balInternalWire, Function.comp_apply, compCodeWire, length_code_snd,
            length_code_fst, size_append, hL, hR, getD_append_code_snd]
          have hsub {st ln sh j} hln hb hj :=
            balSubOut_spec op unit leaf hleafS hopS hop_gate
              (fun q => oLeaf ((a, q.1), q.2)) (fun u => oOp (a, u)) hoLeaf hoOp
              (start := st) (len := ln) (shift := sh) (j := j) hln hb hj
          by_cases hw1 : w < r a
          · simpa only [hw1, show w < r a + r a by omega, ↓reduceIte] using
              hsub (by omega) (by omega) hw1
          · by_cases hw2 : w < r a + r a
            · simpa only [hw1, hw2, ↓reduceIte, shiftCodeWire_shiftCodeWire] using
                hsub (by omega) (by omega) (by omega)
            · simp only [hw1, hw2, ↓reduceIte, shiftCodeWire]
              split_ifs <;> omega

private theorem balRunNav_inSpace {α : Type} {enc : α ↪ List Bool}
    {k leafS opS : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    (hleafS : ComputableInSpaceWithOutput leafS enc encNat fun a => (enc a).length)
    (hopS : ComputableInSpaceWithOutput opS enc encNat fun a => (enc a).length) :
    ComputableInSpaceWithOutput
      (fun q : α × ℕ => (balNavStep leafS opS)^[(k q.1).size] (some (q.1, 0, k q.1, q.2, 0)))
      (encProd enc encNat) (encSilentOption (encBalX enc))
      (fun q => (encProd enc encNat q).length) := by
  have hk1 : ComputableInSpaceWithOutput (fun q : α × ℕ => k q.1)
      (encProd enc encNat) encNat fun q => (encProd enc encNat q).length := by space
  refine budget_iterate (by space) (by space) (by space [balNavStep, balTreeSize])
    (B := fun q => 32 * ((encProd enc encNat q).length + (encNat (k q.1)).length + 1))
    (fun q s _ => ?_)
    ((BigOLe.of_le_linear 32 0 fun _ => le_rfl).trans
      ((BigOLe.refl _).add hk1.length_le |>.add
        (BigOLe.of_le_linear (u := fun _ => 1) 0 1 fun _ => by omega)))
  obtain ⟨st', len', rem', sh', heq, hst, hsum⟩ := balNavStep_bounds k leafS opS q.1 q.2 s
  rw [heq]
  have hst_len := length_encNat_mono (show st' ≤ k q.1 by omega)
  have hlen_len := length_encNat_mono (show len' ≤ k q.1 by omega)
  have hrem_len := length_encNat_mono (show rem' ≤ q.2 by omega)
  have hsh_len := length_encNat_mono (show sh' ≤ q.2 by omega)
  enc_len [encBalX] at hst_len hlen_len hrem_len hsh_len ⊢

private theorem balDecodeGate_inSpace {α Op : Type} {enc : α ↪ List Bool}
    {encOp : Op ↪ List Bool} (K : ℕ) {n r leafS opS : α → ℕ}
    {gLeaf : (α × ℕ) × ℕ → Option (Op × List ℕ)} {gOp : α × ℕ → Option (Op × List ℕ)}
    {oLeaf : (α × ℕ) × ℕ → ℕ} {oOp : α × ℕ → ℕ}
    (hn : ComputableInSpaceWithOutput n enc encNat fun a => (enc a).length)
    (hr : ComputableInSpaceWithOutput r enc encNat fun a => (enc a).length)
    (hleafS : ComputableInSpaceWithOutput leafS enc encNat fun a => (enc a).length)
    (hopS : ComputableInSpaceWithOutput opS enc encNat fun a => (enc a).length)
    (hgLeaf : ComputableInSpaceWithOutput gLeaf (encProd (encProd enc encNat) encNat)
      (encSilentOption (encGate encOp))
      fun p => (encProd (encProd enc encNat) encNat p).length)
    (hgOp : ComputableInSpaceWithOutput gOp (encProd enc encNat) (encSilentOption (encGate encOp))
      fun p => (encProd enc encNat p).length)
    (hoLeaf : ComputableInSpaceWithOutput oLeaf (encProd (encProd enc encNat) encNat) encNat
      fun p => (encProd (encProd enc encNat) encNat p).length)
    (hoOp : ComputableInSpaceWithOutput oOp (encProd enc encNat) encNat
      fun p => (encProd enc encNat p).length) :
    ComputableInSpaceWithOutput (balDecodeGate K n r leafS opS gLeaf gOp oLeaf oOp)
      (encSilentOption (encBalX enc)) (encSilentOption (encGate encOp))
      (fun st => (encSilentOption (encBalX enc) st).length) := by
  have hleafBranch := budget_mapGate K (encBalX enc) (fun p w => shiftCodeWire p.1 p.2 w)
    (fun x => (n x.1, x.2.2.2.2)) (fun x => gLeaf ((x.1, x.2.1), x.2.2.2.1))
    shiftCodeWire_inSpace (by space) (by space)
  have hopBranch := budget_mapGate K (encBalX enc)
    (encB := encProd enc (encProd encNat (encProd encNat encNat)))
    (fun p w => balInternalWire n r leafS opS oLeaf oOp (p, w))
    (fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.2))
    (fun x => gOp (x.1, x.2.2.2.1 - (balTreeSize (leafS x.1) (opS x.1) (x.2.2.1 / 2) +
      balTreeSize (leafS x.1) (opS x.1) (x.2.2.1 - x.2.2.1 / 2))))
    (by space [balInternalWire, balSubOut, balTreeSize, shiftCodeWire])
    (by space) (by space [balTreeSize])
  exact optionElim none (by space)

/-- Exact half-split `Circuit.balanced` with uniform leaf size and gate-output combiner preserves
`LinearSpaceCodeOn` over bounded-arity signatures. -/
theorem balanced {K : ℕ} (hArity : ∀ op : σ.Op, σ.Arity op ≤ K)
    {P : α → Prop} {k n r : α → ℕ}
    (hk : ComputableInSpaceWithOutput k enc encNat fun a => (enc a).length)
    {op : (a : α) → P a → Circuit σ (r a + r a) (r a)}
    {unit : (a : α) → P a → Circuit σ (n a) (r a)}
    {leaf : (a : α) → P a → Fin (k a) → Circuit σ (n a) (r a)}
    (hop : LinearSpaceCodeOn P op enc encOp)
    (hunit : LinearSpaceCodeOn P unit enc encOp)
    (hleaf : LinearSpaceCodeOn (fun p : α × ℕ => P p.1 ∧ p.2 < k p.1)
      (fun p h => leaf p.1 h.1 ⟨p.2, h.2⟩) (encProd enc encNat) encOp)
    (hsize : ∀ a (h : P a) (j₁ j₂ : Fin (k a)), (leaf a h j₁).size = (leaf a h j₂).size)
    (hop_gate : ∀ a (h : P a), (op a h).GateOutputs) :
    LinearSpaceCodeOn P
      (fun a h => Circuit.balanced (op a h) (unit a h) (List.ofFn (leaf a h))) enc encOp := by
  refine (LinearSpaceCodeOn.dite (cond := fun a => decide (k a = 0)) (by space)
    (hunit.mono fun _ h => h.1) (c₂ := fun a h => Circuit.balanced (op a h.1) (unit a h.1)
      (List.ofFn (leaf a h.1))) ?_).of_code_eq fun a h => by
    by_cases hk0 : k a = 0 <;> simp [hk0, Circuit.balanced]
  obtain ⟨_, hr, ⟨opS, hopS, hopSeq⟩, ⟨gOp, hgOp, hgOpEq⟩, ⟨oOp, hoOp, hoOpEq⟩⟩ := hop
  obtain ⟨_, _, ⟨sL, hsL, hsLeq⟩, ⟨gLeaf, hgLeaf, hgLeafEq⟩, ⟨oLeaf, hoLeaf, hoLeafEq⟩⟩ := hleaf
  have hn := hunit.input_inSpace
  let lS0 (a : α) : ℕ := sL (a, 0)
  have hleafS : ComputableInSpaceWithOutput lS0 enc encNat fun a => (enc a).length := by space [lS0]
  have hsize' (a : α) (h : P a) (j : Fin (k a)) : (leaf a h j).size = lS0 a :=
    (hsize a h j ⟨0, Nat.zero_lt_of_lt j.isLt⟩).trans
      (hsLeq (a, 0) ⟨h, Nat.zero_lt_of_lt j.isLt⟩).symm
  have hnav := budget_comp_linear
    (balDecodeGate_inSpace K hn hr hleafS hopS hgLeaf hgOp hoLeaf hoOp)
    (balRunNav_inSpace hk hleafS hopS)
  have hsub0 (a : α) (h : P a) : (List.ofFn (leaf a h)).take (k a) = List.ofFn (leaf a h) := by simp
  have htot (a : α) (h : P a) (hkpos : 0 < k a) :
      (Circuit.balanced (op a h) (unit a h) (List.ofFn (leaf a h))).size =
        balTreeSize (lS0 a) (opS a) (k a) := by
    simpa [hsub0 a h] using size_balanced_slice (op a h) (unit a h) (leaf a h) (hsize' a h)
      (hopSeq a h).symm (start := 0) (len := k a) hkpos (by omega)
  have hsh0 (a : α) : shiftCodeWire (n a) 0 = _root_.id := funext fun _ => by simp [shiftCodeWire]
  refine ⟨hn, hr,
    ⟨fun a => balTreeSize (lS0 a) (opS a) (k a), by space [balTreeSize],
      fun a h => (htot a h.1 (Nat.pos_of_ne_zero (by simpa using h.2))).symm⟩,
    ⟨fun q => if q.2 < balTreeSize (lS0 q.1) (opS q.1) (k q.1) then
        balDecodeGate K n r lS0 opS gLeaf gOp oLeaf oOp
          ((balNavStep lS0 opS)^[(k q.1).size] (some (q.1, 0, k q.1, q.2, 0)))
        else none,
      by space [balTreeSize], fun a h i => by
        have hkpos : 0 < k a := Nat.pos_of_ne_zero (by simpa using h.2)
        dsimp only
        split_ifs with hi
        · simpa [hsub0 a h.1, hsh0 a] using
            balNavStep_spec hArity a (op a h.1) (unit a h.1) (leaf a h.1) (hsize' a h.1)
              (hopSeq a h.1).symm (hop_gate a h.1) (fun s hs => hgLeafEq (a, s) ⟨h.1, hs⟩)
              (hgOpEq a h.1) (fun s hs => hoLeafEq (a, s) ⟨h.1, hs⟩) (hoOpEq a h.1)
              (k a).size 0 (k a) i 0 hkpos (by omega) hi (Nat.size_le_size (Nat.sub_le _ 1))
        · exact (List.getElem?_eq_none ((length_code_fst _).symm ▸
            (htot a h.1 hkpos).symm ▸ Nat.le_of_not_lt hi)).symm⟩,
    ⟨fun q => if q.2 < r q.1 then balSubOut (n q.1) (r q.1) (lS0 q.1) (opS q.1)
          (fun p => oLeaf ((q.1, p.1), p.2)) (fun j => oOp (q.1, j)) 0 (k q.1) 0 q.2
        else 0,
      by space [balSubOut, balTreeSize, shiftCodeWire], fun a h i => by
        dsimp only
        split_ifs with hi
        · simpa [hsub0 a h.1, hsh0 a] using
            balSubOut_spec (op a h.1) (unit a h.1) (leaf a h.1) (hsize' a h.1) (hopSeq a h.1).symm
              (hop_gate a h.1) (fun q => oLeaf ((a, q.1), q.2)) (fun u => oOp (a, u))
              (fun s hs u => hoLeafEq (a, s) ⟨h.1, hs⟩ u) (hoOpEq a h.1)
              (start := 0) (len := k a) (shift := 0)
              (Nat.pos_of_ne_zero (by simpa using h.2)) (by omega) hi
        · exact (List.getD_eq_default _ _ ((length_code_snd _).symm ▸ Nat.le_of_not_lt hi)).symm⟩⟩

end Balanced

end LinearSpaceCodeOn

/-! ### Logspace uniformity bridge (`WriterSpec`) -/

section WriterBridge

private def chunkCircuitWriterSpec (numC : ℕ → ℕ) (chunkFn : ℕ → ℕ → List Bool)
    (outW : ℕ → ℕ) : WriterSpec where
  countUnit := [true, true]
  countEnd := [false]
  numChunks := numC
  chunk := chunkFn
  trailer n := [false] ++ Cslib.Encoding.delimit (encNat (outW n))
  copyBit _ := []

private theorem encCircuit_eq_writerSpec_output {σ : Signature} (encOp : σ.Op ↪ List Bool)
    {C : ∀ n, Circuit σ n 1} {gs : ℕ → List (σ.Op × List ℕ)}
    {numC : ℕ → ℕ} {chunkFn : ℕ → ℕ → List Bool} {outW : ℕ → ℕ}
    (hcode : ∀ n, (C n).code = (gs n, [outW n]))
    (hchunks : ∀ n, ((List.range (numC n)).map (chunkFn n)).flatten ++ [false] =
      Cslib.Encoding.delimit (encList (encGate encOp) (gs n)))
    (w : List Bool) :
    encCircuit encOp 1 (⟨w.length, C w.length⟩ : Σ n, Circuit σ n 1) =
      (chunkCircuitWriterSpec numC chunkFn outW).output w := by
  rw [encCircuit_apply, hcode w.length, WriterSpec.output, encProd_apply, encCode, encProd_apply,
    ← hchunks w.length]
  simp [chunkCircuitWriterSpec, encUnary_apply, delimit_eq_doubled, List.append_assoc,
    show doubled (List.replicate w.length true) = (List.replicate w.length [true, true]).flatten by
      simpa [doubled] using doubled_iter_replicate 1 w.length true]

/-- **Signature-polymorphic logspace uniformity from chunk emitters**: if a family of single-output
circuits `C n` over any gate signature `(σ, encOp)` has serialized gate list `gs n` whose framed
encoding splits into polynomially many linear-workspace chunks `chunkFn n i` (followed by the
closing `[false]` delimiter) and single output wire `outW n`, then `1^n ↦ ⟨n, C n⟩` is computable
in deterministic logarithmic space (`encUnary → Circuit.encCircuit encOp 1`). -/
theorem computableInLogSpace_encCircuit_of_chunks {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (C : ∀ n, Circuit σ n 1)
    (gs : ℕ → List (σ.Op × List ℕ)) (numC : ℕ → ℕ) (chunkFn : ℕ → ℕ → List Bool) (outW : ℕ → ℕ)
    (hcode : ∀ n, (C n).code = (gs n, [outW n]))
    (hchunks : ∀ n, ((List.range (numC n)).map (chunkFn n)).flatten ++ [false] =
      Cslib.Encoding.delimit (encList (encGate encOp) (gs n)))
    (hpoly : PolynomiallyBounded numC)
    (hnumC : ComputableInSpaceWithOutput numC encNat encNat fun n => (encNat n).length)
    (hchunk :
      ComputableInSpaceWithOutput (fun p : ℕ × ℕ => chunkFn p.1 p.2) (encProd encNat encNat) encBits
      fun p => (encProd encNat encNat p).length)
    (houtW : ComputableInSpaceWithOutput outW encNat encNat fun n => (encNat n).length) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (encCircuit encOp 1) := by
  have hpair : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × Bool => p.1.2)
      WriterSpec.encStepIn (encProd encNat encNat) (fun p => wBudget p.1) :=
    snd' ((ComputableInSpaceWithOutput.fst encNat3 encBool).weaken
      (.of_le_linear 2 0 fun p => by enc_len [wBudget]))
  have htrailer := ((budget_const (encB := encBits) [false]).append
      (budget_comp_linear (ComputableInSpaceWithOutput.delimit encNat)
        (budget_comp_linear houtW (fst' hpair)))
      (g := fun p => (chunkCircuitWriterSpec numC chunkFn outW).trailer p.1.2.1)
      (encD := encBits) fun _ => rfl).weaken (.add (.refl _) (.refl _))
  exact (((chunkCircuitWriterSpec numC chunkFn outW).computableInLogSpace
    (encCircuit_eq_writerSpec_output encOp hcode hchunks)
    (budget_comp_linear hnumC (fst' hpair)) (budget_comp_linear hchunk hpair)
    htrailer hpoly).comp (computableInLogSpace_delimit encUnary)).congr fun n =>
      congrArg (fun m => encCircuit encOp 1 ⟨m, C m⟩) (by simp [encUnary_apply])

private theorem delimit_encList_encGate {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (gs : List (σ.Op × List ℕ)) :
    (gs.map fun g => doubled (Cslib.Encoding.delimit (encGate encOp g))).flatten ++ [false] =
      Cslib.Encoding.delimit (encList (encGate encOp) gs) := by
  rw [delimit_eq_doubled, show encList (encGate encOp) gs =
    (gs.map fun g => Cslib.Encoding.delimit (encGate encOp g)).flatten from List.flatMap_def ..,
    doubled_flatten, List.map_map]
  rfl

/-- **Signature-polymorphic logspace uniformity from `LinearSpaceCode`**: any polynomially sized
single-output circuit family `C : ∀ n, Circuit σ n 1` with a linear-space code specification is
logspace-uniform (`encUnary → Circuit.encCircuit encOp 1`). -/
theorem LinearSpaceCode.computableInLogSpace {σ : Signature} {encOp : σ.Op ↪ List Bool}
    {C : ∀ n, Circuit σ n 1}
    (hC : LinearSpaceCode C encNat encOp)
    (hpoly : PolynomiallyBounded fun n => (C n).size) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (encCircuit encOp 1) := by
  obtain ⟨_, _, ⟨s, hs, hseq⟩, ⟨g, hg, hgeq⟩, ⟨o, ho, hoeq⟩⟩ := hC
  let chunkFn (n i : ℕ) : List Bool :=
    (g (n, i)).elim [] fun gate => doubled (Cslib.Encoding.delimit (encGate encOp gate))
  refine computableInLogSpace_encCircuit_of_chunks encOp C (fun n => (C n).code.1) s chunkFn
    (fun n => o (n, 0))
    (fun n => Prod.ext rfl (by
      simpa [Circuit.code, List.ofFn_succ, List.ofFn_zero] using (hoeq n trivial 0).symm))
    (fun n => ?_) (hpoly.mono_of_le fun n => le_of_eq (hseq n trivial))
    hs (budget_comp_linear (optionElim []
      (budget_comp_linear Turing.MultiTapeTM.doubled_inSpace
        (ComputableInSpaceWithOutput.delimit (encGate encOp)))) hg) (by space)
  rw [← delimit_encList_encGate encOp (C n).code.1]
  congr 2
  exact List.ext_getElem (by simp [hseq n trivial]) fun i hi _ => by
    have hi' : i < (C n).code.1.length := by simpa [hseq n trivial] using hi
    simp [chunkFn, hgeq n trivial i, List.getElem?_eq_getElem hi']

/-- Single slot chunk for serializing a gate whose operation is encoded in unary as
`encUnary opNum`, followed by `arity` binary wire indices `wireAt 0, …, wireAt (arity - 1)`,
inside `doubled (Cslib.Encoding.delimit (encGate encOp _))`. -/
@[expose] def unaryOpSlotChunk (opNum arity : ℕ) (wireAt : ℕ → ℕ) (slot : ℕ) : List Bool :=
  if slot < opNum then doubled (doubled [true, true])
  else if slot = opNum then doubled (doubled [false])
  else if slot < opNum + 1 + arity then
    doubled (doubled (Cslib.Encoding.delimit (encNat (wireAt (slot - (opNum + 1))))))
  else if slot = opNum + 1 + arity then doubled [false]
  else []

/-- Computing `unaryOpSlotChunk` stays in any workspace budget `Bs` given certificates for the
operation code, arity, slot index, and the evaluated wire index at `slot - (opNum + 1)`. -/
theorem unaryOpSlotChunk_inSpace {α : Type} {enc : α ↪ List Bool} {Bs : α → ℕ}
    {opNum arity slot : α → ℕ} {wireAt : α → ℕ → ℕ}
    (hopNum : ComputableInSpaceWithOutput opNum enc encNat Bs)
    (harity : ComputableInSpaceWithOutput arity enc encNat Bs)
    (hslot : ComputableInSpaceWithOutput slot enc encNat Bs)
    (hwire : ComputableInSpaceWithOutput (fun a => wireAt a (slot a - (opNum a + 1))) enc encNat Bs)
      :
    ComputableInSpaceWithOutput (fun a => unaryOpSlotChunk (opNum a) (arity a) (wireAt a) (slot a))
      enc encBits Bs := by
  have hwireBits := budget_comp_linear Turing.MultiTapeTM.doubled_inSpace
    (budget_comp_linear Turing.MultiTapeTM.doubled_inSpace
      (budget_comp_linear (ComputableInSpaceWithOutput.delimit encNat) hwire))
  space [unaryOpSlotChunk]

/-- Concatenating `maxSlot` chunks of `unaryOpSlotChunk` reproduces the doubly-framed encoding
of a gate with unary operation code `opNum` and binary wire list `(List.range arity).map wireAt`. -/
theorem flatten_unaryOpSlotChunk {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (op : σ.Op) (opNum arity maxSlot : ℕ) (wireAt : ℕ → ℕ)
    (hop : encOp op = encUnary opNum) (hslot : opNum + arity + 2 ≤ maxSlot) :
    ((List.range maxSlot).map (unaryOpSlotChunk opNum arity wireAt)).flatten =
      doubled (Cslib.Encoding.delimit (encGate encOp (op, (List.range arity).map wireAt))) := by
  rw [← List.flatMap_def,
    show maxSlot = opNum + 1 + arity + 1 + (maxSlot - (opNum + arity + 2)) by omega]
  simp only [List.range_add, List.flatMap_append, List.flatMap_map,
    List.range_one, List.flatMap_singleton, Nat.add_zero]
  have h1 : (List.range opNum).flatMap (unaryOpSlotChunk opNum arity wireAt) =
      doubled^[3] (List.replicate opNum true) :=
    (doubled_iter_replicate 3 opNum true).symm ▸ List.flatMap_def .. ▸ congrArg List.flatten
      (List.ext_getElem (by simp) fun j hj _ => by
        simp [unaryOpSlotChunk, show j < opNum by simpa using hj, Function.iterate_succ_apply'])
  have h3 : (List.range arity).flatMap
        (fun j => unaryOpSlotChunk opNum arity wireAt (opNum + 1 + j)) =
      doubled (doubled (encList encNat ((List.range arity).map wireAt))) := by
    rw [show encList encNat ((List.range arity).map wireAt) =
        (((List.range arity).map wireAt).map fun w => Cslib.Encoding.delimit (encNat w)).flatten
        from List.flatMap_def .., doubled_flatten, doubled_flatten, List.flatMap_def,
      List.map_map, List.map_map, List.map_map]
    exact congrArg List.flatten (List.map_congr_left fun j hj => by
      have := List.mem_range.mp hj
      dsimp only [Function.comp_def, unaryOpSlotChunk]
      split_ifs <;> first | omega | simp)
  have h5 : (List.range (maxSlot - (opNum + arity + 2))).flatMap
        (fun j => unaryOpSlotChunk opNum arity wireAt (opNum + 1 + arity + 1 + j)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => by
      dsimp only [unaryOpSlotChunk]
      split_ifs <;> first | omega | rfl
  rw [h1, h3, h5, List.append_nil]
  simp only [unaryOpSlotChunk, encGate, encProd_apply, hop, encUnary_apply, delimit_eq_doubled,
    Function.iterate_succ_apply', Function.iterate_zero, id_eq, doubled_append, List.append_assoc]
  split_ifs <;> first | omega | rfl

/-- Concatenating all `gs.length * maxSlot` slot chunks reproduces the doubly-framed
gate-list encoding for any gate list whose operations are encoded in unary. -/
theorem flatten_unaryOpSlotChunks {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (gs : List (σ.Op × List ℕ)) (maxSlot : ℕ)
    (opNum arity : ℕ → ℕ) (wireAt : ℕ → ℕ → ℕ)
    (hgate : ∀ (i : ℕ) (hi : i < gs.length),
      encOp gs[i].1 = encUnary (opNum i) ∧
      gs[i].2 = (List.range (arity i)).map (wireAt i) ∧
      opNum i + arity i + 2 ≤ maxSlot) :
    ((List.range (gs.length * maxSlot)).map fun idx =>
        unaryOpSlotChunk (opNum (idx / maxSlot)) (arity (idx / maxSlot))
          (wireAt (idx / maxSlot)) (idx % maxSlot)).flatten =
      (gs.map fun g => doubled (Cslib.Encoding.delimit (encGate encOp g))).flatten := by
  rw [← List.flatMap_def, ← List.flatMap_range_mul, List.flatMap_assoc]
  simp only [List.flatMap_def, List.map_map, Function.comp_def]
  refine congrArg List.flatten (List.ext_getElem (by simp) fun i hi _ => ?_)
  have hi' : i < gs.length := by simpa using hi
  obtain ⟨hop, hwires, hslot⟩ := hgate i hi'
  simp only [List.getElem_map, List.getElem_range]
  rw [List.map_congr_left (g := unaryOpSlotChunk (opNum i) (arity i) (wireAt i)) fun s hs => by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (List.mem_range.mp hs), Nat.zero_add,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hs)],
    flatten_unaryOpSlotChunk encOp gs[i].1 _ _ _ _ hop hslot, ← hwires]

/-- **Signature-polymorphic logspace uniformity from unary-op slot accessors**: if every gate
of `C n` has unary operation encoding `encOp op = encUnary (opNum n g)`, arity `arity n g`,
and indexed wires `wireAt n g j`, all computable in linear binary space alongside `numG n`,
`maxSlot n ≥ opNum n g + arity n g + 2`, and `outW n`, then `1^n ↦ ⟨n, C n⟩` is computable
in deterministic logarithmic space (`encUnary → Circuit.encCircuit encOp 1`). -/
theorem computableInLogSpace_encCircuit_of_unaryOp_slots {σ : Signature}
    (encOp : σ.Op ↪ List Bool) (C : ∀ n, Circuit σ n 1)
    (numG maxSlot outW : ℕ → ℕ)
    (opNum arity : ℕ → ℕ → ℕ) (wireAt : ℕ → ℕ → ℕ → ℕ)
    (hpolyG : PolynomiallyBounded numG) (hpolyS : PolynomiallyBounded maxSlot)
    (hsize : ∀ n, (C n).size = numG n)
    (hout : ∀ n, ((C n).outputs 0).toNat = outW n)
    (hop : ∀ n (g : Fin (C n).size),
      encOp ((C n).program.lines g).op = encUnary (opNum n g.val))
    (har : ∀ n (g : Fin (C n).size),
      σ.Arity ((C n).program.lines g).op = arity n g.val)
    (hwire : ∀ n (g : Fin (C n).size) (j : Fin (σ.Arity ((C n).program.lines g).op)),
      (((C n).program.lines g).wires j).toNat = wireAt n g.val j.val)
    (hslot : ∀ n, ∀ g < numG n, opNum n g + arity n g + 2 ≤ maxSlot n)
    (hnumG : ComputableInSpaceWithOutput numG encNat encNat fun n => (encNat n).length)
    (hmaxSlot : ComputableInSpaceWithOutput maxSlot encNat encNat fun n => (encNat n).length)
    (houtW : ComputableInSpaceWithOutput outW encNat encNat fun n => (encNat n).length)
    (hopNum :
      ComputableInSpaceWithOutput (fun p : ℕ × ℕ => opNum p.1 p.2) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length)
    (harity :
      ComputableInSpaceWithOutput (fun p : ℕ × ℕ => arity p.1 p.2) (encProd encNat encNat) encNat
      fun p => (encProd encNat encNat p).length)
    (hwireAt : ComputableInSpaceWithOutput (fun p : (ℕ × ℕ) × ℕ => wireAt p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encNat
      fun p => (encProd (encProd encNat encNat) encNat p).length) :
    ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n 1))
      encUnary (encCircuit encOp 1) := by
  refine computableInLogSpace_encCircuit_of_chunks encOp C (fun n => (C n).code.1)
    (fun n => numG n * maxSlot n)
    (fun n idx => unaryOpSlotChunk (opNum n (idx / maxSlot n)) (arity n (idx / maxSlot n))
      (wireAt n (idx / maxSlot n)) (idx % maxSlot n))
    outW
    (fun n => Prod.ext rfl (by simp [Circuit.code, List.ofFn_succ, List.ofFn_zero, hout n]))
    (fun n => ?_) (hpolyG.mul hpolyS) (by space)
    (unaryOpSlotChunk_inSpace (by space) (by space) (by space)
      (budget_comp_linear hwireAt
        (f := fun p : ℕ × ℕ => ((p.1, p.2 / maxSlot p.1),
          p.2 % maxSlot p.1 - (opNum p.1 (p.2 / maxSlot p.1) + 1))) (by space))) houtW
  rw [← (length_code_fst (C n)).trans (hsize n),
    flatten_unaryOpSlotChunks encOp (C n).code.1 (maxSlot n) (opNum n) (arity n) (wireAt n)
      fun i hi => ?_]
  · exact delimit_encList_encGate encOp (C n).code.1
  · have hi' : i < (C n).size := by simpa using hi
    have hget : (C n).code.1[i] = ((C n).program.lines ⟨i, hi'⟩).code := by
      simp [Circuit.code, Program.code_eq_ofFn_lines]
    refine ⟨by simpa [hget, Line.code] using hop n ⟨i, hi'⟩,
      hget ▸ List.ext_getElem (by simp [Line.code, har n ⟨i, hi'⟩]) fun j hj _ => by
        simpa [Line.code] using hwire n ⟨i, hi'⟩ ⟨j, by simpa [Line.code] using hj⟩,
      hslot n i (hsize n ▸ hi')⟩

end WriterBridge

end Circuit

end Cslib.Circuits
