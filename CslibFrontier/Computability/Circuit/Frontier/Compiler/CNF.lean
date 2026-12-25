/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Circuit.Frontier.Compiler
public import CslibFrontier.Computability.Complexity.Problems.CircuitSAT
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import CslibFrontier.Logics.Propositional.CSP.ToCNF
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.List.Sigma

/-!
# Exact-multiplicity CSP and CNF compilation of circuits via the frontier compiler

Compiles a circuit `c : Circuit σ n m` over an arbitrary Boolean signature `σ` into a Boolean
constraint satisfaction instance `Compiler.toCSP c : CSP (CircuitRel σ m) ℕ` on its reachable wires
(`Compiler.Signal c`), and from there via `Cslib.Logic.PL.CSP.toCNF` into a CNF formula
`Compiler.toCNF c I acc` accompanied by an explicit unread-input / unconstrained-wire shift
`Compiler.freeShift c I acc`, such that:

1. **Bounded scope and clause width:** when `c.FanInAtMost k`, every constraint of `toCSP c` (and
   therefore every clause of `toCNF c I acc`) has width at most `k + 1`.
2. **Gate-size variable bound:** `(toCNF c I acc).numVars ≤ k * c.size + m` (independent of the
   ambient input count `n`), bounded through `Compiler.card_signal_le` on `Compiler.Signal c`.
3. **Exact multiplicity (`acceptCount_eq_two_pow_freeShift_mul_modelCount`):**
   `c.acceptCount I acc = 2 ^ freeShift c I acc * (toCNF c I acc).modelCount`,
   proved through the frontier constraint network `Compiler.network c I _`, its exactness and
   trace-uniqueness theorems (`Compiler.satisfies_iff`, `Compiler.eq_trace`,
   `Compiler.accepted_network`), and read-dependence (`Network.dependsOn_read`).

### Source relation and library extensions

Appendix C.1 of [OpenAI2026ETH] (p. 51) introduces one variable per gate (`n + s` variables total)
for single-output De Morgan (`AND`/`OR`/`NOT`) circuits to preserve **satisfiability** in 3-CNF.
Generalizing to arbitrary signatures `σ` and multi-output acceptance predicates `acc`, pruning to
reachable wires (`Signal c`) so the variable bound `k * c.size + m` depends on gate count rather
than ambient input count `n`, and tracking exact multiplicity via `2 ^ freeShift` for `#Circuit-SAT`
are original extensions built on `Cslib.Circuits.Frontier.Compiler` and `Cslib.Logic.PL.CSP.ToCNF`.

## Main definitions

* `Cslib.Circuits.Frontier.Compiler.satisfiedPairsEquiv`: bijection between input/edge-assignment
  pairs satisfying `Compiler.network` and `Network.accepted`.
* `Cslib.Circuits.Frontier.Compiler.CircuitRel`, `Cslib.Circuits.Frontier.Compiler.circuitSem`:
  relation alphabet `σ.Op ⊕ Fin m` and Boolean semantics for gate evaluation and output acceptance.
* `Cslib.Circuits.Frontier.Compiler.toCSP`, `Cslib.Circuits.Frontier.Compiler.toCNF`,
  `Cslib.Circuits.Frontier.Compiler.freeShift`, `Cslib.Circuits.Frontier.Compiler.toSatCNF`,
  `Cslib.Circuits.Frontier.Compiler.satFreeShift`: reachable-wire CSP and exact-multiplicity CNF
  compilation.

## Main results

* `Cslib.Circuits.Frontier.Compiler.length_scope_le_of_mem_toCSP`,
  `Cslib.Circuits.Frontier.Compiler.length_le_of_mem_toCNF`: constraint scopes and clauses have
  length at most `k + 1` when `c.FanInAtMost k`.
* `Cslib.Circuits.Frontier.Compiler.numVars_toCNF_le`: `(toCNF c I acc).numVars ≤ k * c.size + m`.
* `Cslib.Circuits.Frontier.Compiler.length_toCNF_le_numVars`: `toCNF c I acc` has at most
  `2 ^ (k + 1) * (numVars + m)` clauses, since every reachable gate's wire is one of its variables
  (`Cslib.Circuits.Frontier.Compiler.reachGateCountCode_le_numVars_toCNFCode`).
* `Cslib.Circuits.Frontier.Compiler.acceptCount_eq_two_pow_freeShift_mul_modelCount`,
  `Cslib.Circuits.Frontier.Compiler.satCount_eq_two_pow_satFreeShift_mul_modelCount`:
  exact counting identities reducing `#Circuit-SAT` to bounded-width `#SAT`.
* `Cslib.Circuits.Frontier.Compiler.satisfiable_toSatCNF_iff`: satisfiability equivalence.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Appendix C.1, p. 51.
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.Compiler

open Cslib.Logic.PL Set

/-! ### Uniqueness bijection on `Compiler.network` -/

section FrontierBounds

variable {σ : Signature} {n m : ℕ}

/-- By `Compiler.satisfies_iff` and `Compiler.eq_trace`, pairs `(x, α)` satisfying
`Compiler.network c I Acc` correspond bijectively to accepted inputs
`x ∈ (network c I Acc).accepted` with zero multiplicity inflation. -/
noncomputable def satisfiedPairsEquiv {U : Type*} (c : Circuit σ n m)
    (I : Interpretation σ U) (Acc : Fin m → Set U) :
    {p : (Fin n → U) × (Edge c → U) // (network c I Acc).Satisfies p.1 p.2} ≃
      (network c I Acc).accepted where
  toFun p := ⟨p.val.1, p.val.2, p.property⟩
  invFun x :=
    ⟨(x.val, fun e => c.program.trace I x.val e.signal.val),
      satisfies_trace (by
        have hx : x.val ∈ {y : Fin n → U | ∀ o, c.eval I y o ∈ Acc o} :=
          accepted_network (c := c) (I := I) (Acc := Acc) ▸ x.property
        exact hx)⟩
  left_inv p := Subtype.ext (Prod.ext rfl (satisfies_iff.mp p.property).2.symm)
  right_inv _ := Subtype.ext rfl

end FrontierBounds

/-! ### Constructive CSP and CNF compilation along reachable wires -/

/-- Relation alphabet for frontier CSP compilation of an `m`-output circuit over `σ`:
* `.inl op`: a gate-evaluation relation on `outWire :: argWires`;
* `.inr o`: the unary acceptance predicate at output `o : Fin m`. -/
abbrev CircuitRel (σ : Signature) (m : ℕ) : Type :=
  σ.Op ⊕ Fin m

/-- Boolean relation semantics for `CircuitRel σ m`:
* `.inl op` accepts `outBit :: inBits` iff `inBits.length = σ.Arity op` and
  `outBit = I op (fun a => inBits.getD a.val false)`;
* `.inr o` accepts `[b]` iff `acc o b = true`. -/
def circuitSem {σ : Signature} {m : ℕ} (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) : CircuitRel σ m → List Bool → Bool
  | .inl op, outBit :: inBits =>
    decide (inBits.length = σ.Arity op) &&
      (outBit == I op fun a => inBits.getD a.val false)
  | .inl _, [] => false
  | .inr o, [b] => acc o b
  | .inr _, _ => false

/-- One backward reachability step on a gate `(g, j)`: if gate wire `n + j` is already marked
reachable, prepend its argument wires `g.2`. -/
def reachStep {σ : Signature} (n : ℕ) (seen : List ℕ) : (σ.Op × List ℕ) × ℕ → List ℕ
  | (g, j) => if seen.any (· == n + j) then g.2 ++ seen else seen

/-- Backward pass computing the list of reachable wire numbers from a serialized circuit `(gates,
outputs)` on `n` inputs. -/
def reachWiresCode {σ : Signature} (n : ℕ) (code : List (σ.Op × List ℕ) × List ℕ) : List ℕ :=
  code.1.zipIdx.reverse.foldl (reachStep n) code.2

/-- Number of reachable internal gates in a serialized circuit on `n` inputs. -/
def reachGateCountCode {σ : Signature} (n : ℕ) (code : List (σ.Op × List ℕ) × List ℕ) : ℕ :=
  code.1.zipIdx.countP fun gj => (reachWiresCode n code).any (· == n + gj.2)

/-- Serialized circuit-to-CSP compiler emitting one gate constraint `⟨Sum.inl g.1, (n + j) :: g.2⟩`
for each reachable gate `(g, j)` followed by one unary output constraint
`⟨Sum.inr o, [code.2.getD o.val 0]⟩` for each `o : Fin m`. -/
def toCSPCode {σ : Signature} (m n : ℕ) (code : List (σ.Op × List ℕ) × List ℕ) :
    CSP (CircuitRel σ m) ℕ :=
  let reach := reachWiresCode n code
  let gCons : CSP (CircuitRel σ m) ℕ :=
    (code.1.zipIdx.filter fun gj => reach.any (· == n + gj.2)).map
      fun ((op, args), j) => ⟨Sum.inl op, (n + j) :: args⟩
  let outCons : CSP (CircuitRel σ m) ℕ :=
    (List.finRange m).map fun o => ⟨Sum.inr o, [code.2.getD o.val 0]⟩
  gCons ++ outCons

/-- Reachable-wire Boolean CSP compiled from `c : Circuit σ n m`. -/
def toCSP {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : CSP (CircuitRel σ m) ℕ :=
  toCSPCode m n c.code

/-- Serialized circuit-to-CNF compiler obtained by applying `CSP.toCNF (circuitSem I acc)` to
`toCSPCode m n code`. -/
def toCNFCode {σ : Signature} (I : Interpretation σ Bool) {m : ℕ} (acc : Fin m → Bool → Bool)
    (n : ℕ) (code : List (σ.Op × List ℕ) × List ℕ) : CNF ℕ :=
  (toCSPCode m n code).toCNF (circuitSem I acc)

/-- Exact binary-exponent shift accounting for unread inputs and reachable wires that do not appear
syntactically in `toCNFCode` (e.g. unconstrained outputs). -/
def freeShiftCode {σ : Signature} (I : Interpretation σ Bool) {m : ℕ}
    (acc : Fin m → Bool → Bool) (n : ℕ) (code : List (σ.Op × List ℕ) × List ℕ) : ℕ :=
  n + reachGateCountCode n code - (toCNFCode I acc n code).numVars

/-- Exact-multiplicity CNF formula compiled from `c : Circuit σ n m` along its reachable wires. -/
def toCNF {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) : CNF ℕ :=
  toCNFCode I acc n c.code

/-- Unread-input / unconstrained-wire exponent shift accompanying `toCNF c I acc`. -/
def freeShift {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) : ℕ :=
  freeShiftCode I acc n c.code

/-- Specialization of `toCNF` to 1-output `#Circuit-SAT` (accepting `true` at output `0`). -/
def toSatCNF {σ : Signature} {n : ℕ} (c : Circuit σ n 1) (I : Interpretation σ Bool) : CNF ℕ :=
  toCNF c I (fun _ b => b)

/-- Specialization of `freeShift` to 1-output `#Circuit-SAT`. -/
def satFreeShift {σ : Signature} {n : ℕ} (c : Circuit σ n 1) (I : Interpretation σ Bool) : ℕ :=
  freeShift c I (fun _ b => b)

/-! ### Local constraint semantics -/

private theorem eval_gateConstraint_eq_true_iff {σ : Signature} {m : ℕ}
    (I : Interpretation σ Bool) (acc : Fin m → Bool → Bool)
    {outWire : ℕ} {g : σ.Op × List ℕ} (hlen : g.2.length = σ.Arity g.1) (τ : ℕ → Bool) :
    Cslib.Logic.PL.Constraint.eval (circuitSem I acc) τ ⟨Sum.inl g.1, outWire :: g.2⟩ = true ↔
      τ outWire = I g.1 (fun a => τ (g.2[a.val]'(a.isLt.trans_eq hlen.symm))) := by
  simp [Cslib.Logic.PL.Constraint.eval, circuitSem, hlen, List.getD_eq_getElem?_getD]

/-! ### Equivalence of `reachWiresCode` and `Compiler.Reach` -/

private theorem zipIdx_code {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.code.1.zipIdx = (List.finRange c.size).map fun j => ((c.program.lines j).code, j.val) := by
  have hcode1 : c.code.1 = List.ofFn fun j : Fin c.size => (c.program.lines j).code :=
    Program.code_eq_ofFn_lines c.program
  exact List.ext_getElem (by simp) fun _ _ _ => by simp [hcode1]

private theorem mem_reachWiresCode_iff {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (i : ℕ) :
    i ∈ reachWiresCode n c.code ↔ ∃ w : Wire n c.size, w.toNat = i ∧ Reach c w := by
  let step (j : Fin c.size) (seen : List ℕ) : List ℕ :=
    reachStep n seen ((c.program.lines j).code, j.val)
  rw [show reachWiresCode n c.code = (List.finRange c.size).foldr step c.code.2 by
    rw [reachWiresCode, List.foldl_reverse, zipIdx_code, List.foldr_map]]
  constructor
  · suffices hsound : ∀ (l : List (Fin c.size)),
        ∀ x ∈ l.foldr step c.code.2, ∃ w : Wire n c.size, w.toNat = x ∧ Reach c w from
      hsound (List.finRange c.size) i
    intro l
    induction l with
    | nil =>
      intro x hx
      obtain ⟨o, rfl⟩ := List.mem_ofFn.mp hx
      exact ⟨c.outputs o, rfl, .output o⟩
    | cons j l ih =>
      intro x hx
      rw [List.foldr_cons] at hx
      change x ∈ if (l.foldr step c.code.2).any (· == n + j.val) then
          (c.program.lines j).code.2 ++ l.foldr step c.code.2 else l.foldr step c.code.2 at hx
      split_ifs at hx with hany
      · rcases List.mem_append.mp hx with harg | hprev
        · obtain ⟨w, hw_nat, hw_reach⟩ := ih (n + j.val) (by simpa using hany)
          obtain rfl : w = .gate j := Wire.toNat_injective hw_nat
          obtain ⟨a, rfl⟩ := List.mem_ofFn.mp harg
          exact ⟨(c.program.lines j).wires a, rfl, .arg a hw_reach⟩
        · exact ih x hprev
      · exact ih x hx
  · rintro ⟨w, rfl, hw⟩
    let S (k : ℕ) : List ℕ := ((List.finRange c.size).drop k).foldr step c.code.2
    have hsucc (k : Fin c.size) : S k.val = step k (S (k.val + 1)) := by
      simp only [S, List.drop_eq_getElem_cons (by simp : k.val < (List.finRange c.size).length),
        List.getElem_finRange, Fin.cast_mk, Fin.eta, List.foldr_cons]
    have hmono {a b : ℕ} (hab : a ≤ b) {x : ℕ} (hx : x ∈ S b) : x ∈ S a := by
      have hsp := List.take_append_drop (b - a) ((List.finRange c.size).drop a)
      rw [List.drop_drop, Nat.add_sub_of_le hab] at hsp
      dsimp only [S]
      rw [← hsp, List.foldr_append]
      exact (((List.finRange c.size).drop a).take (b - a)).rec hx fun j l ih => by
        rw [List.foldr_cons]
        generalize l.foldr step _ = seen at ih ⊢
        dsimp only [step, reachStep]
        split_ifs <;> simp [ih]
    let idx : Wire n c.size → ℕ | .input _ => 0 | .gate j => j.val + 1
    suffices hcomp : w.toNat ∈ S (idx w) from hmono (Nat.zero_le _) hcomp
    induction hw with
    | output o =>
      refine hmono (b := c.size) (by cases c.outputs o <;> simp [idx]) ?_
      dsimp only [S]
      rw [List.drop_eq_nil_of_le (by simp)]
      simp [Circuit.code]
    | @arg k a _ ih =>
      refine hmono (b := k.val) (by cases hwa : (c.program.lines k).wires a with
        | input _ => exact Nat.zero_le _
        | gate j => exact Program.lt_of_lines_wires_eq_gate c.program k a j hwa) ?_
      rw [hsucc k, show step k (S (k.val + 1)) = (c.program.lines k).code.2 ++ S (k.val + 1) by
        dsimp only [step, reachStep]
        simp [show n + k.val ∈ S (k.val + 1) from ih]]
      exact List.mem_append_left _ (by simp [Line.code])

private theorem any_reachWiresCode_iff {σ : Signature} {n m : ℕ} (c : Circuit σ n m)
    (j : Fin c.size) :
    (reachWiresCode n c.code).any (· == n + j.val) = true ↔ Reach c (.gate j) := by
  simp only [List.any_eq_true, beq_iff_eq, exists_eq_right, mem_reachWiresCode_iff]
  exact ⟨fun ⟨w, hw_nat, hw⟩ => (Wire.toNat_injective hw_nat : w = .gate j) ▸ hw,
    fun hr => ⟨.gate j, rfl, hr⟩⟩

/-! ### Structural bounds on `toCSP` and `toCNF` -/

section StructuralBounds

variable {σ : Signature} {n m : ℕ}

/-- Every constraint in `toCSP c` has scope length at most `k + 1` when `c.FanInAtMost k`. -/
theorem length_scope_le_of_mem_toCSP {c : Circuit σ n m} {k : ℕ} (hfan : c.FanInAtMost k)
    {con : Cslib.Logic.PL.Constraint (CircuitRel σ m) ℕ} (hcon : con ∈ toCSP c) :
    con.scope.length ≤ k + 1 := by
  simp only [toCSP, toCSPCode, List.mem_append, List.mem_map, List.mem_filter, zipIdx_code,
    List.mem_finRange, true_and] at hcon
  rcases hcon with ⟨_, ⟨⟨j, rfl⟩, _⟩, rfl⟩ | ⟨o, rfl⟩
  · have := Program.fanInAtMost_iff.mp hfan j
    simp only [List.length_cons, Line.length_code_snd]
    omega
  · simp only [List.length_singleton]
    omega

/-- Every clause of `toCNF c I acc` has length at most `k + 1` when `c.FanInAtMost k`. -/
theorem length_le_of_mem_toCNF {c : Circuit σ n m} (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) {k : ℕ} (hfan : c.FanInAtMost k)
    {cl : Clause ℕ} (hcl : cl ∈ toCNF c I acc) :
    cl.length ≤ k + 1 :=
  CSP.length_clause_mem_toCNF (fun _ hcon => length_scope_le_of_mem_toCSP hfan hcon) hcl

/-- Every variable occurring in `toCSP c` belongs to `(reachWiresCode n c.code).toFinset`. -/
theorem vars_toCSP_subset (c : Circuit σ n m) :
    (toCSP c).vars.toFinset ⊆ (reachWiresCode n c.code).toFinset := by
  intro v hv
  simp only [List.mem_toFinset, CSP.vars, List.mem_flatMap, toCSP, toCSPCode, List.mem_append,
    List.mem_map, List.mem_filter, zipIdx_code, List.mem_finRange, true_and] at hv
  rw [List.mem_toFinset, mem_reachWiresCode_iff]
  rcases hv with ⟨_, ⟨_, ⟨⟨j, rfl⟩, hreach⟩, rfl⟩ | ⟨o, rfl⟩, hv_mem⟩
  · have hw_reach := (any_reachWiresCode_iff c j).mp hreach
    rcases List.mem_cons.mp hv_mem with rfl | harg
    · exact ⟨.gate j, rfl, hw_reach⟩
    · simp only [Line.code, List.mem_ofFn] at harg
      obtain ⟨a, rfl⟩ := harg
      exact ⟨(c.program.lines j).wires a, rfl, .arg a hw_reach⟩
  · simp only [List.mem_singleton] at hv_mem
    exact ⟨c.outputs o, by simp [hv_mem, Circuit.code], .output o⟩

/-- Every variable occurring in `toCNF c I acc` belongs to `(reachWiresCode n c.code).toFinset`. -/
theorem vars_toCNF_subset (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) :
    (toCNF c I acc).vars.toFinset ⊆ (reachWiresCode n c.code).toFinset := fun _ hv =>
  vars_toCSP_subset c (List.mem_toFinset.mpr (CSP.mem_vars_toCNF (List.mem_toFinset.mp hv)))

/-- `(reachWiresCode n c.code).toFinset` has cardinality `Nat.card (Signal c)`. -/
theorem card_reachWiresCode_toFinset (c : Circuit σ n m) :
    (reachWiresCode n c.code).toFinset.card = Nat.card (Signal c) := by
  let f : Signal c → {i : ℕ // i ∈ (reachWiresCode n c.code).toFinset} := fun w =>
    ⟨w.val.toNat, List.mem_toFinset.mpr ((mem_reachWiresCode_iff c _).mpr ⟨w.val, rfl, w.property⟩)⟩
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h => Subtype.ext (Wire.toNat_injective (Subtype.mk.inj h)),
     fun ⟨i, hi⟩ =>
       let ⟨w, hw, hr⟩ := (mem_reachWiresCode_iff c i).mp (List.mem_toFinset.mp hi)
       ⟨⟨w, hr⟩, Subtype.ext hw⟩⟩
  exact (Nat.card_eq_finsetCard _).symm.trans (Nat.card_congr (Equiv.ofBijective f hbij).symm)

/-- When `c.FanInAtMost k`, `toCNF c I acc` uses at most `k * c.size + m` distinct variables. -/
theorem numVars_toCNF_le {c : Circuit σ n m} (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) {k : ℕ} (hfan : c.FanInAtMost k) :
    (toCNF c I acc).numVars ≤ k * c.size + m :=
  (Finset.card_le_card (vars_toCNF_subset c I acc)).trans <|
    (card_reachWiresCode_toFinset c).trans_le (card_signal_le hfan)

/-- `toCNF c I acc` uses at most `n + c.size` distinct variables (all wire numbers lie below
`n + c.size`). -/
theorem numVars_toCNF_le_add_size (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) :
    (toCNF c I acc).numVars ≤ n + c.size := by
  have hsub : (reachWiresCode n c.code).toFinset ⊆ Finset.range (n + c.size) := fun i hi => by
    obtain ⟨w, rfl, _⟩ := (mem_reachWiresCode_iff c i).mp (List.mem_toFinset.mp hi)
    exact Finset.mem_range.mpr w.toNat_lt
  exact (Finset.card_le_card ((vars_toCNF_subset c I acc).trans hsub)).trans_eq
    (Finset.card_range _)

/-- The serialized CSP has one constraint for each reachable gate and one for each output. -/
theorem length_toCSPCode (code : List (σ.Op × List ℕ) × List ℕ) :
    (toCSPCode m n code).length = reachGateCountCode n code + m := by
  simp only [toCSPCode, List.length_append, List.length_map, List.length_finRange,
    reachGateCountCode, List.countP_eq_length_filter]

/-- Every reachable gate wire is a variable of the compiled formula: a gate constraint forbids the
local tuple with the wrong output bit, and that clause mentions the gate's wire. -/
theorem reachGateCountCode_le_numVars_toCNFCode (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) (code : List (σ.Op × List ℕ) × List ℕ) :
    reachGateCountCode n code ≤ (toCNFCode I acc n code).numVars := by
  classical
  set L := code.1.zipIdx.filter fun gj => (reachWiresCode n code).any (· == n + gj.2)
  have hnodup : (L.map fun gj => n + gj.2).Nodup := by
    simpa only [List.map_map, Function.comp_def] using
      ((List.filter_sublist.map Prod.snd).nodup (List.nodup_zipIdx_map_snd code.1)).map
        (f := (n + ·)) fun _ _ => Nat.add_left_cancel
  rw [reachGateCountCode, List.countP_eq_length_filter, ← List.length_map (f := fun gj => n + gj.2),
    ← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_le_card fun w hw => ?_
  obtain ⟨⟨g, j⟩, hgj, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  let inBits : List Bool := List.replicate g.2.length false
  let bits : List Bool := (!I g.1 fun a => inBits.getD a.val false) :: inBits
  have hcl : Cslib.Logic.PL.Constraint.forbidClause ((n + j) :: g.2) bits ∈
      toCNFCode I acc n code :=
    List.mem_flatMap.mpr ⟨⟨Sum.inl g.1, (n + j) :: g.2⟩,
      List.mem_append_left _ (List.mem_map_of_mem hgj),
      List.mem_map_of_mem
        (List.mem_filter.mpr ⟨by simp [bits, inBits], by simp [circuitSem, bits]⟩)⟩
  simp only [List.mem_toFinset, CNF.vars, List.mem_map, List.mem_flatten]
  exact ⟨(n + j, !(!I g.1 fun a => inBits.getD a.val false)), ⟨_, hcl, by simp [bits]⟩, rfl⟩

/-- **Clause density.** When `c.FanInAtMost k`, `toCNF c I acc` has at most
`2 ^ (k + 1) * (numVars + m)` clauses: there are `2 ^ (k + 1)` clauses for each reachable gate
and each output, and each reachable gate's wire is a variable. -/
theorem length_toCNF_le_numVars {c : Circuit σ n m} (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) {k : ℕ} (hfan : c.FanInAtMost k) :
    (toCNF c I acc).length ≤ 2 ^ (k + 1) * ((toCNF c I acc).numVars + m) :=
  (CSP.length_toCNF_le _ fun _ hcon => length_scope_le_of_mem_toCSP hfan hcon).trans <| by
    rw [toCSP, length_toCSPCode]
    exact Nat.mul_le_mul_left _
      (Nat.add_le_add_right (reachGateCountCode_le_numVars_toCNFCode I acc c.code) m)

/-- Bounded fan-in gives at most a constant number of clauses per gate and output. -/
theorem length_toCNF_le_size {c : Circuit σ n m} (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) {k : ℕ} (hfan : c.FanInAtMost k) :
    (toCNF c I acc).length ≤ 2 ^ (k + 1) * (c.size + m) := by
  change ((toCSP c).toCNF (circuitSem I acc)).length ≤ _
  refine (CSP.length_toCNF_le _ fun _ hcon => length_scope_le_of_mem_toCSP hfan hcon).trans ?_
  rw [toCSP, length_toCSPCode]
  unfold reachGateCountCode
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact List.countP_le_length.trans_eq (by simp)

end StructuralBounds

/-! ### Exact counting through `Compiler.network` -/

section ExactCounting

variable {σ : Signature} {n m : ℕ}

private def accSet (acc : Fin m → Bool → Bool) (o : Fin m) : Set Bool :=
  {b | acc o b = true}

private theorem eval_toCNF_iff_satisfies_network (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) (τ : ℕ → Bool) :
    (toCNF c I acc).eval τ = true ↔
      (network c I (accSet acc)).Satisfies (fun i => τ i.val)
        (fun e => τ e.signal.val.toNat) := by
  change ((toCSP c).toCNF (circuitSem I acc)).eval τ = true ↔ _
  rw [CSP.eval_toCNF, CSP.eval, toCSP, toCSPCode, List.all_append, Bool.and_eq_true, List.all_map,
    List.all_eq_true, List.all_eq_true]
  simp only [Function.comp_def, List.mem_filter, zipIdx_code, List.mem_map, List.mem_finRange,
    true_and, and_imp, forall_exists_index, forall_apply_eq_imp_iff]
  have hout (o : Fin m) :
      Cslib.Logic.PL.Constraint.eval (circuitSem I acc) τ
          ⟨Sum.inr o, [c.code.2.getD o.val 0]⟩ = true ↔
        τ (outEdge c o).signal.val.toNat ∈ accSet acc o := by
    simp [Cslib.Logic.PL.Constraint.eval, circuitSem, Circuit.code, accSet, consumed]
  constructor
  · rintro ⟨hgates, houts⟩ (⟨_ | g, hw⟩ | j | o)
    · rfl
    · have hcl := hgates g ((any_reachWiresCode_iff c g).mpr hw)
      have heq := (eval_gateConstraint_eq_true_iff I acc (Line.length_code_snd _) τ).mp hcl
      dsimp only [network, Constraint, emit, argEdge]
      simpa [Line.code, consumed] using heq
    · rintro (⟨_, ⟨_ | _, _⟩⟩ | _) he <;> cases he <;> rfl
    · exact (hout o).mp (houts o)
  · intro hsat
    refine ⟨fun g hany => ?_, fun o => (hout o).mpr (hsat (.output o))⟩
    have hw_reach := (any_reachWiresCode_iff c g).mp hany
    rw [eval_gateConstraint_eq_true_iff I acc (Line.length_code_snd _) τ]
    have hsat' := hsat (.signal ⟨.gate g, hw_reach⟩)
    dsimp only [network, Constraint, emit, argEdge] at hsat'
    simpa [Line.code, consumed] using hsat'

/-- A Boolean assignment satisfying the compiled clauses gives an accepted circuit input on
the initial segment of variables. -/
theorem accepts_of_eval_toCNF (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) (τ : ℕ → Bool) (h : (toCNF c I acc).eval τ = true) :
    ∀ o, acc o (c.eval I (fun i => τ i.val) o) = true :=
  (satisfies_iff.mp ((eval_toCNF_iff_satisfies_network c I acc τ).mp h)).1

/-- Every accepted input extends to a satisfying assignment of the compiled clauses,
using that input on the initial segment of variables. -/
theorem exists_eval_toCNF_of_accepts (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) (x : Fin n → Bool)
    (h : ∀ o, acc o (c.eval I x o) = true) :
    ∃ τ : ℕ → Bool, (∀ i : Fin n, τ i.val = x i) ∧ (toCNF c I acc).eval τ = true := by
  let τ := fun v => if hv : v < n + c.size then c.program.trace I x (Wire.ofNat v hv) else false
  have hw (w : Wire n c.size) : τ w.toNat = c.program.trace I x w := by
    simp [τ, w.toNat_lt]
  have hin (i : Fin n) : τ i.val = x i := hw (.input i)
  refine ⟨τ, hin, (eval_toCNF_iff_satisfies_network c I acc τ).mpr ?_⟩
  rw [show (fun i : Fin n => τ i.val) = x from funext hin]
  exact satisfies_iff.mpr ⟨h, funext fun e => hw e.signal.val⟩

/-- **Exact counting via `Compiler.network`.** For every circuit `c : Circuit σ n m`,
interpretation `I`, and output predicate `acc`, the number of accepted inputs equals
`2 ^ freeShift c I acc * (toCNF c I acc).modelCount`. -/
theorem acceptCount_eq_two_pow_freeShift_mul_modelCount (c : Circuit σ n m)
    (I : Interpretation σ Bool) (acc : Fin m → Bool → Bool) :
    c.acceptCount I acc = 2 ^ freeShift c I acc * (toCNF c I acc).modelCount := by
  classical
  let G : Finset (Fin c.size) :=
    Finset.univ.filter fun j => (reachWiresCode n c.code).any (· == n + j.val) = true
  let T : Finset ℕ := Finset.range n ∪ G.image fun j => n + j.val
  let extendT (τ : T → Bool) (v : ℕ) : Bool := if h : v ∈ T then τ ⟨v, h⟩ else false
  have hmemT_in (i : Fin n) : i.val ∈ T := Finset.mem_union_left _ (Finset.mem_range.mpr i.isLt)
  have hreach_T : ∀ {w : Wire n c.size}, Reach c w → w.toNat ∈ T
    | .input i, _ => hmemT_in i
    | .gate j, hw => Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (any_reachWiresCode_iff c j).mpr hw⟩, rfl⟩)
  have hT_card : T.card = n + reachGateCountCode n c.code := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hv h => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
        exact Nat.not_lt.mpr (Nat.le_add_right n _) (Finset.mem_range.mp hv)),
      Finset.card_range,
      Finset.card_image_of_injective _ fun _ _ h => Fin.ext (Nat.add_left_cancel h),
      reachGateCountCode, zipIdx_code, List.countP_map, ← List.ofFn_id, List.countP_ofFn]
    rfl
  have hT_lt (v : T) : v.val < n + c.size := by
    rcases Finset.mem_union.mp v.property with hv | hv
    · exact lt_of_lt_of_le (Finset.mem_range.mp hv) (Nat.le_add_right n c.size)
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hv
      exact hj ▸ Nat.add_lt_add_left j.isLt n
  refine Eq.trans ?_ ((CNF.modelCountOn_eq_mul_modelCount _ T (fun v hv => by
    obtain ⟨w, rfl, hr⟩ := (mem_reachWiresCode_iff c v).mp
      (List.mem_toFinset.mp (vars_toCNF_subset c I acc hv))
    exact hreach_T hr)).trans (by rw [hT_card]; rfl))
  have hsat {τ : T → Bool} (hτ : (toCNF c I acc).eval (extendT τ) = true) :=
    (eval_toCNF_iff_satisfies_network c I acc (extendT τ)).mp hτ
  symm
  refine Finset.card_bij (fun τ _ i => τ ⟨i.val, hmemT_in i⟩)
    (fun τ hτ => by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, extendT, hmemT_in, ↓reduceDIte,
        accSet, Set.mem_ofPred_eq] using (satisfies_iff.mp (hsat (Finset.mem_filter.mp hτ).2)).1)
    (fun τ₁ h₁ τ₂ h₂ h => ?_) (fun x hx => ?_)
  · have hin : (fun i : Fin n => extendT τ₁ i.val) = fun i : Fin n => extendT τ₂ i.val :=
      funext fun i => by simpa only [extendT, hmemT_in, ↓reduceDIte] using congrFun h i
    funext ⟨v, hv⟩
    rcases Finset.mem_union.mp hv with hvR | hvG
    · exact congrFun h ⟨v, Finset.mem_range.mp hvR⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hvG
      have hw : Reach c (.gate j) := (any_reachWiresCode_iff c j).mp (Finset.mem_filter.mp hj).2
      have he₂ := eq_trace (hsat (Finset.mem_filter.mp h₂).2) (head ⟨.gate j, hw⟩)
      rw [← hin] at he₂
      simpa only [signal_head, Wire.toNat_gate, extendT, hv, ↓reduceDIte] using
        (eq_trace (hsat (Finset.mem_filter.mp h₁).2) (head ⟨.gate j, hw⟩)).trans he₂.symm
  · let τ : T → Bool := fun v => c.program.trace I x (Wire.ofNat v.val (hT_lt v))
    have hτ_val (i : Fin n) : τ ⟨i.val, hmemT_in i⟩ = x i :=
      show c.program.trace I x (Wire.ofNat i.val _) = c.program.trace I x (.input i) from
        congrArg _ (Wire.toNat_injective (by simp))
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hτ_val⟩
    rw [eval_toCNF_iff_satisfies_network,
      show (fun i : Fin n => extendT τ i.val) = x from
        funext fun i => by simp [extendT, hmemT_in, hτ_val],
      show (fun e : Edge c => extendT τ e.signal.val.toNat) =
          fun e => c.program.trace I x e.signal.val from
        funext fun e => by simp [extendT, hreach_T e.signal.property, τ]]
    exact satisfies_trace (Finset.mem_filter.mp hx).2

/-- Single-output `#Circuit-SAT` specialization of
`acceptCount_eq_two_pow_freeShift_mul_modelCount`. -/
theorem satCount_eq_two_pow_satFreeShift_mul_modelCount (c : Circuit σ n 1)
    (I : Interpretation σ Bool) :
    c.satCount I = 2 ^ satFreeShift c I * (toSatCNF c I).modelCount := by
  rw [c.satCount_eq_acceptCount I]
  exact acceptCount_eq_two_pow_freeShift_mul_modelCount c I (fun _ b => b)

/-- `toCNF c I acc` is satisfiable iff `c` has an input accepted by `acc`. -/
theorem satisfiable_toCNF_iff (c : Circuit σ n m) (I : Interpretation σ Bool)
    (acc : Fin m → Bool → Bool) :
    (toCNF c I acc).Satisfiable ↔
      ∃ x : Fin n → Bool, ∀ o, acc o (c.eval I x o) = true := by
  have hpos : (0 < c.acceptCount I acc) ↔
      ∃ x : Fin n → Bool, ∀ o, acc o (c.eval I x o) = true := by
    simp [Circuit.acceptCount, Finset.card_pos, Finset.Nonempty]
  rw [← CNF.modelCount_pos_iff, ← hpos, acceptCount_eq_two_pow_freeShift_mul_modelCount]
  exact ⟨fun h => mul_pos (pow_pos Nat.zero_lt_two _) h, Nat.pos_of_mul_pos_left⟩

/-- `toSatCNF c I` is satisfiable iff `⟨n, c⟩ ∈ SignatureCircuitSAT I`. -/
theorem satisfiable_toSatCNF_iff (c : Circuit σ n 1) (I : Interpretation σ Bool) :
    (toSatCNF c I).Satisfiable ↔
      (⟨n, c⟩ : Σ n, Circuit σ n 1) ∈ Cslib.Complexity.SignatureCircuitSAT I := by
  rw [toSatCNF, satisfiable_toCNF_iff]
  exact exists_congr fun _ => ⟨fun h => h 0, fun h o => Subsingleton.elim (0 : Fin 1) o ▸ h⟩

end ExactCounting

end Cslib.Circuits.Frontier.Compiler
