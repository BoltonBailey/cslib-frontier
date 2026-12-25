/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.Encoding.Basic
public import CslibFrontier.Computability.Circuit.Encoding.Evaluation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Signature-parametric polynomial-time circuit depth

Computes the unweighted or weighted depth (`Circuit.depthWith cost`) of any multi-output circuit
`c : Σ n, Circuit σ n m` in unary (`encUnary`) from `Circuit.encCircuit encOp m c` in polynomial
time for *any* circuit signature `σ` and operation encoding `encOp : σ.Op ↪ List Bool`, provided
`cost : σ.Op → ℕ` is computable in polynomial time (`encOp ↪ encUnary`), with no finiteness or
fan-in restriction on `σ`.

Unlike `Cslib.Circuits.Boolean.wireDepthsCode`
(`CslibFrontier/Computability/Circuit/Boolean/DepthTime.lean`), which specializes
`evalCode (depthInterpretation 1)` to fixed-arity `Boolean.signature` gates and ignores surplus
wires on malformed codes, `rawDepthWithTable` folds `max` over each gate's listed input wires and
adds `cost g.1` without assuming `σ.Arity` is fixed or polynomial-time computable from `encOp`. On
every well-formed circuit (`Program.IsCodeFrom`), `rawDepthWithTable` agrees with
`evalCode (depthInterpretation cost)` and `rawDepthWithCode` computes `Circuit.depthWith cost`
(specializing at `cost := fun _ => 1` to `rawDepthTable`, `rawDepthCode`, and `Circuit.depth`).

## Main definitions

* `Cslib.Circuits.Circuit.rawDepthWithTable`, `Cslib.Circuits.Circuit.rawDepthTable`:
  signature-parametric weighted and unweighted wire-depth tables on raw gate lists.
* `Cslib.Circuits.Circuit.rawDepthWithCode`, `Cslib.Circuits.Circuit.rawDepthCode`:
  maximum wire depth over designated output indices.

## Main results

* `Cslib.Circuits.Circuit.rawDepthWithTable_eq_evalCode`,
  `Cslib.Circuits.Circuit.length_rawDepthWithTable`,
  `Cslib.Circuits.Circuit.le_of_mem_rawDepthWithTable`,
  `Cslib.Circuits.Circuit.getD_rawDepthWithTable_input`,
  `Cslib.Circuits.Circuit.getD_rawDepthWithTable_wire_le`,
  `Cslib.Circuits.Circuit.rawDepthWithCode_code_eq_depthWith`, and their unweighted (`cost = 1`)
  specializations (`length_rawDepthTable`, `le_of_mem_rawDepthTable`, `getD_rawDepthTable_input`,
  `one_le_getD_rawDepthTable_gate`, `getD_rawDepthTable_wire_lt`, `rawDepthCode_code_eq_depth`).
* `Cslib.Circuits.Circuit.computableInPolyTime_rawDepthWithTable`,
  `Cslib.Circuits.Circuit.computableInPolyTime_rawDepthWithCode`,
  `Cslib.Circuits.Circuit.computableInPolyTime_circuitDepthWith`: polynomial-time weighted depth
  computation over an arbitrary signature `(σ, encOp)` for any polytime gate cost.
* `Cslib.Circuits.Circuit.computableInPolyTime_rawDepthTable`,
  `Cslib.Circuits.Circuit.computableInPolyTime_rawDepthCode`,
  `Cslib.Circuits.Circuit.computableInPolyTime_circuitDepth`: polynomial-time unweighted circuit
  depth computation over an arbitrary signature `(σ, encOp)` and output arity `m`.
-/

public section

namespace Cslib.Circuits.Circuit

open Turing.MultiTapeTM ComputableInPolyTime

/-- Signature-parametric weighted wire-depth table on raw gate lists: inputs start at depth `0`,
and each gate `g` receives `cost g.1` plus the maximum depth of its listed input wires. -/
@[expose] def rawDepthWithTable {σ : Signature} (cost : σ.Op → ℕ) (n : ℕ)
    (gates : List (σ.Op × List ℕ)) : List ℕ :=
  gates.foldl (fun table g =>
    table ++ [g.2.foldl (fun acc w => max acc (table.getD w 0)) 0 + cost g.1])
    (List.replicate n 0)

/-- Maximum weighted wire depth over the designated output list `code.2`, with `0` for no
outputs. -/
@[expose] def rawDepthWithCode {σ : Signature} (cost : σ.Op → ℕ) (n : ℕ)
    (code : List (σ.Op × List ℕ) × List ℕ) : ℕ :=
  code.2.foldl (fun acc w => max acc ((rawDepthWithTable cost n code.1).getD w 0)) 0

/-- Signature-parametric wire-depth table on raw gate lists: inputs start at depth `0`, and each
gate receives `1` plus the maximum depth of its listed input wires. -/
@[expose] def rawDepthTable {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) : List ℕ :=
  rawDepthWithTable (fun _ => 1) n gates

/-- Maximum wire depth over the designated output list `code.2`, with `0` for no outputs. -/
@[expose] def rawDepthCode {σ : Signature} (n : ℕ) (code : List (σ.Op × List ℕ) × List ℕ) : ℕ :=
  rawDepthWithCode (fun _ => 1) n code

/-- Appending one gate to `rawDepthWithTable cost n gates` appends its max-plus-cost entry. -/
private theorem rawDepthWithTable_append_singleton {σ : Signature} (cost : σ.Op → ℕ) (n : ℕ)
    (gates : List (σ.Op × List ℕ)) (g : σ.Op × List ℕ) :
    rawDepthWithTable cost n (gates ++ [g]) =
      rawDepthWithTable cost n gates ++
        [g.2.foldl (fun acc w => max acc ((rawDepthWithTable cost n gates).getD w 0)) 0 +
          cost g.1] := by
  simp only [rawDepthWithTable, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `rawDepthWithTable cost n gates` is a prefix of `rawDepthWithTable cost n (gates ++ rest)`. -/
theorem prefix_rawDepthWithTable_append {σ : Signature} (cost : σ.Op → ℕ) (n : ℕ)
    (gates rest : List (σ.Op × List ℕ)) :
    rawDepthWithTable cost n gates <+: rawDepthWithTable cost n (gates ++ rest) := by
  induction rest using List.reverseRecOn with
  | nil => simp
  | append_singleton rest g ih =>
    rw [← List.append_assoc, rawDepthWithTable_append_singleton]
    exact ih.trans (List.prefix_append _ _)

/-- The weighted wire-depth table has length `n + gates.length`. -/
@[simp] theorem length_rawDepthWithTable {σ : Signature} (cost : σ.Op → ℕ) (n : ℕ)
    (gates : List (σ.Op × List ℕ)) :
    (rawDepthWithTable cost n gates).length = n + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp [rawDepthWithTable]
  | append_singleton gates g ih =>
    simp [rawDepthWithTable_append_singleton, ih, Nat.add_assoc]

/-- The wire-depth table has length `n + gates.length`. -/
@[simp] theorem length_rawDepthTable {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) :
    (rawDepthTable n gates).length = n + gates.length :=
  length_rawDepthWithTable (fun _ => 1) n gates

/-- If every gate's operation in `gates` has cost at most `K`, every entry of
`rawDepthWithTable cost n gates` is bounded by `K * gates.length`. -/
theorem le_of_mem_rawDepthWithTable {σ : Signature} (cost : σ.Op → ℕ) {K : ℕ} (n : ℕ)
    (gates : List (σ.Op × List ℕ)) (hcost : ∀ g ∈ gates, cost g.1 ≤ K) :
    ∀ v ∈ rawDepthWithTable cost n gates, v ≤ K * gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp [rawDepthWithTable]
  | append_singleton gates g ih =>
    intro v hv
    have hg_all : ∀ g' ∈ gates, cost g'.1 ≤ K := fun g' hg' =>
      hcost g' (List.mem_append_left _ hg')
    rw [rawDepthWithTable_append_singleton, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact (ih hg_all v hv).trans (Nat.mul_le_mul_left K (by simp))
    · rw [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one, ← List.foldl_map]
      exact Nat.add_le_add (List.foldl_max_le (Nat.zero_le _)
        (List.forall_mem_map.mpr fun w _ => List.getD_le_of_forall_le (ih hg_all) w))
        (hcost g (List.mem_append_right _ (List.mem_singleton_self g)))

/-- Every entry of `rawDepthTable n gates` is bounded by `gates.length`. -/
theorem le_of_mem_rawDepthTable {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) :
    ∀ v ∈ rawDepthTable n gates, v ≤ gates.length := by
  simpa only [rawDepthTable, Nat.one_mul] using
    le_of_mem_rawDepthWithTable (fun _ => 1) n gates fun _ _ => le_rfl

/-- Gate `g < gates.length` in `rawDepthWithTable cost n gates` equals `cost gates[g].1` plus
the maximum depth of its input wires in `rawDepthWithTable cost n (gates.take g)`. -/
theorem getD_rawDepthWithTable_gate {σ : Signature} (cost : σ.Op → ℕ) (n : ℕ)
    (gates : List (σ.Op × List ℕ)) {g : ℕ} (hg : g < gates.length) :
    (rawDepthWithTable cost n gates).getD (n + g) 0 =
      gates[g].2.foldl
        (fun acc w => max acc ((rawDepthWithTable cost n (gates.take g)).getD w 0)) 0 +
        cost gates[g].1 := by
  have hsplit : gates.take g ++ [gates[g]] ++ gates.drop (g + 1) = gates := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hg,
      List.take_append_drop]
  have hpre := prefix_rawDepthWithTable_append cost n (gates.take g ++ [gates[g]])
    (gates.drop (g + 1))
  rw [hsplit, rawDepthWithTable_append_singleton] at hpre
  obtain ⟨rest, hrest⟩ := hpre
  have hlen : (rawDepthWithTable cost n (gates.take g)).length = n + g := by
    simp [Nat.min_eq_left hg.le]
  rw [← hrest, List.append_assoc, List.singleton_append, ← hlen]
  exact List.getD_append_cons_length _ _ _ _

/-- Every input wire `u < n` has weighted depth `0` in `rawDepthWithTable cost n gates`. -/
theorem getD_rawDepthWithTable_input {σ : Signature} (cost : σ.Op → ℕ) (n : ℕ)
    (gates : List (σ.Op × List ℕ)) {u : ℕ} (hu : u < n) :
    (rawDepthWithTable cost n gates).getD u 0 = 0 := by
  obtain ⟨t, ht⟩ := prefix_rawDepthWithTable_append cost n [] gates
  rw [List.nil_append] at ht
  rw [← ht, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [rawDepthWithTable, hu])]
  simp [rawDepthWithTable, hu]

/-- Every input wire `u < n` has depth `0` in `rawDepthTable n gates`. -/
theorem getD_rawDepthTable_input {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ)) {u : ℕ}
    (hu : u < n) : (rawDepthTable n gates).getD u 0 = 0 :=
  getD_rawDepthWithTable_input (fun _ => 1) n gates hu

/-- Every gate wire `n + g` (`g < gates.length`) has depth at least `1` in
`rawDepthTable n gates`. -/
theorem one_le_getD_rawDepthTable_gate {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ))
    {g : ℕ} (hg : g < gates.length) : 1 ≤ (rawDepthTable n gates).getD (n + g) 0 := by
  change 1 ≤ (rawDepthWithTable (fun _ => 1) n gates).getD (n + g) 0
  rw [getD_rawDepthWithTable_gate (fun _ => 1) n gates hg]
  exact Nat.le_add_left _ _

/-- Every backward-referencing wire `u < n + g` feeding gate `g` satisfies
`depth u + cost gates[g].1 ≤ depth (n + g)` in `rawDepthWithTable cost n gates`. -/
theorem getD_rawDepthWithTable_wire_le {σ : Signature} (cost : σ.Op → ℕ) (n : ℕ)
    (gates : List (σ.Op × List ℕ)) {g : ℕ} (hg : g < gates.length) {u : ℕ}
    (hu : u ∈ gates[g].2) (hu_lt : u < n + g) :
    (rawDepthWithTable cost n gates).getD u 0 + cost gates[g].1 ≤
      (rawDepthWithTable cost n gates).getD (n + g) 0 := by
  rw [getD_rawDepthWithTable_gate cost n gates hg, ← List.foldl_map]
  have hpre := prefix_rawDepthWithTable_append cost n (gates.take g) (gates.drop g)
  rw [List.take_append_drop] at hpre
  obtain ⟨rest, hrest⟩ := hpre
  have hget : (rawDepthWithTable cost n gates).getD u 0 =
      (rawDepthWithTable cost n (gates.take g)).getD u 0 := by
    rw [← hrest, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [Nat.min_eq_left hg.le, hu_lt])]
  rw [hget]
  refine Nat.add_le_add_right (List.mem_le_foldl_max ?_) _
  exact List.mem_map_of_mem hu

/-- Every backward-referencing wire `u < n + g` feeding gate `g` has depth strictly smaller than
gate `n + g` in `rawDepthTable n gates`. -/
theorem getD_rawDepthTable_wire_lt {σ : Signature} (n : ℕ) (gates : List (σ.Op × List ℕ))
    {g : ℕ} (hg : g < gates.length) {u : ℕ} (hu : u ∈ gates[g].2) (hu_lt : u < n + g) :
    (rawDepthTable n gates).getD u 0 + 1 ≤ (rawDepthTable n gates).getD (n + g) 0 :=
  getD_rawDepthWithTable_wire_le (fun _ => 1) n gates hg hu hu_lt

/-- On gate lists whose gates have as many inputs as their arities, `rawDepthWithTable` agrees
with `evalCode (depthInterpretation cost)`. -/
theorem rawDepthWithTable_eq_evalCode {σ : Signature} (cost : σ.Op → ℕ) (n : ℕ)
    (gates : List (σ.Op × List ℕ)) (h : ∀ g ∈ gates, g.2.length = σ.Arity g.1) :
    rawDepthWithTable cost n gates =
      evalCode (depthInterpretation (σ := σ) cost) 0 (List.replicate n 0) gates := by
  induction gates using List.reverseRecOn with
  | nil => rfl
  | append_singleton gates g ih =>
    rw [rawDepthWithTable_append_singleton, evalCode_append_singleton,
      ih fun g' hg' => h g' (List.mem_append_left _ hg')]
    set t := evalCode (depthInterpretation (σ := σ) cost) 0 (List.replicate n 0) gates
    have har : g.2.length = σ.Arity g.1 :=
      h g (List.mem_append_right _ (List.mem_singleton_self g))
    have hmap : (List.finRange (σ.Arity g.1)).map (fun a => g.2[a.val]?.elim 0 (t.getD · 0)) =
        g.2.map (t.getD · 0) :=
      List.ext_getElem (by simp [har]) fun _ _ hi' => by
        simp [List.getElem?_eq_getElem (by simpa using hi')]
    simp only [depthInterpretation, Fin.foldl_eq_finRange_foldl, ← List.foldl_map, hmap]

/-- Taking the maximum over the designated output wires of `rawDepthWithTable cost n c.code.1`
computes `c.depthWith cost` for any output arity `m`. -/
theorem rawDepthWithCode_code_eq_depthWith {σ : Signature} (cost : σ.Op → ℕ) {n m : ℕ}
    (c : Circuit σ n m) :
    rawDepthWithCode cost n c.code = c.depthWith cost := by
  have hout (j : Fin m) :
      (rawDepthWithTable cost n c.program.code).getD (c.outputs j).toNat 0 =
        c.program.wireDepthsWith cost (c.outputs j) := by
    change (rawDepthWithTable cost n c.code.1).getD (c.outputs j).toNat 0 = _
    rw [rawDepthWithTable_eq_evalCode cost n c.code.1 fun g hg => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
          exact (c.isCodeFrom_code.getElem j hj).1,
      c.getD_evalCode_depthInterpretation cost j]
  simp only [rawDepthWithCode, Circuit.code, List.ofFn_eq_map, List.foldl_map, hout]
  rw [Circuit.depthWith, Fin.foldl_eq_finRange_foldl]

/-- Taking the maximum over the designated output wires of `rawDepthTable n c.code.1` computes
`c.depth` for any output arity `m`. -/
theorem rawDepthCode_code_eq_depth {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    rawDepthCode n c.code = c.depth := by
  rw [rawDepthCode, rawDepthWithCode_code_eq_depthWith]
  exact Circuit.depthWith_one c

private theorem computableInPolyTime_rawDepthWithStep {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (cost : σ.Op → ℕ) (hcost : ComputableInPolyTime cost encOp encUnary) :
    ComputableInPolyTime
      (fun p : List ℕ × (σ.Op × List ℕ) =>
        p.1 ++ [p.2.2.foldl (fun acc w => max acc (p.1.getD w 0)) 0 + cost p.2.1])
      (encProd (encList encUnary) (Circuit.encGate encOp)) (encList encUnary) := by
  have _ := hcost
  have hvals := mapWithInput (f := fun p w => p.1.getD w 0)
    (by polytime : ComputableInPolyTime (fun p : List ℕ × (σ.Op × List ℕ) => p.2.2)
      (encProd (encList encUnary) (Circuit.encGate encOp)) (encList encNat))
    (listGetD_binary (encA := encUnary) (encL := encList encUnary) 0 (by polytime) (by polytime))
  have _ : ComputableInPolyTime
      (fun p : List ℕ × (σ.Op × List ℕ) =>
        p.2.2.foldl (fun acc w => max acc (p.1.getD w 0)) 0)
      (encProd (encList encUnary) (Circuit.encGate encOp)) encUnary := by
    simpa only [Function.comp_def, List.foldl_map] using (unary_foldl_max 0).comp hvals
  polytime

/-- **Signature-parametric polynomial-time weighted wire-depth table:** for any signature `σ`,
operation encoding `encOp : σ.Op ↪ List Bool`, and polynomial-time gate cost `cost : σ.Op → ℕ`,
computing `rawDepthWithTable cost n gates` from `(n, gates)` runs in polynomial time (producing
`encList encUnary`). -/
theorem computableInPolyTime_rawDepthWithTable {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (cost : σ.Op → ℕ) (hcost_pt : ComputableInPolyTime cost encOp encUnary) :
    ComputableInPolyTime (fun p : ℕ × List (σ.Op × List ℕ) => rawDepthWithTable cost p.1 p.2)
      (encProd encUnary (encList (Circuit.encGate encOp))) (encList encUnary) := by
  let encG := Circuit.encGate encOp
  obtain ⟨c, d, hcd⟩ := hcost_pt.polyBounded_length.exists_le
  have _ : ComputableInPolyTime (fun p : ℕ × List (σ.Op × List ℕ) => p.2.length)
      (encProd encUnary (encList encG)) encUnary := by polytime
  have _ : ComputableInPolyTime (fun p : ℕ × List (σ.Op × List ℕ) => p.1)
      (encProd encUnary (encList encG)) encUnary := by polytime
  refine foldl' (by polytime) (by polytime)
    (computableInPolyTime_rawDepthWithStep encOp cost hcost_pt)
    (B := fun p =>
      (p.1 + p.2.length) *
        (2 * (c * ((encProd encUnary (encList encG) p).length + 1) ^ d * p.2.length) + 1))
    (by growth_poly)
    fun p i hi => ?_
  have hcost_take : ∀ g ∈ p.2.take i,
      cost g.1 ≤ c * ((encProd encUnary (encList encG) p).length + 1) ^ d := by
    intro g hg
    have hlen : (encOp g.1).length ≤ (encProd encUnary (encList encG) p).length :=
      (length_le_encProd_left encOp (encList encNat) g).trans
        ((SizedListEncoding.length_elem_le (encA := encG) (encL := encList encG) p.2 g
            (List.mem_of_mem_take hg)).trans
          (length_le_encProd_right encUnary (encList encG) p))
    have hcu : cost g.1 ≤ c * ((encOp g.1).length + 1) ^ d := by
      simpa only [encUnary_apply, List.length_replicate] using hcd g.1
    exact hcu.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d))
  change (encList encUnary (rawDepthWithTable cost p.1 (p.2.take i))).length ≤ _
  exact length_encList_unary_le
    (by rw [length_rawDepthWithTable]
        exact Nat.add_le_add_left ((List.length_take_le _ _).trans hi) _)
    fun v hv =>
      (le_of_mem_rawDepthWithTable cost _ _ hcost_take v hv).trans
        (Nat.mul_le_mul_left _ ((List.length_take_le _ _).trans hi))

/-- **Signature-parametric polynomial-time wire-depth table:** for any signature `σ` and operation
encoding `encOp : σ.Op ↪ List Bool`, computing `rawDepthTable n gates` from `(n, gates)` runs in
polynomial time (producing `encList encUnary`). -/
theorem computableInPolyTime_rawDepthTable {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × List (σ.Op × List ℕ) => rawDepthTable p.1 p.2)
      (encProd encUnary (encList (Circuit.encGate encOp))) (encList encUnary) :=
  computableInPolyTime_rawDepthWithTable encOp (fun _ => 1) (by polytime)

/-- **Signature-parametric polynomial-time weighted code depth:** for any signature `σ`, operation
encoding `encOp : σ.Op ↪ List Bool`, and polynomial-time gate cost `cost`, computing
`rawDepthWithCode cost n code` runs in polynomial time. -/
theorem computableInPolyTime_rawDepthWithCode {σ : Signature} (encOp : σ.Op ↪ List Bool)
    (cost : σ.Op → ℕ) (hcost_pt : ComputableInPolyTime cost encOp encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × (List (σ.Op × List ℕ) × List ℕ) => rawDepthWithCode cost p.1 p.2)
      (encProd encUnary (Circuit.encCode encOp)) encUnary := by
  have _ := computableInPolyTime_rawDepthWithTable encOp cost hcost_pt
  have hvals := mapWithInput (f := fun p w => (rawDepthWithTable cost p.1 p.2.1).getD w 0)
    (by polytime : ComputableInPolyTime
      (fun p : ℕ × (List (σ.Op × List ℕ) × List ℕ) => p.2.2)
      (encProd encUnary (Circuit.encCode encOp)) (encList encNat))
    (listGetD_binary (encA := encUnary) (encL := encList encUnary) 0 (by polytime) (by polytime))
  simpa only [rawDepthWithCode, Function.comp_def, List.foldl_map] using
    (unary_foldl_max 0).comp hvals

/-- **Signature-parametric polynomial-time code depth:** for any signature `σ` and operation
encoding `encOp : σ.Op ↪ List Bool`, computing `rawDepthCode n code` runs in polynomial time. -/
theorem computableInPolyTime_rawDepthCode {σ : Signature} (encOp : σ.Op ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × (List (σ.Op × List ℕ) × List ℕ) => rawDepthCode p.1 p.2)
      (encProd encUnary (Circuit.encCode encOp)) encUnary :=
  computableInPolyTime_rawDepthWithCode encOp (fun _ => 1) (by polytime)

/-- **Signature-parametric polynomial-time weighted circuit depth:** for any signature `σ`,
operation encoding `encOp : σ.Op ↪ List Bool`, polynomial-time gate cost `cost`, and output arity
`m`, computing `c.2.depthWith cost` from `Circuit.encCircuit encOp m c` runs in polynomial time
(producing `encUnary`), with no finiteness or fan-in assumption on `σ`. -/
theorem computableInPolyTime_circuitDepthWith {σ : Signature} (encOp : σ.Op ↪ List Bool) (m : ℕ)
    (cost : σ.Op → ℕ) (hcost_pt : ComputableInPolyTime cost encOp encUnary) :
    ComputableInPolyTime (fun c : Σ n, Circuit σ n m => c.2.depthWith cost)
      (Circuit.encCircuit encOp m) encUnary := by
  have _ := Circuit.computableInPolyTime_arity_code (σ := σ) encOp m
  have _ := computableInPolyTime_rawDepthWithCode encOp cost hcost_pt
  exact (by polytime : ComputableInPolyTime
      (fun c : Σ n, Circuit σ n m => rawDepthWithCode cost c.1 c.2.code)
      (Circuit.encCircuit encOp m) encUnary).of_enc_eq fun c =>
    congrArg encUnary (rawDepthWithCode_code_eq_depthWith cost c.2).symm

/-- **Signature-parametric polynomial-time circuit depth:** for any signature `σ`, operation
encoding `encOp : σ.Op ↪ List Bool`, and output arity `m`, computing `c.2.depth` from
`Circuit.encCircuit encOp m c` runs in polynomial time (producing `encUnary`), with no finiteness
or fan-in assumption on `σ`. -/
theorem computableInPolyTime_circuitDepth {σ : Signature} (encOp : σ.Op ↪ List Bool) (m : ℕ) :
    ComputableInPolyTime (fun c : Σ n, Circuit σ n m => c.2.depth)
      (Circuit.encCircuit encOp m) encUnary :=
  computableInPolyTime_circuitDepthWith encOp m (fun _ => 1) (by polytime)

end Cslib.Circuits.Circuit
