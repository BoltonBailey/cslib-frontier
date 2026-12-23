/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.NetlistJoin
public import CslibFrontier.Languages.Electrical.NetlistCertificate
public import CslibFrontier.Languages.Electrical.DCCertificate
public import CslibFrontier.Foundations.Data.List.SortBy
import CslibFrontier.Foundations.Data.List.PermRange

/-!
# Netlist isomorphisms, and transporting certificates along them

A **netlist isomorphism** from a netlist `c` to a netlist `c'` renames the nodes, the input
ports and the branches of `c` bijectively onto those of `c'` so that every branch of `c` becomes
a branch of `c'` with the same element kind and value, its terminals and control nodes renamed
along the node bijection and its input port along the input bijection. Repeated blocks of a
board (identical channels, regulator copies) are isomorphic netlists, whatever names, node order
and element order their texts use.

## The checker

A candidate isomorphism (`Cslib.Electrical.NetlistIso`) is untrusted data, three lists: node
`k + 1` of `c` goes to node `nodeMap[k]`, input port `k` to `inputMap[k]` and the branch at
position `b` to the branch at position `branchMap[b]`. A generator may find it by any search;
only the check is trusted. `Cslib.Electrical.NetlistIso.check c c'` evaluates, by `decide`:

* `c` and `c'` have as many nodes and input ports, and `branchMap` has one entry per branch;
* `nodeMap`, sorted, is `[1, …, c'.nodes]`, so that it is a bijection onto the non-ground nodes
  and sends no node to the ground (the ground `0` stays the ground);
* `inputMap`, sorted, is `[0, …, c'.inputs - 1]`;
* the pairs `(branchMap[b], renamed branch b)`, sorted by their first entries, are
  `(0, c'.branches[0]), (1, c'.branches[1]), …`: `branchMap` is a bijection onto the branch
  positions of `c'`, and the branch of `c'` at `branchMap[b]` is the renaming of branch `b`
  (`Cslib.Electrical.Branch.rename`, which keeps the element kind and value, renames the
  terminals and the control nodes of `E` and `G` by the node map and the input port by the
  input map).

Renaming reads the maps through `Cslib.Electrical.Part.node` and `Cslib.Electrical.Part.input`
of the part `σ.part c` without terminals, as a decomposition does
(`CslibFrontier.Languages.Electrical.NetlistDecomposition`); a node or input out of range of `c`
is renamed to the ground or to no input, which is what the semantics of `c` reads there. A
branch keeps its orientation: a resistor written `R n- n+` is not matched with one written
`R n+ n-`.

How the check computes these conditions is an implementation detail: it sorts the two maps and
the pairs with the kernel-evaluable merge sort `List.sortBy` and reads the maps as lists. No
bound on its running time is claimed.

## Semantics are invariant

For an accepted `σ`, the node, input and branch maps are bijections
(`Cslib.Electrical.NetlistIso.nodeEquiv`, `inputEquiv`, `branchEquiv`), and

* `Cslib.Electrical.NetlistIso.isTrajectoryOn_iff`: `(u', φ', i')` is a Kirchhoff trajectory of
  `c'` exactly when its pullback `(u' ∘ inputEquiv, φ' ∘ nodeEquiv, i' ∘ branchEquiv)` is one of
  `c`; since the pullback is a bijection, the trajectories (and, as constant trajectories, the
  DC operating points) of the two netlists correspond one to one;
* `Cslib.Electrical.NetlistIso.eval_renameProbe`: a renamed probe reads on `c'` what the probe
  reads on `c` on the pullback;
* `Cslib.Electrical.NetlistIso.append_comp_mnaEquiv`: on the vector of unknowns of the modified
  nodal equations (potentials, then branch currents), the pullback is the permutation
  `mnaEquiv`, which preserves the Euclidean norm.

## Certificate transport

Three kinds of certificate transport, with nodes, ports and probes renamed, without running a
checker on `c'`: the stability and response guarantee of `Cslib.Electrical.Text.NetlistCert`,
and accepted DC contradiction and DC ambiguity certificates. Other certified statements phrased
through `Netlist.IsTrajectoryOn` and probe readings transport through `isTrajectoryOn_iff` and
`eval_renameProbe` in the same way, but no lemma for them is given here.

* `Cslib.Electrical.NetlistIso.guarantee`: the guarantee of an accepted stability and response
  certificate (`Cslib.Electrical.Text.NetlistCert.Guarantee`) for a parsed netlist `P` holds for
  every netlist isomorphic to `P.netlist`: the renamed operating point is a trajectory, every
  differential state starts one, every zero-input trajectory converges to the operating point
  exponentially with the same constants, and the zero-state response from the renamed input
  ports to the renamed probes is that of the **same** checked realization of `P`. Hence every
  frequency-band, step-band or other certificate about that realization's transfer function or
  step response applies to `c'` unchanged.
* `Cslib.Electrical.NetlistIso.not_isTrajectoryOn_const_of_checkDCContradiction` and
  `Cslib.Electrical.NetlistIso.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity`: an
  accepted DC contradiction (no operating point) or DC ambiguity (a probe reading that takes
  every real value) for `c` holds for `c'` with the input renamed.

## Main definitions

* `Cslib.Electrical.NetlistIso`, `Cslib.Electrical.NetlistIso.check`: candidate isomorphisms
  and their checker.
* `Cslib.Electrical.NetlistIso.nodeEquiv`, `inputEquiv`, `branchEquiv`, `mnaEquiv`: the
  bijections of an accepted isomorphism.
* `Cslib.Electrical.NetlistIso.renameProbe`: a probe in the names of `c'`.

## Main results

* `Cslib.Electrical.NetlistIso.isTrajectoryOn_iff`,
  `Cslib.Electrical.NetlistIso.eval_renameProbe`.
* `Cslib.Electrical.NetlistIso.guarantee`.
* `Cslib.Electrical.NetlistIso.not_isTrajectoryOn_const_of_checkDCContradiction`,
  `Cslib.Electrical.NetlistIso.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity`.
-/

public section

open Set Matrix Finset Cslib.LinearAlgebra
open Cslib.ForMathlib.List.Perm (coe_finEquiv finEquiv)

namespace Cslib.Electrical

/-- **A candidate netlist isomorphism**, untrusted data checked by `NetlistIso.check`: node
`k + 1` is sent to node `nodeMap[k]`, input port `k` to input port `inputMap[k]`, and the branch
at position `b` to the branch at position `branchMap[b]`. -/
structure NetlistIso where
  /-- The image of each node `1, …, nodes`, in order. -/
  nodeMap : List ℕ
  /-- The image of each input port `0, …, inputs - 1`, in order. -/
  inputMap : List ℕ
  /-- The position of the image of each branch, in order. -/
  branchMap : List ℕ

namespace NetlistIso

variable (σ : NetlistIso)

/-! ### The checker

`part` and `branchEntries` are public because the exposed bodies of `check` and `renameProbe`
use them, and Lean does not allow a private name there; importing modules evaluate those bodies
by `decide +kernel` (as `CslibFrontierTests.NetlistIsomorphism` does). -/

/-- The netlist `c` as a part without terminals placed by the node and input maps of `σ`; its
`Part.node` and `Part.input` rename nodes and input references. -/
@[expose] def part (c : Netlist) : Part := ⟨c, [], σ.nodeMap, σ.inputMap⟩

/-- The branches of `c`, renamed, each with the position of its image. -/
@[expose] def branchEntries (c : Netlist) : List (ℕ × Branch) :=
  σ.branchMap.zip (c.branches.map (Branch.rename (σ.part c).node (σ.part c).input))

/-- **The isomorphism checker**: whether `σ` is an isomorphism from `c` to `c'`, as in the
module documentation. -/
@[expose] def check (c c' : Netlist) : Bool :=
  c.nodes == c'.nodes && c.inputs == c'.inputs && σ.branchMap.length == c.branches.length &&
    decide (List.sortBy (fun a b => decide (a ≤ b)) σ.nodeMap = List.range' 1 c'.nodes) &&
    decide (List.sortBy (fun a b => decide (a ≤ b)) σ.inputMap = List.range c'.inputs) &&
    let es := List.sortBy (fun a b => decide (a.1 ≤ b.1)) (σ.branchEntries c)
    decide (es.map Prod.fst = List.range c'.branches.length) &&
      decide (es.map Prod.snd = c'.branches)

/-- A probe of `c` in the names of `c'`: its nodes renamed by the node map, its branch by the
branch map. -/
@[expose] def renameProbe (c : Netlist) : Probe → Probe
  | .voltage p q => .voltage ((σ.part c).node p) ((σ.part c).node q)
  | .current b => .current (σ.branchMap.getD b b)

/-! ### What the check establishes -/

variable {σ} {c c' : Netlist}

private theorem perm_of_sortBy {α : Type*} {le : α → α → Bool} {l l' : List α}
    (h : List.sortBy le l = l') : l.Perm l' :=
  h ▸ (List.perm_sortBy le l).symm

/-- The facts that an accepted check gives. -/
private structure Facts (σ : NetlistIso) (c c' : Netlist) : Prop where
  nodes : c.nodes = c'.nodes
  inputs : c.inputs = c'.inputs
  branchMap_length : σ.branchMap.length = c.branches.length
  nodeMap : σ.nodeMap.Perm (List.range' 1 c'.nodes)
  inputMap : σ.inputMap.Perm (List.range c'.inputs)
  entries : (σ.branchEntries c).Perm ((List.range c'.branches.length).zip c'.branches)

private theorem facts (h : σ.check c c' = true) : Facts σ c c' := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hn, hm, hb, hN, hI, hf, hs⟩ := h
  refine ⟨hn, hm, hb, perm_of_sortBy hN, perm_of_sortBy hI, ?_⟩
  have := (List.perm_sortBy (fun a b : ℕ × Branch => decide (a.1 ≤ b.1)) (σ.branchEntries c))
  rw [← List.zip_unzip (List.sortBy _ (σ.branchEntries c)), List.unzip_fst, List.unzip_snd, hf,
    hs] at this
  exact this.symm

private theorem Facts.branches_length (hF : Facts σ c c') :
    c.branches.length = c'.branches.length := by
  have := hF.entries.length_eq
  simp only [branchEntries, List.length_zip, List.length_map, List.length_range,
    hF.branchMap_length, min_self] at this
  exact this

private theorem Facts.branchMap (hF : Facts σ c c') :
    σ.branchMap.Perm (List.range c'.branches.length) := by
  have := hF.entries.map Prod.fst
  rwa [branchEntries, List.map_fst_zip (by simp [hF.branchMap_length]),
    List.map_fst_zip (by simp)] at this

private theorem Facts.nodeMap' (hF : Facts σ c c') :
    (σ.nodeMap.map (· - 1)).Perm (List.range c'.nodes) := by
  have := hF.nodeMap.map (· - 1)
  rwa [List.range'_eq_map_range, List.map_map, show ((· - 1) ∘ (1 + ·)) = id by
    funext x; simp, List.map_id] at this

private theorem Facts.nodeMap_length (hF : Facts σ c c') : σ.nodeMap.length = c.nodes := by
  rw [hF.nodeMap.length_eq, List.length_range', hF.nodes]

private theorem Facts.nodeMap_pos (hF : Facts σ c c') (k : ℕ) (hk : k < σ.nodeMap.length) :
    0 < σ.nodeMap[k] := by
  have := List.mem_range'.1 (hF.nodeMap.subset (List.getElem_mem hk))
  omega

/-- The node bijection of an accepted isomorphism: node `k + 1` of `c` is node
`nodeEquiv k + 1` of `c'`. -/
noncomputable def nodeEquiv (h : σ.check c c' = true) : Fin c.nodes ≃ Fin c'.nodes :=
  finEquiv (facts h).nodeMap' (by simp [(facts h).nodeMap_length])

/-- The input bijection of an accepted isomorphism. -/
noncomputable def inputEquiv (h : σ.check c c' = true) : Fin c.inputs ≃ Fin c'.inputs :=
  finEquiv (facts h).inputMap (by rw [(facts h).inputMap.length_eq, List.length_range,
    (facts h).inputs])

/-- The branch bijection of an accepted isomorphism, on positions. -/
noncomputable def branchEquiv (h : σ.check c c' = true) :
    Fin c.branches.length ≃ Fin c'.branches.length :=
  finEquiv (facts h).branchMap (facts h).branchMap_length

variable (h : σ.check c c' = true)
include h

/-- Node `k + 1` of `c` is sent to node `nodeEquiv k + 1 = nodeMap[k]` of `c'`. -/
theorem nodeEquiv_val (k : Fin c.nodes) : (σ.nodeEquiv h k : ℕ) + 1 = σ.nodeMap.getD k 0 := by
  have hF := facts h
  have hk : (k : ℕ) < σ.nodeMap.length := by rw [hF.nodeMap_length]; exact k.isLt
  simp only [nodeEquiv, coe_finEquiv, List.getElem_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk, Option.getD_some]
  have := hF.nodeMap_pos k hk
  omega

/-- Input port `k` of `c` is sent to input port `inputMap[k]` of `c'`. -/
theorem inputEquiv_val (q : Fin c.inputs) : (σ.inputEquiv h q : ℕ) = σ.inputMap.getD q 0 := by
  have hq : (q : ℕ) < σ.inputMap.length := by
    rw [(facts h).inputMap.length_eq, List.length_range, ← (facts h).inputs]; exact q.isLt
  simp [inputEquiv, coe_finEquiv, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hq]

/-- The branch at position `b` of `c` is sent to position `branchMap[b]` of `c'`. -/
theorem branchEquiv_val (b : Fin c.branches.length) :
    (σ.branchEquiv h b : ℕ) = σ.branchMap.getD b 0 := by
  have hb : (b : ℕ) < σ.branchMap.length := by rw [(facts h).branchMap_length]; exact b.isLt
  simp [branchEquiv, coe_finEquiv, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hb]

private theorem part_node (k : Fin c.nodes) :
    (σ.part c).node ((k : ℕ) + 1) = (σ.nodeEquiv h k : ℕ) + 1 := by
  rw [nodeEquiv_val h, Part.node]
  simp only [part, Nat.add_sub_cancel]
  split_ifs with hc
  · rfl
  · exact absurd ⟨by omega, by omega⟩ hc

private theorem part_input (q : Fin c.inputs) :
    (σ.part c).input (some q) = some (σ.inputEquiv h q : ℕ) := by
  have hq : (q : ℕ) < σ.inputMap.length := by
    rw [(facts h).inputMap.length_eq, List.length_range, ← (facts h).inputs]; exact q.isLt
  simp [Part.input, part, inputEquiv_val h, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hq]

/-- The branch of `c'` at the image of a branch of `c` is its renaming. -/
private theorem get_branchEquiv (b : Fin c.branches.length) :
    c'.branches.get (σ.branchEquiv h b) =
      (c.branches.get b).rename (σ.part c).node (σ.part c).input := by
  have hF := facts h
  have hb : (b : ℕ) < σ.branchMap.length := by rw [hF.branchMap_length]; exact b.isLt
  have hmem : (σ.branchMap[(b : ℕ)], (c.branches.get b).rename (σ.part c).node
      (σ.part c).input) ∈ σ.branchEntries c := by
    rw [branchEntries, List.mem_iff_getElem]
    exact ⟨b, by simp [hF.branchMap_length], by simp⟩
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.1 (hF.entries.subset hmem)
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at he
  have hv : (σ.branchEquiv h b : ℕ) = j := by
    rw [branchEquiv_val h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb,
      Option.getD_some, he.1]
  simp only [List.get_eq_getElem, hv, he.2]

/-! ### Semantics are invariant -/

/-- **Isomorphic netlists have corresponding trajectories.** For an accepted isomorphism `σ`
from `c` to `c'`, input signals `u'`, potentials `φ'` and branch currents `i'` form a Kirchhoff
trajectory of `c'` exactly when their pullbacks along the input, node and branch bijections form
one of `c`. -/
theorem isTrajectoryOn_iff {u' : ℝ → Fin c'.inputs → ℝ} {φ' : ℝ → Fin c'.nodes → ℝ}
    {i' : ℝ → Fin c'.branches.length → ℝ} {s : Set ℝ} :
    c'.IsTrajectoryOn u' φ' i' s ↔
      c.IsTrajectoryOn (fun t q => u' t (σ.inputEquiv h q)) (fun t k => φ' t (σ.nodeEquiv h k))
        (fun t b => i' t (σ.branchEquiv h b)) s := by
  have hpot : ∀ τ (k : Fin (σ.part c).netlist.nodes), φ' τ (σ.nodeEquiv h k) =
      potential (φ' τ) ((σ.part c).node ((k : ℕ) + 1)) := fun τ k => by
    rw [part_node h k]
    simp [potential]
  have hin : (σ.part c).inputSignal u' = fun t q => u' t (σ.inputEquiv h q) := by
    funext t q
    simp [Part.inputSignal, part_input h q, inputValue]
  have hlaw : ∀ t b, (c'.branches.get (σ.branchEquiv h b)).elem.Law
      (fun τ => potential (φ' τ) (c'.branches.get (σ.branchEquiv h b)).pos -
        potential (φ' τ) (c'.branches.get (σ.branchEquiv h b)).neg)
      (fun τ => i' τ (σ.branchEquiv h b)) φ' u' s t ↔
      (c.branches.get b).elem.Law
        (fun τ => potential (φ' τ ∘ σ.nodeEquiv h) (c.branches.get b).pos -
          potential (φ' τ ∘ σ.nodeEquiv h) (c.branches.get b).neg)
        (fun τ => i' τ (σ.branchEquiv h b)) (fun τ => φ' τ ∘ σ.nodeEquiv h)
        (fun t q => u' t (σ.inputEquiv h q)) s t := by
    intro t b
    rw [get_branchEquiv h b, ← hin]
    exact (σ.part c).law_rename_iff (Φ := φ') (φ := fun τ => φ' τ ∘ σ.nodeEquiv h) hpot u' _ _ s t
  have hkcl : ∀ t (k : Fin c.nodes),
      ∑ b', ((c'.branches.get b').incidence ((σ.nodeEquiv h k : ℕ) + 1) : ℝ) * i' t b' =
        ∑ b, ((c.branches.get b).incidence ((k : ℕ) + 1) : ℝ) * i' t (σ.branchEquiv h b) := by
    intro t k
    rw [← (σ.branchEquiv h).sum_comp]
    simp only [get_branchEquiv h]
    rw [← part_node h k]
    refine ((σ.part c).sum_incidence_rename (fun b => i' t (σ.branchEquiv h b))
      (g := (σ.part c).node ((k : ℕ) + 1)) (by rw [part_node h k]; omega)).trans ?_
    refine (Finset.sum_eq_single_of_mem (s := Finset.univ.filter
      fun j : Fin (σ.part c).netlist.nodes =>
        (σ.part c).node ((j : ℕ) + 1) = (σ.part c).node ((k : ℕ) + 1))
      (f := fun j : Fin (σ.part c).netlist.nodes =>
      (σ.part c).netlist.terminalCurrent (fun b => i' t (σ.branchEquiv h b)) ((j : ℕ) + 1)) k
      (Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩) fun j hj hjk => ?_).trans rfl
    have hj' : (σ.part c).node ((j : ℕ) + 1) = (σ.part c).node ((k : ℕ) + 1) :=
      (Finset.mem_filter.1 hj).2
    have e1 : (σ.part c).node ((j : ℕ) + 1) = (σ.nodeEquiv h j : ℕ) + 1 := part_node h j
    rw [e1, part_node h k] at hj'
    exact absurd ((σ.nodeEquiv h).injective (Fin.ext (by omega))) hjk
  constructor
  · intro hc
    refine ⟨fun t ht k => ?_, fun t ht b => (hlaw t b).1 (hc.law t ht _)⟩
    rw [← hkcl]
    exact hc.kcl t ht (σ.nodeEquiv h k)
  · intro hc
    refine ⟨fun t ht k' => ?_, fun t ht b' => ?_⟩
    · obtain ⟨k, rfl⟩ := (σ.nodeEquiv h).surjective k'
      rw [hkcl]
      exact hc.kcl t ht k
    · obtain ⟨b, rfl⟩ := (σ.branchEquiv h).surjective b'
      exact (hlaw t b).2 (hc.law t ht b)

/-- **A renamed probe reads the same value.** The renaming of a probe of `c` reads on
potentials `φ'` and branch currents `i'` of `c'` what the probe reads on their pullbacks. -/
theorem eval_renameProbe (pr : Probe) (φ' : Fin c'.nodes → ℝ) (i' : Fin c'.branches.length → ℝ) :
    (σ.renameProbe c pr).eval φ' i' =
      pr.eval (fun k => φ' (σ.nodeEquiv h k)) (fun b => i' (σ.branchEquiv h b)) := by
  cases pr with
  | voltage p q =>
    have hpot := (σ.part c).potential_eq (Φ := φ') (φ := fun k => φ' (σ.nodeEquiv h k))
      (fun k => by rw [part_node h k]; simp [potential])
    simp only [renameProbe, Probe.eval]
    rw [← hpot, ← hpot]
    rfl
  | current b =>
    have hlen := (facts h).branchMap_length
    simp only [renameProbe, Probe.eval]
    by_cases hb : b < c.branches.length
    · have hb' : σ.branchMap.getD b b = (σ.branchEquiv h ⟨b, hb⟩ : ℕ) := by
        rw [branchEquiv_val h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hlen ▸ hb)]
        rfl
      rw [hb']
      simp only [hb, (σ.branchEquiv h ⟨b, hb⟩).isLt, ↓reduceDIte, Fin.eta]
    · have hb' : σ.branchMap.getD b b = b := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      have hb₂ : ¬ b < c'.branches.length := by rw [← (facts h).branches_length]; exact hb
      rw [hb']
      simp only [hb, hb₂, ↓reduceDIte]

/-- The permutation of the unknowns of the modified nodal equations, potentials then branch
currents, of an accepted isomorphism. -/
noncomputable def mnaEquiv : Fin c.size ≃ Fin c'.size :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (σ.nodeEquiv h) (σ.branchEquiv h)).trans finSumFinEquiv)

private theorem mnaEquiv_castAdd (k : Fin c.nodes) :
    σ.mnaEquiv h (Fin.castAdd _ k) = Fin.castAdd _ (σ.nodeEquiv h k) := by
  simp [mnaEquiv]

private theorem mnaEquiv_natAdd (b : Fin c.branches.length) :
    σ.mnaEquiv h (Fin.natAdd _ b) = Fin.natAdd _ (σ.branchEquiv h b) := by
  simp [mnaEquiv]

private theorem mnaEquiv_symm_castAdd (k : Fin c'.nodes) :
    (σ.mnaEquiv h).symm (Fin.castAdd _ k) = Fin.castAdd _ ((σ.nodeEquiv h).symm k) := by
  rw [Equiv.symm_apply_eq, mnaEquiv_castAdd, Equiv.apply_symm_apply]

private theorem mnaEquiv_symm_natAdd (b : Fin c'.branches.length) :
    (σ.mnaEquiv h).symm (Fin.natAdd _ b) = Fin.natAdd _ ((σ.branchEquiv h).symm b) := by
  rw [Equiv.symm_apply_eq, mnaEquiv_natAdd, Equiv.apply_symm_apply]

/-- On the vector of unknowns, the pullback of potentials and branch currents is the
permutation `mnaEquiv`. -/
theorem append_comp_mnaEquiv (φ' : Fin c'.nodes → ℝ) (i' : Fin c'.branches.length → ℝ) :
    Fin.append φ' i' ∘ σ.mnaEquiv h =
      Fin.append (fun k => φ' (σ.nodeEquiv h k)) (fun b => i' (σ.branchEquiv h b)) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun b => ?_) j <;>
    simp [mnaEquiv_castAdd, mnaEquiv_natAdd]

/-- Trajectories of `c` pushed forward along the bijections are trajectories of `c'`. -/
private theorem isTrajectoryOn_symm_iff {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} {s : Set ℝ} :
    c'.IsTrajectoryOn (fun t q => u t ((σ.inputEquiv h).symm q))
        (fun t k => φ t ((σ.nodeEquiv h).symm k)) (fun t b => i t ((σ.branchEquiv h).symm b)) s ↔
      c.IsTrajectoryOn u φ i s := by
  rw [isTrajectoryOn_iff h]
  simp only [Equiv.symm_apply_apply]

omit h in
/-- Subtracting a vector read through `e⁻¹` and then reindexing by `e` preserves the Euclidean
norm (`LinearIsometryEquiv.piLpCongrLeft`). -/
private theorem norm_sub_comp_symm {m n : ℕ} (e : Fin m ≃ Fin n) (z : Fin n → ℝ)
    (w : Fin m → ℝ) : ‖WithLp.toLp 2 (z - w ∘ e.symm)‖ = ‖WithLp.toLp 2 (z ∘ e - w)‖ := by
  rw [← (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e).norm_map (WithLp.toLp 2 (z ∘ e - w))]
  congr 1
  ext j
  simp [Equiv.piCongrLeft']

/-! ### Certificate transport -/

/-- **A DC contradiction transported.** If `w` is an accepted DC contradiction for the input
`u₀` of a well-formed netlist `c` (`Netlist.checkDCContradiction`), then the isomorphic netlist
`c'` has no constant trajectory with the input `u₀` renamed to its input ports, on any nonempty
time set with unique derivatives. -/
theorem not_isTrajectoryOn_const_of_checkDCContradiction (hc : c.check = true)
    {u₀ w : List ℚ} (hw : c.checkDCContradiction u₀ w = true) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hne : s.Nonempty) (φ₀' : Fin c'.nodes → ℝ)
    (i₀' : Fin c'.branches.length → ℝ) :
    ¬ c'.IsTrajectoryOn (fun _ q => realOfList c.inputs u₀ ((σ.inputEquiv h).symm q))
      (fun _ => φ₀') (fun _ => i₀') s := by
  rw [isTrajectoryOn_iff h]
  simpa only [Equiv.symm_apply_apply] using
    Netlist.not_isTrajectoryOn_const_of_checkDCContradiction hc hw hs hne
      (fun k => φ₀' (σ.nodeEquiv h k)) (fun b => i₀' (σ.branchEquiv h b))

/-- **A DC ambiguity transported.** If `a` is an accepted DC ambiguity certificate for the input
`u₀` and the probe `p` of a well-formed netlist `c` (`Netlist.checkDCAmbiguity`), then every
real number is the reading of the renamed probe at some constant trajectory of the isomorphic
netlist `c'` with the input `u₀` renamed to its input ports. -/
theorem exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity (hc : c.check = true)
    {u₀ : List ℚ} {p : Probe} {a : DCAmbiguityCert} (ha : c.checkDCAmbiguity u₀ p a = true)
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (y : ℝ) :
    ∃ φ₀' i₀', c'.IsTrajectoryOn (fun _ q => realOfList c.inputs u₀ ((σ.inputEquiv h).symm q))
      (fun _ => φ₀') (fun _ => i₀') s ∧ (σ.renameProbe c p).eval φ₀' i₀' = y := by
  obtain ⟨φ₀, i₀, hφ, hy⟩ :=
    Netlist.exists_isTrajectoryOn_const_eval_eq_of_checkDCAmbiguity hc ha hs y
  refine ⟨fun k => φ₀ ((σ.nodeEquiv h).symm k), fun b => i₀ ((σ.branchEquiv h).symm b), ?_, ?_⟩
  · rw [isTrajectoryOn_iff h]
    simpa only [Equiv.symm_apply_apply] using hφ
  · rw [eval_renameProbe h]
    simpa only [Equiv.symm_apply_apply] using hy

end NetlistIso

namespace NetlistIso

open Cslib.Electrical.Text

variable {σ : NetlistIso}

/-- **Transport of a stability and response guarantee.** Let `cert.Guarantee P` hold for a
parsed netlist `P` (for instance by `Cslib.Electrical.Text.NetlistCert.guarantee_of_check`),
and let `σ` be an accepted isomorphism from `P.netlist` to `c'`. Write `e = σ.mnaEquiv h` for
the permutation of the unknowns and `z₀' = z₀ ∘ e⁻¹` for the operating point in the names of
`c'`. Then, for `c'`,

1. `z₀'` is a constant trajectory with zero input;
2. every differential state `x₀` (read, through `e`, by the first rows of `cert.dec.Uᵢ`)
   starts a trajectory on `[0, ∞)`;
3. every trajectory with zero input converges to `z₀'` exponentially, with the constants of
   `P`, in the Euclidean norm of all node potentials and branch currents;
4. every trajectory driven by an input `u'` continuous on `[0, ∞)` whose differential state
   starts at that of `z₀'` has, at the renamed probes of `P`, the readings
   `y t - y₀ = D (u' t ∘ inputEquiv) + ∫₀ᵗ h (t - s) (u' s ∘ inputEquiv) ds`, where `y₀` are the
   readings of `P`'s probes at its operating point and `h`, `D` are the response kernel and the
   feedthrough of the **same** checked realization of `P`: the transfer function from each
   input port of `c'` to each renamed probe is that of `P` from the corresponding port.

No checker runs on `c'`. -/
theorem guarantee {cert : NetlistCert} {P : ParsedNetlist} {c' : Netlist}
    (hg : cert.Guarantee P) (h : σ.check P.netlist c' = true) :
    c'.IsTrajectoryOn 0
        (fun _ k => realOfList P.netlist.size cert.z₀ ((σ.mnaEquiv h).symm (Fin.castAdd _ k)))
        (fun _ b => realOfList P.netlist.size cert.z₀ ((σ.mnaEquiv h).symm (Fin.natAdd _ b)))
        (Ici 0) ∧
      (∀ x₀ : Fin cert.dec.k → ℝ, ∃ φ' i', c'.IsTrajectoryOn 0 φ' i' (Ici 0) ∧
        realOfSparse cert.dec.k P.netlist.size cert.dec.Uᵢ *ᵥ
          (Fin.append (φ' 0) (i' 0) ∘ σ.mnaEquiv h) = x₀) ∧
      (∃ M α : ℝ, 0 < α ∧ ∀ φ' i', c'.IsTrajectoryOn 0 φ' i' (Ici 0) → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (Fin.append (φ' t) (i' t) -
            realOfList P.netlist.size cert.z₀ ∘ (σ.mnaEquiv h).symm)‖ ≤
          M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (Fin.append (φ' 0) (i' 0) -
            realOfList P.netlist.size cert.z₀ ∘ (σ.mnaEquiv h).symm)‖) ∧
      ∀ (u' : ℝ → Fin c'.inputs → ℝ), ContinuousOn u' (Ici 0) →
        ∀ φ' i', c'.IsTrajectoryOn u' φ' i' (Ici 0) →
        realOfSparse cert.dec.k P.netlist.size cert.dec.Uᵢ *ᵥ
            (Fin.append (φ' 0) (i' 0) ∘ σ.mnaEquiv h - realOfList P.netlist.size cert.z₀) = 0 →
        ∀ t ≥ 0, (fun o => (σ.renameProbe P.netlist (P.probes.get o)).eval (φ' t) (i' t)) -
            (fun o => (P.probes.get o).eval
              (fun j => realOfList P.netlist.size cert.z₀ (Fin.castAdd _ j))
              (fun b => realOfList P.netlist.size cert.z₀ (Fin.natAdd _ b))) =
          (P.netlist.sparseRealization cert.dec cert.real P.probes).D *ᵥ
              (fun q => u' t (σ.inputEquiv h q)) +
            ∫ τ in 0..t, (P.netlist.sparseRealization cert.dec cert.real P.probes).responseKernel
              (t - τ) *ᵥ (fun q => u' τ (σ.inputEquiv h q)) := by
  obtain ⟨g₁, g₂, ⟨M, α, hα, hM⟩, g₄⟩ := hg
  have h0 : (0 : ℝ → Fin c'.inputs → ℝ) =
      fun t q => (0 : ℝ → Fin P.netlist.inputs → ℝ) t ((σ.inputEquiv h).symm q) := rfl
  refine ⟨?_, fun x₀ => ?_, ⟨M, α, hα, fun φ' i' hφ' t ht => ?_⟩,
    fun u' hu φ' i' hφ' hx t ht => ?_⟩
  · simp only [mnaEquiv_symm_castAdd h, mnaEquiv_symm_natAdd h]
    rw [h0]
    exact (isTrajectoryOn_symm_iff h).2 g₁
  · obtain ⟨φ, i, hφ, hx⟩ := g₂ x₀
    refine ⟨fun t k => φ t ((σ.nodeEquiv h).symm k), fun t b => i t ((σ.branchEquiv h).symm b),
      by rw [h0]; exact (isTrajectoryOn_symm_iff h).2 hφ, ?_⟩
    rw [append_comp_mnaEquiv h]
    simpa only [Equiv.symm_apply_apply] using hx
  · rw [norm_sub_comp_symm, norm_sub_comp_symm, append_comp_mnaEquiv h, append_comp_mnaEquiv h]
    exact hM _ _ ((isTrajectoryOn_iff h).1 hφ') t ht
  · have hu' : ContinuousOn (fun t q => u' t (σ.inputEquiv h q)) (Ici 0) :=
      continuousOn_pi.2 fun q => continuousOn_pi.1 hu (σ.inputEquiv h q)
    rw [append_comp_mnaEquiv h] at hx
    simp only [eval_renameProbe h]
    exact g₄ _ hu' _ _ ((isTrajectoryOn_iff h).1 hφ') hx t ht

end NetlistIso

end Cslib.Electrical
