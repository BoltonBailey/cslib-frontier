/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.SeriesParallel
import CslibFrontier.Computability.Circuit.CriticalPath
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Separator
import Mathlib.Tactic.Ring

/-!
# Circuit gate-dependency graphs, bounded-treewidth linear-size classes, and circuit separators

Defines:
* `Cslib.Circuits.gateGraph`: undirected gate-dependency graph of a circuit `C : Circuit σ n m` on
  its `C.size` gates (`Fin C.size`), excluding input nodes.
* `Cslib.Circuits.HasTreewidthLe`: canonical `SimpleGraph.treewidth` bound on `gateGraph C`.
* `Cslib.Circuits.LinearSize`, `Cslib.Circuits.BoundedTreewidthLinearSize`, and
  `Cslib.Circuits.DuffinSeriesParallelLinearSize`: linear-size circuit classes (the last using
  Duffin two-terminal series-parallel gate graphs `Cslib.ForMathlib.SimpleGraph.IsSeriesParallel`,
  `treewidth ≤ 2`,
  distinct from Valiant's level-labeled series-parallel VSP class in
  `CslibFrontier.Computability.Circuit.ValiantSeriesParallel`).
* `Cslib.Circuits.linearSize_deMorgan_subset_fullBinary`: embedding of De Morgan linear-size
  circuits into the full binary basis `fullSignature 2 Bool` via
  `fullInterpretation_simulatesWithCost`.
* `Cslib.Circuits.backwardCone`, `Cslib.Circuits.residualWireDep`,
  `Cslib.Circuits.gateCheckWireDep`, and `Cslib.Circuits.exists_circuit_treewidth_separator`:
  lifting `Cslib.ForMathlib.SimpleGraph.exists_treewidth_separator_cut` to fan-in-`≤ 2` circuits.

**Model note:** `gateGraph` contains gates only (inputs excluded). Excluding inputs can only reduce
undirected `SimpleGraph.treewidth` and preserves `Cslib.ForMathlib.SimpleGraph.IsSeriesParallel`,
so lower bounds
against `gateGraph`-based classes are at least as strong as lower bounds against the full
input+gate undirected graph. Moreover, `DuffinSeriesParallelLinearSize` uses Duffin-TTSP graphs
(`treewidth ≤ 2`), which is incomparable with Valiant's level-labeled series-parallel (VSP)
circuit class (`Cslib.Circuits.ValiantSPLinearSize`).

## Main definitions

* `Cslib.Circuits.gateGraph`, `Cslib.Circuits.HasTreewidthLe`
* `Cslib.Circuits.LinearSize`, `Cslib.Circuits.BoundedTreewidthLinearSize`,
  `Cslib.Circuits.DuffinSeriesParallelLinearSize`
* `Cslib.Circuits.backwardCone`, `Cslib.Circuits.residualWireDep`, `Cslib.Circuits.gateCheckWireDep`

## Main results

* `Cslib.Circuits.mem_linearSize_deMorgan_iff`
* `Cslib.Circuits.duffinSeriesParallelLinearSize_subset_boundedTreewidthLinearSize`
* `Cslib.Circuits.linearSize_deMorgan_subset_fullBinary`
* `Cslib.Circuits.exists_circuit_treewidth_separator`
-/

public section

namespace Cslib.Circuits

open SimpleGraph
open Cslib.ForMathlib.SimpleGraph (IsSeriesParallel SeriesParallelSpec
  exists_treewidth_separator_cut)

/-! ### Circuit gate graph, treewidth, and linear-size circuit classes -/

/-- Undirected gate-dependency graph of a circuit `C : Circuit σ n m` on its `C.size` gates
(`Fin C.size`): two gates `u` and `v` are adjacent iff one supplies an input wire to the other.

**Model note:** `gateGraph` is built on gates only (inputs excluded), which can only reduce
undirected `SimpleGraph.treewidth` and preserves Duffin-TTSP subgraph membership. -/
@[expose] def gateGraph {σ : Signature} {n m : ℕ} (C : Circuit σ n m) :
    SimpleGraph (Fin C.size) where
  Adj u v :=
    (∃ a : Fin (σ.Arity (C.program.lines v).op), (C.program.lines v).wires a = .gate u) ∨
    (∃ a : Fin (σ.Arity (C.program.lines u).op), (C.program.lines u).wires a = .gate v)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Nat.lt_irrefl u.val (C.program.lt_of_lines_wires_eq_gate u a u ha)
    · exact Nat.lt_irrefl u.val (C.program.lt_of_lines_wires_eq_gate u a u ha)⟩

/-- A circuit `C` has treewidth at most `tw` when its gate-dependency graph `gateGraph C` (gates
only, inputs excluded) has canonical `SimpleGraph.treewidth` at most `tw`. -/
@[expose] def HasTreewidthLe {σ : Signature} {n m : ℕ} (C : Circuit σ n m) (tw : ℕ) : Prop :=
  (gateGraph C).treewidth ≤ tw

/-- Languages decidable by linear-size circuits over `(σ, I)`: there exists a constant `c` such
that every slice `L.slice n` is computed by a circuit of size at most `c * (n + 1)`. -/
@[expose] def LinearSize {σ : Signature} (I : Interpretation σ Bool) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ n, ∃ C : Circuit σ n 1,
    C.Computes I (single (L.slice n)) ∧ C.size ≤ c * (n + 1)}

/-- Languages decidable by linear-size `σ`-circuits whose gate-dependency graph `gateGraph C`
(gates only, inputs excluded) has canonical `SimpleGraph.treewidth` at most `tw`. -/
@[expose] def BoundedTreewidthLinearSize {σ : Signature} (I : Interpretation σ Bool)
    (tw : ℕ) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ n, ∃ C : Circuit σ n 1,
    C.Computes I (single (L.slice n)) ∧ C.size ≤ c * (n + 1) ∧ HasTreewidthLe C tw}

/-- Languages decidable by linear-size `σ`-circuits whose gate-dependency graph `gateGraph C`
(gates only, inputs excluded) is a Duffin two-terminal series-parallel (TTSP) subgraph
(`Cslib.ForMathlib.SimpleGraph.IsSeriesParallel`, `treewidth ≤ 2`; distinct from Valiant's
level-labeled VSP
circuit class `ValiantSPLinearSize`). -/
@[expose] def DuffinSeriesParallelLinearSize {σ : Signature} (I : Interpretation σ Bool) :
    Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ n, ∃ C : Circuit σ n 1,
    C.Computes I (single (L.slice n)) ∧ C.size ≤ c * (n + 1) ∧ IsSeriesParallel (gateGraph C)}

/-- `LinearSize Boolean.interpretation` is the union of canonical `Cslib.Circuits.Boolean.SIZE`
over linear bounds `fun n => c * (n + 1)`. -/
theorem mem_linearSize_deMorgan_iff {L : Language Bool} :
    L ∈ LinearSize Boolean.interpretation ↔
      ∃ c : ℕ, L ∈ Boolean.SIZE (fun n => c * (n + 1)) := by
  refine exists_congr fun c => forall_congr' fun n => ?_
  exact complexity_le_iff.symm

/-- **Duffin-TTSP linear-size circuits embed into `BoundedTreewidthLinearSize I 2`.** -/
theorem duffinSeriesParallelLinearSize_subset_boundedTreewidthLinearSize {σ : Signature}
    (I : Interpretation σ Bool) :
    DuffinSeriesParallelLinearSize I ⊆ BoundedTreewidthLinearSize I 2 := by
  rintro L ⟨c, hL⟩
  refine ⟨c, fun n => ?_⟩
  obtain ⟨C, hcomp, hsz, hsp⟩ := hL n
  exact ⟨C, hcomp, hsz, hsp.treewidth_le_two⟩

/-- Every De Morgan linear-size language is in `LinearSize (fullInterpretation (k := 2))`. -/
theorem linearSize_deMorgan_subset_fullBinary :
    LinearSize Boolean.interpretation ⊆ LinearSize (fullInterpretation (k := 2)) := by
  have hsim : (fullInterpretation (k := 2)).SimulatesWithCost Boolean.interpretation (fun _ => 1) :=
    fullInterpretation_simulatesWithCost Boolean.interpretation fun op => by
      cases op <;> simp
  rintro L ⟨c, hL⟩
  refine ⟨c, fun n => ?_⟩
  obtain ⟨C, hcomp, hsz⟩ := hL n
  obtain ⟨D, heval, hDsz⟩ := C.exists_simulation_le hsim
  exact ⟨D, fun x => (congrFun heval x).trans (hcomp x), hDsz.trans (by simpa using hsz)⟩

/-! ### Backward cones and cut-bounded boundary wire dependencies -/

section CircuitSeparator

variable {σ : Signature} {n : ℕ}

/-- Backward gate cone of a wire `w` in `C` avoiding cut gates `Cut`: all non-cut gates reachable
backwards from `w` without passing through `Cut`. -/
def backwardCone (C : Circuit σ n 1) (Cut : Finset (Fin C.size)) :
    Wire n C.size → Finset (Fin C.size)
  | .input _ => ∅
  | .gate j =>
    if j ∈ Cut then ∅
    else insert j (Finset.univ.biUnion fun a => backwardCone C Cut ((C.program.lines j).wires a))
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq j rfl a

/-- Boundary wires (input wires `.inl i` and cut gates `.inr c`) supplying the value of wire `w`
in `C` when evaluation stops at cut gates `Cut`. -/
def residualWireDep (C : Circuit σ n 1) (Cut : Finset (Fin C.size)) :
    Wire n C.size → Finset (Fin n ⊕ Fin C.size)
  | .input i => {.inl i}
  | .gate j =>
    if j ∈ Cut then {.inr j}
    else Finset.univ.biUnion fun a => residualWireDep C Cut ((C.program.lines j).wires a)
termination_by w => w.rank
decreasing_by exact C.program.rank_lt_of_lines_eq j rfl a

/-- Boundary wires (inputs and cut gates) supplying the immediate input wires of gate `j` in `C`
without short-circuiting at `j` itself. -/
@[expose] def gateCheckWireDep (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    (j : Fin C.size) : Finset (Fin n ⊕ Fin C.size) :=
  Finset.univ.biUnion fun a => residualWireDep C Cut ((C.program.lines j).wires a)

/-- Unfolding equation for `backwardCone` on an input wire. -/
theorem backwardCone_input (C : Circuit σ n 1) (Cut : Finset (Fin C.size)) (i : Fin n) :
    backwardCone C Cut (.input i) = ∅ := by
  rw [backwardCone]

/-- Unfolding equation for `backwardCone` on a non-cut gate wire. -/
theorem backwardCone_gate_of_notMem (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    {j : Fin C.size} (hj : j ∉ Cut) :
    backwardCone C Cut (.gate j) =
      insert j (Finset.univ.biUnion fun a => backwardCone C Cut ((C.program.lines j).wires a)) := by
  rw [backwardCone]
  exact ite_eq_right hj

/-- Unfolding equation for `backwardCone` on a cut gate wire. -/
theorem backwardCone_gate_of_mem (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    {j : Fin C.size} (hj : j ∈ Cut) : backwardCone C Cut (.gate j) = ∅ := by
  rw [backwardCone]
  exact ite_eq_left hj

/-- Unfolding equation for `residualWireDep` on an input wire. -/
theorem residualWireDep_input (C : Circuit σ n 1) (Cut : Finset (Fin C.size)) (i : Fin n) :
    residualWireDep C Cut (.input i) = {.inl i} := by
  rw [residualWireDep]

/-- Unfolding equation for `residualWireDep` on a non-cut gate wire. -/
theorem residualWireDep_gate_of_notMem (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    {j : Fin C.size} (hj : j ∉ Cut) :
    residualWireDep C Cut (.gate j) =
      Finset.univ.biUnion fun a => residualWireDep C Cut ((C.program.lines j).wires a) := by
  rw [residualWireDep]
  exact ite_eq_right hj

/-- Unfolding equation for `residualWireDep` on a cut gate wire. -/
theorem residualWireDep_gate_of_mem (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    {j : Fin C.size} (hj : j ∈ Cut) : residualWireDep C Cut (.gate j) = {.inr j} := by
  rw [residualWireDep]
  exact ite_eq_left hj

private theorem mem_backwardCone_imp_walk (C : Circuit σ n 1) (Cut : Finset (Fin C.size))
    (v : Fin C.size) (hv : v ∉ Cut) :
    ∀ u ∈ backwardCone C Cut (.gate v),
      ∃ p : (gateGraph C).Walk v u, ∀ w ∈ p.support, w ∉ Cut := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro u hu
    rw [backwardCone_gate_of_notMem C Cut hv, Finset.mem_insert] at hu
    rcases hu with rfl | hu
    · exact ⟨.nil, fun w hw => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; rwa [hw]⟩
    · obtain ⟨a, -, hu_a⟩ := Finset.mem_biUnion.mp hu
      cases hwa : (C.program.lines v).wires a with
      | input _ => rw [hwa, backwardCone_input] at hu_a; exact (Finset.notMem_empty _ hu_a).elim
      | gate j' =>
        rw [hwa] at hu_a
        by_cases hj' : j' ∈ Cut
        · rw [backwardCone_gate_of_mem C Cut hj'] at hu_a; exact (Finset.notMem_empty _ hu_a).elim
        · obtain ⟨p, hp⟩ := ih j' (C.program.lt_of_lines_wires_eq_gate v a j' hwa) hj' u hu_a
          refine ⟨.cons (Or.inr ⟨a, hwa⟩) p, fun w hw => ?_⟩
          rcases List.mem_cons.mp (SimpleGraph.Walk.support_cons _ _ ▸ hw) with rfl | hw'
          · exact hv
          · exact hp w hw'

private theorem card_residualWireDep_gate_le (C : Circuit σ n 1) (hfan : C.FanInAtMost 2)
    (Cut : Finset (Fin C.size)) {j : Fin C.size} (hj : j ∉ Cut) :
    (residualWireDep C Cut (.gate j)).card ≤ 2 * (backwardCone C Cut (.gate j)).card := by
  let inWires (u : Fin C.size) : Finset (Fin n ⊕ Fin C.size) :=
    Finset.univ.image fun a : Fin (σ.Arity (C.program.lines u).op) =>
      match (C.program.lines u).wires a with
      | .input i => Sum.inl i
      | .gate g => Sum.inr g
  have hsub : ∀ {k : Fin C.size}, k ∉ Cut →
      residualWireDep C Cut (.gate k) ⊆ (backwardCone C Cut (.gate k)).biUnion inWires := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro hk x hx
      obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.mp (residualWireDep_gate_of_notMem C Cut hk ▸ hx)
      cases hwa : (C.program.lines k).wires a with
      | input i =>
        rw [hwa, residualWireDep_input, Finset.mem_singleton] at hxa; subst hxa
        exact Finset.mem_biUnion.mpr ⟨k, backwardCone_gate_of_notMem C Cut hk ▸
          Finset.mem_insert_self k _, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [hwa]⟩⟩
      | gate j' =>
        rw [hwa] at hxa
        by_cases hj' : j' ∈ Cut
        · rw [residualWireDep_gate_of_mem C Cut hj', Finset.mem_singleton] at hxa; subst hxa
          exact Finset.mem_biUnion.mpr ⟨k, backwardCone_gate_of_notMem C Cut hk ▸
            Finset.mem_insert_self k _, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [hwa]⟩⟩
        · obtain ⟨u, hu_c, hu_i⟩ := Finset.mem_biUnion.mp
            (ih j' (C.program.lt_of_lines_wires_eq_gate k a j' hwa) hj' hxa)
          exact Finset.mem_biUnion.mpr ⟨u, backwardCone_gate_of_notMem C Cut hk ▸
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hwa ▸ hu_c⟩),
            hu_i⟩
  calc (residualWireDep C Cut (.gate j)).card
      ≤ ((backwardCone C Cut (.gate j)).biUnion inWires).card := Finset.card_le_card (hsub hj)
    _ ≤ ∑ u ∈ backwardCone C Cut (.gate j), (inWires u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ backwardCone C Cut (.gate j), 2 := Finset.sum_le_sum fun u _ =>
        Finset.card_image_le.trans (by
          simpa only [Finset.card_univ, Fintype.card_fin] using Program.fanInAtMost_iff.mp hfan u)
    _ = 2 * (backwardCone C Cut (.gate j)).card := by simp [mul_comm]

/-- **Bounded-treewidth circuit separator lemma** (proved directly from
`Cslib.ForMathlib.SimpleGraph.exists_treewidth_separator_cut`): every fan-in-`≤ 2` circuit `C` of
canonical gate-graph treewidth at most `tw` and threshold `L` admits a gate cut `Cut` of size at
most `(C.size / (L + 1)) * (tw + 1)` such that:
1. every non-cut gate `v` has backward cone of size at most `2 * L`,
2. every wire `w` has at most `4 * L + 1` cut-bounded boundary dependencies,
3. every gate `j` has at most `8 * L + 2` cut-bounded check dependencies. -/
theorem exists_circuit_treewidth_separator (C : Circuit σ n 1) (hfan : C.FanInAtMost 2)
    {tw : ℕ} (htw : HasTreewidthLe C tw) (L : ℕ) :
    ∃ Cut : Finset (Fin C.size),
      Cut.card ≤ (C.size / (L + 1)) * (tw + 1) ∧
      (∀ v : Fin C.size, v ∉ Cut → (backwardCone C Cut (.gate v)).card ≤ 2 * L) ∧
      (∀ w : Wire n C.size, (residualWireDep C Cut w).card ≤ 4 * L + 1) ∧
      (∀ j : Fin C.size, (gateCheckWireDep C Cut j).card ≤ 8 * L + 2) := by
  classical
  obtain ⟨Cut, hCut_card, hcomp⟩ := exists_treewidth_separator_cut (gateGraph C) htw L
  have hcone : ∀ v : Fin C.size, v ∉ Cut → (backwardCone C Cut (.gate v)).card ≤ 2 * L :=
    fun v hv => (Finset.card_le_card fun u hu => Finset.mem_filter.mpr
      ⟨Finset.mem_univ u, mem_backwardCone_imp_walk C Cut v hv u hu⟩).trans (hcomp v hv)
  have hres : ∀ w : Wire n C.size, (residualWireDep C Cut w).card ≤ 4 * L + 1 := by
    rintro (i | j)
    · rw [residualWireDep_input, Finset.card_singleton]; omega
    · by_cases hj : j ∈ Cut
      · rw [residualWireDep_gate_of_mem C Cut hj, Finset.card_singleton]; omega
      · have h1 := card_residualWireDep_gate_le C hfan Cut hj
        have h2 := hcone j hj
        omega
  refine ⟨Cut, by simpa only [Fintype.card_fin] using hCut_card, hcone, hres, fun j => ?_⟩
  calc (gateCheckWireDep C Cut j).card
      ≤ ∑ a : Fin (σ.Arity (C.program.lines j).op),
          (residualWireDep C Cut ((C.program.lines j).wires a)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin (σ.Arity (C.program.lines j).op), (4 * L + 1) :=
        Finset.sum_le_sum fun _ _ => hres _
    _ = σ.Arity (C.program.lines j).op * (4 * L + 1) := by simp
    _ ≤ 2 * (4 * L + 1) := Nat.mul_le_mul_right _ (Program.fanInAtMost_iff.mp hfan j)
    _ = 8 * L + 2 := by ring

end CircuitSeparator

/-! ### Non-vacuity and boundary witnesses -/

/-- Non-vacuity witness: a 2-gate circuit in `fullSignature 2 Bool` with an edge `0 ~ 1` in
`gateGraph` whose gate graph is Duffin-TTSP (`IsSeriesParallel`) and has `HasTreewidthLe _ 2`. -/
private example :
    ∃ C : Circuit (fullSignature 2 Bool) 1 1,
      ∃ hsz : C.size = 2,
        (gateGraph C).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        IsSeriesParallel (gateGraph C) ∧
        HasTreewidthLe C 2 := by
  let g0 : Line (fullSignature 2 Bool) 1 0 := ⟨.fn fun t => t 0, fun _ => .input 0⟩
  let g1 : Line (fullSignature 2 Bool) 1 1 := ⟨.fn fun t => !t 0, fun _ => .gate 0⟩
  let C : Circuit (fullSignature 2 Bool) 1 1 := ⟨.gate (.gate .empty g0) g1, fun _ => .gate 1⟩
  have hsp : IsSeriesParallel (gateGraph C) := by
    refine ⟨.edge, ⟨fun v => ⟨v.val, v.isLt⟩, ?_⟩, fun _ _ h => Fin.ext (congrArg Fin.val h)⟩
    intro u v huv
    rw [SeriesParallelSpec.toSimpleGraph_edge_adj]
    have hne : u ≠ v := (gateGraph C).ne_of_adj huv
    fin_cases u <;> fin_cases v
    · exact (hne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (hne rfl).elim
  have hadj : (gateGraph C).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    have h1 : C.program.lines (Fin.last 1) = g1.mapWires Wire.Renaming.castSucc.apply :=
      Program.lines_gate_last _ _
    refine Or.inl ?_
    change ∃ a, (C.program.lines (Fin.last 1)).wires a = .gate 0
    rw [h1]
    exact ⟨⟨0, by decide⟩, rfl⟩
  refine ⟨C, rfl, hadj, hsp, hsp.treewidth_le_two⟩

/-- External-module witness exercising `.series` and `.parallel` adjacency on `SeriesParallelSpec`:
a 3-gate triangle circuit embeds into `.parallel (.series .edge .edge) .edge`. -/
private example :
    ∃ C : Circuit (fullSignature 2 Bool) 1 1,
      C.size = 3 ∧ IsSeriesParallel (gateGraph C) ∧ HasTreewidthLe C 2 := by
  let g0 : Line (fullSignature 2 Bool) 1 0 := ⟨.fn fun t => t 0, fun _ => .input 0⟩
  let g1 : Line (fullSignature 2 Bool) 1 1 := ⟨.fn fun t => !t 0, fun _ => .gate 0⟩
  let g2 : Line (fullSignature 2 Bool) 1 2 :=
    ⟨.fn fun t => t 0 && t 1, fun i => if i.val = 0 then .gate 0 else .gate 1⟩
  let C : Circuit (fullSignature 2 Bool) 1 1 :=
    ⟨.gate (.gate (.gate .empty g0) g1) g2, fun _ => .gate 2⟩
  have hsp : IsSeriesParallel (gateGraph C) := by
    refine ⟨.parallel (.series .edge .edge) .edge, ⟨fun v => ⟨v.val, v.isLt⟩, ?_⟩,
      fun _ _ h => Fin.ext (congrArg Fin.val h)⟩
    intro u v huv
    have hne : u ≠ v := (gateGraph C).ne_of_adj huv
    simp only [SeriesParallelSpec.toSimpleGraph_parallel_adj,
      SeriesParallelSpec.toSimpleGraph_series_adj, SeriesParallelSpec.toSimpleGraph_edge_adj]
    fin_cases u <;> fin_cases v
    · exact (hne rfl).elim
    · exact Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact Or.inl ⟨⟨0, by decide⟩, ⟨2, by decide⟩,
        Or.inl ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    · exact Or.inr ⟨⟨1, by decide⟩, ⟨0, by decide⟩, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact (hne rfl).elim
    · exact Or.inl ⟨⟨1, by decide⟩, ⟨2, by decide⟩,
        Or.inr ⟨⟨1, by decide⟩, ⟨0, by decide⟩, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    · exact Or.inl ⟨⟨2, by decide⟩, ⟨0, by decide⟩,
        Or.inl ⟨⟨1, by decide⟩, ⟨0, by decide⟩, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    · exact Or.inl ⟨⟨2, by decide⟩, ⟨1, by decide⟩,
        Or.inr ⟨⟨0, by decide⟩, ⟨1, by decide⟩, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    · exact (hne rfl).elim
  exact ⟨C, rfl, hsp, hsp.treewidth_le_two⟩

/-- Non-vacuity witness: the input-reading language `{x : List Bool | x.getD 0 false = true}`
belongs to `DuffinSeriesParallelLinearSize (fullInterpretation (k := 2))`, hence also to
`BoundedTreewidthLinearSize _ 2` and `LinearSize _`. -/
private example :
    {x : List Bool | x.getD 0 false = true} ∈
      DuffinSeriesParallelLinearSize (fullInterpretation (k := 2)) := by
  classical
  have hsp1 : ∀ {k : ℕ} (C : Circuit (fullSignature 2 Bool) k 1), C.size = 1 →
      IsSeriesParallel (gateGraph C) := fun C hsz =>
    ⟨.edge, ⟨fun _ => ⟨0, by decide⟩, fun {u v} h => by
      have hu := u.isLt
      have hv := v.isLt
      have hEq : u = v := Fin.ext (by omega)
      exact ((gateGraph C).loopless.irrefl u (hEq ▸ h)).elim⟩,
      fun u v _ =>
        have hu := u.isLt
        have hv := v.isLt
        Fin.ext (by omega)⟩
  refine ⟨1, fun n => ?_⟩
  cases n with
  | zero =>
    let C : Circuit (fullSignature 2 Bool) 0 1 :=
      ⟨.gate .empty ⟨.con false, Fin.elim0⟩, fun _ => .gate 0⟩
    refine ⟨C, fun x => ?_, le_rfl, hsp1 C rfl⟩
    ext i
    fin_cases i
    change (Program.empty.gate _).eval fullInterpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    refine (decide_eq_false ?_).symm
    change (List.ofFn x).getD 0 false ≠ true
    simp [List.getD]
  | succ m =>
    let C : Circuit (fullSignature 2 Bool) (m + 1) 1 :=
      ⟨.gate .empty ⟨.fn fun t => t 0, fun _ => .input 0⟩, fun _ => .gate 0⟩
    refine ⟨C, fun x => ?_, by change 1 ≤ 1 * (m + 1 + 1); omega, hsp1 C rfl⟩
    ext i
    fin_cases i
    change (Program.empty.gate _).eval fullInterpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    change x 0 = single (Language.slice {x | x.getD 0 false = true} (m + 1)) x 0
    cases hx : x 0
    · refine (decide_eq_false ?_).symm
      change (List.ofFn x).getD 0 false ≠ true
      simp [List.getD_eq_getElem?_getD, hx]
    · refine (decide_eq_true ?_).symm
      change (List.ofFn x).getD 0 false = true
      simp [List.getD_eq_getElem?_getD, hx]

end Cslib.Circuits
