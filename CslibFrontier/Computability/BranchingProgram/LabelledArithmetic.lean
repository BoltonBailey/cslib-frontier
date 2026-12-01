/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Labelled
public import CslibFrontier.Computability.Circuit.Arithmetic.TermSums
import CslibFrontier.Foundations.Data.List.Filter

/-!
# Arithmetic circuits for labelled branching programs

A *term gadget* (`Cslib.BranchingPrograms.LabelledBP.TermGadget`) gives, for each label, a small
arithmetic circuit adding to a sum so far the value of the label times the value of a head
(`Cslib.Circuits.TermSums`), together with the coordinate the label tests. From it,
`Cslib.BranchingPrograms.LabelledBP.toArith` computes the path sums of a labelled branching program
one node after the other: the value of a node is, starting from a `0` shared by all nodes, the sum
over its edges of the value of the label times the value of the head.

An edge is *kept* when some path leads from its head to the target and the coordinate it tests is
tested on no such path. Dropping the other edges makes the circuit syntactically multilinear
(`Cslib.BranchingPrograms.LabelledBP.isSyntacticallyMultilinear_toArith`), and drops nothing that
matters in a read-once program: an edge without a path below it contributes `0`, and an edge whose
coordinate is tested below it lies on no path from the source. So for a read-once program the
circuit computes, at every point, the value of the program with the values of the labels computed
by the gadget (`Cslib.BranchingPrograms.LabelledBP.eval_toArith`). It has two gates for the
constants and at most as many gates for each edge as the gadget's term circuits
(`Cslib.BranchingPrograms.LabelledBP.size_toArith_le`).

## Main definitions

* `Cslib.BranchingPrograms.LabelledBP.TermGadget`: term circuits for the labels.
* `Cslib.BranchingPrograms.LabelledBP.toArith`: the arithmetic circuit of a labelled branching
  program.

## Main results

* `Cslib.BranchingPrograms.LabelledBP.size_toArith_le`: its size.
* `Cslib.BranchingPrograms.LabelledBP.isSyntacticallyMultilinear_toArith`: it is syntactically
  multilinear.
* `Cslib.BranchingPrograms.LabelledBP.eval_toArith`: for a read-once program it computes the value
  of the program.
-/

public section

namespace Cslib.BranchingPrograms

namespace LabelledBP

open Cslib.Circuits
open Cslib.Circuits.TermSums (varIn accIn headIn)

universe u

variable {R : Type u} [CommRing R] {N : ℕ} {L : Type*} {n : ℕ}

variable (R N L) in
/-- A *term gadget* for labels `L`: for each label, a term circuit with at most `size` gates whose
output is reached by the sum so far, the head, and the coordinate `var l` tested by the label, and
whose multiplications are decomposable when that coordinate does not reach the head. -/
structure TermGadget where
  /-- The term circuit of each label. -/
  term : L → Circuit (arithSignature R) (N + 2) 1
  /-- The coordinate tested by each label, if any. -/
  var : L → Option (Fin N)
  /-- A bound on the number of gates of the term circuits. -/
  size : ℕ
  size_le : ∀ l, (term l).size ≤ size
  wireSupport_subset : ∀ l, (term l).program.wireSupport ((term l).outputs 0) ⊆
    {accIn, headIn} ∪ (var l).toFinset.image varIn
  decomposesOver : ∀ l {n' : ℕ} (S : Fin (N + 2) → Finset (Fin n')),
    (∀ i ∈ var l, Disjoint (S (varIn i)) (S headIn)) → (term l).program.DecomposesOver (· = .mul) S

variable (G : TermGadget R N L)

/-! ### Kept edges -/

/-- The coordinates tested on the paths from `v` to the target. -/
private def testVars (P : LabelledBP L n) (v : Fin n) : Finset (Fin N) :=
  (P.tests G.var v).flatten.toFinset

/-- No coordinate is tested twice on a path from `v` to the target. -/
private def ReadOnceFrom (P : LabelledBP L n) (v : Fin n) : Prop :=
  ∀ l ∈ P.tests G.var v, l.Nodup

/-- The arithmetic circuit *keeps* an edge of `P` when some path leads from its head to the target
and the coordinate it tests is tested on no such path. -/
private def Keeps (P : LabelledBP L n) (e : L × Fin n) : Prop :=
  P.tests G.var e.2 ≠ [] ∧ ∀ i ∈ G.var e.1, i ∉ testVars G P e.2

private instance (P : LabelledBP L n) : DecidablePred (Keeps G P) := fun e =>
  inferInstanceAs (Decidable (P.tests G.var e.2 ≠ [] ∧ ∀ i ∈ G.var e.1, i ∉ testVars G P e.2))

/-! ### The circuit -/

variable (R N) in
/-- An arithmetic program with a wire for each of `n` nodes and a wire carrying `0`. -/
private structure NodeCircuit (n : ℕ) where
  /-- The number of gates. -/
  {size : ℕ}
  /-- The program. -/
  program : Program (arithSignature R) N size
  /-- The wire carrying the value of each node. -/
  node : Fin n → Circuits.Wire N size
  /-- A wire carrying `0`, shared by all nodes. -/
  zero : Circuits.Wire N size

/-- The arithmetic program of a labelled branching program and the wire carrying the value of each
node: `1` at the target, and at each later node the sum, starting from the shared `0`, of the terms
of its kept edges. -/
private def build : {n : ℕ} → LabelledBP L n → NodeCircuit R N n
  | _, target => ⟨((Program.empty : Program (arithSignature R) N 0).gate
      ⟨ArithOp.const 1, Fin.elim0⟩).gate ⟨ArithOp.const 0, Fin.elim0⟩,
      fun _ => (Circuits.Wire.gate (Fin.last 0)).castSucc, Circuits.Wire.gate (Fin.last 1)⟩
  | _, node P edges =>
    let b := build P
    let r := TermSums.append G.term ((edges.filter fun e => decide (Keeps G P e)).map
      fun e => (e.1, b.node e.2)) b.program b.zero id
    ⟨r.program, Fin.lastCases r.sum fun v => r.embed (b.node v), r.embed b.zero⟩

/-- The *arithmetic circuit* of a labelled branching program, read at its source. -/
def toArith (P : LabelledBP L n) : Circuit (arithSignature R) N 1 :=
  ⟨(build G P).program, fun _ => (build G P).node P.source⟩

/-- The program of `P` has two gates for the constants and at most `G.size` for each edge. -/
private theorem size_build_le : ∀ {n : ℕ} (P : LabelledBP L n),
    (build G P).size ≤ 2 + G.size * P.edgeCount
  | _, target => by simp [build, edgeCount]
  | _, node P edges => by
    have hP := size_build_le P
    have := TermSums.size_append_le G.term G.size_le
      ((edges.filter fun e => decide (Keeps G P e)).map fun e => (e.1, (build G P).node e.2))
      (build G P).program (build G P).zero id
    have hf := List.length_filter_le (fun e => decide (Keeps G P e)) edges
    simp only [build, edgeCount, List.length_map] at this ⊢
    nlinarith

/-- The shared wire is reached by no input. -/
private theorem wireSupport_build_zero : ∀ {n : ℕ} (P : LabelledBP L n),
    (build G P).program.wireSupport (build G P).zero = ∅
  | _, target => Program.wireSupport_gate_last_of_arity_eq_zero _ _ rfl
  | _, node P edges => by
    simp only [build, TermSums.wireSupport_append_embed]
    exact wireSupport_build_zero P

/-- The shared wire carries `0`. -/
private theorem trace_build_zero (A : Type*) [CommRing A] [Algebra R A] (x : Fin N → A) :
    ∀ {n : ℕ} (P : LabelledBP L n),
      (build G P).program.trace (arithInterpretationWith R (algebraMap R A)) x (build G P).zero = 0
  | _, target => by
    change (((Program.empty : Program (arithSignature R) N 0).gate _).gate _).eval _ _
      (Fin.last _) = 0
    rw [Program.eval_gate_last]
    exact map_zero _
  | _, node P edges => by
    simp only [build, TermSums.trace_append_embed]
    exact trace_build_zero A x P

/-- The value of a node is reached only by the coordinates tested below it. -/
private theorem wireSupport_build_subset : ∀ {n : ℕ} (P : LabelledBP L n) (v : Fin n),
    (build G P).program.wireSupport ((build G P).node v) ⊆ testVars G P v
  | _, target, _ => by
    change (((Program.empty : Program (arithSignature R) N 0).gate ⟨ArithOp.const 1,
      Fin.elim0⟩).gate _).wireSupport (Circuits.Wire.gate (Fin.last 0)).castSucc ⊆ _
    rw [Program.wireSupport_gate_castSucc, Program.wireSupport_gate_last_of_arity_eq_zero _ _ rfl]
    exact Finset.empty_subset _
  | _, node P edges, v => by
    induction v using Fin.lastCases with
    | last =>
      simp only [build, Fin.lastCases_last]
      refine TermSums.wireSupport_append_acc_subset G.term (fun l => (G.var l).toFinset)
        G.wireSupport_subset _ _ _ _ _ ?_ fun t ht => ?_
      · rw [wireSupport_build_zero]
        exact Finset.empty_subset _
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
      obtain ⟨he, hk⟩ := List.mem_filter.mp he
      obtain ⟨hne, -⟩ := of_decide_eq_true hk
      have hsub : testVars G P e.2 ⊆ testVars G (P.node edges) (Fin.last _) := by
        intro i hi
        simp only [testVars, List.mem_toFinset, List.mem_flatten, tests_node_last,
          List.mem_flatMap, List.mem_map] at hi ⊢
        obtain ⟨l, hl, hil⟩ := hi
        exact ⟨(G.var e.1).toList ++ l, ⟨e, he, l, hl, rfl⟩, List.mem_append_right _ hil⟩
      refine ⟨fun i hi => ?_, ?_⟩
      · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne
        simp only [testVars, List.mem_toFinset, List.mem_flatten, tests_node_last,
          List.mem_flatMap, List.mem_map]
        refine ⟨(G.var e.1).toList ++ l, ⟨e, he, l, hl, rfl⟩, ?_⟩
        simp only [Option.mem_toFinset] at hi
        simpa using Or.inl hi
      · exact (wireSupport_build_subset P e.2).trans hsub
    | cast v =>
      simp only [build, Fin.lastCases_castSucc, TermSums.wireSupport_append_embed]
      simpa [testVars] using wireSupport_build_subset P v

/-- The program of `P` is syntactically multilinear. -/
private theorem isDecomposableAt_build : ∀ {n : ℕ} (P : LabelledBP L n),
    (build G P).program.IsDecomposableAt (· = .mul)
  | _, target => by simp [build]
  | _, node P edges => by
    refine TermSums.isDecomposableAt_append G.term (fun l => (G.var l).toFinset)
      (fun l _ S hS => G.decomposesOver l S fun i hi => hS i (Option.mem_toFinset.mpr hi))
      _ _ _ _ (isDecomposableAt_build P) fun t ht i hi => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hk := (of_decide_eq_true (List.mem_filter.mp he).2).2
    exact fun h => hk i (Option.mem_toFinset.mp hi) (wireSupport_build_subset G P e.2 h)

/-- **Values.** At a node from which no path tests a coordinate twice, the program of `P` computes
the path sum of `P` with the values of the labels computed by the gadget. -/
private theorem trace_build (A : Type*) [CommRing A] [Algebra R A] (val : L → (Fin N → A) → A)
    (hval : ∀ l y, (G.term l).eval (arithInterpretationWith R (algebraMap R A)) y 0 =
      y accIn + val l (fun i => y (varIn i)) * y headIn) (x : Fin N → A) :
    ∀ {n : ℕ} (P : LabelledBP L n) (v : Fin n), ReadOnceFrom G P v →
      (build G P).program.trace (arithInterpretationWith R (algebraMap R A)) x
        ((build G P).node v) =
        P.sums (fun l => val l x) v
  | _, target, _, _ => by
    change (((Program.empty : Program (arithSignature R) N 0).gate _).gate _).trace _ _
      (Circuits.Wire.gate (Fin.last 0)).castSucc = 1
    rw [Program.trace_gate_castSucc]
    exact map_one _
  | _, node P edges, v, hv => by
    induction v using Fin.lastCases with
    | last =>
      simp only [build, Fin.lastCases_last]
      rw [TermSums.trace_append_acc G.term val hval, sums_node_last, trace_build_zero G A x P,
        zero_add, List.map_map]
      have hhead (e) (he : e ∈ edges) : ReadOnceFrom G P e.2 := fun l hl => by
        have := hv ((G.var e.1).toList ++ l) (by
          rw [tests_node_last]
          exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)
        exact this.of_append_right
      rw [List.sum_map_filter]
      congr 1
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp_apply, id]
      by_cases hk : Keeps G P e
      · simp only [hk, decide_true, ite_true, trace_build A val hval x P e.2 (hhead e he)]
      · simp only [hk, decide_false, Bool.false_eq_true, ite_false]
        rcases not_and_or.mp hk with hne | hvar
        · rw [sums_eq_zero_of_tests_eq_nil G.var _ P e.2 (not_not.mp hne), mul_zero]
        · simp only [not_forall, not_not] at hvar
          obtain ⟨i, hi, hit⟩ := hvar
          exfalso
          simp only [testVars, List.mem_toFinset, List.mem_flatten] at hit
          obtain ⟨l, hl, hil⟩ := hit
          have hnd := hv ((G.var e.1).toList ++ l) (by
            rw [tests_node_last]
            exact List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨l, hl, rfl⟩⟩)
          rw [Option.mem_def] at hi
          rw [hi, Option.toList_some, List.singleton_append, List.nodup_cons] at hnd
          exact hnd.1 hil
    | cast v =>
      simp only [build, Fin.lastCases_castSucc]
      rw [TermSums.trace_append_embed, sums_node_castSucc]
      exact trace_build A val hval x P v (by simpa [ReadOnceFrom] using hv)

/-! ### Main results -/

/-- The arithmetic circuit has two gates for the constants and at most `G.size` for each edge. -/
theorem size_toArith_le (P : LabelledBP L n) : (P.toArith G).size ≤ 2 + G.size * P.edgeCount :=
  size_build_le G P

/-- **The arithmetic circuit of a labelled branching program is syntactically multilinear.** -/
theorem isSyntacticallyMultilinear_toArith (P : LabelledBP L n) :
    (P.toArith G).IsSyntacticallyMultilinear :=
  isDecomposableAt_build G P

/-- **The arithmetic circuit computes the value.** For a read-once program and every `R`-algebra
`A`, if the term circuit of each label adds `val l` times the head to the sum, then the circuit
computes at every point `x` the value of the program with the label values `val l x`. -/
theorem eval_toArith (P : LabelledBP L n) (hP : P.IsReadOnce G.var) (A : Type*) [CommRing A]
    [Algebra R A] (val : L → (Fin N → A) → A)
    (hval : ∀ l y, (G.term l).eval (arithInterpretationWith R (algebraMap R A)) y 0 =
      y accIn + val l (fun i => y (varIn i)) * y headIn) (x : Fin N → A) :
    (P.toArith G).eval (arithInterpretationWith R (algebraMap R A)) x 0 =
      P.value fun l => val l x :=
  trace_build G A val hval x P P.source hP

end LabelledBP

end Cslib.BranchingPrograms
