/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Pointwise
public import CslibFrontier.Computability.Circuit.SourceComplexity
public import CslibFrontier.Computability.Circuit.StateGraph.Path

/-!
# Programs as paths of available values

For fixed input values `a`, identify two programs when their traces have the same range.
The operation at a new line can read any tuple from this range, including repetitions.
Each such tuple lifts to wires of *any* representative. Thus the state graph preserves
exact path costs, even for redundant gates. Under the pointwise interpretation with the
coordinate projections as sources this range is `available I p`, by
`available_eq_range_trace_pointwise`.

## Main results

* `statePath_iff_exists_program` gives the exact endpoint and cost correspondence.
* `Program.range_trace_eq_iff` characterizes equality in the quotient by all output choices.
* `ecomplexityFrom_le_iff_statePath` characterizes the weighted circuit budget by a path
  making the requested functions simultaneously available.
-/

public section

namespace Cslib.Circuits

variable {σ : Signature} {U X : Type*} {n m g : ℕ} {I : Interpretation σ U}
  {cost : σ.Op → ℕ} {a : Fin n → U}

private theorem range_trace_empty :
    Set.range ((Program.empty : Program σ n 0).trace I a) = Set.range a := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨i | j, rfl⟩
    · exact ⟨i, rfl⟩
    · exact j.elim0
  · rintro _ ⟨i, rfl⟩
    exact ⟨.input i, rfl⟩

/-- Appending a line adds exactly its computed value to the state. -/
theorem Program.range_trace_gate (p : Program σ n g) (l : Line σ n g)
    (I : Interpretation σ U) (a : Fin n → U) :
    Set.range ((p.gate l).trace I a) =
      insert (I l.op (p.trace I a ∘ l.wires)) (Set.range (p.trace I a)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨wire, rfl⟩
    cases wire using Wire.lastCases with
    | last => exact Or.inl (p.eval_gate_last l I a)
    | castSucc i => exact Or.inr ⟨i, (p.trace_gate_castSucc l I a i).symm⟩
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨.gate (Fin.last g), p.eval_gate_last l I a⟩
    · exact ⟨i.castSucc, p.trace_gate_castSucc l I a i⟩

/-- A semantic path lifts to a program with precisely the indicated range and cost.
Conversely, evaluating a program gives such a path. -/
theorem statePath_iff_exists_program {T : Set U} {k : ℕ} :
    StatePath I cost (Set.range a) T k ↔
      ∃ g, ∃ p : Program σ n g, Set.range (p.trace I a) = T ∧ p.cost cost = k := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .empty, range_trace_empty, rfl⟩
    | gate _ op args ha ih =>
      obtain ⟨g, p, rfl, rfl⟩ := ih
      obtain ⟨wires, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp
        (Set.range_subset_iff.mpr ha)
      exact ⟨g + 1, p.gate ⟨op, wires⟩, p.range_trace_gate _ I a, rfl⟩
  · rintro ⟨g, p, rfl, rfl⟩
    induction p with
    | empty =>
      rw [range_trace_empty, Program.cost_empty]
      exact .refl
    | gate p l ih =>
      rw [p.range_trace_gate, p.cost_gate]
      exact ih.gate l.op _ fun i => ⟨l.wires i, rfl⟩

variable {target : X → Fin m → U} {sources : X → Fin n → U}

/-- The range under the pointwise interpretation determines all circuits obtained by
selecting outputs on this program, for arbitrary supplied sources. -/
theorem Program.exists_outputs_iff (p : Program σ n g) :
    (∃ outputs, (⟨p, outputs⟩ : Circuit σ n m).ComputesFrom I target sources) ↔
      Set.range (fun i x => target x i) ⊆
        Set.range (p.trace (I.pointwise X) fun i x => sources x i) := by
  rw [Set.range_subset_range_iff_exists_comp]
  apply exists_congr
  intro outputs
  simp only [Circuit.ComputesFrom, Circuit.eval, funext_iff, Function.comp_apply,
    Program.trace_pointwise_apply, eq_comm]
  exact forall_comm

/-- Equality of vertices is precisely observational equivalence under every choice of
outputs. Programs may have different lengths. One-output observations already separate
distinct vertices. -/
theorem Program.range_trace_eq_iff {g' : ℕ} (p : Program σ n g) (q : Program σ n g') :
    Set.range (p.trace (I.pointwise X) fun i x => sources x i) =
      Set.range (q.trace (I.pointwise X) fun i x => sources x i) ↔
    ∀ (m : ℕ) (f : X → Fin m → U),
      (∃ o, (⟨p, o⟩ : Circuit σ n m).ComputesFrom I f sources) ↔
      (∃ o, (⟨q, o⟩ : Circuit σ n m).ComputesFrom I f sources) := by
  simp only [Program.exists_outputs_iff]
  constructor
  · intro h m f
    rw [h]
  · intro h
    ext f
    simpa only [Set.range_const, Set.singleton_subset_iff] using h 1 (fun x _ => f x)

/-- A path solves a multi-output task when its endpoint contains all requested functions.
Any other wire values may be left unused. -/
theorem ecomplexityFrom_le_iff_statePath {k : ℕ} :
    ecomplexityFrom I cost target sources ≤ k ↔
      ∃ T k', StatePath (I.pointwise X) cost (Set.range (fun i x => sources x i)) T k' ∧
        k' ≤ k ∧ Set.range (fun i x => target x i) ⊆ T := by
  rw [ecomplexityFrom_le_iff]
  constructor
  · rintro ⟨⟨p, outputs⟩, hc, hk⟩
    exact ⟨_, _, statePath_iff_exists_program.mpr ⟨_, p, rfl, rfl⟩, hk,
      p.exists_outputs_iff.mp ⟨outputs, hc⟩⟩
  · rintro ⟨T, k', h, hk, ht⟩
    obtain ⟨g, p, rfl, rfl⟩ := statePath_iff_exists_program.mp h
    obtain ⟨outputs, hc⟩ := p.exists_outputs_iff.mpr ht
    exact ⟨⟨p, outputs⟩, hc, hk⟩

end Cslib.Circuits
