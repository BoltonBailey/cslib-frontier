/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Computability.Communication.Lifting.ComparisonSimulation
public import CslibFrontier.Computability.Communication.Lifting.Multilinear
public import CslibFrontier.Computability.Communication.Lifting.BalancedTable
import CslibFrontier.Computability.Communication.Lifting.SpacedRealDegree
import CslibFrontier.Computability.Communication.Lifting.SubcubeSimulation
import CslibFrontier.Computability.Communication.Lifting.RealDegree
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# Real-to-bit simulation for lifted clause search

To falsify a clause is to fix the bits on its support, provided it has a falsifying
assignment at all. Hence the subcube simulation applies to arbitrary CNFs, including
those with tautologies, repeated literals, empty clauses or unbounded width.

## Main results

* `CNF.exists_bitProtocol_of_realIndexSearch` simulates comparisons on smaller tables.
* `CNF.exists_partition_of_realIndexSearch` gives a multilinear partition for Index 256.
* `CNF.exists_partition_of_balanced16Search` gives one for balanced Index 16.
-/

public section

namespace Cslib.Logic.PL

open Cslib.Communication Cslib.Communication.Lifting StabbingPlanes

variable {V : Type*}

/-- Once a falsifying assignment is given, all others agree with it on the variables
of the clause, and every assignment that agrees there also falsifies the clause. -/
private theorem Clause.eval_eq_false_iff_agree [DecidableEq V]
    {c : Clause V} {z z' : V → Bool} (h : c.eval z = false) :
    c.eval z' = false ↔ ∀ j ∈ (c.map Prod.fst).toFinset, z' j = z j := by
  constructor
  · intro h' j hj
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact ((Clause.eval_eq_false_iff z' c).mp h' l hl).trans
      (((Clause.eval_eq_false_iff z c).mp h l hl).symm)
  · intro hagree
    exact (Clause.eval_congr fun l hl =>
      hagree l.1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩))).trans h

/-- A real protocol for search with eight-bit addresses yields a bit protocol for
four-bit addresses with constant overhead independent of the CNF. -/
theorem CNF.exists_bitProtocol_of_realIndexSearch [Finite V] (φ : CNF V)
    (p : RealProtocol (V → IndexAddress) (V → IndexAddress → Bool) (Clause V))
    (hp : ∀ x y, p.run x y ∈ φ ∧ (p.run x y).eval (fun j => y j (x j)) = false) :
    ∃ q : Protocol (V → Fin 16) (V → Fin 16 → Bool) (Clause V),
      q.depth ≤ 775 * p.depth ∧
      ∀ x y, q.run x y ∈ φ ∧ (q.run x y).eval (fun j => y j (x j)) = false := by
  classical
  apply exists_protocol_of_subcube_search (fun z c => c ∈ φ ∧ Clause.eval z c = false)
    (fun c => (c.map Prod.fst).toFinset) _ p hp
  intro c z z' h
  exact (and_iff_right h.1).trans (Clause.eval_eq_false_iff_agree h.2)

private theorem partition_of_clause_protocol (F : Type*) [Field F] [Fintype V]
    (φ : CNF V) {X Y : Type*} (g : X → Y → V → Bool)
    (p : RealProtocol X Y (Clause V)) (x₀ : X) (y₀ : Y)
    (hp : ∀ x y, p.run x y ∈ φ ∧ (p.run x y).eval (g x y) = false)
    (K : ℕ)
    (lift : ∀ (r : (V → Bool) → Fin φ.length → Prop) (q : RealProtocol X Y (Fin φ.length)),
      (∀ x y, r (g x y) (q.run x y)) →
      ∃ e : Fin φ.length → Finset V → F, (∀ i S, K * q.depth < S.card → e i S = 0) ∧
        (∀ z i, ¬ r z i → evalMultilinear (e i) z = 0) ∧
        ∀ z, (∑ i, evalMultilinear (e i) z) = 1) :
    ∃ e : Fin φ.length → Finset V → F, (∀ i S, K * p.depth < S.card → e i S = 0) ∧
      (∀ z i, (φ.get i).eval z = true → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  classical
  obtain ⟨i₀, _⟩ := List.mem_iff_get.mp (hp x₀ y₀).1
  let label (c : Clause V) :=
    if h : c ∈ φ then Classical.choose (List.mem_iff_get.mp h) else i₀
  have hlabel (c : Clause V) (hc : c ∈ φ) : φ.get (label c) = c := by
    rw [show label c = _ from dite_eq_left hc]
    exact Classical.choose_spec (List.mem_iff_get.mp hc)
  let r (z : V → Bool) (i : Fin φ.length) := (φ.get i).eval z = false
  have hm (x y) : r (g x y) ((p.map label).run x y) := by
    unfold r
    rw [RealProtocol.run_map, hlabel _ (hp x y).1]
    exact (hp x y).2
  obtain ⟨e, hdeg, hsupp, hsum⟩ := lift r (p.map label) hm
  rw [RealProtocol.depth_map] at hdeg
  refine ⟨e, hdeg, fun z i hi => hsupp z i ?_, hsum⟩
  simp only [r, hi, Bool.true_eq_false, not_false_eq_true]

/-- A comparison protocol for lifted clause search gives a partition of unity on
the Boolean cube over any field. Each summand is supported on assignments falsifying
its clause. The degree bound refers to the multilinearized summands. -/
theorem CNF.exists_partition_of_realIndexSearch (F : Type*) [Field F]
    [Fintype V] (φ : CNF V)
    (p : RealProtocol (V → IndexAddress) (V → IndexAddress → Bool) (Clause V))
    (hp : ∀ x y, p.run x y ∈ φ ∧ (p.run x y).eval (fun j => y j (x j)) = false) :
    ∃ e : Fin φ.length → Finset V → F,
      (∀ i S, 3072 * p.depth < S.card → e i S = 0) ∧
      (∀ z i, (φ.get i).eval z = true → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  exact partition_of_clause_protocol F φ (fun x y j => y j (x j)) p
    (fun _ _ => false) (fun _ _ => false) hp 3072 (exists_partition_of_real_protocol F)

/-- A comparison protocol for balanced sixteen-address search gives a partition of unity on
the Boolean cube over any field. Each summand is supported on assignments falsifying
its clause. The degree bound refers to the multilinearized summands. -/
theorem CNF.exists_partition_of_balanced16Search (F : Type*) [Field F]
    [Fintype V] (φ : CNF V)
    (p : RealProtocol (V → Fin 16) (V → BalancedTable (Fin 16)) (Clause V))
    (hp : ∀ x y, p.run x y ∈ φ ∧ (p.run x y).eval (fun j => decide (x j ∈ (y j).val)) = false) :
    ∃ e : Fin φ.length → Finset V → F,
      (∀ i S, 608136 * p.depth < S.card → e i S = 0) ∧
      (∀ z i, (φ.get i).eval z = true → evalMultilinear (e i) z = 0) ∧
      ∀ z, (∑ i, evalMultilinear (e i) z) = 1 := by
  obtain ⟨x₀, y₀, _⟩ := BalancedTable.exists_encoding (fun _ : V => false)
  exact partition_of_clause_protocol F φ (fun x y j => decide (x j ∈ (y j).val)) p
    x₀ y₀ hp 608136 (Spaced.exists_partition_of_real_protocol F)

end Cslib.Logic.PL
