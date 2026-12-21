/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
public import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace
public import CslibFrontier.Computability.Pebbling.Pyramid
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.CNF.Eval

/-!
# `∨₂`-Substituted Pebbling Contradictions (`Peb_G[∨₂]` and `Peb_{Π_h}[∨₂]`)

This module formalizes the `∨₂`-substituted pebbling contradictions `orPebblingCNF` on arbitrary
finite DAGs and specializes them to Cook's height-`h` pyramid `Π_h` (`pyramidOrPebblingCNF h`),
establishing an unconditional exponential separation between tree-like Resolution (and DPLL search
trees) and linear-size, constant-width general (DAG-like) Resolution
[BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015].

## Relation to existing `CslibFrontier` Resolution pebbling modules

`CslibFrontier` already formalizes `⊕₂`-substituted pebbling contradictions (`xorPebbling`,
`exists_refutation_xorPebbling`) in `CslibFrontier.Logics.Propositional.Resolution.PebblingSpace`.
This module complements those results with the `∨₂`-substituted family `Peb_G[∨₂]`, which:
- achieves clause width `≤ 4` (vs. `6` for `⊕₂`),
- proves the sharper black-pebbling lower bound `2 ^ (blackPebblingPrice G sink) ≤ d.size + 1`
  for arbitrary DAGs `G` (specializing to `2 ^ (h + 2) ≤ d.size + 1` on `Π_h` via Cook's theorem
  `blackPebblingPrice_pyramid_top` [Cook1974]),
- uses a computable `List`-based encoding (`orPebblingCNF`) directly evaluable on concrete DAGs,
  with `pyramidOrVarEquiv` derived from `Cslib.Pebbling.PyramidVertex.equivFin`.

## Main definitions

- `Cslib.Logic.PL.CNF.PyramidOrPebbling.orVal`: the `∨₂` gadget evaluation of a vertex under a
  Boolean assignment on `V × Bool`.
- `Cslib.Logic.PL.CNF.PyramidOrPebbling.orFan`, `vertexOrClauses`, `sinkOrClauses`,
  `orPebblingCNF`: the `∨₂`-substituted pebbling contradiction for a vertex list `verts`,
  predecessor map `preds`, and target sink `sink`.
- `Cslib.Logic.PL.CNF.PyramidOrPebbling.IsTopoOrdered`: predicate asserting that every predecessor
  of a vertex in `verts` appears strictly earlier in `verts`.
- `Cslib.Logic.PL.CNF.PyramidOrPebbling.pyramidOrPebblingCNF`: the `∨₂`-substituted pebbling 4-CNF
  on Cook's height-`h` pyramid `Π_h`, using `Cslib.Pebbling.PyramidVertex.vertices` and
  `Cslib.Pebbling.PyramidVertex.preds`.
- `Cslib.Logic.PL.CNF.PyramidOrPebbling.pyramidOrVarEquiv`, `pyramidOrPebblingCNFFin`: explicit
  computable bijection `PyramidVertex h × Bool ≃ Fin ((h + 1) * (h + 2))` and the resulting
  `Fin`-indexed 4-CNF.

## Main results

- `orPebblingCNF_length`, `width_le_of_mem_orPebblingCNF`, `eval_orPebblingCNF_eq_true_iff`,
  `not_satisfiable_orPebblingCNF_of_topo`, `mem_vars_orPebblingCNF_iff`,
  `card_vars_orPebblingCNF`: exact clause count, width bound `≤ d + 2`, semantics,
  unsatisfiability, and exact variable count `2 * verts.length` for general DAGs.
- `exists_refutation_orPebblingCNF`, `refutableInSize_orPebblingCNF`,
  `refutableInWidth_orPebblingCNF`: linear-size, constant-width general Resolution refutations on
  topologically ordered bounded-indegree DAGs.
- `blackPebblable_of_findsFalsifiedClause_orPebblingCNF`,
  `blackPebblingPrice_le_rank_add_one_orPebblingCNF`,
  `blackPebblingPrice_le_strahler_add_one_orPebblingCNF`,
  `two_pow_blackPebblingPrice_le_size_add_one_orPebblingCNF`,
  `two_pow_blackPebblingPrice_sub_one_le_leafCount_orPebblingCNF`: Ehrenfeucht–Haussler rank
  and Horton–Strahler simulation of the black pebbling game, yielding exponential tree-like
  Resolution and DPLL lower bounds in the black pebbling price of `sink`
  [BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004].
- `pyramidOrPebblingCNF_length`, `width_le_four_pyramidOrPebblingCNF`,
  `not_satisfiable_pyramidOrPebblingCNF`, `card_vars_pyramidOrPebblingCNF`,
  `exists_refutation_pyramidOrPebblingCNF`, `refutableInSize_pyramidOrPebblingCNF`,
  `refutableInWidth_pyramidOrPebblingCNF`, `two_pow_le_size_add_one_pyramidOrPebblingCNF`,
  `two_pow_le_leafCount_pyramidOrPebblingCNF`: specialization to Cook's pyramid `Π_h` [Cook1974].
- `pyramid_or_pebbling_tree_vs_general_resolution_separation`,
  `pyramidOrPebblingCNFFin_separation`, `pyramidOrPebblingCNFFin_superpolynomial_separation`:
  unconditional `O(N)` width-`4` general Resolution versus `2 ^ Ω(√N)` tree-like Resolution and
  DPLL separations on `Fin ((h + 1) * (h + 2))`
  [BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015].

## References

- [BonetEstebanGalesiJohannsen2000] María Luisa Bonet, Juan Luis Esteban, Nicola Galesi, and
  Jan Johannsen, *On the Relative Complexity of Resolution Refinements and Cutting Planes Proof
  Systems*, SIAM Journal on Computing 30(5), 2000, pp. 1462–1484.
- [BenSassonImpagliazzoWigderson2004] Eli Ben-Sasson, Russell Impagliazzo, and Avi Wigderson,
  *Near Optimal Separation of Tree-like and General Resolution*, Combinatorica 24(4), 2004,
  pp. 585–603.
- [Cook1974] Stephen A. Cook, *An Observation on Time-Storage Trade Off*, Journal of Computer
  and System Sciences 9(3), 1974, pp. 308–316.
- [Nordstrom2015] Jakob Nordström, *On the Interplay Between Proof Complexity and SAT Solving*,
  ACM SIGLOG News 2(3), 2015, pp. 19–44.
-/

public section

namespace Cslib.Logic.PL.CNF.PyramidOrPebbling

open Cslib Cslib.Logic.PL Cslib.Pebbling

section CanonicalDefs

/-- The `∨₂` gadget value of a vertex `v` under an assignment `σ : V × Bool → Bool`. -/
@[expose] def orVal {V : Type*} (σ : V × Bool → Bool) (v : V) : Bool :=
  σ (v, false) || σ (v, true)

/-- Expand the conjunction `⋀_{b : us → Bool} (⋁_{u ∈ us} ¬(u, b u) ∨ acc)` into a CNF. -/
@[expose] def orFan {V : Type*} :
    List V → Cslib.Logic.PL.Clause (V × Bool) → Cslib.Logic.PL.CNF (V × Bool)
  | [], acc => [acc]
  | u :: us, acc =>
      orFan us (((u, false), false) :: acc) ++ orFan us (((u, true), false) :: acc)

/-- The `2 ^ (preds v).length` pebbling clauses encoding `(⋀_{u ∈ preds v} orVal u) → orVal v`. -/
@[expose] def vertexOrClauses {V : Type*} (preds : V → List V) (v : V) :
    Cslib.Logic.PL.CNF (V × Bool) :=
  orFan (preds v) [((v, false), true), ((v, true), true)]

/-- The two unit sink clauses encoding `¬ orVal sink`. -/
@[expose] def sinkOrClauses {V : Type*} (sink : V) : Cslib.Logic.PL.CNF (V × Bool) :=
  [[((sink, false), false)], [((sink, true), false)]]

/-- The `∨₂`-substituted pebbling contradiction for a vertex list `verts`, predecessor lists
`preds`, and target sink `sink`. -/
@[expose] def orPebblingCNF {V : Type*} (verts : List V) (preds : V → List V) (sink : V) :
    Cslib.Logic.PL.CNF (V × Bool) :=
  verts.flatMap (vertexOrClauses preds) ++ sinkOrClauses sink

/-- The `∨₂`-substituted pebbling contradiction on Cook's pyramid `Π_h`. -/
@[expose] def pyramidOrPebblingCNF (h : ℕ) :
    Cslib.Logic.PL.CNF (Cslib.Pebbling.PyramidVertex h × Bool) :=
  orPebblingCNF (Cslib.Pebbling.PyramidVertex.vertices h)
    (Cslib.Pebbling.PyramidVertex.preds h) (Cslib.Pebbling.PyramidVertex.top h)

end CanonicalDefs

/-! ### Clause Counts -/

/-- `orFan us acc` produces exactly `2 ^ us.length` clauses. -/
private theorem orFan_length {V : Type*} (us : List V) (acc : Clause (V × Bool)) :
    (orFan us acc).length = 2 ^ us.length := by
  induction us generalizing acc with
  | nil => rfl
  | cons u us ih => simp [orFan, ih, pow_succ, mul_two]

/-- `vertexOrClauses preds v` produces exactly `2 ^ (preds v).length` clauses. -/
private theorem vertexOrClauses_length {V : Type*} (preds : V → List V) (v : V) :
    (vertexOrClauses preds v).length = 2 ^ (preds v).length :=
  orFan_length (preds v) _

/-- Exact clause count of `orPebblingCNF verts preds sink`. -/
theorem orPebblingCNF_length {V : Type*} (verts : List V) (preds : V → List V) (sink : V) :
    (orPebblingCNF verts preds sink).length =
      (verts.map (fun v => 2 ^ (preds v).length)).sum + 2 := by
  simp [orPebblingCNF, sinkOrClauses, List.length_flatMap, vertexOrClauses_length]

/-! ### Clause Lengths and Width Bounds -/

/-- Membership characterization for `orFan (u :: us) acc`. -/
private theorem mem_orFan_cons {V : Type*} {u : V} {us : List V} {acc c : Clause (V × Bool)} :
    c ∈ orFan (u :: us) acc ↔ ∃ b : Bool, c ∈ orFan us (((u, b), false) :: acc) := by
  simp [orFan, Bool.exists_bool]

/-- Every clause in `orFan us acc` has length `us.length + acc.length`. -/
private theorem length_eq_of_mem_orFan {V : Type*} (us : List V) (acc : Clause (V × Bool))
    {c : Clause (V × Bool)} (hc : c ∈ orFan us acc) :
    c.length = us.length + acc.length := by
  induction us generalizing acc with
  | nil =>
    simpa only [List.length_nil, Nat.zero_add] using congrArg List.length (List.mem_singleton.1 hc)
  | cons u us ih =>
    obtain ⟨b, hb⟩ := mem_orFan_cons.1 hc
    have := ih _ hb
    simp only [List.length_cons] at this ⊢; omega

/-- Every clause in `vertexOrClauses preds v` has length `(preds v).length + 2`. -/
private theorem length_eq_of_mem_vertexOrClauses {V : Type*} (preds : V → List V) (v : V)
    {c : Clause (V × Bool)} (hc : c ∈ vertexOrClauses preds v) :
    c.length = (preds v).length + 2 :=
  length_eq_of_mem_orFan (preds v) _ hc

/-- Every clause in `orPebblingCNF verts preds sink` has width at most `d + 2` whenever every
listed vertex has at most `d` predecessors. -/
theorem width_le_of_mem_orPebblingCNF {V : Type*} [DecidableEq V]
    {verts : List V} {preds : V → List V} {sink : V} {d : ℕ}
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d)
    {c : Clause (V × Bool)} (hc : c ∈ orPebblingCNF verts preds sink) :
    c.width ≤ d + 2 := by
  have hle : c.width ≤ c.length := List.toFinset_card_le c
  simp only [orPebblingCNF, sinkOrClauses, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with ⟨v, hv, hcv⟩ | rfl | rfl
  · exact hle.trans
      ((length_eq_of_mem_vertexOrClauses preds v hcv).trans_le (Nat.add_le_add_right (hdeg v hv) 2))
  all_goals exact hle.trans (by simp)

/-! ### Semantics and Unsatisfiability -/

/-- Exact evaluation semantics of `orFan us acc`. -/
private theorem eval_orFan_eq_true_iff {V : Type*} (σ : V × Bool → Bool) :
    ∀ (us : List V) (acc : Clause (V × Bool)),
      CNF.eval σ (orFan us acc) = true ↔
        ((∀ u ∈ us, orVal σ u = true) → Clause.eval σ acc = true) := by
  intro us
  induction us with
  | nil => intro acc; simp [orFan]
  | cons u us ih =>
    intro acc
    simp only [orFan, CNF.eval_append, Bool.and_eq_true, ih, Clause.eval_cons, Literal.eval,
      Bool.or_eq_true, beq_false, Bool.not_eq_true', List.mem_cons, forall_eq_or_imp, orVal]
    cases σ (u, false) <;> cases σ (u, true) <;> cases Clause.eval σ acc <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, or_true, or_false, true_and, and_true,
        false_and, and_self, imp_true_iff, false_imp_iff]

/-- Exact evaluation semantics of `vertexOrClauses preds v`. -/
private theorem eval_vertexOrClauses_eq_true_iff {V : Type*} (σ : V × Bool → Bool)
    (preds : V → List V) (v : V) :
    CNF.eval σ (vertexOrClauses preds v) = true ↔
      ((∀ u ∈ preds v, orVal σ u = true) → orVal σ v = true) := by
  rw [vertexOrClauses, eval_orFan_eq_true_iff]
  simp only [orVal, Clause.eval_cons, Clause.eval_nil, Literal.eval, beq_true, Bool.or_false]

/-- Exact evaluation semantics of `sinkOrClauses sink`. -/
private theorem eval_sinkOrClauses_eq_true_iff {V : Type*} (σ : V × Bool → Bool) (sink : V) :
    CNF.eval σ (sinkOrClauses sink) = true ↔ orVal σ sink = false := by
  simp only [sinkOrClauses, orVal, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval, beq_false, Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff]

/-- Exact evaluation semantics of `orPebblingCNF verts preds sink`. -/
theorem eval_orPebblingCNF_eq_true_iff {V : Type*} (σ : V × Bool → Bool)
    (verts : List V) (preds : V → List V) (sink : V) :
    CNF.eval σ (orPebblingCNF verts preds sink) = true ↔
      (∀ v ∈ verts, (∀ u ∈ preds v, orVal σ u = true) → orVal σ v = true) ∧
        orVal σ sink = false := by
  rw [orPebblingCNF, CNF.eval_append, Bool.and_eq_true, eval_sinkOrClauses_eq_true_iff]
  refine and_congr_left fun _ => ?_
  simp only [CNF.eval_eq_true_iff, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h v hv =>
      (eval_vertexOrClauses_eq_true_iff σ preds v).1 ((CNF.eval_eq_true_iff σ _).2 (h · v hv)),
    fun h c v hv =>
      (CNF.eval_eq_true_iff σ _).1 ((eval_vertexOrClauses_eq_true_iff σ preds v).2 (h v hv)) c⟩

/-- A vertex list `verts` is topologically ordered for `preds` if every predecessor of a vertex
in `verts` appears strictly earlier in `verts`. -/
@[expose] def IsTopoOrdered {V : Type*} (verts : List V) (preds : V → List V) : Prop :=
  ∀ l₁ v l₂, verts = l₁ ++ v :: l₂ → ∀ u ∈ preds v, u ∈ l₁

/-- Any `orPebblingCNF` on a topologically ordered vertex list containing `sink` is
unsatisfiable. -/
theorem not_satisfiable_orPebblingCNF_of_topo {V : Type*}
    {verts : List V} {preds : V → List V} {sink : V}
    (htopo : IsTopoOrdered verts preds) (hsink : sink ∈ verts) :
    ¬ (orPebblingCNF verts preds sink).Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hverts, hsfalse⟩ := (eval_orPebblingCNF_eq_true_iff σ verts preds sink).1 hσ
  have hall : ∀ l₁ l₂, verts = l₁ ++ l₂ → ∀ v ∈ l₁, orVal σ v = true := fun l₁ => by
    induction l₁ using List.reverseRecOn with
    | nil => exact fun _ _ _ hv => (List.not_mem_nil hv).elim
    | append_singleton l₁ w ih =>
      intro l₂ hsplit v hv
      have hsplit' : verts = l₁ ++ w :: l₂ := List.append_assoc l₁ [w] l₂ ▸ hsplit
      exact (List.mem_append.1 hv).elim (ih (w :: l₂) hsplit' v) fun hv =>
        List.mem_singleton.1 hv ▸ hverts w (hsplit' ▸ List.mem_append_right l₁ List.mem_cons_self)
          fun u hu => ih (w :: l₂) hsplit' u (htopo l₁ w l₂ hsplit' u hu)
  exact Bool.noConfusion ((hall verts [] (List.append_nil _).symm sink hsink).symm.trans hsfalse)

/-! ### Cook's Pyramid `Π_h`: Predecessors, Vertex Enumeration, Clause Count, Width, and Unsat -/

/-- Every vertex of `Π_h` has at most `2` predecessors in `PyramidVertex.preds h`. -/
private theorem length_pyramidPreds_le_two (h : ℕ) (v : PyramidVertex h) :
    (PyramidVertex.preds h v).length ≤ 2 := by
  rw [PyramidVertex.length_preds]
  split_ifs <;> omega

/-- The level-`l` row inside `PyramidVertex.vertices h` is strictly ordered by level, so
`PyramidVertex.vertices h` is topologically ordered for `PyramidVertex.preds h`. -/
theorem isTopoOrdered_pyramidVertices (h : ℕ) :
    IsTopoOrdered (PyramidVertex.vertices h) (PyramidVertex.preds h) := by
  have hpair : List.Pairwise (fun a b : PyramidVertex h => a.level ≤ b.level)
      (PyramidVertex.vertices h) := by
    rw [PyramidVertex.vertices, List.pairwise_flatMap]
    refine ⟨fun _ _ => List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun _ _ _ _ _ => le_rfl),
      (List.pairwise_lt_range (n := h + 1)).imp fun hl _ ha _ hb =>
        let ⟨_, _, ha⟩ := List.mem_map.1 ha
        let ⟨_, _, hb⟩ := List.mem_map.1 hb
        ha ▸ hb ▸ hl.le⟩
  intro l₁ v l₂ hsplit u hu
  have hlt := (pyramid_adj.1 ((PyramidVertex.mem_preds_iff_adj h u v).1 hu)).1
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpair
  rcases (by
      simpa only [hsplit, List.mem_append, List.mem_cons] using PyramidVertex.mem_vertices h u) with
    hu₁ | rfl | hu₂
  · exact hu₁
  · omega
  · exact absurd (hpair.2.1.1 u hu₂) (by omega)

/-- Triangular sum identity `2 * ∑_{k < h} (h - k) = h * (h + 1)`. -/
private theorem sum_range_sub (h : ℕ) :
    2 * ((List.range h).map fun k => h - k).sum = h * (h + 1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [Function.comp_def, Nat.succ_sub_succ, Nat.sub_zero]
    linarith

/-- Doubled sum of any function of predecessor count over all vertices of Cook's pyramid `Π_h`. -/
private theorem two_mul_sum_map_pyramidVertices_preds (h : ℕ) (f : ℕ → ℕ) :
    2 * ((PyramidVertex.vertices h).map fun v => f (PyramidVertex.preds h v).length).sum =
      2 * (h + 1) * f 0 + (h ^ 2 + h) * f 2 := by
  have hrow (l : ℕ) : ((((List.range (h + 1 - l)).attach.map fun ⟨p, hp⟩ =>
      (⟨l, p, by have := List.mem_range.1 hp; omega⟩ : PyramidVertex h)).map
      fun v => f (PyramidVertex.preds h v).length)).sum =
        (h + 1 - l) * f (if l = 0 then 0 else 2) := by
    rw [List.map_congr_left (g := fun _ => f (if l = 0 then 0 else 2)) fun v hv => by
        obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.1 hv
        exact congrArg f (PyramidVertex.length_preds h _),
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_map, List.length_attach,
      List.length_range]
  rw [PyramidVertex.vertices, List.sum_map_flatMap, List.range_succ_eq_map, List.map_cons,
    List.sum_cons, hrow 0, List.map_map]
  simp only [Nat.sub_zero, ↓reduceIte, Function.comp_def, hrow, Nat.succ_ne_zero, Nat.succ_sub_succ]
  rw [List.sum_map_mul_right, mul_add, ← mul_assoc, ← mul_assoc, sum_range_sub]
  ring

/-- Exact clause count of `pyramidOrPebblingCNF h`: `2 * h ^ 2 + 3 * h + 3`. -/
theorem pyramidOrPebblingCNF_length (h : ℕ) :
    (pyramidOrPebblingCNF h).length = 2 * h ^ 2 + 3 * h + 3 := by
  have h2 := two_mul_sum_map_pyramidVertices_preds h (fun d => 2 ^ d)
  rw [pyramidOrPebblingCNF, orPebblingCNF_length]
  omega

/-- Every clause of `pyramidOrPebblingCNF h` has width at most `4`. -/
theorem width_le_four_pyramidOrPebblingCNF (h : ℕ)
    {c : Clause (PyramidVertex h × Bool)} (hc : c ∈ pyramidOrPebblingCNF h) :
    c.width ≤ 4 :=
  width_le_of_mem_orPebblingCNF (d := 2) (fun v _ => length_pyramidPreds_le_two h v) hc

/-- `pyramidOrPebblingCNF h` is unsatisfiable for every `h : ℕ`. -/
theorem not_satisfiable_pyramidOrPebblingCNF (h : ℕ) :
    ¬ (pyramidOrPebblingCNF h).Satisfiable :=
  not_satisfiable_orPebblingCNF_of_topo (isTopoOrdered_pyramidVertices h)
    (PyramidVertex.mem_vertices h (PyramidVertex.top h))

/-! ### Literal Membership and Exact Variable Counts -/

/-- Structural characterization of literals in any clause `c ∈ orFan us acc`:
every literal of `acc` belongs to `c`, every `u ∈ us` contributes a negative literal
`((u, b), false)` for some `b : Bool`, and no other literals occur in `c`. -/
private theorem mem_orFan_literals {V : Type*} (us : List V) (acc : Clause (V × Bool))
    {c : Clause (V × Bool)} (hc : c ∈ orFan us acc) :
    (∀ l ∈ acc, l ∈ c) ∧
    (∀ u ∈ us, ∃ b : Bool, ((u, b), false) ∈ c) ∧
    (∀ l ∈ c, l ∈ acc ∨ ∃ u ∈ us, ∃ b : Bool, l = ((u, b), false)) := by
  induction us generalizing acc with
  | nil =>
    exact (List.mem_singleton.1 hc) ▸
      ⟨fun _ => id, fun _ hu => (List.not_mem_nil hu).elim, fun _ => Or.inl⟩
  | cons u us ih =>
    obtain ⟨b, hb⟩ := mem_orFan_cons.1 hc
    obtain ⟨hacc, hus, hall⟩ := ih _ hb
    refine ⟨fun l hl => hacc l (List.mem_cons_of_mem _ hl),
      fun w hw => (List.mem_cons.1 hw).elim (fun h => h ▸ ⟨b, hacc _ List.mem_cons_self⟩) (hus w),
      fun l hl => (hall l hl).elim (fun h => (List.mem_cons.1 h).elim
        (fun h => Or.inr ⟨u, List.mem_cons_self, b, h⟩) Or.inl)
        fun ⟨w, hw, b', heq⟩ => Or.inr ⟨w, List.mem_cons_of_mem _ hw, b', heq⟩⟩

/-- `orFan us acc` is always nonempty. -/
private theorem orFan_nonempty {V : Type*} (us : List V) (acc : Clause (V × Bool)) :
    ∃ c, c ∈ orFan us acc :=
  List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (orFan_length us acc ▸ Nat.two_pow_pos _))

private theorem mem_vertexOrClauses_pos {V : Type*} {preds : V → List V} {v : V}
    {c : Cslib.Logic.PL.Clause (V × Bool)} (hc : c ∈ vertexOrClauses preds v) (b : Bool) :
    ((v, b), true) ∈ c :=
  (mem_orFan_literals _ _ hc).1 _ (by cases b <;> simp)

private theorem exists_neg_mem_of_mem_vertexOrClauses {V : Type*} {preds : V → List V} {v : V}
    {c : Cslib.Logic.PL.Clause (V × Bool)} (hc : c ∈ vertexOrClauses preds v)
    {u : V} (hu : u ∈ preds v) :
    ∃ b : Bool, ((u, b), false) ∈ c :=
  (mem_orFan_literals _ _ hc).2.1 u hu

/-- When `verts` is closed under `preds` and contains `sink`, the variables occurring in
`orPebblingCNF verts preds sink` are precisely `verts × Bool`. -/
theorem mem_vars_orPebblingCNF_iff {V : Type*}
    {verts : List V} {preds : V → List V} {sink : V}
    (hclosed : ∀ v ∈ verts, ∀ u ∈ preds v, u ∈ verts) (hsink : sink ∈ verts)
    (x : V × Bool) :
    x ∈ (orPebblingCNF verts preds sink).vars ↔ x.1 ∈ verts := by
  rcases x with ⟨v, b⟩
  refine CNF.mem_vars.trans ⟨fun ⟨c, hc, _, hmem⟩ => ?_, fun hv => ?_⟩
  · simp only [orPebblingCNF, sinkOrClauses, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with ⟨w, hw, hcw⟩ | rfl | rfl
    · rcases (mem_orFan_literals _ _ hcw).2.2 _ hmem with hacc | ⟨u, hu, _, heq⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hacc
        rcases hacc with ⟨⟨rfl, _⟩, _⟩ | ⟨⟨rfl, _⟩, _⟩ <;> exact hw
      · exact (Prod.mk.inj (Prod.mk.inj heq).1).1 ▸ hclosed w hw u hu
    all_goals exact (Prod.mk.inj (Prod.mk.inj (List.mem_singleton.1 hmem)).1).1 ▸ hsink
  · obtain ⟨c, hc⟩ := orFan_nonempty (preds v) [((v, false), true), ((v, true), true)]
    exact ⟨c, List.mem_append_left _ (List.mem_flatMap.2 ⟨v, hv, hc⟩), true,
      mem_vertexOrClauses_pos hc b⟩

/-- Exact variable count of `orPebblingCNF verts preds sink` when `verts` has no duplicates,
is closed under `preds`, and contains `sink`. -/
theorem card_vars_orPebblingCNF {V : Type*} [DecidableEq V]
    {verts : List V} {preds : V → List V} {sink : V}
    (hnodup : verts.Nodup)
    (hclosed : ∀ v ∈ verts, ∀ u ∈ preds v, u ∈ verts) (hsink : sink ∈ verts) :
    (orPebblingCNF verts preds sink).vars.toFinset.card = 2 * verts.length := by
  rw [show (orPebblingCNF verts preds sink).vars.toFinset =
        verts.toFinset ×ˢ (Finset.univ : Finset Bool)
      from Finset.ext fun x => by
        simpa only [List.mem_toFinset, Finset.mem_product, Finset.mem_univ, and_true] using
          mem_vars_orPebblingCNF_iff hclosed hsink x,
    Finset.card_product, Finset.card_univ, Fintype.card_bool, List.toFinset_card_of_nodup hnodup,
    mul_comm]

/-- `pyramidOrPebblingCNF h` has exactly `(h + 1) * (h + 2)` variables. -/
theorem card_vars_pyramidOrPebblingCNF (h : ℕ) :
    (pyramidOrPebblingCNF h).vars.toFinset.card = (h + 1) * (h + 2) := by
  rw [pyramidOrPebblingCNF, card_vars_orPebblingCNF (PyramidVertex.nodup_vertices h)
      (fun _ _ u _ => PyramidVertex.mem_vertices h u) (PyramidVertex.mem_vertices h _),
    PyramidVertex.length_vertices]
  obtain ⟨k, hk⟩ := show Even ((h + 1) * (h + 2)) by
    simpa [Nat.add_assoc] using Nat.even_mul_succ_self (h + 1)
  omega

section GeneralUpper

variable {V : Type*} [DecidableEq V]

private theorem width_cons_le (x : Literal (V × Bool)) (acc : Clause (V × Bool)) :
    Clause.width (x :: acc) ≤ acc.width + 1 :=
  Clause.width_le_width_add_one (fun _ hl => (List.mem_cons.1 hl).symm)

/-- Single-pivot resolution step: given `c₁ ⊆ (x, true) :: target` with `(x, true) ∈ c₁`
and `c₂ ⊆ (x, false) :: target`, append at most one resolution line of width `≤ target.width`
to derive a subclause of `target`. -/
private theorem elim_pos_lit_of_rec {φ : CNF (V × Bool)} {ls : List (Clause (V × Bool))}
    {c target₀ target : Clause (V × Bool)} {x : V × Bool} {B W : ℕ}
    (hproof : φ.IsProof ls) (hc_mem : c ∈ ls)
    (hc_sub : ∀ l ∈ c, l ∈ target ∨ l = (x, true))
    (htarget : ∀ l ∈ target₀, l ∈ target)
    (hrec : ∃ ls₀ : List (Clause (V × Bool)),
      φ.IsProof (ls₀ ++ ls) ∧
      (∃ c₀ ∈ ls₀ ++ ls, ∀ l ∈ c₀, l ∈ (x, false) :: target₀) ∧
      ls₀.length ≤ B ∧ (∀ d ∈ ls₀, d.width ≤ W)) :
    ∃ ls' : List (Clause (V × Bool)),
      φ.IsProof (ls' ++ ls) ∧
      (∃ r ∈ ls' ++ ls, ∀ l ∈ r, l ∈ target) ∧
      ls'.length ≤ B + 1 ∧ (∀ d ∈ ls', d.width ≤ max target.width W) := by
  by_cases hx : (x, true) ∈ c
  · obtain ⟨ls₀, hp₀, ⟨c₀, hc₀, hc₀_sub⟩, hlen₀, hw₀⟩ := hrec
    by_cases hx' : (x, false) ∈ c₀
    · have hr : ∀ l ∈ c.resolvent c₀ x, l ∈ target := fun l hl =>
        (Clause.mem_resolvent.1 hl).elim (fun ⟨h, hne⟩ => (hc_sub l h).resolve_right hne)
          fun ⟨h, hne⟩ => (List.mem_cons.1 (hc₀_sub l h)).elim (fun he => (hne he).elim) (htarget l)
      exact ⟨c.resolvent c₀ x :: ls₀,
        CNF.IsProof.resolvent x hp₀ (List.mem_append_right ls₀ hc_mem) hc₀ hx hx',
        ⟨_, List.mem_cons_self, hr⟩, by simp only [List.length_cons]; omega, fun d hd =>
        (List.mem_cons.1 hd).elim (fun h => h ▸ (Clause.width_le_width hr).trans (le_max_left _ _))
          fun h => (hw₀ d h).trans (le_max_right _ _)⟩
    · exact ⟨ls₀, hp₀, ⟨c₀, hc₀, fun l hl => (List.mem_cons.1 (hc₀_sub l hl)).elim
          (fun h => (hx' (h ▸ hl)).elim) (htarget l)⟩, by omega,
        fun d hd => (hw₀ d hd).trans (le_max_right _ _)⟩
  · exact ⟨[], hproof, ⟨c, hc_mem, fun l hl => (hc_sub l hl).resolve_right fun h => hx (h ▸ hl)⟩,
      Nat.zero_le _, by simp⟩

/-- Eliminate a positive `∨₂`-gadget clause `cu ⊆ [((u, false), true), ((u, true), true)]` against
extensions deriving subclauses of `((u, false), false) :: acc` and `((u, true), false) :: acc`. -/
private theorem elim_or_gadget {φ : CNF (V × Bool)} {ls : List (Clause (V × Bool))}
    {cu acc : Clause (V × Bool)} {u : V} {B W : ℕ}
    (hproof : φ.IsProof ls) (hcu_mem : cu ∈ ls)
    (hcu_sub : ∀ l ∈ cu, l = ((u, false), true) ∨ l = ((u, true), true))
    (h₀ : ∃ ls₀, φ.IsProof (ls₀ ++ ls) ∧
      (∃ c ∈ ls₀ ++ ls, ∀ l ∈ c, l ∈ ((u, false), false) :: acc) ∧
      ls₀.length ≤ B ∧ ∀ d ∈ ls₀, d.width ≤ W)
    (h₁ : ∀ ls₁, φ.IsProof (ls₁ ++ ls) →
      ∃ ls₂, φ.IsProof (ls₂ ++ (ls₁ ++ ls)) ∧
      (∃ c ∈ ls₂ ++ (ls₁ ++ ls), ∀ l ∈ c, l ∈ ((u, true), false) :: acc) ∧
      ls₂.length ≤ B ∧ ∀ d ∈ ls₂, d.width ≤ W) :
    ∃ ls', φ.IsProof (ls' ++ ls) ∧ (∃ r ∈ ls' ++ ls, ∀ l ∈ r, l ∈ acc) ∧
      ls'.length ≤ 2 * B + 2 ∧ ∀ d ∈ ls', d.width ≤ max (acc.width + 1) W := by
  obtain ⟨ls₁, hp₁, ⟨r₁, hr₁, hr₁_sub⟩, hlen₁, hw₁⟩ :=
    elim_pos_lit_of_rec (target := ((u, true), true) :: acc) hproof hcu_mem
      (fun l hl => (hcu_sub l hl).elim Or.inr fun h => Or.inl (h ▸ List.mem_cons_self))
      (fun _ => List.mem_cons_of_mem _) h₀
  obtain ⟨ls₂, hp₂, ⟨r₂, hr₂, hr₂_sub⟩, hlen₂, hw₂⟩ :=
    elim_pos_lit_of_rec hp₁ hr₁ (fun l hl => (List.mem_cons.1 (hr₁_sub l hl)).symm)
      (fun _ => id) (h₁ ls₁ hp₁)
  have hwt := width_cons_le ((u, true), true) acc
  refine ⟨ls₂ ++ ls₁, by simpa only [List.append_assoc] using hp₂,
    ⟨r₂, by simpa only [List.append_assoc] using hr₂, hr₂_sub⟩,
    by simp only [List.length_append]; omega, fun c hc => ?_⟩
  rcases List.mem_append.1 hc with hc₂ | hc₁ <;> [have := hw₂ c hc₂; have := hw₁ c hc₁] <;> omega

/-- Inductive general Resolution elimination of `us` from `orFan us acc`.
Given an existing proof `ls` containing a subclause of `[((u, false), true), ((u, true), true)]`
for every `u ∈ us`, extends `ls` by at most `3 * 2 ^ us.length - 2` lines, each of width at most
`us.length + acc.width`, to derive a subclause of `acc`. -/
private theorem eliminate_orFan {φ : CNF (V × Bool)} :
    ∀ (us : List V) (acc : Clause (V × Bool)) (ls : List (Clause (V × Bool))),
      φ.IsProof ls →
      (∀ c ∈ orFan us acc, c ∈ φ) →
      (∀ u ∈ us, ∃ c ∈ ls, ∀ l ∈ c, l = ((u, false), true) ∨ l = ((u, true), true)) →
      ∃ ls' : List (Clause (V × Bool)),
        φ.IsProof (ls' ++ ls) ∧
        (∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ acc) ∧
        ls'.length ≤ 3 * 2 ^ us.length - 2 ∧
        (∀ c ∈ ls', c.width ≤ us.length + acc.width)
  | [], acc, ls, hproof, hfan, _ =>
    ⟨[acc], CNF.IsProof.mem hproof (hfan acc (by simp [orFan])),
      ⟨acc, List.mem_cons_self, fun _ => id⟩, by simp,
      fun c hc => by simp [List.mem_singleton.1 hc]⟩
  | u :: us, acc, ls, hproof, hfan, hpred => by
    obtain ⟨cu, hcu_mem, hcu_sub⟩ := hpred u List.mem_cons_self
    have hbranch (b : Bool) (ls₁ : List _) (hp₁ : φ.IsProof (ls₁ ++ ls)) :=
      (eliminate_orFan us (((u, b), false) :: acc) (ls₁ ++ ls) hp₁
        (fun c hc => hfan c (match b, hc with
          | false, hc => List.mem_append_left _ hc
          | true, hc => List.mem_append_right _ hc))
        (fun w hw => (hpred w (List.mem_cons_of_mem u hw)).imp fun _ ⟨hm, hs⟩ =>
          ⟨List.mem_append_right ls₁ hm, hs⟩)).imp fun _ ⟨hp', hr', hl', hw'⟩ =>
        And.intro hp' (And.intro hr' (And.intro hl' fun d hd =>
          (hw' d hd).trans (Nat.add_le_add_left (width_cons_le _ _) _)))
    obtain ⟨ls', hp', hr', hlen', hw'⟩ := elim_or_gadget (B := 3 * 2 ^ us.length - 2)
      (W := us.length + (acc.width + 1)) hproof hcu_mem hcu_sub
      (hbranch false [] hproof) (hbranch true)
    exact ⟨ls', hp', hr', by
        have := Nat.one_le_two_pow (n := us.length)
        simp only [List.length_cons, pow_succ]
        omega,
      fun c hc => (hw' c hc).trans (by simp only [List.length_cons]; omega)⟩

/-- Derive a subclause of `[((v, false), true), ((v, true), true)]` for every `v ∈ verts`
along a topologically ordered vertex list `verts`. -/
private theorem derive_all_vertices {φ : CNF (V × Bool)} (preds : V → List V) (d : ℕ) :
    ∀ (verts : List V),
      (∀ v ∈ verts, ∀ c ∈ vertexOrClauses preds v, c ∈ φ) →
      IsTopoOrdered verts preds →
      (∀ v ∈ verts, (preds v).length ≤ d) →
      ∃ ls : List (Clause (V × Bool)),
        φ.IsProof ls ∧
        (∀ v ∈ verts, ∃ c ∈ ls, ∀ l ∈ c, l = ((v, false), true) ∨ l = ((v, true), true)) ∧
        ls.length ≤ (verts.map fun v => 3 * 2 ^ (preds v).length - 2).sum ∧
        (∀ c ∈ ls, c.width ≤ d + 2) := by
  intro verts
  induction verts using List.reverseRecOn with
  | nil => exact fun _ _ _ => ⟨[], CNF.IsProof.nil, by simp, by simp, by simp⟩
  | append_singleton xs v ih =>
    intro hclauses htopo hdeg
    obtain ⟨ls, hproof, hderived, hlen, hw⟩ := ih
      (fun w hw => hclauses w (List.mem_append_left [v] hw))
      (fun l₁ w l₂ hxs => htopo l₁ w (l₂ ++ [v]) (by rw [hxs, List.append_assoc, List.cons_append]))
      (fun w hw => hdeg w (List.mem_append_left [v] hw))
    obtain ⟨ls', hproof', ⟨cv, hcv_mem, hcv_sub⟩, hlen', hw'⟩ :=
      eliminate_orFan (preds v) [((v, false), true), ((v, true), true)] ls hproof
        (hclauses v (List.mem_append_right xs List.mem_cons_self))
        (fun u hu => hderived u (htopo xs v [] rfl u hu))
    exact ⟨ls' ++ ls, hproof', fun w hw_mem => (List.mem_append.1 hw_mem).elim
        (fun h => (hderived w h).imp fun _ ⟨hm, hs⟩ => ⟨List.mem_append_right ls' hm, hs⟩)
        (fun h => List.mem_singleton.1 h ▸ ⟨cv, hcv_mem, fun l hl => by
          simpa only [List.mem_cons, List.not_mem_nil, or_false] using hcv_sub l hl⟩),
      by simp only [List.length_append, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]; omega,
      fun c hc => (List.mem_append.1 hc).elim
        (fun hc' => (hw' c hc').trans (Nat.add_le_add
          (hdeg v (List.mem_append_right xs List.mem_cons_self)) (List.toFinset_card_le _)))
        (hw c)⟩

/-- Explicit simultaneous size-and-width general Resolution refutation of `orPebblingCNF` on any
topologically ordered vertex list `verts` containing `sink`. -/
theorem exists_refutation_orPebblingCNF (verts : List V) (preds : V → List V) (sink : V) (d : ℕ)
    (htopo : IsTopoOrdered verts preds)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    ∃ ls : List (Clause (V × Bool)),
      (orPebblingCNF verts preds sink).IsProof ls ∧
      [] ∈ ls ∧
      ls.length ≤ (verts.map fun v => 3 * 2 ^ (preds v).length - 2).sum + 4 ∧
      (∀ c ∈ ls, c.width ≤ d + 2) := by
  obtain ⟨ls, hproof, hderived, hlen, hw⟩ := derive_all_vertices preds d verts
    (fun v hv c hc => List.mem_append_left _ (List.mem_flatMap.2 ⟨v, hv, hc⟩)) htopo hdeg
  obtain ⟨cs, hcs_mem, hcs_sub⟩ := hderived sink hsink
  have hunit {ls₀ : List (Clause (V × Bool))} (b : Bool)
      (hp : (orPebblingCNF verts preds sink).IsProof ls₀) :
      ∃ ls', (orPebblingCNF verts preds sink).IsProof (ls' ++ ls₀) ∧
        (∃ c ∈ ls' ++ ls₀, ∀ l ∈ c, l ∈ [((sink, b), false)]) ∧
        ls'.length ≤ 1 ∧ ∀ c ∈ ls', c.width ≤ 1 :=
    ⟨[[((sink, b), false)]],
      CNF.IsProof.mem hp (List.mem_append_right _ (by cases b <;> simp [sinkOrClauses])),
      ⟨_, List.mem_cons_self, fun _ => id⟩, le_rfl,
      fun c hc => by simp [List.mem_singleton.1 hc, Clause.width]⟩
  obtain ⟨ls', hproof', ⟨r, hr, hr_sub⟩, hlen', hw'⟩ :=
    elim_or_gadget (acc := []) hproof hcs_mem hcs_sub (hunit false hproof) (fun _ => hunit true)
  obtain rfl : r = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hr_sub l hl)
  exact ⟨ls' ++ ls, hproof', hr, by simp only [List.length_append]; omega, fun c hc =>
    (List.mem_append.1 hc).elim (fun hc' => (hw' c hc').trans (by simp [Clause.width])) (hw c)⟩

private theorem sum_orPebbling_cost_le {V : Type*} (verts : List V) (preds : V → List V) (d : ℕ)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (verts.map fun v => 3 * 2 ^ (preds v).length - 2).sum ≤ (3 * 2 ^ d - 2) * verts.length :=
  (List.sum_le_length_nsmul (verts.map fun v => 3 * 2 ^ (preds v).length - 2) (3 * 2 ^ d - 2)
    fun x hx => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (hdeg v hv)
      omega).trans_eq (by simp [mul_comm])

/-- Linear-size general Resolution upper bound for `orPebblingCNF` on a topologically ordered
bounded-indegree DAG. -/
theorem refutableInSize_orPebblingCNF (verts : List V) (preds : V → List V) (sink : V) (d : ℕ)
    (htopo : IsTopoOrdered verts preds)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (orPebblingCNF verts preds sink).RefutableInSize ((3 * 2 ^ d - 2) * verts.length + 4) :=
  let ⟨ls, hp, hnil, hlen, _⟩ :=
    exists_refutation_orPebblingCNF verts preds sink d htopo hsink hdeg
  ⟨ls, hp, hnil, hlen.trans (Nat.add_le_add_right (sum_orPebbling_cost_le verts preds d hdeg) 4)⟩

/-- Constant-width general Resolution upper bound for `orPebblingCNF` on a topologically ordered
bounded-indegree DAG. -/
theorem refutableInWidth_orPebblingCNF (verts : List V) (preds : V → List V) (sink : V) (d : ℕ)
    (htopo : IsTopoOrdered verts preds)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (orPebblingCNF verts preds sink).RefutableInWidth (d + 2) :=
  let ⟨ls, hproof, hnil, _, hw⟩ :=
    exists_refutation_orPebblingCNF verts preds sink d htopo hsink hdeg
  ⟨ls, hproof, hnil, hw⟩

end GeneralUpper

section PyramidUpper

/-- Explicit simultaneous size-and-width general Resolution refutation of `pyramidOrPebblingCNF h`:
at most `5 * h ^ 2 + 6 * h + 5` lines, every clause of width at most `4`. -/
theorem exists_refutation_pyramidOrPebblingCNF (h : ℕ) :
    ∃ ls : List (Clause (PyramidVertex h × Bool)),
      (pyramidOrPebblingCNF h).IsProof ls ∧
      [] ∈ ls ∧
      ls.length ≤ 5 * h ^ 2 + 6 * h + 5 ∧
      (∀ c ∈ ls, c.width ≤ 4) := by
  obtain ⟨ls, hproof, hnil, hlen, hw⟩ :=
    exists_refutation_orPebblingCNF (PyramidVertex.vertices h) (PyramidVertex.preds h)
      (PyramidVertex.top h) 2 (isTopoOrdered_pyramidVertices h)
      (PyramidVertex.mem_vertices h (PyramidVertex.top h))
      (fun v _ => length_pyramidPreds_le_two h v)
  have h2 := two_mul_sum_map_pyramidVertices_preds h (fun d => 3 * 2 ^ d - 2)
  exact ⟨ls, hproof, hnil, by omega, hw⟩

/-- Linear-size general Resolution upper bound for `pyramidOrPebblingCNF h`. -/
theorem refutableInSize_pyramidOrPebblingCNF (h : ℕ) :
    (pyramidOrPebblingCNF h).RefutableInSize (5 * h ^ 2 + 6 * h + 5) :=
  let ⟨ls, hproof, hnil, hlen, _⟩ := exists_refutation_pyramidOrPebblingCNF h
  ⟨ls, hproof, hnil, hlen⟩

/-- Constant-width (width `4`) general Resolution upper bound for `pyramidOrPebblingCNF h`. -/
theorem refutableInWidth_pyramidOrPebblingCNF (h : ℕ) :
    (pyramidOrPebblingCNF h).RefutableInWidth 4 :=
  let ⟨ls, hproof, hnil, _, hw⟩ := exists_refutation_pyramidOrPebblingCNF h
  ⟨ls, hproof, hnil, hw⟩

end PyramidUpper

private def Consistent {V : Type*} (P : Finset V) (bitOf : V → Bool) (F : Finset V)
    (σ : V × Bool → Bool) : Prop :=
  (∀ u ∈ P, σ (u, bitOf u) = true ∧ σ (u, !(bitOf u)) = false) ∧
  (∀ v ∈ F, σ (v, false) = false ∧ σ (v, true) = false)

private theorem Consistent.eval_mem_P {V : Type*} {P F : Finset V} {bitOf : V → Bool}
    {σ : V × Bool → Bool} (hσ : Consistent P bitOf F σ) {u : V} (hu : u ∈ P) (b : Bool) :
    σ (u, b) = (b == bitOf u) := by
  have ⟨ht, hf⟩ := hσ.1 u hu
  cases b <;> cases h : bitOf u <;> simp_all

private theorem Consistent.eval_mem_F {V : Type*} {P F : Finset V} {bitOf : V → Bool}
    {σ : V × Bool → Bool} (hσ : Consistent P bitOf F σ) {v : V} (hv : v ∈ F) (b : Bool) :
    σ (v, b) = false := by
  cases b <;> [exact (hσ.2 v hv).1; exact (hσ.2 v hv).2]

private def defaultAssign {V : Type*} [DecidableEq V]
    (P : Finset V) (bitOf : V → Bool) : V × Bool → Bool
  | (v, b) => decide (v ∈ P ∧ b = bitOf v)

private theorem consistent_defaultAssign {V : Type*} [DecidableEq V]
    {P F : Finset V} (bitOf : V → Bool) (hdisj : Disjoint P F) :
    Consistent P bitOf F (defaultAssign P bitOf) :=
  ⟨fun u hu => ⟨by simp [defaultAssign, hu], by cases h : bitOf u <;> simp [defaultAssign, h]⟩,
   fun v hv => by simp [defaultAssign, Finset.disjoint_right.1 hdisj hv]⟩

private theorem consistent_update_of_not_mem {V : Type*} [DecidableEq V]
    {P F : Finset V} {bitOf : V → Bool} {σ : V × Bool → Bool}
    (hσ : Consistent P bitOf F σ) {v : V} (hvP : v ∉ P) (hvF : v ∉ F) (a b : Bool) :
    Consistent P bitOf F (Function.update σ (v, a) b) := by
  have hne {u : V} (hu : u ≠ v) (c : Bool) : Function.update σ (v, a) b (u, c) = σ (u, c) :=
    Function.update_of_ne (fun h => hu (congrArg Prod.fst h)) b σ
  exact ⟨fun u hu => by simpa only [hne (ne_of_mem_of_not_mem hu hvP)] using hσ.1 u hu,
    fun w hw => by simpa only [hne (ne_of_mem_of_not_mem hw hvF)] using hσ.2 w hw⟩

/-- Leaf case of the black-pebbling simulation: a leaf clause falsified by every consistent
assignment must be a vertex clause for some `v ∈ F` whose predecessors all lie in `P`, so placing
a single pebble on `v` succeeds within budget `P.card + 1`. -/
private theorem blackPebble_step_of_leaf {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    (c : Clause (V × Bool)) {P F : Finset V} {bitOf : V → Bool}
    (hdisj : Disjoint P F) (hsink : sink ∈ F)
    (ht : ∀ σ, Consistent P bitOf F σ →
      c ∈ orPebblingCNF verts preds sink ∧ c.eval σ = false) :
    ∃ ms C,
      (blackPebbleGame G (P.card + (DecisionTree.leaf c :
        DecisionTree (V × Bool) (Clause (V × Bool))).rank + 1)).MTr P ms C ∧
      P ⊆ C ∧ ∃ x ∈ F, x ∈ C := by
  let σ₀ := defaultAssign P bitOf
  have hσ₀ := consistent_defaultAssign bitOf hdisj
  obtain ⟨hc_mem, hc_false⟩ := ht σ₀ hσ₀
  simp only [orPebblingCNF, sinkOrClauses, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hc_mem
  rcases hc_mem with ⟨v, _, hcv⟩ | rfl | rfl
  · have hpos {σ} (hσ : Consistent P bitOf F σ) a : σ (v, a) = false :=
      (Clause.eval_eq_false_iff σ c).1 (ht σ hσ).2 _ (mem_vertexOrClauses_pos hcv a)
    have hvF : v ∈ F := Classical.byContradiction fun hvF =>
      if hvP : v ∈ P then Bool.noConfusion ((hσ₀.1 v hvP).1.symm.trans (hpos hσ₀ _))
      else Bool.noConfusion ((Function.update_self (v, false) true σ₀).symm.trans
        (hpos (consistent_update_of_not_mem hσ₀ hvP hvF false true) false))
    have hpredP : ∀ u, G.Adj u v → u ∈ P := fun u huv => Classical.byContradiction fun huP =>
      let ⟨_, ha⟩ := exists_neg_mem_of_mem_vertexOrClauses hcv (hpreds u v huv)
      by simpa [σ₀, defaultAssign, huP] using (Clause.eval_eq_false_iff σ₀ c).1 hc_false _ ha
    exact ⟨[Move.place v], insert v P, LTS.MTr.stepL (blackPebbleGame_tr.2 ⟨BlackStep.place hpredP,
        (Finset.card_insert_le v P).trans (by rw [DecisionTree.rank_leaf])⟩) LTS.MTr.refl,
      Finset.subset_insert v P, v, hvF, Finset.mem_insert_self v P⟩
  all_goals
    exact Bool.noConfusion ((hσ₀.eval_mem_F hsink _).symm.trans
      ((Clause.eval_eq_false_iff σ₀ _).1 hc_false _ List.mem_cons_self))

/-- After reaching a configuration `C₁` containing `P' = insert v P` from `P`, clear `C₁ \ P'`
and descend into the chosen child (`t₁` when `chooseOne`, `t₀` otherwise) whose pebbled budget fits
within the parent budget. -/
private theorem blackPebble_descend_after_pebble {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    {v : V} {b : Bool} {t₀ t₁ : DecisionTree (V × Bool) (Clause (V × Bool))} (chooseOne : Bool)
    {P F C₁ : Finset V} {bitOf : V → Bool} {ms₁ : List (Move V)}
    (hdisj : Disjoint P F) (hsink : sink ∈ F) (hvP : v ∉ P) (hvF : v ∉ F)
    (hmtr₁' : (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr
      P ms₁ C₁)
    (hPC₁ : P ⊆ C₁) (hv_C₁ : v ∈ C₁)
    (hbud : (insert v P).card + (if chooseOne then t₁ else t₀).rank + 1 ≤
      P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)
    (ht : ∀ σ, Consistent P bitOf F σ →
      (DecisionTree.node (v, b) t₀ t₁).eval σ ∈ orPebblingCNF verts preds sink ∧
        ((DecisionTree.node (v, b) t₀ t₁).eval σ).eval σ = false)
    (ihSub : ∀ P' F' bitOf', Disjoint P' F' → sink ∈ F' →
      (∀ σ, Consistent P' bitOf' F' σ →
        (if chooseOne then t₁ else t₀).eval σ ∈ orPebblingCNF verts preds sink ∧
          ((if chooseOne then t₁ else t₀).eval σ).eval σ = false) →
      ∃ ms C, (blackPebbleGame G (P'.card + (if chooseOne then t₁ else t₀).rank + 1)).MTr P' ms C ∧
        P' ⊆ C ∧ ∃ x ∈ F', x ∈ C) :
    ∃ ms C,
      (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr P ms C ∧
      P ⊆ C ∧ ∃ x ∈ F, x ∈ C := by
  let P' : Finset V := insert v P
  obtain ⟨ms₂, hmtr₂⟩ := exists_blackPebbleGame_mTr_sdiff (G := G)
    (card_le_of_blackPebbleGame_mTr hmtr₁' (by omega)) (C₁ \ P')
  rw [Finset.sdiff_sdiff_eq_self (Finset.insert_subset_iff.2 ⟨hv_C₁, hPC₁⟩)] at hmtr₂
  obtain ⟨ms₃, C₃, hmtr₃, hP'C₃, hx₃⟩ :=
    ihSub P' F (Function.update bitOf v (if chooseOne then b else !b))
    (Finset.disjoint_insert_left.2 ⟨hvF, hdisj⟩) hsink fun σ hσ => by
      cases chooseOne <;>
        simpa [DecisionTree.eval_node, hσ.eval_mem_P (Finset.mem_insert_self v P) b,
          Function.update_self] using
          ht σ ⟨fun u hu => by
            simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hu hvP) _ bitOf] using
              hσ.1 u (Finset.mem_insert_of_mem hu), hσ.2⟩
  exact ⟨(ms₁ ++ ms₂) ++ ms₃, C₃,
    LTS.MTr.comp _ (LTS.MTr.comp _ hmtr₁' hmtr₂) (blackPebbleGame_mTr_mono hbud hmtr₃),
    (Finset.subset_insert v P).trans hP'C₃, hx₃⟩

/-- Unseen-vertex branch (`v ∉ P`, `v ∉ F`) of the black-pebbling simulation: first pebble into
`insert v F` along `t₀`; if `v` is reached, keep a pebble on `v` and descend into the lower-rank
child. -/
private theorem blackPebble_step_of_node_unseen {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    {v : V} {b : Bool} {t₀ t₁ : DecisionTree (V × Bool) (Clause (V × Bool))}
    {P F : Finset V} {bitOf : V → Bool}
    (hdisj : Disjoint P F) (hsink : sink ∈ F) (hvP : v ∉ P) (hvF : v ∉ F)
    (ht : ∀ σ, Consistent P bitOf F σ →
      (DecisionTree.node (v, b) t₀ t₁).eval σ ∈ orPebblingCNF verts preds sink ∧
        ((DecisionTree.node (v, b) t₀ t₁).eval σ).eval σ = false)
    (ih₀ : ∀ P' F' bitOf', Disjoint P' F' → sink ∈ F' →
      (∀ σ, Consistent P' bitOf' F' σ →
        t₀.eval σ ∈ orPebblingCNF verts preds sink ∧ (t₀.eval σ).eval σ = false) →
      ∃ ms C, (blackPebbleGame G (P'.card + t₀.rank + 1)).MTr P' ms C ∧
        P' ⊆ C ∧ ∃ x ∈ F', x ∈ C)
    (ih₁ : ∀ P' F' bitOf', Disjoint P' F' → sink ∈ F' →
      (∀ σ, Consistent P' bitOf' F' σ →
        t₁.eval σ ∈ orPebblingCNF verts preds sink ∧ (t₁.eval σ).eval σ = false) →
      ∃ ms C, (blackPebbleGame G (P'.card + t₁.rank + 1)).MTr P' ms C ∧
        P' ⊆ C ∧ ∃ x ∈ F', x ∈ C) :
    ∃ ms C,
      (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr P ms C ∧
      P ⊆ C ∧ ∃ x ∈ F, x ∈ C := by
  have hrank_eq := DecisionTree.rank_node (v, b) t₀ t₁
  obtain ⟨ms₁, C₁, hmtr₁, hPC₁, x₁, hx₁_mem, hx₁_C₁⟩ :=
    ih₀ P (insert v F) bitOf (Finset.disjoint_insert_right.2 ⟨hvP, hdisj⟩)
      (Finset.mem_insert_of_mem hsink) fun σ hσ => by
        simpa [DecisionTree.eval_node, hσ.eval_mem_F (Finset.mem_insert_self v F) b] using
          ht σ ⟨hσ.1, fun w hw => hσ.2 w (Finset.mem_insert_of_mem hw)⟩
  have hmtr₁' := blackPebbleGame_mTr_mono (by
    rw [hrank_eq]
    split_ifs <;> omega : P.card + t₀.rank + 1 ≤
      P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1) hmtr₁
  rcases Finset.mem_insert.1 hx₁_mem with rfl | hx₁F
  · have hP'_card := Finset.card_insert_of_notMem hvP
    by_cases hlt : t₀.rank < t₁.rank
    · exact blackPebble_descend_after_pebble false hdisj hsink hvP hvF hmtr₁' hPC₁ hx₁_C₁ (by
        simp only [hP'_card, hrank_eq, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega) ht ih₀
    · exact blackPebble_descend_after_pebble true hdisj hsink hvP hvF hmtr₁' hPC₁ hx₁_C₁ (by
        simp only [hP'_card, hrank_eq, ↓reduceIte]
        split_ifs <;> omega) ht ih₁
  · exact ⟨ms₁, C₁, hmtr₁', hPC₁, x₁, hx₁F, hx₁_C₁⟩

private theorem exists_blackPebbleGame_mTr_of_consistent
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    (t : DecisionTree (V × Bool) (Clause (V × Bool))) :
    ∀ (P F : Finset V) (bitOf : V → Bool),
      Disjoint P F →
      sink ∈ F →
      (∀ σ, Consistent P bitOf F σ →
        t.eval σ ∈ orPebblingCNF verts preds sink ∧ (t.eval σ).eval σ = false) →
      ∃ ms C,
        (blackPebbleGame G (P.card + t.rank + 1)).MTr P ms C ∧
        P ⊆ C ∧
        ∃ x ∈ F, x ∈ C := by
  induction t with
  | leaf c =>
    exact fun P F bitOf hdisj hsink ht => blackPebble_step_of_leaf hpreds c hdisj hsink
      fun σ hσ => by simpa only [DecisionTree.eval_leaf] using ht σ hσ
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨v, b⟩
    intro P F bitOf hdisj hsink ht
    have hrank_eq := DecisionTree.rank_node (v, b) t₀ t₁
    let Goal r := ∃ ms C, (blackPebbleGame G (P.card + r + 1)).MTr P ms C ∧ P ⊆ C ∧ ∃ x ∈ F, x ∈ C
    have descend (c : Bool) (hval : ∀ σ, Consistent P bitOf F σ → σ (v, b) = c) :
        Goal (DecisionTree.node (v, b) t₀ t₁).rank := by
      have hmono {r} (hr : r ≤ (DecisionTree.node (v, b) t₀ t₁).rank) :
          Goal r → Goal (DecisionTree.node (v, b) t₀ t₁).rank :=
        fun ⟨ms, C, hmtr, hPC, hx⟩ => ⟨ms, C, blackPebbleGame_mTr_mono (by omega) hmtr, hPC, hx⟩
      cases c
      · exact hmono (by rw [hrank_eq]; split_ifs <;> omega) (ih₀ P F bitOf hdisj hsink
          fun σ hσ => by simpa [DecisionTree.eval_node, hval σ hσ] using ht σ hσ)
      · exact hmono (by rw [hrank_eq]; split_ifs <;> omega) (ih₁ P F bitOf hdisj hsink
          fun σ hσ => by simpa [DecisionTree.eval_node, hval σ hσ] using ht σ hσ)
    exact if hvP : v ∈ P then descend (b == bitOf v) fun σ hσ => hσ.eval_mem_P hvP b
      else if hvF : v ∈ F then descend false fun σ hσ => hσ.eval_mem_F hvF b
      else blackPebble_step_of_node_unseen hdisj hsink hvP hvF ht ih₀ ih₁

/-- Any decision tree finding a falsified clause of `orPebblingCNF verts preds sink` induces a
black pebbling of `sink` in `G` using at most `t.rank + 1` pebbles
[BenSassonImpagliazzoWigderson2004]. -/
theorem blackPebblable_of_findsFalsifiedClause_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    {t : Cslib.DecisionTree (V × Bool) (Cslib.Logic.PL.Clause (V × Bool))}
    (ht : t.FindsFalsifiedClause (orPebblingCNF verts preds sink)) :
    Cslib.Pebbling.BlackPebblable G (t.rank + 1) sink := by
  obtain ⟨ms, C, hmtr, _, x, hx_mem, hx_C⟩ := exists_blackPebbleGame_mTr_of_consistent hpreds t ∅
    {sink} (fun _ => false) (Finset.disjoint_empty_left _) (Finset.mem_singleton_self _)
    fun σ _ => ht σ
  exact ⟨ms, C, by simpa only [Finset.card_empty, Nat.zero_add] using hmtr,
    Finset.mem_singleton.1 hx_mem ▸ hx_C⟩

/-- The black pebbling price of `sink` is at most `t.rank + 1` for every DPLL search tree `t`
finding a falsified clause of `orPebblingCNF verts preds sink`
[BenSassonImpagliazzoWigderson2004]. -/
theorem blackPebblingPrice_le_rank_add_one_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    {t : Cslib.DecisionTree (V × Bool) (Cslib.Logic.PL.Clause (V × Bool))}
    (ht : t.FindsFalsifiedClause (orPebblingCNF verts preds sink)) :
    Cslib.Pebbling.blackPebblingPrice G sink ≤ t.rank + 1 := by
  exact_mod_cast Cslib.Pebbling.blackPebblingPrice_le
    (blackPebblable_of_findsFalsifiedClause_orPebblingCNF hpreds ht)

/-- The black pebbling price of `sink` is at most `d.strahler + 1` for every tree-like Resolution
refutation `d` of `orPebblingCNF verts preds sink`
[BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004]. -/
theorem blackPebblingPrice_le_strahler_add_one_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    (d : (orPebblingCNF verts preds sink).Derivation []) :
    Cslib.Pebbling.blackPebblingPrice G sink ≤ d.strahler + 1 :=
  d.strahler_eq_rank_toDecisionTree.symm ▸
    blackPebblingPrice_le_rank_add_one_orPebblingCNF hpreds d.findsFalsifiedClause_toDecisionTree

/-- Every tree-like Resolution refutation `d` of `orPebblingCNF verts preds sink` certifies that
`blackPebblingPrice G sink` is finite and satisfies `2 ^ (blackPebblingPrice G sink).toNat ≤
d.size + 1` [BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004]. -/
theorem two_pow_blackPebblingPrice_le_size_add_one_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    (d : (orPebblingCNF verts preds sink).Derivation []) :
    Cslib.Pebbling.blackPebblingPrice G sink ≠ ⊤ ∧
      2 ^ (Cslib.Pebbling.blackPebblingPrice G sink).toNat ≤ d.size + 1 := by
  have hle : Cslib.Pebbling.blackPebblingPrice G sink ≤ ((d.strahler + 1 : ℕ) : ℕ∞) :=
    Nat.cast_succ (R := ℕ∞) d.strahler ▸
      blackPebblingPrice_le_strahler_add_one_orPebblingCNF hpreds d
  exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle,
    (Nat.pow_le_pow_right (by omega) (ENat.toNat_le_of_le_natCast hle)).trans
      d.two_pow_strahler_add_one_le⟩

/-- Every DPLL decision tree `t` finding a falsified clause of `orPebblingCNF verts preds sink`
certifies that `blackPebblingPrice G sink` is finite and has at least
`2 ^ ((blackPebblingPrice G sink).toNat - 1)` leaves [BenSassonImpagliazzoWigderson2004]. -/
theorem two_pow_blackPebblingPrice_sub_one_le_leafCount_orPebblingCNF
    {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    (hpreds : ∀ u v, G.Adj u v → u ∈ preds v)
    {t : Cslib.DecisionTree (V × Bool) (Cslib.Logic.PL.Clause (V × Bool))}
    (ht : t.FindsFalsifiedClause (orPebblingCNF verts preds sink)) :
    Cslib.Pebbling.blackPebblingPrice G sink ≠ ⊤ ∧
      2 ^ ((Cslib.Pebbling.blackPebblingPrice G sink).toNat - 1) ≤ t.leafCount := by
  have hle : Cslib.Pebbling.blackPebblingPrice G sink ≤ ((t.rank + 1 : ℕ) : ℕ∞) :=
    Nat.cast_succ (R := ℕ∞) t.rank ▸ blackPebblingPrice_le_rank_add_one_orPebblingCNF hpreds ht
  exact ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle,
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le_of_le_add (ENat.toNat_le_of_le_natCast hle))).trans
      t.two_pow_rank_le_leafCount⟩

/-- Base-case DPLL leaf lower bound at `h = 0`: every vertex clause is satisfied by `fun _ => true`
and every sink clause is satisfied by `fun _ => false`, so no single-leaf decision tree can find a
falsified clause of `pyramidOrPebblingCNF 0`. -/
private theorem two_le_leafCount_pyramidOrPebblingCNF_zero
    {t : Cslib.DecisionTree (Cslib.Pebbling.PyramidVertex 0 × Bool)
      (Cslib.Logic.PL.Clause (Cslib.Pebbling.PyramidVertex 0 × Bool))}
    (ht : t.FindsFalsifiedClause (pyramidOrPebblingCNF 0)) :
    2 ≤ t.leafCount := by
  cases t with
  | leaf c =>
    obtain ⟨hc_mem, hc_false⟩ := ht (fun _ => false)
    rcases List.mem_append.1 hc_mem with hc_vert | hc_sink
    · obtain ⟨_, _, hcv⟩ := List.mem_flatMap.1 hc_vert
      exact Bool.noConfusion ((Clause.eval_eq_false_iff (fun _ => true) c).1
        (ht (fun _ => true)).2 _ (mem_vertexOrClauses_pos hcv false))
    · simp only [sinkOrClauses, List.mem_cons, List.not_mem_nil, or_false] at hc_sink
      rcases hc_sink with rfl | rfl <;>
        exact Bool.noConfusion ((Clause.eval_eq_false_iff (fun _ => false) _).1 hc_false _
          List.mem_cons_self)
  | node _ t₀ t₁ =>
    exact Nat.add_le_add (Nat.one_le_two_pow.trans t₀.two_pow_rank_le_leafCount)
      (Nat.one_le_two_pow.trans t₁.two_pow_rank_le_leafCount)

/-- Tree-like Resolution lower bound on Cook's height-`h` pyramid `Π_h`: for every `h : ℕ`, every
tree-like refutation `d` of `pyramidOrPebblingCNF h` satisfies `2 ^ (h + 2) ≤ d.size + 1`
[Cook1974, BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004]. -/
theorem two_pow_le_size_add_one_pyramidOrPebblingCNF {h : ℕ}
    (d : (pyramidOrPebblingCNF h).Derivation []) :
    2 ^ (h + 2) ≤ d.size + 1 := by
  cases h with
  | zero =>
    have := two_le_leafCount_pyramidOrPebblingCNF_zero d.findsFalsifiedClause_toDecisionTree
    have := d.two_mul_leafCount_toDecisionTree
    omega
  | succ h' =>
    simpa only [pyramidOrPebblingCNF,
      Cslib.Pebbling.blackPebblingPrice_pyramid_top (Nat.succ_ne_zero h'),
      show ((h' + 1 : ℕ) : ℕ∞) + 2 = ((h' + 1 + 2 : ℕ) : ℕ∞) by norm_cast,
      ENat.toNat_natCast] using
      (two_pow_blackPebblingPrice_le_size_add_one_orPebblingCNF
        (G := Cslib.Pebbling.pyramid (h' + 1))
        (fun u v hadj => (PyramidVertex.mem_preds_iff_adj (h' + 1) u v).2 hadj) d).2

/-- DPLL search-tree leaf lower bound on Cook's height-`h` pyramid `Π_h`: for every `h : ℕ`, every
decision tree `t` finding a falsified clause of `pyramidOrPebblingCNF h` satisfies
`2 ^ (h + 1) ≤ t.leafCount` [Cook1974, BenSassonImpagliazzoWigderson2004]. -/
theorem two_pow_le_leafCount_pyramidOrPebblingCNF {h : ℕ}
    (t : Cslib.DecisionTree (Cslib.Pebbling.PyramidVertex h × Bool)
      (Cslib.Logic.PL.Clause (Cslib.Pebbling.PyramidVertex h × Bool)))
    (ht : t.FindsFalsifiedClause (pyramidOrPebblingCNF h)) :
    2 ^ (h + 1) ≤ t.leafCount := by
  cases h with
  | zero => exact two_le_leafCount_pyramidOrPebblingCNF_zero ht
  | succ h' =>
    simpa only [Cslib.Pebbling.blackPebblingPrice_pyramid_top (Nat.succ_ne_zero h'),
      show ((h' + 1 : ℕ) : ℕ∞) + 2 = ((h' + 1 + 2 : ℕ) : ℕ∞) by norm_cast,
      ENat.toNat_natCast, show h' + 1 + 2 - 1 = h' + 1 + 1 by omega] using
      (two_pow_blackPebblingPrice_sub_one_le_leafCount_orPebblingCNF
        (G := Cslib.Pebbling.pyramid (h' + 1))
        (fun u v hadj => (PyramidVertex.mem_preds_iff_adj (h' + 1) u v).2 hadj) ht).2

section PyramidVarEquiv

/-- Explicit computable equivalence `PyramidVertex h × Bool ≃ Fin ((h + 1) * (h + 2))`. -/
@[expose] def pyramidOrVarEquiv (h : ℕ) : PyramidVertex h × Bool ≃ Fin ((h + 1) * (h + 2)) where
  toFun
    | (v, b) =>
      ⟨2 * v.index + (if b then 1 else 0), by
        have hlt := v.index_lt
        have h2 := PyramidVertex.two_mul_count h
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
  invFun i :=
    ((PyramidVertex.equivFin h).symm ⟨i.val / 2, by
      have hlt := i.isLt
      have h2 := PyramidVertex.two_mul_count h
      omega⟩,
      decide (i.val % 2 = 1))
  left_inv
    | (v, b) => by
      have hdiv : (2 * v.index + if b then 1 else 0) / 2 = v.index := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [↓reduceIte]
          omega
      have hmod : decide ((2 * v.index + if b then 1 else 0) % 2 = 1) = b := by
        cases b <;> simp
      have hfin : (⟨(2 * v.index + if b then 1 else 0) / 2, by
          have hlt := v.index_lt
          have h2 := PyramidVertex.two_mul_count h
          cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩ :
          Fin (PyramidVertex.count h)) = PyramidVertex.equivFin h v :=
        Fin.ext (hdiv.trans (PyramidVertex.val_equivFin h v).symm)
      refine Prod.ext ?_ hmod
      dsimp only
      rw [hfin]
      exact (PyramidVertex.equivFin h).left_inv v
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hval : (PyramidVertex.equivFin h ((PyramidVertex.equivFin h).symm ⟨i.val / 2, by
        have hlt := i.isLt
        have h2 := PyramidVertex.two_mul_count h
        omega⟩)).val = i.val / 2 :=
      congrArg Fin.val ((PyramidVertex.equivFin h).right_inv _)
    rw [← PyramidVertex.val_equivFin, hval]
    by_cases hodd : i.val % 2 = 1 <;> simp [hodd] <;> omega

/-- The `Fin ((h + 1) * (h + 2))`-indexed version of `pyramidOrPebblingCNF h`. -/
@[expose] def pyramidOrPebblingCNFFin (h : ℕ) : CNF (Fin ((h + 1) * (h + 2))) :=
  (pyramidOrPebblingCNF h).relabel (pyramidOrVarEquiv h)

end PyramidVarEquiv

section MainSeparation

/-- Main theorem (Tree-like vs. General Resolution exponential separation via `Peb_{Π_h}[∨₂]`):
for every height `h : ℕ`, `pyramidOrPebblingCNF h` is an unsatisfiable 4-CNF of exact length
`2 * h ^ 2 + 3 * h + 3` admitting a linear-size (`≤ 5 * h ^ 2 + 6 * h + 5`), width-`4` general
Resolution refutation, whereas every tree-like Resolution refutation has size at least
`2 ^ (h + 2) - 1` and every DPLL search tree has at least `2 ^ (h + 1)` leaves
[Cook1974, BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015]. -/
theorem pyramid_or_pebbling_tree_vs_general_resolution_separation (h : ℕ) :
    ¬ (pyramidOrPebblingCNF h).Satisfiable ∧
    (pyramidOrPebblingCNF h).length = 2 * h ^ 2 + 3 * h + 3 ∧
    (∀ c ∈ pyramidOrPebblingCNF h, c.width ≤ 4) ∧
    (∃ ls : List (Clause (PyramidVertex h × Bool)),
      (pyramidOrPebblingCNF h).IsProof ls ∧ [] ∈ ls ∧
      ls.length ≤ 5 * h ^ 2 + 6 * h + 5 ∧ ∀ c ∈ ls, c.width ≤ 4) ∧
    (∀ d : (pyramidOrPebblingCNF h).Derivation [], 2 ^ (h + 2) ≤ d.size + 1) ∧
    (∀ t : Cslib.DecisionTree (Cslib.Pebbling.PyramidVertex h × Bool)
            (Cslib.Logic.PL.Clause (Cslib.Pebbling.PyramidVertex h × Bool)),
      t.FindsFalsifiedClause (pyramidOrPebblingCNF h) → 2 ^ (h + 1) ≤ t.leafCount) :=
  ⟨not_satisfiable_pyramidOrPebblingCNF h,
    pyramidOrPebblingCNF_length h,
    fun _ hc => width_le_four_pyramidOrPebblingCNF h hc,
    exists_refutation_pyramidOrPebblingCNF h,
    two_pow_le_size_add_one_pyramidOrPebblingCNF,
    two_pow_le_leafCount_pyramidOrPebblingCNF⟩

/-- Unconditional `Fin ((h + 1) * (h + 2))`-indexed separation theorem for
`pyramidOrPebblingCNFFin h`, bundling a single simultaneous linear-size (`≤ 5 * h ^ 2 + 6 * h + 5`),
width-`4` general Resolution refutation
[Cook1974, BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015]. -/
theorem pyramidOrPebblingCNFFin_separation (h : ℕ) :
    ¬ (pyramidOrPebblingCNFFin h).Satisfiable ∧
    (pyramidOrPebblingCNFFin h).length = 2 * h ^ 2 + 3 * h + 3 ∧
    (∀ c ∈ pyramidOrPebblingCNFFin h, c.width ≤ 4) ∧
    (∃ ls : List (Clause (Fin ((h + 1) * (h + 2)))),
      (pyramidOrPebblingCNFFin h).IsProof ls ∧ [] ∈ ls ∧
      ls.length ≤ 5 * h ^ 2 + 6 * h + 5 ∧ ∀ c ∈ ls, c.width ≤ 4) ∧
    (∀ d : (pyramidOrPebblingCNFFin h).Derivation [], 2 ^ (h + 2) ≤ d.size + 1) ∧
    (∀ t : DecisionTree (Fin ((h + 1) * (h + 2))) (Clause (Fin ((h + 1) * (h + 2)))),
      t.FindsFalsifiedClause (pyramidOrPebblingCNFFin h) → 2 ^ (h + 1) ≤ t.leafCount) := by
  unfold pyramidOrPebblingCNFFin
  obtain ⟨hunsat, hlen, hwid, ⟨ls, hp, hnil, hlen', hrwid⟩, htree, hdpll⟩ :=
    pyramid_or_pebbling_tree_vs_general_resolution_separation h
  have hinj := (pyramidOrVarEquiv h).injective
  have hmap_w {xs : List (Clause (PyramidVertex h × Bool))} {W} (hw : ∀ c ∈ xs, c.width ≤ W)
      c (hc : c ∈ xs.map (Clause.relabel (pyramidOrVarEquiv h))) : c.width ≤ W :=
    let ⟨c₀, hc₀, hce⟩ := List.mem_map.1 hc
    hce ▸ (Clause.width_relabel hinj c₀).symm ▸ hw c₀ hc₀
  refine ⟨fun hsat => hunsat ((CNF.satisfiable_relabel hinj _).1 hsat),
    (List.length_map _).trans hlen, hmap_w hwid,
    ⟨ls.map (Clause.relabel _), hp.relabel hinj, List.mem_map.2 ⟨[], hnil, rfl⟩,
      (List.length_map _).trans_le hlen', hmap_w hrwid⟩,
    fun d => (CNF.Derivation.exists_size_eq_of_relabel hinj d).elim fun d' hEq => hEq ▸ htree d',
    fun t ht => by
      classical
      obtain ⟨d, hd⟩ := ht.exists_derivation_leafCount_le
      obtain ⟨d', hs⟩ := CNF.Derivation.exists_size_eq_of_relabel hinj d
      have h₁ := d.two_mul_leafCount_toDecisionTree
      have h₂ := d'.two_mul_leafCount_toDecisionTree
      have h₃ := hdpll d'.toDecisionTree d'.findsFalsifiedClause_toDecisionTree
      omega⟩

/-- Unconditional asymptotic superpolynomial separation on `Fin ((h + 1) * (h + 2))`:
for every polynomial `C * N ^ k`, all sufficiently large pyramids yield unsatisfiable 4-CNFs on
`N = (h + 1) * (h + 2)` variables with `≤ 2 * N` clauses and a general Resolution refutation of
simultaneous size `≤ 5 * N` and width `≤ 4`, while every tree-like Resolution refutation has size
`> C * N ^ k` and every DPLL search tree has leaf count `> C * N ^ k`
[Cook1974, BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004, Nordstrom2015]. -/
theorem pyramidOrPebblingCNFFin_superpolynomial_separation (k C : ℕ) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      let N := (h + 1) * (h + 2)
      let φ := pyramidOrPebblingCNFFin h
      ¬ φ.Satisfiable ∧
      φ.length ≤ 2 * N ∧
      (∀ c ∈ φ, c.width ≤ 4) ∧
      (∃ ls : List (Clause (Fin N)),
        φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ 5 * N ∧ ∀ c ∈ ls, c.width ≤ 4) ∧
      (∀ d : φ.Derivation [], C * N ^ k < d.size) ∧
      (∀ t : DecisionTree (Fin N) (Clause (Fin N)),
        t.FindsFalsifiedClause φ → C * N ^ k < t.leafCount) := by
  have hp : Cslib.PolynomiallyBounded fun n : ℕ => 2 * C * n ^ (2 * k) := by fun_prop
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hp.eventually_lt_two_pow
  refine ⟨max 1 n₀, le_max_left 1 n₀, fun h hh => ?_⟩
  obtain ⟨hunsat, hlen, hwid, ⟨ls, hp, hnil, hsz, hrwid⟩, htree, hdpll⟩ :=
    pyramidOrPebblingCNFFin_separation h
  have hpow2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by ring
  have hgt : C * ((h + 1) * (h + 2)) ^ k < 2 ^ (h + 1) := by
    have h₁ : 2 * C * ((h + 1) * (h + 2)) ^ k ≤ 2 * C * (h + 2) ^ (2 * k) :=
      Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (by nlinarith) k).trans_eq (pow_mul (h + 2) 2 k).symm)
    have h₂ := hn₀ (h + 2) (le_trans (le_max_right 1 n₀) (by omega))
    linarith
  exact ⟨hunsat, hlen ▸ by nlinarith, hwid, ⟨ls, hp, hnil, hsz.trans (by nlinarith), hrwid⟩,
    fun d => by linarith [htree d, Nat.one_le_two_pow (n := h + 1)],
    fun t ht => lt_of_lt_of_le hgt (hdpll t ht)⟩

end MainSeparation

end Cslib.Logic.PL.CNF.PyramidOrPebbling

end
