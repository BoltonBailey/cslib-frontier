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
  | nil => simp [orFan]
  | cons u us ih =>
    simp [orFan, ih, pow_succ, mul_two]

/-- `vertexOrClauses preds v` produces exactly `2 ^ (preds v).length` clauses. -/
private theorem vertexOrClauses_length {V : Type*} (preds : V → List V) (v : V) :
    (vertexOrClauses preds v).length = 2 ^ (preds v).length := by
  simpa [vertexOrClauses] using orFan_length (preds v) [((v, false), true), ((v, true), true)]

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
    simp only [orFan, List.mem_singleton] at hc
    subst hc
    simp
  | cons u us ih =>
    obtain ⟨b, hb⟩ := mem_orFan_cons.1 hc
    have h := ih (((u, b), false) :: acc) hb
    simp only [List.length_cons] at h ⊢
    omega

/-- Every clause in `vertexOrClauses preds v` has length `(preds v).length + 2`. -/
private theorem length_eq_of_mem_vertexOrClauses {V : Type*} (preds : V → List V) (v : V)
    {c : Clause (V × Bool)} (hc : c ∈ vertexOrClauses preds v) :
    c.length = (preds v).length + 2 := by
  simpa [vertexOrClauses] using
    length_eq_of_mem_orFan (preds v) [((v, false), true), ((v, true), true)] hc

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
  · have hlen := length_eq_of_mem_vertexOrClauses preds v hcv
    have hdv := hdeg v hv
    omega
  · exact hle.trans (by simp)
  · exact hle.trans (by simp)

/-! ### Semantics and Unsatisfiability -/

/-- Exact evaluation semantics of `orFan us acc`. -/
private theorem eval_orFan_eq_true_iff {V : Type*} (σ : V × Bool → Bool) :
    ∀ (us : List V) (acc : Clause (V × Bool)),
      CNF.eval σ (orFan us acc) = true ↔
        ((∀ u ∈ us, orVal σ u = true) → Clause.eval σ acc = true) := by
  intro us
  induction us with
  | nil =>
    intro acc
    simp [orFan]
  | cons u us ih =>
    intro acc
    rw [orFan, CNF.eval_append, Bool.and_eq_true, ih, ih]
    have hlit (b : Bool) : Clause.eval σ (((u, b), false) :: acc) = true ↔
        σ (u, b) = false ∨ Clause.eval σ acc = true := by
      simp [Clause.eval_cons, Literal.eval]
    simp only [hlit]
    constructor
    · intro ⟨hf, ht⟩ hall
      have hus : ∀ x ∈ us, orVal σ x = true := fun x hx => hall x (List.mem_cons_of_mem u hx)
      have hu := hall u List.mem_cons_self
      simp only [orVal, Bool.or_eq_true] at hu
      have h1 := hf hus
      have h2 := ht hus
      grind
    · intro h
      have hbranch (b : Bool) (hus : ∀ x ∈ us, orVal σ x = true) :
          σ (u, b) = false ∨ Clause.eval σ acc = true := by
        by_cases hb : σ (u, b) = false
        · exact Or.inl hb
        · refine Or.inr (h fun x hx => ?_)
          rcases List.mem_cons.1 hx with rfl | hx'
          · cases b <;> simp_all [orVal]
          · exact hus x hx'
      exact ⟨hbranch false, hbranch true⟩

/-- Exact evaluation semantics of `vertexOrClauses preds v`. -/
private theorem eval_vertexOrClauses_eq_true_iff {V : Type*} (σ : V × Bool → Bool)
    (preds : V → List V) (v : V) :
    CNF.eval σ (vertexOrClauses preds v) = true ↔
      ((∀ u ∈ preds v, orVal σ u = true) → orVal σ v = true) := by
  rw [vertexOrClauses, eval_orFan_eq_true_iff]
  simp [orVal]

/-- Exact evaluation semantics of `sinkOrClauses sink`. -/
private theorem eval_sinkOrClauses_eq_true_iff {V : Type*} (σ : V × Bool → Bool) (sink : V) :
    CNF.eval σ (sinkOrClauses sink) = true ↔ orVal σ sink = false := by
  simp [sinkOrClauses, orVal]

/-- Exact evaluation semantics of `orPebblingCNF verts preds sink`. -/
theorem eval_orPebblingCNF_eq_true_iff {V : Type*} (σ : V × Bool → Bool)
    (verts : List V) (preds : V → List V) (sink : V) :
    CNF.eval σ (orPebblingCNF verts preds sink) = true ↔
      (∀ v ∈ verts, (∀ u ∈ preds v, orVal σ u = true) → orVal σ v = true) ∧
        orVal σ sink = false := by
  rw [orPebblingCNF, CNF.eval_append, Bool.and_eq_true, eval_sinkOrClauses_eq_true_iff]
  refine and_congr_left fun _ => ?_
  simp only [CNF.eval_eq_true_iff, List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun h v hv => (eval_vertexOrClauses_eq_true_iff σ preds v).1
      ((CNF.eval_eq_true_iff σ _).2 fun c hc => h c v hv hc),
    fun h c v hv hc => (CNF.eval_eq_true_iff σ _).1
      ((eval_vertexOrClauses_eq_true_iff σ preds v).2 (h v hv)) c hc⟩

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
  have hall : ∀ l₁ l₂, verts = l₁ ++ l₂ → ∀ v ∈ l₁, orVal σ v = true := by
    intro l₁
    induction l₁ using List.reverseRecOn with
    | nil => simp
    | append_singleton l₁ w ih =>
      intro l₂ hsplit v hv
      have hsplit' : verts = l₁ ++ w :: l₂ := by simpa [List.append_assoc] using hsplit
      have hprev := ih (w :: l₂) hsplit'
      simp only [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hprev v hv
      · exact hverts v (hsplit' ▸ by simp) fun u hu => hprev u (htopo l₁ v l₂ hsplit' u hu)
  have hs_true := hall verts [] (by simp) sink hsink
  simp [hs_true] at hsfalse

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
  have hpair :
      List.Pairwise (fun a b : PyramidVertex h => a.level ≤ b.level)
        (PyramidVertex.vertices h) := by
    unfold PyramidVertex.vertices
    rw [List.pairwise_flatMap]
    refine ⟨fun l _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_iff_getElem.2 fun _ _ _ _ _ => Nat.le_refl l
    · refine List.Pairwise.imp (fun {l₁ l₂} hl a ha b hb => ?_)
        (List.pairwise_lt_range (n := h + 1))
      rcases List.mem_map.1 ha with ⟨_, _, rfl⟩
      rcases List.mem_map.1 hb with ⟨_, _, rfl⟩
      exact Nat.le_of_lt hl
  intro l₁ v l₂ hsplit u hu
  have hlt : u.level < v.level := by
    have h1 := (pyramid_adj.1 ((PyramidVertex.mem_preds_iff_adj h u v).1 hu)).1
    omega
  rw [hsplit, List.pairwise_append, List.pairwise_cons] at hpair
  have hu_mem := PyramidVertex.mem_vertices h u
  rw [hsplit, List.mem_append, List.mem_cons] at hu_mem
  rcases hu_mem with hu_l₁ | rfl | hu_l₂
  · exact hu_l₁
  · omega
  · have hle := hpair.2.1.1 u hu_l₂
    omega

/-- Triangular sum identity `2 * ∑_{k < h} (h - k) = h * (h + 1)`. -/
private theorem sum_range_sub (h : ℕ) :
    2 * ((List.range h).map fun k => h - k).sum = h * (h + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have hcomp : ((fun k => h + 1 - k) ∘ Nat.succ) = fun k => h - k :=
      funext fun k => Nat.succ_sub_succ h k
    rw [hcomp, Nat.sub_zero, mul_add, ih]
    ring

/-- Doubled sum of any function of predecessor count over all vertices of Cook's pyramid `Π_h`. -/
private theorem two_mul_sum_map_pyramidVertices_preds (h : ℕ) (f : ℕ → ℕ) :
    2 * ((PyramidVertex.vertices h).map fun v => f (PyramidVertex.preds h v).length).sum =
      2 * (h + 1) * f 0 + (h ^ 2 + h) * f 2 := by
  have hrow (l : ℕ) (xs : List (PyramidVertex h)) (hlen : xs.length = h + 1 - l)
      (hlv : ∀ v ∈ xs, v.level = l) :
      (xs.map fun v => f (PyramidVertex.preds h v).length).sum =
        (h + 1 - l) * f (if l = 0 then 0 else 2) := by
    have hmap :
        (xs.map fun v => f (PyramidVertex.preds h v).length) =
          List.replicate (h + 1 - l) (f (if l = 0 then 0 else 2)) := by
      apply List.eq_replicate_iff.2
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
      rw [PyramidVertex.length_preds, hlv v hv]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hsum : ((PyramidVertex.vertices h).map fun v => f (PyramidVertex.preds h v).length).sum =
      (h + 1) * f 0 + ((List.range h).map fun k => h - k).sum * f 2 := by
    unfold PyramidVertex.vertices
    rw [List.sum_map_flatMap, List.range_succ_eq_map, List.map_cons, List.sum_cons]
    rw [hrow 0 _ (by simp) fun v hv => by
      simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
      obtain ⟨_, _, rfl⟩ := hv
      rfl, Nat.sub_zero, List.map_map]
    simp only [↓reduceIte]
    congr 1
    have hcomp :
        ((fun l => (((List.range (h + 1 - l)).attach.map fun ⟨p, hp⟩ =>
              (⟨l, p, by have := List.mem_range.mp hp; omega⟩ : PyramidVertex h)).map
            fun v => f (PyramidVertex.preds h v).length).sum) ∘ Nat.succ) =
          fun k => (h - k) * f 2 := by
      funext k
      rw [Function.comp_apply, hrow (k + 1) _ (by simp) fun v hv => by
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv
        obtain ⟨_, _, rfl⟩ := hv
        rfl]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ]
    rw [hcomp, ← List.sum_map_mul_right]
  rw [hsum, mul_add, ← mul_assoc, ← mul_assoc, sum_range_sub]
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
    simp only [orFan, List.mem_singleton] at hc
    subst hc
    exact ⟨fun _ hl => hl, fun _ hu => (List.not_mem_nil hu).elim, fun _ hl => Or.inl hl⟩
  | cons u us ih =>
    obtain ⟨b, hb⟩ := mem_orFan_cons.1 hc
    obtain ⟨hacc, hus, hall⟩ := ih (((u, b), false) :: acc) hb
    refine ⟨fun l hl => hacc l (List.mem_cons_of_mem _ hl), fun w hw => ?_, fun l hl => ?_⟩
    · rcases List.mem_cons.1 hw with rfl | hw'
      · exact ⟨b, hacc _ List.mem_cons_self⟩
      · exact hus w hw'
    · rcases hall l hl with hl' | ⟨w, hw, b', rfl⟩
      · rcases List.mem_cons.1 hl' with rfl | hl''
        · exact Or.inr ⟨u, List.mem_cons_self, b, rfl⟩
        · exact Or.inl hl''
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, b', rfl⟩

/-- `orFan us acc` is always nonempty. -/
private theorem orFan_nonempty {V : Type*} (us : List V) (acc : Clause (V × Bool)) :
    ∃ c, c ∈ orFan us acc := by
  have hpos : 0 < (orFan us acc).length := by
    rw [orFan_length]
    exact Nat.two_pow_pos _
  exact List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)

private theorem mem_vertexOrClauses_pos {V : Type*} {preds : V → List V} {v : V}
    {c : Cslib.Logic.PL.Clause (V × Bool)} (hc : c ∈ vertexOrClauses preds v) (b : Bool) :
    ((v, b), true) ∈ c := by
  obtain ⟨hacc, _, _⟩ := mem_orFan_literals _ _ hc
  cases b
  · exact hacc _ List.mem_cons_self
  · exact hacc _ (List.mem_cons_of_mem _ List.mem_cons_self)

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
  rw [CNF.mem_vars]
  constructor
  · rintro ⟨c, hc, pol, hmem⟩
    simp only [orPebblingCNF, sinkOrClauses, List.mem_append, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨w, hw, hcw⟩ | rfl | rfl
    · obtain ⟨_, _, hall⟩ := mem_orFan_literals _ _ hcw
      rcases hall _ hmem with hacc | ⟨u, hu, _, heq⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hacc
        rcases hacc with ⟨⟨rfl, _⟩, _⟩ | ⟨⟨rfl, _⟩, _⟩ <;> exact hw
      · rcases Prod.mk.inj heq with ⟨hvb, _⟩
        exact (Prod.mk.inj hvb).1 ▸ hclosed w hw u hu
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem.1.1 ▸ hsink
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      exact hmem.1.1 ▸ hsink
  · intro hv
    obtain ⟨c, hc⟩ := orFan_nonempty (preds v) [((v, false), true), ((v, true), true)]
    exact ⟨c, List.mem_append_left _ (List.mem_flatMap.2 ⟨v, hv, hc⟩), true,
      mem_vertexOrClauses_pos hc b⟩

/-- Exact variable count of `orPebblingCNF verts preds sink` when `verts` has no duplicates,
is closed under `preds`, and contains `sink`. -/
theorem card_vars_orPebblingCNF {V : Type*} [DecidableEq V]
    {verts : List V} {preds : V → List V} {sink : V}
    (hnodup : verts.Nodup)
    (hclosed : ∀ v ∈ verts, ∀ u ∈ preds v, u ∈ verts) (hsink : sink ∈ verts) :
    (orPebblingCNF verts preds sink).vars.toFinset.card = 2 * verts.length := by
  have heq :
      (orPebblingCNF verts preds sink).vars.toFinset =
        verts.toFinset ×ˢ (Finset.univ : Finset Bool) := by
    ext x
    simp only [List.mem_toFinset, Finset.mem_product, Finset.mem_univ, and_true]
    exact mem_vars_orPebblingCNF_iff hclosed hsink x
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    List.toFinset_card_of_nodup hnodup, mul_comm]

/-- `pyramidOrPebblingCNF h` has exactly `(h + 1) * (h + 2)` variables. -/
theorem card_vars_pyramidOrPebblingCNF (h : ℕ) :
    (pyramidOrPebblingCNF h).vars.toFinset.card = (h + 1) * (h + 2) := by
  rw [pyramidOrPebblingCNF,
    card_vars_orPebblingCNF (PyramidVertex.nodup_vertices h)
      (fun _ _ u _ => PyramidVertex.mem_vertices h u) (PyramidVertex.mem_vertices h _),
    PyramidVertex.length_vertices]
  have heven : Even ((h + 1) * (h + 2)) := by
    simpa [Nat.add_assoc] using Nat.even_mul_succ_self (h + 1)
  rcases heven with ⟨k, hk⟩
  omega

section GeneralUpper

variable {V : Type*} [DecidableEq V]

private theorem width_cons_le (x : Literal (V × Bool)) (acc : Clause (V × Bool)) :
    Clause.width (x :: acc) ≤ acc.width + 1 := by
  apply Clause.width_le_width_add_one (x := x)
  intro l hl
  rcases List.mem_cons.mp hl with rfl | hmem
  · exact Or.inr rfl
  · exact Or.inl hmem

private theorem width_pair_le_two (x y : Literal (V × Bool)) :
    Clause.width [x, y] ≤ 2 := by
  simpa [Clause.width] using (List.toFinset_card_le [x, y])

private theorem width_singleton_le_one (x : Literal (V × Bool)) :
    Clause.width [x] ≤ 1 := by
  simp [Clause.width]

/-- Single-pivot resolution step: given `c₁ ⊆ (x, true) :: target` with `(x, true) ∈ c₁`
and `c₂ ⊆ (x, false) :: target`, append at most one resolution line of width `≤ target.width`
to derive a subclause of `target`. -/
private theorem resolve_or_keep {φ : CNF (V × Bool)} {ls : List (Clause (V × Bool))}
    {c₁ c₂ target : Clause (V × Bool)} {x : V × Bool}
    (hproof : φ.IsProof ls)
    (hc₁_mem : c₁ ∈ ls) (hc₂_mem : c₂ ∈ ls)
    (hx_pos : (x, true) ∈ c₁)
    (hc₁_sub : ∀ l ∈ c₁, l ∈ target ∨ l = (x, true))
    (hc₂_sub : ∀ l ∈ c₂, l ∈ (x, false) :: target) :
    ∃ ls' : List (Clause (V × Bool)),
      φ.IsProof (ls' ++ ls) ∧
      (∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ target) ∧
      ls'.length ≤ 1 ∧
      (∀ c ∈ ls', c.width ≤ target.width) := by
  by_cases hx_neg : (x, false) ∈ c₂
  · let r : Clause (V × Bool) := c₁.resolvent c₂ x
    have hr_sub : ∀ l ∈ r, l ∈ target := by
      intro l hl
      rcases Clause.mem_resolvent.mp hl with ⟨hl₁, hne⟩ | ⟨hl₂, hne⟩
      · rcases hc₁_sub l hl₁ with ht | rfl
        · exact ht
        · exact False.elim (hne rfl)
      · rcases List.mem_cons.mp (hc₂_sub l hl₂) with rfl | ht
        · exact False.elim (hne rfl)
        · exact ht
    refine ⟨[r], CNF.IsProof.resolvent x hproof hc₁_mem hc₂_mem hx_pos hx_neg,
      ⟨r, List.mem_cons_self, hr_sub⟩, le_rfl, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact Clause.width_le_width hr_sub
  · have hc₂_target : ∀ l ∈ c₂, l ∈ target := by
      intro l hl
      rcases List.mem_cons.mp (hc₂_sub l hl) with rfl | ht
      · exact False.elim (hx_neg hl)
      · exact ht
    exact ⟨[], hproof, ⟨c₂, hc₂_mem, hc₂_target⟩, Nat.zero_le 1, by simp⟩

/-- Eliminate a positive literal `(x, true)` from a clause `c ⊆ (x, true) :: target` given an
extension `hrec` deriving a subclause of `(x, false) :: target` in at most `B` lines of width
at most `W`. -/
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
  · obtain ⟨ls₀, hproof₀, ⟨c₀, hc₀_mem, hc₀_sub⟩, hlen₀, hw₀⟩ := hrec
    have hc₀_sub' : ∀ l ∈ c₀, l ∈ (x, false) :: target := fun l hl =>
      (List.mem_cons.1 (hc₀_sub l hl)).elim (fun h => h ▸ List.mem_cons_self)
        fun h => List.mem_cons_of_mem _ (htarget l h)
    obtain ⟨ls_r, hproof_r, ⟨r, hr_mem, hr_sub⟩, hlen_r, hw_r⟩ :=
      resolve_or_keep hproof₀ (List.mem_append_right ls₀ hc_mem) hc₀_mem hx hc_sub hc₀_sub'
    refine ⟨ls_r ++ ls₀, by simpa only [List.append_assoc] using hproof_r,
      ⟨r, by simpa only [List.append_assoc] using hr_mem, hr_sub⟩, ?_, fun d hd => ?_⟩
    · simp only [List.length_append]
      omega
    · rcases List.mem_append.1 hd with hdr | hd₀
      · exact (hw_r d hdr).trans (le_max_left _ _)
      · exact (hw₀ d hd₀).trans (le_max_right _ _)
  · refine ⟨[], hproof, ⟨c, hc_mem, fun l hl => ?_⟩, Nat.zero_le _, by simp⟩
    exact (hc_sub l hl).resolve_right fun h => hx (h ▸ hl)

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
      ⟨acc, List.mem_cons_self, fun _ hl => hl⟩, by simp,
      fun c hc => by simp [List.mem_singleton.1 hc]⟩
  | u :: us, acc, ls, hproof, hfan, hpred => by
    have hpow : 1 ≤ 2 ^ us.length := Nat.one_le_two_pow
    have hpred_tail :
        ∀ w ∈ us, ∃ c ∈ ls, ∀ l ∈ c, l = ((w, false), true) ∨ l = ((w, true), true) :=
      fun w hw => hpred w (List.mem_cons_of_mem u hw)
    obtain ⟨cu, hcu_mem, hcu_sub⟩ := hpred u List.mem_cons_self
    obtain ⟨ls₁, hproof₁, ⟨r₁, hr₁_mem, hr₁_sub⟩, hlen₁, hw₁⟩ :=
      elim_pos_lit_of_rec (target := ((u, true), true) :: acc) hproof hcu_mem
        (fun l hl => (hcu_sub l hl).elim Or.inr fun h => Or.inl (h ▸ List.mem_cons_self))
        (fun _ => List.mem_cons_of_mem _)
        (eliminate_orFan us (((u, false), false) :: acc) ls hproof
          (fun c hc => hfan c (List.mem_append_left _ hc)) hpred_tail)
    obtain ⟨ls₂, hproof₂, ⟨r₂, hr₂_mem, hr₂_sub⟩, hlen₂, hw₂⟩ :=
      elim_pos_lit_of_rec hproof₁ hr₁_mem
        (fun l hl => (List.mem_cons.1 (hr₁_sub l hl)).symm)
        (fun _ h => h)
        (eliminate_orFan us (((u, true), false) :: acc) (ls₁ ++ ls) hproof₁
          (fun c hc => hfan c (List.mem_append_right _ hc)) fun w hw =>
          let ⟨cw, hcw_mem, hcw_sub⟩ := hpred_tail w hw
          ⟨cw, List.mem_append_right ls₁ hcw_mem, hcw_sub⟩)
    have hwf := width_cons_le ((u, false), false) acc
    have hwt := width_cons_le ((u, true), true) acc
    have hwt' := width_cons_le ((u, true), false) acc
    refine ⟨ls₂ ++ ls₁, by simpa only [List.append_assoc] using hproof₂,
      ⟨r₂, by simpa only [List.append_assoc] using hr₂_mem, hr₂_sub⟩, ?_, fun c hc => ?_⟩
    · simp only [List.length_append, List.length_cons, pow_succ]
      omega
    · simp only [List.length_cons]
      rcases List.mem_append.1 hc with hc₂ | hc₁
      · have := hw₂ c hc₂
        omega
      · have := hw₁ c hc₁
        omega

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
  refine List.reverseRecOn verts ?_ ?_
  · intro _ _ _
    exact ⟨[], CNF.IsProof.nil, by simp, by simp, by simp⟩
  · intro xs v ih hclauses htopo hdeg
    have htopo_xs : IsTopoOrdered xs preds := fun l₁ w l₂ hxs =>
      htopo l₁ w (l₂ ++ [v]) (by rw [hxs, List.append_assoc, List.cons_append])
    obtain ⟨ls, hproof, hderived, hlen, hw⟩ :=
      ih (fun w hw => hclauses w (List.mem_append_left [v] hw)) htopo_xs
        (fun w hw => hdeg w (List.mem_append_left [v] hw))
    obtain ⟨ls', hproof', ⟨cv, hcv_mem, hcv_sub⟩, hlen', hw'⟩ :=
      eliminate_orFan (preds v) [((v, false), true), ((v, true), true)] ls hproof
        (hclauses v (List.mem_append_right xs List.mem_cons_self))
        (fun u hu => hderived u (htopo xs v [] rfl u hu))
    refine ⟨ls' ++ ls, hproof', fun w hw_mem => ?_, ?_, fun c hc => ?_⟩
    · rcases List.mem_append.1 hw_mem with hw_xs | hw_v
      · obtain ⟨cw, hcw_mem, hcw_sub⟩ := hderived w hw_xs
        exact ⟨cw, List.mem_append_right ls' hcw_mem, hcw_sub⟩
      · rcases List.mem_singleton.1 hw_v with rfl
        exact ⟨cv, hcv_mem, fun l hl => by
          simpa only [List.mem_cons, List.not_mem_nil, or_false] using hcv_sub l hl⟩
    · simp only [List.length_append, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      omega
    · rcases List.mem_append.1 hc with hc' | hc_ls
      · have h1 := hw' c hc'
        have h2 := width_pair_le_two ((v, false), true) ((v, true), true)
        have h3 := hdeg v (List.mem_append_right xs List.mem_cons_self)
        omega
      · exact hw c hc_ls

/-- From a proof `ls` containing a subclause of `[((sink, false), true), ((sink, true), true)]`
and the sink clauses `sinkOrClauses sink ⊆ φ`, derive `[]` in at most `4` lines of width `≤ 1`. -/
private theorem derive_empty_of_sink {φ : CNF (V × Bool)} {ls : List (Clause (V × Bool))} {sink : V}
    (hproof : φ.IsProof ls)
    (hsink_clauses : ∀ c ∈ sinkOrClauses sink, c ∈ φ)
    {cs : Clause (V × Bool)} (hcs_mem : cs ∈ ls)
    (hcs_sub : ∀ l ∈ cs, l = ((sink, false), true) ∨ l = ((sink, true), true)) :
    ∃ ls' : List (Clause (V × Bool)),
      φ.IsProof (ls' ++ ls) ∧
      [] ∈ ls' ++ ls ∧
      ls'.length ≤ 4 ∧
      (∀ c ∈ ls', c.width ≤ 1) := by
  have hunit {ls₀ : List (Clause (V × Bool))} {x : V × Bool} {target : Clause (V × Bool)}
      (hp : φ.IsProof ls₀) (hu : [(x, false)] ∈ φ) :
      ∃ ls', φ.IsProof (ls' ++ ls₀) ∧ (∃ c ∈ ls' ++ ls₀, ∀ l ∈ c, l ∈ (x, false) :: target) ∧
        ls'.length ≤ 1 ∧ ∀ d ∈ ls', d.width ≤ 1 :=
    ⟨[[(x, false)]], CNF.IsProof.mem hp hu, ⟨[(x, false)], List.mem_cons_self, by simp⟩,
      le_rfl, fun d hd => by simp [List.mem_singleton.1 hd, Clause.width]⟩
  obtain ⟨ls₁, hproof₁, ⟨r₁, hr₁_mem, hr₁_sub⟩, hlen₁, hw₁⟩ :=
    elim_pos_lit_of_rec (target := [((sink, true), true)]) (x := (sink, false)) hproof hcs_mem
      (fun l hl => (hcs_sub l hl).elim Or.inr fun h => Or.inl (h ▸ List.mem_cons_self))
      (fun _ h => h)
      (hunit hproof (hsink_clauses _ (by simp [sinkOrClauses])))
  obtain ⟨ls₂, hproof₂, ⟨r₂, hr₂_mem, hr₂_sub⟩, hlen₂, hw₂⟩ :=
    elim_pos_lit_of_rec (target := []) (x := (sink, true)) hproof₁ hr₁_mem
      (fun l hl => Or.inr (List.mem_singleton.1 (hr₁_sub l hl)))
      (fun _ h => h)
      (hunit hproof₁ (hsink_clauses _ (by simp [sinkOrClauses])))
  have hr₂_nil : r₂ = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hr₂_sub l hl)
  refine ⟨ls₂ ++ ls₁, by simpa only [List.append_assoc] using hproof₂, ?_, ?_, fun c hc => ?_⟩
  · rw [← hr₂_nil]
    simpa only [List.append_assoc] using hr₂_mem
  · simp only [List.length_append]
    omega
  · rcases List.mem_append.1 hc with hc₂ | hc₁
    · have hle := hw₂ c hc₂
      simp only [Clause.width_nil] at hle
      omega
    · have hle := hw₁ c hc₁
      have hw_s := width_singleton_le_one ((sink, true), true)
      omega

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
  have hclauses :
      ∀ v ∈ verts, ∀ c ∈ vertexOrClauses preds v, c ∈ orPebblingCNF verts preds sink := by
    intro v hv c hc
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hc⟩)
  obtain ⟨ls, hproof, hderived, hlen, hw⟩ := derive_all_vertices preds d verts hclauses htopo hdeg
  obtain ⟨cs, hcs_mem, hcs_sub⟩ := hderived sink hsink
  have hsink_cl : ∀ c ∈ sinkOrClauses sink, c ∈ orPebblingCNF verts preds sink := fun c hc =>
    List.mem_append_right _ hc
  obtain ⟨ls', hproof', hnil, hlen', hw'⟩ := derive_empty_of_sink hproof hsink_cl hcs_mem hcs_sub
  refine ⟨ls' ++ ls, hproof', hnil, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro c hc
    rcases List.mem_append.mp hc with hc' | hc_ls
    · have h1 := hw' c hc'
      omega
    · exact hw c hc_ls

private theorem sum_orPebbling_cost_le {V : Type*} (verts : List V) (preds : V → List V) (d : ℕ)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (verts.map fun v => 3 * 2 ^ (preds v).length - 2).sum ≤ (3 * 2 ^ d - 2) * verts.length := by
  have hle := List.sum_le_length_nsmul (verts.map fun v => 3 * 2 ^ (preds v).length - 2)
    (3 * 2 ^ d - 2) fun x hx => by
    rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
    have hpow : 2 ^ (preds v).length ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (hdeg v hv)
    omega
  simpa only [List.length_map, smul_eq_mul, mul_comm] using hle

/-- Linear-size general Resolution upper bound for `orPebblingCNF` on a topologically ordered
bounded-indegree DAG. -/
theorem refutableInSize_orPebblingCNF (verts : List V) (preds : V → List V) (sink : V) (d : ℕ)
    (htopo : IsTopoOrdered verts preds)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (orPebblingCNF verts preds sink).RefutableInSize ((3 * 2 ^ d - 2) * verts.length + 4) := by
  obtain ⟨ls, hproof, hnil, hlen, _⟩ :=
    exists_refutation_orPebblingCNF verts preds sink d htopo hsink hdeg
  have hsum := sum_orPebbling_cost_le verts preds d hdeg
  exact ⟨ls, hproof, hnil, le_trans hlen (by omega)⟩

/-- Constant-width general Resolution upper bound for `orPebblingCNF` on a topologically ordered
bounded-indegree DAG. -/
theorem refutableInWidth_orPebblingCNF (verts : List V) (preds : V → List V) (sink : V) (d : ℕ)
    (htopo : IsTopoOrdered verts preds)
    (hsink : sink ∈ verts)
    (hdeg : ∀ v ∈ verts, (preds v).length ≤ d) :
    (orPebblingCNF verts preds sink).RefutableInWidth (d + 2) := by
  obtain ⟨ls, hproof, hnil, _, hw⟩ :=
    exists_refutation_orPebblingCNF verts preds sink d htopo hsink hdeg
  exact ⟨ls, hproof, hnil, hw⟩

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
    (pyramidOrPebblingCNF h).RefutableInSize (5 * h ^ 2 + 6 * h + 5) := by
  obtain ⟨ls, hproof, hnil, hlen, _⟩ := exists_refutation_pyramidOrPebblingCNF h
  exact ⟨ls, hproof, hnil, hlen⟩

/-- Constant-width (width `4`) general Resolution upper bound for `pyramidOrPebblingCNF h`. -/
theorem refutableInWidth_pyramidOrPebblingCNF (h : ℕ) :
    (pyramidOrPebblingCNF h).RefutableInWidth 4 := by
  obtain ⟨ls, hproof, hnil, _, hw⟩ := exists_refutation_pyramidOrPebblingCNF h
  exact ⟨ls, hproof, hnil, hw⟩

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
  cases b
  · exact (hσ.2 v hv).1
  · exact (hσ.2 v hv).2

private def defaultAssign {V : Type*} [DecidableEq V]
    (P : Finset V) (bitOf : V → Bool) : V × Bool → Bool
  | (v, b) => decide (v ∈ P ∧ b = bitOf v)

private theorem consistent_defaultAssign {V : Type*} [DecidableEq V]
    {P F : Finset V} (bitOf : V → Bool) (hdisj : Disjoint P F) :
    Consistent P bitOf F (defaultAssign P bitOf) := by
  refine ⟨fun u hu => ⟨by simp [defaultAssign, hu], ?_⟩, fun v hv => ?_⟩
  · simp only [defaultAssign, decide_eq_false_iff_not, not_and]
    intro _
    cases bitOf u <;> decide
  · have hvP := Finset.disjoint_right.mp hdisj hv
    simp [defaultAssign, hvP]

private theorem consistent_update_of_not_mem {V : Type*} [DecidableEq V]
    {P F : Finset V} {bitOf : V → Bool} {σ : V × Bool → Bool}
    (hσ : Consistent P bitOf F σ) {v : V} (hvP : v ∉ P) (hvF : v ∉ F) (a b : Bool) :
    Consistent P bitOf F (Function.update σ (v, a) b) := by
  have hne {u : V} (hu : u ≠ v) (c : Bool) : Function.update σ (v, a) b (u, c) = σ (u, c) :=
    Function.update_of_ne (fun h => hu (congrArg Prod.fst h)) b σ
  refine ⟨fun u hu => ?_, fun w hw => ?_⟩
  · rw [hne (ne_of_mem_of_not_mem hu hvP), hne (ne_of_mem_of_not_mem hu hvP)]
    exact hσ.1 u hu
  · rw [hne (ne_of_mem_of_not_mem hw hvF), hne (ne_of_mem_of_not_mem hw hvF)]
    exact hσ.2 w hw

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
  have hσ₀ : Consistent P bitOf F σ₀ := consistent_defaultAssign bitOf hdisj
  obtain ⟨hc_mem, hc_false⟩ := ht σ₀ hσ₀
  simp only [orPebblingCNF, sinkOrClauses, List.mem_append, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at hc_mem
  rcases hc_mem with ⟨v, _, hcv⟩ | rfl | rfl
  · have hvF : v ∈ F := by
      by_contra hvF
      by_cases hvP : v ∈ P
      · have hlit :=
          (Clause.eval_eq_false_iff σ₀ c).1 hc_false _ (mem_vertexOrClauses_pos hcv (bitOf v))
        rw [(hσ₀.1 v hvP).1] at hlit
        cases hlit
      · let σ₁ := Function.update σ₀ (v, false) true
        have hlit := (Clause.eval_eq_false_iff σ₁ c).1
          (ht σ₁ (consistent_update_of_not_mem hσ₀ hvP hvF false true)).2 _
          (mem_vertexOrClauses_pos hcv false)
        simp only [σ₁, Function.update_self] at hlit
        cases hlit
    have hpredP : ∀ u, G.Adj u v → u ∈ P := by
      intro u huv
      obtain ⟨a, ha_mem⟩ := exists_neg_mem_of_mem_vertexOrClauses hcv (hpreds u v huv)
      have hlit := (Clause.eval_eq_false_iff σ₀ c).1 hc_false _ ha_mem
      by_contra huP
      simp [σ₀, defaultAssign, huP] at hlit
    refine ⟨[Move.place v], insert v P, LTS.MTr.stepL ?_ LTS.MTr.refl,
      Finset.subset_insert v P, v, hvF, Finset.mem_insert_self v P⟩
    rw [blackPebbleGame_tr, DecisionTree.rank_leaf]
    exact ⟨BlackStep.place hpredP, (Finset.card_insert_le v P).trans (by omega)⟩
  · have hlit := (Clause.eval_eq_false_iff σ₀ _).1 hc_false _ List.mem_cons_self
    rw [hσ₀.eval_mem_F hsink false] at hlit
    cases hlit
  · have hlit := (Clause.eval_eq_false_iff σ₀ _).1 hc_false _ List.mem_cons_self
    rw [hσ₀.eval_mem_F hsink true] at hlit
    cases hlit

/-- After reaching a configuration `C₁` containing `P' = insert v P` from `P`, clear `C₁ \ P'`
and descend into a subtree `tSub` whose pebbled budget fits within the parent budget. -/
private theorem blackPebble_descend_after_pebble {V : Type*} [DecidableEq V] {G : Digraph V}
    {verts : List V} {preds : V → List V} {sink : V}
    {v : V} {b bv : Bool} {t₀ t₁ tSub : DecisionTree (V × Bool) (Clause (V × Bool))}
    {P F C₁ : Finset V} {bitOf : V → Bool} {ms₁ : List (Move V)}
    (hdisj : Disjoint P F) (hsink : sink ∈ F) (hvP : v ∉ P) (hvF : v ∉ F)
    (hmtr₁' : (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr
      P ms₁ C₁)
    (hPC₁ : P ⊆ C₁) (hv_C₁ : v ∈ C₁)
    (hbud : (insert v P).card + tSub.rank + 1 ≤
      P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)
    (ht : ∀ σ, Consistent P bitOf F σ →
      (DecisionTree.node (v, b) t₀ t₁).eval σ ∈ orPebblingCNF verts preds sink ∧
        ((DecisionTree.node (v, b) t₀ t₁).eval σ).eval σ = false)
    (ihSub : ∀ P' F' bitOf', Disjoint P' F' → sink ∈ F' →
      (∀ σ, Consistent P' bitOf' F' σ →
        tSub.eval σ ∈ orPebblingCNF verts preds sink ∧ (tSub.eval σ).eval σ = false) →
      ∃ ms C, (blackPebbleGame G (P'.card + tSub.rank + 1)).MTr P' ms C ∧
        P' ⊆ C ∧ ∃ x ∈ F', x ∈ C)
    (heval : ∀ σ, Consistent (insert v P) (Function.update bitOf v bv) F σ →
      tSub.eval σ = (DecisionTree.node (v, b) t₀ t₁).eval σ) :
    ∃ ms C,
      (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr P ms C ∧
      P ⊆ C ∧ ∃ x ∈ F, x ∈ C := by
  let P' : Finset V := insert v P
  have hP'_sub : P' ⊆ C₁ := Finset.insert_subset_iff.mpr ⟨hv_C₁, hPC₁⟩
  rcases exists_blackPebbleGame_mTr_sdiff (G := G)
      (card_le_of_blackPebbleGame_mTr hmtr₁' (by omega)) (C₁ \ P') with ⟨ms₂, hmtr₂⟩
  rw [Finset.sdiff_sdiff_eq_self hP'_sub] at hmtr₂
  have htSub : ∀ σ, Consistent P' (Function.update bitOf v bv) F σ →
      tSub.eval σ ∈ orPebblingCNF verts preds sink ∧ (tSub.eval σ).eval σ = false := fun σ hσ => by
    rw [heval σ hσ]
    exact ht σ ⟨fun u hu => by
      simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hu hvP) bv bitOf] using
        hσ.1 u (Finset.mem_insert_of_mem hu), hσ.2⟩
  rcases ihSub P' F (Function.update bitOf v bv) (Finset.disjoint_insert_left.2 ⟨hvF, hdisj⟩)
      hsink htSub with ⟨ms₃, C₃, hmtr₃, hP'C₃, hx₃⟩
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
  have hrank₀ : t₀.rank ≤ (DecisionTree.node (v, b) t₀ t₁).rank := by
    rw [hrank_eq]
    split_ifs <;> omega
  have ht₀_F' : ∀ σ, Consistent P bitOf (insert v F) σ →
      t₀.eval σ ∈ orPebblingCNF verts preds sink ∧ (t₀.eval σ).eval σ = false := fun σ hσ => by
    have hstep := ht σ ⟨hσ.1, fun w hw => hσ.2 w (Finset.mem_insert_of_mem hw)⟩
    simpa [DecisionTree.eval_node, hσ.eval_mem_F (Finset.mem_insert_self v F) b] using hstep
  rcases ih₀ P (insert v F) bitOf (Finset.disjoint_insert_right.2 ⟨hvP, hdisj⟩)
      (Finset.mem_insert_of_mem hsink) ht₀_F' with ⟨ms₁, C₁, hmtr₁, hPC₁, x₁, hx₁_mem, hx₁_C₁⟩
  have hmtr₁' :
      (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr P ms₁ C₁ :=
    blackPebbleGame_mTr_mono (by omega) hmtr₁
  rcases Finset.mem_insert.mp hx₁_mem with rfl | hx₁F
  · have hP'_card := Finset.card_insert_of_notMem hvP
    by_cases hlt : t₀.rank < t₁.rank
    · refine blackPebble_descend_after_pebble hdisj hsink hvP hvF hmtr₁' hPC₁ hx₁_C₁
        (bv := !b) (by rw [hP'_card, hrank_eq]; split_ifs <;> omega) ht ih₀ fun σ hσ => ?_
      have hval := hσ.eval_mem_P (Finset.mem_insert_self x₁ P) b
      simp [Function.update_self, DecisionTree.eval_node, hval]
    · refine blackPebble_descend_after_pebble hdisj hsink hvP hvF hmtr₁' hPC₁ hx₁_C₁
        (bv := b) (by rw [hP'_card, hrank_eq]; split_ifs <;> omega) ht ih₁ fun σ hσ => ?_
      have hval := hσ.eval_mem_P (Finset.mem_insert_self x₁ P) b
      simp [Function.update_self, DecisionTree.eval_node, hval]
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
    intro P F bitOf hdisj hsink ht
    exact blackPebble_step_of_leaf hpreds c hdisj hsink fun σ hσ => by
      simpa only [DecisionTree.eval_leaf] using ht σ hσ
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨v, b⟩
    intro P F bitOf hdisj hsink ht
    have hrank_eq := DecisionTree.rank_node (v, b) t₀ t₁
    have hrank₀ : t₀.rank ≤ (DecisionTree.node (v, b) t₀ t₁).rank := by
      rw [hrank_eq]
      split_ifs <;> omega
    have hrank₁ : t₁.rank ≤ (DecisionTree.node (v, b) t₀ t₁).rank := by
      rw [hrank_eq]
      split_ifs <;> omega
    have descend (c : Bool) (hval : ∀ σ, Consistent P bitOf F σ → σ (v, b) = c) :
        ∃ ms C, (blackPebbleGame G (P.card + (DecisionTree.node (v, b) t₀ t₁).rank + 1)).MTr
          P ms C ∧ P ⊆ C ∧ ∃ x ∈ F, x ∈ C := by
      cases c
      · rcases ih₀ P F bitOf hdisj hsink (fun σ hσ => by
            simpa [DecisionTree.eval_node, hval σ hσ] using ht σ hσ) with ⟨ms, C, hmtr, hPC, hx⟩
        exact ⟨ms, C, blackPebbleGame_mTr_mono (by omega) hmtr, hPC, hx⟩
      · rcases ih₁ P F bitOf hdisj hsink (fun σ hσ => by
            simpa [DecisionTree.eval_node, hval σ hσ] using ht σ hσ) with ⟨ms, C, hmtr, hPC, hx⟩
        exact ⟨ms, C, blackPebbleGame_mTr_mono (by omega) hmtr, hPC, hx⟩
    by_cases hvP : v ∈ P
    · exact descend (b == bitOf v) fun σ hσ => hσ.eval_mem_P hvP b
    · by_cases hvF : v ∈ F
      · exact descend false fun σ hσ => hσ.eval_mem_F hvF b
      · exact blackPebble_step_of_node_unseen hdisj hsink hvP hvF ht ih₀ ih₁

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
  rcases exists_blackPebbleGame_mTr_of_consistent hpreds t ∅ {sink} (fun _ => false)
      (Finset.disjoint_empty_left {sink}) (Finset.mem_singleton_self sink)
      (fun σ _ => ht σ) with ⟨ms, C, hmtr, _, x, hx_mem, hx_C⟩
  simp only [Finset.card_empty, Nat.zero_add] at hmtr
  rw [Finset.mem_singleton] at hx_mem
  subst hx_mem
  exact ⟨ms, C, hmtr, hx_C⟩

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
    Cslib.Pebbling.blackPebblingPrice G sink ≤ d.strahler + 1 := by
  have hprice :=
    blackPebblingPrice_le_rank_add_one_orPebblingCNF hpreds d.findsFalsifiedClause_toDecisionTree
  rwa [← d.strahler_eq_rank_toDecisionTree] at hprice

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
  have hle : Cslib.Pebbling.blackPebblingPrice G sink ≤ ((d.strahler + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast blackPebblingPrice_le_strahler_add_one_orPebblingCNF hpreds d
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle, ?_⟩
  exact (Nat.pow_le_pow_right (by omega) (ENat.toNat_le_of_le_natCast hle)).trans
    d.two_pow_strahler_add_one_le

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
  have hle : Cslib.Pebbling.blackPebblingPrice G sink ≤ ((t.rank + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast blackPebblingPrice_le_rank_add_one_orPebblingCNF hpreds ht
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle, ?_⟩
  have hle_nat := ENat.toNat_le_of_le_natCast hle
  have hsub : (Cslib.Pebbling.blackPebblingPrice G sink).toNat - 1 ≤ t.rank := by omega
  exact (Nat.pow_le_pow_right (by omega) hsub).trans t.two_pow_rank_le_leafCount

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
    obtain ⟨_, hc_true⟩ := ht (fun _ => true)
    simp only [DecisionTree.eval_leaf] at hc_mem hc_false hc_true
    rcases List.mem_append.mp hc_mem with hc_vert | hc_sink
    · rcases List.mem_flatMap.mp hc_vert with ⟨v, _, hcv⟩
      have hlit := (Clause.eval_eq_false_iff (fun _ => true) c).1 hc_true _
        (mem_vertexOrClauses_pos hcv false)
      cases hlit
    · simp only [sinkOrClauses, List.mem_cons, List.not_mem_nil, or_false] at hc_sink
      rcases hc_sink with rfl | rfl <;>
        exact Bool.noConfusion ((Clause.eval_eq_false_iff (fun _ => false) _).1 hc_false _
          List.mem_cons_self)
  | node _ t₀ t₁ =>
    have h0 : 1 ≤ t₀.leafCount := Nat.one_le_two_pow.trans t₀.two_pow_rank_le_leafCount
    have h1 : 1 ≤ t₁.leafCount := Nat.one_le_two_pow.trans t₁.two_pow_rank_le_leafCount
    simp only [DecisionTree.leafCount]
    omega

/-- Tree-like Resolution lower bound on Cook's height-`h` pyramid `Π_h`: for every `h : ℕ`, every
tree-like refutation `d` of `pyramidOrPebblingCNF h` satisfies `2 ^ (h + 2) ≤ d.size + 1`
[Cook1974, BonetEstebanGalesiJohannsen2000, BenSassonImpagliazzoWigderson2004]. -/
theorem two_pow_le_size_add_one_pyramidOrPebblingCNF {h : ℕ}
    (d : (pyramidOrPebblingCNF h).Derivation []) :
    2 ^ (h + 2) ≤ d.size + 1 := by
  cases h with
  | zero =>
    have hleaf := two_le_leafCount_pyramidOrPebblingCNF_zero d.findsFalsifiedClause_toDecisionTree
    have h2 := d.two_mul_leafCount_toDecisionTree
    omega
  | succ h' =>
    have hlb := (two_pow_blackPebblingPrice_le_size_add_one_orPebblingCNF
      (G := Cslib.Pebbling.pyramid (h' + 1))
      (fun u v hadj => (PyramidVertex.mem_preds_iff_adj (h' + 1) u v).2 hadj) d).2
    rw [Cslib.Pebbling.blackPebblingPrice_pyramid_top (Nat.succ_ne_zero h'),
      show ((h' + 1 : ℕ) : ℕ∞) + 2 = ((h' + 1 + 2 : ℕ) : ℕ∞) by norm_cast,
      ENat.toNat_natCast] at hlb
    exact hlb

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
    have hlb := (two_pow_blackPebblingPrice_sub_one_le_leafCount_orPebblingCNF
      (G := Cslib.Pebbling.pyramid (h' + 1))
      (fun u v hadj => (PyramidVertex.mem_preds_iff_adj (h' + 1) u v).2 hadj) ht).2
    rw [Cslib.Pebbling.blackPebblingPrice_pyramid_top (Nat.succ_ne_zero h'),
      show ((h' + 1 : ℕ) : ℕ∞) + 2 = ((h' + 1 + 2 : ℕ) : ℕ∞) by norm_cast,
      ENat.toNat_natCast] at hlb
    have hsub : h' + 1 + 2 - 1 = h' + 1 + 1 := by omega
    rwa [hsub] at hlb

section RelabelTransfers

private theorem treeLike_size_lb_relabel_of_injective {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) {φ : CNF V} {B : ℕ}
    (hlb : ∀ d : φ.Derivation [], B ≤ d.size + 1)
    (d : (φ.relabel f).Derivation []) :
    B ≤ d.size + 1 := by
  rcases CNF.Derivation.exists_size_eq_of_relabel hf d with ⟨d', hEq⟩
  rw [← hEq]
  exact hlb d'

private theorem dpll_leafCount_lb_relabel_of_injective {V W : Type*}
    {f : V → W} (hf : Function.Injective f) {φ : CNF V} {B : ℕ}
    (hlb : ∀ t : DecisionTree V (Clause V), t.FindsFalsifiedClause φ → B ≤ t.leafCount)
    (t : DecisionTree W (Clause W)) (ht : t.FindsFalsifiedClause (φ.relabel f)) :
    B ≤ t.leafCount := by
  classical
  obtain ⟨d, hd⟩ := ht.exists_derivation_leafCount_le
  obtain ⟨d', hs⟩ := CNF.Derivation.exists_size_eq_of_relabel hf d
  have h₁ := d.two_mul_leafCount_toDecisionTree
  have h₂ := d'.two_mul_leafCount_toDecisionTree
  have hle := hlb d'.toDecisionTree d'.findsFalsifiedClause_toDecisionTree
  omega

end RelabelTransfers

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

section SuperpolyArithmetic

/-- For every polynomial `C * N ^ k` in `N = (h + 1) * (h + 2)`, `2 ^ (h + 1)` eventually
exceeds `C * N ^ k` (via `Cslib.PolynomiallyBounded.eventually_lt_two_pow`). -/
private theorem exists_superpoly_pyramid_threshold (k C : ℕ) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h → C * ((h + 1) * (h + 2)) ^ k < 2 ^ (h + 1) := by
  have hp : Cslib.PolynomiallyBounded fun n : ℕ => 2 * C * n ^ (2 * k) := by fun_prop
  rcases Filter.eventually_atTop.1 hp.eventually_lt_two_pow with ⟨n₀, hn₀⟩
  refine ⟨max 1 n₀, le_max_left 1 n₀, ?_⟩
  intro h hh
  have hge : n₀ ≤ h + 2 := le_trans (le_max_right 1 n₀) (by omega)
  have hdom := hn₀ (h + 2) hge
  have hbase : (h + 1) * (h + 2) ≤ (h + 2) ^ 2 := by nlinarith
  have hpow : ((h + 1) * (h + 2)) ^ k ≤ (h + 2) ^ (2 * k) := by
    calc
      ((h + 1) * (h + 2)) ^ k ≤ ((h + 2) ^ 2) ^ k := Nat.pow_le_pow_left hbase k
      _ = (h + 2) ^ (2 * k) := (pow_mul (h + 2) 2 k).symm
  have hmul : 2 * (C * ((h + 1) * (h + 2)) ^ k) < 2 * 2 ^ (h + 1) := by
    have h2pow : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by
      rw [pow_succ]
      ring
    rw [← h2pow]
    calc
      2 * (C * ((h + 1) * (h + 2)) ^ k)
          = (2 * C) * ((h + 1) * (h + 2)) ^ k := by ring
      _ ≤ (2 * C) * (h + 2) ^ (2 * k) := Nat.mul_le_mul_left _ hpow
      _ < 2 ^ (h + 2) := hdom
  omega

/-- Clause count `2 * h ^ 2 + 3 * h + 3` is at most `2 * N` for `N = (h + 1) * (h + 2)`. -/
private theorem pyramid_clause_count_le_two_mul_vars (h : ℕ) :
    2 * h ^ 2 + 3 * h + 3 ≤ 2 * ((h + 1) * (h + 2)) := by
  nlinarith

/-- General Resolution proof size `5 * h ^ 2 + 6 * h + 5` is at most `5 * N` for
`N = (h + 1) * (h + 2)`. -/
private theorem pyramid_res_size_le_five_mul_vars (h : ℕ) :
    5 * h ^ 2 + 6 * h + 5 ≤ 5 * ((h + 1) * (h + 2)) := by
  nlinarith

end SuperpolyArithmetic

section MainSeparation

private theorem cnf_separation_relabel_of_equiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) {φ : CNF V} {m w s r B_tree B_dpll : ℕ}
    (hunsat : ¬ φ.Satisfiable)
    (hlen : φ.length = m)
    (hwid : ∀ c ∈ φ, c.width ≤ w)
    (href : ∃ ls : List (Clause V), φ.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ s ∧ ∀ c ∈ ls, c.width ≤ r)
    (htree : ∀ d : φ.Derivation [], B_tree ≤ d.size + 1)
    (hdpll : ∀ t : DecisionTree V (Clause V), t.FindsFalsifiedClause φ → B_dpll ≤ t.leafCount) :
    ¬ (φ.relabel e).Satisfiable ∧
    (φ.relabel e).length = m ∧
    (∀ c ∈ φ.relabel e, c.width ≤ w) ∧
    (∃ ls : List (Clause W),
      (φ.relabel e).IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ s ∧ ∀ c ∈ ls, c.width ≤ r) ∧
    (∀ d : (φ.relabel e).Derivation [], B_tree ≤ d.size + 1) ∧
    (∀ t : DecisionTree W (Clause W),
      t.FindsFalsifiedClause (φ.relabel e) → B_dpll ≤ t.leafCount) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hsat
    exact hunsat ((CNF.satisfiable_relabel e.injective φ).mp hsat)
  · exact (List.length_map _).trans hlen
  · intro c hc
    rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    rw [Clause.width_relabel e.injective]
    exact hwid c₀ hc₀
  · obtain ⟨ls, hp, hnil, hlen', hrwid⟩ := href
    refine ⟨ls.map (Clause.relabel e), hp.relabel e.injective,
      List.mem_map.2 ⟨[], hnil, rfl⟩, (List.length_map _).trans_le hlen', fun c hc => ?_⟩
    rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    rw [Clause.width_relabel e.injective]
    exact hrwid c₀ hc₀
  · exact treeLike_size_lb_relabel_of_injective e.injective htree
  · exact dpll_leafCount_lb_relabel_of_injective e.injective hdpll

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
  obtain ⟨hunsat, hlen, hwid, href, htree, hdpll⟩ :=
    pyramid_or_pebbling_tree_vs_general_resolution_separation h
  exact cnf_separation_relabel_of_equiv (pyramidOrVarEquiv h)
    hunsat hlen hwid href htree hdpll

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
  rcases exists_superpoly_pyramid_threshold k C with ⟨h₀, hh₀, hdom⟩
  refine ⟨h₀, hh₀, ?_⟩
  intro h hh
  obtain ⟨hunsat, hlen, hwid, ⟨ls, hp, hnil, hsz, hrwid⟩, htree, hdpll⟩ :=
    pyramidOrPebblingCNFFin_separation h
  have hgt := hdom h hh
  refine ⟨hunsat, ?_, hwid, ⟨ls, hp, hnil, hsz.trans (pyramid_res_size_le_five_mul_vars h), hrwid⟩,
    ?_, ?_⟩
  · rw [hlen]
    exact pyramid_clause_count_le_two_mul_vars h
  · intro d
    have hd := htree d
    have hpow : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by
      rw [pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
    omega
  · intro t ht
    exact lt_of_lt_of_le hgt (hdpll t ht)

end MainSeparation

end Cslib.Logic.PL.CNF.PyramidOrPebbling

end
