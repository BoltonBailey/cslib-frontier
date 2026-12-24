/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.WeisfeilerLeman
public import CslibFrontier.Foundations.ModelTheory.Graph
public import CslibFrontier.Logics.FirstOrder.FiniteVariable.BijectiveGame
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth
import CslibFrontier.Logics.FirstOrder.FiniteVariable.ColorRefinement
import CslibFrontier.Logics.FirstOrder.FiniteVariable.WeisfeilerLeman
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Weisfeiler–Leman indistinguishability and Sherali–Adams lower bounds for Graph Isomorphism

This file establishes one direction of the Atserias–Maneva / Grohe–Otto bridge from the
`k`-dimensional Weisfeiler–Leman algorithm (`k`-WL), `(k + 1)`-variable counting logic `C^{k+1}`,
and Hella's bijective `(k + 1)`-pebble game to static Sherali–Adams relaxations for Graph
Isomorphism ([AtseriasManeva2013]; [GroheOtto2015]).

## Scope and deviations from the literature

* **One direction only.** We prove the soundness/lower-bound direction: `k`-WL equivalence (or
  equivalently `C^{k+1}` sentence equivalence or a Duplicator win in the infinite `(k + 1)`-pebble
  bijective game from `∅`) implies degree-`k` static Sherali–Adams feasibility for the augmented
  graph-isomorphism polynomial system `(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)`, and
  degree-`(k + 1)` feasibility for the quadratic subsystem
  `(SOS.Psatz.boxIneqs (V × W) R, isoQuadEqs G H)`. We do **not**
  formalize the converse implication (`SA_k ⇒ C^k` / `(k - 1)`-WL) of [AtseriasManeva2013] and
  [GroheOtto2015].
* **Polynomial formulation.** Rather than the lifted-variable LP hierarchy with explicit `y_S`
  variables, we work directly with static Sherali–Adams refutations (`RefutableInDegree`) and
  pseudo-expectations (`PseudoExpectation`) over the augmented polynomial system `isoEqs G H`
  (including the degree-`1` adjacency-commutation equations `A_G X = X A_H`), valid over every
  strictly ordered commutative ring (`ℤ`, `ℚ`, `ℝ`).

## Graph isomorphism polynomial system

For finite simple graphs `G : SimpleGraph V` and `H : SimpleGraph W` over a commutative ring `R`,
we introduce variables `X (v, w)` indexed by `V × W` with:
* **Box inequalities** `SOS.Psatz.boxIneqs (V × W) R`: `X e ≥ 0` and `1 - X e ≥ 0` for all
  `e : V × W`.
* **Quadratic isomorphism equations** `SheraliAdams.isoQuadEqs G H`:
  - Boolean axioms `X e ^ 2 - X e = 0` (`SOS.Psatz.booleanAxioms`),
  - row sums `∑ w : W, X (v, w) - 1 = 0` (`SheraliAdams.isoRowPoly`),
  - column sums `∑ v : V, X (v, w) - 1 = 0` (`SheraliAdams.isoColPoly`),
  - partial-isomorphism compatibility `X e₁ * X e₂ = 0` whenever `e₁, e₂ : V × W` violate
    functionality, injectivity, or adjacency preservation (`SheraliAdams.isoIncompatible`).
* **Full graph isomorphism equations** `SheraliAdams.isoEqs G H`: `isoQuadEqs G H` together with the
  degree-`1` adjacency-commutation equations `(A_G X - X A_H)_{v,w} = 0`
  (`SheraliAdams.isoAdjPoly`), which make degree-`1` Sherali–Adams capture Tinhofer's fractional
  isomorphism relaxation.

Over any strictly ordered commutative ring `R`, `(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)` has a
common solution (necessarily `{0, 1}`-valued) if and only if `Nonempty (G ≃g H)`
(`SheraliAdams.exists_eval_isoEqs_iff`), so any Sherali–Adams refutation certifies non-isomorphism
(`SheraliAdams.isEmpty_iso_of_refutableInDegree_iso`). Graphs with different vertex counts or
different edge counts are refuted in degree `1` over any strictly ordered field
(`SheraliAdams.refutableInDegree_one_iso_of_card_ne`,
`SheraliAdams.refutableInDegree_one_iso_of_edgeCount_ne`).

## The Atserias–Maneva / Grohe–Otto implication (level-to-degree convention)

**Source & convention mapping ([AtseriasManeva2013]; [GroheOtto2015]):** This module formalizes the
one-directional implication from `k`-dimensional Weisfeiler–Leman (`k`-WL, equivalent to `C^{k+1}`
and the `(k + 1)`-pebble bijective game) to feasibility of static Sherali–Adams at **total
polynomial degree `k`** in `SheraliAdams.RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R)
(isoEqs G H) k` (for the
augmented system `isoEqs` including degree-`1` `A_G X = X A_H`, where degree `1` captures
Tinhofer's fractional isomorphism, and total degree `k + 1` for `isoQuadEqs`). The converse
algorithmic direction (`SA_k ⇒ C^k`) is not formalized here.

Suppose Duplicator wins the infinite `(k + 1)`-pebble bijective game from `∅` between finite
nonempty graphs `G` and `H` (equivalently, `G` and `H` have the same `k`-WL histogram in every
round, or satisfy the same `C^{k+1}` sentences). For every `m ≤ k + 1` and `m`-tuples
`u : Fin m → V`, `w : Fin m → W`, let `u ~ w` denote that Duplicator wins the infinite
`(k + 1)`-pebble bijective game with the first `m` pebbles placed on `u` and `w`. Because `~` is an
equivalence relation on `(Fin m → V) ⊕ (Fin m → W)` whose classes in `G` and `H` have equal
positive cardinality, weighting each winning pair `(u, w)` by `1 / |[u]_G|` produces:
1. A degree-`k` Sherali–Adams `PseudoExpectation` for `(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)`
   (`SheraliAdams.wlPseudoExpectation`), and a degree-`(k + 1)` `PseudoExpectation` for
   `(SOS.Psatz.boxIneqs (V × W) R, isoQuadEqs G H)` (`SheraliAdams.wlQuadPseudoExpectation`) over
   any strictly ordered field `R`.
2. Clearing the common denominator `(|V| ^ (k + 1))!`, unconditional non-refutability over every
   strictly ordered commutative ring (`ℤ`, `ℚ`, `ℝ`): `k`-WL equivalence, `C^{k+1}` sentence
   equivalence, or a Duplicator win in the infinite `(k + 1)`-pebble bijective game implies
   `¬ SheraliAdams.RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs G H) k`
   (`SheraliAdams.not_refutableInDegree_iso_of_wlHistogram_eq`,
   `SheraliAdams.not_refutableInDegree_iso_of_bijPebbleWinsForever`,
   `SheraliAdams.not_refutableInDegree_iso_of_countingFormula_equiv`).
3. Instantiating on the Cai–Fürer–Immerman families of
   `CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI` and `CFI.LinearWidth` gives unconditional
   Sherali–Adams degree lower bounds for Graph Isomorphism: on `cfiEven k` vs `cfiOdd k`
   (`SheraliAdams.not_refutableInDegree_iso_cfiEven_cfiOdd`), an `Ω(√N)` torus lower bound on
   `14 * (2 * k + 3) ^ 2` vertices (`SheraliAdams.exists_nonisomorphic_not_refutableInDegree_iso`),
   and an `Ω(N)` linear-degree lower bound
   (`SheraliAdams.exists_nonisomorphic_linear_degree_not_refutableInDegree_iso`).

## Main definitions

* `Cslib.Logic.PL.SheraliAdams.isoQuadEqs`,
  `Cslib.Logic.PL.SheraliAdams.isoEqs`: the graph isomorphism polynomial constraint system (paired
  with `Cslib.Logic.PL.SOS.Psatz.boxIneqs`).
* `Cslib.Logic.PL.SheraliAdams.wlPseudoExpectation`,
  `Cslib.Logic.PL.SheraliAdams.wlQuadPseudoExpectation`: Atserias–Maneva / Grohe–Otto
  pseudo-expectations from `k`-WL equivalence.

## Main results

* `Cslib.Logic.PL.SheraliAdams.exists_eval_isoEqs_iff`,
  `Cslib.Logic.PL.SheraliAdams.isEmpty_iso_of_refutableInDegree_iso`: soundness of the encoding.
* `Cslib.Logic.PL.SheraliAdams.refutableInDegree_one_iso_of_card_ne`,
  `Cslib.Logic.PL.SheraliAdams.refutableInDegree_one_iso_of_edgeCount_ne`: degree-`1` refutations
  for vertex-count and edge-count mismatches.
* `Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_iso_of_bijPebbleWinsForever`,
  `Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_iso_of_wlHistogram_eq`,
  `Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_iso_of_countingFormula_equiv`: the
  Atserias–Maneva / Grohe–Otto bridge (one direction).
* `Cslib.Logic.PL.SheraliAdams.not_refutableInDegree_iso_cfiEven_cfiOdd`,
  `Cslib.Logic.PL.SheraliAdams.exists_nonisomorphic_not_refutableInDegree_iso`,
  `Cslib.Logic.PL.SheraliAdams.exists_nonisomorphic_linear_degree_not_refutableInDegree_iso`:
  unconditional CFI Sherali–Adams degree lower bounds up to `Ω(N)`.

## References

* [A. Atserias, E. Maneva, *Sherali–Adams relaxations and indistinguishability in counting
  logics*][AtseriasManeva2013]
* [M. Grohe, M. Otto, *Pebble games and linear equations*][GroheOtto2015]
* [J.-Y. Cai, M. Fürer, N. Immerman, *An optimal lower bound on the number of variables for graph
  identification*][CaiFurerImmerman1992]
-/

public section

namespace Cslib.Logic.PL.SheraliAdams

open MvPolynomial Finset FirstOrder Language Structure SimpleGraph Cslib.Logic.FO

/-! ### 1. Graph isomorphism polynomial system and soundness -/

section IsoSystem

variable {V W R : Type*} [CommRing R]

/-- The row-sum equation `∑ w : W, X (v, w) - 1 = 0` for `v : V`. -/
@[expose] noncomputable def isoRowPoly [Fintype W] (v : V) : MvPolynomial (V × W) R :=
  (∑ w : W, X (v, w)) - 1

/-- The column-sum equation `∑ v : V, X (v, w) - 1 = 0` for `w : W`. -/
@[expose] noncomputable def isoColPoly [Fintype V] (w : W) : MvPolynomial (V × W) R :=
  (∑ v : V, X (v, w)) - 1

/-- Two vertex-pair assignments `p, q : V × W` are **incompatible** for a graph isomorphism from `G`
to `H` if they violate functionality, injectivity, or adjacency preservation. -/
@[expose] def isoIncompatible (G : SimpleGraph V) (H : SimpleGraph W) (p q : V × W) : Prop :=
  (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ ¬ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2)

theorem not_isoIncompatible_iff {G : SimpleGraph V} {H : SimpleGraph W} {p q : V × W} :
    ¬ isoIncompatible G H p q ↔
      (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2) := by
  unfold isoIncompatible
  tauto

/-- A finite set `S ⊆ V × W` is a **partial isomorphism** between `G` and `H` if no two pairs in
`S` are incompatible. -/
private def IsPartialIso (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset (V × W)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ isoIncompatible G H p q

private theorem isPartialIso_iff {G : SimpleGraph V} {H : SimpleGraph W} {S : Finset (V × W)} :
    IsPartialIso G H S ↔
      ∀ p ∈ S, ∀ q ∈ S, (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2) := by
  simp only [IsPartialIso, not_isoIncompatible_iff]

open Classical in
/-- The degree-`1` adjacency-commutation equation `(A_G X - X A_H)_{v,w} = 0`. -/
@[expose] noncomputable def isoAdjPoly [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (w : W) : MvPolynomial (V × W) R :=
  (∑ v' ∈ Finset.univ.filter (G.Adj v), X (v', w)) -
    (∑ w' ∈ Finset.univ.filter (H.Adj w), X (v, w'))

/-- The quadratic graph-isomorphism equations: Boolean axioms, row sums, column sums, and
pairwise partial-isomorphism compatibility `X e₁ * X e₂ = 0`. -/
@[expose] noncomputable def isoQuadEqs [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) : Set (MvPolynomial (V × W) R) :=
  SOS.Psatz.booleanAxioms (V × W) R ∪
    Set.range (isoRowPoly (W := W) (R := R)) ∪
    Set.range (isoColPoly (V := V) (R := R)) ∪
    {p | ∃ e₁ e₂ : V × W, isoIncompatible G H e₁ e₂ ∧ p = X e₁ * X e₂}

/-- The full graph-isomorphism equation set: `isoQuadEqs G H` together with the degree-`1`
adjacency-commutation equations `(A_G X - X A_H)_{v,w} = 0`. -/
@[expose] noncomputable def isoEqs [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) : Set (MvPolynomial (V × W) R) :=
  isoQuadEqs G H ∪ {p | ∃ v : V, ∃ w : W, p = isoAdjPoly G H v w}

theorem isoQuadEqs_subset_isoEqs [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (isoQuadEqs G H : Set (MvPolynomial (V × W) R)) ⊆ isoEqs G H :=
  Set.subset_union_left

theorem booleanAxioms_subset_isoQuadEqs [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    SOS.Psatz.booleanAxioms (V × W) R ⊆ isoQuadEqs G H :=
  fun _ h => Or.inl (Or.inl (Or.inl h))

theorem isoRowPoly_mem_isoQuadEqs [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) : (isoRowPoly (W := W) (R := R) v) ∈ isoQuadEqs G H :=
  Or.inl (Or.inl (Or.inr ⟨v, rfl⟩))

theorem isoColPoly_mem_isoQuadEqs [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (w : W) : (isoColPoly (V := V) (R := R) w) ∈ isoQuadEqs G H :=
  Or.inl (Or.inr ⟨w, rfl⟩)

theorem isoCompat_mem_isoQuadEqs [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {e₁ e₂ : V × W} (h : isoIncompatible G H e₁ e₂) :
    (X e₁ * X e₂ : MvPolynomial (V × W) R) ∈ isoQuadEqs G H :=
  Or.inr ⟨e₁, e₂, h, rfl⟩

theorem isoAdjPoly_mem_isoEqs [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) : (isoAdjPoly (R := R) G H v w) ∈ isoEqs G H :=
  Or.inr ⟨v, w, rfl⟩

open Classical in
/-- The `{0, 1}` permutation-matrix assignment induced by a graph isomorphism `e : G ≃g H`. -/
noncomputable def isoEval {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : V × W → R :=
  fun p => if e p.1 = p.2 then 1 else 0

open Classical in
/-- `isoEval e` assigns `1` to matched pairs `(v, e v)` and `0` otherwise. -/
@[simp] theorem isoEval_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (p : V × W) :
    isoEval (R := R) e p = if e p.1 = p.2 then 1 else 0 := by
  rfl

open Classical in
theorem eval_isoEval_mem_boxIneqs [LinearOrder R] [IsOrderedRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : MvPolynomial (V × W) R} (hf : f ∈ SOS.Psatz.boxIneqs (V × W) R) :
    0 ≤ eval (isoEval (R := R) e) f := by
  rcases SOS.Psatz.mem_boxIneqs.1 hf with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;>
    simp only [map_sub, map_one, eval_X, isoEval] <;> split_ifs <;> simp

open Classical in
theorem eval_isoEval_mem_isoEqs [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {g : MvPolynomial (V × W) R} (hg : g ∈ isoEqs G H) :
    eval (isoEval (R := R) e) g = 0 := by
  rcases hg with (((hbool | ⟨v, rfl⟩) | ⟨w, rfl⟩) | ⟨p, q, hinc, rfl⟩) | ⟨v, w, rfl⟩
  · obtain ⟨p, rfl⟩ := SOS.Psatz.mem_booleanAxioms.1 hbool
    simp only [map_sub, map_pow, eval_X, isoEval]
    split_ifs <;> simp
  · simp [isoRowPoly, isoEval]
  · simp [isoColPoly, isoEval, ← e.eq_symm_apply]
  · simp only [map_mul, eval_X, isoEval]
    split_ifs with hp hq
    · exact False.elim (not_isoIncompatible_iff.2
        ⟨hp ▸ hq ▸ e.injective.eq_iff.symm, hp ▸ hq ▸ e.map_adj_iff.symm⟩ hinc)
    all_goals simp
  · simp [isoAdjPoly, isoEval, ← e.eq_symm_apply (x := w), ← e.map_adj_iff, H.adj_comm]

private theorem exists_eq_one_of_eval_sum_X_sub_one {ι σ R : Type*} [Fintype ι] [CommRing R]
    [Nontrivial R] {x : σ → R} (hx01 : ∀ p, x p = 0 ∨ x p = 1) (f : ι → σ)
    (hsum : eval x ((∑ i : ι, (X (f i) : MvPolynomial σ R)) - 1) = 0) :
    ∃ i : ι, x (f i) = 1 := by
  by_contra h
  have h0 : ∀ i : ι, x (f i) = 0 := fun i => (hx01 (f i)).resolve_right fun h1 => h ⟨i, h1⟩
  simp [h0] at hsum

/-- **Soundness of the graph isomorphism polynomial system**: over any integral domain `R`, a
common solution of `isoQuadEqs G H` exists if and only if `G` and `H` are isomorphic. Because
`booleanAxioms ⊆ isoQuadEqs`, every solution is automatically `{0, 1}`-valued. -/
theorem exists_eval_isoQuadEqs_iff [Fintype V] [Fintype W] [IsDomain R]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    (∃ x : V × W → R, ∀ g ∈ isoQuadEqs G H, eval x g = 0) ↔ Nonempty (G ≃g H) := by
  classical
  refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨e⟩ =>
    ⟨isoEval e, fun _ hg => eval_isoEval_mem_isoEqs e (isoQuadEqs_subset_isoEqs G H hg)⟩⟩
  have hx01 (p : V × W) : x p = 0 ∨ x p = 1 := by
    have h := hx _ (booleanAxioms_subset_isoQuadEqs G H (SOS.Psatz.X_sq_sub_X_mem_booleanAxioms p))
    simp only [map_sub, map_pow, eval_X] at h
    exact (mul_eq_zero.1 (by linear_combination h : x p * (x p - 1) = 0)).imp_right sub_eq_zero.1
  choose f hf using fun v => exists_eq_one_of_eval_sum_X_sub_one hx01 (fun w => (v, w))
    (hx _ (isoRowPoly_mem_isoQuadEqs G H v))
  choose g hg using fun w => exists_eq_one_of_eval_sum_X_sub_one hx01 (fun v => (v, w))
    (hx _ (isoColPoly_mem_isoQuadEqs G H w))
  have hcompat {p q : V × W} (hp : x p = 1) (hq : x q = 1) :
      (p.1 = q.1 ↔ p.2 = q.2) ∧ (G.Adj p.1 q.1 ↔ H.Adj p.2 q.2) :=
    not_isoIncompatible_iff.1 fun hinc => one_ne_zero (α := R) <| by
      simpa [hp, hq] using hx _ (isoCompat_mem_isoQuadEqs hinc)
  exact ⟨{
    toFun := f, invFun := g
    left_inv := fun v => ((hcompat (hf v) (hg (f v))).1.2 rfl).symm
    right_inv := fun w => (hcompat (hf (g w)) (hg w)).1.1 rfl
    map_rel_iff' := fun {v₁ v₂} => (hcompat (hf v₁) (hf v₂)).2.symm }⟩

/-- Full soundness of `(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)` over any strictly ordered
commutative ring. -/
theorem exists_eval_isoEqs_iff [Fintype V] [Fintype W] [LinearOrder R] [IsStrictOrderedRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    (∃ x : V × W → R,
        (∀ f ∈ SOS.Psatz.boxIneqs (V × W) R, 0 ≤ eval x f) ∧
        (∀ g ∈ isoEqs G H, eval x g = 0)) ↔
      Nonempty (G ≃g H) :=
  ⟨fun ⟨x, _, hE⟩ => (exists_eval_isoQuadEqs_iff (R := R)).1
      ⟨x, fun _ hg => hE _ (isoQuadEqs_subset_isoEqs G H hg)⟩,
    fun ⟨e⟩ => ⟨isoEval e, fun _ => eval_isoEval_mem_boxIneqs e,
      fun _ => eval_isoEval_mem_isoEqs e⟩⟩

/-- Any static Sherali–Adams refutation of `(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)` certifies
that `G` and `H` are non-isomorphic. -/
theorem isEmpty_iso_of_refutableInDegree_iso [Fintype V] [Fintype W] [LinearOrder R]
    [IsStrictOrderedRing R] {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}
    (h : RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) d) :
    IsEmpty (G ≃g H) :=
  ⟨fun e => h.not_exists_eval ⟨isoEval e,
    fun f hf => eval_isoEval_mem_boxIneqs e hf,
    fun g hg => eval_isoEval_mem_isoEqs e hg,
    fun p => ⟨by simpa using eval_isoEval_mem_boxIneqs (R := R) e (SOS.Psatz.X_mem_boxIneqs p),
      by simpa using eval_isoEval_mem_boxIneqs (R := R) e (SOS.Psatz.one_sub_X_mem_boxIneqs p)⟩⟩⟩

/-- Isomorphic graphs admit a Sherali–Adams `PseudoExpectation` of every degree `d`. -/
noncomputable def Iso.isoPseudoExpectation [Fintype V] [Fintype W] [LinearOrder R]
    [IsOrderedRing R] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    PseudoExpectation (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) d :=
  PseudoExpectation.ofEval (isoEval e)
    (fun _ hf => eval_isoEval_mem_boxIneqs e hf)
    (fun g hg q _ => by rw [map_mul, eval_isoEval_mem_isoEqs e hg, mul_zero])
    (fun p => ⟨by simpa using eval_isoEval_mem_boxIneqs (R := R) e (SOS.Psatz.X_mem_boxIneqs p),
      by simpa using eval_isoEval_mem_boxIneqs (R := R) e (SOS.Psatz.one_sub_X_mem_boxIneqs p)⟩)

/-- `Iso.isoPseudoExpectation` evaluates every polynomial at the permutation indicator
`isoEval e`. -/
@[simp] theorem Iso.isoPseudoExpectation_toLinearMap [Fintype V] [Fintype W] [LinearOrder R]
    [IsOrderedRing R] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    (Iso.isoPseudoExpectation (R := R) e d).toLinearMap =
      (MvPolynomial.aeval (isoEval (R := R) e)).toLinearMap := by
  exact PseudoExpectation.ofEval_toLinearMap ..

/-! ### Degree bounds and degree-`1` refutations for vertex-count / edge-count mismatches -/

theorem totalDegree_isoRowPoly_le [Fintype W] (v : V) :
    (isoRowPoly (W := W) (R := R) v).totalDegree ≤ 1 := by
  total_degree [isoRowPoly]

theorem totalDegree_isoColPoly_le [Fintype V] (w : W) :
    (isoColPoly (V := V) (R := R) w).totalDegree ≤ 1 := by
  total_degree [isoColPoly]

theorem totalDegree_isoAdjPoly_le [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) : (isoAdjPoly (R := R) G H v w).totalDegree ≤ 1 := by
  total_degree [isoAdjPoly]

private theorem sum_C_mul_mem_eqIdeal_one {ι σ R : Type*} [Fintype ι] [CommRing R]
    {E : Set (MvPolynomial σ R)} (c : ι → R) {g : ι → MvPolynomial σ R}
    (hg : ∀ i, g i ∈ E) (hd : ∀ i, (g i).totalDegree ≤ 1) :
    ∑ i : ι, C (c i) * g i ∈ SOS.Psatz.eqIdeal E 1 :=
  sum_mem fun i _ =>
    SOS.Psatz.mul_mem_eqIdeal_of_mem (hg i) ((totalDegree_C_mul_le _ _).trans (hd i))

private theorem refutableInDegree_of_C_mem_eqIdeal {σ R : Type*} [Field R] [LinearOrder R]
    {I E : Set (MvPolynomial σ R)} {d : ℕ} {c : R} (hc : c ≠ 0)
    (h : (C c : MvPolynomial σ R) ∈ SOS.Psatz.eqIdeal E d) : RefutableInDegree I E d := by
  have hneg : (-1 : MvPolynomial σ R) ∈ SOS.Psatz.eqIdeal E d := by
    simpa [← C_mul, neg_mul, inv_mul_cancel₀ hc] using SOS.Psatz.eqIdeal_mono Set.Subset.rfl
      (by rw [totalDegree_C, zero_add]) (SOS.Psatz.mul_mem_eqIdeal (C (-c⁻¹)) h)
  obtain ⟨eqs, hm, hd, hs⟩ := SOS.Psatz.eqIdeal_induction
    (P := fun p => ∃ eqs : List (MvPolynomial σ R × MvPolynomial σ R),
      (∀ t ∈ eqs, t.2 ∈ E) ∧ (∀ t ∈ eqs, (t.1 * t.2).totalDegree ≤ d) ∧
      (eqs.map fun t => t.1 * t.2).sum = p)
    ⟨[], by simp, by simp, by simp⟩
    (fun ⟨lx, hxm, hxd, hxs⟩ ⟨ly, hym, hyd, hys⟩ =>
      ⟨lx ++ ly, fun t ht => (List.mem_append.1 ht).elim (hxm t) (hym t),
        fun t ht => (List.mem_append.1 ht).elim (hxd t) (hyd t), by simp [hxs, hys]⟩)
    (fun {q g} hg hdeg => ⟨[(q, g)], by simp [hg], by simp [hdeg], by simp⟩) hneg
  exact RefutableInDegree.of_list eqs [] hm hd (by simp) (by simp) (by simp) (by simpa using hs)

/-- Graphs of different vertex cardinalities are refuted in Sherali–Adams degree `1` over any
strictly ordered field. -/
theorem refutableInDegree_one_iso_of_card_ne {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card V ≠ Fintype.card W) :
    RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) 1 := by
  refine refutableInDegree_of_C_mem_eqIdeal
    (sub_ne_zero.2 fun h => hcard (Nat.cast_injective h)) ?_
  convert sub_mem
    (sum_C_mul_mem_eqIdeal_one (fun _ : W => (1 : R))
      (fun w => isoQuadEqs_subset_isoEqs G H (isoColPoly_mem_isoQuadEqs G H w))
      totalDegree_isoColPoly_le)
    (sum_C_mul_mem_eqIdeal_one (fun _ : V => (1 : R))
      (fun v => isoQuadEqs_subset_isoEqs G H (isoRowPoly_mem_isoQuadEqs G H v))
      totalDegree_isoRowPoly_le)
    using 1
  simp only [C_1, one_mul, isoColPoly, isoRowPoly, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one, map_sub, map_natCast]
  rw [sum_comm]
  ring

open Classical in
private theorem sum_sum_filter_adj_eq {α β σ R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (A : SimpleGraph α) (g : α → β → MvPolynomial σ R) :
    (∑ b : β, ∑ u : α, ∑ u' ∈ univ.filter (A.Adj u), g u' b) =
      ∑ u' : α, C (#(univ.filter (A.Adj u')) : R) * ∑ b : β, g u' b := by
  simp_rw [sum_filter]
  trans ∑ u' : α, ∑ b : β, ∑ u : α, if A.Adj u' u then g u' b else 0
  · rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      rw [A.adj_comm]
  · refine sum_congr rfl fun u' _ => ?_
    simp_rw [← sum_filter, sum_const, nsmul_eq_mul, map_natCast, ← mul_sum]

open Classical in
/-- Graphs with different sums of vertex degrees (i.e. different edge counts) are refuted in
Sherali–Adams degree `1` over any strictly ordered field using `isoAdjPoly`, `isoRowPoly`, and
`isoColPoly`. -/
theorem refutableInDegree_one_iso_of_edgeCount_ne {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hedge : (∑ v : V, #(Finset.univ.filter (G.Adj v))) ≠
      (∑ w : W, #(Finset.univ.filter (H.Adj w)))) :
    RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) 1 := by
  let degG : V → ℕ := fun v => #(univ.filter (G.Adj v))
  let degH : W → ℕ := fun w => #(univ.filter (H.Adj w))
  refine refutableInDegree_of_C_mem_eqIdeal
    (sub_ne_zero.2 fun h => hedge <|
      Nat.cast_injective (R := R) (by simpa [degG, degH] using h.symm)) ?_
  convert sub_mem (sub_mem
    (sum_C_mul_mem_eqIdeal_one (fun v => (degG v : R))
      (fun v => isoQuadEqs_subset_isoEqs G H (isoRowPoly_mem_isoQuadEqs G H v))
      totalDegree_isoRowPoly_le)
    (sum_C_mul_mem_eqIdeal_one (fun w => (degH w : R))
      (fun w => isoQuadEqs_subset_isoEqs G H (isoColPoly_mem_isoQuadEqs G H w))
      totalDegree_isoColPoly_le))
    (sum_C_mul_mem_eqIdeal_one (fun _ : V × W => (1 : R))
      (fun p => isoAdjPoly_mem_isoEqs G H p.1 p.2)
      fun p => totalDegree_isoAdjPoly_le G H p.1 p.2) using 1
  simp only [C_1, one_mul, Fintype.sum_prod_type, isoAdjPoly, isoRowPoly, isoColPoly, mul_sub,
    mul_one, sum_sub_distrib, map_sub, map_sum]
  rw [show (∑ v : V, ∑ w : W, ∑ v' ∈ univ.filter (G.Adj v), (X (v', w) : MvPolynomial (V × W) R)) =
      ∑ v : V, C (degG v : R) * ∑ w : W, X (v, w) by
    rw [sum_comm]
    exact sum_sum_filter_adj_eq G fun v' w => X (v', w),
    sum_sum_filter_adj_eq H fun w' v => (X (v, w') : MvPolynomial (V × W) R)]
  ring

end IsoSystem

/-! ### 2. Pebble-game equivalence classes and exact fiber counting -/

section PebbleClasses

variable {V W U : Type*}

/-- The first `m` pebble indices `{j : Fin (k + 1) | j.val < m}`. -/
private def prefixSet (k m : ℕ) : Set (Fin (k + 1)) :=
  {j : Fin (k + 1) | j.val < m}

private theorem prefixSet_zero (k : ℕ) : prefixSet k 0 = ∅ :=
  Set.ext fun _ => by simp [prefixSet]

private theorem prefixSet_mono {k m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : prefixSet k m₁ ⊆ prefixSet k m₂ :=
  fun _ hj => lt_of_lt_of_le hj h

private theorem insert_prefixSet {k m : ℕ} (hm : m ≤ k) :
    insert (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) (prefixSet k m) = prefixSet k (m + 1) := by
  ext j
  simp only [Set.mem_insert_iff, prefixSet, Set.mem_ofPred_eq, Fin.ext_iff]
  omega

/-- Padding an `m`-tuple to a `(k + 1)`-tuple using a default vertex `a₀`. -/
private def padTuple {α : Type*} (k : ℕ) {m : ℕ} (t : Fin m → α) (a₀ : α) : Fin (k + 1) → α :=
  fun j => if hj : j.val < m then t ⟨j.val, hj⟩ else a₀

private theorem eqOn_update_padTuple {α : Type*} {k m : ℕ} (hm : m ≤ k) (t : Fin m → α)
    (a₀ c : α) :
    Set.EqOn (Function.update (padTuple k t a₀) ⟨m, Nat.lt_succ_of_le hm⟩ c)
      (padTuple k (Fin.snoc t c) a₀) (prefixSet k (m + 1)) := fun j hj => by
  dsimp only [padTuple]
  rw [dite_eq_left (show j.val < m + 1 from hj)]
  by_cases hjm : j = ⟨m, Nat.lt_succ_of_le hm⟩
  · subst hjm
    simp [Fin.snoc]
  · simp [Function.update_of_ne hjm, padTuple,
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hj) (Fin.val_ne_of_ne hjm), Fin.snoc]

/-- Duplicator wins the infinite `(k + 1)`-pebble bijective game between `G` and `H` with the
first `m` pebbles placed on `u : Fin m → V` and `w : Fin m → W`. -/
private def TupleWin (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) {m : ℕ}
    (u : Fin m → V) (w : Fin m → W) : Prop :=
  ∃ (a : Fin (k + 1) → V) (b : Fin (k + 1) → W),
    (∀ j : Fin (k + 1), ∀ hj : j.val < m, a j = u ⟨j.val, hj⟩ ∧ b j = w ⟨j.val, hj⟩) ∧
    (letI := G.structure; letI := H.structure
      BijPebbleWinsForever Language.graph (prefixSet k m) a b)

private theorem tupleWin_iff_forall [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k m : ℕ} {u : Fin m → V} {w : Fin m → W} :
    TupleWin G H k u w ↔
      ∃ (a : Fin (k + 1) → V) (b : Fin (k + 1) → W),
        (∀ j : Fin (k + 1), ∀ hj : j.val < m, a j = u ⟨j.val, hj⟩ ∧ b j = w ⟨j.val, hj⟩) ∧
        ∀ n, (letI := G.structure; letI := H.structure
          BijPebbleWins Language.graph n (prefixSet k m) a b) := by
  let := G.structure
  let := H.structure
  simp only [TupleWin, BijPebbleWinsForever, genPebbleWinsForever_iff_forall_genPebbleWins]

private theorem tupleWin_iff_pad [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    {u : Fin m → V} {w : Fin m → W} (v₀ : V) (w₀ : W) :
    TupleWin G H k u w ↔
      (letI := G.structure; letI := H.structure
        BijPebbleWinsForever Language.graph (prefixSet k m)
          (padTuple k u v₀) (padTuple k w w₀)) := by
  let := G.structure
  let := H.structure
  refine ⟨fun ⟨a, b, hab, hwin⟩ => genPebbleWinsForever_iff_forall_genPebbleWins.2 fun n =>
      genPebbleWins_congr
        (fun j hj => by simpa [padTuple, show j.val < m from hj] using (hab j hj).1)
        (fun j hj => by simpa [padTuple, show j.val < m from hj] using (hab j hj).2)
        (genPebbleWinsForever_iff_forall_genPebbleWins.1 hwin n),
    fun hwin => ⟨padTuple k u v₀, padTuple k w w₀, fun j hj => by simp [padTuple, hj], hwin⟩⟩

private theorem TupleWin.refl [Nonempty V] {G : SimpleGraph V} {k m : ℕ} (u : Fin m → V) :
    TupleWin G G k u u := by
  let := G.structure
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨padTuple k u v₀, padTuple k u v₀, fun j hj => by simp [padTuple, hj],
    genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.2
      ⟨fun _ a b => a = b,
        ⟨fun h => h ▸ PartialIsoOn.refl _ _, fun h _ => ⟨Equiv.refl V, fun _ => h ▸ rfl⟩⟩, rfl⟩⟩

private theorem TupleWin.symm [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {k m : ℕ} {u : Fin m → V} {w : Fin m → W} (h : TupleWin G H k u w) :
    TupleWin H G k w u := by
  let := G.structure
  let := H.structure
  obtain ⟨a, b, hab, hwin⟩ := tupleWin_iff_forall.1 h
  exact tupleWin_iff_forall.2 ⟨b, a, fun j hj => (hab j hj).symm, fun n => (hwin n).symm⟩

private theorem TupleWin.trans [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} {k m : ℕ} {u : Fin m → V} {w : Fin m → W} {z : Fin m → U}
    (h1 : TupleWin G H k u w) (h2 : TupleWin H K k w z) : TupleWin G K k u z := by
  let := G.structure
  let := H.structure
  let := K.structure
  obtain ⟨a₁, b₁, hab₁, hwin₁⟩ := tupleWin_iff_forall.1 h1
  obtain ⟨b₂, c₂, hbc₂, hwin₂⟩ := tupleWin_iff_forall.1 h2
  exact tupleWin_iff_forall.2 ⟨a₁, c₂, fun j hj => ⟨(hab₁ j hj).1, (hbc₂ j hj).2⟩, fun n =>
    (hwin₁ n).trans <| genPebbleWins_congr
      (fun j hj => (hbc₂ j hj).1.trans (hab₁ j hj).2.symm) (fun _ _ => rfl) (hwin₂ n)⟩

private theorem TupleWin.partialIso {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (hm : m ≤ k + 1) {u : Fin m → V} {w : Fin m → W} (h : TupleWin G H k u w) :
    ∀ i j : Fin m, (u i = u j ↔ w i = w j) ∧ (G.Adj (u i) (u j) ↔ H.Adj (w i) (w j)) := by
  let := G.structure
  let := H.structure
  obtain ⟨a, b, hab, hwin⟩ := h
  exact fun i j => by
    simpa only [(hab (Fin.castLE hm i) i.isLt).1, (hab (Fin.castLE hm i) i.isLt).2,
      (hab (Fin.castLE hm j) j.isLt).1, (hab (Fin.castLE hm j) j.isLt).2, Fin.val_castLE,
      Fin.eta] using
      partialIsoOn_graph_iff.1 (hwin.genPebbleWins 0).partialIsoOn
        (Fin.castLE hm i) i.isLt (Fin.castLE hm j) j.isLt

private theorem TupleWin.init [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    {u : Fin m → V} {v : V} {w : Fin m → W} {z : W}
    (h : TupleWin G H k (Fin.snoc u v) (Fin.snoc w z)) : TupleWin G H k u w := by
  let := G.structure
  let := H.structure
  obtain ⟨a, b, hab, hwin⟩ := tupleWin_iff_forall.1 h
  exact tupleWin_iff_forall.2 ⟨a, b, fun j hj => by
      simpa [Fin.snoc, hj] using hab j (Nat.lt_succ_of_lt hj),
    fun n => (hwin n).of_subset (prefixSet_mono (Nat.le_succ m))⟩

private theorem TupleWin.comp_equiv [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (hm : m ≤ k + 1) (σ : Fin m ≃ Fin m) {u : Fin m → V} {w : Fin m → W}
    (h : TupleWin G H k u w) : TupleWin G H k (u ∘ σ) (w ∘ σ) := by
  let := G.structure
  let := H.structure
  obtain ⟨a, b, hab, hwin⟩ := tupleWin_iff_forall.1 h
  let τ : Fin (k + 1) ≃ Fin (k + 1) :=
    { toFun := fun j =>
        if hj : j.val < m then ⟨(σ ⟨j.val, hj⟩).val, lt_of_lt_of_le (σ _).isLt hm⟩ else j
      invFun := fun j =>
        if hj : j.val < m then ⟨(σ.symm ⟨j.val, hj⟩).val, lt_of_lt_of_le (σ.symm _).isLt hm⟩
        else j
      left_inv := fun j => by by_cases hj : j.val < m <;> simp [hj, (σ _).isLt]
      right_inv := fun j => by by_cases hj : j.val < m <;> simp [hj, (σ.symm _).isLt] }
  have hpre : τ ⁻¹' prefixSet k m = prefixSet k m := Set.ext fun j => by
    simp only [Set.mem_preimage, prefixSet, Set.mem_ofPred_eq, τ, Equiv.coe_fn_mk]
    split_ifs with hj <;> simp [hj, (σ _).isLt]
  exact tupleWin_iff_forall.2 ⟨a ∘ τ, b ∘ τ, fun j hj => by
      have hτ : (τ j).val < m := by simp [τ, hj, (σ _).isLt]
      simpa only [Function.comp_apply,
        show (⟨(τ j).val, hτ⟩ : Fin m) = σ ⟨j.val, hj⟩ from Fin.ext (by simp [τ, hj])]
        using hab (τ j) hτ,
    fun n => hpre ▸ (genPebbleWins_comp_equiv_iff τ).2 (hwin n)⟩

private theorem TupleWin.comp_equiv_iff [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k m : ℕ} (hm : m ≤ k + 1) (σ : Fin m ≃ Fin m) {u : Fin m → V} {w : Fin m → W} :
    TupleWin G H k (u ∘ σ) (w ∘ σ) ↔ TupleWin G H k u w :=
  ⟨fun h => by simpa [Function.comp_assoc] using h.comp_equiv hm σ.symm, fun h => h.comp_equiv hm σ⟩

private theorem TupleWin.exists_equiv_snoc [Finite V] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ} (hm : m ≤ k)
    {u : Fin m → V} {w : Fin m → W} (h : TupleWin G H k u w) :
    ∃ f : V ≃ W, ∀ v : V, TupleWin G H k (Fin.snoc u v) (Fin.snoc w (f v)) := by
  let := G.structure
  let := H.structure
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨I, hI, hImem⟩ := genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.1
    ((tupleWin_iff_pad v₀ w₀).1 h)
  obtain ⟨f, hf⟩ := hI.step hImem ⟨m, Nat.lt_succ_of_le hm⟩
  exact ⟨f, fun v => (tupleWin_iff_pad v₀ w₀).2 <|
    genPebbleWinsForever_iff_forall_genPebbleWins.2 fun n =>
      genPebbleWins_congr (eqOn_update_padTuple hm u v₀ v) (eqOn_update_padTuple hm w w₀ (f v))
        (insert_prefixSet hm ▸ hI.genPebbleWins (hf v) (n := n))⟩

private theorem tupleWin_zero_of_bijPebbleWinsForever {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} {a : Fin (k + 1) → V} {b : Fin (k + 1) → W}
    (h : (letI := G.structure; letI := H.structure; BijPebbleWinsForever Language.graph ∅ a b)) :
    TupleWin G H k Fin.elim0 Fin.elim0 :=
  ⟨a, b, fun _ hj => absurd hj (Nat.not_lt_zero _), by rwa [prefixSet_zero]⟩

private theorem tupleWin_zero_of_wlHistogram_eq [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    TupleWin G H k Fin.elim0 Fin.elim0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  exact tupleWin_zero_of_bijPebbleWinsForever
    (bijPebbleWinsForever_graph_empty_iff_wlHistogram_eq.2 h :
      letI := G.structure; letI := H.structure
      BijPebbleWinsForever Language.graph ∅ (fun _ : Fin (k + 1) => v₀) (fun _ => w₀))

private theorem exists_equiv_tupleWin [Finite V] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    ∀ {m : ℕ}, m ≤ k + 1 → ∃ Φ : (Fin m → V) ≃ (Fin m → W), ∀ u, TupleWin G H k u (Φ u)
  | 0, _ => ⟨Equiv.ofUnique _ _, fun u => by
      simpa only [Subsingleton.elim u Fin.elim0, Subsingleton.elim (Equiv.ofUnique _ _ _) Fin.elim0]
        using h0⟩
  | m + 1, hm => by
    obtain ⟨Φ, hΦ⟩ := exists_equiv_tupleWin h0 (Nat.le_of_succ_le hm)
    choose g hg using fun u => (hΦ u).exists_equiv_snoc (Nat.le_of_succ_le_succ hm)
    exact ⟨{
      toFun := fun t => Fin.snoc (Φ (Fin.init t)) (g (Fin.init t) (t (Fin.last m)))
      invFun := fun s =>
        Fin.snoc (Φ.symm (Fin.init s)) ((g (Φ.symm (Fin.init s))).symm (s (Fin.last m)))
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp },
      fun t => by
        simpa only [Fin.snoc_init_self, Equiv.coe_fn_mk] using hg (Fin.init t) (t (Fin.last m))⟩

private theorem card_eq_of_tupleWin_zero [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) : Fintype.card V = Fintype.card W := by
  obtain ⟨Φ, _⟩ := exists_equiv_tupleWin h0 (m := 1) (Nat.succ_le_succ (Nat.zero_le k))
  simpa using Fintype.card_congr Φ

open Classical in
/-- The `TupleWin`-matching class of `u : Fin m → V` inside `H`. -/
private noncomputable def winClass [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    {m : ℕ} (u : Fin m → V) : Finset (Fin m → W) :=
  Finset.univ.filter fun w => TupleWin G H k u w

open Classical in
/-- The extension fiber of `w` inside `H` matching `Fin.snoc u v`. -/
private noncomputable def winExt [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    {m : ℕ} (u : Fin m → V) (v : V) (w : Fin m → W) : Finset W :=
  Finset.univ.filter fun z => TupleWin G H k (Fin.snoc u v) (Fin.snoc w z)

open Classical in
private theorem card_winClass_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) {m : ℕ}
    (u : Fin m → V) : 0 < #(winClass G G k u) :=
  Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, TupleWin.refl u⟩⟩

open Classical in
private theorem card_filter_eq_of_equiv_iff {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} {Q : β → Prop} (Φ : α ≃ β) (hiff : ∀ x, P x ↔ Q (Φ x)) :
    #(Finset.univ.filter Q) = #(Finset.univ.filter P) := by
  simpa only [Fintype.card_subtype] using (Fintype.card_congr (Equiv.subtypeEquiv Φ hiff)).symm

open Classical in
private theorem card_winClass_eq_of_tupleWin [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) (hm : m ≤ k + 1)
    {u : Fin m → V} {w : Fin m → W} (huw : TupleWin G H k u w) :
    #(winClass G G k u) = #(winClass H H k w) := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_tupleWin h0 hm
  exact (card_filter_eq_of_equiv_iff Φ fun u' =>
      ⟨(·.trans (hΦ u')), (·.trans (hΦ u').symm)⟩).symm.trans <|
    congrArg Finset.card <| Finset.ext fun _ => by
      simp only [winClass, mem_filter, mem_univ, true_and]
      exact ⟨huw.symm.trans, huw.trans⟩

open Classical in
private theorem card_winClass_comp_equiv [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    (hm : m ≤ k + 1) (σ : Fin m ≃ Fin m) (u : Fin m → V) :
    #(winClass G G k (u ∘ σ)) = #(winClass G G k u) :=
  card_filter_eq_of_equiv_iff (Equiv.arrowCongr σ.symm (Equiv.refl V)) fun _ =>
    (TupleWin.comp_equiv_iff hm σ).symm

open Classical in
private theorem card_winExt_eq [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ} (hm : m ≤ k)
    {u : Fin m → V} (v : V) {w : Fin m → W} (huw : TupleWin G H k u w) :
    #(winExt G H k u v w) = #(winExt G G k u v u) := by
  obtain ⟨f, hf⟩ := huw.exists_equiv_snoc hm
  exact card_filter_eq_of_equiv_iff f fun v' => ⟨(·.trans (hf v')), (·.trans (hf v').symm)⟩

open Classical in
private theorem card_winClass_snoc [Fintype V] [Nonempty V] {G : SimpleGraph V} {k m : ℕ}
    (hm : m ≤ k) (u : Fin m → V) (v : V) :
    #(winClass G G k (Fin.snoc u v)) = #(winClass G G k u) * #(winExt G G k u v u) := by
  rw [winClass, card_filter,
    ← Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => V)) _ _ (fun _ => rfl),
    Fintype.sum_prod_type]
  trans ∑ u' ∈ winClass G G k u, #(winExt G G k u v u')
  · rw [winClass, sum_filter]
    refine sum_congr rfl fun u' _ => ?_
    split_ifs with hu'
    · rw [winExt, card_filter]
      rfl
    · exact sum_eq_zero fun v' _ => ite_eq_right fun h => hu' h.init
  · exact (sum_congr rfl fun u' hu' => card_winExt_eq hm v (mem_filter.1 hu').2).trans
      (by
        rw [sum_const, smul_eq_mul]
        rfl)

end PebbleClasses

/-! ### 3. Scaled tuple weights, peeling lemma, and multilinear moments -/

section Moments

variable {V W : Type*}

/-- The common factorial denominator `(|V| ^ (k + 1))!` for scaled degree-`(k + 1)` tuple
weights. -/
private def wlDenom (V : Type*) [Fintype V] (k : ℕ) : ℕ :=
  (Fintype.card V ^ (k + 1)).factorial

private theorem wlDenom_pos (V : Type*) [Fintype V] (k : ℕ) : 0 < wlDenom V k :=
  Nat.factorial_pos _

private theorem card_winClass_dvd_wlDenom [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ)
    {m : ℕ} (hm : m ≤ k + 1) (u : Fin m → V) : #(winClass G G k u) ∣ wlDenom V k :=
  Nat.dvd_factorial (card_winClass_pos G k u)
    ((card_le_univ _).trans (by simpa using Nat.pow_le_pow_right Fintype.card_pos hm))

open Classical in
/-- Scaled integer weight of a tuple pair `(u, w)`: `(|V|^(k+1))! / |[u]_G|` when `u ~ w`, and `0`
otherwise. -/
private noncomputable def tupleWeightNat [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) {m : ℕ} (u : Fin m → V) (w : Fin m → W) : ℕ :=
  if TupleWin G H k u w then wlDenom V k / #(winClass G G k u) else 0

open Classical in
private theorem tupleWeightNat_zero [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    tupleWeightNat G H k Fin.elim0 Fin.elim0 = wlDenom V k := by
  have huniv : winClass G G k (Fin.elim0 : Fin 0 → V) = univ :=
    Finset.ext fun u => by simp [winClass, Subsingleton.elim u Fin.elim0, TupleWin.refl]
  simp [tupleWeightNat, h0, huniv]

open Classical in
private theorem tupleWeightNat_comp_equiv [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k m n : ℕ} (hm : m ≤ k + 1) (σ : Fin n ≃ Fin m) (u : Fin m → V) (w : Fin m → W) :
    tupleWeightNat G H k (u ∘ σ) (w ∘ σ) = tupleWeightNat G H k u w := by
  obtain rfl : n = m := by simpa using Fintype.card_congr σ
  simp only [tupleWeightNat, TupleWin.comp_equiv_iff hm σ, card_winClass_comp_equiv hm σ]

open Classical in
private theorem tupleWeightNat_symm [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) (hm : m ≤ k + 1)
    (u : Fin m → V) (w : Fin m → W) :
    tupleWeightNat G H k u w = tupleWeightNat H G k w u := by
  by_cases huw : TupleWin G H k u w
  · simp [tupleWeightNat, huw, huw.symm, wlDenom, card_eq_of_tupleWin_zero h0,
      card_winClass_eq_of_tupleWin h0 hm huw]
  · simp [tupleWeightNat, huw, show ¬ TupleWin H G k w u from fun h => huw h.symm]

open Classical in
private theorem sum_tupleWeightNat_snoc [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ} (hm : m ≤ k) (u : Fin m → V) (v : V)
    (w : Fin m → W) :
    ∑ z : W, tupleWeightNat G H k (Fin.snoc u v) (Fin.snoc w z) =
      tupleWeightNat G H k u w := by
  by_cases huw : TupleWin G H k u w
  · simp only [tupleWeightNat, huw, ↓reduceIte, sum_ite, sum_const_zero, add_zero, sum_const,
      smul_eq_mul]
    change #(winExt G H k u v w) * (wlDenom V k / #(winClass G G k (Fin.snoc u v))) = _
    rw [card_winExt_eq hm v huw, card_winClass_snoc hm u v]
    obtain ⟨q, hq⟩ := card_winClass_snoc hm u v ▸
      card_winClass_dvd_wlDenom G k (Nat.succ_le_succ hm) (Fin.snoc u v)
    have hpc := card_winClass_pos G k u
    have hpe : 0 < #(winExt G G k u v u) :=
      card_pos.2 ⟨v, mem_filter.2 ⟨mem_univ _, TupleWin.refl _⟩⟩
    rw [hq, Nat.mul_div_cancel_left _ (Nat.mul_pos hpc hpe), mul_assoc,
      Nat.mul_div_cancel_left _ hpc]
  · simp only [tupleWeightNat, huw, ↓reduceIte]
    exact sum_eq_zero fun z _ => by
      simp [show ¬ TupleWin G H k (Fin.snoc u v) (Fin.snoc w z) from fun h => huw h.init]

open Classical in
/-- **Peeling lemma on tuples**: summing `tupleWeightNat` over all extensions of `w₀ : Fin r → W`
to `Fin (r + d) → W` (with `r + d ≤ k + 1`) recovers `tupleWeightNat` on the prefix. -/
private theorem sum_tupleWeightNat_castAdd [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k r : ℕ} :
    ∀ {d : ℕ}, r + d ≤ k + 1 → ∀ (u : Fin (r + d) → V) (w₀ : Fin r → W),
      ∑ w ∈ univ.filter (fun w : Fin (r + d) → W => ∀ i : Fin r, w (Fin.castAdd d i) = w₀ i),
        tupleWeightNat G H k u w = tupleWeightNat G H k (u ∘ Fin.castAdd d) w₀
  | 0, _, u, w₀ =>
      (sum_congr (Finset.ext fun _ => by simp [funext_iff] : _ = {w₀}) fun _ _ => rfl).trans
        (sum_singleton _ w₀)
  | d + 1, hm, u, w₀ => by
    refine Eq.trans ?_ (sum_tupleWeightNat_castAdd (Nat.le_of_succ_le hm) (Fin.init u) w₀)
    rw [sum_filter, sum_filter]
    refine (Fintype.sum_equiv ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => W))
      _ _ fun _ => rfl).symm.trans
      ((Fintype.sum_prod_type _).trans <| sum_congr rfl fun w' _ => ?_)
    split_ifs with hw'
    · exact (sum_congr rfl fun y _ =>
          (ite_eq_left fun i =>
            (Fin.snoc_castSucc (α := fun _ => W) y w' (Fin.castAdd d i)).trans (hw' i)).trans
            (congrArg (fun f => tupleWeightNat G H k f (Fin.snoc w' y))
              (Fin.snoc_init_self u).symm)).trans
        (sum_tupleWeightNat_snoc (Nat.le_of_succ_le_succ hm) (Fin.init u) (u (Fin.last (r + d))) w')
    · exact sum_eq_zero fun y _ => ite_eq_right fun h => hw' fun i =>
        (Fin.snoc_castSucc (α := fun _ => W) y w' (Fin.castAdd d i)).symm.trans (h i)

open Classical in
/-- The `{0, 1}` assignment on `V × W` induced by an injective tuple `u : Fin m → V` and
`w : Fin m → W`. -/
private noncomputable def assignOfTuple {m : ℕ} (u : Fin m → V) (w : Fin m → W)
    (p : V × W) : Bool :=
  decide (∃ i : Fin m, u i = p.1 ∧ w i = p.2)

open Classical in
/-- Scaled integer multilinear moment of a variable set `S : Finset (V × W)`. -/
private noncomputable def wlMomNat [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    (S : Finset (V × W)) : ℕ :=
  if #S ≤ k + 1 then
    tupleWeightNat G H k (fun i : Fin (#S) => (S.equivFin.symm i).val.1)
      (fun i : Fin (#S) => (S.equivFin.symm i).val.2)
  else 0

open Classical in
private theorem wlMomNat_eq_of_equiv [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    {S : Finset (V × W)} (hS : #S ≤ k + 1) (e : Fin m ≃ ↥S) :
    wlMomNat G H k S =
      tupleWeightNat G H k (fun i => (e i).val.1) (fun i => (e i).val.2) := by
  simpa [wlMomNat, hS, Function.comp_def] using
    (tupleWeightNat_comp_equiv (G := G) (H := H) hS (e.trans S.equivFin)
      (fun i => (S.equivFin.symm i).val.1) (fun i => (S.equivFin.symm i).val.2)).symm

open Classical in
private theorem wlMomNat_empty [Fintype V] [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    wlMomNat G H k ∅ = wlDenom V k := by
  rw [wlMomNat_eq_of_equiv (Nat.zero_le _) (Equiv.equivOfIsEmpty (Fin 0) ↥(∅ : Finset (V × W))),
    Subsingleton.elim (fun i : Fin 0 => _) Fin.elim0,
    Subsingleton.elim (fun i : Fin 0 => _) Fin.elim0]
  exact tupleWeightNat_zero h0

open Classical in
private theorem wlMomNat_eq_zero_of_not_isPartialIso [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {S : Finset (V × W)} (h : ¬ IsPartialIso G H S) :
    wlMomNat G H k S = 0 := by
  rw [wlMomNat]
  split_ifs with hS
  · refine ite_eq_right fun hwin => h <| isPartialIso_iff.2 fun p hp q hq => ?_
    simpa using hwin.partialIso hS (S.equivFin ⟨p, hp⟩) (S.equivFin ⟨q, hq⟩)
  · rfl

open Classical in
private theorem wlMomNat_swap [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0)
    (S : Finset (V × W)) :
    wlMomNat G H k S = wlMomNat H G k (S.image Prod.swap) := by
  have hcard : #(S.image Prod.swap) = #S := card_image_of_injective S Prod.swap_injective
  by_cases hS : #S ≤ k + 1
  · let e : Fin (#S) ≃ ↥(S.image Prod.swap) :=
      S.equivFin.symm.trans (Equiv.subtypeEquiv (Equiv.prodComm V W) fun _ => by
        simp [mem_image, Prod.swap_injective.eq_iff])
    rw [wlMomNat_eq_of_equiv (hcard.symm ▸ hS) e, wlMomNat, ite_eq_left hS]
    exact tupleWeightNat_symm h0 hS _ _
  · simp [wlMomNat, hS, hcard.symm ▸ hS]

open Classical in
/-- **Master marginal theorem**: for any injective `u : Fin m → V` with `m ≤ k + 1` and any
`S ⊆ V × W` whose first projections lie in the range of `u`, summing `tupleWeightNat G H k u w`
over `w` matching `S` equals `wlMomNat G H k S`. -/
private theorem sum_tupleWeightNat_filter_eq_wlMomNat [Fintype V] [Fintype W] [Nonempty V]
    [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ} (hm : m ≤ k + 1)
    {u : Fin m → V} (hu : Function.Injective u) {S : Finset (V × W)}
    (hSu : ∀ p ∈ S, ∃ i, u i = p.1) :
    ∑ w ∈ univ.filter (fun w : Fin m → W => ∀ p ∈ S, assignOfTuple u w p = true),
      tupleWeightNat G H k u w = wlMomNat G H k S := by
  by_cases hpi : IsPartialIso G H S
  · let f (i : Fin #S) : Fin m :=
      Classical.choose (hSu (S.equivFin.symm i).val (S.equivFin.symm i).property)
    have hfu (i : Fin #S) : u (f i) = (S.equivFin.symm i).val.fst :=
      Classical.choose_spec (hSu (S.equivFin.symm i).val (S.equivFin.symm i).property)
    have hf : Function.Injective f := fun i j h => S.equivFin.symm.injective <| Subtype.ext <| by
      have h1 := (hfu i).symm.trans ((congrArg u h).trans (hfu j))
      exact Prod.ext h1
        ((isPartialIso_iff.1 hpi _ (S.equivFin.symm i).property _
          (S.equivFin.symm j).property).1.1 h1)
    let d := Fintype.card ↥(Set.range f)ᶜ
    let σ : Fin (#S + d) ≃ Fin m := finSumFinEquiv.symm.trans
      (((Equiv.ofInjective f hf).sumCongr (Fintype.equivFin _).symm).trans (Equiv.Set.sumCompl _))
    have hcard : #S + d = m := by simpa using Fintype.card_congr σ
    have hσ (i : Fin #S) : σ (Fin.castAdd d i) = f i := by simp [σ]
    rw [wlMomNat, ite_eq_left (by omega),
      ← congrArg (fun g => tupleWeightNat G H k g _)
        (funext (f := (u ∘ σ) ∘ Fin.castAdd d) fun i => (congrArg u (hσ i)).trans (hfu i)),
      ← sum_tupleWeightNat_castAdd (hcard.symm ▸ hm) (u ∘ σ), sum_filter, sum_filter]
    symm
    exact Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl W)) _ _ fun w' =>
      ite_congr (propext ⟨fun hw p hp => decide_eq_true
          ⟨f (S.equivFin ⟨p, hp⟩), by simpa using hfu (S.equivFin ⟨p, hp⟩),
            by simpa [← hσ] using hw (S.equivFin ⟨p, hp⟩)⟩,
        fun hw i => by
          obtain ⟨j, hj1, hj2⟩ := of_decide_eq_true (hw _ (S.equivFin.symm i).property)
          simpa [← hσ, hu (hj1.trans (hfu i).symm)] using hj2⟩)
        (fun _ => by
          simpa [Function.comp_def, Equiv.arrowCongr] using
            tupleWeightNat_comp_equiv (G := G) (H := H) hm σ u (w' ∘ σ.symm))
        fun _ => rfl
  · rw [wlMomNat_eq_zero_of_not_isPartialIso hpi]
    refine sum_eq_zero fun w hw => ite_eq_right fun hwin =>
      hpi <| isPartialIso_iff.2 fun p hp q hq => ?_
    obtain ⟨i, hi1, hi2⟩ := of_decide_eq_true ((mem_filter.1 hw).2 p hp)
    obtain ⟨j, hj1, hj2⟩ := of_decide_eq_true ((mem_filter.1 hw).2 q hq)
    simpa only [hi1, hi2, hj1, hj2] using hwin.partialIso hm i j

open Classical in
/-- Row-sum consistency for `wlMomNat`: for `#S ≤ k` and any `v : V`, summing
`wlMomNat (insert (v, w) S)` over `w : W` equals `wlMomNat S`. -/
private theorem sum_wlMomNat_insert_row [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {S : Finset (V × W)} (hS : #S ≤ k) (v : V) :
    ∑ w : W, wlMomNat G H k (insert (v, w) S) = wlMomNat G H k S := by
  let A : Finset V := insert v (S.image Prod.fst)
  have hA : #A ≤ k + 1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans hS) 1)
  let u : Fin (#A) → V := fun i => (A.equivFin.symm i).val
  have hu : Function.Injective u := Subtype.val_injective.comp A.equivFin.symm.injective
  have hSu : ∀ p ∈ S, ∃ i, u i = p.1 := fun p hp =>
    ⟨A.equivFin ⟨p.1, mem_insert_of_mem (mem_image_of_mem _ hp)⟩, by simp [u]⟩
  let iv : Fin (#A) := A.equivFin ⟨v, mem_insert_self v _⟩
  have hSu' (z : W) : ∀ p ∈ insert (v, z) S, ∃ i, u i = p.1 := fun _ hp =>
    (mem_insert.1 hp).elim (fun h => ⟨iv, by simp [u, iv, h]⟩) (hSu _)
  rw [← sum_tupleWeightNat_filter_eq_wlMomNat hA hu hSu]
  simp_rw [← sum_tupleWeightNat_filter_eq_wlMomNat hA hu (hSu' _)]
  rw [← sum_fiberwise_of_maps_to (g := fun w : Fin (#A) → W => w iv) (t := univ)
    fun _ _ => mem_univ _]
  refine sum_congr rfl fun z _ => sum_congr (Finset.ext fun w => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp, assignOfTuple,
    decide_eq_true_eq]
  exact (and_congr_left' ⟨fun ⟨i, hi, hw⟩ => by
      rwa [show i = iv from hu (by simpa [u, iv] using hi)] at hw,
    fun h => ⟨iv, by simp [u, iv], h⟩⟩).trans and_comm

open Classical in
/-- Column-sum consistency for `wlMomNat`: for `#S ≤ k` and any `w : W`, summing
`wlMomNat (insert (v, w) S)` over `v : V` equals `wlMomNat S`. -/
private theorem sum_wlMomNat_insert_col [Fintype V] [Finite W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0)
    {S : Finset (V × W)} (hS : #S ≤ k) (w : W) :
    ∑ v : V, wlMomNat G H k (insert (v, w) S) = wlMomNat G H k S := by
  cases nonempty_fintype W
  rw [wlMomNat_swap h0 S,
    ← sum_wlMomNat_insert_row (G := H) (H := G) (k := k)
      (by rwa [card_image_of_injective S Prod.swap_injective]) w]
  exact sum_congr rfl fun v _ => by
    rw [wlMomNat_swap h0 (insert (v, w) S), image_insert, Prod.swap_prod_mk]

open Classical in
/-- Adjacency-commutation consistency for `wlMomNat`: for `#S + 1 ≤ k` and any `v : V, w : W`,
the `G`-neighbor sum equals the `H`-neighbor sum. -/
private theorem sum_wlMomNat_adj_eq [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0)
    {S : Finset (V × W)} (hS : #S + 1 ≤ k) (v : V) (w : W) :
    ∑ v' ∈ Finset.univ.filter (G.Adj v), wlMomNat G H k (insert (v', w) S) =
      ∑ w' ∈ Finset.univ.filter (H.Adj w), wlMomNat G H k (insert (v, w') S) := by
  have hkill {v' w'} (hne : ¬ (G.Adj v v' ↔ H.Adj w w')) :
      wlMomNat G H k (insert (v, w') (insert (v', w) S)) = 0 :=
    wlMomNat_eq_zero_of_not_isPartialIso fun hpi =>
      hne <| (isPartialIso_iff.1 hpi (v, w') (mem_insert_self _ _) (v', w)
        (mem_insert_of_mem (mem_insert_self _ _))).2.trans (H.adj_comm _ _)
  trans ∑ v' ∈ univ.filter (G.Adj v), ∑ w' ∈ univ.filter (H.Adj w),
      wlMomNat G H k (insert (v, w') (insert (v', w) S))
  · refine sum_congr rfl fun v' hv' =>
      (sum_wlMomNat_insert_row ((card_insert_le _ _).trans hS) v).symm.trans
        (sum_filter_of_ne fun _ _ hne => by_contra fun hH =>
          hne (hkill (by simp [(mem_filter.1 hv').2, hH]))).symm
  · rw [sum_comm]
    refine sum_congr rfl fun w' hw' => (sum_congr rfl fun _ _ => by rw [insert_comm]).trans ?_
    exact (sum_filter_of_ne fun _ _ hne => by_contra fun hG =>
      hne (insert_comm _ _ S ▸ hkill (by simp [hG, (mem_filter.1 hw').2]))).trans
        (sum_wlMomNat_insert_col h0 ((card_insert_le _ _).trans hS) w)

open Classical in
/-- Scaled multilinear linear map on `MvPolynomial (V × W) R` built from `wlMomNat`. -/
private noncomputable def wlScaledMap [Fintype V] {R : Type*} [CommRing R] (G : SimpleGraph V)
    (H : SimpleGraph W) (k : ℕ) : MvPolynomial (V × W) R →ₗ[R] R :=
  PseudoExpectation.multilinearMomentMap fun S => (wlMomNat G H k S : R)

/-- Every polynomial whose variables have first projections in the range of an injective
`u : Fin m → V` (`m ≤ k + 1`) evaluates under `wlScaledMap` as the `tupleWeightNat`-weighted sum of
`{0, 1}` evaluations. -/
private theorem wlScaledMap_eq_sum_eval [Fintype V] [Fintype W] {R : Type*} [CommRing R]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ} (hm : m ≤ k + 1)
    {u : Fin m → V} (hu : Function.Injective u) (p : MvPolynomial (V × W) R)
    (hp : ∀ α ∈ p.support, ∀ e ∈ α.support, ∃ i, u i = e.1) :
    wlScaledMap (R := R) G H k p =
      ∑ w : Fin m → W, (tupleWeightNat G H k u w : R) *
        eval (fun e => ((assignOfTuple u w e).toInt : R)) p := by
  rw [p.as_sum, map_sum]
  simp_rw [map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun α hα => ?_
  rw [wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial]
  have hprod (w : Fin m → W) :
      eval (fun e => ((assignOfTuple u w e).toInt : R)) (monomial α (p.coeff α)) =
        if ∀ e ∈ α.support, assignOfTuple u w e = true then p.coeff α else 0 := by
    rw [eval_monomial, Finsupp.prod,
      prod_congr rfl (g := fun e => if assignOfTuple u w e = true then (1 : R) else 0)
        fun e he => by cases assignOfTuple u w e <;> simp [zero_pow (Finsupp.mem_support_iff.1 he)],
      prod_boole, mul_ite, mul_one, mul_zero]
  simp_rw [hprod, mul_ite, mul_zero, sum_ite, sum_const_zero, add_zero, ← sum_mul]
  rw [mul_comm, ← Nat.cast_sum]
  convert congrArg (fun n : ℕ => (n : R) * p.coeff α)
    (sum_tupleWeightNat_filter_eq_wlMomNat hm hu (hp α hα)).symm

private theorem card_support_le_totalDegree {σ R : Type*} [CommSemiring R]
    {q : MvPolynomial σ R} {α : σ →₀ ℕ} (hα : α ∈ q.support) : #α.support ≤ q.totalDegree :=
  card_eq_sum_ones α.support ▸
    (sum_le_sum fun _ he => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)).trans
      (le_totalDegree hα)

/-- `wlScaledMap` is nonnegative on every Sherali–Adams term for `SOS.Psatz.boxIneqs (V × W) R` of
formal degree at most `k + 1`. -/
private theorem wlScaledMap_term_nonneg [Fintype V] [Finite W] {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [Nonempty V] [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (pos neg : Finset (V × W))
    (factor : Option (MvPolynomial (V × W) R))
    (hf : ∀ f ∈ factor, f ∈ SOS.Psatz.boxIneqs (V × W) R)
    (hdeg : #pos + #neg + factor.elim 0 MvPolynomial.totalDegree ≤ k + 1) :
    0 ≤ wlScaledMap (R := R) G H k (juntaPoly pos neg * factor.elim 1 id) := by
  classical
  cases nonempty_fintype W
  let p : MvPolynomial (V × W) R := factor.elim 1 id
  have hp_spec : #p.vars ≤ factor.elim 0 totalDegree ∧
      ∀ x : V × W → Bool, 0 ≤ eval (fun e => ((x e).toInt : R)) p := by
    rcases factor with _ | f
    · exact ⟨by simp [p], fun _ => by simp [p]⟩
    · rcases SOS.Psatz.mem_boxIneqs.1 (hf f rfl) with ⟨e₀, rfl⟩ | ⟨e₀, rfl⟩ <;>
        refine ⟨(card_le_card (t := {e₀}) ?_).trans
            (by simp [totalDegree_X, totalDegree_one_sub_X]),
          fun x => by cases h : x e₀ <;> simp [p, h]⟩
      · exact vars_X_subset
      · exact (vars_sub_subset _).trans (union_subset (by simp) vars_X_subset)
  let A : Finset V := (pos ∪ neg ∪ p.vars).image Prod.fst
  have hA : #A ≤ k + 1 := card_image_le.trans <| (card_union_le _ _).trans <|
    (Nat.add_le_add_right (card_union_le pos neg) _).trans <|
      (Nat.add_le_add_left hp_spec.1 _).trans hdeg
  have hjunta_vars : (juntaPoly (R := R) pos neg).vars ⊆ pos ∪ neg := by
    rw [juntaPoly_def]
    exact (vars_mul _ _).trans <| union_subset_union
      ((vars_prod _).trans <| biUnion_subset.2 fun _ hv =>
        vars_X_subset.trans (singleton_subset_iff.2 hv))
      ((vars_prod _).trans <| biUnion_subset.2 fun _ hw =>
        (vars_sub_subset _).trans <| union_subset (by simp)
          (vars_X_subset.trans (singleton_subset_iff.2 hw)))
  rw [wlScaledMap_eq_sum_eval hA (Subtype.val_injective.comp A.equivFin.symm.injective) _
    fun α hα e he => ⟨A.equivFin ⟨e.1, mem_image_of_mem _ <| union_subset_union_left hjunta_vars <|
      vars_mul _ _ <| (mem_vars_iff_mem_support e).2 ⟨α, hα, he⟩⟩, by simp⟩]
  exact sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) <| by
    rw [map_mul]
    exact mul_nonneg (eval_juntaPoly_toInt_nonneg pos neg _) (hp_spec.2 _)

open Classical in
private theorem wlScaledMap_mul_X [Fintype V] {R : Type*} [CommRing R] (G : SimpleGraph V)
    (H : SimpleGraph W) (k : ℕ) (α : V × W →₀ ℕ) (c : R) (e : V × W) :
    wlScaledMap (R := R) G H k (monomial α c * X e) =
      c * (wlMomNat G H k (insert e α.support) : R) := by
  rw [X, monomial_mul_monomial, wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial,
    mul_one]
  congr 3
  exact Finset.ext fun x => by by_cases h : x = e <;> simp [Finsupp.mem_support_iff, h]

open Classical in
private theorem wlScaledMap_mul_sum_X_sub_one_eq_zero [Fintype V] {ι R : Type*} [Fintype ι]
    [Nonempty ι] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (f : ι → V × W) (hf : Function.Injective f)
    (hsum_mom : ∀ S : Finset (V × W), #S ≤ k →
      ∑ i : ι, wlMomNat G H k (insert (f i) S) = wlMomNat G H k S)
    (q : MvPolynomial (V × W) R)
    (hdeg : (q * ((∑ i : ι, X (f i)) - 1)).totalDegree ≤ k + 1) :
    wlScaledMap (R := R) G H k (q * ((∑ i : ι, X (f i)) - 1)) = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 : 1 ≤ ((∑ i : ι, (X (f i) : MvPolynomial (V × W) R)) - 1).totalDegree :=
      SOS.Psatz.one_le_totalDegree_of_coeff_single_ne_zero (v := f i₀) <| by
        simp [coeff_X, Finsupp.single_left_inj one_ne_zero, hf.eq_iff, coeff_one]
    have hg0 : ((∑ i : ι, (X (f i) : MvPolynomial (V × W) R)) - 1) ≠ 0 := fun h => by
      simp [h] at h1
    have hqdeg : q.totalDegree ≤ k := by
      have := totalDegree_mul_of_isDomain hq0 hg0
      omega
    rw [q.as_sum, sum_mul, map_sum]
    refine sum_eq_zero fun α hα => ?_
    rw [mul_sub, mul_one, mul_sum, map_sub, map_sum]
    simp_rw [wlScaledMap_mul_X]
    rw [wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial, ← mul_sum, ← Nat.cast_sum,
      hsum_mom α.support ((card_support_le_totalDegree hα).trans hqdeg), sub_self]

/-- `wlScaledMap` annihilates every multiple `q * g` of `g ∈ isoQuadEqs G H` with
`totalDegree (q * g) ≤ k + 1`. -/
private theorem wlScaledMap_mul_isoQuadEqs_eq_zero [Fintype V] [Fintype W] {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [Nonempty V] [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0)
    {g : MvPolynomial (V × W) R} (hg : g ∈ isoQuadEqs G H) (q : MvPolynomial (V × W) R)
    (hdeg : (q * g).totalDegree ≤ k + 1) :
    wlScaledMap (R := R) G H k (q * g) = 0 := by
  classical
  rcases hg with ((hbool | ⟨v, rfl⟩) | ⟨w, rfl⟩) | ⟨e₁, e₂, hinc, rfl⟩
  · obtain ⟨e, rfl⟩ := SOS.Psatz.mem_booleanAxioms.1 hbool
    exact PseudoExpectation.multilinearMomentMap_mul_X_sq_sub_X _ q e
  · exact wlScaledMap_mul_sum_X_sub_one_eq_zero (fun w : W => (v, w))
      (fun _ _ h => (Prod.mk.inj h).2) (fun _ hS => sum_wlMomNat_insert_row hS v) q hdeg
  · exact wlScaledMap_mul_sum_X_sub_one_eq_zero (fun v : V => (v, w))
      (fun _ _ h => (Prod.mk.inj h).1) (fun _ hS => sum_wlMomNat_insert_col h0 hS w) q hdeg
  · rw [q.as_sum, sum_mul, map_sum]
    refine sum_eq_zero fun α _ => ?_
    rw [← mul_assoc, X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one,
      wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial,
      wlMomNat_eq_zero_of_not_isPartialIso fun hpi =>
        hpi e₁ (by simp [Finsupp.mem_support_iff]) e₂ (by simp [Finsupp.mem_support_iff]) hinc,
      Nat.cast_zero, mul_zero]

/-- `wlScaledMap` annihilates every multiple `q * g` of `g ∈ isoEqs G H` with
`totalDegree (q * g) ≤ k`. -/
private theorem wlScaledMap_mul_isoEqs_eq_zero [Fintype V] [Fintype W] {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] [Nonempty V] [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0)
    {g : MvPolynomial (V × W) R} (hg : g ∈ isoEqs G H) (q : MvPolynomial (V × W) R)
    (hdeg : (q * g).totalDegree ≤ k) :
    wlScaledMap (R := R) G H k (q * g) = 0 := by
  classical
  rcases hg with hquad | ⟨v, w, rfl⟩
  · exact wlScaledMap_mul_isoQuadEqs_eq_zero h0 hquad q (hdeg.trans (Nat.le_succ k))
  · rcases eq_or_ne q 0 with rfl | hq0
    · simp
    rcases eq_or_ne (isoAdjPoly (R := R) G H v w) 0 with h | hg0
    · simp [h]
    have hg1 : 1 ≤ (isoAdjPoly (R := R) G H v w).totalDegree := by
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.2 hg0
      exact (Nat.pos_of_ne_zero fun hd => mem_support_iff.1 hα (by
        simp [(Finsupp.degree_eq_zero_iff α).1 hd, isoAdjPoly])).trans_le (le_totalDegree hα)
    have hqdeg : q.totalDegree + 1 ≤ k := by
      have := totalDegree_mul_of_isDomain hq0 hg0
      omega
    rw [q.as_sum, sum_mul, map_sum]
    refine sum_eq_zero fun α hα => ?_
    rw [isoAdjPoly, mul_sub, mul_sum, mul_sum, map_sub, map_sum, map_sum]
    simp_rw [wlScaledMap_mul_X, ← mul_sum, ← Nat.cast_sum]
    rw [sum_wlMomNat_adj_eq h0
      ((Nat.add_le_add_right (card_support_le_totalDegree hα) 1).trans hqdeg) v w, sub_self]

private theorem wlScaledMap_one [Fintype V] {R : Type*} [CommRing R] [Nonempty V]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    wlScaledMap (R := R) G H k 1 = (wlDenom V k : R) := by
  rw [← C_1, ← monomial_zero', wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial,
    Finsupp.support_zero, wlMomNat_empty h0, one_mul]

end Moments

/-! ### 4. Sherali–Adams `PseudoExpectation` from `k`-WL equivalence -/

section PseudoExpectations

variable {V W R : Type*} [Fintype V] [Fintype W]

private theorem card_eq_of_wlHistogram_one_eq {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h1 : G.wlHistogram k 1 = H.wlHistogram k 1) : Fintype.card V = Fintype.card W := by
  cases k with
  | zero =>
    obtain ⟨_, hw⟩ := SimpleGraph.mem_wlHistogram.1 <|
      h1 ▸ SimpleGraph.mem_wlHistogram.2 ⟨Fin.elim0, rfl⟩
    simpa only [SimpleGraph.wlColoring_succ, SimpleGraph.card_wlRefine_snd] using
      (congrArg (fun c => Multiset.card c.2) hw).symm
  | succ k =>
    exact Nat.pow_left_injective (Nat.succ_ne_zero k) <| by
      simpa only [SimpleGraph.card_wlHistogram] using congrArg Multiset.card h1

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private def emptyIso [IsEmpty V] [IsEmpty W] (G : SimpleGraph V) (H : SimpleGraph W) : G ≃g H where
  toEquiv := Equiv.equivOfIsEmpty V W
  map_rel_iff' {a} := isEmptyElim a

open Classical in
private noncomputable def wlPseudoExpectationAux {G : SimpleGraph V} {H : SimpleGraph W}
    {k d : ℕ} (hd : d ≤ k + 1) {eqs : Set (MvPolynomial (V × W) R)}
    (hsub : eqs ⊆ isoEqs (R := R) G H)
    (hzero : [Nonempty V] → [Nonempty W] → TupleWin G H k Fin.elim0 Fin.elim0 →
      ∀ g ∈ eqs, ∀ q : MvPolynomial (V × W) R, (q * g).totalDegree ≤ d →
        wlScaledMap (R := R) G H k (q * g) = 0)
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    PseudoExpectation (SOS.Psatz.boxIneqs (V × W) R) eqs d :=
  if hV : Nonempty V then
    have hcard : Fintype.card V = Fintype.card W := card_eq_of_wlHistogram_one_eq (h 1)
    haveI : Nonempty W := Fintype.card_pos_iff.1 (hcard ▸ Fintype.card_pos)
    let h0 := tupleWin_zero_of_wlHistogram_eq h
    { toLinearMap := ((wlDenom V k : R)⁻¹) • wlScaledMap (R := R) G H k
      map_one := by
        rw [LinearMap.smul_apply, smul_eq_mul, wlScaledMap_one h0,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (wlDenom_pos V k).ne')]
      map_term_nonneg := fun pos neg _ factor hf hdeg => by
        simp only [LinearMap.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
          (wlScaledMap_term_nonneg pos neg factor hf (hdeg.trans hd))
      map_mul_eq_zero := fun g hg q hdeg => by
        simp only [LinearMap.smul_apply, smul_eq_mul, hzero h0 g hg q hdeg, mul_zero] }
  else
    haveI : IsEmpty V := not_nonempty_iff.1 hV
    have hcard : Fintype.card V = Fintype.card W := card_eq_of_wlHistogram_one_eq (h 1)
    haveI : IsEmpty W := Fintype.card_eq_zero_iff.1 (hcard.symm.trans Fintype.card_eq_zero)
    let P := Iso.isoPseudoExpectation (R := R) (emptyIso G H) d
    { P with map_mul_eq_zero := fun g hg q hq => P.map_mul_eq_zero g (hsub hg) q hq }

open Classical in
/-- **Degree-`k` Sherali–Adams `PseudoExpectation` for
`(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)`** over any strictly ordered field `R` (after
[AtseriasManeva2013] and [GroheOtto2015]; maps `k`-WL / `C^{k+1}` equivalence to static SA total
degree `k` on augmented `isoEqs`), constructed from `k`-WL histogram equivalence in every round. -/
noncomputable def wlPseudoExpectation
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    PseudoExpectation (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) k :=
  wlPseudoExpectationAux (Nat.le_succ k) Set.Subset.rfl
    (fun h0 _ hg q hd => wlScaledMap_mul_isoEqs_eq_zero h0 hg q hd) h

open Classical in
/-- **Degree-`(k + 1)` Sherali–Adams `PseudoExpectation` for
`(SOS.Psatz.boxIneqs (V × W) R, isoQuadEqs G H)`** over any strictly ordered field `R` (the
quadratic system without the degree-`1` adjacency commutation equations), constructed from `k`-WL
histogram equivalence in every round. -/
noncomputable def wlQuadPseudoExpectation
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    PseudoExpectation (SOS.Psatz.boxIneqs (V × W) R) (isoQuadEqs (R := R) G H) (k + 1) :=
  wlPseudoExpectationAux le_rfl (isoQuadEqs_subset_isoEqs G H)
    (fun h0 _ hg q hd => wlScaledMap_mul_isoQuadEqs_eq_zero h0 hg q hd) h

/-- The degree-`(k + 1)` quadratic and degree-`k` augmented WL pseudo-expectations agree as
linear functionals on every polynomial. -/
theorem wlQuadPseudoExpectation_toLinearMap_eq
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    (wlQuadPseudoExpectation (R := R) h).toLinearMap =
      (wlPseudoExpectation (R := R) h).toLinearMap := by
  classical
  unfold wlQuadPseudoExpectation wlPseudoExpectation wlPseudoExpectationAux
  split_ifs <;> simp [Iso.isoPseudoExpectation_toLinearMap]

end PseudoExpectations

/-! ### 5. Unconditional Sherali–Adams non-refutability over any strictly ordered ring -/

section NonRefutability

private theorem not_refutableInDegree_of_wlScaledMap {V W R : Type*} [Fintype V] [Finite W]
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k d : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) (hd : d ≤ k + 1)
    {eqs : Set (MvPolynomial (V × W) R)}
    (hzero : ∀ g ∈ eqs, ∀ q : MvPolynomial (V × W) R, (q * g).totalDegree ≤ d →
      wlScaledMap (R := R) G H k (q * g) = 0) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) eqs d := by
  cases nonempty_fintype W
  rw [refutableInDegree_iff]
  rintro ⟨r⟩
  have h := congrArg (wlScaledMap (R := R) G H k) r.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg,
    wlScaledMap_one h0, Function.comp_def,
    List.sum_eq_zero (List.forall_mem_map.2 fun p hp =>
      hzero p.2 (r.eqTerm_mem p hp) p.1 (r.totalDegree_eqTerm_le p hp)), zero_add] at h
  have h2 : 0 ≤ (r.terms.map (wlScaledMap (R := R) G H k ∘ Term.toPoly)).sum :=
    List.sum_nonneg <| List.forall_mem_map.2 fun t ht => by
      rw [Function.comp_apply, Term.toPoly_def, mul_assoc, C_mul', map_smul, smul_eq_mul]
      exact mul_nonneg (r.weight_nonneg t ht)
        (wlScaledMap_term_nonneg t.pos t.neg t.factor (r.factor_mem t ht)
          ((Term.degree_def t ▸ r.degree_le t ht).trans hd))
  linarith [Nat.cast_pos (α := R).2 (wlDenom_pos V k)]

variable {V W R : Type*} [Fintype V] [Fintype W] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R]

private theorem not_refutableInDegree_iso_of_tupleWin [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) k :=
  not_refutableInDegree_of_wlScaledMap h0 (Nat.le_succ k) fun _ hg q hd =>
    wlScaledMap_mul_isoEqs_eq_zero h0 hg q hd

private theorem not_refutableInDegree_isoQuad_of_tupleWin [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoQuadEqs (R := R) G H) (k + 1) :=
  not_refutableInDegree_of_wlScaledMap h0 le_rfl fun _ hg q hd =>
    wlScaledMap_mul_isoQuadEqs_eq_zero h0 hg q hd

/-- **Bijective `(k + 1)`-pebble game ⇒ degree-`k` Sherali–Adams feasibility** (one direction
only, after [AtseriasManeva2013] and [GroheOtto2015]; maps `(k + 1)` pebbles to static SA total
degree `k` on augmented `isoEqs`): if Duplicator wins the infinite `(k + 1)`-pebble bijective game
from `∅` between finite graphs `G` and `H`, then `(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)` has
no static Sherali–Adams refutation of degree `k` over any strictly ordered commutative ring. -/
theorem not_refutableInDegree_iso_of_bijPebbleWinsForever
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {a : Fin (k + 1) → V} {b : Fin (k + 1) → W}
    (h : (letI := G.structure; letI := H.structure; BijPebbleWinsForever Language.graph ∅ a b)) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) k :=
  letI : Nonempty V := ⟨a 0⟩
  letI : Nonempty W := ⟨b 0⟩
  not_refutableInDegree_iso_of_tupleWin (tupleWin_zero_of_bijPebbleWinsForever h)

/-- For the quadratic system `isoQuadEqs G H` (without degree-`1` adjacency commutation),
Duplicator's infinite `(k + 1)`-pebble bijective game win rules out Sherali–Adams refutations up to
degree `k + 1`. -/
theorem not_refutableInDegree_isoQuad_of_bijPebbleWinsForever
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {a : Fin (k + 1) → V} {b : Fin (k + 1) → W}
    (h : (letI := G.structure; letI := H.structure; BijPebbleWinsForever Language.graph ∅ a b)) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoQuadEqs (R := R) G H) (k + 1) :=
  letI : Nonempty V := ⟨a 0⟩
  letI : Nonempty W := ⟨b 0⟩
  not_refutableInDegree_isoQuad_of_tupleWin (tupleWin_zero_of_bijPebbleWinsForever h)

private theorem not_refutableInDegree_of_wlHistogram_eq_aux
    {G : SimpleGraph V} {H : SimpleGraph W} {k d : ℕ}
    {eqs : Set (MvPolynomial (V × W) R)} (hsub : eqs ⊆ isoEqs (R := R) G H)
    (hnonempty : [Nonempty V] → [Nonempty W] → TupleWin G H k Fin.elim0 Fin.elim0 →
      ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) eqs d)
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) eqs d := by
  have hcard : Fintype.card V = Fintype.card W := card_eq_of_wlHistogram_one_eq (h 1)
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := Fintype.card_eq_zero_iff.1 (hcard.symm.trans Fintype.card_eq_zero)
    exact fun hr => (Iso.isoPseudoExpectation (R := R) (emptyIso G H) d).not_refutableInDegree
      (hr.mono Set.Subset.rfl hsub le_rfl)
  · have : Nonempty W := Fintype.card_pos_iff.1 (hcard ▸ Fintype.card_pos)
    exact hnonempty (tupleWin_zero_of_wlHistogram_eq h)

/-- **Atserias–Maneva / Grohe–Otto `k`-WL → Sherali–Adams implication** (one direction only, after
[AtseriasManeva2013] and [GroheOtto2015]; maps `k`-WL / `C^{k+1}` level to static SA total degree
`k` on augmented `isoEqs`): if `G` and `H` have identical `k`-WL color histograms in every round,
then `(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)` admits no static Sherali–Adams refutation of
degree `k` over any strictly ordered commutative ring (`ℤ`, `ℚ`, `ℝ`). -/
theorem not_refutableInDegree_iso_of_wlHistogram_eq
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) k :=
  not_refutableInDegree_of_wlHistogram_eq_aux Set.Subset.rfl
    (fun h0 => not_refutableInDegree_iso_of_tupleWin h0) h

/-- Quadratic-system form: `k`-WL equivalence rules out degree-`(k + 1)` Sherali–Adams refutations
of `(SOS.Psatz.boxIneqs (V × W) R, isoQuadEqs G H)`. -/
theorem not_refutableInDegree_isoQuad_of_wlHistogram_eq
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoQuadEqs (R := R) G H) (k + 1) :=
  not_refutableInDegree_of_wlHistogram_eq_aux (isoQuadEqs_subset_isoEqs G H)
    (fun h0 => not_refutableInDegree_isoQuad_of_tupleWin h0) h

/-- **`C^{k+1}`-indistinguishability ⇒ degree-`k` Sherali–Adams feasibility** (one direction only,
after [AtseriasManeva2013] and [GroheOtto2015]; maps `C^{k+1}` to static SA total degree `k` on
augmented `isoEqs`): if two nonempty finite simple graphs satisfy the same `(k + 1)`-variable
counting sentences, then their graph isomorphism system has no static Sherali–Adams refutation of
degree `k` over any strictly ordered commutative ring. -/
theorem not_refutableInDegree_iso_of_countingFormula_equiv [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ φ : FiniteVariable.CountingFormula Language.graph (k + 1),
      φ.freeVars = ∅ →
        ∀ (a : Fin (k + 1) → V) (b : Fin (k + 1) → W),
          ((letI := G.structure; φ.Realize a) ↔ (letI := H.structure; φ.Realize b))) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) k :=
  not_refutableInDegree_iso_of_wlHistogram_eq
    (forall_realize_countingFormula_empty_iff_wlHistogram_eq.1 h)

end NonRefutability

/-! ### 6. Cai–Fürer–Immerman unconditional Sherali–Adams degree lower bounds -/

section CFICorollaries

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Unconditional Sherali–Adams lower bound on Cai–Fürer–Immerman graphs** (combining
`not_refutableInDegree_iso_of_wlHistogram_eq` with [CaiFurerImmerman1992], Section 6,
[AtseriasManeva2013], and [GroheOtto2015]): for every `k : ℕ`, the non-isomorphic graphs
`cfiEven k` and `cfiOdd k` admit no static Sherali–Adams refutation of degree `k` over any
strictly ordered commutative ring (`ℤ`, `ℚ`, `ℝ`). -/
theorem not_refutableInDegree_iso_cfiEven_cfiOdd (k : ℕ) :
    ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ R)
      (isoEqs (R := R) (cfiEven k) (cfiOdd k)) k :=
  not_refutableInDegree_iso_of_wlHistogram_eq (wlHistogram_cfiEven_eq_cfiOdd k)

/-- **Unconditional `Ω(√N)` Sherali–Adams degree lower bound for Graph Isomorphism** on torus CFI
graphs (combining `not_refutableInDegree_iso_of_wlHistogram_eq` with `exists_nonisomorphic_torus`,
after [CaiFurerImmerman1992], Section 6, and [AtseriasManeva2013] / [GroheOtto2015]): for every
`k : ℕ`, there exist two non-isomorphic simple graphs `G, H` on `Fin (14 * (2 * k + 3) ^ 2)` that
are `k`-WL-indistinguishable and admit no degree-`k` static Sherali–Adams refutation of
`(SOS.Psatz.boxIneqs _ R, isoEqs G H)` over any strictly ordered commutative ring (`ℤ`, `ℚ`, `ℝ`).
-/
theorem exists_nonisomorphic_not_refutableInDegree_iso.{u} (k : ℕ) :
    ∃ (G H : SimpleGraph (Fin (14 * (2 * k + 3) ^ 2))),
      IsEmpty (G ≃g H) ∧
      (∀ n, G.wlHistogram k n = H.wlHistogram k n) ∧
      (∀ (R : Type u) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R],
        ¬ RefutableInDegree (SOS.Psatz.boxIneqs _ R) (isoEqs (R := R) G H) k) := by
  obtain ⟨G, H, hne, _, hwl, _⟩ := exists_nonisomorphic_torus (n := 2 * k + 3) (d := k) le_rfl
  exact ⟨G, H, hne, hwl, fun R _ _ _ => not_refutableInDegree_iso_of_wlHistogram_eq hwl⟩

/-- **Unconditional `Ω(N)` linear-degree Sherali–Adams lower bound for Graph Isomorphism**
(combining `not_refutableInDegree_iso_of_wlHistogram_eq` with `exists_nonisomorphic_linear_width`,
after [CaiFurerImmerman1992], Section 6, and [AtseriasManeva2013] / [GroheOtto2015]; static SA
total degree equals `⌊c * N⌋₊` with no shift): there exists a universal constant `c > 0` such that
for every `n : ℕ`, there exist `N ≥ n` and non-isomorphic simple graphs
`G, H : SimpleGraph (Fin N)` that are `⌊c * N⌋₊`-WL-indistinguishable and admit no static
Sherali–Adams refutation of `(SOS.Psatz.boxIneqs (Fin N × Fin N) R, isoEqs G H)` of degree
`⌊c * N⌋₊` over any strictly ordered commutative ring (`ℤ`, `ℚ`, `ℝ`). -/
theorem exists_nonisomorphic_linear_degree_not_refutableInDegree_iso.{u} :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ (N : ℕ) (G H : SimpleGraph (Fin N)),
      n ≤ N ∧ IsEmpty (G ≃g H) ∧
      (∀ r, G.wlHistogram ⌊c * (N : ℝ)⌋₊ r = H.wlHistogram ⌊c * (N : ℝ)⌋₊ r) ∧
      (∀ (R : Type u) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R],
        ¬ RefutableInDegree (SOS.Psatz.boxIneqs (Fin N × Fin N) R)
          (isoEqs (R := R) G H) ⌊c * (N : ℝ)⌋₊) := by
  obtain ⟨c, N₀, _, hc, h⟩ := exists_nonisomorphic_linear_width
  refine ⟨c, hc, fun n => ?_⟩
  obtain ⟨G, H, _, _, hne, _, _, _, hwl, _⟩ := h (max n N₀) (le_max_right n N₀)
  exact ⟨max n N₀, G, H, le_max_left n N₀, hne, hwl,
    fun R _ _ _ => not_refutableInDegree_iso_of_wlHistogram_eq hwl⟩

end CFICorollaries

end Cslib.Logic.PL.SheraliAdams
