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
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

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
  simp only [isoIncompatible, not_or, not_and, not_not]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun hw => by_contra fun hne => h2 hne hw⟩, h3⟩
  · rintro ⟨h12, h3⟩
    exact ⟨h12.1, fun hne hw => hne (h12.2 hw), h3⟩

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
  rcases SOS.Psatz.mem_boxIneqs.1 hf with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · simp only [eval_X, isoEval]
    split_ifs <;> simp
  · simp only [map_sub, map_one, eval_X, isoEval]
    split_ifs <;> simp

open Classical in
theorem eval_isoEval_mem_isoEqs [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {g : MvPolynomial (V × W) R} (hg : g ∈ isoEqs G H) :
    eval (isoEval (R := R) e) g = 0 := by
  rcases hg with (((hbool | ⟨v, rfl⟩) | ⟨w, rfl⟩) | ⟨p, q, hinc, rfl⟩) | ⟨v, w, rfl⟩
  · rw [SOS.Psatz.mem_booleanAxioms] at hbool
    obtain ⟨p, rfl⟩ := hbool
    simp only [map_sub, map_pow, eval_X, isoEval]
    split_ifs <;> simp
  · simp only [isoRowPoly, map_sub, map_sum, map_one, eval_X, isoEval,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self]
  · simp only [isoColPoly, map_sub, map_sum, map_one, eval_X, isoEval]
    have hsum : (∑ v : V, if e v = w then (1 : R) else 0) = 1 := by
      have : ∀ v : V, (if e v = w then (1 : R) else 0) = if v = e.symm w then 1 else 0 :=
        fun v => by simp [e.eq_symm_apply]
      simp [this]
    rw [hsum, sub_self]
  · simp only [map_mul, eval_X, isoEval]
    by_cases hp : e p.1 = p.2
    · by_cases hq : e q.1 = q.2
      · exfalso
        rcases hinc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hadj
        · exact h2 (hp.symm.trans (congrArg e h1 |>.trans hq))
        · exact h1 (e.injective (hp.trans (h2.trans hq.symm)))
        · exact hadj (by rw [← hp, ← hq]; exact e.map_adj_iff.symm)
      · simp [hq]
    · simp [hp]
  · simp only [isoAdjPoly, map_sub, map_sum, eval_X, isoEval]
    have h1 : (∑ v' ∈ Finset.univ.filter (G.Adj v), if e v' = w then (1 : R) else 0) =
        if G.Adj v (e.symm w) then (1 : R) else 0 := by
      have heq : ∀ v' : V, (if e v' = w then (1 : R) else 0) = if v' = e.symm w then 1 else 0 :=
        fun v' => by simp [e.eq_symm_apply]
      simp_rw [heq]
      rw [Finset.sum_ite_eq']
      simp
    have h2 : (∑ w' ∈ Finset.univ.filter (H.Adj w), if e v = w' then (1 : R) else 0) =
        if H.Adj w (e v) then (1 : R) else 0 := by
      rw [Finset.sum_ite_eq]
      simp
    have hadj : G.Adj v (e.symm w) ↔ H.Adj w (e v) := by
      rw [← e.map_adj_iff, e.apply_symm_apply, H.adj_comm]
    rw [h1, h2, hadj, sub_self]

private theorem exists_eq_one_of_eval_sum_X_sub_one {ι σ R : Type*} [Fintype ι] [CommRing R]
    [Nontrivial R] {x : σ → R} (hx01 : ∀ p, x p = 0 ∨ x p = 1) (f : ι → σ)
    (hsum : eval x ((∑ i : ι, (X (f i) : MvPolynomial σ R)) - 1) = 0) :
    ∃ i : ι, x (f i) = 1 := by
  by_contra h
  push Not at h
  have h0 : ∀ i : ι, x (f i) = 0 := fun i => (hx01 (f i)).resolve_right (h i)
  simp only [map_sub, map_sum, map_one, eval_X, h0, Finset.sum_const_zero, zero_sub,
    neg_eq_zero] at hsum
  exact one_ne_zero hsum

/-- **Soundness of the graph isomorphism polynomial system**: over any integral domain `R`, a
common solution of `isoQuadEqs G H` exists if and only if `G` and `H` are isomorphic. Because
`booleanAxioms ⊆ isoQuadEqs`, every solution is automatically `{0, 1}`-valued. -/
theorem exists_eval_isoQuadEqs_iff [Fintype V] [Fintype W] [IsDomain R]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    (∃ x : V × W → R, ∀ g ∈ isoQuadEqs G H, eval x g = 0) ↔ Nonempty (G ≃g H) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    have hx01 : ∀ p : V × W, x p = 0 ∨ x p = 1 := fun p => by
      have h := hx (X p ^ 2 - X p)
        (booleanAxioms_subset_isoQuadEqs G H (SOS.Psatz.X_sq_sub_X_mem_booleanAxioms p))
      simp only [map_sub, map_pow, eval_X] at h
      have hmul : x p * (x p - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 hmul with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.1 h1)
    have hrow_ex : ∀ v : V, ∃ w : W, x (v, w) = 1 := fun v =>
      exists_eq_one_of_eval_sum_X_sub_one hx01 (fun w => (v, w))
        (hx (isoRowPoly v) (isoRowPoly_mem_isoQuadEqs G H v))
    have hcol_ex : ∀ w : W, ∃ v : V, x (v, w) = 1 := fun w =>
      exists_eq_one_of_eval_sum_X_sub_one hx01 (fun v => (v, w))
        (hx (isoColPoly w) (isoColPoly_mem_isoQuadEqs G H w))
    have hcompat : ∀ p q : V × W, x p = 1 → x q = 1 → ¬ isoIncompatible G H p q :=
      fun p q hp hq hinc => by
        have h := hx (X p * X q) (isoCompat_mem_isoQuadEqs hinc)
        simp only [map_mul, eval_X, hp, hq, mul_one] at h
        exact one_ne_zero h
    choose f hf using hrow_ex
    choose g hg using hcol_ex
    have hfg : ∀ v, g (f v) = v := fun v => by
      have hnc := hcompat (v, f v) (g (f v), f v) (hf v) (hg (f v))
      exact ((not_isoIncompatible_iff.1 hnc).1.2 rfl).symm
    have hgf : ∀ w, f (g w) = w := fun w => by
      have hnc := hcompat (g w, f (g w)) (g w, w) (hf (g w)) (hg w)
      exact (not_isoIncompatible_iff.1 hnc).1.1 rfl
    refine ⟨{ toFun := f, invFun := g, left_inv := hfg, right_inv := hgf, map_rel_iff' := ?_ }⟩
    intro v₁ v₂
    have hnc := hcompat (v₁, f v₁) (v₂, f v₂) (hf v₁) (hf v₂)
    exact (not_isoIncompatible_iff.1 hnc).2.symm
  · rintro ⟨e⟩
    exact ⟨isoEval e, fun g hg => eval_isoEval_mem_isoEqs e (isoQuadEqs_subset_isoEqs G H hg)⟩

/-- Full soundness of `(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)` over any strictly ordered
commutative ring. -/
theorem exists_eval_isoEqs_iff [Fintype V] [Fintype W] [LinearOrder R] [IsStrictOrderedRing R]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    (∃ x : V × W → R,
        (∀ f ∈ SOS.Psatz.boxIneqs (V × W) R, 0 ≤ eval x f) ∧
        (∀ g ∈ isoEqs G H, eval x g = 0)) ↔
      Nonempty (G ≃g H) := by
  constructor
  · rintro ⟨x, _, hE⟩
    exact (exists_eval_isoQuadEqs_iff (R := R)).1
      ⟨x, fun g hg => hE g (isoQuadEqs_subset_isoEqs G H hg)⟩
  · rintro ⟨e⟩
    exact ⟨isoEval e, fun f hf => eval_isoEval_mem_boxIneqs e hf,
      fun g hg => eval_isoEval_mem_isoEqs e hg⟩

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

/-- Graphs of different vertex cardinalities are refuted in Sherali–Adams degree `1` over any
strictly ordered field. -/
theorem refutableInDegree_one_iso_of_card_ne {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hcard : Fintype.card V ≠ Fintype.card W) :
    RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) 1 := by
  let c : R := (Fintype.card W : R) - (Fintype.card V : R)
  have hc : c ≠ 0 := sub_ne_zero.2 fun h => hcard (Nat.cast_injective h.symm)
  let eqTerms : List (MvPolynomial (V × W) R × MvPolynomial (V × W) R) :=
    (Finset.univ.toList.map fun v : V => (C (-c⁻¹), isoRowPoly (W := W) (R := R) v)) ++
      (Finset.univ.toList.map fun w : W => (C c⁻¹, isoColPoly (V := V) (R := R) w))
  refine RefutableInDegree.of_list eqTerms [] ?_ ?_ (by simp) (by simp) (by simp) ?_
  · intro p hp
    simp only [eqTerms, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨v, rfl⟩ | ⟨w, rfl⟩
    · exact isoQuadEqs_subset_isoEqs G H (isoRowPoly_mem_isoQuadEqs G H v)
    · exact isoQuadEqs_subset_isoEqs G H (isoColPoly_mem_isoQuadEqs G H w)
  · intro p hp
    simp only [eqTerms, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨v, rfl⟩ | ⟨w, rfl⟩
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_isoRowPoly_le v)
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_isoColPoly_le w)
  · simp only [eqTerms, List.map_append, List.sum_append, List.map_map, List.map_nil,
      List.sum_nil, add_zero, Function.comp_def, Finset.sum_map_toList]
    have hrow : (∑ v : V, C (-c⁻¹) * isoRowPoly (W := W) (R := R) v) =
        C (-c⁻¹) * ((∑ v : V, ∑ w : W, X (v, w)) - C (Fintype.card V : R)) := by
      sum_ring [isoRowPoly, map_natCast]
    have hcol : (∑ w : W, C c⁻¹ * isoColPoly (V := V) (R := R) w) =
        C c⁻¹ * ((∑ v : V, ∑ w : W, X (v, w)) - C (Fintype.card W : R)) := by
      sum_ring [isoColPoly, map_natCast]
    rw [hrow, hcol]
    have hcancel : C (-c⁻¹) * ((∑ v : V, ∑ w : W, X (v, w)) - C (Fintype.card V : R)) +
        C c⁻¹ * ((∑ v : V, ∑ w : W, X (v, w)) - C (Fintype.card W : R)) =
        C (-c⁻¹ * c) := by
      simp only [c, map_neg, map_mul, map_sub, map_natCast]
      ring
    rw [hcancel, neg_mul, inv_mul_cancel₀ hc, map_neg, map_one]

open Classical in
private theorem sum_filter_adj_eq {α σ R : Type*} [Fintype α] [CommRing R] (A : SimpleGraph α)
    (g : α → MvPolynomial σ R) :
    (∑ u : α, ∑ u' ∈ Finset.univ.filter (A.Adj u), g u') =
      ∑ u' : α, C (#(Finset.univ.filter (A.Adj u')) : R) * g u' := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ => ?_
  have hsym : ∀ u : α, (if A.Adj u u' then g u' else 0) =
      if A.Adj u' u then g u' else 0 := fun u => by rw [A.adj_comm]
  simp_rw [hsym, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, map_natCast]

open Classical in
/-- Graphs with different sums of vertex degrees (i.e. different edge counts) are refuted in
Sherali–Adams degree `1` over any strictly ordered field using `isoAdjPoly`, `isoRowPoly`, and
`isoColPoly`. -/
theorem refutableInDegree_one_iso_of_edgeCount_ne {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (hedge : (∑ v : V, #(Finset.univ.filter (G.Adj v))) ≠
      (∑ w : W, #(Finset.univ.filter (H.Adj w)))) :
    RefutableInDegree (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) 1 := by
  let degG : V → ℕ := fun v => #(Finset.univ.filter (G.Adj v))
  let degH : W → ℕ := fun w => #(Finset.univ.filter (H.Adj w))
  let c : R := (∑ v : V, (degG v : R)) - (∑ w : W, (degH w : R))
  have hc : c ≠ 0 := by
    refine sub_ne_zero.2 fun h => hedge ?_
    exact Nat.cast_injective (R := R) (by simpa [degG, degH] using h)
  let eqTerms : List (MvPolynomial (V × W) R × MvPolynomial (V × W) R) :=
    ((Finset.univ : Finset (V × W)).toList.map fun p =>
        (C (-c⁻¹), isoAdjPoly (R := R) G H p.1 p.2)) ++
      (Finset.univ.toList.map fun v : V =>
        (C (c⁻¹ * (degG v : R)), isoRowPoly (W := W) (R := R) v)) ++
      (Finset.univ.toList.map fun w : W =>
        (C (-c⁻¹ * (degH w : R)), isoColPoly (V := V) (R := R) w))
  refine RefutableInDegree.of_list eqTerms [] ?_ ?_ (by simp) (by simp) (by simp) ?_
  · intro p hp
    simp only [eqTerms, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hp
    rcases hp with (⟨e, rfl⟩ | ⟨v, rfl⟩) | ⟨w, rfl⟩
    · exact isoAdjPoly_mem_isoEqs G H e.1 e.2
    · exact isoQuadEqs_subset_isoEqs G H (isoRowPoly_mem_isoQuadEqs G H v)
    · exact isoQuadEqs_subset_isoEqs G H (isoColPoly_mem_isoQuadEqs G H w)
  · intro p hp
    simp only [eqTerms, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hp
    rcases hp with (⟨e, rfl⟩ | ⟨v, rfl⟩) | ⟨w, rfl⟩
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_isoAdjPoly_le G H e.1 e.2)
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_isoRowPoly_le v)
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_isoColPoly_le w)
  · simp only [eqTerms, List.map_append, List.sum_append, List.map_map, List.map_nil,
      List.sum_nil, add_zero, Function.comp_def, Finset.sum_map_toList]
    have hsum_adjG : (∑ v : V, ∑ w : W, ∑ v' ∈ Finset.univ.filter (G.Adj v),
        (X (v', w) : MvPolynomial (V × W) R)) =
        ∑ v' : V, C (degG v' : R) * ∑ w : W, X (v', w) := by
      rw [Finset.sum_comm]
      have h1 : ∀ w : W, (∑ v : V, ∑ v' ∈ Finset.univ.filter (G.Adj v),
          (X (v', w) : MvPolynomial (V × W) R)) = ∑ v' : V, C (degG v' : R) * X (v', w) :=
        fun w => sum_filter_adj_eq G (fun v' => X (v', w))
      sum_ring [h1]
    have hsum_adjH : (∑ v : V, ∑ w : W, ∑ w' ∈ Finset.univ.filter (H.Adj w),
        (X (v, w') : MvPolynomial (V × W) R)) =
        ∑ w' : W, C (degH w' : R) * ∑ v : V, X (v, w') := by
      have h1 : ∀ v : V, (∑ w : W, ∑ w' ∈ Finset.univ.filter (H.Adj w),
          (X (v, w') : MvPolynomial (V × W) R)) = ∑ w' : W, C (degH w' : R) * X (v, w') :=
        fun v => sum_filter_adj_eq H (fun w' => X (v, w'))
      sum_ring [h1]
    have hadj_tot : (∑ p : V × W, C (-c⁻¹) * isoAdjPoly (R := R) G H p.1 p.2) =
        C (-c⁻¹) * ((∑ v' : V, C (degG v' : R) * ∑ w : W, X (v', w)) -
          (∑ w' : W, C (degH w' : R) * ∑ v : V, X (v, w'))) := by
      rw [← Finset.mul_sum, Fintype.sum_prod_type]
      simp only [isoAdjPoly, Finset.sum_sub_distrib, hsum_adjG, hsum_adjH]
    have hrow_tot : (∑ v : V, C (c⁻¹ * (degG v : R)) * isoRowPoly (W := W) (R := R) v) =
        C c⁻¹ * ((∑ v : V, C (degG v : R) * ∑ w : W, X (v, w)) -
          C (∑ v : V, (degG v : R))) := by
      sum_ring [isoRowPoly, map_sum, map_mul]
    have hcol_tot : (∑ w : W, C (-c⁻¹ * (degH w : R)) * isoColPoly (V := V) (R := R) w) =
        C (-c⁻¹) * ((∑ w : W, C (degH w : R) * ∑ v : V, X (v, w)) -
          C (∑ w : W, (degH w : R))) := by
      sum_ring [isoColPoly, map_sum, map_mul]
    rw [hadj_tot, hrow_tot, hcol_tot]
    have hcomb :
        C (-c⁻¹) * ((∑ v' : V, C (degG v' : R) * ∑ w : W, X (v', w)) -
            ∑ w' : W, C (degH w' : R) * ∑ v : V, X (v, w')) +
          C c⁻¹ * ((∑ v : V, C (degG v : R) * ∑ w : W, X (v, w)) - C (∑ v : V, (degG v : R))) +
          C (-c⁻¹) * ((∑ w : W, C (degH w : R) * ∑ v : V, X (v, w)) -
            C (∑ w : W, (degH w : R))) =
        C (-c⁻¹ * c) := by
      simp only [c, map_neg, map_mul, map_sub]
      ring
    rw [hcomb, neg_mul, inv_mul_cancel₀ hc, map_neg, map_one]

end IsoSystem

/-! ### 2. Pebble-game equivalence classes and exact fiber counting -/

section PebbleClasses

variable {V W U : Type*}

/-- The first `m` pebble indices `{j : Fin (k + 1) | j.val < m}`. -/
private def prefixSet (k m : ℕ) : Set (Fin (k + 1)) :=
  {j : Fin (k + 1) | j.val < m}

private theorem prefixSet_zero (k : ℕ) : prefixSet k 0 = ∅ := by
  ext j; simp [prefixSet]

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
  have hj' : j.val < m + 1 := hj
  dsimp only [padTuple]
  rw [dite_eq_left hj']
  by_cases hjm : j = ⟨m, Nat.lt_succ_of_le hm⟩
  · subst hjm
    simp [Fin.snoc]
  · have hlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj') (Fin.val_ne_of_ne hjm)
    simp [Function.update_of_ne hjm, padTuple, hlt, Fin.snoc]

/-- Duplicator wins the infinite `(k + 1)`-pebble bijective game between `G` and `H` with the
first `m` pebbles placed on `u : Fin m → V` and `w : Fin m → W`. -/
private def TupleWin (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) {m : ℕ}
    (u : Fin m → V) (w : Fin m → W) : Prop :=
  ∃ (a : Fin (k + 1) → V) (b : Fin (k + 1) → W),
    (∀ j : Fin (k + 1), ∀ hj : j.val < m, a j = u ⟨j.val, hj⟩ ∧ b j = w ⟨j.val, hj⟩) ∧
    (letI := G.structure; letI := H.structure
      BijPebbleWinsForever Language.graph (prefixSet k m) a b)

private theorem tupleWin_iff_pad [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    {u : Fin m → V} {w : Fin m → W} (v₀ : V) (w₀ : W) :
    TupleWin G H k u w ↔
      (letI := G.structure; letI := H.structure
        BijPebbleWinsForever Language.graph (prefixSet k m)
          (padTuple k u v₀) (padTuple k w w₀)) := by
  let := G.structure; let := H.structure
  constructor
  · rintro ⟨a, b, hab, hwin⟩
    rw [BijPebbleWinsForever, genPebbleWinsForever_iff_forall_genPebbleWins] at hwin ⊢
    intro n
    refine genPebbleWins_congr (fun j hj => ?_) (fun j hj => ?_) (hwin n)
    · have hj' : j.val < m := hj
      simp only [padTuple, hj', ↓reduceDIte]
      exact (hab j hj').1
    · have hj' : j.val < m := hj
      simp only [padTuple, hj', ↓reduceDIte]
      exact (hab j hj').2
  · intro hwin
    exact ⟨padTuple k u v₀, padTuple k w w₀, fun j hj => by simp [padTuple, hj], hwin⟩

private theorem TupleWin.refl [Nonempty V] {G : SimpleGraph V} {k m : ℕ} (u : Fin m → V) :
    TupleWin G G k u u := by
  let := G.structure
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨padTuple k u v₀, padTuple k u v₀, fun j hj => by simp [padTuple, hj], ?_⟩
  exact genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.2
    ⟨fun _ a b => a = b,
      ⟨fun {S a b} h => h ▸ PartialIsoOn.refl S a,
        fun {S a b} h i => ⟨Equiv.refl V, fun c => h ▸ rfl⟩⟩, rfl⟩

private theorem TupleWin.symm [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {k m : ℕ} {u : Fin m → V} {w : Fin m → W} (h : TupleWin G H k u w) :
    TupleWin H G k w u := by
  let := G.structure; let := H.structure
  obtain ⟨a, b, hab, hwin⟩ := h
  refine ⟨b, a, fun j hj => ⟨(hab j hj).2, (hab j hj).1⟩, ?_⟩
  rw [BijPebbleWinsForever, genPebbleWinsForever_iff_forall_genPebbleWins] at hwin ⊢
  exact fun n => (hwin n).symm

private theorem TupleWin.trans [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} {k m : ℕ} {u : Fin m → V} {w : Fin m → W} {z : Fin m → U}
    (h1 : TupleWin G H k u w) (h2 : TupleWin H K k w z) : TupleWin G K k u z := by
  let := G.structure; let := H.structure; let := K.structure
  obtain ⟨a₁, b₁, hab₁, hwin₁⟩ := h1
  obtain ⟨b₂, c₂, hbc₂, hwin₂⟩ := h2
  refine ⟨a₁, c₂, fun j hj => ⟨(hab₁ j hj).1, (hbc₂ j hj).2⟩, ?_⟩
  rw [BijPebbleWinsForever, genPebbleWinsForever_iff_forall_genPebbleWins] at hwin₁ hwin₂ ⊢
  intro n
  have hwin₂' : BijPebbleWins Language.graph n (prefixSet k m) b₁ c₂ :=
    genPebbleWins_congr (fun j hj => ((hbc₂ j hj).1.trans (hab₁ j hj).2.symm))
      (fun _ _ => rfl) (hwin₂ n)
  exact (hwin₁ n).trans hwin₂'

private theorem TupleWin.partialIso {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (hm : m ≤ k + 1) {u : Fin m → V} {w : Fin m → W} (h : TupleWin G H k u w) :
    ∀ i j : Fin m, (u i = u j ↔ w i = w j) ∧ (G.Adj (u i) (u j) ↔ H.Adj (w i) (w j)) := by
  let := G.structure; let := H.structure
  obtain ⟨a, b, hab, hwin⟩ := h
  have hpiso := (hwin.genPebbleWins 0).partialIsoOn
  rw [partialIsoOn_graph_iff] at hpiso
  intro i j
  let i' : Fin (k + 1) := ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  let j' : Fin (k + 1) := ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  have hi' : i' ∈ prefixSet k m := i.isLt
  have hj' : j' ∈ prefixSet k m := j.isLt
  have hres := hpiso i' hi' j' hj'
  have hai := (hab i' hi').1
  have hbi := (hab i' hi').2
  have haj := (hab j' hj').1
  have hbj := (hab j' hj').2
  simpa only [hai, hbi, haj, hbj, Fin.eta] using hres

private theorem TupleWin.init [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    {u : Fin m → V} {v : V} {w : Fin m → W} {z : W}
    (h : TupleWin G H k (Fin.snoc u v) (Fin.snoc w z)) : TupleWin G H k u w := by
  let := G.structure; let := H.structure
  obtain ⟨a, b, hab, hwin⟩ := h
  refine ⟨a, b, fun j hj => ?_, ?_⟩
  · have h1 := hab j (Nat.lt_succ_of_lt hj)
    have hsnoc1 :
        (Fin.snoc u v : Fin (m + 1) → V) ⟨j.val, Nat.lt_succ_of_lt hj⟩ = u ⟨j.val, hj⟩ := by
      simp [Fin.snoc, hj]
    have hsnoc2 :
        (Fin.snoc w z : Fin (m + 1) → W) ⟨j.val, Nat.lt_succ_of_lt hj⟩ = w ⟨j.val, hj⟩ := by
      simp [Fin.snoc, hj]
    exact ⟨h1.1.trans hsnoc1, h1.2.trans hsnoc2⟩
  · rw [BijPebbleWinsForever, genPebbleWinsForever_iff_forall_genPebbleWins] at hwin ⊢
    exact fun n => (hwin n).of_subset (prefixSet_mono (Nat.le_succ m))

private def extendFinEquiv {k m : ℕ} (hm : m ≤ k + 1) (σ : Fin m ≃ Fin m) :
    Fin (k + 1) ≃ Fin (k + 1) where
  toFun j :=
    if hj : j.val < m then ⟨(σ ⟨j.val, hj⟩).val, lt_of_lt_of_le (σ _).isLt hm⟩ else j
  invFun j :=
    if hj : j.val < m then ⟨(σ.symm ⟨j.val, hj⟩).val, lt_of_lt_of_le (σ.symm _).isLt hm⟩ else j
  left_inv j := by
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte, (σ ⟨j.val, hj⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    · simp [hj]
  right_inv j := by
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte, (σ.symm ⟨j.val, hj⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
    · simp [hj]

private theorem TupleWin.comp_equiv [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (hm : m ≤ k + 1) (σ : Fin m ≃ Fin m) {u : Fin m → V} {w : Fin m → W}
    (h : TupleWin G H k u w) : TupleWin G H k (u ∘ σ) (w ∘ σ) := by
  let := G.structure; let := H.structure
  obtain ⟨a, b, hab, hwin⟩ := h
  let τ := extendFinEquiv hm σ
  have hpre : τ ⁻¹' prefixSet k m = prefixSet k m := by
    ext j
    simp only [Set.mem_preimage, prefixSet, Set.mem_ofPred_eq, τ, extendFinEquiv, Equiv.coe_fn_mk]
    by_cases hj : j.val < m
    · simp [hj, (σ ⟨j.val, hj⟩).isLt]
    · simp [hj]
  refine ⟨a ∘ τ, b ∘ τ, fun j hj => ?_, ?_⟩
  · have hτ : (τ j).val < m := by
      simp only [τ, extendFinEquiv, Equiv.coe_fn_mk, hj, ↓reduceDIte]
      exact (σ ⟨j.val, hj⟩).isLt
    have h1 := hab (τ j) hτ
    have hidx : (⟨(τ j).val, hτ⟩ : Fin m) = σ ⟨j.val, hj⟩ := by
      ext; simp [τ, extendFinEquiv, hj]
    exact ⟨by simpa [hidx] using h1.1, by simpa [hidx] using h1.2⟩
  · rw [BijPebbleWinsForever, genPebbleWinsForever_iff_forall_genPebbleWins] at hwin ⊢
    intro n
    rw [← hpre]
    exact (genPebbleWins_comp_equiv_iff τ).2 (hwin n)

private theorem TupleWin.comp_equiv_iff [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k m : ℕ} (hm : m ≤ k + 1) (σ : Fin m ≃ Fin m) {u : Fin m → V} {w : Fin m → W} :
    TupleWin G H k (u ∘ σ) (w ∘ σ) ↔ TupleWin G H k u w :=
  ⟨fun h => by
    have h' := h.comp_equiv hm σ.symm
    simpa [Function.comp_assoc] using h',
    fun h => h.comp_equiv hm σ⟩

private theorem TupleWin.exists_equiv_snoc [Finite V] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ} (hm : m ≤ k)
    {u : Fin m → V} {w : Fin m → W} (h : TupleWin G H k u w) :
    ∃ f : V ≃ W, ∀ v : V, TupleWin G H k (Fin.snoc u v) (Fin.snoc w (f v)) := by
  let := G.structure; let := H.structure
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  have hpad := (tupleWin_iff_pad v₀ w₀).1 h
  obtain ⟨I, hI, hImem⟩ := genPebbleWinsForever_iff_exists_isGenPebbleBackAndForth.1 hpad
  obtain ⟨f, hf⟩ := hI.step hImem ⟨m, Nat.lt_succ_of_le hm⟩
  refine ⟨f, fun v => (tupleWin_iff_pad v₀ w₀).2 ?_⟩
  rw [BijPebbleWinsForever, genPebbleWinsForever_iff_forall_genPebbleWins]
  intro n
  have hstep := (hI.genPebbleWins (hf v) (n := n))
  rw [insert_prefixSet hm] at hstep
  exact genPebbleWins_congr (eqOn_update_padTuple hm u v₀ v)
    (eqOn_update_padTuple hm w w₀ (f v)) hstep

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

private def snocCongr {α β : Type*} {m : ℕ} (F : (Fin m → α) ≃ (Fin m → β))
    (g : (Fin m → α) → (α ≃ β)) : (Fin (m + 1) → α) ≃ (Fin (m + 1) → β) where
  toFun t := Fin.snoc (F (Fin.init t)) (g (Fin.init t) (t (Fin.last m)))
  invFun s := Fin.snoc (F.symm (Fin.init s)) ((g (F.symm (Fin.init s))).symm (s (Fin.last m)))
  left_inv t := by simp
  right_inv s := by simp

private theorem exists_equiv_tupleWin [Finite V] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    ∀ {m : ℕ}, m ≤ k + 1 → ∃ Φ : (Fin m → V) ≃ (Fin m → W), ∀ u, TupleWin G H k u (Φ u)
  | 0, _ => ⟨Equiv.ofUnique _ _, fun u => by
      have hu : u = Fin.elim0 := funext fun i => Fin.elim0 i
      have hw : (Equiv.ofUnique (Fin 0 → V) (Fin 0 → W) Fin.elim0) = Fin.elim0 :=
        funext fun i => Fin.elim0 i
      rw [hu, hw]; exact h0⟩
  | m + 1, hm => by
    obtain ⟨Φ, hΦ⟩ := exists_equiv_tupleWin h0 (Nat.le_of_succ_le hm)
    have hmove : ∀ u : Fin m → V, ∃ f : V ≃ W,
        ∀ v : V, TupleWin G H k (Fin.snoc u v) (Fin.snoc (Φ u) (f v)) :=
      fun u => (hΦ u).exists_equiv_snoc (Nat.le_of_succ_le_succ hm)
    choose g hg using hmove
    refine ⟨snocCongr Φ g, fun t => ?_⟩
    simpa only [Fin.snoc_init_self, snocCongr, Equiv.coe_fn_mk] using
      hg (Fin.init t) (t (Fin.last m))

private theorem card_eq_of_tupleWin_zero [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) : Fintype.card V = Fintype.card W := by
  obtain ⟨Φ, _⟩ := exists_equiv_tupleWin h0 (m := 1) (Nat.succ_le_succ (Nat.zero_le k))
  have h1 := Fintype.card_congr Φ
  simpa only [Fintype.card_fun, Fintype.card_fin, pow_one] using h1

open Classical in
/-- The `TupleWin`-equivalence class of `u : Fin m → V` inside `G`. -/
private noncomputable def winClassG [Fintype V] (G : SimpleGraph V) (k : ℕ) {m : ℕ}
    (u : Fin m → V) : Finset (Fin m → V) :=
  Finset.univ.filter fun u' => TupleWin G G k u u'

open Classical in
/-- The `TupleWin`-matching class of `u : Fin m → V` inside `H`. -/
private noncomputable def winClassH [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    {m : ℕ} (u : Fin m → V) : Finset (Fin m → W) :=
  Finset.univ.filter fun w => TupleWin G H k u w

open Classical in
/-- The extension fiber of `u'` inside `G` matching `Fin.snoc u v`. -/
private noncomputable def winExtG [Fintype V] (G : SimpleGraph V) (k : ℕ) {m : ℕ}
    (u : Fin m → V) (v : V) (u' : Fin m → V) : Finset V :=
  Finset.univ.filter fun v' => TupleWin G G k (Fin.snoc u v) (Fin.snoc u' v')

open Classical in
/-- The extension fiber of `w` inside `H` matching `Fin.snoc u v`. -/
private noncomputable def winExtH [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ)
    {m : ℕ} (u : Fin m → V) (v : V) (w : Fin m → W) : Finset W :=
  Finset.univ.filter fun z => TupleWin G H k (Fin.snoc u v) (Fin.snoc w z)

open Classical in
private theorem card_winClassG_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) {m : ℕ}
    (u : Fin m → V) : 0 < #(winClassG G k u) :=
  Finset.card_pos.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, TupleWin.refl u⟩⟩

open Classical in
private theorem card_winClassG_le [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) {m : ℕ}
    (hm : m ≤ k + 1) (u : Fin m → V) : #(winClassG G k u) ≤ Fintype.card V ^ (k + 1) := by
  calc #(winClassG G k u)
      ≤ Fintype.card (Fin m → V) := Finset.card_le_univ _
    _ = Fintype.card V ^ m := by simp
    _ ≤ Fintype.card V ^ (k + 1) := Nat.pow_le_pow_right Fintype.card_pos hm

open Classical in
private theorem card_filter_eq_of_equiv_iff {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} {Q : β → Prop} (Φ : α ≃ β) (hiff : ∀ x, P x ↔ Q (Φ x)) :
    #(Finset.univ.filter Q) = #(Finset.univ.filter P) := by
  symm
  refine Finset.card_bij (fun x _ => Φ x)
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff x).1 (Finset.mem_filter.1 hx).2⟩)
    (fun _ _ _ _ h => Φ.injective h) (fun y hy => ?_)
  refine ⟨Φ.symm y, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hiff (Φ.symm y)).2 ?_⟩,
    Φ.apply_symm_apply y⟩
  simpa only [Equiv.apply_symm_apply] using (Finset.mem_filter.1 hy).2

open Classical in
private theorem card_winClassH_eq_card_winClassG [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) (hm : m ≤ k + 1) (u : Fin m → V) :
    #(winClassH G H k u) = #(winClassG G k u) := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_tupleWin h0 hm
  exact card_filter_eq_of_equiv_iff Φ fun u' =>
    ⟨fun h => h.trans (hΦ u'), fun h => h.trans (hΦ u').symm⟩

open Classical in
private theorem card_winClassG_eq_of_tupleWin [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) (hm : m ≤ k + 1)
    {u : Fin m → V} {w : Fin m → W} (huw : TupleWin G H k u w) :
    #(winClassG G k u) = #(winClassG H k w) := by
  rw [← card_winClassH_eq_card_winClassG h0 hm u]
  congr 1
  ext w'
  simp only [winClassH, winClassG, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => huw.symm.trans h, fun h => huw.trans h⟩

open Classical in
private theorem card_winClassG_comp_equiv [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    (hm : m ≤ k + 1) (σ : Fin m ≃ Fin m) (u : Fin m → V) :
    #(winClassG G k (u ∘ σ)) = #(winClassG G k u) := by
  symm
  refine Finset.card_bij (fun u' _ => u' ∘ σ) ?_ ?_ ?_
  · intro u' hu'
    rw [winClassG, Finset.mem_filter] at hu' ⊢
    exact ⟨Finset.mem_univ _, hu'.2.comp_equiv hm σ⟩
  · intro u₁ _ u₂ _ hEq
    funext i
    have := congrFun hEq (σ.symm i)
    simpa using this
  · intro u' hu'
    rw [winClassG, Finset.mem_filter] at hu'
    refine ⟨u' ∘ σ.symm, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have h1 := hu'.2.comp_equiv hm σ.symm
      simpa [Function.comp_assoc] using h1
    · funext i; simp

open Classical in
private theorem card_winExtH_eq_card_winExtG [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ} (hm : m ≤ k)
    {u : Fin m → V} (v : V) {w : Fin m → W} (huw : TupleWin G H k u w) :
    #(winExtH G H k u v w) = #(winExtG G k u v u) := by
  obtain ⟨f, hf⟩ := huw.exists_equiv_snoc hm
  exact card_filter_eq_of_equiv_iff f fun v' =>
    ⟨fun h => h.trans (hf v'), fun h => h.trans (hf v').symm⟩

open Classical in
private theorem card_winClassG_snoc [Fintype V] [Nonempty V] {G : SimpleGraph V} {k m : ℕ}
    (hm : m ≤ k) (u : Fin m → V) (v : V) :
    #(winClassG G k (Fin.snoc u v)) = #(winClassG G k u) * #(winExtG G k u v u) := by
  have hbij : #(winClassG G k (Fin.snoc u v)) =
      #((winClassG G k u).sigma fun u' => winExtG G k u v u') := by
    refine Finset.card_bij (fun t _ => ⟨Fin.init t, t (Fin.last m)⟩) ?_ ?_ ?_
    · intro t ht
      rw [winClassG, Finset.mem_filter] at ht
      rw [Finset.mem_sigma, winClassG, winExtG, Finset.mem_filter, Finset.mem_filter]
      have hsnoc : Fin.snoc (Fin.init t) (t (Fin.last m)) = t := Fin.snoc_init_self t
      exact ⟨⟨Finset.mem_univ _, (hsnoc ▸ ht.2).init⟩, ⟨Finset.mem_univ _, hsnoc.symm ▸ ht.2⟩⟩
    · intro t₁ _ t₂ _ hEq
      have h1 : Fin.init t₁ = Fin.init t₂ := congrArg Sigma.fst hEq
      have h2 : t₁ (Fin.last m) = t₂ (Fin.last m) := by
        simpa using congrArg Sigma.snd hEq
      rw [← Fin.snoc_init_self t₁, ← Fin.snoc_init_self t₂, h1, h2]
    · rintro ⟨u', v'⟩ hp
      rw [Finset.mem_sigma, winClassG, winExtG, Finset.mem_filter, Finset.mem_filter] at hp
      refine ⟨Fin.snoc u' v', Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.2.2⟩, ?_⟩
      ext <;> simp
  rw [hbij, Finset.card_sigma]
  have hconst : ∀ u' ∈ winClassG G k u, #(winExtG G k u v u') = #(winExtG G k u v u) := by
    intro u' hu'
    rw [winClassG, Finset.mem_filter] at hu'
    exact card_winExtH_eq_card_winExtG hm v hu'.2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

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

private theorem card_winClassG_dvd_wlDenom [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ)
    {m : ℕ} (hm : m ≤ k + 1) (u : Fin m → V) : #(winClassG G k u) ∣ wlDenom V k :=
  Nat.dvd_factorial (card_winClassG_pos G k u) (card_winClassG_le G k hm u)

open Classical in
/-- Scaled integer weight of a tuple pair `(u, w)`: `(|V|^(k+1))! / |[u]_G|` when `u ~ w`, and `0`
otherwise. -/
private noncomputable def tupleWeightNat [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) {m : ℕ} (u : Fin m → V) (w : Fin m → W) : ℕ :=
  if TupleWin G H k u w then wlDenom V k / #(winClassG G k u) else 0

open Classical in
private theorem tupleWeightNat_zero [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    tupleWeightNat G H k Fin.elim0 Fin.elim0 = wlDenom V k := by
  have hcard1 : #(winClassG G k (Fin.elim0 : Fin 0 → V)) = 1 := by
    have huniv : winClassG G k (Fin.elim0 : Fin 0 → V) = Finset.univ := by
      ext u
      simp only [winClassG, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have : u = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [this]
      exact TupleWin.refl _
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  simp [tupleWeightNat, h0, hcard1]

open Classical in
private theorem tupleWeightNat_comp_equiv [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k m : ℕ} (hm : m ≤ k + 1) (σ : Fin m ≃ Fin m) (u : Fin m → V) (w : Fin m → W) :
    tupleWeightNat G H k (u ∘ σ) (w ∘ σ) = tupleWeightNat G H k u w := by
  simp only [tupleWeightNat, TupleWin.comp_equiv_iff hm σ, card_winClassG_comp_equiv hm σ]

open Classical in
private theorem tupleWeightNat_symm [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) (hm : m ≤ k + 1)
    (u : Fin m → V) (w : Fin m → W) :
    tupleWeightNat G H k u w = tupleWeightNat H G k w u := by
  simp only [tupleWeightNat]
  by_cases huw : TupleWin G H k u w
  · have hwu : TupleWin H G k w u := huw.symm
    have hcardVW : Fintype.card V = Fintype.card W := card_eq_of_tupleWin_zero h0
    have hdenom : wlDenom V k = wlDenom W k := by simp [wlDenom, hcardVW]
    simp [huw, hwu, hdenom, card_winClassG_eq_of_tupleWin h0 hm huw]
  · have hwu : ¬ TupleWin H G k w u := fun h => huw h.symm
    simp [huw, hwu]

open Classical in
private theorem sum_tupleWeightNat_snoc [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k m : ℕ} (hm : m ≤ k) (u : Fin m → V) (v : V)
    (w : Fin m → W) :
    ∑ z : W, tupleWeightNat G H k (Fin.snoc u v) (Fin.snoc w z) =
      tupleWeightNat G H k u w := by
  by_cases huw : TupleWin G H k u w
  · simp only [tupleWeightNat, huw, ↓reduceIte]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have hfilt : (Finset.univ.filter fun z : W => TupleWin G H k (Fin.snoc u v) (Fin.snoc w z)) =
        winExtH G H k u v w := rfl
    rw [hfilt, card_winExtH_eq_card_winExtG hm v huw, card_winClassG_snoc hm u v]
    have hdvd : #(winClassG G k u) * #(winExtG G k u v u) ∣ wlDenom V k := by
      rw [← card_winClassG_snoc hm u v]
      exact card_winClassG_dvd_wlDenom G k (Nat.succ_le_succ hm) (Fin.snoc u v)
    obtain ⟨q, hq⟩ := hdvd
    have hpos_c : 0 < #(winClassG G k u) := card_winClassG_pos G k u
    have hpos_e : 0 < #(winExtG G k u v u) :=
      Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, TupleWin.refl _⟩⟩
    rw [hq, Nat.mul_div_cancel_left _ (Nat.mul_pos hpos_c hpos_e),
      mul_assoc, Nat.mul_div_cancel_left _ hpos_c]
  · simp only [tupleWeightNat, huw, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hn : ¬ TupleWin G H k (Fin.snoc u v) (Fin.snoc w z) := fun h => huw h.init
    simp [hn]

open Classical in
/-- Scaled weight of a partial vertex map `φ : ↥A → W` on `A : Finset V`. -/
private noncomputable def mapWeightNat [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) (A : Finset V) (φ : ↥A → W) : ℕ :=
  tupleWeightNat G H k (fun i : Fin (#A) => (A.equivFin.symm i).val)
    (fun i : Fin (#A) => φ (A.equivFin.symm i))

open Classical in
private theorem mapWeightNat_eq_of_equiv [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k m : ℕ} (A : Finset V) (hA : #A ≤ k + 1) (e : Fin m ≃ ↥A) (φ : ↥A → W) :
    mapWeightNat G H k A φ = tupleWeightNat G H k (fun i => (e i).val) (fun i => φ (e i)) := by
  have hm : m = #A := by simpa using Fintype.card_congr e
  subst hm
  let σ : Fin (#A) ≃ Fin (#A) := e.trans A.equivFin
  have h1 : (fun i => (e i).val) = (fun i => (A.equivFin.symm i).val) ∘ σ := by
    funext i; simp [σ]
  have h2 : (fun i => φ (e i)) = (fun i => φ (A.equivFin.symm i)) ∘ σ := by
    funext i; simp [σ]
  rw [h1, h2, tupleWeightNat_comp_equiv hA σ, mapWeightNat]

private theorem sum_mapWeightNat_insert [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {A : Finset V}
    {v : V} (hv : v ∉ A) (hA : #(insert v A) ≤ k + 1) (φ : ↥A → W) :
    ∑ ψ ∈ Finset.univ.filter (fun ψ : ↥(insert v A) → W =>
        ∀ a : ↥A, ψ ⟨a.val, Finset.mem_insert_of_mem a.property⟩ = φ a),
      mapWeightNat G H k (insert v A) ψ = mapWeightNat G H k A φ := by
  have hAk : #A ≤ k := by rw [Finset.card_insert_of_notMem hv] at hA; omega
  let e : Fin (#A + 1) ≃ ↥(insert v A) :=
    { toFun := fun i =>
        if hi : i.val < #A then
          ⟨(A.equivFin.symm ⟨i.val, hi⟩).val, Finset.mem_insert_of_mem (A.equivFin.symm _).property⟩
        else ⟨v, Finset.mem_insert_self v A⟩
      invFun := fun a =>
        if ha : a.val ∈ A then (A.equivFin ⟨a.val, ha⟩).castSucc else Fin.last #A
      left_inv := fun i => by
        by_cases hi : i.val < #A
        · simp only [hi, ↓reduceDIte, (A.equivFin.symm ⟨i.val, hi⟩).property]
          ext
          simp only [Fin.val_castSucc, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [hi, ↓reduceDIte, hv]
          ext; dsimp; omega
      right_inv := fun a => by
        by_cases ha : a.val ∈ A
        · simp only [ha, ↓reduceDIte, Fin.val_castSucc, (A.equivFin ⟨a.val, ha⟩).isLt, Fin.eta,
            Equiv.symm_apply_apply]
        · have hav : a.val = v := (Finset.mem_insert.1 a.property).resolve_right ha
          simp only [ha, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
          exact Subtype.ext hav.symm }
  let extMap (z : W) : ↥(insert v A) → W := fun a =>
    if ha : a.val ∈ A then φ ⟨a.val, ha⟩ else z
  have hsum_eq :
      ∑ ψ ∈ Finset.univ.filter (fun ψ : ↥(insert v A) → W =>
          ∀ a : ↥A, ψ ⟨a.val, Finset.mem_insert_of_mem a.property⟩ = φ a),
        mapWeightNat G H k (insert v A) ψ =
      ∑ z : W, mapWeightNat G H k (insert v A) (extMap z) := by
    symm
    refine Finset.sum_bij (fun z _ => extMap z) ?_ ?_ ?_ ?_
    · intro z _
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ?_⟩
      simp [extMap, a.property]
    · intro z₁ _ z₂ _ hEq
      have := congrFun hEq ⟨v, Finset.mem_insert_self v A⟩
      simpa [extMap, hv] using this
    · intro ψ hψ
      rw [Finset.mem_filter] at hψ
      refine ⟨ψ ⟨v, Finset.mem_insert_self v A⟩, Finset.mem_univ _, ?_⟩
      funext a
      by_cases ha : a.val ∈ A
      · simp only [extMap, ha, ↓reduceDIte]
        exact (hψ.2 ⟨a.val, ha⟩).symm
      · have hav : a.val = v := (Finset.mem_insert.1 a.property).resolve_right ha
        have haeq : a = ⟨v, Finset.mem_insert_self v A⟩ := Subtype.ext hav
        simp only [extMap, ha, ↓reduceDIte]
        rw [haeq]
    · intro _ _; rfl
  rw [hsum_eq]
  have hterm (z : W) :
      mapWeightNat G H k (insert v A) (extMap z) =
        tupleWeightNat G H k (Fin.snoc (fun i : Fin (#A) => (A.equivFin.symm i).val) v)
          (Fin.snoc (fun i : Fin (#A) => φ (A.equivFin.symm i)) z) := by
    rw [mapWeightNat_eq_of_equiv (insert v A) hA e (extMap z)]
    congr 1
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [e]
      · simp [e, j.isLt]
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [e, extMap, hv]
      · simp [e, extMap, j.isLt, (A.equivFin.symm j).property]
  simp_rw [hterm]
  exact sum_tupleWeightNat_snoc hAk _ v _

/-- **Peeling lemma**: summing `mapWeightNat` over all extensions of `φ : ↥A → W` to `A' ⊇ A`
(with `#A' ≤ k + 1`) recovers `mapWeightNat G H k A φ`. -/
private theorem sum_mapWeightNat_restrict [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} :
    ∀ (n : ℕ) {A A' : Finset V} (hAA' : A ⊆ A'), #(A' \ A) = n → #A' ≤ k + 1 → ∀ (φ : ↥A → W),
      ∑ ψ ∈ Finset.univ.filter (fun ψ : ↥A' → W => ∀ a : ↥A, ψ ⟨a.val, hAA' a.property⟩ = φ a),
        mapWeightNat G H k A' ψ = mapWeightNat G H k A φ
  | 0, A, A', hAA', hn, _, φ => by
    have hsub : A' ⊆ A := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn)
    have hEq : A = A' := Finset.Subset.antisymm hAA' hsub
    subst hEq
    have hsing : (Finset.univ.filter fun ψ : ↥A → W => ∀ a : ↥A, ψ a = φ a) = {φ} := by
      ext ψ; simp [funext_iff]
    rw [hsing, Finset.sum_singleton]
  | n + 1, A, A', hAA', hn, hA', φ => by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < #(A' \ A))
    have hvA' : v ∈ A' := (Finset.mem_sdiff.1 hv).1
    have hvA : v ∉ A := (Finset.mem_sdiff.1 hv).2
    let B : Finset V := A'.erase v
    have hvB : v ∉ B := Finset.notMem_erase v A'
    have hAB : A ⊆ B := fun x hx => Finset.mem_erase.2 ⟨fun hxv => hvA (hxv ▸ hx), hAA' hx⟩
    have hins : insert v B = A' := Finset.insert_erase hvA'
    have hBcard : #B ≤ k + 1 := by dsimp only [B]; finset_card
    have hBsdiff : #(B \ A) = n := by dsimp only [B]; finset_card
    have ih := sum_mapWeightNat_restrict (G := G) (H := H) n hAB hBsdiff hBcard φ
    rw [← ih]
    revert hAA' hA'
    rw [← hins]
    intro hAA' hA'
    let res : (↥(insert v B) → W) → (↥B → W) := fun ψ b => ψ ⟨b.val,
        Finset.mem_insert_of_mem b.property⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := res)
      (t := Finset.univ.filter fun ψ' : ↥B → W => ∀ a : ↥A, ψ' ⟨a.val, hAB a.property⟩ = φ a)
      (fun ψ hψ => by
        rw [Finset.mem_filter] at hψ ⊢
        exact ⟨Finset.mem_univ _, fun a => hψ.2 a⟩)]
    refine Finset.sum_congr rfl fun ψ' hψ' => ?_
    rw [Finset.mem_filter] at hψ'
    have hfilt :
        (Finset.univ.filter fun ψ : ↥(insert v B) → W => ∀ a : ↥A, ψ ⟨a.val,
            hAA' a.property⟩ = φ a).filter
          (fun ψ => res ψ = ψ') =
        Finset.univ.filter fun ψ : ↥(insert v B) → W =>
          ∀ b : ↥B, ψ ⟨b.val, Finset.mem_insert_of_mem b.property⟩ = ψ' b := by
      ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, res]
      exact ⟨fun h => h.2, fun h => ⟨fun a => (h ⟨a.val, hAB a.property⟩).trans (hψ'.2 a), h⟩⟩
    rw [hfilt]
    exact sum_mapWeightNat_insert hvB hA' ψ'

open Classical in
/-- The `{0, 1}` assignment on `V × W` induced by a partial vertex map `φ : ↥A → W`. -/
private noncomputable def assignOfMap (A : Finset V) (φ : ↥A → W) (p : V × W) : Bool :=
  if hp : p.1 ∈ A then decide (φ ⟨p.1, hp⟩ = p.2) else false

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
  have hm : m = #S := by simpa using Fintype.card_congr e
  subst hm
  simp only [wlMomNat, hS, ↓reduceIte]
  let σ : Fin (#S) ≃ Fin (#S) := e.trans S.equivFin
  have h1 : (fun i => (e i).val.1) = (fun i => (S.equivFin.symm i).val.1) ∘ σ := by
    funext i; simp [σ]
  have h2 : (fun i => (e i).val.2) = (fun i => (S.equivFin.symm i).val.2) ∘ σ := by
    funext i; simp [σ]
  rw [h1, h2, tupleWeightNat_comp_equiv hS σ]

open Classical in
private theorem wlMomNat_empty [Fintype V] [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    wlMomNat G H k ∅ = wlDenom V k := by
  rw [wlMomNat_eq_of_equiv (Nat.zero_le _) (Equiv.equivOfIsEmpty (Fin 0) ↥(∅ : Finset (V × W)))]
  have h1 : (fun i : Fin 0 => ((Equiv.equivOfIsEmpty (Fin 0) ↥(∅ : Finset (V × W))) i).val.1) =
      Fin.elim0 := funext fun i => Fin.elim0 i
  have h2 : (fun i : Fin 0 => ((Equiv.equivOfIsEmpty (Fin 0) ↥(∅ : Finset (V × W))) i).val.2) =
      Fin.elim0 := funext fun i => Fin.elim0 i
  rw [h1, h2]
  exact tupleWeightNat_zero h0

open Classical in
private theorem wlMomNat_eq_zero_of_not_isPartialIso [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {S : Finset (V × W)} (h : ¬ IsPartialIso G H S) :
    wlMomNat G H k S = 0 := by
  rw [wlMomNat]
  split_ifs with hS
  · have hn : ¬ TupleWin G H k (fun i : Fin (#S) => (S.equivFin.symm i).val.1)
        (fun i : Fin (#S) => (S.equivFin.symm i).val.2) := by
      intro hwin
      apply h
      rw [isPartialIso_iff]
      intro p hp q hq
      have hpiso := hwin.partialIso hS (S.equivFin ⟨p, hp⟩) (S.equivFin ⟨q, hq⟩)
      simpa using hpiso
    simp [tupleWeightNat, hn]
  · rfl

open Classical in
private theorem wlMomNat_swap [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0)
    (S : Finset (V × W)) :
    wlMomNat G H k S = wlMomNat H G k (S.image Prod.swap) := by
  have hcard : #(S.image Prod.swap) = #S :=
    Finset.card_image_of_injective S Prod.swap_injective
  by_cases hS : #S ≤ k + 1
  · let e : Fin (#S) ≃ ↥(S.image Prod.swap) :=
      { toFun := fun i => ⟨(S.equivFin.symm i).val.swap,
          Finset.mem_image_of_mem _ (S.equivFin.symm i).property⟩
        invFun := fun p => S.equivFin ⟨p.val.swap, by
          obtain ⟨q, hq, hEq⟩ := Finset.mem_image.1 p.property
          rw [← hEq, Prod.swap_swap]; exact hq⟩
        left_inv := fun i => by simp
        right_inv := fun p => by ext <;> simp }
    rw [wlMomNat_eq_of_equiv (hcard.symm ▸ hS) e]
    simp only [wlMomNat, hS, ↓reduceIte]
    exact tupleWeightNat_symm h0 hS _ _
  · have hS' : ¬ #(S.image Prod.swap) ≤ k + 1 := hcard.symm ▸ hS
    simp [wlMomNat, hS, hS']

open Classical in
private theorem mapWeightNat_eq_zero_of_not_partialIso [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {A : Finset V} (hA : #A ≤ k + 1) {φ : ↥A → W}
    (h : ∃ a b : ↥A, ¬ ((a.val = b.val ↔ φ a = φ b) ∧ (G.Adj a.val b.val ↔ H.Adj (φ a) (φ b)))) :
    mapWeightNat G H k A φ = 0 := by
  have hn : ¬ TupleWin G H k (fun i : Fin (#A) => (A.equivFin.symm i).val)
      (fun i : Fin (#A) => φ (A.equivFin.symm i)) := by
    intro hwin
    obtain ⟨a, b, hab⟩ := h
    have hpiso := hwin.partialIso hA (A.equivFin a) (A.equivFin b)
    simp only [Equiv.symm_apply_apply] at hpiso
    exact hab hpiso
  simp [mapWeightNat, tupleWeightNat, hn]

/-- **Master marginal theorem**: for any `A : Finset V` with `#A ≤ k + 1` and any `S ⊆ V × W`
whose first projections lie in `A`, summing `mapWeightNat` over partial maps matching `S` equals
`wlMomNat G H k S`. -/
private theorem sum_mapWeightNat_filter_eq_wlMomNat [Fintype V] [Fintype W] [DecidableEq V]
    [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    {A : Finset V} (hA : #A ≤ k + 1) {S : Finset (V × W)} (hSA : ∀ p ∈ S, p.1 ∈ A) :
    ∑ φ ∈ Finset.univ.filter (fun φ : ↥A → W => ∀ p ∈ S, assignOfMap A φ p = true),
      mapWeightNat G H k A φ = wlMomNat G H k S := by
  by_cases hpi : IsPartialIso G H S
  · let := Classical.decEq W
    let AS : Finset V := S.image Prod.fst
    have hAS_sub : AS ⊆ A := fun v hv => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
      exact hSA p hp
    have hS_inj : Set.InjOn (Prod.fst : V × W → V) (S : Set (V × W)) := fun p hp q hq hEq =>
      Prod.ext hEq ((isPartialIso_iff.1 hpi p hp q hq).1.1 hEq)
    have hcard_AS : #AS = #S := Finset.card_image_of_injOn hS_inj
    have hS_le : #S ≤ k + 1 := (hcard_AS ▸ Finset.card_le_card hAS_sub).trans hA
    have hmatch : ∀ a : ↥AS, ∃ w : W, (a.val, w) ∈ S := fun a => by
      obtain ⟨p, hp, hpa⟩ := Finset.mem_image.1 a.property
      exact ⟨p.2, by rwa [← hpa]⟩
    let φS : ↥AS → W := fun a => Classical.choose (hmatch a)
    have hφS_mem : ∀ a : ↥AS, (a.val, φS a) ∈ S := fun a => Classical.choose_spec (hmatch a)
    have hφS_eq : ∀ p : V × W, (hp : p ∈ S) → φS ⟨p.1, Finset.mem_image_of_mem _ hp⟩ = p.2 :=
      fun p hp =>
        (isPartialIso_iff.1 hpi _ (hφS_mem ⟨p.1, Finset.mem_image_of_mem _ hp⟩) p hp).1.1 rfl
    refine (Finset.sum_congr ?_ fun _ _ => rfl).trans
      ((sum_mapWeightNat_restrict #(A \ AS) hAS_sub rfl hA φS).trans ?_)
    · ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h a
        have hmem := hφS_mem a
        simpa [assignOfMap, hAS_sub a.property] using h (a.val, φS a) hmem
      · intro h p hp
        simp only [assignOfMap, hSA p hp, ↓reduceDIte, decide_eq_true_eq]
        exact (h ⟨p.1, Finset.mem_image_of_mem _ hp⟩).trans (hφS_eq p hp)
    · let e : Fin (#AS) ≃ ↥S :=
        { toFun := fun i => ⟨((AS.equivFin.symm i).val, φS (AS.equivFin.symm i)),
            hφS_mem (AS.equivFin.symm i)⟩
          invFun := fun p => AS.equivFin ⟨p.val.1, Finset.mem_image_of_mem _ p.property⟩
          left_inv := fun i => by simp
          right_inv := fun p => by
            ext
            · simp
            · simp [hφS_eq p.val p.property] }
      rw [wlMomNat_eq_of_equiv hS_le e, mapWeightNat]
      rfl
  · rw [wlMomNat_eq_zero_of_not_isPartialIso hpi]
    refine Finset.sum_eq_zero fun φ hφ => ?_
    rw [Finset.mem_filter] at hφ
    refine mapWeightNat_eq_zero_of_not_partialIso hA ?_
    by_contra hall
    push Not at hall
    apply hpi
    rw [isPartialIso_iff]
    intro p hp q hq
    have hp1 : φ ⟨p.1, hSA p hp⟩ = p.2 := by
      have := hφ.2 p hp; simpa [assignOfMap, hSA p hp] using this
    have hq1 : φ ⟨q.1, hSA q hq⟩ = q.2 := by
      have := hφ.2 q hq; simpa [assignOfMap, hSA q hq] using this
    have hres := hall ⟨p.1, hSA p hp⟩ ⟨q.1, hSA q hq⟩
    rwa [hp1, hq1] at hres

open Classical in
/-- Row-sum consistency for `wlMomNat`: for `#S ≤ k` and any `v : V`, summing
`wlMomNat (insert (v, w) S)` over `w : W` equals `wlMomNat S`. -/
private theorem sum_wlMomNat_insert_row [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} {S : Finset (V × W)} (hS : #S ≤ k) (v : V) :
    ∑ w : W, wlMomNat G H k (insert (v, w) S) = wlMomNat G H k S := by
  let A : Finset V := insert v (S.image Prod.fst)
  have hA : #A ≤ k + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hS) 1)
  have hSA : ∀ p ∈ S, p.1 ∈ A := fun p hp =>
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)
  have hSA' (w : W) : ∀ p ∈ insert (v, w) S, p.1 ∈ A := fun p hp => by
    rcases Finset.mem_insert.1 hp with rfl | hpS
    · exact Finset.mem_insert_self v _
    · exact hSA p hpS
  rw [← sum_mapWeightNat_filter_eq_wlMomNat (G := G) (H := H) (k := k) hA hSA]
  simp_rw [← sum_mapWeightNat_filter_eq_wlMomNat (G := G) (H := H) (k := k) hA (hSA' _)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : ↥A → W => φ ⟨v, Finset.mem_insert_self v _⟩)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  congr 1
  ext φ
  have hvA : v ∈ A := Finset.mem_insert_self v _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, forall_eq_or_imp]
  constructor
  · rintro ⟨hvw, hSφ⟩
    refine ⟨hSφ, ?_⟩
    simpa [assignOfMap, hvA] using hvw
  · rintro ⟨hSφ, hφv⟩
    exact ⟨by simp [assignOfMap, hvA, hφv], hSφ⟩

open Classical in
/-- Column-sum consistency for `wlMomNat`: for `#S ≤ k` and any `w : W`, summing
`wlMomNat (insert (v, w) S)` over `v : V` equals `wlMomNat S`. -/
private theorem sum_wlMomNat_insert_col [Fintype V] [Finite W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0)
    {S : Finset (V × W)} (hS : #S ≤ k) (w : W) :
    ∑ v : V, wlMomNat G H k (insert (v, w) S) = wlMomNat G H k S := by
  let := Fintype.ofFinite W
  have hcard : #(S.image Prod.swap) ≤ k := by
    rwa [Finset.card_image_of_injective S Prod.swap_injective]
  rw [wlMomNat_swap h0 S, ← sum_wlMomNat_insert_row (G := H) (H := G) (k := k) hcard w]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [wlMomNat_swap h0 (insert (v, w) S), Finset.image_insert, Prod.swap_prod_mk]

open Classical in
/-- Adjacency-commutation consistency for `wlMomNat`: for `#S + 1 ≤ k` and any `v : V, w : W`,
the `G`-neighbor sum equals the `H`-neighbor sum. -/
private theorem sum_wlMomNat_adj_eq [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (h0 : TupleWin G H k Fin.elim0 Fin.elim0)
    {S : Finset (V × W)} (hS : #S + 1 ≤ k) (v : V) (w : W) :
    ∑ v' ∈ Finset.univ.filter (G.Adj v), wlMomNat G H k (insert (v', w) S) =
      ∑ w' ∈ Finset.univ.filter (H.Adj w), wlMomNat G H k (insert (v, w') S) := by
  have hkillG (v' : V) (w' : W) (hG : G.Adj v v') (hH : ¬ H.Adj w w') :
      wlMomNat G H k (insert (v, w') (insert (v', w) S)) = 0 := by
    refine wlMomNat_eq_zero_of_not_isPartialIso fun hpi => ?_
    have h1 := (isPartialIso_iff.1 hpi (v, w') (Finset.mem_insert_self _ _) (v', w)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2
    exact hH (h1.1 hG).symm
  have hkillH (v' : V) (w' : W) (hH : H.Adj w w') (hG : ¬ G.Adj v v') :
      wlMomNat G H k (insert (v', w) (insert (v, w') S)) = 0 := by
    refine wlMomNat_eq_zero_of_not_isPartialIso fun hpi => ?_
    have hmem : (v, w') ∈ insert (v', w) (insert (v, w') S) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h1 := (isPartialIso_iff.1 hpi (v, w') hmem (v', w) (Finset.mem_insert_self _ _)).2
    exact hG (h1.2 hH.symm)
  calc ∑ v' ∈ Finset.univ.filter (G.Adj v), wlMomNat G H k (insert (v', w) S)
      = ∑ v' ∈ Finset.univ.filter (G.Adj v), ∑ w' : W,
          wlMomNat G H k (insert (v, w') (insert (v', w) S)) := by
        refine Finset.sum_congr rfl fun v' _ => ?_
        exact (sum_wlMomNat_insert_row ((Finset.card_insert_le _ _).trans hS) v).symm
    _ = ∑ v' ∈ Finset.univ.filter (G.Adj v), ∑ w' ∈ Finset.univ.filter (H.Adj w),
          wlMomNat G H k (insert (v, w') (insert (v', w) S)) :=
        Finset.sum_congr rfl fun v' hv' =>
          (Finset.sum_filter_of_ne fun w' _ hne =>
            by_contra fun hH => hne (hkillG v' w' (Finset.mem_filter.1 hv').2 hH)).symm
    _ = ∑ w' ∈ Finset.univ.filter (H.Adj w), ∑ v' ∈ Finset.univ.filter (G.Adj v),
          wlMomNat G H k (insert (v', w) (insert (v, w') S)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun v' _ => ?_
        rw [Finset.insert_comm]
    _ = ∑ w' ∈ Finset.univ.filter (H.Adj w), ∑ v' : V,
          wlMomNat G H k (insert (v', w) (insert (v, w') S)) :=
        Finset.sum_congr rfl fun w' hw' =>
          Finset.sum_filter_of_ne fun v' _ hne =>
            by_contra fun hG => hne (hkillH v' w' (Finset.mem_filter.1 hw').2 hG)
    _ = ∑ w' ∈ Finset.univ.filter (H.Adj w), wlMomNat G H k (insert (v, w') S) := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        exact sum_wlMomNat_insert_col h0 ((Finset.card_insert_le _ _).trans hS) w

open Classical in
/-- Scaled multilinear linear map on `MvPolynomial (V × W) R` built from `wlMomNat`. -/
private noncomputable def wlScaledMap [Fintype V] {R : Type*} [CommRing R] (G : SimpleGraph V)
    (H : SimpleGraph W) (k : ℕ) : MvPolynomial (V × W) R →ₗ[R] R :=
  PseudoExpectation.multilinearMomentMap fun S => (wlMomNat G H k S : R)

/-- Every polynomial whose variables have first projections in `A` (`#A ≤ k + 1`) evaluates under
`wlScaledMap` as the `mapWeightNat`-weighted sum of `{0, 1}` evaluations. -/
private theorem wlScaledMap_eq_sum_eval [Fintype V] [Fintype W] [DecidableEq V]
    {R : Type*} [CommRing R] [Nonempty V] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (A : Finset V) (hA : #A ≤ k + 1) (p : MvPolynomial (V × W) R)
    (hp : ∀ α ∈ p.support, ∀ e ∈ α.support, e.1 ∈ A) :
    wlScaledMap (R := R) G H k p =
      ∑ φ : ↥A → W, (mapWeightNat G H k A φ : R) *
        eval (fun e => if assignOfMap A φ e then (1 : R) else 0) p := by
  have hmon (α : V × W →₀ ℕ) (hα : ∀ e ∈ α.support, e.1 ∈ A) (c : R) :
      wlScaledMap (R := R) G H k (monomial α c) =
        ∑ φ : ↥A → W, (mapWeightNat G H k A φ : R) *
          eval (fun e => if assignOfMap A φ e then (1 : R) else 0) (monomial α c) := by
    rw [wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial]
    simp only [eval_monomial, Finsupp.prod]
    have hprod_val (φ : ↥A → W) :
        (∏ e ∈ α.support, (if assignOfMap A φ e then (1 : R) else 0) ^ α e) =
          if ∀ e ∈ α.support, assignOfMap A φ e = true then (1 : R) else 0 := by
      split_ifs with hall
      · refine Finset.prod_eq_one fun e he => by simp [hall e he]
      · push Not at hall
        obtain ⟨e, he, hne⟩ := hall
        refine Finset.prod_eq_zero he ?_
        have hpos : α e ≠ 0 := Finsupp.mem_support_iff.1 he
        simp [Bool.eq_false_iff.2 hne, hpos]
    simp only [hprod_val, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero,
      add_zero]
    have hsum := congrArg (Nat.cast (R := R)) (sum_mapWeightNat_filter_eq_wlMomNat (G := G) (H := H)
      (k := k) hA hα)
    push_cast at hsum
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr (by ext φ; simp) fun φ _ => mul_comm _ _
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs =>
    arg 2; ext φ
    rw [p.as_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α hα => hmon α (hp α hα) (p.coeff α)

private theorem card_support_le_totalDegree {σ R : Type*} [CommSemiring R]
    {q : MvPolynomial σ R} {α : σ →₀ ℕ} (hα : α ∈ q.support) : #α.support ≤ q.totalDegree := by
  calc #α.support = ∑ _ ∈ α.support, 1 := by simp
    _ ≤ ∑ e ∈ α.support, α e :=
        Finset.sum_le_sum fun e he => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)
    _ ≤ q.totalDegree := MvPolynomial.le_totalDegree hα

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
  let := Fintype.ofFinite W
  let A₀ : Finset V := (pos ∪ neg).image Prod.fst
  have hA₀_card : #A₀ ≤ #pos + #neg := Finset.card_image_le.trans (Finset.card_union_le pos neg)
  have hjunta_vars : (juntaPoly (R := R) pos neg).vars ⊆ pos ∪ neg := by
    rw [juntaPoly_def]
    exact (vars_mul _ _).trans (Finset.union_subset_union
      ((vars_prod _).trans (Finset.biUnion_subset.2 fun v hv => by simpa [vars_X] using hv))
      ((vars_prod _).trans (Finset.biUnion_subset.2 fun w hw =>
        (vars_sub_subset _).trans (Finset.union_subset (by simp [vars_one])
          (by simpa [vars_X] using hw)))))
  have heval_junta (A : Finset V) (φ : ↥A → W) :
      0 ≤ eval (fun e => if assignOfMap A φ e then (1 : R) else 0) (juntaPoly pos neg) := by
    rw [juntaPoly_def, map_mul, map_prod, map_prod]
    refine mul_nonneg (Finset.prod_nonneg fun e _ => ?_) (Finset.prod_nonneg fun e _ => ?_)
    · simp only [eval_X]; split_ifs <;> norm_num
    · simp only [map_sub, map_one, eval_X]; split_ifs <;> norm_num
  have hfrom (A : Finset V) (hA : #A ≤ k + 1) (hAsub : A₀ ⊆ A)
      (hfvars : ∀ e ∈ (factor.elim (1 : MvPolynomial (V × W) R) id).vars, e.1 ∈ A)
      (hfac : ∀ φ : ↥A → W,
        0 ≤ eval (fun e => if assignOfMap A φ e then (1 : R) else 0) (factor.elim 1 id)) :
      0 ≤ wlScaledMap (R := R) G H k (juntaPoly pos neg * factor.elim 1 id) := by
    have hp' : ∀ α ∈ (juntaPoly (R := R) pos neg * factor.elim 1 id).support,
        ∀ e ∈ α.support, e.1 ∈ A := by
      intro α hα e he
      have hmem : e ∈ (juntaPoly (R := R) pos neg * factor.elim 1 id).vars := by
        rw [vars_def, Multiset.mem_toFinset, mem_degrees]
        exact ⟨α, mem_support_iff.1 hα, he⟩
      have hev := vars_mul (juntaPoly (R := R) pos neg) (factor.elim 1 id) hmem
      rcases Finset.mem_union.1 hev with hj | hf'
      · exact hAsub (Finset.mem_image_of_mem _ (hjunta_vars hj))
      · exact hfvars e hf'
    rw [wlScaledMap_eq_sum_eval A hA _ hp']
    refine Finset.sum_nonneg fun φ _ => mul_nonneg (Nat.cast_nonneg _) ?_
    rw [map_mul]
    exact mul_nonneg (heval_junta A φ) (hfac φ)
  cases factor with
  | none =>
    simp only [Option.elim_none] at hdeg
    refine hfrom A₀ (hA₀_card.trans (by omega)) Finset.Subset.rfl ?_ (fun _ => by simp)
    intro e he
    simp [vars_one] at he
  | some f =>
    have hbox (e₀ : V × W) (h1deg : f.totalDegree = 1) (hfv : f.vars ⊆ {e₀})
        (hfev : ∀ (A : Finset V) (φ : ↥A → W),
          0 ≤ eval (fun e => if assignOfMap A φ e then (1 : R) else 0) f) :
        0 ≤ wlScaledMap (R := R) G H k (juntaPoly pos neg * f) := by
      simp only [Option.elim_some, h1deg] at hdeg
      refine hfrom (insert e₀.1 A₀) ((Finset.card_insert_le _ _).trans (by omega))
        (Finset.subset_insert _ _) ?_ (hfev _)
      intro e he
      rw [Finset.mem_singleton.1 (hfv he)]
      exact Finset.mem_insert_self e₀.1 A₀
    rcases SOS.Psatz.mem_boxIneqs.1 (hf f rfl) with ⟨e₀, rfl⟩ | ⟨e₀, rfl⟩
    · refine hbox e₀ (totalDegree_X e₀) (by simp [vars_X]) fun _ _ => ?_
      simp only [eval_X]
      split_ifs <;> norm_num
    · refine hbox e₀ (totalDegree_one_sub_X e₀)
        ((vars_sub_subset _).trans (Finset.union_subset (by simp [vars_one]) (by simp [vars_X])))
        fun _ _ => ?_
      simp only [map_sub, map_one, eval_X]
      split_ifs <;> norm_num

open Classical in
private theorem wlScaledMap_mul_X [Fintype V] {R : Type*} [CommRing R] (G : SimpleGraph V)
    (H : SimpleGraph W) (k : ℕ) (α : V × W →₀ ℕ) (c : R) (e : V × W) :
    wlScaledMap (R := R) G H k (monomial α c * X e) =
      c * (wlMomNat G H k (insert e α.support) : R) := by
  rw [X, monomial_mul_monomial, wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial,
    mul_one]
  have hsupp : (α + Finsupp.single e 1).support = insert e α.support := by
    ext x
    simp only [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply, Finset.mem_insert, ne_eq]
    by_cases hxe : x = e
    · subst hxe; simp
    · simp [hxe]
  rw [hsupp]

open Classical in
private theorem coeff_sum_X_single {ι σ R : Type*} [CommRing R] (S : Finset ι) (f : ι → σ)
    (hf : Function.Injective f) (e : σ) :
    (∑ i ∈ S, (X (f i) : MvPolynomial σ R)).coeff (Finsupp.single e 1) =
      if ∃ i ∈ S, f i = e then 1 else 0 := by
  rw [coeff_sum]
  simp only [MvPolynomial.coeff_X]
  have hterm : ∀ i : ι,
      (if Finsupp.single e 1 = Finsupp.single (f i) 1 then (1 : R) else 0) =
        if f i = e then 1 else 0 := fun i => by
    by_cases h : f i = e
    · simp [h]
    · have hne : Finsupp.single (f i) 1 ≠ Finsupp.single e 1 := fun heq => by
        have := congrArg (fun g : σ →₀ ℕ => g (f i)) heq
        simp [h] at this
      simp [h, hne.symm]
  simp_rw [hterm]
  split_ifs with hex
  · obtain ⟨i₀, hi₀, rfl⟩ := hex
    rw [Finset.sum_eq_single i₀ (fun i _ hne => by simp [hf.ne hne]) (fun h => absurd hi₀ h)]
    simp
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hne : f i ≠ e := fun h => hex ⟨i, hi, h⟩
    simp [hne]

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
  by_cases hq0 : q = 0
  · simp [hq0]
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1deg : 1 ≤ ((∑ i : ι, (X (f i) : MvPolynomial (V × W) R)) - 1).totalDegree := by
      have hmem : Finsupp.single (f i₀) 1 ∈
          ((∑ i : ι, (X (f i) : MvPolynomial (V × W) R)) - 1).support := by
        rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_one,
            coeff_sum_X_single _ f hf]
        have hne0 : (0 : V × W →₀ ℕ) ≠ Finsupp.single (f i₀) 1 :=
          (Finsupp.single_ne_zero.2 Nat.one_ne_zero).symm
        simp [hne0.symm]
      simpa using MvPolynomial.le_totalDegree hmem
    have hg0 : ((∑ i : ι, (X (f i) : MvPolynomial (V × W) R)) - 1) ≠ 0 := by
      intro h0'; rw [h0', totalDegree_zero] at h1deg; omega
    have hqdeg : q.totalDegree ≤ k := by
      have hmul := totalDegree_mul_of_isDomain hq0 hg0
      omega
    rw [q.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun α hα => ?_
    have hα_card : #α.support ≤ k := (card_support_le_totalDegree hα).trans hqdeg
    rw [mul_sub, mul_one, Finset.mul_sum, map_sub, map_sum]
    simp_rw [wlScaledMap_mul_X]
    rw [wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial, ← Finset.mul_sum]
    have hmom := congrArg (Nat.cast (R := R)) (hsum_mom α.support hα_card)
    push_cast at hmom
    rw [hmom, sub_self]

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
  · rw [SOS.Psatz.mem_booleanAxioms] at hbool
    obtain ⟨e, rfl⟩ := hbool
    exact PseudoExpectation.multilinearMomentMap_mul_X_sq_sub_X _ q e
  · exact wlScaledMap_mul_sum_X_sub_one_eq_zero (fun w : W => (v, w))
      (fun _ _ h => (Prod.mk.inj h).2) (fun _ hS => sum_wlMomNat_insert_row hS v) q hdeg
  · exact wlScaledMap_mul_sum_X_sub_one_eq_zero (fun v : V => (v, w))
      (fun _ _ h => (Prod.mk.inj h).1) (fun _ hS => sum_wlMomNat_insert_col h0 hS w) q hdeg
  · rw [q.as_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [← mul_assoc, X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one,
      wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial]
    have hnotpi : ¬ IsPartialIso G H (α + Finsupp.single e₁ 1 + Finsupp.single e₂ 1).support := by
      intro hpi
      have he1 : e₁ ∈ (α + Finsupp.single e₁ 1 + Finsupp.single e₂ 1).support := by
        rw [Finsupp.mem_support_iff]; simp
      have he2 : e₂ ∈ (α + Finsupp.single e₁ 1 + Finsupp.single e₂ 1).support := by
        rw [Finsupp.mem_support_iff]; simp
      exact hpi e₁ he1 e₂ he2 hinc
    rw [wlMomNat_eq_zero_of_not_isPartialIso hnotpi, Nat.cast_zero, mul_zero]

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
  · by_cases hq0 : q = 0
    · simp [hq0]
    · by_cases hne : (∃ v', G.Adj v v') ∨ (∃ w', H.Adj w w')
      · have h1deg : 1 ≤ (isoAdjPoly (R := R) G H v w).totalDegree := by
          rcases hne with ⟨v₀, hv₀⟩ | ⟨w₀, hw₀⟩
          · have hmem : Finsupp.single (v₀, w) 1 ∈ (isoAdjPoly (R := R) G H v w).support := by
              rw [mem_support_iff, isoAdjPoly, AddMonoidAlgebra.coeff_sub_apply,
                coeff_sum_X_single _ (fun v' => (v', w)) (fun _ _ h => (Prod.mk.inj h).1),
                coeff_sum_X_single _ (fun w' => (v, w')) (fun _ _ h => (Prod.mk.inj h).2)]
              simp [hv₀, G.ne_of_adj hv₀]
            simpa using MvPolynomial.le_totalDegree hmem
          · have hmem : Finsupp.single (v, w₀) 1 ∈ (isoAdjPoly (R := R) G H v w).support := by
              rw [mem_support_iff, isoAdjPoly, AddMonoidAlgebra.coeff_sub_apply,
                coeff_sum_X_single _ (fun v' => (v', w)) (fun _ _ h => (Prod.mk.inj h).1),
                coeff_sum_X_single _ (fun w' => (v, w')) (fun _ _ h => (Prod.mk.inj h).2)]
              simp [hw₀, H.ne_of_adj hw₀]
            simpa using MvPolynomial.le_totalDegree hmem
        have hg0 : (isoAdjPoly (R := R) G H v w) ≠ 0 := by
          intro h0'; rw [h0', totalDegree_zero] at h1deg; omega
        have hqdeg : q.totalDegree + 1 ≤ k := by
          have hmul := totalDegree_mul_of_isDomain hq0 hg0
          omega
        rw [q.as_sum, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun α hα => ?_
        have hα_card : #α.support + 1 ≤ k :=
          (Nat.add_le_add_right (card_support_le_totalDegree hα) 1).trans hqdeg
        rw [isoAdjPoly, mul_sub, Finset.mul_sum, Finset.mul_sum, map_sub, map_sum, map_sum]
        simp_rw [wlScaledMap_mul_X, ← Finset.mul_sum]
        have hadj := congrArg (Nat.cast (R := R))
          (sum_wlMomNat_adj_eq (G := G) (H := H) (k := k) h0 hα_card v w)
        push_cast at hadj
        rw [hadj, sub_self]
      · push Not at hne
        have hg0 : (isoAdjPoly (R := R) G H v w) = 0 := by
          simp only [isoAdjPoly]
          have h1 : Finset.univ.filter (G.Adj v) = ∅ := by
            ext v'; simp [hne.1 v']
          have h2 : Finset.univ.filter (H.Adj w) = ∅ := by
            ext w'; simp [hne.2 w']
          simp [h1, h2]
        rw [hg0, mul_zero, map_zero]

end Moments

/-! ### 4. Sherali–Adams `PseudoExpectation` from `k`-WL equivalence -/

section PseudoExpectations

variable {V W R : Type*} [Fintype V] [Fintype W]

private theorem card_eq_of_wlHistogram_one_eq {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h1 : G.wlHistogram k 1 = H.wlHistogram k 1) : Fintype.card V = Fintype.card W := by
  cases k with
  | zero =>
    have hmem : G.wlColoring (k := 0) 1 Fin.elim0 ∈ H.wlHistogram 0 1 :=
      h1 ▸ SimpleGraph.mem_wlHistogram.2 ⟨Fin.elim0, rfl⟩
    obtain ⟨w, hw⟩ := SimpleGraph.mem_wlHistogram.1 hmem
    have hcard := congrArg (fun c => Multiset.card c.2) hw
    simpa only [SimpleGraph.wlColoring_succ, SimpleGraph.card_wlRefine_snd] using hcard.symm
  | succ k =>
    have hcard := congrArg Multiset.card h1
    simp only [SimpleGraph.card_wlHistogram] at hcard
    exact (Nat.pow_left_injective (Nat.succ_ne_zero k)) hcard

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private noncomputable def wlPseudoExpectationOfMap [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k d : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) (hd : d ≤ k + 1)
    {eqs : Set (MvPolynomial (V × W) R)}
    (hzero : ∀ g ∈ eqs, ∀ q : MvPolynomial (V × W) R, (q * g).totalDegree ≤ d →
      wlScaledMap (R := R) G H k (q * g) = 0) :
    PseudoExpectation (SOS.Psatz.boxIneqs (V × W) R) eqs d where
  toLinearMap := ((wlDenom V k : R)⁻¹) • wlScaledMap (R := R) G H k
  map_one := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have h1 : wlScaledMap (R := R) G H k 1 = (wlDenom V k : R) := by
      rw [← C_1, ← monomial_zero', wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial,
        Finsupp.support_zero, wlMomNat_empty h0, one_mul]
    rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (wlDenom_pos V k).ne')]
  map_term_nonneg pos neg _ factor hf hdeg := by
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (wlScaledMap_term_nonneg pos neg factor hf (hdeg.trans hd))
  map_mul_eq_zero g hg q hdeg := by
    simp only [LinearMap.smul_apply, smul_eq_mul, hzero g hg q hdeg, mul_zero]

private noncomputable def wlPseudoExpectationOfTupleWin [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    PseudoExpectation (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) k :=
  wlPseudoExpectationOfMap h0 (Nat.le_succ k) fun _ hg q hd =>
    wlScaledMap_mul_isoEqs_eq_zero h0 hg q hd

private noncomputable def wlQuadPseudoExpectationOfTupleWin [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h0 : TupleWin G H k Fin.elim0 Fin.elim0) :
    PseudoExpectation (SOS.Psatz.boxIneqs (V × W) R) (isoQuadEqs (R := R) G H) (k + 1) :=
  wlPseudoExpectationOfMap h0 le_rfl fun _ hg q hd =>
    wlScaledMap_mul_isoQuadEqs_eq_zero h0 hg q hd

open Classical in
/-- **Degree-`k` Sherali–Adams `PseudoExpectation` for
`(SOS.Psatz.boxIneqs (V × W) R, isoEqs G H)`** over any strictly ordered field `R` (after
[AtseriasManeva2013] and [GroheOtto2015]; maps `k`-WL / `C^{k+1}` equivalence to static SA total
degree `k` on augmented `isoEqs`), constructed from `k`-WL histogram equivalence in every round. -/
noncomputable def wlPseudoExpectation
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    PseudoExpectation (SOS.Psatz.boxIneqs (V × W) R) (isoEqs (R := R) G H) k :=
  if hV : Nonempty V then
    have hcard : Fintype.card V = Fintype.card W := card_eq_of_wlHistogram_one_eq (h 1)
    haveI : Nonempty W := Fintype.card_pos_iff.1 (hcard ▸ Fintype.card_pos)
    wlPseudoExpectationOfTupleWin (tupleWin_zero_of_wlHistogram_eq h)
  else
    haveI : IsEmpty V := not_nonempty_iff.1 hV
    have hcard : Fintype.card V = Fintype.card W := card_eq_of_wlHistogram_one_eq (h 1)
    haveI : IsEmpty W := Fintype.card_eq_zero_iff.1 (hcard.symm.trans Fintype.card_eq_zero)
    Iso.isoPseudoExpectation
      { toEquiv := Equiv.equivOfIsEmpty V W
        map_rel_iff' := fun {a} => isEmptyElim a } k

open Classical in
/-- **Degree-`(k + 1)` Sherali–Adams `PseudoExpectation` for
`(SOS.Psatz.boxIneqs (V × W) R, isoQuadEqs G H)`** over any strictly ordered field `R` (the
quadratic system without the degree-`1` adjacency commutation equations), constructed from `k`-WL
histogram equivalence in every round. -/
noncomputable def wlQuadPseudoExpectation
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    PseudoExpectation (SOS.Psatz.boxIneqs (V × W) R) (isoQuadEqs (R := R) G H) (k + 1) :=
  if hV : Nonempty V then
    have hcard : Fintype.card V = Fintype.card W := card_eq_of_wlHistogram_one_eq (h 1)
    haveI : Nonempty W := Fintype.card_pos_iff.1 (hcard ▸ Fintype.card_pos)
    wlQuadPseudoExpectationOfTupleWin (tupleWin_zero_of_wlHistogram_eq h)
  else
    haveI : IsEmpty V := not_nonempty_iff.1 hV
    have hcard : Fintype.card V = Fintype.card W := card_eq_of_wlHistogram_one_eq (h 1)
    haveI : IsEmpty W := Fintype.card_eq_zero_iff.1 (hcard.symm.trans Fintype.card_eq_zero)
    let e : G ≃g H :=
      { toEquiv := Equiv.equivOfIsEmpty V W
        map_rel_iff' := fun {a} => isEmptyElim a }
    PseudoExpectation.ofEval (isoEval e)
      (fun _ hf => eval_isoEval_mem_boxIneqs e hf)
      (fun g hg q _ => by
        rw [map_mul, eval_isoEval_mem_isoEqs e (isoQuadEqs_subset_isoEqs G H hg), mul_zero])
      (fun p => ⟨by simpa using eval_isoEval_mem_boxIneqs (R := R) e (SOS.Psatz.X_mem_boxIneqs p),
        by simpa using eval_isoEval_mem_boxIneqs (R := R) e (SOS.Psatz.one_sub_X_mem_boxIneqs p)⟩)

/-- The degree-`(k + 1)` quadratic and degree-`k` augmented WL pseudo-expectations agree as
linear functionals on every polynomial. -/
theorem wlQuadPseudoExpectation_toLinearMap_eq
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : ∀ n, G.wlHistogram k n = H.wlHistogram k n) :
    (wlQuadPseudoExpectation (R := R) h).toLinearMap =
      (wlPseudoExpectation (R := R) h).toLinearMap := by
  classical
  unfold wlQuadPseudoExpectation wlPseudoExpectation
  split_ifs with hV
  · rfl
  · rw [PseudoExpectation.ofEval_toLinearMap, SheraliAdams.Iso.isoPseudoExpectation_toLinearMap]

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
  rw [refutableInDegree_iff]
  rintro ⟨r⟩
  let φ := wlScaledMap (R := R) G H k
  have h := congrArg φ r.eq
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map, map_neg] at h
  have h1 : φ 1 = (wlDenom V k : R) := by
    change wlScaledMap (R := R) G H k 1 = _
    rw [← C_1, ← monomial_zero', wlScaledMap, PseudoExpectation.multilinearMomentMap_monomial,
      Finsupp.support_zero, wlMomNat_empty h0, one_mul]
  rw [h1] at h
  dsimp only [Function.comp_def] at h
  have heq0 : (r.eqTerms.map fun p => φ (p.1 * p.2)).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun p hp =>
      hzero p.2 (r.eqTerm_mem p hp) p.1 (r.totalDegree_eqTerm_le p hp))
  rw [heq0, zero_add] at h
  have h2 : 0 ≤ (r.terms.map fun t => φ t.toPoly).sum :=
    List.sum_nonneg (List.forall_mem_map.2 fun t ht => by
      rw [Term.toPoly_def, mul_assoc, C_mul', map_smul, smul_eq_mul]
      exact mul_nonneg (r.weight_nonneg t ht)
        (wlScaledMap_term_nonneg t.pos t.neg t.factor (r.factor_mem t ht)
          (by rw [← Term.degree_def]; exact (r.degree_le t ht).trans hd)))
  have hpos : (0 : R) < (wlDenom V k : R) := Nat.cast_pos.2 (wlDenom_pos V k)
  linarith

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
    let e : G ≃g H :=
      { toEquiv := Equiv.equivOfIsEmpty V W
        map_rel_iff' := fun {a} => isEmptyElim a }
    exact fun hr => (Iso.isoPseudoExpectation (R := R) e d).not_refutableInDegree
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
  obtain ⟨c, hc, h⟩ := exists_nonisomorphic_linear_width
  refine ⟨c, hc, fun n => ?_⟩
  obtain ⟨N, G, H, hN, hne, _, hwl, _⟩ := h n
  exact ⟨N, G, H, hN, hne, hwl, fun R _ _ _ => not_refutableInDegree_iso_of_wlHistogram_eq hwl⟩

end CFICorollaries

end Cslib.Logic.PL.SheraliAdams
