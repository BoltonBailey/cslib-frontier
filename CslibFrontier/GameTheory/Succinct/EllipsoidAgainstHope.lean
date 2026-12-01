/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Ellipsoid.Basic
public import CslibFrontier.GameTheory.Strategic.Correlated
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ellipsoid Against Hope for correlated equilibria in succinct games

This module formalizes the linear-programming characterization of multiplayer correlated equilibria
and the **Ellipsoid Against Hope** algorithm of Papadimitriou (2005) and Papadimitriou and
Roughgarden (2008) ([Papadimitriou2007], Section 2.7.2, Theorem 2.6, pp. 48–49), together with
conditional-expectation derandomization (Jiang and Leyton-Brown, 2015) yielding exact small-support
correlated equilibria for integer-cost games.

## Mathematical structure

For a finite strategic cost game `G : CostGame ι S`, the deviation index set is
`Deviation ι S := Σ i : ι, S i × S i` of cardinality `m = ∑ i, |S i|²` (polynomial in the number of
players and strategies, whereas the profile space `∀ i, S i` has exponential size `∏ i, |S i|`).
The incentive matrix `ceMatrix G : Matrix (Deviation ι S) (∀ i, S i) ℝ` characterizes correlated
equilibria by the linear system `ceMatrix G *ᵥ x ≤ 0`, `x ≥ 0`, `∑ s, x s = 1`
(`isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero`).

1. **Primal–dual LP characterization and polynomial-support existence**:
   * By Farkas' lemma, `G` admits a correlated equilibrium iff the dual system
     `y ≥ 0`, `∀ s, 1 ≤ (y ᵥ* ceMatrix G) s` is infeasible
     (`exists_isCorrelatedEquilibrium_iff_not_exists_dual`).
   * Passing to a basic nonnegative solution
     (`Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero`) preserves support inclusion and
     reduces any correlated equilibrium to one supported on at most
     `Fintype.card (Deviation ι S) + 1` pure profiles
     (`exists_isCorrelatedEquilibrium_support_subset_and_card_le`).
2. **Stationary product oracle** (Papadimitriou, 2005; Hart and Schmeidler, 1989):
   * Given any nonnegative dual vector `y : Deviation ι S → ℝ`, `dualTransitionMatrix y i` is a
     row-stochastic transition matrix on `S i` whose stationary distribution `stationaryProfile y i`
     satisfies flow balance (`stationaryProfile_flow_balance`).
   * Evaluating the expected-deviation vector `productDeviationVec G p` requires only the
     expected-cost oracle `G.deviationCost`, and satisfies the exact orthogonality identity
     `productDeviationVec G (stationaryProfile y) ⬝ᵥ y = 0`
     (`dotProduct_productDeviationVec_stationaryProfile`).
   * Consequently the correlated-equilibrium dual LP is unconditionally infeasible
     (`not_exists_dual_ceMatrix`), explaining why the ellipsoid method runs "against hope".
3. **Conditional-expectation derandomization**:
   * Iterating over players one by one and choosing a pure strategy minimizing
     `productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y` produces a single pure profile
     `derandomizeProfile G y p` using only `∑ i, |S i|` evaluations of `productDeviationVec`,
     satisfying `(y ᵥ* ceMatrix G) (derandomizeProfile G y p) ≤ productDeviationVec G p ⬝ᵥ y`
     (`derandomizeProfile_le`).
4. **Exact-arithmetic Ellipsoid Against Hope**:
   * **Approximate `ε`-CE for arbitrary real costs** (`ellipsoidAgainstHope_approx`): running
     `Cslib.Algorithms.Ellipsoid.run` with `productCutOracle G` from the unit ball for
     `N > 2 m (m + 1) ln (max (6 m) (3 m (2 B + 1) / ε))` steps yields a convex combination of at
     most `N` visited product distributions `stationaryProfile c_t` that is a
     `(fun i => 4 * Fintype.card (S i) * ε)`-correlated equilibrium.
   * **Exact (`ε = 0`) CE for integer-cost games** (`ellipsoidAgainstHope_exact`): running
     `Cslib.Algorithms.Ellipsoid.run` with `derandomizedCutOracle G` from the Cramer ball of radius
     `R = 2 m · m! · H^m + 1` (`H = max 1 (2 B)`) for `N > 2 m (m + 1) ln (R / r)` steps
     (`O(m³ log(m (B + 1)))` iterations, each making polynomial calls to `G.deviationCost`) yields
     an exact correlated equilibrium supported on at most `min N (m + 1)` visited pure profiles
     `derandomizeProfile G c_t (stationaryProfile c_t)`.

## Scope note

Like `Cslib.Algorithms.Ellipsoid`, the ellipsoid updates use exact real arithmetic over `ℝ`, so the
theorems here establish the polynomial iteration count, polynomial expected-utility-oracle query
structure, and exact/approximate correlated-equilibrium extraction from the visited cuts. A
finite-precision multi-tape Turing-machine implementation of Khachiyan's ellipsoid method and
rational linear programming solver remains separate (tracked in #7789).

## Main definitions

* `Cslib.GameTheory.Succinct.Deviation`: player-indexed pairs `(a, b)` of recommended and deviating
  strategies.
* `Cslib.GameTheory.Succinct.ceMatrix`: the correlated-equilibrium incentive matrix of a `CostGame`.
* `Cslib.GameTheory.Succinct.dualTransitionMatrix`, `Cslib.GameTheory.Succinct.stationaryProfile`:
  per-player Markov chains and stationary mixed strategies induced by a nonnegative dual vector `y`.
* `Cslib.GameTheory.Succinct.productDeviationVec`: expected-deviation vector computed from the
  expected-cost oracle `CostGame.deviationCost`.
* `Cslib.GameTheory.Succinct.derandomizeProfile`: conditional-expectation pure-profile
  derandomization via `productDeviationVec`.
* `Cslib.GameTheory.Succinct.productCutOracle`, `Cslib.GameTheory.Succinct.derandomizedCutOracle`:
  central-cut oracles for the exact-arithmetic ellipsoid method.

## Main results

* `Cslib.GameTheory.Succinct.isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero`,
  `Cslib.GameTheory.Succinct.exists_isCorrelatedEquilibrium_iff_not_exists_dual`: matrix and
  Farkas-dual characterization of correlated equilibria.
* `Cslib.GameTheory.Succinct.exists_isCorrelatedEquilibrium_support_subset_and_card_le`: every
  correlated equilibrium can be sparsified within its support to at most `|Deviation| + 1` profiles.
* `Cslib.GameTheory.Succinct.dotProduct_productDeviationVec_stationaryProfile`,
  `Cslib.GameTheory.Succinct.not_exists_dual_ceMatrix`: exact orthogonality of the stationary
  product cut against any nonnegative dual vector `y`, and unconditional infeasibility of the dual
  correlated-equilibrium LP.
* `Cslib.GameTheory.Succinct.derandomizeProfile_le`: conditional-expectation derandomization bound.
* `Cslib.GameTheory.Succinct.ellipsoidAgainstHope_approx`: `O(m² log(m B / ε))`-step
  exact-arithmetic Ellipsoid Against Hope extracting an `ε`-correlated equilibrium supported on at
  most `N` visited product distributions.
* `Cslib.GameTheory.Succinct.ellipsoidAgainstHope_exact`: `O(m³ log(m (B + 1)))`-step
  derandomized Ellipsoid Against Hope extracting an exact correlated equilibrium supported on at
  most `min N (m + 1)` visited pure profiles (iteration/oracle step of [Papadimitriou2007],
  Theorem 2.6, pp. 48–49; finite-precision machine complexity remains open under #7789).

## References

* [C. H. Papadimitriou, *The Complexity of Finding Nash Equilibria*][Papadimitriou2007],
  Section 2.7, Theorem 2.6, pp. 46–49
* [M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*][GrotschelLovaszSchrijver1988], Section 3.1
-/

public section

namespace Cslib.GameTheory.Succinct

open Finset Function Matrix MeasureTheory
open scoped Nat

/-! ### 1. Deviation matrix, Farkas duality, and basic small-support correlated equilibria -/

section MatrixCharacterization

variable {ι : Type*} {S : ι → Type*}

/-- Deviation index `(i, (a, b))`: player `i` recommended strategy `a` considering deviation `b`. -/
abbrev Deviation (ι : Type*) (S : ι → Type*) : Type _ :=
  Σ i : ι, S i × S i

theorem card_deviation [Fintype ι] [∀ i, Fintype (S i)] :
    Fintype.card (Deviation ι S) = ∑ i : ι, (Fintype.card (S i)) ^ 2 := by
  rw [Fintype.card_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.card_prod, sq]

/-- The **correlated-equilibrium incentive matrix** of a cost game `G`: row `⟨i, (a, b)⟩` and column
`s` record player `i`'s regret `cost i s - cost i (update s i b)` on the event `s i = a`. -/
def ceMatrix [DecidableEq ι] [∀ i, DecidableEq (S i)] (G : CostGame ι S) :
    Matrix (Deviation ι S) (∀ i, S i) ℝ :=
  Matrix.of fun ⟨i, a, b⟩ s =>
    if s i = a then G.cost i s - G.cost i (update s i b) else 0

@[simp]
theorem ceMatrix_apply [DecidableEq ι] [∀ i, DecidableEq (S i)] (G : CostGame ι S)
    (i : ι) (a b : S i) (s : ∀ i, S i) :
    ceMatrix G ⟨i, (a, b)⟩ s =
      if s i = a then G.cost i s - G.cost i (update s i b) else 0 := by
  rw [ceMatrix]
  rfl

/-- Construct a `Convexity.StdSimplex` from a probability weight function on a finite type. -/
private noncomputable def stdSimplexOfFun {X : Type*} [Fintype X] (x : X → ℝ)
    (hnn : 0 ≤ x) (hsum : ∑ s, x s = 1) : Convexity.StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm x
  nonneg s := by simpa using hnn s
  total := by simpa [Finsupp.sum_fintype] using hsum

@[simp]
private theorem stdSimplexOfFun_weights {X : Type*} [Fintype X] (x : X → ℝ)
    (hnn : 0 ≤ x) (hsum : ∑ s, x s = 1) (s : X) :
    (stdSimplexOfFun x hnn hsum).weights s = x s := by
  simp [stdSimplexOfFun]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- **Matrix form of correlated equilibrium** ([Papadimitriou2007], Section 2.7, eq. (CE), p. 46):
a distribution `σ` is a correlated equilibrium of `G` iff `ceMatrix G *ᵥ σ.weights ≤ 0`. -/
theorem isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero (G : CostGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) :
    G.IsCorrelatedEquilibrium σ ↔ ceMatrix G *ᵥ (fun s => σ.weights s) ≤ 0 := by
  rw [CostGame.isCorrelatedEquilibrium_iff]
  constructor
  · intro h ⟨i, a, b⟩
    have hi := h i a b
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
      Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at hi
    change ∑ s, ceMatrix G ⟨i, (a, b)⟩ s * σ.weights s ≤ 0
    have hrewrite : ∑ s, ceMatrix G ⟨i, (a, b)⟩ s * σ.weights s =
        (∑ s, σ.weights s * if s i = a then G.cost i s else 0) -
          ∑ s, σ.weights s * if s i = a then G.cost i (update s i b) else 0 := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [ceMatrix_apply]
      split_ifs <;> ring
    linarith
  · intro h i a b
    have hi : (ceMatrix G *ᵥ fun s => σ.weights s) ⟨i, (a, b)⟩ ≤ 0 := h ⟨i, (a, b)⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
      Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    have hrewrite : (ceMatrix G *ᵥ fun s => σ.weights s) ⟨i, (a, b)⟩ =
        (∑ s, σ.weights s * if s i = a then G.cost i s else 0) -
          ∑ s, σ.weights s * if s i = a then G.cost i (update s i b) else 0 := by
      simp only [mulVec, dotProduct, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ => ?_
      simp only [ceMatrix_apply]
      split_ifs <;> ring
    linarith

/-- Helper: primal feasibility of `A *ᵥ x ≤ 0`, `x ≥ 0`, `∑ j, x j = 1` is equivalent to dual
infeasibility of `y ≥ 0`, `∀ j, 1 ≤ (y ᵥ* A) j`. -/
private theorem exists_prob_mulVec_le_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    (∃ x : n → ℝ, 0 ≤ x ∧ ∑ j, x j = 1 ∧ A *ᵥ x ≤ 0) ↔
      ¬ ∃ y : m → ℝ, 0 ≤ y ∧ ∀ j, 1 ≤ (y ᵥ* A) j := by
  classical
  let M : Matrix (m ⊕ Unit) (n ⊕ m) ℝ :=
    Matrix.fromBlocks A (1 : Matrix m m ℝ) (Matrix.of fun _ _ => (1 : ℝ)) 0
  let b : m ⊕ Unit → ℝ := Sum.elim 0 (fun _ => 1)
  have hMz_inl (z : n ⊕ m → ℝ) (i : m) :
      (M *ᵥ z) (Sum.inl i) = (A *ᵥ fun j => z (Sum.inl j)) i + z (Sum.inr i) := by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hMz_inr (z : n ⊕ m → ℝ) :
      (M *ᵥ z) (Sum.inr ()) = ∑ j : n, z (Sum.inl j) := by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type]
  have hwM_inl (w : m ⊕ Unit → ℝ) (j : n) :
      (w ᵥ* M) (Sum.inl j) = ((fun i => w (Sum.inl i)) ᵥ* A) j + w (Sum.inr ()) := by
    simp [M, vecMul, dotProduct, Fintype.sum_sum_type]
  have hwM_inr (w : m ⊕ Unit → ℝ) (i : m) :
      (w ᵥ* M) (Sum.inr i) = w (Sum.inl i) := by
    simp [M, vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hprimal : (∃ x : n → ℝ, 0 ≤ x ∧ ∑ j, x j = 1 ∧ A *ᵥ x ≤ 0) ↔
      ∃ z : n ⊕ m → ℝ, 0 ≤ z ∧ M *ᵥ z = b := by
    constructor
    · rintro ⟨x, hx0, hx1, hAx⟩
      refine ⟨Sum.elim x (-(A *ᵥ x)), fun k => ?_, ?_⟩
      · rcases k with j | i
        · exact hx0 j
        · exact neg_nonneg.2 (hAx i)
      · ext (i | ⟨⟩)
        · rw [hMz_inl]
          simp [b]
        · rw [hMz_inr]
          simpa [b] using hx1
    · rintro ⟨z, hz0, hMz⟩
      refine ⟨fun j => z (Sum.inl j), fun j => hz0 (Sum.inl j), ?_, fun i => ?_⟩
      · have h1 := congrFun hMz (Sum.inr ())
        rw [hMz_inr] at h1
        simpa [b] using h1
      · have h0 := congrFun hMz (Sum.inl i)
        rw [hMz_inl] at h0
        have hslack : 0 ≤ z (Sum.inr i) := hz0 (Sum.inr i)
        simp only [b, Sum.elim_inl, Pi.zero_apply] at h0
        change (A *ᵥ fun j => z (Sum.inl j)) i ≤ 0
        linarith
  rw [hprimal, Matrix.exists_nonneg_mulVec_eq_iff]
  constructor
  · rintro h ⟨y, hy0, hyA⟩
    have hdual : 0 ≤ Sum.elim y (fun _ => (-1 : ℝ)) ᵥ* M := by
      rintro (j | i)
      · change 0 ≤ (Sum.elim y (fun _ => (-1 : ℝ)) ᵥ* M) (Sum.inl j)
        rw [hwM_inl]
        simp only [Sum.elim_inl, Sum.elim_inr]
        linarith [hyA j]
      · change 0 ≤ (Sum.elim y (fun _ => (-1 : ℝ)) ᵥ* M) (Sum.inr i)
        rw [hwM_inr]
        exact hy0 i
    have hdot := h (Sum.elim y (fun _ => (-1 : ℝ))) hdual
    have hval : Sum.elim y (fun _ => (-1 : ℝ)) ⬝ᵥ b = -1 := by
      simp [b, dotProduct, Fintype.sum_sum_type]
    linarith
  · intro h w hw
    have hw_y : 0 ≤ fun i => w (Sum.inl i) := fun i => by
      have hi : 0 ≤ (w ᵥ* M) (Sum.inr i) := hw (Sum.inr i)
      rwa [hwM_inr] at hi
    have hw_s : ∀ j, 0 ≤ ((fun i => w (Sum.inl i)) ᵥ* A) j + w (Sum.inr ()) := fun j => by
      have hj : 0 ≤ (w ᵥ* M) (Sum.inl j) := hw (Sum.inl j)
      rwa [hwM_inl] at hj
    have hdot : w ⬝ᵥ b = w (Sum.inr ()) := by
      simp [b, dotProduct, Fintype.sum_sum_type]
    rw [hdot]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < -w (Sum.inr ()) := neg_pos.2 hlt
    refine h ⟨(-w (Sum.inr ()))⁻¹ • fun i => w (Sum.inl i),
      smul_nonneg (inv_nonneg.2 hpos.le) hw_y, fun j => ?_⟩
    rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, le_div_iff₀' hpos, mul_one]
    linarith [hw_s j]

/-- **Farkas duality for correlated equilibria** ([Papadimitriou2007], Section 2.7.2): a finite game
`G` has a correlated equilibrium iff there is no nonnegative dual vector `y : Deviation ι S → ℝ`
satisfying `1 ≤ (y ᵥ* ceMatrix G) s` for every pure strategy profile `s`. -/
theorem exists_isCorrelatedEquilibrium_iff_not_exists_dual (G : CostGame ι S) :
    (∃ σ : Convexity.StdSimplex ℝ (∀ i, S i), G.IsCorrelatedEquilibrium σ) ↔
      ¬ ∃ y : Deviation ι S → ℝ, 0 ≤ y ∧ ∀ s : ∀ i, S i, 1 ≤ (y ᵥ* ceMatrix G) s := by
  rw [← exists_prob_mulVec_le_zero_iff (ceMatrix G)]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨fun s => σ.weights s, fun s => σ.weights_nonneg s, σ.total_of_fintype,
      (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero G σ).1 hσ⟩
  · rintro ⟨x, hx0, hx1, hAx⟩
    refine ⟨stdSimplexOfFun x hx0 hx1,
      (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero G _).2 ?_⟩
    simpa [stdSimplexOfFun_weights] using hAx

omit [∀ i, DecidableEq (S i)] in
/-- **Basic-solution support sparsification for correlated equilibria**: any correlated equilibrium
`σ₀` of a finite game `G` can be replaced by a correlated equilibrium `σ` supported inside
`σ₀.weights.support` whose support has cardinality at most `Fintype.card (Deviation ι S) + 1`. -/
theorem exists_isCorrelatedEquilibrium_support_subset_and_card_le (G : CostGame ι S)
    {σ₀ : Convexity.StdSimplex ℝ (∀ i, S i)} (hσ₀ : G.IsCorrelatedEquilibrium σ₀) :
    ∃ σ : Convexity.StdSimplex ℝ (∀ i, S i),
      G.IsCorrelatedEquilibrium σ ∧
      σ.weights.support ⊆ σ₀.weights.support ∧
      σ.weights.support.card ≤ Fintype.card (Deviation ι S) + 1 := by
  classical
  let M : Matrix (Deviation ι S ⊕ Unit) ((∀ i, S i) ⊕ Deviation ι S) ℝ :=
    Matrix.fromBlocks (ceMatrix G) (1 : Matrix (Deviation ι S) (Deviation ι S) ℝ)
      (Matrix.of fun _ _ => (1 : ℝ)) 0
  let b : Deviation ι S ⊕ Unit → ℝ := Sum.elim 0 (fun _ => 1)
  have hMz_inl (z : (∀ i, S i) ⊕ Deviation ι S → ℝ) (d : Deviation ι S) :
      (M *ᵥ z) (Sum.inl d) = (ceMatrix G *ᵥ fun s => z (Sum.inl s)) d + z (Sum.inr d) := by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  have hMz_inr (z : (∀ i, S i) ⊕ Deviation ι S → ℝ) :
      (M *ᵥ z) (Sum.inr ()) = ∑ s : (∀ i, S i), z (Sum.inl s) := by
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type]
  have hAx₀ := (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero G σ₀).1 hσ₀
  let z₀ : (∀ i, S i) ⊕ Deviation ι S → ℝ :=
    Sum.elim (fun s => σ₀.weights s) (-(ceMatrix G *ᵥ fun s => σ₀.weights s))
  have hz₀_nn : 0 ≤ z₀ := fun k => by
    rcases k with s | d
    · exact σ₀.weights_nonneg s
    · exact neg_nonneg.2 (hAx₀ d)
  have hMz₀ : M *ᵥ z₀ = b := by
    ext (d | ⟨⟩)
    · rw [hMz_inl]
      simp [z₀, b]
    · rw [hMz_inr]
      simp [z₀, b]
  obtain ⟨z, hz_nn, hMz, hz_supp, hz_basic⟩ :=
    Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero hz₀_nn hMz₀
  have hx_nn : 0 ≤ fun s => z (Sum.inl s) := fun s => hz_nn (Sum.inl s)
  have hx_sum : ∑ s, z (Sum.inl s) = 1 := by
    have h1 := congrFun hMz (Sum.inr ())
    rw [hMz_inr] at h1
    simpa [b] using h1
  have hAx : ceMatrix G *ᵥ (fun s => z (Sum.inl s)) ≤ 0 := fun d => by
    have h0 := congrFun hMz (Sum.inl d)
    rw [hMz_inl] at h0
    have hslack : 0 ≤ z (Sum.inr d) := hz_nn (Sum.inr d)
    simp only [b, Sum.elim_inl, Pi.zero_apply] at h0
    change (ceMatrix G *ᵥ fun s => z (Sum.inl s)) d ≤ 0
    linarith
  let σ : Convexity.StdSimplex ℝ (∀ i, S i) :=
    stdSimplexOfFun (fun s => z (Sum.inl s)) hx_nn hx_sum
  have hσ_ce : G.IsCorrelatedEquilibrium σ :=
    (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero G σ).2 (by simpa [σ] using hAx)
  have hsupp_sub : σ.weights.support ⊆ σ₀.weights.support := fun s hs => by
    rw [Finsupp.mem_support_iff] at hs ⊢
    intro h0
    exact hs (by simpa [σ] using hz_supp (Sum.inl s) (by simpa [z₀] using h0))
  -- Linear independence of the columns on `σ.weights.support` bounds its size by `|Deviation| + 1`.
  let embed : (σ.weights.support → ℝ) → (∀ i, S i) ⊕ Deviation ι S → ℝ :=
    fun u => Sum.elim (fun s => if hs : s ∈ σ.weights.support then u ⟨s, hs⟩ else 0) 0
  let L : (σ.weights.support → ℝ) →ₗ[ℝ] (Deviation ι S ⊕ Unit → ℝ) :=
    { toFun := fun u => M *ᵥ embed u
      map_add' := fun u v => by
        rw [← mulVec_add]
        congr 1
        ext (s | d)
        · by_cases hs : s ∈ σ.weights.support
          · simp only [embed, Sum.elim_inl, Pi.add_apply, hs, ↓reduceDIte]
          · simp only [embed, Sum.elim_inl, Pi.add_apply, hs, ↓reduceDIte, add_zero]
        · simp [embed]
      map_smul' := fun c u => by
        rw [RingHom.id_apply, ← mulVec_smul]
        congr 1
        ext (s | d)
        · by_cases hs : s ∈ σ.weights.support
          · simp only [embed, Sum.elim_inl, Pi.smul_apply, hs, ↓reduceDIte]
          · simp only [embed, Sum.elim_inl, Pi.smul_apply, hs, ↓reduceDIte, smul_zero]
        · simp [embed] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hw_supp : ∀ k, z k = 0 → embed u k = 0 := by
      rintro (s | d) hk
      · have hs : s ∉ σ.weights.support := by
          rw [Finsupp.mem_support_iff, not_not]
          simpa [σ] using hk
        simp only [embed, Sum.elim_inl, hs, ↓reduceDIte]
      · rfl
    have hw0 := hz_basic (embed u) hw_supp hu
    ext ⟨s, hs⟩
    have h1 := congrFun hw0 (Sum.inl s)
    simp only [embed, Sum.elim_inl, hs, ↓reduceDIte, Pi.zero_apply] at h1
    exact h1
  have hcard : σ.weights.support.card ≤ Fintype.card (Deviation ι S) + 1 := by
    have hfr := LinearMap.finrank_le_finrank_of_injective hL_inj
    simpa only [Module.finrank_pi, Fintype.card_coe, Fintype.card_sum, Fintype.card_unit] using hfr
  exact ⟨σ, hσ_ce, hsupp_sub, hcard⟩

end MatrixCharacterization

/-! ### 2. Papadimitriou's stationary product oracle -/

section StationaryOracle

variable {ι : Type*} {S : ι → Type*} [∀ i, Fintype (S i)]

/-- Normalization denominator `1 + ∑ a b, y ⟨i, (a, b)⟩` used to turn player `i`'s slice of a
nonnegative dual vector `y` into a row-stochastic matrix. -/
private def dualScale (y : Deviation ι S → ℝ) (i : ι) : ℝ :=
  1 + ∑ a : S i, ∑ b : S i, y ⟨i, (a, b)⟩

private theorem one_le_dualScale {y : Deviation ι S → ℝ} (hy : 0 ≤ y) (i : ι) :
    1 ≤ dualScale y i := by
  have hnn : 0 ≤ ∑ a : S i, ∑ b : S i, y ⟨i, (a, b)⟩ :=
    sum_nonneg fun a _ => sum_nonneg fun b _ => hy ⟨i, (a, b)⟩
  unfold dualScale
  linarith

private theorem dualScale_pos {y : Deviation ι S → ℝ} (hy : 0 ≤ y) (i : ι) :
    0 < dualScale y i :=
  lt_of_lt_of_le zero_lt_one (one_le_dualScale hy i)

variable [∀ i, DecidableEq (S i)]

/-- The **per-player row-stochastic transition matrix** induced by a dual vector `y ≥ 0`
(Papadimitriou, 2005; [Papadimitriou2007], Section 2.7.2): off-diagonal entry `(a, b)` is
`y ⟨i, (a, b)⟩ / dualScale y i`, and the diagonal entry absorbs the remaining mass so every row
sums to `1`. -/
noncomputable def dualTransitionMatrix (y : Deviation ι S → ℝ) (i : ι) : Matrix (S i) (S i) ℝ :=
  Matrix.of fun a b =>
    if a = b then 1 - (∑ c ∈ univ.erase a, y ⟨i, (a, c)⟩) / dualScale y i
    else y ⟨i, (a, b)⟩ / dualScale y i

/-- For every nonnegative dual vector `y`, `dualTransitionMatrix y i` is row-stochastic. -/
theorem dualTransitionMatrix_mem_rowStochastic {y : Deviation ι S → ℝ} (hy : 0 ≤ y) (i : ι) :
    dualTransitionMatrix y i ∈ rowStochastic ℝ (S i) := by
  have hK : 0 < dualScale y i := dualScale_pos hy i
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · simp only [dualTransitionMatrix, of_apply]
    split_ifs with hab
    · have hle : ∑ c ∈ univ.erase a, y ⟨i, (a, c)⟩ ≤ dualScale y i := by
        have h1 : ∑ c ∈ univ.erase a, y ⟨i, (a, c)⟩ ≤ ∑ c : S i, y ⟨i, (a, c)⟩ :=
          sum_le_univ_sum_of_nonneg fun c => hy ⟨i, (a, c)⟩
        have h2 : ∑ c : S i, y ⟨i, (a, c)⟩ ≤ ∑ a' : S i, ∑ c : S i, y ⟨i, (a', c)⟩ :=
          single_le_sum (fun a' _ => sum_nonneg fun c _ => hy ⟨i, (a', c)⟩) (mem_univ a)
        unfold dualScale
        linarith
      rw [sub_nonneg, div_le_one hK]
      exact hle
    · exact div_nonneg (hy ⟨i, (a, b)⟩) hK.le
  · rw [← add_sum_erase univ _ (mem_univ a)]
    simp only [dualTransitionMatrix, of_apply, ↓reduceIte]
    have hrest : ∑ b ∈ univ.erase a,
        (if a = b then 1 - (∑ c ∈ univ.erase a, y ⟨i, (a, c)⟩) / dualScale y i
         else y ⟨i, (a, b)⟩ / dualScale y i) =
        (∑ c ∈ univ.erase a, y ⟨i, (a, c)⟩) / dualScale y i := by
      rw [sum_div]
      refine sum_congr rfl fun b hb => ?_
      rw [ite_eq_right (ne_of_mem_erase hb).symm]
    rw [hrest, sub_add_cancel]

/-- The **stationary mixed strategy profile** induced by a dual vector `y`: each player `i` plays
the stationary distribution `Matrix.stationaryVec (dualTransitionMatrix y i)`. -/
noncomputable def stationaryProfile (y : Deviation ι S → ℝ) (i : ι) : S i → ℝ :=
  Matrix.stationaryVec (dualTransitionMatrix y i)

theorem stationaryProfile_isMixedStrategy [∀ i, Nonempty (S i)] {y : Deviation ι S → ℝ}
    (hy : 0 ≤ y) (i : ι) : IsMixedStrategy (stationaryProfile y i) :=
  isMixedStrategy_iff.2
    ⟨Matrix.stationaryVec_nonneg (dualTransitionMatrix_mem_rowStochastic hy i),
     Matrix.sum_stationaryVec (dualTransitionMatrix_mem_rowStochastic hy i)⟩

/-- **Flow-balance identity** for `stationaryProfile y`: for every player `i` and strategy `b`, the
total `y`-weighted probability flow entering `b` equals the total flow leaving `b`. -/
theorem stationaryProfile_flow_balance [∀ i, Nonempty (S i)] {y : Deviation ι S → ℝ}
    (hy : 0 ≤ y) (i : ι) (b : S i) :
    ∑ a : S i, stationaryProfile y i a * y ⟨i, (a, b)⟩ =
      ∑ c : S i, stationaryProfile y i b * y ⟨i, (b, c)⟩ := by
  have hM := dualTransitionMatrix_mem_rowStochastic hy i
  have hK : 0 < dualScale y i := dualScale_pos hy i
  have hstat := congrFun (Matrix.stationaryVec_vecMul hM) b
  change ∑ a : S i, stationaryProfile y i a * dualTransitionMatrix y i a b =
    stationaryProfile y i b at hstat
  rw [← add_sum_erase univ _ (mem_univ b)] at hstat
  simp only [dualTransitionMatrix, of_apply, ↓reduceIte] at hstat
  have herase : ∑ a ∈ univ.erase b,
      stationaryProfile y i a *
        (if a = b then 1 - (∑ c ∈ univ.erase a, y ⟨i, (a, c)⟩) / dualScale y i
         else y ⟨i, (a, b)⟩ / dualScale y i) =
      (∑ a ∈ univ.erase b, stationaryProfile y i a * y ⟨i, (a, b)⟩) / dualScale y i := by
    rw [sum_div]
    refine sum_congr rfl fun a ha => ?_
    rw [ite_eq_right (ne_of_mem_erase ha), mul_div_assoc]
  rw [herase] at hstat
  have hsub : (∑ a ∈ univ.erase b, stationaryProfile y i a * y ⟨i, (a, b)⟩) / dualScale y i =
      (stationaryProfile y i b * ∑ c ∈ univ.erase b, y ⟨i, (b, c)⟩) / dualScale y i := by
    rw [mul_div_assoc]
    linarith
  have heq_erase : ∑ a ∈ univ.erase b, stationaryProfile y i a * y ⟨i, (a, b)⟩ =
      stationaryProfile y i b * ∑ c ∈ univ.erase b, y ⟨i, (b, c)⟩ :=
    (div_left_inj₀ hK.ne').1 hsub
  rw [← add_sum_erase univ (fun a => stationaryProfile y i a * y ⟨i, (a, b)⟩) (mem_univ b),
    ← add_sum_erase univ (fun c => stationaryProfile y i b * y ⟨i, (b, c)⟩) (mem_univ b),
    ← mul_sum, heq_erase]

variable [Fintype ι] [DecidableEq ι]

omit [∀ i, DecidableEq (S i)] in
/-- The **expected-deviation vector** of a product mixed-strategy profile `p`, evaluated purely via
the expected-cost oracle `CostGame.deviationCost`:
`productDeviationVec G p ⟨i, (a, b)⟩ = p i a * (G.deviationCost p i a - G.deviationCost p i b)`. -/
def productDeviationVec (G : CostGame ι S) (p : ∀ i, S i → ℝ) : Deviation ι S → ℝ :=
  fun ⟨i, a, b⟩ => p i a * (G.deviationCost p i a - G.deviationCost p i b)

omit [∀ i, DecidableEq (S i)] in
@[simp]
theorem productDeviationVec_apply (G : CostGame ι S) (p : ∀ i, S i → ℝ) (i : ι) (a b : S i) :
    productDeviationVec G p ⟨i, (a, b)⟩ =
      p i a * (G.deviationCost p i a - G.deviationCost p i b) := by
  rw [productDeviationVec]

/-- Applying `ceMatrix G` to the exponential product distribution `productWeight p` equals the
polynomial-length oracle vector `productDeviationVec G p`. -/
theorem ceMatrix_mulVec_productWeight (G : CostGame ι S) {p : ∀ i, S i → ℝ}
    (hp : ∀ i, ∑ a, p i a = 1) :
    ceMatrix G *ᵥ productWeight p = productDeviationVec G p := by
  funext ⟨i, a, b⟩
  change ∑ s, ceMatrix G ⟨i, (a, b)⟩ s * productWeight p s =
    p i a * (G.deviationCost p i a - G.deviationCost p i b)
  have h1 : ∑ s, productWeight p s * (if s i = a then G.cost i s else 0) =
      p i a * G.deviationCost p i a := by
    rw [← CostGame.sum_ite_productWeight G p (hp i) a a]
    refine sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · rw [← hs, update_eq_self]
    · rfl
  have h2 := CostGame.sum_ite_productWeight G p (hp i) a b
  have hsplit : ∑ s, ceMatrix G ⟨i, (a, b)⟩ s * productWeight p s =
      (∑ s, productWeight p s * if s i = a then G.cost i s else 0) -
        ∑ s, productWeight p s * if s i = a then G.cost i (update s i b) else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [ceMatrix_apply]
    split_ifs <;> ring
  rw [hsplit, h1, h2]
  ring

/-- **Papadimitriou's orthogonality identity** (Papadimitriou, 2005; [Papadimitriou2007],
Section 2.7.2): for every nonnegative dual vector `y`, the expected-deviation vector of
`stationaryProfile y` is orthogonal to `y`. -/
theorem dotProduct_productDeviationVec_stationaryProfile [∀ i, Nonempty (S i)] (G : CostGame ι S)
    {y : Deviation ι S → ℝ} (hy : 0 ≤ y) :
    productDeviationVec G (stationaryProfile y) ⬝ᵥ y = 0 := by
  simp only [dotProduct, productDeviationVec_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  have hsplit : (∑ a : S i, ∑ b : S i,
      stationaryProfile y i a *
        (G.deviationCost (stationaryProfile y) i a - G.deviationCost (stationaryProfile y) i b) *
        y ⟨i, (a, b)⟩) =
      (∑ a : S i, (∑ b : S i, stationaryProfile y i a * y ⟨i, (a, b)⟩) *
        G.deviationCost (stationaryProfile y) i a) -
      (∑ b : S i, (∑ a : S i, stationaryProfile y i a * y ⟨i, (a, b)⟩) *
        G.deviationCost (stationaryProfile y) i b) := by
    simp only [sum_mul]
    rw [sum_comm (f := fun b a =>
      stationaryProfile y i a * y ⟨i, (a, b)⟩ * G.deviationCost (stationaryProfile y) i b),
      ← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by ring
  rw [hsplit, sub_eq_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [stationaryProfile_flow_balance hy i b]

/-- **Unconditional dual infeasibility** ("Against Hope", Papadimitriou, 2005; Hart and Schmeidler,
1989): for every finite game `G` with nonempty strategy sets, the correlated-equilibrium dual LP
`y ≥ 0`, `∀ s, 1 ≤ (y ᵥ* ceMatrix G) s` is infeasible. Combined with
`exists_isCorrelatedEquilibrium_iff_not_exists_dual`, this gives a fixed-point-free proof of
correlated equilibrium existence. -/
theorem not_exists_dual_ceMatrix [∀ i, Nonempty (S i)] (G : CostGame ι S) :
    ¬ ∃ y : Deviation ι S → ℝ, 0 ≤ y ∧ ∀ s : ∀ i, S i, 1 ≤ (y ᵥ* ceMatrix G) s := by
  rintro ⟨y, hy0, hy1⟩
  have hmix := fun i => stationaryProfile_isMixedStrategy (S := S) hy0 i
  have horth := dotProduct_productDeviationVec_stationaryProfile G hy0
  rw [← ceMatrix_mulVec_productWeight G (fun i => (hmix i).sum_eq_one),
    dotProduct_comm, dotProduct_mulVec] at horth
  have hge : (1 : ℝ) ≤ (y ᵥ* ceMatrix G) ⬝ᵥ productWeight (stationaryProfile y) := by
    calc (1 : ℝ) = ∑ s, productWeight (stationaryProfile y) s * 1 := by
          simp [sum_productWeight (fun i => (hmix i).sum_eq_one)]
      _ ≤ ∑ s, productWeight (stationaryProfile y) s * (y ᵥ* ceMatrix G) s :=
          sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hy1 s)
            (productWeight_nonneg (fun i => (hmix i).nonneg) s)
      _ = (y ᵥ* ceMatrix G) ⬝ᵥ productWeight (stationaryProfile y) := by
          simp only [dotProduct]
          exact sum_congr rfl fun _ _ => mul_comm _ _
  linarith

end StationaryOracle

/-! ### 3. Conditional-expectation derandomization via the expected-cost oracle -/

section Derandomization

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- Fixing player `i`'s mixed strategy to a point mass `Pi.single a 1` and averaging over `a`
weighted by `p i a` recovers the original product weight on every pure profile `s`. -/
private theorem sum_mul_productWeight_update_single (p : ∀ i, S i → ℝ) (i : ι) (s : ∀ j, S j) :
    ∑ a : S i, p i a * productWeight (update p i (Pi.single a 1)) s = productWeight p s := by
  have hterm (a : S i) :
      p i a * productWeight (update p i (Pi.single a 1)) s =
        if a = s i then productWeight p s else 0 := by
    rw [productWeight_def, ← mul_prod_erase univ (fun j => update p i (Pi.single a 1) j (s j))
      (mem_univ i), update_self, productWeight_def,
      ← mul_prod_erase univ (fun j => p j (s j)) (mem_univ i)]
    have herase : ∏ j ∈ univ.erase i, update p i (Pi.single a 1) j (s j) =
        ∏ j ∈ univ.erase i, p j (s j) :=
      prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
    rw [herase]
    by_cases h : a = s i
    · subst h; simp
    · simp [h]
  simp_rw [hterm]
  simp

/-- Averaging `productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y` over `a : S i` weighted by
`p i a` equals `productDeviationVec G p ⬝ᵥ y`. -/
theorem sum_mul_dotProduct_productDeviationVec_update_single (G : CostGame ι S)
    {p : ∀ i, S i → ℝ} (hp : ∀ j, ∑ b, p j b = 1) (y : Deviation ι S → ℝ) (i : ι) :
    ∑ a : S i, p i a * (productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y) =
      productDeviationVec G p ⬝ᵥ y := by
  have hupd_sum (a : S i) (j : ι) : ∑ b, update p i (Pi.single a 1) j b = 1 := by
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji, hp j]
  have hdot (q : ∀ j, S j → ℝ) (hq : ∀ j, ∑ b, q j b = 1) :
      productDeviationVec G q ⬝ᵥ y = (y ᵥ* ceMatrix G) ⬝ᵥ productWeight q := by
    rw [← ceMatrix_mulVec_productWeight G hq, dotProduct_comm, dotProduct_mulVec]
  rw [hdot p hp]
  simp_rw [hdot _ (hupd_sum _), dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have : ∑ a : S i, p i a * ((y ᵥ* ceMatrix G) s * productWeight (update p i (Pi.single a 1)) s) =
      (y ᵥ* ceMatrix G) s * ∑ a : S i, p i a * productWeight (update p i (Pi.single a 1)) s := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [this, sum_mul_productWeight_update_single]

/-- One player-fixing step of conditional-expectation derandomization: picks a pure strategy
`a : S i` minimizing `productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y`. -/
private noncomputable def chooseBestPure [∀ i, Nonempty (S i)] (G : CostGame ι S)
    (y : Deviation ι S → ℝ) (p : ∀ i, S i → ℝ) (i : ι) : S i :=
  Classical.choose <|
    Finset.exists_min_image (univ : Finset (S i))
      (fun a => productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y) univ_nonempty

private theorem chooseBestPure_le [∀ i, Nonempty (S i)] (G : CostGame ι S)
    (y : Deviation ι S → ℝ) {p : ∀ i, S i → ℝ} (hp : ∀ j, IsMixedStrategy (p j)) (i : ι) :
    productDeviationVec G (update p i (Pi.single (chooseBestPure G y p i) 1)) ⬝ᵥ y ≤
      productDeviationVec G p ⬝ᵥ y := by
  set astar := chooseBestPure G y p i
  have hmin : ∀ a : S i,
      productDeviationVec G (update p i (Pi.single astar 1)) ⬝ᵥ y ≤
        productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y := fun a =>
    (Classical.choose_spec <| Finset.exists_min_image (univ : Finset (S i))
      (fun a => productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y) univ_nonempty).2
      a (mem_univ a)
  calc productDeviationVec G (update p i (Pi.single astar 1)) ⬝ᵥ y
      = ∑ a : S i, p i a * (productDeviationVec G (update p i (Pi.single astar 1)) ⬝ᵥ y) := by
        rw [← sum_mul, (hp i).sum_eq_one, one_mul]
    _ ≤ ∑ a : S i, p i a * (productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmin a) ((hp i).nonneg a)
    _ = productDeviationVec G p ⬝ᵥ y :=
        sum_mul_dotProduct_productDeviationVec_update_single G
          (fun j => (hp j).sum_eq_one) y i

/-- Recursive player-by-player derandomization along `e : Fin n ≃ ι`, fixing players
`e 0, …, e (k - 1)` in order. -/
private noncomputable def derandomizeStep [∀ i, Nonempty (S i)] (G : CostGame ι S)
    (y : Deviation ι S → ℝ) (e : Fin (Fintype.card ι) ≃ ι) :
    (k : ℕ) → k ≤ Fintype.card ι →
      (∀ i, S i → ℝ) → (∀ i, S i → ℝ) × (∀ i, S i)
  | 0, _, p => (p, fun i => Classical.arbitrary (S i))
  | k + 1, hk, p =>
      let prev := derandomizeStep G y e k (Nat.le_of_succ_le hk) p
      let i := e ⟨k, hk⟩
      let a := chooseBestPure G y prev.1 i
      (update prev.1 i (Pi.single a 1), update prev.2 i a)

private theorem derandomizeStep_spec [∀ i, Nonempty (S i)] (G : CostGame ι S)
    (y : Deviation ι S → ℝ) (e : Fin (Fintype.card ι) ≃ ι)
    {p : ∀ i, S i → ℝ} (hp : ∀ j, IsMixedStrategy (p j)) :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card ι),
      (∀ j, IsMixedStrategy ((derandomizeStep G y e k hk p).1 j)) ∧
      (∀ (j : Fin (Fintype.card ι)), j.val < k →
        (derandomizeStep G y e k hk p).1 (e j) =
          Pi.single ((derandomizeStep G y e k hk p).2 (e j)) 1) ∧
      productDeviationVec G (derandomizeStep G y e k hk p).1 ⬝ᵥ y ≤
        productDeviationVec G p ⬝ᵥ y
  | 0, _ => ⟨hp, fun j hj => (Nat.not_lt_zero _ hj).elim, le_rfl⟩
  | k + 1, hk => by
      obtain ⟨ih_mix, ih_eq, ih_le⟩ := derandomizeStep_spec G y e hp k (Nat.le_of_succ_le hk)
      set prev := derandomizeStep G y e k (Nat.le_of_succ_le hk) p
      set i := e ⟨k, hk⟩
      set a := chooseBestPure G y prev.1 i
      refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
      · rcases eq_or_ne j i with rfl | hji
        · simpa [derandomizeStep, prev, i, a] using isMixedStrategy_single a
        · simpa [derandomizeStep, prev, i, a, update_of_ne hji] using ih_mix j
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
        · have hne : e j ≠ i := fun h => by
            have := congrArg Fin.val (e.injective h)
            simp only at this
            omega
          simpa [derandomizeStep, prev, i, a, update_of_ne hne] using ih_eq j hlt
        · have hj' : j = ⟨k, hk⟩ := Fin.ext heq
          subst hj'
          simp [derandomizeStep]
      · exact (chooseBestPure_le G y ih_mix i).trans ih_le

/-- **Conditional-expectation derandomization** (Jiang and Leyton-Brown, 2015): given a dual vector
`y` and mixed profile `p`, deterministically fixes players one by one using only
`∑ i, Fintype.card (S i)` evaluations of `productDeviationVec G · ⬝ᵥ y` to produce a pure strategy
profile whose dual evaluation `(y ᵥ* ceMatrix G) s` is at most `productDeviationVec G p ⬝ᵥ y`. -/
noncomputable def derandomizeProfile [∀ i, Nonempty (S i)] (G : CostGame ι S)
    (y : Deviation ι S → ℝ) (p : ∀ i, S i → ℝ) : ∀ i, S i :=
  (derandomizeStep G y (Fintype.equivFin ι).symm (Fintype.card ι) le_rfl p).2

/-- The derandomized pure profile satisfies `(y ᵥ* ceMatrix G) s ≤ productDeviationVec G p ⬝ᵥ y`. -/
theorem derandomizeProfile_le [∀ i, Nonempty (S i)] (G : CostGame ι S)
    (y : Deviation ι S → ℝ) {p : ∀ i, S i → ℝ} (hp : ∀ j, IsMixedStrategy (p j)) :
    (y ᵥ* ceMatrix G) (derandomizeProfile G y p) ≤ productDeviationVec G p ⬝ᵥ y := by
  set e := (Fintype.equivFin ι).symm
  obtain ⟨h_mix, h_eq, h_le⟩ :=
    derandomizeStep_spec G y e hp (Fintype.card ι) le_rfl
  set res := derandomizeStep G y e (Fintype.card ι) le_rfl p
  have hsingle : res.1 = fun i => Pi.single (res.2 i) 1 := by
    funext i
    have hi := h_eq (e.symm i) (e.symm i).isLt
    rwa [e.apply_symm_apply] at hi
  have hprod : productDeviationVec G res.1 ⬝ᵥ y = (y ᵥ* ceMatrix G) res.2 := by
    rw [← ceMatrix_mulVec_productWeight G (fun i => (h_mix i).sum_eq_one),
      dotProduct_comm, dotProduct_mulVec, hsingle]
    simp only [dotProduct, productWeight_single, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
  rw [derandomizeProfile]
  exact hprod ▸ h_le

/-- For every nonnegative dual vector `y`, derandomizing `stationaryProfile y` yields a pure profile
`s` with `(y ᵥ* ceMatrix G) s ≤ 0`. -/
theorem derandomizeProfile_stationaryProfile_nonpos [∀ i, Nonempty (S i)] (G : CostGame ι S)
    {y : Deviation ι S → ℝ} (hy : 0 ≤ y) :
    (y ᵥ* ceMatrix G) (derandomizeProfile G y (stationaryProfile y)) ≤ 0 :=
  (derandomizeProfile_le G y (stationaryProfile_isMixedStrategy hy)).trans_eq
    (dotProduct_productDeviationVec_stationaryProfile G hy)

end Derandomization

/-! ### 4. Generic traced ellipsoid volume-exclusion helper and integer vertex Cramer bound -/

section EllipsoidHelpers

/-- If `P` contains a ball of radius `r`, lies in `B(0, R)`, and every step `t < N` of
`Cslib.Algorithms.Ellipsoid.run cut (R² • 1) 0` returns a nonzero separating cut `a_t` satisfying
`∀ x ∈ P, a_t ⬝ᵥ x ≤ a_t ⬝ᵥ c_t`, then `N` cannot exceed `2 n (n + 1) ln (R / r)`. -/
private theorem not_ball_subset_of_ellipsoid_cuts {α : Type*} [Fintype α] [DecidableEq α]
    {cut : (α → ℝ) → Option (α → ℝ)} {P : Set (α → ℝ)} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {z : α → ℝ} (hzP : {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆ P)
    (hPR : P ⊆ {x | x ⬝ᵥ x ≤ R ^ 2}) {N : ℕ}
    (hcuts : ∀ t < N, ∃ a, cut (Cslib.Algorithms.Ellipsoid.run cut ((R ^ 2) • 1) 0 t).center =
      some a ∧ a ≠ 0 ∧ ∀ x ∈ P,
        a ⬝ᵥ x ≤ a ⬝ᵥ (Cslib.Algorithms.Ellipsoid.run cut ((R ^ 2) • 1) 0 t).center)
    (hN : 2 * (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1) * Real.log (R / r) < N) :
    False := by
  let A₀ : Matrix α α ℝ := (R ^ 2) • (1 : Matrix α α ℝ)
  have hA₀ : A₀.PosDef := PosDef.sq_smul_one hR.ne'
  have hP0 : P ⊆ ellipsoid A₀ 0 := by
    rw [ellipsoid_sq_smul_one hR.ne']
    simpa only [sub_zero] using hPR
  have hinv : ∀ t ≤ N,
      (Cslib.Algorithms.Ellipsoid.run cut A₀ 0 t).shape.PosDef ∧
      P ⊆ ellipsoid (Cslib.Algorithms.Ellipsoid.run cut A₀ 0 t).shape
        (Cslib.Algorithms.Ellipsoid.run cut A₀ 0 t).center ∧
      volume (ellipsoid (Cslib.Algorithms.Ellipsoid.run cut A₀ 0 t).shape
        (Cslib.Algorithms.Ellipsoid.run cut A₀ 0 t).center) ≤
        ENNReal.ofReal (Real.exp (-(t : ℝ) / (2 * ((Fintype.card α : ℝ) + 1)))) *
          volume (ellipsoid A₀ 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [Cslib.Algorithms.Ellipsoid.run_zero]
      exact ⟨hA₀, hP0, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨hpd, hsub, hvol⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨a, hcut, ha0, hsep⟩ := hcuts t (Nat.lt_of_succ_le ht)
      rw [Cslib.Algorithms.Ellipsoid.run_succ, Cslib.Algorithms.Ellipsoid.step_of_eq_some hcut]
      refine ⟨hpd.centralCutShape ha0,
        fun x hx => ellipsoid_inter_halfspace_subset hpd ha0 _ ⟨hsub hx, hsep x hx⟩, ?_⟩
      refine (volume_ellipsoid_centralCut_lt hpd ha0 _).le.trans ?_
      refine (mul_le_mul_right hvol _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      push_cast
      ring
  obtain ⟨_, hsubN, hvolN⟩ := hinv N le_rfl
  rw [← ellipsoid_sq_smul_one hr.ne'] at hzP
  have h1 : volume (ellipsoid ((r ^ 2) • (1 : Matrix α α ℝ)) z) ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) / (2 * ((Fintype.card α : ℝ) + 1)))) *
        volume (ellipsoid A₀ 0) :=
    (measure_mono (hzP.trans hsubN)).trans hvolN
  rw [volume_ellipsoid_sq_smul_one hr, volume_ellipsoid_sq_smul_one hR, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h1
  have h2 := Real.log_le_log (by positivity) <| (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
    (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
      volume_ellipsoid_one_zero_lt_top.ne).mp h1
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow, Real.log_pow,
    neg_div, ← sub_eq_neg_add, le_sub_iff_add_le, ← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)] at h2
  rw [Real.log_div hR.ne' hr.ne'] at hN
  linarith

/-- Every nonempty polyhedron `{y ≥ 0 | U *ᵥ y ≥ 1}` admits a vertex (`Matrix.IsVertex`) of the
combined inequality system `[-I; -U] *ᵥ y ≤ [0; -1]`. -/
private theorem exists_vertex_nonneg_ge_one {κ α : Type*} [Fintype κ] [Fintype α]
    [DecidableEq α] (U : Matrix κ α ℝ)
    {y₀ : α → ℝ} (hy₀_nn : 0 ≤ y₀) (hy₀_ge : ∀ j, 1 ≤ (U *ᵥ y₀) j) :
    let M : Matrix (α ⊕ κ) α ℝ := Matrix.fromRows (-1) (-U)
    let b : α ⊕ κ → ℝ := Sum.elim 0 (fun _ => -1)
    ∃ y : α → ℝ, Matrix.IsVertex M b y := by
  classical
  intro M b
  have hmem_iff (y : α → ℝ) : M *ᵥ y ≤ b ↔ 0 ≤ y ∧ ∀ j, 1 ≤ (U *ᵥ y) j := by
    rw [Matrix.fromRows_mulVec, Sum.elim_le_elim_iff, neg_mulVec, one_mulVec, neg_mulVec]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun d => by
          have := h1 d
          simp only [Pi.neg_apply, Pi.zero_apply] at this
          change 0 ≤ y d; linarith,
        fun j => by
          have := h2 j
          simp only [Pi.neg_apply] at this
          linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun d => by
          have : (0 : ℝ) ≤ y d := h1 d
          simp only [Pi.neg_apply, Pi.zero_apply]; linarith,
        fun j => by
          simp only [Pi.neg_apply]; linarith [h2 j]⟩
  let tightKer (y : α → ℝ) : Submodule ℝ (α → ℝ) :=
    { carrier := {v | ∀ r ∈ Matrix.tightRows M b y, (M *ᵥ v) r = 0}
      zero_mem' := fun r _ => by simp
      add_mem' := fun {u v} hu hv r hr => by
        rw [mulVec_add, Pi.add_apply, hu r hr, hv r hr, add_zero]
      smul_mem' := fun c {v} hv r hr => by rw [mulVec_smul, Pi.smul_apply, hv r hr, smul_zero] }
  -- Descend on `Module.finrank ℝ (tightKer y)` until `tightKer y = ⊥`.
  suffices hrec : ∀ (k : ℕ) (y : α → ℝ), M *ᵥ y ≤ b → Module.finrank ℝ (tightKer y) ≤ k →
      ∃ yStar : α → ℝ, Matrix.IsVertex M b yStar by
    exact hrec (Fintype.card α) y₀ ((hmem_iff y₀).2 ⟨hy₀_nn, hy₀_ge⟩)
      ((Submodule.finrank_le (tightKer y₀)).trans_eq (Module.finrank_pi ℝ))
  intro k
  induction k with
  | zero =>
    intro y hy hdim
    refine ⟨y, Matrix.isVertex_iff.2 ⟨hy, fun v hv => ?_⟩⟩
    have hbot : tightKer y = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hdim)
    have hvmem : v ∈ tightKer y := hv
    rw [hbot, Submodule.mem_bot] at hvmem
    exact hvmem
  | succ k ih =>
    intro y hy hdim
    by_cases hbot : tightKer y = ⊥
    · refine ⟨y, Matrix.isVertex_iff.2 ⟨hy, fun v hv => ?_⟩⟩
      have hvmem : v ∈ tightKer y := hv
      rw [hbot, Submodule.mem_bot] at hvmem
      exact hvmem
    · obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨d₀, hd₀⟩ := Function.ne_iff.1 hv₀_ne
      obtain ⟨v, hv_mem, hv_pos⟩ : ∃ v ∈ tightKer y, ∃ r : α ⊕ κ, 0 < (M *ᵥ v) r := by
        rcases lt_or_gt_of_ne hd₀ with hlt | hgt
        · refine ⟨v₀, hv₀_mem, Sum.inl d₀, ?_⟩
          simpa [M, fromRows_mulVec, neg_mulVec, one_mulVec] using neg_pos.2 hlt
        · refine ⟨-v₀, (tightKer y).neg_mem hv₀_mem, Sum.inl d₀, ?_⟩
          simpa [M, fromRows_mulVec, neg_mulVec, one_mulVec] using hgt
      let Spos : Finset (α ⊕ κ) := univ.filter fun r => 0 < (M *ᵥ v) r
      obtain ⟨r₀, hr₀⟩ := hv_pos
      obtain ⟨r₁, hr₁S, hr₁_min⟩ := exists_min_image Spos
        (fun r => (b r - (M *ᵥ y) r) / (M *ᵥ v) r) ⟨r₀, mem_filter.2 ⟨mem_univ _, hr₀⟩⟩
      have hr₁_pos : 0 < (M *ᵥ v) r₁ := (mem_filter.1 hr₁S).2
      set t : ℝ := (b r₁ - (M *ᵥ y) r₁) / (M *ᵥ v) r₁
      have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.2 (hy r₁)) hr₁_pos.le
      let y' : α → ℝ := y + t • v
      have hy' : M *ᵥ y' ≤ b := fun r => by
        rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases lt_or_ge 0 ((M *ᵥ v) r) with hpos | hle
        · have hle_t := (le_div_iff₀ hpos).1 (hr₁_min r (mem_filter.2 ⟨mem_univ _, hpos⟩))
          linarith
        · linarith [hy r, mul_nonpos_of_nonneg_of_nonpos ht_nn hle]
      have htight_sub : Matrix.tightRows M b y ⊆ Matrix.tightRows M b y' := fun r hr => by
        have hmv : (M *ᵥ v) r = 0 := hv_mem r hr
        rw [Matrix.mem_tightRows] at hr ⊢
        rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hmv,
          mul_zero, add_zero, hr]
      have hr₁_tight : r₁ ∈ Matrix.tightRows M b y' := by
        rw [Matrix.mem_tightRows, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [t]
        rw [div_mul_cancel₀ _ hr₁_pos.ne']
        ring
      have hker_lt : tightKer y' < tightKer y := by
        refine lt_of_le_of_ne (fun w hw r hr => hw r (htight_sub hr)) fun heq => ?_
        have hv' : v ∈ tightKer y' := heq.symm ▸ hv_mem
        linarith [hv' r₁ hr₁_tight]
      have hdim_lt : Module.finrank ℝ (tightKer y') < Module.finrank ℝ (tightKer y) :=
        Submodule.finrank_lt_finrank_of_lt hker_lt
      exact ih y' hy' (by omega)

/-- **Cramer bound for integer-coefficient dual polyhedra**: if `U : Matrix κ α ℤ` has entries
bounded by `H ≥ 1` and `{y ≥ 0 | U *ᵥ y ≥ 1}` is nonempty, then it contains a point `y*` with
`∀ d, y* d ≤ (Fintype.card α)! * H ^ (Fintype.card α)` (independent of `Fintype.card κ`). -/
private theorem exists_bounded_solution_of_int_ge_one {κ α : Type*} [Finite κ] [Fintype α]
    {U : Matrix κ α ℤ} {H : ℕ} (hH : 1 ≤ H)
    (hU : ∀ j d, |U j d| ≤ H)
    {y₀ : α → ℝ} (hy₀_nn : 0 ≤ y₀) (hy₀_ge : ∀ j, 1 ≤ (U.map (Int.cast : ℤ → ℝ) *ᵥ y₀) j) :
    ∃ y : α → ℝ, 0 ≤ y ∧ (∀ j, 1 ≤ (U.map (Int.cast : ℤ → ℝ) *ᵥ y) j) ∧
      ∀ d, y d ≤ ((Fintype.card α)! * H ^ Fintype.card α : ℕ) := by
  classical
  have := Fintype.ofFinite κ
  let M : Matrix (α ⊕ κ) α ℤ := Matrix.fromRows (-1) (-U)
  let b : α ⊕ κ → ℤ := Sum.elim 0 (fun _ => -1)
  let Mℝ : Matrix (α ⊕ κ) α ℝ := M.map (Int.cast : ℤ → ℝ)
  let bℝ : α ⊕ κ → ℝ := fun r => (b r : ℝ)
  have hMℝ_eq : Mℝ = Matrix.fromRows (-1 : Matrix α α ℝ) (-(U.map (Int.cast : ℤ → ℝ))) := by
    ext (d | j) d'
    · by_cases h : d = d' <;> simp [Mℝ, M, h]
    · simp [Mℝ, M]
  have hbℝ_eq : bℝ = Sum.elim (0 : α → ℝ) (fun _ : κ => (-1 : ℝ)) := by
    ext (d | j) <;> simp [bℝ, b]
  obtain ⟨y, hy_vert⟩ := exists_vertex_nonneg_ge_one (U.map (Int.cast : ℤ → ℝ)) hy₀_nn hy₀_ge
  rw [← hMℝ_eq, ← hbℝ_eq] at hy_vert
  obtain ⟨hy_feas, hy_ker⟩ := Matrix.isVertex_iff.1 hy_vert
  have hy_nn : 0 ≤ y := fun d => by
    have h := hy_feas (Sum.inl d)
    rw [hMℝ_eq, hbℝ_eq, fromRows_mulVec] at h
    simpa [neg_mulVec, one_mulVec] using h
  have hy_ge : ∀ j, 1 ≤ (U.map (Int.cast : ℤ → ℝ) *ᵥ y) j := fun j => by
    have h := hy_feas (Sum.inr j)
    rw [hMℝ_eq, hbℝ_eq, fromRows_mulVec] at h
    simp only [Sum.elim_inr, neg_mulVec, Pi.neg_apply] at h
    linarith
  -- The tight rows of `Mℝ` span `α → ℝ`.
  let T := Matrix.tightRows Mℝ bℝ y
  let B : Matrix T α ℝ := Mℝ.submatrix Subtype.val id
  have hB_inj : Function.Injective B.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine hy_ker v fun r hr => ?_
    have hv' := congrFun hv ⟨r, hr⟩
    simpa [B, Matrix.mulVecLin_apply, mulVec, dotProduct] using hv'
  have hB_rank : B.rank = Fintype.card α := by
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hB_inj, Module.finrank_pi]
  have hspan_top : Submodule.span ℝ (Set.range fun r : T => Mℝ r.val) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      have hrow : Module.finrank ℝ (Submodule.span ℝ (Set.range fun r : T => Mℝ r.val)) = B.rank :=
        Matrix.finrank_span_range_row B
      rw [hrow, hB_rank, Module.finrank_pi]
  -- Extract a basis of `α → ℝ` from the tight rows.
  obtain ⟨t, ht_sub, hspan_t, hlin_t⟩ :=
    exists_linearIndependent ℝ (Set.range fun r : T => Mℝ r.val)
  rw [hspan_top] at hspan_t
  have hfin_t : Finite t := Set.finite_coe_iff.2 ((Set.finite_range _).subset ht_sub)
  have : Fintype t := Fintype.ofFinite t
  let bas : Module.Basis t ℝ (α → ℝ) :=
    Module.Basis.mk hlin_t (by simpa [Subtype.range_coe_subtype] using le_of_eq hspan_t.symm)
  have hcard_t : Fintype.card t = Fintype.card α := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_pi] at this
    exact this.symm
  let e : α ≃ t := (Fintype.equivOfCardEq hcard_t).symm
  have hrow_ex (a : α) : ∃ r : T, Mℝ r.val = (e a).val := ht_sub (e a).property
  choose rowIdx hrowIdx using hrow_ex
  let A : Matrix α α ℤ := M.submatrix (fun a => (rowIdx a).val) id
  let rhs : α → ℤ := fun a => b (rowIdx a).val
  have hAℝ_eq : A.map (Int.cast : ℤ → ℝ) = Matrix.of (fun a => (e a).val) := by
    ext a d
    simpa [A, Mℝ] using congrFun (hrowIdx a) d
  have hAℝ_lin : LinearIndependent ℝ (A.map (Int.cast : ℤ → ℝ)) := by
    rw [hAℝ_eq]
    exact hlin_t.comp e e.injective
  have hAℝ_det : (A.map (Int.cast : ℤ → ℝ)).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 hAℝ_lin)).ne_zero
  have hA_det : A.det ≠ 0 := fun h0 => hAℝ_det <| by
    have hmap : ((Int.castRingHom ℝ).mapMatrix A).det = (Int.castRingHom ℝ) A.det :=
      ((Int.castRingHom ℝ).map_det A).symm
    simpa [h0] using hmap
  have hAy : A.map (Int.cast : ℤ → ℝ) *ᵥ y = fun a => (rhs a : ℝ) := by
    ext a
    have ht := Matrix.mem_tightRows.1 (rowIdx a).property
    simpa [A, rhs, Mℝ, bℝ, mulVec, dotProduct] using ht
  have hcramer := Matrix.map_cramer_eq_det_smul (Int.castRingHom ℝ) hAy
  have hM_bound : ∀ r d, |M r d| ≤ (H : ℤ) := by
    rintro (d₀ | j) d
    · by_cases h : d₀ = d
      · subst h
        have hval : M (Sum.inl d₀) d₀ = -1 := by simp [M]
        rw [hval, abs_neg, abs_one]
        exact_mod_cast hH
      · have hval : M (Sum.inl d₀) d = 0 := by simp [M, h]
        rw [hval, abs_zero]
        exact Nat.cast_nonneg H
    · simpa [M] using hU j d
  have hb_bound : ∀ r, |b r| ≤ (H : ℤ) := by
    rintro (d₀ | j)
    · simp [b]
    · simp only [b, Sum.elim_inr, abs_neg, abs_one]; exact_mod_cast hH
  have hA_bound : ∀ a d, |A a d| ≤ (H : ℤ) := fun a d => hM_bound (rowIdx a).val d
  have hrhs_bound : ∀ a, |rhs a| ≤ (H : ℤ) := fun a => hb_bound (rowIdx a).val
  refine ⟨y, hy_nn, hy_ge, fun d => ?_⟩
  have hdet_ge : (1 : ℝ) ≤ |(A.det : ℝ)| := by
    have : (1 : ℤ) ≤ |A.det| := Int.one_le_abs hA_det
    exact_mod_cast this
  have hcram_d := congrFun hcramer d
  simp only [eq_intCast, Pi.smul_apply, smul_eq_mul] at hcram_d
  have habs_le : |(Matrix.cramer A rhs d : ℝ)| ≤ ((Fintype.card α)! * H ^ Fintype.card α : ℕ) := by
    exact_mod_cast Matrix.abs_cramer_le hA_bound hrhs_bound d
  calc y d ≤ |y d| := le_abs_self _
    _ ≤ |(A.det : ℝ)| * |y d| := le_mul_of_one_le_left (abs_nonneg _) hdet_ge
    _ = |(A.det : ℝ) * y d| := (abs_mul _ _).symm
    _ = |(Matrix.cramer A rhs d : ℝ)| := by rw [← hcram_d]
    _ ≤ ((Fintype.card α)! * H ^ Fintype.card α : ℕ) := habs_le

/-- If `y` lies in the Euclidean ball of radius `r > 0` around `z`, every coordinate differs by at
most `r`. -/
private theorem coord_abs_sub_le_of_dotProduct_le {α : Type*} [Fintype α] {y z : α → ℝ} {r : ℝ}
    (hr : 0 < r) (hball : (y - z) ⬝ᵥ (y - z) ≤ r ^ 2) (d : α) : |y d - z d| ≤ r := by
  have hsq : (y d - z d) ^ 2 ≤ r ^ 2 := by
    calc (y d - z d) ^ 2 = (y - z) d * (y - z) d := by simp [sq]
      _ ≤ ∑ d', (y - z) d' * (y - z) d' :=
          single_le_sum (fun d' _ => mul_self_nonneg _) (mem_univ d)
      _ ≤ r ^ 2 := hball
  exact (sq_le_sq.1 hsq).trans_eq (abs_of_pos hr)

/-- For a nonnegative vector `y`, `y ⬝ᵥ y ≤ (∑ d, y d) ^ 2`. -/
private theorem dotProduct_self_le_sq_sum_of_nonneg {α : Type*} [Fintype α] {y : α → ℝ}
    (hy : 0 ≤ y) : y ⬝ᵥ y ≤ (∑ d, y d) ^ 2 := by
  rw [dotProduct, sq, sum_mul]
  refine sum_le_sum fun d _ => ?_
  rw [mul_sum]
  exact single_le_sum (fun d' _ => mul_nonneg (hy d) (hy d')) (mem_univ d)

/-- The negated basis vector `-Pi.single d₀ 1` is nonzero and separates any point with negative
`d₀`-coordinate from the nonnegative orthant. -/
private theorem neg_single_ne_zero {α : Type*} [DecidableEq α] (d₀ : α) :
    -(Pi.single d₀ (1 : ℝ) : α → ℝ) ≠ 0 := fun h0 => by
  have := congrFun h0 d₀
  simp at this

private theorem neg_single_dotProduct_le {α : Type*} [Fintype α] [DecidableEq α]
    {c y : α → ℝ} {d₀ : α} (hc : c d₀ < 0) (hy : 0 ≤ y) :
    (-Pi.single d₀ (1 : ℝ)) ⬝ᵥ y ≤ (-Pi.single d₀ (1 : ℝ)) ⬝ᵥ c := by
  rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff]
  simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ↓reduceIte]
  exact hc.le.trans (hy d₀)

end EllipsoidHelpers

/-! ### 5. Exact-arithmetic Ellipsoid Against Hope (approximate and exact) -/

section EllipsoidAgainstHope

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]

/-- **Product-cut separation oracle** for Ellipsoid Against Hope on the simplex-bounded dual
`{y ≥ 0 | ∑ d, y d ≤ 1}`: returns a violated nonnegativity cut `-e_d`, the simplex upper-bound cut
`1`, `none` if `stationaryProfile z` is already an exact correlated equilibrium
(`productDeviationVec G (stationaryProfile z) = 0`), or the orthogonal cut
`-productDeviationVec G (stationaryProfile z)`. -/
noncomputable def productCutOracle (G : CostGame ι S) (z : Deviation ι S → ℝ) :
    Option (Deviation ι S → ℝ) :=
  open Classical in
  if hneg : ∃ d, z d < 0 then
    some (-Pi.single (Classical.choose hneg) 1)
  else if 1 < ∑ d, z d then
    some (fun _ => 1)
  else
    let v := productDeviationVec G (stationaryProfile z)
    if v = 0 then none else some (-v)

/-- **Derandomized pure-profile cut oracle** for exact Ellipsoid Against Hope (Jiang and
Leyton-Brown, 2015): on `z ≥ 0`, runs `derandomizeProfile G z (stationaryProfile z)` using the
expected-cost oracle to obtain a pure profile `s_z` whose column `u_z = fun d => ceMatrix G d s_z`
satisfies `u_z ⬝ᵥ z ≤ 0`; returns `none` if `u_z = 0` (so `s_z` is a pure Nash equilibrium) and
`some (-u_z)` otherwise. -/
noncomputable def derandomizedCutOracle (G : CostGame ι S) (z : Deviation ι S → ℝ) :
    Option (Deviation ι S → ℝ) :=
  open Classical in
  if hneg : ∃ d, z d < 0 then
    some (-Pi.single (Classical.choose hneg) 1)
  else
    let s := derandomizeProfile G z (stationaryProfile z)
    let u : Deviation ι S → ℝ := fun d => ceMatrix G d s
    if u = 0 then none else some (-u)

/-- **Ellipsoid Against Hope for approximate correlated equilibria** (exact-arithmetic central-cut
form of Papadimitriou, 2005; [Papadimitriou2007], Theorem 2.6, pp. 48–49):

For any finite cost game `G` with `|G.cost i s| ≤ B` (`0 ≤ B`), any `ε > 0`, and any iteration
count `N > 2 m (m + 1) ln (max (6 m) (3 m (2 B + 1) / ε))` where `m = Fintype.card (Deviation ι S)`,
running `Cslib.Algorithms.Ellipsoid.run (productCutOracle G) 1 0` for `N` steps visits centers
`c_t` whose nonnegative stationary product profiles `p_t` admit a convex combination
`σ = ∑ t : Fin N, α t • productDist (p_t)` that is an `(fun i => 4 * Fintype.card (S i) * ε)`-
correlated equilibrium of `G`. -/
theorem ellipsoidAgainstHope_approx (G : CostGame ι S) {B ε : ℝ} (hB : 0 ≤ B)
    (hcost : ∀ i s, |G.cost i s| ≤ B) (hε : 0 < ε) {N : ℕ}
    (hN : 2 * (Fintype.card (Deviation ι S) : ℝ) *
        ((Fintype.card (Deviation ι S) : ℝ) + 1) *
        Real.log (max (6 * (Fintype.card (Deviation ι S) : ℝ))
          (3 * (Fintype.card (Deviation ι S) : ℝ) * (2 * B + 1) / ε)) < N) :
    let runState := Cslib.Algorithms.Ellipsoid.run (productCutOracle G) (1 : Matrix _ _ ℝ) 0
    let visitedProfile : Fin N → ∀ i, S i → ℝ := fun t =>
      open Classical in
      if 0 ≤ (runState t.val).center then stationaryProfile (runState t.val).center
      else stationaryProfile (0 : Deviation ι S → ℝ)
    ∃ (α : Fin N → ℝ), IsMixedStrategy α ∧
      (∀ t : Fin N, ∀ i, IsMixedStrategy (visitedProfile t i)) ∧
      ∃ σ : Convexity.StdSimplex ℝ (∀ i, S i),
        (∀ s, σ.weights s = ∑ t : Fin N, α t * productWeight (visitedProfile t) s) ∧
        G.IsApproxCorrelatedEquilibrium (fun i => 4 * (Fintype.card (S i) : ℝ) * ε) σ := by
  classical
  intro runState visitedProfile
  have hvp_mix : ∀ t : Fin N, ∀ i, IsMixedStrategy (visitedProfile t i) := fun t i => by
    dsimp only [visitedProfile]
    split_ifs with h
    · exact stationaryProfile_isMixedStrategy h i
    · exact stationaryProfile_isMixedStrategy le_rfl i
  -- Helper: turning a convex combination `α` with bounded expected deviations into an `ε'`-CE.
  have hmk_approx : ∀ (α : Fin N → ℝ), IsMixedStrategy α →
      (∀ d : Deviation ι S, ∑ t : Fin N, α t * productDeviationVec G (visitedProfile t) d ≤ 4 * ε) →
      ∃ σ : Convexity.StdSimplex ℝ (∀ i, S i),
        (∀ s, σ.weights s = ∑ t : Fin N, α t * productWeight (visitedProfile t) s) ∧
        G.IsApproxCorrelatedEquilibrium (fun i => 4 * (Fintype.card (S i) : ℝ) * ε) σ := by
    intro α hα hbound
    have hnn : 0 ≤ fun s => ∑ t : Fin N, α t * productWeight (visitedProfile t) s := fun s =>
      sum_nonneg fun t _ => mul_nonneg (hα.nonneg t)
        (productWeight_nonneg (fun i => (hvp_mix t i).nonneg) s)
    have hsum : ∑ s, ∑ t : Fin N, α t * productWeight (visitedProfile t) s = 1 := by
      rw [sum_comm]
      calc ∑ t : Fin N, ∑ s, α t * productWeight (visitedProfile t) s
          = ∑ t : Fin N, α t * ∑ s, productWeight (visitedProfile t) s :=
            sum_congr rfl fun t _ => (mul_sum _ _ _).symm
        _ = ∑ t : Fin N, α t := by
            refine sum_congr rfl fun t _ => ?_
            rw [sum_productWeight (fun i => (hvp_mix t i).sum_eq_one), mul_one]
        _ = 1 := hα.sum_eq_one
    let σ := stdSimplexOfFun _ hnn hsum
    refine ⟨σ, fun s => stdSimplexOfFun_weights _ _ _ s, ?_⟩
    rw [CostGame.isApproxCorrelatedEquilibrium_iff]
    intro i δ
    have hdiff : ∀ a : S i,
        σ.weights.sum (fun s w => w * if s i = a then G.cost i s else 0) -
        σ.weights.sum (fun s w => w * if s i = a then G.cost i (update s i (δ a)) else 0) ≤
          4 * ε := fun a => by
      rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
        Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
      have hce_eq : (∑ s, σ.weights s * if s i = a then G.cost i s else 0) -
          (∑ s, σ.weights s * if s i = a then G.cost i (update s i (δ a)) else 0) =
          ∑ t : Fin N, α t * productDeviationVec G (visitedProfile t) ⟨i, (a, δ a)⟩ := by
        calc (∑ s, σ.weights s * if s i = a then G.cost i s else 0) -
              (∑ s, σ.weights s * if s i = a then G.cost i (update s i (δ a)) else 0)
            = (ceMatrix G *ᵥ fun s => σ.weights s) ⟨i, (a, δ a)⟩ := by
              rw [← sum_sub_distrib]
              simp only [mulVec, dotProduct]
              refine sum_congr rfl fun s _ => ?_
              simp only [ceMatrix_apply]
              split_ifs <;> ring
          _ = ∑ t : Fin N,
                α t * (ceMatrix G *ᵥ productWeight (visitedProfile t)) ⟨i, (a, δ a)⟩ := by
              simp only [mulVec, dotProduct, σ, stdSimplexOfFun_weights, mul_sum]
              rw [sum_comm]
              exact sum_congr rfl fun t _ => sum_congr rfl fun s _ => by ring
          _ = ∑ t : Fin N, α t * productDeviationVec G (visitedProfile t) ⟨i, (a, δ a)⟩ := by
              refine sum_congr rfl fun t _ => ?_
              rw [ceMatrix_mulVec_productWeight G (fun j => (hvp_mix t j).sum_eq_one)]
      rw [hce_eq]
      exact hbound ⟨i, (a, δ a)⟩
    have hsum_le :
        (∑ a : S i, σ.weights.sum (fun s w => w * if s i = a then G.cost i s else 0)) -
        (∑ a : S i, σ.weights.sum (fun s w =>
          w * if s i = a then G.cost i (update s i (δ a)) else 0)) ≤
          4 * (Fintype.card (S i) : ℝ) * ε := by
      rw [← sum_sub_distrib]
      calc ∑ a : S i, _ ≤ ∑ _a : S i, (4 * ε) := sum_le_sum fun a _ => hdiff a
        _ = 4 * (Fintype.card (S i) : ℝ) * ε := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    linarith
  -- Handle empty player set (`m = 0`).
  by_cases hι : IsEmpty ι
  · have hN_pos : 0 < N := by
      have hm0 : Fintype.card (Deviation ι S) = 0 := by simp
      rw [hm0] at hN
      simp only [Nat.cast_zero, mul_zero, zero_mul] at hN
      exact_mod_cast hN
    let t₀ : Fin N := ⟨0, hN_pos⟩
    refine ⟨Pi.single t₀ 1, isMixedStrategy_single t₀, hvp_mix,
      hmk_approx _ (isMixedStrategy_single t₀) fun d => isEmptyElim d.1⟩
  have : Nonempty ι := not_isEmpty_iff.1 hι
  set m : ℕ := Fintype.card (Deviation ι S) with hm_def
  have hm_pos : 0 < m := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨a₀⟩ := ‹∀ i, Nonempty (S i)› i₀
    exact Fintype.card_pos_iff.2 ⟨⟨i₀, (a₀, a₀)⟩⟩
  -- Case 1: early termination (`productCutOracle G (runState t).center = none` for some `t < N`).
  by_cases hearly : ∃ t : Fin N, productCutOracle G (runState t.val).center = none
  · obtain ⟨t₀, ht₀⟩ := hearly
    have hnn_c : 0 ≤ (runState t₀.val).center := by
      intro d
      by_contra hlt
      push Not at hlt
      have hne : ∃ d', (runState t₀.val).center d' < 0 := ⟨d, hlt⟩
      dsimp only [productCutOracle] at ht₀
      rw [dite_eq_left hne] at ht₀
      simp at ht₀
    have hv0 : productDeviationVec G (stationaryProfile (runState t₀.val).center) = 0 := by
      have hnotneg : ¬ ∃ d, (runState t₀.val).center d < 0 := by push Not; exact hnn_c
      dsimp only [productCutOracle] at ht₀
      rw [dite_eq_right hnotneg] at ht₀
      split_ifs at ht₀ with h1 h2
      exact h2
    refine ⟨Pi.single t₀ 1, isMixedStrategy_single t₀, hvp_mix,
      hmk_approx _ (isMixedStrategy_single t₀) fun d => ?_⟩
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
      visitedProfile, hnn_c, ↓reduceIte, hv0, Pi.zero_apply]
    linarith
  -- Case 2: every step `t < N` returns a nonzero cut. Prove the restricted dual `Q_N(4ε)` is empty.
  push Not at hearly
  have hQ_empty : ¬ ∃ y : Deviation ι S → ℝ,
      0 ≤ y ∧ (∑ d, y d ≤ 1) ∧
      ∀ t : Fin N, 0 ≤ (runState t.val).center → (∑ d, (runState t.val).center d ≤ 1) →
        4 * ε ≤ productDeviationVec G (stationaryProfile (runState t.val).center) ⬝ᵥ y := by
    rintro ⟨y₀, hy₀_nn, hy₀_sum, hy₀_cuts⟩
    let Qε : Set (Deviation ι S → ℝ) :=
      {y | 0 ≤ y ∧ (∑ d, y d ≤ 1) ∧
        ∀ t : Fin N, 0 ≤ (runState t.val).center → (∑ d, (runState t.val).center d ≤ 1) →
          ε ≤ productDeviationVec G (stationaryProfile (runState t.val).center) ⬝ᵥ y}
    set a₁ : ℝ := 6 * (m : ℝ)
    set a₂ : ℝ := 3 * (m : ℝ) * (2 * B + 1) / ε
    have ha₁_pos : 0 < a₁ := by positivity
    have ha₂_pos : 0 < a₂ := by positivity
    set r : ℝ := min (1 / a₁) (1 / a₂) with hr_def
    have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
    have hr_inv : 1 / r = max a₁ a₂ := by
      rcases le_total a₁ a₂ with hle | hle
      · have hinv : 1 / a₂ ≤ 1 / a₁ := one_div_le_one_div_of_le ha₁_pos hle
        rw [hr_def, min_eq_right hinv, max_eq_right hle, one_div_one_div]
      · have hinv : 1 / a₁ ≤ 1 / a₂ := one_div_le_one_div_of_le ha₂_pos hle
        rw [hr_def, min_eq_left hinv, max_eq_left hle, one_div_one_div]
    have hv_bound : ∀ (p : ∀ i, S i → ℝ), (∀ i, IsMixedStrategy (p i)) →
        ∀ d, |productDeviationVec G p d| ≤ 2 * B := fun p hp ⟨i, a, b⟩ => by
      have hp_le : p i a ≤ 1 := by
        calc p i a ≤ ∑ c, p i c := single_le_sum (fun c _ => (hp i).nonneg c) (mem_univ a)
          _ = 1 := (hp i).sum_eq_one
      have h1 := G.abs_deviationCost_le (fun j => (hp j).nonneg) (fun j => (hp j).sum_eq_one)
        (hcost i) a
      have h2 := G.abs_deviationCost_le (fun j => (hp j).nonneg) (fun j => (hp j).sum_eq_one)
        (hcost i) b
      rw [productDeviationVec_apply, abs_mul, abs_of_nonneg ((hp i).nonneg a)]
      calc p i a * |G.deviationCost p i a - G.deviationCost p i b|
          ≤ 1 * (|G.deviationCost p i a| + |G.deviationCost p i b|) :=
            mul_le_mul hp_le (abs_sub _ _) (abs_nonneg _) zero_le_one
        _ ≤ 2 * B := by linarith
    -- Fit a ball of radius `r` around `z := (1/2) • y₀ + (2*r) • 1` inside `Qε`.
    let z : Deviation ι S → ℝ := (1 / 2 : ℝ) • y₀ + (2 * r) • (fun _ => 1)
    have hz_ball : {y | (y - z) ⬝ᵥ (y - z) ≤ r ^ 2} ⊆ Qε := by
      intro y hy_ball
      have hw_le : ∀ d, |y d - z d| ≤ r := coord_abs_sub_le_of_dotProduct_le hr_pos hy_ball
      have hr1 : r ≤ 1 / a₁ := min_le_left _ _
      have hr2 : r ≤ 1 / a₂ := min_le_right _ _
      refine ⟨fun d => ?_, ?_, fun t ht_nn ht_sum => ?_⟩
      · have h1 : -r ≤ y d - z d := (abs_le.1 (hw_le d)).1
        have h2 : (0 : ℝ) ≤ y₀ d := hy₀_nn d
        have hz_d : z d = (1 / 2 : ℝ) * y₀ d + 2 * r := by simp [z]
        change (0 : ℝ) ≤ y d
        linarith
      · have hsum_w : ∑ d, (y d - z d) ≤ (m : ℝ) * r := by
          calc ∑ d, (y d - z d) ≤ ∑ _d : Deviation ι S, r :=
                sum_le_sum fun d _ => (abs_le.1 (hw_le d)).2
            _ = (m : ℝ) * r := by rw [sum_const, card_univ, nsmul_eq_mul, hm_def]
        have hsum_z : ∑ d, z d = (1 / 2 : ℝ) * ∑ d, y₀ d + 2 * (m : ℝ) * r := by
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, sum_add_distrib,
            ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hm_def]
          ring
        have h3mr : 3 * (m : ℝ) * r ≤ 1 / 2 := by
          have := (le_div_iff₀ ha₁_pos).1 hr1
          dsimp only [a₁] at this
          linarith
        have : ∑ d, y d = ∑ d, z d + ∑ d, (y d - z d) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun d _ => by ring
        linarith
      · set v := productDeviationVec G (stationaryProfile (runState t.val).center)
        have hv_b : ∀ d, |v d| ≤ 2 * B := hv_bound _ (stationaryProfile_isMixedStrategy ht_nn)
        have hpert : |v ⬝ᵥ (y - (1 / 2 : ℝ) • y₀)| ≤ 3 * (m : ℝ) * (2 * B) * r := by
          have hcoord (d : Deviation ι S) : |y d - (1 / 2 : ℝ) * y₀ d| ≤ 3 * r := by
            have h1 := hw_le d
            have h2 : y d - (1 / 2 : ℝ) * y₀ d = (y d - z d) + 2 * r := by
              simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]; ring
            rw [h2]
            calc |(y d - z d) + 2 * r| ≤ |y d - z d| + |2 * r| := abs_add_le _ _
              _ ≤ r + 2 * r := by rw [abs_of_pos (by positivity : 0 < 2 * r)]; linarith
              _ = 3 * r := by ring
          calc |v ⬝ᵥ (y - (1 / 2 : ℝ) • y₀)|
              = |∑ d, v d * (y d - (1 / 2 : ℝ) * y₀ d)| := by
                simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            _ ≤ ∑ d, |v d * (y d - (1 / 2 : ℝ) * y₀ d)| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _d : Deviation ι S, (2 * B) * (3 * r) := sum_le_sum fun d _ => by
                rw [abs_mul]
                exact mul_le_mul (hv_b d) (hcoord d) (abs_nonneg _) (by positivity)
            _ = 3 * (m : ℝ) * (2 * B) * r := by
                rw [sum_const, card_univ, nsmul_eq_mul, hm_def]; ring
        have h3mBr : 3 * (m : ℝ) * (2 * B) * r ≤ ε := by
          have hmul : r * a₂ ≤ 1 := (le_div_iff₀ ha₂_pos).1 hr2
          have hmul' : r * (3 * (m : ℝ) * (2 * B + 1)) ≤ ε := by
            have : r * (3 * (m : ℝ) * (2 * B + 1)) / ε ≤ 1 := by
              simpa only [a₂, mul_div_assoc] using hmul
            exact (div_le_one hε).1 this
          nlinarith
        have hdecomp : v ⬝ᵥ y = (1 / 2 : ℝ) * (v ⬝ᵥ y₀) + v ⬝ᵥ (y - (1 / 2 : ℝ) • y₀) := by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
        have hhy₀ := hy₀_cuts t ht_nn ht_sum
        have hlb := (abs_le.1 hpert).1
        linarith
    have hQ_ball : Qε ⊆ {y | y ⬝ᵥ y ≤ 1 ^ 2} := by
      intro y ⟨hy_nn, hy_sum, _⟩
      have hle := dotProduct_self_le_sq_sum_of_nonneg hy_nn
      have hsum_nn : 0 ≤ ∑ d, y d := sum_nonneg fun d _ => hy_nn d
      change y ⬝ᵥ y ≤ 1 ^ 2
      nlinarith
    -- Every step `t < N` issues a valid separating cut for `Qε`.
    have hcuts : ∀ t < N, ∃ a,
        productCutOracle G (runState t).center = some a ∧ a ≠ 0 ∧
        ∀ y ∈ Qε, a ⬝ᵥ y ≤ a ⬝ᵥ (runState t).center := by
      intro t ht
      set c := (runState t).center
      by_cases hneg : ∃ d, c d < 0
      · set d₀ := Classical.choose hneg
        exact ⟨-Pi.single d₀ 1, by dsimp only [productCutOracle]; rw [dite_eq_left hneg],
          neg_single_ne_zero d₀,
          fun y hy => neg_single_dotProduct_le (Classical.choose_spec hneg) hy.1⟩
      · have hc_nn : 0 ≤ c := fun d => not_lt.1 fun hlt => hneg ⟨d, hlt⟩
        by_cases hsum : 1 < ∑ d, c d
        · refine ⟨fun _ => 1,
            by dsimp only [productCutOracle]; rw [dite_eq_right hneg, ite_eq_left hsum],
            ?_, fun y hy => ?_⟩
          · intro h0
            obtain ⟨d₀⟩ := Fintype.card_pos_iff.1 hm_pos
            have := congrFun h0 d₀
            simp at this
          · simp only [dotProduct, one_mul]
            exact hy.2.1.trans hsum.le
        · have hc_sum : ∑ d, c d ≤ 1 := not_lt.1 hsum
          set v := productDeviationVec G (stationaryProfile c)
          have hv_ne : v ≠ 0 := fun hv0 => hearly ⟨t, ht⟩ <| by
            dsimp only [productCutOracle]
            rw [dite_eq_right hneg, ite_eq_right hsum, ite_eq_left hv0]
          refine ⟨-v, by
              dsimp only [productCutOracle]
              rw [dite_eq_right hneg, ite_eq_right hsum, ite_eq_right hv_ne],
            neg_ne_zero.2 hv_ne, fun y hy => ?_⟩
          have horth : v ⬝ᵥ c = 0 := dotProduct_productDeviationVec_stationaryProfile G hc_nn
          have hge : ε ≤ v ⬝ᵥ y := hy.2.2 ⟨t, ht⟩ hc_nn hc_sum
          rw [neg_dotProduct, neg_dotProduct, horth]
          linarith
    have hN' : 2 * (m : ℝ) * ((m : ℝ) + 1) * Real.log (1 / r) < N := by
      rwa [hr_inv]
    exact not_ball_subset_of_ellipsoid_cuts (r := r) (R := 1) hr_pos zero_lt_one hz_ball hQ_ball
      (by simpa only [one_pow, one_smul] using hcuts) hN'
  -- Extract the convex combination `α` from `hQ_empty` via Farkas' lemma.
  let validSteps : Finset (Fin N) :=
    univ.filter fun t => 0 ≤ (runState t.val).center ∧ ∑ d, (runState t.val).center d ≤ 1
  let A : Matrix (Deviation ι S ⊕ Unit ⊕ validSteps) (Deviation ι S) ℝ :=
    Matrix.of fun r d => match r with
      | Sum.inl d₀ => if d₀ = d then -1 else 0
      | Sum.inr (Sum.inl ()) => 1
      | Sum.inr (Sum.inr t) =>
          -productDeviationVec G (stationaryProfile (runState t.val.val).center) d
  let b : Deviation ι S ⊕ Unit ⊕ validSteps → ℝ :=
    Sum.elim 0 (Sum.elim (fun _ => 1) (fun _ => -(4 * ε)))
  have hinfeas : ¬ ∃ y, A *ᵥ y ≤ b := by
    rintro ⟨y, hy⟩
    refine hQ_empty ⟨y, fun d => ?_, ?_, fun t ht_nn ht_sum => ?_⟩
    · have hd := hy (Sum.inl d)
      simp only [A, b, mulVec, dotProduct, of_apply, Sum.elim_inl, Pi.zero_apply,
        ite_mul, neg_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte] at hd
      change (0 : ℝ) ≤ y d
      linarith
    · have h1 := hy (Sum.inr (Sum.inl ()))
      simpa only [A, b, mulVec, dotProduct, of_apply, Sum.elim_inr, Sum.elim_inl, one_mul] using h1
    · have ht_mem : t ∈ validSteps := mem_filter.2 ⟨mem_univ t, ht_nn, ht_sum⟩
      have ht := hy (Sum.inr (Sum.inr ⟨t, ht_mem⟩))
      simp only [A, b, mulVec, dotProduct, of_apply, Sum.elim_inr, neg_mul, sum_neg_distrib] at ht
      change 4 * ε ≤ ∑ d, productDeviationVec G (stationaryProfile (runState t.val).center) d * y d
      linarith
  obtain ⟨w, hw_nn, hwA, hwb⟩ := (Matrix.not_exists_mulVec_le_iff A b).1 hinfeas
  set lam : ℝ := w (Sum.inr (Sum.inl ()))
  set αRaw : Fin N → ℝ := fun t =>
    if ht : t ∈ validSteps then w (Sum.inr (Sum.inr ⟨t, ht⟩)) else 0
  have hlam_nn : 0 ≤ lam := hw_nn (Sum.inr (Sum.inl ()))
  have hαRaw_nn : ∀ t, 0 ≤ αRaw t := fun t => by
    dsimp only [αRaw]; split_ifs with ht
    · exact hw_nn _
    · exact le_rfl
  have hsum_α : ∑ t : validSteps, w (Sum.inr (Sum.inr t)) = ∑ t : Fin N, αRaw t := by
    have h1 : ∑ t : Fin N, αRaw t = ∑ t ∈ validSteps, αRaw t :=
      (sum_subset (subset_univ validSteps) fun t _ ht => by simp [αRaw, ht]).symm
    rw [h1, ← sum_coe_sort validSteps αRaw]
    exact sum_congr rfl fun t _ => by simp [αRaw, t.property]
  have hwb_eq : w ⬝ᵥ b = lam - (4 * ε) * ∑ t : Fin N, αRaw t := by
    simp only [dotProduct, Fintype.sum_sum_type, b, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      mul_zero, sum_const_zero, zero_add, Fintype.sum_unique, mul_one, mul_neg, sum_neg_distrib,
      ← sum_mul, lam, hsum_α]
    ring
  have hS_pos : 0 < ∑ t : Fin N, αRaw t := by
    rw [hwb_eq] at hwb
    nlinarith
  let α : Fin N → ℝ := (∑ t : Fin N, αRaw t)⁻¹ • αRaw
  have hα_mix : IsMixedStrategy α :=
    isMixedStrategy_iff.2 ⟨fun t => mul_nonneg (inv_nonneg.2 hS_pos.le) (hαRaw_nn t), by
      simp only [α, Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hS_pos.ne']⟩
  have hbound : ∀ d : Deviation ι S,
      ∑ t : Fin N, α t * productDeviationVec G (visitedProfile t) d ≤ 4 * ε := by
    intro d
    have hcol := congrFun hwA d
    simp only [A, vecMul, dotProduct, of_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      mul_ite, mul_neg, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, sum_neg_distrib,
      Pi.zero_apply] at hcol
    have hsum_v : ∑ t : validSteps,
        w (Sum.inr (Sum.inr t)) *
          productDeviationVec G (stationaryProfile (runState t.val.val).center) d =
        ∑ t : Fin N, αRaw t * productDeviationVec G (visitedProfile t) d := by
      have h1 : ∑ t : Fin N, αRaw t * productDeviationVec G (visitedProfile t) d =
          ∑ t ∈ validSteps, αRaw t * productDeviationVec G (visitedProfile t) d :=
        (sum_subset (subset_univ validSteps) fun t _ ht => by simp [αRaw, ht]).symm
      rw [h1, ← sum_coe_sort validSteps]
      refine sum_congr rfl fun t _ => ?_
      have ht_nn : 0 ≤ (runState t.val.val).center := (mem_filter.1 t.property).2.1
      simp [αRaw, t.property, visitedProfile, ht_nn]
    have hraw_le : ∑ t : Fin N, αRaw t * productDeviationVec G (visitedProfile t) d ≤ lam := by
      rw [← hsum_v]
      have hu_nn : (0 : ℝ) ≤ w (Sum.inl d) := hw_nn (Sum.inl d)
      dsimp only [lam]
      linarith
    have hlam_lt : lam < (4 * ε) * ∑ t : Fin N, αRaw t := by
      rw [hwb_eq] at hwb; linarith
    have hsum_αv : ∑ t : Fin N, α t * productDeviationVec G (visitedProfile t) d =
        (∑ t : Fin N, αRaw t)⁻¹ *
          ∑ t : Fin N, αRaw t * productDeviationVec G (visitedProfile t) d := by
      rw [mul_sum]
      exact sum_congr rfl fun t _ => by simp [α, mul_assoc]
    rw [hsum_αv]
    calc (∑ t : Fin N, αRaw t)⁻¹ * ∑ t : Fin N, αRaw t * productDeviationVec G (visitedProfile t) d
        ≤ (∑ t : Fin N, αRaw t)⁻¹ * ((4 * ε) * ∑ t : Fin N, αRaw t) :=
          mul_le_mul_of_nonneg_left (hraw_le.trans hlam_lt.le) (inv_nonneg.2 hS_pos.le)
      _ = 4 * ε := by rw [mul_left_comm, inv_mul_cancel₀ hS_pos.ne', mul_one]
  exact ⟨α, hα_mix, hvp_mix, hmk_approx α hα_mix hbound⟩

/-- Initial Cramer ball radius for exact derandomized Ellipsoid Against Hope on a game with
`m = Fintype.card (Deviation ι S)` deviations and integer costs bounded by `B`. -/
def exactCramerRadius (m B : ℕ) : ℝ :=
  2 * (m : ℝ) * ((m ! : ℝ) * ((max 1 (2 * B) : ℕ) : ℝ) ^ m) + 1

/-- Inner perturbation ball radius for exact derandomized Ellipsoid Against Hope. -/
noncomputable def exactInnerRadius (m B : ℕ) : ℝ :=
  1 / (3 * (m : ℝ) * ((max 1 (2 * B) : ℕ) : ℝ))

/-- **Exact Ellipsoid Against Hope with conditional-expectation derandomization**
(exact-arithmetic iteration/oracle step of [Papadimitriou2007], Theorem 2.6, pp. 48–49, with
Jiang and Leyton-Brown's 2015 pure-profile derandomization; finite-precision machine complexity
remains open under #7789):

For any finite game `G : CostGame ι S` with integer costs bounded in absolute value by `B : ℕ`,
let `m = Fintype.card (Deviation ι S)` and `R = exactCramerRadius m B`, `r = exactInnerRadius m B`.
Running `Cslib.Algorithms.Ellipsoid.run (derandomizedCutOracle G) (R² • 1) 0` for any
`N > 2 m (m + 1) ln (R / r)` steps (which is `O(m³ log(m (B + 1)))`) yields an **exact** (`ε = 0`)
correlated equilibrium `σ` of `G` supported entirely on the visited derandomized pure profiles
`derandomizeProfile G c_t (stationaryProfile c_t)` (for steps `t < N` with `0 ≤ c_t`), with
support cardinality at most `min N (m + 1)`. -/
theorem ellipsoidAgainstHope_exact (G : CostGame ι S) {B : ℕ}
    (hcost : ∃ costInt : ι → (∀ i, S i) → ℤ,
      (∀ i s, G.cost i s = costInt i s) ∧ (∀ i s, |costInt i s| ≤ B))
    {N : ℕ}
    (hN : 2 * (Fintype.card (Deviation ι S) : ℝ) *
        ((Fintype.card (Deviation ι S) : ℝ) + 1) *
        Real.log (exactCramerRadius (Fintype.card (Deviation ι S)) B /
          exactInnerRadius (Fintype.card (Deviation ι S)) B) < N) :
    let m := Fintype.card (Deviation ι S)
    let R := exactCramerRadius m B
    let runState := Cslib.Algorithms.Ellipsoid.run (derandomizedCutOracle G) ((R ^ 2) • 1) 0
    let visitedPure : Fin N → (∀ i, S i) := fun t =>
      open Classical in
      if 0 ≤ (runState t.val).center then
        derandomizeProfile G (runState t.val).center (stationaryProfile (runState t.val).center)
      else
        fun i => Classical.arbitrary (S i)
    ∃ σ : Convexity.StdSimplex ℝ (∀ i, S i),
      G.IsCorrelatedEquilibrium σ ∧
      (∀ s ∈ σ.weights.support, ∃ t : Fin N, s = visitedPure t) ∧
      σ.weights.support.card ≤ min N (m + 1) := by
  classical
  intro m R runState visitedPure
  obtain ⟨costInt, hcost_eq, hcost_le⟩ := hcost
  -- Handle empty player set (`m = 0`).
  by_cases hι : IsEmpty ι
  · have hm0 : m = 0 := by simp [m]
    have hN_pos : 0 < N := by
      change 2 * (m : ℝ) * ((m : ℝ) + 1) * Real.log (R / exactInnerRadius m B) < N at hN
      rw [hm0] at hN
      simp only [Nat.cast_zero, mul_zero, zero_mul] at hN
      exact_mod_cast hN
    let t₀ : Fin N := ⟨0, hN_pos⟩
    let σ := Convexity.StdSimplex.single (R := ℝ) (visitedPure t₀)
    refine ⟨σ, fun i => isEmptyElim i, fun s hs => ?_, ?_⟩
    · rw [Convexity.StdSimplex.weights_single, Finsupp.support_single _ one_ne_zero,
        mem_singleton] at hs
      exact ⟨t₀, hs⟩
    · rw [Convexity.StdSimplex.weights_single, Finsupp.support_single _ one_ne_zero,
        card_singleton]
      exact le_min hN_pos (Nat.succ_le_succ (Nat.zero_le m))
  have : Nonempty ι := not_isEmpty_iff.1 hι
  have hm_pos : 0 < m := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨a₀⟩ := ‹∀ i, Nonempty (S i)› i₀
    exact Fintype.card_pos_iff.2 ⟨⟨i₀, (a₀, a₀)⟩⟩
  set H : ℕ := max 1 (2 * B) with hH_def
  have hH_ge : 1 ≤ H := le_max_left 1 (2 * B)
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH_ge
  have hm_pos_real : (0 : ℝ) < m := by exact_mod_cast hm_pos
  set r : ℝ := exactInnerRadius m B with hr_def
  have hr_eq : r = 1 / (3 * (m : ℝ) * (H : ℝ)) := by
    rw [hr_def, exactInnerRadius, ← hH_def]
  have hr_pos : 0 < r := by
    rw [hr_eq]
    positivity
  have hR_eq : R = 2 * (m : ℝ) * ((m ! : ℝ) * (H : ℝ) ^ m) + 1 := by
    rw [show R = exactCramerRadius m B from rfl, exactCramerRadius, ← hH_def]
  have hR_pos : 0 < R := by
    rw [hR_eq]
    positivity
  -- Helper: sparsifying a CE supported on `visitedPure` to size `≤ min N (m + 1)`.
  have hfinish : ∀ σ₀ : Convexity.StdSimplex ℝ (∀ i, S i),
      G.IsCorrelatedEquilibrium σ₀ →
      (∀ s ∈ σ₀.weights.support, ∃ t : Fin N, s = visitedPure t) →
      ∃ σ : Convexity.StdSimplex ℝ (∀ i, S i),
        G.IsCorrelatedEquilibrium σ ∧
        (∀ s ∈ σ.weights.support, ∃ t : Fin N, s = visitedPure t) ∧
        σ.weights.support.card ≤ min N (m + 1) := by
    intro σ₀ hσ₀ hsupp₀
    obtain ⟨σ, hσ, hsub, hcard_m⟩ :=
      exists_isCorrelatedEquilibrium_support_subset_and_card_le G hσ₀
    have hsupp : ∀ s ∈ σ.weights.support, ∃ t : Fin N, s = visitedPure t :=
      fun s hs => hsupp₀ s (hsub hs)
    have hcard_N : σ.weights.support.card ≤ N := by
      have hsub_img : σ.weights.support ⊆ univ.image visitedPure := fun s hs => by
        obtain ⟨t, rfl⟩ := hsupp s hs
        exact mem_image_of_mem _ (mem_univ t)
      exact (card_le_card hsub_img).trans (card_image_le.trans (by simp))
    exact ⟨σ, hσ, hsupp, le_min hcard_N hcard_m⟩
  -- Case 1: early termination (`derandomizedCutOracle G (runState t).center = none`).
  by_cases hearly : ∃ t : Fin N, derandomizedCutOracle G (runState t.val).center = none
  · obtain ⟨t₀, ht₀⟩ := hearly
    have hnn_c : 0 ≤ (runState t₀.val).center := by
      intro d
      by_contra hlt
      push Not at hlt
      have hne : ∃ d', (runState t₀.val).center d' < 0 := ⟨d, hlt⟩
      dsimp only [derandomizedCutOracle] at ht₀
      rw [dite_eq_left hne] at ht₀
      simp at ht₀
    have hnotneg : ¬ ∃ d, (runState t₀.val).center d < 0 := by push Not; exact hnn_c
    have hu0 : (fun d => ceMatrix G d (visitedPure t₀)) = 0 := by
      dsimp only [derandomizedCutOracle] at ht₀
      rw [dite_eq_right hnotneg] at ht₀
      simp only [visitedPure, hnn_c, ↓reduceIte]
      split_ifs at ht₀ with h0
      exact h0
    let σ₀ := Convexity.StdSimplex.single (R := ℝ) (visitedPure t₀)
    have hσ₀_ce : G.IsCorrelatedEquilibrium σ₀ := by
      rw [isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero]
      intro d
      have hmul : (ceMatrix G *ᵥ fun s => σ₀.weights s) d = ceMatrix G d (visitedPure t₀) := by
        simp [σ₀, mulVec, dotProduct, Convexity.StdSimplex.weights_single, Finsupp.single_apply]
      rw [hmul, congrFun hu0 d, Pi.zero_apply]
    refine hfinish σ₀ hσ₀_ce fun s hs => ?_
    rw [Convexity.StdSimplex.weights_single, Finsupp.support_single _ one_ne_zero,
      mem_singleton] at hs
    exact ⟨t₀, hs⟩
  -- Case 2: every step `t < N` returns a nonzero cut. Prove the integer dual polyhedron is empty.
  push Not at hearly
  let validSteps : Finset (Fin N) := univ.filter fun t => 0 ≤ (runState t.val).center
  let ceInt : Deviation ι S → (∀ i, S i) → ℤ := fun ⟨i, a, b⟩ s =>
    if s i = a then costInt i s - costInt i (update s i b) else 0
  have hceInt_cast (d : Deviation ι S) (s : ∀ i, S i) : (ceInt d s : ℝ) = ceMatrix G d s := by
    rcases d with ⟨i, a, b⟩
    simp only [ceInt, ceMatrix_apply]
    split_ifs <;> simp [hcost_eq]
  have hceInt_le (d : Deviation ι S) (s : ∀ i, S i) : |ceInt d s| ≤ (H : ℤ) := by
    rcases d with ⟨i, a, b⟩
    simp only [ceInt]
    split_ifs
    · calc |costInt i s - costInt i (update s i b)|
          ≤ |costInt i s| + |costInt i (update s i b)| := abs_sub _ _
        _ ≤ (B : ℤ) + B := add_le_add (hcost_le _ _) (hcost_le _ _)
        _ = (2 * B : ℕ) := by push_cast; ring
        _ ≤ (H : ℤ) := by exact_mod_cast le_max_right 1 (2 * B)
    · simp
  let U : Matrix validSteps (Deviation ι S) ℤ :=
    Matrix.of fun t d => ceInt d (visitedPure t.val)
  have hQ_empty : ¬ ∃ y : Deviation ι S → ℝ,
      0 ≤ y ∧ ∀ t : validSteps, 1 ≤ (U.map (Int.cast : ℤ → ℝ) *ᵥ y) t := by
    rintro ⟨y₀, hy₀_nn, hy₀_ge⟩
    -- Pass to a Cramer-bounded vertex `y*` with `y* d ≤ m! * H^m`.
    obtain ⟨yStar, hyStar_nn, hyStar_ge, hyStar_le⟩ :=
      exists_bounded_solution_of_int_ge_one hH_ge (fun t d => hceInt_le d _) hy₀_nn hy₀_ge
    let Q : Set (Deviation ι S → ℝ) :=
      {y | 0 ≤ y ∧ (∀ t : validSteps, 1 ≤ (U.map (Int.cast : ℤ → ℝ) *ᵥ y) t) ∧ y ⬝ᵥ y ≤ R ^ 2}
    let z : Deviation ι S → ℝ := (2 : ℝ) • yStar + (2 * r) • (fun _ => 1)
    have h3mHr : 3 * (m : ℝ) * (H : ℝ) * r = 1 := by
      rw [hr_eq]
      field_simp [hm_pos_real.ne', hH_pos.ne']
    have hz_ball : {y | (y - z) ⬝ᵥ (y - z) ≤ r ^ 2} ⊆ Q := by
      intro y hy_ball
      have hw_le : ∀ d, |y d - z d| ≤ r := coord_abs_sub_le_of_dotProduct_le hr_pos hy_ball
      refine ⟨fun d => ?_, fun t => ?_, ?_⟩
      · have h1 : -r ≤ y d - z d := (abs_le.1 (hw_le d)).1
        have h2 : (0 : ℝ) ≤ yStar d := hyStar_nn d
        have hz_d : z d = 2 * yStar d + 2 * r := by simp [z]
        change (0 : ℝ) ≤ y d
        linarith
      · set u : Deviation ι S → ℝ := fun d => (U t d : ℝ)
        have hu_b : ∀ d, |u d| ≤ (H : ℝ) := fun d => by
          change |((ceInt d (visitedPure t.val) : ℤ) : ℝ)| ≤ (H : ℝ)
          exact_mod_cast hceInt_le d (visitedPure t.val)
        have hpert : |u ⬝ᵥ (y - (2 : ℝ) • yStar)| ≤ 3 * (m : ℝ) * (H : ℝ) * r := by
          have hcoord (d : Deviation ι S) : |y d - 2 * yStar d| ≤ 3 * r := by
            have h1 := hw_le d
            have h2 : y d - 2 * yStar d = (y d - z d) + 2 * r := by
              simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]; ring
            rw [h2]
            calc |(y d - z d) + 2 * r| ≤ |y d - z d| + |2 * r| := abs_add_le _ _
              _ ≤ r + 2 * r := by rw [abs_of_pos (by positivity : 0 < 2 * r)]; linarith
              _ = 3 * r := by ring
          calc |u ⬝ᵥ (y - (2 : ℝ) • yStar)|
              = |∑ d, u d * (y d - 2 * yStar d)| := by
                simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            _ ≤ ∑ d, |u d * (y d - 2 * yStar d)| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _d : Deviation ι S, (H : ℝ) * (3 * r) := sum_le_sum fun d _ => by
                rw [abs_mul]
                exact mul_le_mul (hu_b d) (hcoord d) (abs_nonneg _) hH_pos.le
            _ = 3 * (m : ℝ) * (H : ℝ) * r := by
                rw [sum_const, card_univ, nsmul_eq_mul]; ring
        have hdecomp : (U.map (Int.cast : ℤ → ℝ) *ᵥ y) t =
            2 * (U.map (Int.cast : ℤ → ℝ) *ᵥ yStar) t + u ⬝ᵥ (y - (2 : ℝ) • yStar) := by
          change u ⬝ᵥ y = 2 * (u ⬝ᵥ yStar) + u ⬝ᵥ (y - (2 : ℝ) • yStar)
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
        have hlb := (abs_le.1 hpert).1
        have hyStar_t : 1 ≤ (U.map (Int.cast : ℤ → ℝ) *ᵥ yStar) t := hyStar_ge t
        linarith [hyStar_t, h3mHr]
      · -- Bound `y ⬝ᵥ y ≤ R ^ 2`.
        set R₀ : ℝ := (m ! : ℝ) * (H : ℝ) ^ m
        have h3mr_le : 3 * (m : ℝ) * r ≤ 1 := by
          have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge
          nlinarith [mul_nonneg (Nat.cast_nonneg m) hr_pos.le]
        have hy_coord (d : Deviation ι S) : 0 ≤ y d ∧ y d ≤ 2 * R₀ + 3 * r := by
          have h1 := abs_le.1 (hw_le d)
          have h2 : yStar d ≤ R₀ := by
            have hraw := hyStar_le d
            simpa only [Nat.cast_mul, Nat.cast_pow, R₀] using hraw
          have hz_d : z d = 2 * yStar d + 2 * r := by simp [z]
          have hy_nn_d : (0 : ℝ) ≤ yStar d := hyStar_nn d
          exact ⟨by linarith, by linarith⟩
        have hsum_y : ∑ d, y d ≤ R := by
          calc ∑ d, y d ≤ ∑ _d : Deviation ι S, (2 * R₀ + 3 * r) :=
                sum_le_sum fun d _ => (hy_coord d).2
            _ = 2 * (m : ℝ) * R₀ + 3 * (m : ℝ) * r := by
                rw [sum_const, card_univ, nsmul_eq_mul]; ring
            _ ≤ 2 * (m : ℝ) * R₀ + 1 := by linarith
            _ = R := by rw [hR_eq]
        have hsq_le := dotProduct_self_le_sq_sum_of_nonneg (fun d => (hy_coord d).1)
        have hsum_nn : 0 ≤ ∑ d, y d := sum_nonneg fun d _ => (hy_coord d).1
        nlinarith
    have hcuts : ∀ t < N, ∃ a,
        derandomizedCutOracle G (runState t).center = some a ∧ a ≠ 0 ∧
        ∀ y ∈ Q, a ⬝ᵥ y ≤ a ⬝ᵥ (runState t).center := by
      intro t ht
      set c := (runState t).center
      by_cases hneg : ∃ d, c d < 0
      · set d₀ := Classical.choose hneg
        exact ⟨-Pi.single d₀ 1, by dsimp only [derandomizedCutOracle]; rw [dite_eq_left hneg],
          neg_single_ne_zero d₀,
          fun y hy => neg_single_dotProduct_le (Classical.choose_spec hneg) hy.1⟩
      · have hc_nn : 0 ≤ c := fun d => not_lt.1 fun hlt => hneg ⟨d, hlt⟩
        set s := derandomizeProfile G c (stationaryProfile c)
        set u : Deviation ι S → ℝ := fun d => ceMatrix G d s
        have hu_ne : u ≠ 0 := fun hu0 => hearly ⟨t, ht⟩ <| by
          dsimp only [derandomizedCutOracle]
          rw [dite_eq_right hneg, ite_eq_left hu0]
        refine ⟨-u, by
            dsimp only [derandomizedCutOracle]
            rw [dite_eq_right hneg, ite_eq_right hu_ne],
          neg_ne_zero.2 hu_ne, fun y hy => ?_⟩
        have hderand : u ⬝ᵥ c ≤ 0 := by
          have := derandomizeProfile_stationaryProfile_nonpos G hc_nn
          simpa only [u, s, vecMul, dotProduct, mul_comm] using this
        have ht_mem : ⟨t, ht⟩ ∈ validSteps := mem_filter.2 ⟨mem_univ _, hc_nn⟩
        have hy_ge : 1 ≤ u ⬝ᵥ y := by
          have hrow := hy.2.1 ⟨⟨t, ht⟩, ht_mem⟩
          have hvp_eq : visitedPure ⟨t, ht⟩ = s := by
            dsimp only [visitedPure]
            exact ite_eq_left hc_nn
          simpa only [U, map_apply, of_apply, mulVec, dotProduct, hceInt_cast, hvp_eq, u] using hrow
        rw [neg_dotProduct, neg_dotProduct]
        linarith
    exact not_ball_subset_of_ellipsoid_cuts hr_pos hR_pos hz_ball (fun y hy => hy.2.2) hcuts hN
  -- Dual infeasibility on `validSteps` yields an exact CE supported on `validSteps` via Farkas.
  have hprimal : ∃ x : validSteps → ℝ, 0 ≤ x ∧ ∑ t, x t = 1 ∧
      (U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ x ≤ 0 := by
    rw [exists_prob_mulVec_le_zero_iff]
    rintro ⟨y, hy0, hy1⟩
    refine hQ_empty ⟨y, hy0, fun t => ?_⟩
    simpa [vecMul_transpose] using hy1 t
  obtain ⟨x, hx0, hx1, hUx⟩ := hprimal
  -- Push the distribution `x` forward along `visitedPure` onto pure profiles `∀ i, S i`.
  let w : (∀ i, S i) → ℝ := fun s =>
    ∑ t : validSteps, if visitedPure t.val = s then x t else 0
  have hw_nn : 0 ≤ w := fun s =>
    sum_nonneg fun t _ => by split_ifs <;> [exact hx0 t; exact le_rfl]
  have hw_sum : ∑ s : (∀ i, S i), w s = 1 := by
    simp only [w]
    rw [sum_comm]
    calc ∑ t : validSteps, ∑ s : (∀ i, S i), (if visitedPure t.val = s then x t else 0)
        = ∑ t : validSteps, x t := sum_congr rfl fun t _ => by simp
      _ = 1 := hx1
  let σ₀ := stdSimplexOfFun w hw_nn hw_sum
  have hσ₀_ce : G.IsCorrelatedEquilibrium σ₀ := by
    rw [isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero]
    intro d
    have hmul : (ceMatrix G *ᵥ fun s => σ₀.weights s) d =
        ((U.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ x) d := by
      simp only [σ₀, stdSimplexOfFun_weights, w, mulVec, dotProduct, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      simp [U, hceInt_cast]
    rw [hmul]
    exact hUx d
  refine hfinish σ₀ hσ₀_ce fun s hs => ?_
  rw [Finsupp.mem_support_iff, stdSimplexOfFun_weights] at hs
  by_contra hnot
  push Not at hnot
  apply hs
  exact sum_eq_zero fun t _ => ite_eq_right (fun heq => hnot t.val heq.symm)

/-- **Polynomial iteration-count upper bound**: for `m ≥ 1` deviations and integer costs bounded by
`B`, the exact-arithmetic iteration threshold `2 m (m + 1) ln (R / r)` is bounded by
`2 m (m + 1) ((m + 2) * ln (m * max 1 (2 * B) + 1) + ln 9)`, i.e., `O(m³ log(m (B + 1)))`. -/
theorem exactCramerRadius_div_exactInnerRadius_log_le {m B : ℕ} (hm : 1 ≤ m) :
    Real.log (exactCramerRadius m B / exactInnerRadius m B) ≤
      ((m : ℝ) + 2) * Real.log ((m : ℝ) * ((max 1 (2 * B) : ℕ) : ℝ) + 1) + Real.log 9 := by
  set H : ℕ := max 1 (2 * B) with hH_def
  have hH1 : 1 ≤ H := le_max_left 1 (2 * B)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH1
  set M : ℝ := (m : ℝ) * (H : ℝ) + 1 with hM_def
  have hM_ge : (2 : ℝ) ≤ M := by
    have : (1 : ℝ) ≤ (m : ℝ) * (H : ℝ) := by exact_mod_cast Nat.mul_le_mul hm hH1
    linarith
  have hM_pos : 0 < M := by linarith
  have hfac : (m ! : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hpow : (m ! : ℝ) * (H : ℝ) ^ m ≤ M ^ m := by
    calc (m ! : ℝ) * (H : ℝ) ^ m ≤ (m : ℝ) ^ m * (H : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = ((m : ℝ) * (H : ℝ)) ^ m := (mul_pow _ _ _).symm
      _ ≤ M ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
  have hR_le : exactCramerRadius m B ≤ 3 * M ^ (m + 1) := by
    rw [exactCramerRadius, ← hH_def]
    have h1 : (1 : ℝ) ≤ M ^ (m + 1) := one_le_pow₀ (by linarith)
    have h2 : (m : ℝ) ≤ M := by
      have : (m : ℝ) ≤ (m : ℝ) * (H : ℝ) := le_mul_of_one_le_right hm_pos.le (by exact_mod_cast hH1)
      linarith
    calc 2 * (m : ℝ) * ((m ! : ℝ) * (H : ℝ) ^ m) + 1
        ≤ 2 * M * M ^ m + M ^ (m + 1) := by
          have := mul_le_mul h2 hpow (by positivity) hM_pos.le
          linarith
      _ = 3 * M ^ (m + 1) := by rw [pow_succ']; ring
  have hratio : exactCramerRadius m B / exactInnerRadius m B ≤ 9 * M ^ (m + 2) := by
    have hr_eq : exactCramerRadius m B / exactInnerRadius m B =
        exactCramerRadius m B * (3 * (m : ℝ) * (H : ℝ)) := by
      rw [exactInnerRadius, ← hH_def]
      field_simp [hm_pos.ne', hH_pos.ne']
    rw [hr_eq]
    calc exactCramerRadius m B * (3 * (m : ℝ) * (H : ℝ))
        ≤ (3 * M ^ (m + 1)) * (3 * M) := by
          refine mul_le_mul hR_le (by linarith) (by positivity) (by positivity)
      _ = 9 * M ^ (m + 2) := by rw [pow_succ]; ring
  have hpos_ratio : 0 < exactCramerRadius m B / exactInnerRadius m B := by
    rw [exactCramerRadius, exactInnerRadius, ← hH_def]; positivity
  calc Real.log (exactCramerRadius m B / exactInnerRadius m B)
      ≤ Real.log (9 * M ^ (m + 2)) := Real.log_le_log hpos_ratio hratio
    _ = Real.log 9 + ((m + 2 : ℕ) : ℝ) * Real.log M := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    _ = ((m : ℝ) + 2) * Real.log M + Real.log 9 := by push_cast; ring

end EllipsoidAgainstHope

end Cslib.GameTheory.Succinct
