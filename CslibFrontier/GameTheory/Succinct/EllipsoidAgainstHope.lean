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
import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Stochastic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
import Mathlib.LinearAlgebra.Matrix.Rank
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
  exact sum_congr rfl fun i _ => by rw [Fintype.card_prod, sq]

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
  rw [ceMatrix]; rfl

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- Row `⟨i, (a, b)⟩` of `ceMatrix G *ᵥ σ.weights` is player `i`'s expected regret for playing `b`
on the event that `i` is recommended `a`. -/
private theorem ceMatrix_mulVec_weights_apply (G : CostGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι) (a b : S i) :
    (ceMatrix G *ᵥ fun s => σ.weights s) ⟨i, (a, b)⟩ =
      σ.weights.sum (fun s w => w * if s i = a then G.cost i s else 0) -
        σ.weights.sum (fun s w => w * if s i = a then G.cost i (update s i b) else 0) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp only [mulVec, dotProduct, ceMatrix_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by split_ifs <;> ring

/-- **Matrix form of correlated equilibrium** ([Papadimitriou2007], Section 2.7, eq. (CE), p. 46):
a distribution `σ` is a correlated equilibrium of `G` iff `ceMatrix G *ᵥ σ.weights ≤ 0`. -/
theorem isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero (G : CostGame ι S)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) :
    G.IsCorrelatedEquilibrium σ ↔ ceMatrix G *ᵥ (fun s => σ.weights s) ≤ 0 := by
  simp only [CostGame.isCorrelatedEquilibrium_iff, Pi.le_def, Sigma.forall, Prod.forall,
    ceMatrix_mulVec_weights_apply, Pi.zero_apply, sub_nonpos]

/-- If every row of `ceMatrix G *ᵥ σ.weights` is at most `ε`, then `σ` is a
`(Fintype.card (S i) * ε)`-approximate correlated equilibrium. -/
private theorem isApproxCorrelatedEquilibrium_of_ceMatrix_mulVec_le {G : CostGame ι S}
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} {ε : ℝ}
    (h : ∀ d, (ceMatrix G *ᵥ fun s => σ.weights s) d ≤ ε) :
    G.IsApproxCorrelatedEquilibrium (fun i => (Fintype.card (S i) : ℝ) * ε) σ := by
  rw [CostGame.isApproxCorrelatedEquilibrium_iff]
  intro i δ
  have hsum := sum_le_sum fun a (_ : a ∈ univ) => h ⟨i, (a, δ a)⟩
  simp only [ceMatrix_mulVec_weights_apply, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul] at hsum
  linarith

/-- **Farkas duality for correlated equilibria** ([Papadimitriou2007], Section 2.7.2): a finite game
`G` has a correlated equilibrium iff there is no nonnegative dual vector `y : Deviation ι S → ℝ`
satisfying `1 ≤ (y ᵥ* ceMatrix G) s` for every pure strategy profile `s`. -/
theorem exists_isCorrelatedEquilibrium_iff_not_exists_dual (G : CostGame ι S) :
    (∃ σ : Convexity.StdSimplex ℝ (∀ i, S i), G.IsCorrelatedEquilibrium σ) ↔
      ¬ ∃ y : Deviation ι S → ℝ, 0 ≤ y ∧ ∀ s : ∀ i, S i, 1 ≤ (y ᵥ* ceMatrix G) s := by
  rw [← Matrix.exists_prob_mulVec_le_zero_iff (ceMatrix G)]
  refine ⟨fun ⟨σ, hσ⟩ => ⟨_, σ.weights_nonneg, σ.total_of_fintype,
      (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero G σ).1 hσ⟩,
    fun ⟨x, hx0, hx1, hAx⟩ => ⟨Convexity.StdSimplex.ofFintype x hx0 hx1,
      (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero G _).2
        (by simpa [Convexity.StdSimplex.weights_ofFintype] using hAx)⟩⟩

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
    conv_lhs => rw [← Sum.elim_comp_inl_inr z]
    simp only [M, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, one_mulVec,
      Function.comp_apply]
    rfl
  have hMz_inr (z : (∀ i, S i) ⊕ Deviation ι S → ℝ) :
      (M *ᵥ z) (Sum.inr ()) = ∑ s : (∀ i, S i), z (Sum.inl s) := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr z, show M = _ from rfl, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inr, zero_mulVec, add_zero, mulVec, dotProduct, of_apply, one_mul,
      Sum.elim_inl, Function.comp_apply]
  have hAx₀ := (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero G σ₀).1 hσ₀
  let z₀ : (∀ i, S i) ⊕ Deviation ι S → ℝ :=
    Sum.elim (fun s => σ₀.weights s) (-(ceMatrix G *ᵥ fun s => σ₀.weights s))
  obtain ⟨z, hz_nn, hMz, hz_supp, hz_basic⟩ :=
    Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero
      (x := z₀) (b := b) (A := M)
      (fun | .inl s => σ₀.weights_nonneg s | .inr d => neg_nonneg.2 (hAx₀ d))
      (funext fun
        | .inl d => by
          rw [hMz_inl]
          simp only [z₀, b, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply, add_neg_cancel]
        | .inr () => by rw [hMz_inr]; exact σ₀.total_of_fintype)
  have hx_sum : ∑ s, z (Sum.inl s) = 1 := by
    simpa only [hMz_inr, b, Sum.elim_inr] using congrFun hMz (Sum.inr ())
  let σ : Convexity.StdSimplex ℝ (∀ i, S i) :=
    Convexity.StdSimplex.ofFintype (fun s => z (Sum.inl s)) (fun s => hz_nn (Sum.inl s)) hx_sum
  refine ⟨σ, (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero G σ).2 fun d => ?_,
    fun s hs => Finsupp.mem_support_iff.2 fun h0 => Finsupp.mem_support_iff.1 hs (by
      rw [Convexity.StdSimplex.weights_ofFintype]; exact hz_supp (Sum.inl s) h0), ?_⟩
  · have h0 := congrFun hMz (Sum.inl d)
    rw [hMz_inl] at h0
    simp only [σ, Convexity.StdSimplex.weights_ofFintype, Pi.zero_apply]
    linarith [show 0 ≤ z (Sum.inr d) from hz_nn (Sum.inr d), show b (Sum.inl d) = 0 from rfl]
  · have h := Matrix.card_support_le_of_forall_mulVec_eq_zero hz_basic
    rw [Fintype.card_sum, Fintype.card_unit] at h
    exact (card_le_card_of_injOn Sum.inl (fun s hs => by
      simp only [σ, mem_coe, Convexity.StdSimplex.weights_ofFintype, Finsupp.mem_support_iff,
        mem_filter, mem_univ, true_and] at hs ⊢
      exact hs) Sum.inl_injective.injOn).trans h

end MatrixCharacterization

/-! ### 2. Papadimitriou's stationary product oracle -/

section StationaryOracle

variable {ι : Type*} {S : ι → Type*} [∀ i, Fintype (S i)]

/-- Normalization denominator `1 + ∑ a b, y ⟨i, (a, b)⟩` used to turn player `i`'s slice of a
nonnegative dual vector `y` into a row-stochastic matrix. -/
private def dualScale (y : Deviation ι S → ℝ) (i : ι) : ℝ :=
  1 + ∑ a : S i, ∑ b : S i, y ⟨i, (a, b)⟩

private theorem dualScale_pos {y : Deviation ι S → ℝ} (hy : 0 ≤ y) (i : ι) :
    0 < dualScale y i :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hy _)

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
    split_ifs
    · rw [sub_nonneg, div_le_one hK]
      have h1 : ∑ c ∈ univ.erase a, y ⟨i, (a, c)⟩ ≤ ∑ c : S i, y ⟨i, (a, c)⟩ :=
        sum_le_univ_sum_of_nonneg fun c => hy _
      have h2 : ∑ c : S i, y ⟨i, (a, c)⟩ ≤ ∑ a' : S i, ∑ c : S i, y ⟨i, (a', c)⟩ :=
        single_le_sum (fun a' _ => sum_nonneg fun c _ => hy ⟨i, (a', c)⟩) (mem_univ a)
      linarith [show dualScale y i = 1 + ∑ a' : S i, ∑ c : S i, y ⟨i, (a', c)⟩ from rfl]
    · exact div_nonneg (hy _) hK.le
  · rw [← add_sum_erase univ _ (mem_univ a),
      sum_congr rfl (g := fun b => y ⟨i, (a, b)⟩ / dualScale y i) fun b hb => by
        simp [dualTransitionMatrix, (ne_of_mem_erase hb).symm], ← sum_div]
    simp [dualTransitionMatrix]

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
  have hK : 0 < dualScale y i := dualScale_pos hy i
  have hstat :=
    congrFun (Matrix.stationaryVec_vecMul (dualTransitionMatrix_mem_rowStochastic hy i)) b
  change ∑ a : S i, stationaryProfile y i a * dualTransitionMatrix y i a b =
    stationaryProfile y i b at hstat
  rw [← add_sum_erase univ _ (mem_univ b),
    sum_congr rfl (g := fun a => stationaryProfile y i a * y ⟨i, (a, b)⟩ / dualScale y i)
      fun a ha => by simp [dualTransitionMatrix, ne_of_mem_erase ha, mul_div_assoc],
    ← sum_div] at hstat
  simp only [dualTransitionMatrix, of_apply, ↓reduceIte] at hstat
  have hsub : (∑ a ∈ univ.erase b, stationaryProfile y i a * y ⟨i, (a, b)⟩) / dualScale y i =
      (stationaryProfile y i b * ∑ c ∈ univ.erase b, y ⟨i, (b, c)⟩) / dualScale y i := by
    rw [mul_div_assoc]; linarith
  rw [← add_sum_erase univ (fun a => stationaryProfile y i a * y ⟨i, (a, b)⟩) (mem_univ b),
    ← add_sum_erase univ (fun c => stationaryProfile y i b * y ⟨i, (b, c)⟩) (mem_univ b),
    ← mul_sum, (div_left_inj₀ hK.ne').1 hsub]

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
  rw [productDeviationVec_apply, mul_sub, ← CostGame.sum_ite_productWeight G p (hp i) a a,
    ← CostGame.sum_ite_productWeight G p (hp i) a b, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  simp only [ceMatrix_apply]
  split_ifs with hs
  · rw [← hs, update_eq_self]; ring
  · ring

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
    exact sum_congr rfl fun _ _ => by rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [hsplit, sub_eq_zero]
  exact sum_congr rfl fun b _ => by rw [stationaryProfile_flow_balance hy i b]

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
  have hge := dotProduct_le_dotProduct_of_nonneg_right (u := 1) (v := y ᵥ* ceMatrix G)
    hy1 (fun s => productWeight_nonneg (fun i => (hmix i).nonneg) s)
  rw [one_dotProduct, sum_productWeight fun i => (hmix i).sum_eq_one, horth] at hge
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
    rw [productWeight_def, ← mul_prod_erase univ _ (mem_univ i), update_self,
      prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)],
      productWeight_def, ← mul_prod_erase univ (fun j => p j (s j)) (mem_univ i)]
    by_cases h : a = s i <;> simp [h]
  simp [hterm]

/-- Averaging `productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y` over `a : S i` weighted by
`p i a` equals `productDeviationVec G p ⬝ᵥ y`. -/
theorem sum_mul_dotProduct_productDeviationVec_update_single (G : CostGame ι S)
    {p : ∀ i, S i → ℝ} (hp : ∀ j, ∑ b, p j b = 1) (y : Deviation ι S → ℝ) (i : ι) :
    ∑ a : S i, p i a * (productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y) =
      productDeviationVec G p ⬝ᵥ y := by
  have hupd_sum (a : S i) (j : ι) : ∑ b, update p i (Pi.single a 1) j b = 1 := by
    rcases eq_or_ne j i with rfl | hji <;> simp [*, hp j]
  have hdot (q : ∀ j, S j → ℝ) (hq : ∀ j, ∑ b, q j b = 1) :
      productDeviationVec G q ⬝ᵥ y = (y ᵥ* ceMatrix G) ⬝ᵥ productWeight q := by
    rw [← ceMatrix_mulVec_productWeight G hq, dotProduct_comm, dotProduct_mulVec]
  rw [hdot p hp]
  simp_rw [hdot _ (hupd_sum _), dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul_productWeight_update_single p i s, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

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
  have hmin (a : S i) :
      productDeviationVec G (update p i (Pi.single (chooseBestPure G y p i) 1)) ⬝ᵥ y ≤
        productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y :=
    (Classical.choose_spec <| Finset.exists_min_image (univ : Finset (S i))
      (fun a => productDeviationVec G (update p i (Pi.single a 1)) ⬝ᵥ y) univ_nonempty).2
      a (mem_univ a)
  rw [← sum_mul_dotProduct_productDeviationVec_update_single G (fun j => (hp j).sum_eq_one) y i]
  calc _ = ∑ a : S i, p i a * _ := by rw [← sum_mul, (hp i).sum_eq_one, one_mul]
    _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmin a) ((hp i).nonneg a)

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
  | 0, _ => ⟨hp, fun _ hj => (Nat.not_lt_zero _ hj).elim, le_rfl⟩
  | k + 1, hk => by
      obtain ⟨ih_mix, ih_eq, ih_le⟩ := derandomizeStep_spec G y e hp k (Nat.le_of_succ_le hk)
      refine ⟨fun j => ?_, fun j hj => ?_, (chooseBestPure_le G y ih_mix _).trans ih_le⟩
      · rcases eq_or_ne j (e ⟨k, hk⟩) with rfl | hji
        · simp [derandomizeStep]
        · simpa [derandomizeStep, update_of_ne hji] using ih_mix j
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
        · have hne : e j ≠ e ⟨k, hk⟩ := fun h => by
            have := congrArg Fin.val (e.injective h); simp only at this; omega
          simpa [derandomizeStep, update_of_ne hne] using ih_eq j hlt
        · have hj' : j = ⟨k, hk⟩ := Fin.ext heq; subst hj'; simp [derandomizeStep]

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
  obtain ⟨h_mix, h_eq, h_le⟩ := derandomizeStep_spec G y e hp (Fintype.card ι) le_rfl
  have hsingle : (derandomizeStep G y e (Fintype.card ι) le_rfl p).1 =
      fun i => Pi.single (derandomizeProfile G y p i) 1 := funext fun i => by
    have hi := h_eq (e.symm i) (e.symm i).isLt
    rwa [e.apply_symm_apply] at hi
  rwa [← ceMatrix_mulVec_productWeight G (fun i => (h_mix i).sum_eq_one),
    dotProduct_comm, dotProduct_mulVec, hsingle,
    show (y ᵥ* ceMatrix G) ⬝ᵥ
        productWeight (fun i => Pi.single (derandomizeProfile G y p i) 1) =
      (y ᵥ* ceMatrix G) (derandomizeProfile G y p) by simp [dotProduct, productWeight_single]] at
      h_le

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
  set n : ℕ := Fintype.card α
  let E := Cslib.Algorithms.Ellipsoid.run cut ((R ^ 2) • (1 : Matrix α α ℝ)) 0
  have hinv : ∀ t ≤ N, (E t).shape.PosDef ∧ P ⊆ ellipsoid (E t).shape (E t).center ∧
      volume (ellipsoid (E t).shape (E t).center) ≤
        ENNReal.ofReal (Real.exp (-(t : ℝ) / (2 * ((n : ℝ) + 1)))) *
          volume (ellipsoid ((R ^ 2) • (1 : Matrix α α ℝ)) 0) := by
    intro t; induction t with
    | zero =>
      intro _
      rw [show E 0 = ⟨(R ^ 2) • 1, 0⟩ from Cslib.Algorithms.Ellipsoid.run_zero _ _]
      exact ⟨PosDef.sq_smul_one hR.ne', by
        rw [ellipsoid_sq_smul_one hR.ne']; simpa only [sub_zero] using hPR, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨hpd, hsub, hvol⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨a, hcut, ha0, hsep⟩ := hcuts t (Nat.lt_of_succ_le ht)
      rw [show E (t + 1) = _ from Cslib.Algorithms.Ellipsoid.run_succ _ _ t,
        Cslib.Algorithms.Ellipsoid.step_of_eq_some hcut]
      refine ⟨hpd.centralCutShape ha0,
        fun x hx => ellipsoid_inter_halfspace_subset hpd ha0 _ ⟨hsub hx, hsep x hx⟩,
        (volume_ellipsoid_centralCut_lt hpd ha0 _).le.trans <|
          (mul_le_mul_right hvol _).trans_eq ?_⟩
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3; push_cast; ring
  obtain ⟨_, hsubN, hvolN⟩ := hinv N le_rfl
  have hvol_le : ENNReal.ofReal (r ^ n) * volume (ellipsoid (1 : Matrix α α ℝ) 0) ≤
      ENNReal.ofReal (Real.exp (-(N : ℝ) / (2 * ((n : ℝ) + 1))) * R ^ n) *
        volume (ellipsoid (1 : Matrix α α ℝ) 0) := by
    rw [← volume_ellipsoid_sq_smul_one hr z, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc,
      ← volume_ellipsoid_sq_smul_one hR 0]
    exact (measure_mono ((ellipsoid_sq_smul_one hr.ne' z ▸ hzP).trans hsubN)).trans hvolN
  have hpow : (r / R) ^ n ≤ Real.exp (-(N : ℝ) / (2 * ((n : ℝ) + 1))) := by
    rw [div_pow, div_le_iff₀ (pow_pos hR _)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 <|
      (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
        volume_ellipsoid_one_zero_lt_top.ne).1 hvol_le
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp, ← inv_div R r, Real.log_inv, mul_neg,
    le_div_iff₀ (by positivity)] at hlog
  linarith

/-- **Shifted-ball ellipsoid exclusion for nonnegative dual polyhedra**: if `w ≥ 0` satisfies
`∑ d, w d + 3 m r ≤ R` and `2 δ ≤ u t ⬝ᵥ w` on all valid steps `t`, where `|u t d| ≤ K` and
`m * (K * (3 r)) ≤ δ`, then `B(w + 2r•1, r)` lies inside
`Q = {y ≥ 0 | ∑ d, y d ≤ R ∧ ∀ t, valid t → δ ≤ u t ⬝ᵥ y} ⊆ B(0, R)`, so `N` steps of
`Ellipsoid.run cut (R² • 1) 0` cannot all return valid nonzero cuts separating `Q` when
`N > 2 m (m + 1) ln (R / r)`. -/
private theorem not_exists_dual_of_ellipsoid_cuts {α : Type*} [Fintype α] [DecidableEq α]
    {N : ℕ} {cut : (α → ℝ) → Option (α → ℝ)} {valid : Fin N → Prop} {u : Fin N → α → ℝ}
    {r R δ K : ℝ} (hr : 0 < r) (hR : 0 < R)
    {w : α → ℝ} (hw_nn : 0 ≤ w)
    (hw_sum : ∑ d, w d + 3 * (Fintype.card α : ℝ) * r ≤ R)
    (hw_ge : ∀ t : Fin N, valid t → 2 * δ ≤ u t ⬝ᵥ w)
    (hu_bd : ∀ t : Fin N, valid t → ∀ d, |u t d| ≤ K)
    (hpert : (Fintype.card α : ℝ) * (K * (3 * r)) ≤ δ)
    (hcuts : ∀ t < N, ∃ a,
      cut (Cslib.Algorithms.Ellipsoid.run cut ((R ^ 2) • 1) 0 t).center = some a ∧ a ≠ 0 ∧
      ∀ y : α → ℝ, 0 ≤ y → (∑ d, y d ≤ R) → (∀ s : Fin N, valid s → δ ≤ u s ⬝ᵥ y) →
        a ⬝ᵥ y ≤ a ⬝ᵥ (Cslib.Algorithms.Ellipsoid.run cut ((R ^ 2) • 1) 0 t).center)
    (hN : 2 * (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1) * Real.log (R / r) < N) :
    False := by
  let Q : Set (α → ℝ) :=
    {y | 0 ≤ y ∧ (∑ d, y d ≤ R) ∧ ∀ t : Fin N, valid t → δ ≤ u t ⬝ᵥ y}
  refine not_ball_subset_of_ellipsoid_cuts hr hR (P := Q) (z := w + (2 * r) • fun _ => (1 : ℝ))
    (fun y hy_ball => ?_) (fun y ⟨hy_nn, hy_sum, _⟩ => ?_)
    (fun t ht => let ⟨a, h1, h2, h3⟩ := hcuts t ht
      ⟨a, h1, h2, fun y hy => h3 y hy.1 hy.2.1 hy.2.2⟩) hN
  · have hcoord (d : α) : w d + r ≤ y d ∧ |y d - w d| ≤ 3 * r := by
      set v := y - (w + (2 * r) • fun _ => (1 : ℝ))
      have hsq : v d ^ 2 ≤ r ^ 2 := by
        rw [sq]
        exact (single_le_sum (f := fun d' => v d' * v d') (fun _ _ => mul_self_nonneg _)
          (mem_univ d)).trans hy_ball
      have hv := abs_le.1 ((sq_le_sq.1 hsq).trans_eq (abs_of_pos hr))
      simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hv
      exact ⟨by linarith [hv.1], abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩
    refine ⟨fun d => show 0 ≤ y d by linarith [(hcoord d).1, show 0 ≤ w d from hw_nn d], ?_,
      fun t ht => ?_⟩
    · exact (sum_le_sum (g := fun d => w d + 3 * r) fun d _ => by
        linarith [(abs_le.1 (hcoord d).2).2]).trans
        (by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]; linarith)
    · have hdiff : |u t ⬝ᵥ (y - w)| ≤ (Fintype.card α : ℝ) * (K * (3 * r)) :=
        (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum (g := fun _ => K * (3 * r)) fun d _ => by
          rw [abs_mul]
          exact mul_le_mul (hu_bd t ht d) (hcoord d).2 (abs_nonneg _)
            ((abs_nonneg _).trans (hu_bd t ht d))).trans_eq
          (by rw [sum_const, card_univ, nsmul_eq_mul])
      rw [dotProduct_sub] at hdiff
      linarith [(abs_le.1 hdiff).1, hw_ge t ht]
  · refine (sum_le_sum fun d _ => ?_).trans_eq (by rw [← sum_mul, ← sq]) |>.trans
      (pow_le_pow_left₀ (sum_nonneg fun d _ => hy_nn d) hy_sum 2)
    rw [mul_sum]
    exact single_le_sum (fun d' _ => mul_nonneg (hy_nn d) (hy_nn d')) (mem_univ d)

/-- The negated basis vector `-Pi.single d₀ 1` is nonzero and separates any point with negative
`d₀`-coordinate from the nonnegative orthant. -/
private theorem neg_single_cut {α : Type*} [Fintype α] [DecidableEq α] {c : α → ℝ} {d₀ : α}
    (hc : c d₀ < 0) :
    -(Pi.single d₀ (1 : ℝ) : α → ℝ) ≠ 0 ∧
      ∀ y : α → ℝ, 0 ≤ y → (-Pi.single d₀ (1 : ℝ)) ⬝ᵥ y ≤ (-Pi.single d₀ (1 : ℝ)) ⬝ᵥ c := by
  refine ⟨fun h0 => by simpa using congrFun h0 d₀, fun y hy => ?_⟩
  rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff]
  simpa [dotProduct, Pi.single_apply] using hc.le.trans (hy d₀)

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
  have hMℝ_inl (v : α → ℝ) (d : α) : (Mℝ *ᵥ v) (.inl d) = -v d := by
    simp [Mℝ, M, mulVec, dotProduct, Matrix.one_apply]
  have hMℝ_inr (v : α → ℝ) (j : κ) : (Mℝ *ᵥ v) (.inr j) = -(U.map (Int.cast : ℤ → ℝ) *ᵥ v) j := by
    simp [Mℝ, M, mulVec, dotProduct]
  obtain ⟨y, hy_vert⟩ := Cslib.ForMathlib.Matrix.exists_isVertex_of_mulVec_eq_zero
    (A := Mℝ) (b := bℝ)
    (fun v hv => funext fun d => by simpa [hMℝ_inl] using congrFun hv (.inl d))
    (fun | .inl d => by simpa [hMℝ_inl, bℝ, b] using hy₀_nn d
         | .inr j => by
             simp only [hMℝ_inr, bℝ, b, Sum.elim_inr, Int.cast_neg, Int.cast_one]
             linarith [hy₀_ge j])
  obtain ⟨hy_feas, hy_ker⟩ := Matrix.isVertex_iff.1 hy_vert
  -- Extract a nonsingular `α × α` submatrix `A` from the tight rows of `y`.
  let T := Matrix.tightRows Mℝ bℝ y
  let B : Matrix T α ℝ := Mℝ.submatrix Subtype.val id
  have hB_inj : Function.Injective B.mulVecLin :=
    LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun v hv =>
      hy_ker v fun r hr => congrFun hv ⟨r, hr⟩
  have hspan_top : Submodule.span ℝ (Set.range fun r : T => Mℝ r.val) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [show (fun r : T => Mℝ r.val) = B.row from rfl, Matrix.finrank_span_range_row B,
        ← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hB_inj, Module.finrank_pi]
  obtain ⟨t, ht_sub, hspan_t, hlin_t⟩ :=
    exists_linearIndependent ℝ (Set.range fun r : T => Mℝ r.val)
  have : Finite t := Set.finite_coe_iff.2 ((Set.finite_range _).subset ht_sub)
  have : Fintype t := Fintype.ofFinite t
  have hcard_t : Fintype.card t = Fintype.card α := by
    have := Module.finrank_eq_card_basis
      (Module.Basis.mk hlin_t (by simpa [Subtype.range_coe_subtype, hspan_top] using hspan_t.ge))
    rw [Module.finrank_pi] at this
    exact this.symm
  let e : α ≃ t := (Fintype.equivOfCardEq hcard_t).symm
  choose rowIdx hrowIdx using fun a => ht_sub (e a).property
  let A : Matrix α α ℤ := M.submatrix (fun a => (rowIdx a).val) id
  let rhs : α → ℤ := fun a => b (rowIdx a).val
  have hAℝ_eq : A.map (Int.cast : ℤ → ℝ) = Matrix.of (fun a => (e a).val) :=
    Matrix.ext fun a d => by simpa [A, Mℝ] using congrFun (hrowIdx a) d
  have hA_det : A.det ≠ 0 := by
    have hAℝ_lin : LinearIndependent ℝ (A.map (Int.cast : ℤ → ℝ)) := by
      rw [hAℝ_eq]; exact hlin_t.comp e e.injective
    have hdetℝ : (A.map (Int.cast : ℤ → ℝ)).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1
        (Matrix.linearIndependent_row_iff_isUnit.1 hAℝ_lin)).ne_zero
    exact fun h => hdetℝ <| by simpa [h] using ((Int.castRingHom ℝ).map_det A).symm
  have hcramer := Matrix.map_cramer_eq_det_smul (Int.castRingHom ℝ) (A := A) (b := rhs) (y := y) <|
    funext fun a => by
      simpa [A, rhs, Mℝ, bℝ, mulVec, dotProduct] using Matrix.mem_tightRows.1 (rowIdx a).property
  have hA_bound (a d : α) : |A a d| ≤ (H : ℤ) := by
    rcases h : (rowIdx a).val with d₀ | j <;> simp only [A, submatrix_apply, id_eq, h, M]
    · by_cases hdd : d₀ = d <;> simp [hdd, hH]
    · simpa using hU j d
  have hrhs_bound (a : α) : |rhs a| ≤ (H : ℤ) := by
    rcases h : (rowIdx a).val with d₀ | j <;> simp [rhs, h, b, hH]
  refine ⟨y, fun d => by simpa [hMℝ_inl, bℝ, b] using hy_feas (.inl d), fun j => by
      have h := hy_feas (.inr j)
      simp only [hMℝ_inr, bℝ, b, Sum.elim_inr, Int.cast_neg, Int.cast_one] at h; linarith,
    fun d => ?_⟩
  have hdet_ge : (1 : ℝ) ≤ |(A.det : ℝ)| := by exact_mod_cast Int.one_le_abs hA_det
  have hcram_d : (Matrix.cramer A rhs d : ℝ) = (A.det : ℝ) * y d := by
    simpa only [eq_intCast, Pi.smul_apply, smul_eq_mul] using congrFun hcramer d
  calc y d ≤ |y d| := le_abs_self _
    _ ≤ |(A.det : ℝ)| * |y d| := le_mul_of_one_le_left (abs_nonneg _) hdet_ge
    _ = |(Matrix.cramer A rhs d : ℝ)| := by rw [← abs_mul, ← hcram_d]
    _ ≤ ((Fintype.card α)! * H ^ Fintype.card α : ℕ) := by
        exact_mod_cast Matrix.abs_cramer_le hA_bound hrhs_bound d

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

For any finite cost game `G` with `|G.cost i s| ≤ B`, any `ε > 0`, and any iteration count
`N > 2 m (m + 1) ln (max (6 m) (3 m (2 B + 1) / ε))` where `m = Fintype.card (Deviation ι S)`,
running `Cslib.Algorithms.Ellipsoid.run (productCutOracle G) 1 0` for `N` steps visits centers
`c_t` whose nonnegative stationary product profiles `p_t` admit a convex combination
`σ = ∑ t : Fin N, α t • productDist (p_t)` that is an `(fun i => 4 * Fintype.card (S i) * ε)`-
correlated equilibrium of `G`. -/
theorem ellipsoidAgainstHope_approx (G : CostGame ι S) {B ε : ℝ}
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
  have hvp_mix (t : Fin N) (i : ι) : IsMixedStrategy (visitedProfile t i) := by
    dsimp only [visitedProfile]; split_ifs with h
    exacts [stationaryProfile_isMixedStrategy h i, stationaryProfile_isMixedStrategy le_rfl i]
  suffices ∃ α : Fin N → ℝ, IsMixedStrategy α ∧
      ∀ d, ∑ t : Fin N, α t * productDeviationVec G (visitedProfile t) d ≤ 4 * ε by
    obtain ⟨α, hα, hbound⟩ := this
    let σ := Convexity.StdSimplex.ofFintype
      (fun s => ∑ t : Fin N, α t * productWeight (visitedProfile t) s)
      (fun s => sum_nonneg fun t _ => mul_nonneg (hα.nonneg t)
        (productWeight_nonneg (fun i => (hvp_mix t i).nonneg) s))
      (by rw [sum_comm]; simp only [← mul_sum,
          sum_productWeight fun i => (hvp_mix _ i).sum_eq_one, mul_one, hα.sum_eq_one])
    refine ⟨α, hα, hvp_mix, σ, fun _ => rfl, ?_⟩
    convert isApproxCorrelatedEquilibrium_of_ceMatrix_mulVec_le (σ := σ) fun d =>
      (le_of_eq ?_).trans (hbound d) using 2 with i
    · ring
    rw [show (fun s => σ.weights s) = ∑ t : Fin N, α t • productWeight (visitedProfile t) from
        funext fun s => by simp [σ], mulVec_sum, Finset.sum_apply]
    exact sum_congr rfl fun t _ => by
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul,
        ceMatrix_mulVec_productWeight G fun j => (hvp_mix t j).sum_eq_one]
  by_cases hι : IsEmpty ι
  · exact ⟨Pi.single ⟨0, by simpa using hN⟩ 1, isMixedStrategy_single _, fun d => isEmptyElim d.1⟩
  obtain ⟨i₀⟩ := not_isEmpty_iff.1 hι
  have : Nonempty (Deviation ι S) := ⟨⟨i₀, Classical.arbitrary _, Classical.arbitrary _⟩⟩
  set m : ℕ := Fintype.card (Deviation ι S)
  have hm_pos : 0 < m := Fintype.card_pos
  by_cases hearly : ∃ t : Fin N, productCutOracle G (runState t.val).center = none
  · obtain ⟨t₀, ht₀⟩ := hearly
    unfold productCutOracle at ht₀; dsimp only at ht₀
    split_ifs at ht₀ with hneg _ hv0
    have hnn : 0 ≤ (runState t₀.val).center := fun d => not_lt.1 fun h => hneg ⟨d, h⟩
    refine ⟨Pi.single t₀ 1, isMixedStrategy_single t₀, fun d => ?_⟩
    simpa [Pi.single_apply, visitedProfile, hnn, hv0] using (by positivity : (0 : ℝ) ≤ 4 * ε)
  push Not at hearly
  let validSteps : Finset (Fin N) :=
    univ.filter fun t => 0 ≤ (runState t.val).center ∧ ∑ d, (runState t.val).center d ≤ 1
  let V : Matrix (Deviation ι S) validSteps ℝ :=
    Matrix.of fun d t => productDeviationVec G (visitedProfile t.val) d - 4 * ε
  obtain ⟨x, hx0, hx1, hVx⟩ := (exists_prob_mulVec_le_zero_iff V).2 fun ⟨y, hy0, hy1⟩ => by
    have hs : 0 ≤ ∑ d, y d := sum_nonneg fun d _ => hy0 d
    set a₁ : ℝ := 6 * (m : ℝ); set a₂ : ℝ := 3 * (m : ℝ) * (2 * B + 1) / ε
    set r : ℝ := 1 / max a₁ a₂ with hr_def
    have hr_pos : 0 < r := by positivity
    have hr_max : r * max a₁ a₂ = 1 := one_div_mul_cancel (by positivity)
    set denom : ℝ := 1 + 4 * ε * ∑ d, y d
    have hdenom : 0 < denom := by positivity
    refine not_exists_dual_of_ellipsoid_cuts (cut := productCutOracle G)
      (valid := fun t => 0 ≤ (runState t.val).center ∧ ∑ d, (runState t.val).center d ≤ 1)
      (u := fun t => productDeviationVec G (stationaryProfile (runState t.val).center))
      (w := (2 * ε / denom) • y) (δ := ε) (K := 2 * B) hr_pos zero_lt_one
      (smul_nonneg (by positivity) hy0) ?_ ?_ ?_ ?_ ?_ (by rwa [hr_def, one_div_one_div])
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (le_max_left a₁ a₂) hr_pos.le,
        show 2 * ε / denom * ∑ d, y d ≤ 1 / 2 by
          rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]; linarith]
    · intro t ht
      have h := hy1 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩
      simp only [vecMul, dotProduct, V, of_apply, visitedProfile, ht.1, ↓reduceIte, mul_sub,
        sum_sub_distrib, ← sum_mul] at h
      rw [dotProduct_smul, dotProduct_comm, smul_eq_mul, div_mul_eq_mul_div,
        le_div_iff₀ hdenom, dotProduct]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rintro t ht ⟨i, a, b⟩
      have hp := stationaryProfile_isMixedStrategy (S := S) ht.1
      have hdev (c) := G.abs_deviationCost_le (fun j => (hp j).nonneg)
        (fun j => (hp j).sum_eq_one) (hcost i) c
      rw [productDeviationVec_apply, abs_mul, abs_of_nonneg ((hp i).nonneg a)]
      exact (mul_le_mul ((hp i).le_one a) (abs_sub _ _) (abs_nonneg _) zero_le_one).trans
        (by linarith [hdev a, hdev b])
    · have h := mul_le_mul_of_nonneg_left (le_max_right a₁ a₂) hr_pos.le
      rw [hr_max, mul_div_assoc', div_le_one hε] at h
      linarith [show 0 ≤ 3 * (m : ℝ) * r by positivity]
    · intro t ht
      have hne := hearly ⟨t, ht⟩
      simp only [one_pow, one_smul]
      set c := (runState t).center
      change ∃ a, productCutOracle G c = some a ∧ a ≠ 0 ∧ _
      dsimp only [productCutOracle] at hne ⊢
      by_cases hneg : ∃ d, c d < 0
      · exact ⟨_, by simp only [hneg, ↓reduceDIte], (neg_single_cut (Classical.choose_spec hneg)).1,
          fun y hy _ _ => (neg_single_cut (Classical.choose_spec hneg)).2 y hy⟩
      simp only [hneg, ↓reduceDIte] at hne ⊢
      by_cases hsum : 1 < ∑ d, c d
      · exact ⟨fun _ => 1, by simp only [hsum, ↓reduceIte],
          fun h0 => by simpa using congrFun h0 (Classical.arbitrary _),
          fun y _ hy_sum _ => by simpa only [dotProduct, one_mul] using hy_sum.trans hsum.le⟩
      simp only [hsum, ↓reduceIte] at hne ⊢
      have hv0 : productDeviationVec G (stationaryProfile c) ≠ 0 := fun h => by simp [h] at hne
      have hc_nn : 0 ≤ c := fun d => not_lt.1 fun h => hneg ⟨d, h⟩
      refine ⟨_, by simp only [hv0, ↓reduceIte], neg_ne_zero.2 hv0, fun y _ _ hy_u => ?_⟩
      rw [neg_dotProduct, neg_dotProduct, dotProduct_productDeviationVec_stationaryProfile G hc_nn]
      linarith [hy_u ⟨t, ht⟩ ⟨hc_nn, not_lt.1 hsum⟩]
  let α : Fin N → ℝ := fun t => if ht : t ∈ validSteps then x ⟨t, ht⟩ else 0
  have hα_sum (g : Fin N → ℝ) : ∑ t, α t * g t = ∑ t : validSteps, x t * g t := by
    rw [← sum_subset (subset_univ validSteps) fun _ _ ht => by simp [α, ht], ← sum_coe_sort]
    exact sum_congr rfl fun t _ => by simp [α, t.property]
  refine ⟨α, isMixedStrategy_iff.2 ⟨fun t => by dsimp only [α]; split_ifs; exacts [hx0 _, le_rfl],
      by simpa only [Pi.one_apply, mul_one, hx1] using hα_sum 1⟩, fun d => ?_⟩
  have h := hVx d
  simp only [mulVec, dotProduct, V, of_apply, sub_mul, sum_sub_distrib, ← mul_sum, hx1, mul_one,
    Pi.zero_apply] at h
  rw [hα_sum]; simp only [mul_comm (x _)]; linarith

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
  suffices ∃ σ₀ : Convexity.StdSimplex ℝ (∀ i, S i), G.IsCorrelatedEquilibrium σ₀ ∧
      ∀ s ∈ σ₀.weights.support, ∃ t : Fin N, s = visitedPure t by
    obtain ⟨σ₀, hσ₀, hsupp₀⟩ := this
    obtain ⟨σ, hσ, hsub, hcard_m⟩ :=
      exists_isCorrelatedEquilibrium_support_subset_and_card_le G hσ₀
    refine ⟨σ, hσ, fun s hs => hsupp₀ s (hsub hs), le_min ?_ hcard_m⟩
    exact (card_le_card (t := univ.image visitedPure) fun s hs =>
      let ⟨t, ht⟩ := hsupp₀ s (hsub hs); ht ▸ mem_image_of_mem _ (mem_univ t)).trans
      (card_image_le.trans_eq (card_fin N))
  have hsingle (t : Fin N) (ht : G.IsPureNash (visitedPure t)) :
      ∃ σ₀ : Convexity.StdSimplex ℝ (∀ i, S i), G.IsCorrelatedEquilibrium σ₀ ∧
        ∀ s ∈ σ₀.weights.support, ∃ t : Fin N, s = visitedPure t :=
    ⟨Convexity.StdSimplex.single (visitedPure t), ht.isCorrelatedEquilibrium, fun s hs => ⟨t, by
      rwa [Convexity.StdSimplex.weights_single, Finsupp.support_single _ one_ne_zero,
        mem_singleton] at hs⟩⟩
  by_cases hι : IsEmpty ι
  · exact hsingle ⟨0, by simpa using hN⟩ fun i => isEmptyElim i
  obtain ⟨i₀⟩ := not_isEmpty_iff.1 hι
  have : Nonempty (Deviation ι S) := ⟨⟨i₀, Classical.arbitrary _, Classical.arbitrary _⟩⟩
  have hm_pos : 0 < m := Fintype.card_pos
  set H : ℕ := max 1 (2 * B)
  have hH_ge : 1 ≤ H := le_max_left 1 (2 * B)
  have hr_pos : 0 < exactInnerRadius m B := by unfold exactInnerRadius; positivity
  have hR_pos : 0 < R := by unfold R exactCramerRadius; positivity
  by_cases hearly : ∃ t : Fin N, derandomizedCutOracle G (runState t.val).center = none
  · obtain ⟨t₀, ht₀⟩ := hearly
    unfold derandomizedCutOracle at ht₀; dsimp only at ht₀
    split_ifs at ht₀ with hneg hu0
    have hnn : 0 ≤ (runState t₀.val).center := fun d => not_lt.1 fun h => hneg ⟨d, h⟩
    refine hsingle t₀ fun i b => ?_
    have h := congrFun hu0 ⟨i, (visitedPure t₀ i, b)⟩
    simp only [visitedPure, hnn, ↓reduceIte, ceMatrix_apply, Pi.zero_apply, sub_eq_zero] at h
    simp only [visitedPure, hnn, ↓reduceIte, h, le_refl]
  push Not at hearly
  let validSteps : Finset (Fin N) := univ.filter fun t => 0 ≤ (runState t.val).center
  let ceInt : Deviation ι S → (∀ i, S i) → ℤ := fun ⟨i, a, b⟩ s =>
    if s i = a then costInt i s - costInt i (update s i b) else 0
  have hceInt_cast (d : Deviation ι S) (s : ∀ i, S i) : (ceInt d s : ℝ) = ceMatrix G d s := by
    rcases d with ⟨i, a, b⟩; simp only [ceInt, ceMatrix_apply]; split_ifs <;> simp [hcost_eq]
  have hceInt_le (d : Deviation ι S) (s : ∀ i, S i) : |ceInt d s| ≤ (H : ℤ) := by
    rcases d with ⟨i, a, b⟩; simp only [ceInt]; split_ifs
    · exact (abs_sub _ _).trans <| (add_le_add (hcost_le _ _) (hcost_le _ _)).trans
        (by exact_mod_cast (show B + B ≤ H by omega))
    · simp
  let U : Matrix validSteps (Deviation ι S) ℤ := Matrix.of fun t d => ceInt d (visitedPure t.val)
  obtain ⟨x, hx0, hx1, hUx⟩ :=
    (exists_prob_mulVec_le_zero_iff (U.map (Int.cast : ℤ → ℝ))ᵀ).2 fun ⟨y₀, hy₀_nn, hy₀_ge⟩ => by
      obtain ⟨yStar, hyStar_nn, hyStar_ge, hyStar_le⟩ :=
        exists_bounded_solution_of_int_ge_one (U := U) hH_ge (fun t d => hceInt_le d _) hy₀_nn
          (fun t => by simpa [vecMul_transpose] using hy₀_ge t)
      refine not_exists_dual_of_ellipsoid_cuts (cut := derandomizedCutOracle G)
        (valid := fun t => 0 ≤ (runState t.val).center)
        (u := fun t d => ceMatrix G d (visitedPure t))
        (w := (2 : ℝ) • yStar) (δ := 1) (K := H) hr_pos hR_pos
        (smul_nonneg zero_le_two hyStar_nn) ?_ ?_
        (fun t _ d => by rw [← hceInt_cast]; exact_mod_cast hceInt_le d _)
        (le_of_eq (by unfold exactInnerRadius; dsimp only [m, H]; field_simp)) ?_ hN
      · have h3mr : 3 * (m : ℝ) * exactInnerRadius m B ≤ 1 := by
          rw [exactInnerRadius, mul_one_div, div_le_one (by positivity)]
          exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hH_ge)
        have hw_le : ∑ d, ((2 : ℝ) • yStar) d ≤ 2 * (m : ℝ) * ((m ! : ℝ) * (H : ℝ) ^ m) :=
          (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (by simpa using hyStar_le d)
            zero_le_two).trans_eq (by simp [m]; ring)
        linarith [show R = 2 * (m : ℝ) * ((m ! : ℝ) * (H : ℝ) ^ m) + 1 from rfl]
      · intro t ht
        have h := hyStar_ge ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩⟩
        simp only [U, map_apply, of_apply, mulVec, dotProduct, hceInt_cast] at h
        rw [dotProduct_smul, smul_eq_mul, dotProduct]; linarith
      · intro t ht
        have hne := hearly ⟨t, ht⟩
        set c := (runState t).center
        change ∃ a, derandomizedCutOracle G c = some a ∧ a ≠ 0 ∧ _
        dsimp only [derandomizedCutOracle] at hne ⊢
        by_cases hneg : ∃ d, c d < 0
        · exact ⟨_, by simp only [hneg, ↓reduceDIte],
            (neg_single_cut (Classical.choose_spec hneg)).1,
            fun y hy _ _ => (neg_single_cut (Classical.choose_spec hneg)).2 y hy⟩
        simp only [hneg, ↓reduceDIte] at hne ⊢
        have hu0 : (fun d => ceMatrix G d (derandomizeProfile G c (stationaryProfile c))) ≠ 0 :=
          fun h => by simp [h] at hne
        have hc_nn : 0 ≤ c := fun d => not_lt.1 fun h => hneg ⟨d, h⟩
        refine ⟨_, by simp only [hu0, ↓reduceIte], neg_ne_zero.2 hu0, fun y _ _ hy_u => ?_⟩
        rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff, dotProduct_comm _ c]
        exact (derandomizeProfile_stationaryProfile_nonpos G hc_nn).trans
          (zero_le_one.trans (by simpa [visitedPure, c, hc_nn] using hy_u ⟨t, ht⟩ hc_nn))
  let w : (∀ i, S i) → ℝ := fun s => ∑ t : validSteps, if visitedPure t.val = s then x t else 0
  let σ₀ := Convexity.StdSimplex.ofFintype w
    (fun _ => sum_nonneg fun t _ => by split_ifs <;> [exact hx0 t; exact le_rfl])
    (by simp only [w]; rw [sum_comm]; simpa only [sum_ite_eq, mem_univ, ↓reduceIte] using hx1)
  refine ⟨σ₀, (isCorrelatedEquilibrium_iff_ceMatrix_mulVec_le_zero G σ₀).2 fun d =>
      (le_of_eq ?_).trans (hUx d), fun s hs => ?_⟩
  · simp only [σ₀, Convexity.StdSimplex.weights_ofFintype, w, mulVec, dotProduct, mul_sum,
      mul_ite, mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => by simp [U, hceInt_cast]
  · rw [Finsupp.mem_support_iff, Convexity.StdSimplex.weights_ofFintype] at hs
    obtain ⟨t, -, ht⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact ⟨t.val, by_contra fun h => ht (ite_eq_right fun h' => h h'.symm)⟩

/-- **Polynomial iteration-count upper bound**: for `m ≥ 1` deviations and integer costs bounded by
`B`, the exact-arithmetic iteration threshold `2 m (m + 1) ln (R / r)` is bounded by
`2 m (m + 1) ((m + 2) * ln (m * max 1 (2 * B) + 1) + ln 9)`, i.e., `O(m³ log(m (B + 1)))`. -/
theorem exactCramerRadius_div_exactInnerRadius_log_le {m B : ℕ} (hm : 1 ≤ m) :
    Real.log (exactCramerRadius m B / exactInnerRadius m B) ≤
      ((m : ℝ) + 2) * Real.log ((m : ℝ) * ((max 1 (2 * B) : ℕ) : ℝ) + 1) + Real.log 9 := by
  set H : ℕ := max 1 (2 * B) with hH_def
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast le_max_left 1 (2 * B)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set M : ℝ := (m : ℝ) * (H : ℝ) + 1
  have hM1 : 1 ≤ M := by linarith [one_le_mul_of_one_le_of_one_le hm1 hH1]
  have hpow : (m ! : ℝ) * (H : ℝ) ^ m ≤ M ^ m :=
    (mul_le_mul_of_nonneg_right (show (m ! : ℝ) ≤ (m : ℝ) ^ m by
        exact_mod_cast Nat.factorial_le_pow m) (by positivity)).trans <|
      by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) m
  have hR_le : exactCramerRadius m B ≤ 3 * M ^ (m + 1) := by
    have hm_le : (m : ℝ) ≤ M := (le_mul_of_one_le_right (by positivity) hH1).trans (by linarith)
    rw [exactCramerRadius, ← hH_def]
    linarith [mul_le_mul hm_le hpow (by positivity) (by positivity),
      one_le_pow₀ (n := m + 1) hM1, show M * M ^ m = M ^ (m + 1) by rw [pow_succ']]
  have hratio : exactCramerRadius m B / exactInnerRadius m B ≤ 9 * M ^ (m + 2) := by
    rw [exactInnerRadius, ← hH_def, one_div, div_inv_eq_mul]
    exact (mul_le_mul hR_le (show 3 * (m : ℝ) * (H : ℝ) ≤ 3 * M by linarith)
      (by positivity) (by positivity)).trans_eq (by rw [pow_succ]; ring)
  exact (Real.log_le_log (by rw [exactCramerRadius, exactInnerRadius, ← hH_def]; positivity)
    hratio).trans_eq (by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring)

end EllipsoidAgainstHope

end Cslib.GameTheory.Succinct
