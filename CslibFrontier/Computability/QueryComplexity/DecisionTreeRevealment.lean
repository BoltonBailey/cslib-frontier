/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.Influence
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
import CslibFrontier.Computability.DecisionTree.Prune
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Tactic.SumRing

/-!
# Revealment Inequalities for Decision Trees

Revealment measures how likely a deterministic or randomized decision tree is to query each
coordinate of a uniformly random Boolean input (`DecisionTree.revealment`,
`RandomizedDecisionTree.revealment`, and the coordinate maximum
`RandomizedDecisionTree.maxRevealment`). Coupling independent uniform inputs `x, y : ι → Bool`
along `t.queries x` via `Finset.piecewise` yields three fundamental revealment inequalities on the
uniform Boolean hypercube:

* **Schramm–Steif level-`k` Fourier weight inequality**
  [Schramm and Steif, Theorem 1.8][SchrammSteif2010] (`randomizedDecisionTree_schramm_steif`): for
  any finite zero-error mixture (`μ.Computes 0 f`) computing `f : (ι → Bool) → ℝ` and any `k ≥ 1`,
  `levelWeight k f ≤ μ.maxRevealment * k * 𝔼 x, f x ^ 2` (eq. (1.3) in Section 1, proved in
  Section 2.2 of `arXiv:math/0504586v2`).
* **O'Donnell–Saks–Schramm–Servedio (OSSS) inequality (uniform cube)**
  [O'Donnell, Saks, Schramm, and Servedio, Theorem 1.1][ODonnellSaksSchrammServedio2005],
  [O'Donnell, Section 8.6][ODonnell2014] (`decisionTree_osss`, `randomizedDecisionTree_osss`): for
  any exact deterministic decision tree or finite zero-error mixture computing
  `f : (ι → Bool) → Bool`, `Var(signVal ∘ f) ≤ ∑ i, δ_i * influence i (signVal ∘ f)`. This is the
  uniform-measure (`p = 1 / 2`) specialization of the product-measure theorem of
  [ODonnellSaksSchrammServedio2005] (at `p = 1 / 2`, `influence i (signVal ∘ f)` agrees directly
  with `Inf_i(f) = Pr[f(x) ≠ f(x ⊕ i)]`); read-once reduction uses `Cslib.DecisionTree.prune`.
* **Benjamini–Schramm–Wilson (BSW) average-error revealment inequality**
  [Benjamini, Schramm, and Wilson, Theorem 2(1) and Section 3][BenjaminiSchrammWilson2005]
  (`randomizedDecisionTree_bsw`): for any `f : (ι → Bool) → Bool` and any
  `μ : RandomizedDecisionTree ι Bool`,
  `(1 / 8) * Var(signVal ∘ f) - (1 / 4) * |ι| * μ.maxRevealment ^ 2 ≤ μ.avgError f`
  (proved by the two-run hybrid coupling in Section 3, p. 9 of `arXiv:math/0410282v1`).

## Main definitions

* `Cslib.DecisionTree.revealment`: coordinate revealment `δ_i(t) = Pr_x[i ∈ t.queries x]` of a
  deterministic decision tree on uniform inputs [O'Donnell, Definition 8.62][ODonnell2014].
* `Cslib.RandomizedDecisionTree.revealment`, `Cslib.RandomizedDecisionTree.maxRevealment`,
  `Cslib.RandomizedDecisionTree.avgError`: coordinate revealment, maximum revealment, and uniform
  average error probability of a randomized decision tree (`StdSimplex ℝ (DecisionTree ι β)`).

## Main results

* `Cslib.QueryComplexity.randomizedDecisionTree_schramm_steif`: level-`k` Fourier weight bounded by
  `μ.maxRevealment * k * 𝔼[f^2]` for `k ≥ 1` [SchrammSteif2010, Theorem 1.8].
* `Cslib.QueryComplexity.decisionTree_osss`,
  `Cslib.QueryComplexity.randomizedDecisionTree_osss`: uniform-cube OSSS variance-influence
  inequality [ODonnellSaksSchrammServedio2005, Theorem 1.1], [ODonnell2014, Section 8.6].
* `Cslib.QueryComplexity.randomizedDecisionTree_bsw`: average-error revealment lower bound
  [BenjaminiSchrammWilson2005, Theorem 2(1)].

## References

* [I. Benjamini, O. Schramm, D. B. Wilson, *Balanced Boolean functions that can be evaluated so
  that every input bit is unlikely to be read*][BenjaminiSchrammWilson2005]
* [R. O'Donnell, *Analysis of Boolean Functions*, Section 8.6][ODonnell2014]
* [R. O'Donnell, M. Saks, O. Schramm, R. A. Servedio, *Every decision tree has an influential
  variable*][ODonnellSaksSchrammServedio2005]
* [O. Schramm, J. E. Steif, *Quantitative noise sensitivity and exceptional times for
  percolation*][SchrammSteif2010]
-/

public section

open scoped BigOperators Finset
open Cslib.BitString Convexity

namespace Cslib

/-! ### Coordinate revealment, maximum revealment, and uniform average error -/

namespace DecisionTree

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate revealment `δ_i(t) = Pr_x[i ∈ t.queries x]` of a deterministic decision tree `t`
under the uniform distribution on `ι → Bool` [O'Donnell, Definition 8.62][ODonnell2014]. -/
@[expose] noncomputable def revealment (t : DecisionTree ι β) (i : ι) : ℝ :=
  𝔼 x : ι → Bool, if i ∈ t.queries x then (1 : ℝ) else 0

theorem revealment_nonneg (t : DecisionTree ι β) (i : ι) : 0 ≤ t.revealment i :=
  Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num

end DecisionTree

namespace RandomizedDecisionTree

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate revealment `δ_i(μ)` of a randomized decision tree `μ` on uniform inputs. -/
@[expose] noncomputable def revealment (μ : RandomizedDecisionTree ι β) (i : ι) : ℝ :=
  μ.weights.sum fun t w => w * t.revealment i

/-- Maximum coordinate revealment `δ(μ) = max_i δ_i(μ)` of a randomized decision tree `μ`. -/
@[expose] noncomputable def maxRevealment (μ : RandomizedDecisionTree ι β) : ℝ :=
  Finset.univ.fold max 0 μ.revealment

/-- Average error probability of a randomized decision tree `μ` against `f` on uniform inputs. -/
@[expose] noncomputable def avgError (μ : RandomizedDecisionTree ι β)
    (f : (ι → Bool) → β) : ℝ :=
  𝔼 x : ι → Bool, μ.errorProb f x

theorem revealment_nonneg (μ : RandomizedDecisionTree ι β) (i : ι) : 0 ≤ μ.revealment i :=
  Finset.sum_nonneg fun t _ => mul_nonneg (μ.weights_nonneg t) (t.revealment_nonneg i)

theorem revealment_le_maxRevealment (μ : RandomizedDecisionTree ι β) (i : ι) :
    μ.revealment i ≤ μ.maxRevealment :=
  (Finset.le_fold_max (μ.revealment i)).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)

theorem maxRevealment_nonneg (μ : RandomizedDecisionTree ι β) : 0 ≤ μ.maxRevealment :=
  (Finset.le_fold_max (f := μ.revealment) 0).mpr (Or.inl le_rfl)

@[simp] theorem revealment_single (t : DecisionTree ι β) (i : ι) :
    revealment (StdSimplex.single t : RandomizedDecisionTree ι β) i = t.revealment i :=
  (Finsupp.sum_single_index (zero_mul _)).trans (one_mul _)

end RandomizedDecisionTree

namespace QueryComplexity

/-! ### Query-set hybrid coupling -/

section Hybrid

variable {ι β : Type*} [DecidableEq ι]

/-- Hybrid input taking `onQueried` on `t.queries mask` and `offQueried` outside it. Both
orientations are used: `queryHybrid t x x y` keeps `x` on `t.queries x` (Schramm–Steif and BSW),
while `queryHybrid t x y x` resamples `t.queries x` from `y` (OSSS). -/
private def queryHybrid (t : DecisionTree ι β) (mask onQueried offQueried : ι → Bool) :
    ι → Bool :=
  (t.queries mask).piecewise onQueried offQueried

private theorem eval_queryHybrid_self (t : DecisionTree ι β) (x y : ι → Bool) :
    t.eval (queryHybrid t x x y) = t.eval x :=
  t.eval_eq_of_forall_mem_queries fun _ hi => Finset.piecewise_eq_of_mem _ _ _ hi

private theorem queries_queryHybrid_self (t : DecisionTree ι β) (x y : ι → Bool) :
    t.queries (queryHybrid t x x y) = t.queries x :=
  t.queries_eq_of_forall_mem_queries fun _ hi => Finset.piecewise_eq_of_mem _ _ _ hi

/-- Exchanging unqueried coordinates `(x, y) ↦ (queryHybrid t x x y, queryHybrid t x y x)` is an
involution because `t.queries (queryHybrid t x x y) = t.queries x`. -/
private theorem involutive_queryHybrid_pair (t : DecisionTree ι β) :
    Function.Involutive fun p : (ι → Bool) × (ι → Bool) =>
      (queryHybrid t p.fst p.fst p.snd, queryHybrid t p.fst p.snd p.fst) := fun ⟨x, y⟩ => by
  have hq : t.queries ((t.queries x).piecewise x y) = t.queries x := queries_queryHybrid_self t x y
  ext i <;> simp only [queryHybrid, hq, Finset.piecewise] <;> split_ifs <;> rfl

/-- For independent uniform `x, y : ι → Bool`, `queryHybrid t x x y` is uniform on `ι → Bool`. -/
private theorem expect_queryHybrid [Fintype ι] (t : DecisionTree ι β) (h : (ι → Bool) → ℝ) :
    (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, h (queryHybrid t x x y)) = 𝔼 z : ι → Bool, h z := by
  rw [← Fintype.expect_prod_type fun p : (ι → Bool) × (ι → Bool) =>
    h (queryHybrid t p.fst p.fst p.snd)]
  exact (Fintype.expect_equiv (involutive_queryHybrid_pair t).toPerm _
    (fun q => h q.fst) fun _ => rfl).trans (Fintype.expect_comp_fst h)

end Hybrid

/-! ### Schramm–Steif Fourier-level revealment inequality -/

section SchrammSteif

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For `g = levelPart k f` and `#U = k`, restricting `t.queries x` to `x` preserves `ĝ(U)` when
`U` avoids `t.queries x` and kills it otherwise. -/
private theorem fourierCoeff_levelPart_queryHybrid (f : (ι → Bool) → ℝ) (t : DecisionTree ι ℝ)
    {k : ℕ} (x : ι → Bool) {U : Finset ι} (hU : #U = k) :
    fourierCoeff (fun y => levelPart k f (queryHybrid t x x y)) U =
      if Disjoint U (t.queries x) then fourierCoeff f U else 0 := by
  rw [show (fun y => levelPart k f (queryHybrid t x x y)) =
      fun y => levelPart k f ((t.queries x)ᶜ.piecewise y x) from
      funext fun y => congrArg (levelPart k f) (Finset.piecewise_compl (t.queries x) y x).symm,
    fourierCoeff_piecewise, Finset.sum_filter, Finset.sum_eq_single U]
  · by_cases hd : Disjoint U (t.queries x)
    · simp [hd, Finset.subset_compl_iff_disjoint_right, fourierCoeff_levelPart, hU,
        Finset.disjoint_iff_inter_eq_empty.mp hd]
    · simp [hd, Finset.subset_compl_iff_disjoint_right]
  · intro S _ hSU
    split_ifs with hS
    · simp [fourierCoeff_levelPart,
        (hU ▸ Finset.card_lt_card (lt_of_le_of_ne (hS ▸ Finset.inter_subset_left) hSU.symm)).ne']
    · rfl
  · exact fun h => absurd (Finset.mem_univ U) h

/-- Per-tree Schramm–Steif inequality: `levelWeight k f ^ 2` is bounded by `𝔼[f ^ 2]` times the
revealment-weighted level-`k` Fourier spectrum. -/
private theorem sq_levelWeight_le_decisionTree (f : (ι → Bool) → ℝ) (t : DecisionTree ι ℝ)
    (ht : t.Computes f) {k : ℕ} (hk : 1 ≤ k) :
    levelWeight k f ^ 2 ≤ (𝔼 x : ι → Bool, f x ^ 2) *
      ∑ S : Finset ι with #S = k, fourierCoeff f S ^ 2 * ∑ i ∈ S, t.revealment i := by
  set g := levelPart k f
  let leafAvg (x : ι → Bool) : ℝ := 𝔼 y : ι → Bool, g (queryHybrid t x x y)
  have havg : (𝔼 x : ι → Bool, leafAvg x ^ 2) + ∑ U with #U = k,
      (𝔼 x : ι → Bool, if Disjoint U (t.queries x) then fourierCoeff f U ^ 2 else 0) ≤
      ∑ U with #U = k, fourierCoeff f U ^ 2 := by
    rw [← Finset.expect_sum_comm, ← Finset.expect_add_distrib, ← levelWeight, ← expect_levelPart_sq,
      ← expect_queryHybrid t (fun z => g z ^ 2)]
    refine Finset.expect_le_expect fun x _ => ?_
    rw [expect_sq_eq_sum_fourierCoeff_sq]
    refine (le_of_eq ?_).trans <| Finset.sum_le_univ_sum_of_nonneg
      (s := insert ∅ (Finset.univ.filter fun U : Finset ι => #U = k)) fun _ => sq_nonneg _
    rw [Finset.sum_insert (by simp; omega), fourierCoeff_empty]
    exact congrArg (leafAvg x ^ 2 + ·) <| Finset.sum_congr rfl fun U hU => by
      rw [fourierCoeff_levelPart_queryHybrid f t x (Finset.mem_filter.mp hU).2]
      split_ifs <;> simp
  have hsum : ∑ U with #U = k, fourierCoeff f U ^ 2 ≤
      (∑ U with #U = k, 𝔼 x : ι → Bool,
        if Disjoint U (t.queries x) then fourierCoeff f U ^ 2 else 0) +
      ∑ U with #U = k, fourierCoeff f U ^ 2 * ∑ i ∈ U, t.revealment i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun U _ => ?_
    have hpt (x : ι → Bool) : (1 : ℝ) ≤ (if Disjoint U (t.queries x) then 1 else 0) +
        ∑ i ∈ U, if i ∈ t.queries x then 1 else 0 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
      by_cases hd : Disjoint U (t.queries x)
      · exact le_add_of_le_of_nonneg (by simp [hd]) (Nat.cast_nonneg _)
      · exact le_add_of_nonneg_of_le (by simp [hd])
          (by exact_mod_cast Finset.one_le_card.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd))
    simpa only [Fintype.expect_const, mul_one, Finset.expect_add_distrib, Finset.expect_sum_comm,
      mul_add, Finset.mul_expect, mul_ite, mul_zero, DecisionTree.revealment] using
      mul_le_mul_of_nonneg_left (Finset.expect_le_expect (s := Finset.univ) fun x _ => hpt x)
        (sq_nonneg (fourierCoeff f U))
  have hcorr : levelWeight k f = 𝔼 x : ι → Bool, f x * leafAvg x := by
    rw [show levelWeight k f = 𝔼 z : ι → Bool, f z * g z by
          rw [expect_mul_eq_sum_fourierCoeff_mul, levelWeight, Finset.sum_filter]
          simp [g, sq],
        ← expect_queryHybrid t fun z => f z * g z]
    simp_rw [leafAvg, Finset.mul_expect]
    exact Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => by
      rw [← ht (queryHybrid t x x y), eval_queryHybrid_self, ht x]
  rw [hcorr]
  refine (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f leafAvg).trans ?_
  gcongr
  linarith

/-- **Schramm–Steif level-`k` Fourier weight inequality** for zero-error randomized decision trees
[Schramm and Steif, Theorem 1.8][SchrammSteif2010]: for any finite mixture `μ` of exact decision
trees computing `f : (ι → Bool) → ℝ` (`μ.Computes 0 f`) and any `k ≥ 1`,
`levelWeight k f ≤ μ.maxRevealment * k * 𝔼 x, f x ^ 2`. -/
theorem randomizedDecisionTree_schramm_steif (f : (ι → Bool) → ℝ)
    (μ : RandomizedDecisionTree ι ℝ) (hμ : μ.Computes 0 f) {k : ℕ} (hk : 1 ≤ k) :
    levelWeight k f ≤ μ.maxRevealment * (k : ℝ) * 𝔼 x : ι → Bool, f x ^ 2 := by
  set E2 : ℝ := 𝔼 x : ι → Bool, f x ^ 2
  have hsq : levelWeight k f ^ 2 ≤ E2 * (μ.maxRevealment * (k : ℝ) * levelWeight k f) :=
    calc levelWeight k f ^ 2
        = ∑ t ∈ μ.weights.support, μ.weights t * levelWeight k f ^ 2 := by
          rw [← Finset.sum_mul, show ∑ t ∈ μ.weights.support, μ.weights t = 1 from μ.total, one_mul]
      _ ≤ ∑ t ∈ μ.weights.support, μ.weights t * (E2 *
            ∑ S with #S = k, fourierCoeff f S ^ 2 * ∑ i ∈ S, t.revealment i) := by
          gcongr with t ht
          exact sq_levelWeight_le_decisionTree f t
            (RandomizedDecisionTree.computes_zero_iff.mp hμ t ht) hk
      _ = E2 * ∑ S with #S = k, fourierCoeff f S ^ 2 * ∑ i ∈ S, μ.revealment i := by
          sum_ring [RandomizedDecisionTree.revealment, Finsupp.sum]
      _ ≤ E2 * ∑ S with #S = k, fourierCoeff f S ^ 2 * ((k : ℝ) * μ.maxRevealment) := by
          gcongr with S hS
          exact (Finset.sum_le_sum fun i _ => μ.revealment_le_maxRevealment i).trans_eq
            (by simp [(Finset.mem_filter.mp hS).2])
      _ = E2 * (μ.maxRevealment * (k : ℝ) * levelWeight k f) := by
          sum_ring [levelWeight]
  rcases eq_or_lt_of_le (levelWeight_nonneg k f) with h0 | hpos
  · exact h0 ▸ mul_nonneg (mul_nonneg μ.maxRevealment_nonneg (Nat.cast_nonneg k))
      (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  · nlinarith

end SchrammSteif

/-! ### Uniform-cube OSSS variance-influence inequality -/

section OSSS

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- Revealment recursion at the root of a read-once tree `.node i t₀ t₁`. -/
private theorem revealment_node_of_queriesDistinctFrom {i : ι} {t₀ t₁ : DecisionTree ι β}
    (h₀ : t₀.QueriesDistinctFrom {i}) (h₁ : t₁.QueriesDistinctFrom {i}) (j : ι) :
    (DecisionTree.node i t₀ t₁).revealment j =
      (if j = i then 1 else 0) + (t₀.revealment j + t₁.revealment j) / 2 := by
  by_cases hji : j = i
  · subst hji
    have h0 {u : DecisionTree ι β} (hu : u.QueriesDistinctFrom {j}) : u.revealment j = 0 :=
      Finset.expect_eq_zero fun x _ =>
        ite_eq_right_iff.mpr fun hj => (hu.notMem_queries x hj (Finset.mem_singleton_self j)).elim
    rw [h0 h₀, h0 h₁]
    simp [DecisionTree.revealment]
  · have hsplit := expect_update_false_add_update_true
      (fun x => if j ∈ (DecisionTree.node i t₀ t₁).queries x then (1 : ℝ) else 0) i
    have hbr (b : Bool) (hb : (cond b t₁ t₀).QueriesDistinctFrom {i}) (x : ι → Bool) :
        (if j ∈ (DecisionTree.node i t₀ t₁).queries (Function.update x i b) then (1 : ℝ) else 0) =
          if j ∈ (cond b t₁ t₀).queries x then 1 else 0 := by
      have hq := hb.queries_update_of_mem (Finset.mem_singleton_self i) x b
      cases b <;> dsimp only [cond] at hq ⊢ <;> simp [DecisionTree.queries, hji, hq]
    simp only [hbr false h₀, hbr true h₁, Bool.cond_false, Bool.cond_true,
      Finset.expect_add_distrib] at hsplit
    simp only [DecisionTree.revealment, hji, ↓reduceIte, zero_add]
    linarith

/-- Resampling `i` from `y` into `A.piecewise y x` distributes identically to a fresh uniform bit
update on a uniform input `z`. -/
private theorem expect_abs_piecewise_insert (g : (ι → Bool) → ℝ) (A : Finset ι) {i : ι}
    (hi : i ∉ A) :
    (𝔼 x : ι → Bool, 𝔼 y : ι → Bool,
      |g (A.piecewise y x) - g ((insert i A).piecewise y x)|) =
      𝔼 z : ι → Bool, 𝔼 b : Bool, |g z - g (Function.update z i b)| := by
  have hinv : Function.Involutive fun p : (ι → Bool) × (ι → Bool) =>
      (A.piecewise p.2 p.1, A.piecewise p.1 p.2) := fun ⟨x, y⟩ => by
    ext j <;> simp only [Finset.piecewise] <;> split_ifs <;> rfl
  simp_rw [Finset.piecewise_insert]
  rw [← Fintype.expect_prod_type fun p : (ι → Bool) × (ι → Bool) =>
      |g (A.piecewise p.2 p.1) - g (Function.update (A.piecewise p.2 p.1) i (p.2 i))|,
    Fintype.expect_equiv hinv.toPerm _
      (fun q => |g q.1 - g (Function.update q.1 i (q.2 i))|) fun p => by
        simp [Function.Involutive.coe_toPerm, Finset.piecewise_eq_of_notMem _ _ _ hi],
    Fintype.expect_prod_type]
  exact Finset.expect_congr rfl fun z _ => by
    simpa only [Function.update_self, Fintype.expect_const] using
      (Fintype.expect_expect_update (fun w => |g z - g (Function.update z i (w i))|) i).symm

omit [Fintype ι] in
private theorem queriesDistinctFrom_mono {B C : Finset ι} (hBC : B ⊆ C) :
    ∀ {t : DecisionTree ι β}, t.QueriesDistinctFrom C → t.QueriesDistinctFrom B
  | .leaf _, _ => trivial
  | .node r _ _, ⟨hr, hl, hl'⟩ =>
    ⟨fun h => hr (hBC h), queriesDistinctFrom_mono (Finset.insert_subset_insert r hBC) hl,
      queriesDistinctFrom_mono (Finset.insert_subset_insert r hBC) hl'⟩

/-- Read-once resampling telescope: the expected `L¹` change of `g` when resampling `t.queries x`
outside `A` is bounded by `∑ j, t.revealment j * 𝔼 z, 𝔼 b, |g z - g (update z j b)|`. -/
private theorem osss_step_bound (g : (ι → Bool) → ℝ) :
    ∀ (t : DecisionTree ι β) (A : Finset ι), t.QueriesDistinctFrom A →
      (𝔼 x : ι → Bool, 𝔼 y : ι → Bool,
        |g (A.piecewise y x) - g ((A ∪ t.queries x).piecewise y x)|) ≤
        ∑ j : ι, t.revealment j * 𝔼 z : ι → Bool, 𝔼 b : Bool, |g z - g (Function.update z j b)|
  | .leaf v, A, _ => by
    simp_rw [show ∀ x y, (A ∪ (DecisionTree.leaf v).queries x).piecewise y x = A.piecewise y x from
      fun x y => funext fun j => by simp [Finset.piecewise]]
    simp [DecisionTree.revealment]
  | .node i t₀ t₁, A, ⟨hi, h₀, h₁⟩ => by
    let F (x : ι → Bool) : ℝ := 𝔼 y : ι → Bool, |g ((insert i A).piecewise y x) -
      g ((A ∪ (DecisionTree.node i t₀ t₁).queries x).piecewise y x)|
    have hpw_upd (S : Finset ι) (hSi : i ∈ S) (x y : ι → Bool) (b : Bool) :
        S.piecewise y (Function.update x i b) = S.piecewise y x :=
      funext fun j => by by_cases hji : j = i <;> simp [Finset.piecewise, hji, hSi]
    have hbr (b : Bool) (hb : (cond b t₁ t₀).QueriesDistinctFrom (insert i A)) (x : ι → Bool) :
        F (Function.update x i b) = 𝔼 y : ι → Bool, |g ((insert i A).piecewise y x) -
          g ((insert i A ∪ (cond b t₁ t₀).queries x).piecewise y x)| :=
      Finset.expect_congr rfl fun y _ => by
        have hq := hb.queries_update_of_mem (Finset.mem_insert_self i A) x b
        rw [hpw_upd _ (Finset.mem_insert_self i A),
          show A ∪ (DecisionTree.node i t₀ t₁).queries (Function.update x i b) =
              insert i A ∪ (cond b t₁ t₀).queries x by
            cases b <;> dsimp only [cond] at hq ⊢ <;>
              simp [DecisionTree.queries, hq, Finset.insert_union],
          hpw_upd _ (Finset.mem_union_left _ (Finset.mem_insert_self i A))]
    have hsplit := expect_update_false_add_update_true F i
    simp only [hbr false h₀, hbr true h₁, Bool.cond_false, Bool.cond_true,
      Finset.expect_add_distrib] at hsplit
    refine (Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun y _ =>
      abs_sub_le _ (g ((insert i A).piecewise y x)) _).trans ?_
    simp only [Finset.expect_add_distrib,
      revealment_node_of_queriesDistinctFrom (queriesDistinctFrom_mono (B := {i}) (by simp) h₀)
        (queriesDistinctFrom_mono (B := {i}) (by simp) h₁),
      add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, div_mul_eq_mul_div, ← Finset.sum_div,
      ← expect_abs_piecewise_insert g A hi]
    linarith [osss_step_bound g t₀ (insert i A) h₀, osss_step_bound g t₁ (insert i A) h₁]

/-- For `g = signVal ∘ f`, the expected `L¹` change under a uniform bit update equals the Boolean
influence `influence j g`. -/
private theorem expect_abs_sub_update_signVal (f : (ι → Bool) → Bool) (j : ι) :
    (𝔼 z : ι → Bool, 𝔼 b : Bool, |signVal (f z) - signVal (f (Function.update z j b))|) =
      influence j (fun x => signVal (f x)) := by
  rw [influence_signVal]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [Fintype.expect_bool]
  cases hz : z j <;>
    simp only [Bool.not_false, Bool.not_true, hz ▸ Function.update_eq_self j z] <;>
    cases f z <;> cases f (Function.update z j _) <;> norm_num [signVal]

/-- **O'Donnell–Saks–Schramm–Servedio (OSSS) inequality (uniform cube)** for deterministic decision
trees [O'Donnell, Saks, Schramm, and Servedio, Theorem 1.1][ODonnellSaksSchrammServedio2005],
[O'Donnell, Section 8.6][ODonnell2014]: if `t` computes `f : (ι → Bool) → Bool`, then
`Var(signVal ∘ f) ≤ ∑ i, t.revealment i * influence i (signVal ∘ f)`. -/
theorem decisionTree_osss (f : (ι → Bool) → Bool) (t : DecisionTree ι Bool) (ht : t.Computes f) :
    𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2 ≤
      ∑ i : ι, t.revealment i * influence i (fun x => signVal (f x)) := by
  let t' := t.prune PartialAssignment.empty
  set g : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hdecouple : (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, g x * g (queryHybrid t' x y x)) =
      (𝔼 x : ι → Bool, g x) ^ 2 := by
    have ht' : t'.Computes f := fun x => (t.eval_prune_empty x).trans (ht x)
    rw [← Fintype.expect_prod_type fun p : (ι → Bool) × (ι → Bool) =>
        g p.fst * g (queryHybrid t' p.fst p.snd p.fst),
      Fintype.expect_equiv (involutive_queryHybrid_pair t').toPerm _
        (fun q => g q.fst * g q.snd) fun ⟨x, y⟩ => by
          simp [Function.Involutive.coe_toPerm, g,
            (ht' _).symm.trans ((eval_queryHybrid_self t' x y).trans (ht' x))],
      Fintype.expect_prod_type]
    simp [← Finset.mul_expect, ← Finset.expect_mul, sq]
  have hl1 : 𝔼 x : ι → Bool, (g x - 𝔼 y : ι → Bool, g y) ^ 2 ≤
      𝔼 x : ι → Bool, 𝔼 y : ι → Bool, |g x - g (queryHybrid t' x y x)| := by
    rw [Fintype.expect_sub_expect_sq, ← hdecouple,
      show (𝔼 x : ι → Bool, g x ^ 2) - 𝔼 x, 𝔼 y, g x * g (queryHybrid t' x y x) =
          𝔼 x, 𝔼 y, g x * (g x - g (queryHybrid t' x y x)) by
        simp_rw [mul_sub, Finset.expect_sub_distrib, Fintype.expect_const, ← sq]]
    refine Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun y _ =>
      (le_abs_self _).trans_eq (by rw [abs_mul, show |g x| = 1 by simp [g], one_mul])
  refine le_trans (b := ∑ i : ι, t'.revealment i * influence i g) (hl1.trans ?_) ?_
  · simpa only [Finset.piecewise_empty,
      show ∀ x y, (∅ ∪ t'.queries x).piecewise y x = queryHybrid t' x y x from
        fun x y => funext fun i => by simp [queryHybrid, Finset.piecewise],
      g, expect_abs_sub_update_signVal] using
      osss_step_bound g t' ∅ (t.queriesDistinctFrom_prune (by simp))
  · gcongr with i _
    · exact influence_nonneg i g
    · refine Finset.expect_le_expect fun x _ => ?_
      split_ifs with h1 h2 <;>
        first | exact absurd (t.queries_prune_empty_subset x h1) h2 | norm_num

/-- **O'Donnell–Saks–Schramm–Servedio (OSSS) inequality (uniform cube)** for zero-error randomized
decision trees
[O'Donnell, Saks, Schramm, and Servedio, Theorem 1.1][ODonnellSaksSchrammServedio2005],
[O'Donnell, Section 8.6][ODonnell2014]. -/
theorem randomizedDecisionTree_osss (f : (ι → Bool) → Bool) (μ : RandomizedDecisionTree ι Bool)
    (hμ : μ.Computes 0 f) :
    𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2 ≤
      ∑ i : ι, μ.revealment i * influence i (fun x => signVal (f x)) :=
  calc 𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2
      = ∑ t ∈ μ.weights.support, μ.weights t *
          𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2 := by
        rw [← Finset.sum_mul, show ∑ t ∈ μ.weights.support, μ.weights t = 1 from μ.total, one_mul]
    _ ≤ ∑ t ∈ μ.weights.support, μ.weights t *
          ∑ i : ι, t.revealment i * influence i (fun x => signVal (f x)) := by
        gcongr with t ht
        exact decisionTree_osss f t (RandomizedDecisionTree.computes_zero_iff.mp hμ t ht)
    _ = ∑ i : ι, μ.revealment i * influence i (fun x => signVal (f x)) := by
        sum_ring [RandomizedDecisionTree.revealment, Finsupp.sum]

end OSSS

/-! ### Benjamini–Schramm–Wilson average-error revealment inequality -/

section BSW

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Deterministic two-tree hybrid coupling: half the variance of `signVal ∘ f` is bounded by the
expected query intersection of `t₁` and `t₂` plus twice each tree's uniform error rate. -/
private theorem half_variance_le_revealment_add_err (f : (ι → Bool) → Bool)
    (t₁ t₂ : DecisionTree ι Bool) :
    (𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2) / 2 ≤
      (∑ i : ι, t₁.revealment i * t₂.revealment i) +
        2 * (𝔼 x : ι → Bool, if t₁.eval x = f x then (0 : ℝ) else 1) +
        2 * 𝔼 x : ι → Bool, if t₂.eval x = f x then (0 : ℝ) else 1 := by
  let err (t : DecisionTree ι Bool) (x : ι → Bool) : ℝ := if t.eval x = f x then 0 else 1
  have h0 (t : DecisionTree ι Bool) (u : ι → Bool) : 0 ≤ err t u := ite_nonneg le_rfl zero_le_one
  have hpt (x y : ι → Bool) : (if f x = f y then (0 : ℝ) else 1) ≤
      (#(t₁.queries x ∩ t₂.queries y) : ℝ) + err t₁ x + err t₂ y +
        err t₁ (queryHybrid t₁ x x y) + err t₂ (queryHybrid t₁ x x y) := by
    set z := queryHybrid t₁ x x y
    have hcard : (0 : ℝ) ≤ #(t₁.queries x ∩ t₂.queries y) := Nat.cast_nonneg _
    by_cases hd : Disjoint (t₁.queries x) (t₂.queries y)
    · have ht₂ : t₂.eval z = t₂.eval y := t₂.eval_eq_of_forall_mem_queries fun _ hi =>
        Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_right.mp hd hi)
      split_ifs with hxy
      · linarith [h0 t₁ x, h0 t₂ y, h0 t₁ z, h0 t₂ z]
      · have h1 : 1 ≤ err t₁ x + err t₂ y + err t₁ z + err t₂ z := by
          dsimp only [err]
          split_ifs with h1 h2 h3 h4 <;>
            first
            | exact absurd (h1.symm.trans ((eval_queryHybrid_self t₁ x y).symm.trans
                (h3.trans (h4.symm.trans (ht₂.trans h2))))) hxy
            | norm_num
        linarith
    · have hpos : (1 : ℝ) ≤ #(t₁.queries x ∩ t₂.queries y) := by
        exact_mod_cast Finset.one_le_card.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hd)
      split_ifs <;> linarith [h0 t₁ x, h0 t₂ y, h0 t₁ z, h0 t₂ z]
  have hinter : (𝔼 x : ι → Bool, 𝔼 y : ι → Bool, (#(t₁.queries x ∩ t₂.queries y) : ℝ)) =
      ∑ i : ι, t₁.revealment i * t₂.revealment i := by
    simp_rw [show ∀ x y, (#(t₁.queries x ∩ t₂.queries y) : ℝ) =
        ∑ i : ι, (if i ∈ t₁.queries x then (1 : ℝ) else 0) *
          (if i ∈ t₂.queries y then 1 else 0) from fun x y => by
      simp only [mul_ite, mul_one, mul_zero, ← ite_and, ← Finset.mem_inter,
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.inter_comm],
      Finset.expect_sum_comm, ← Finset.mul_expect, ← Finset.expect_mul]
    rfl
  have hvar : (𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2) =
      2 * 𝔼 x : ι → Bool, 𝔼 y : ι → Bool, if f x = f y then (0 : ℝ) else 1 := by
    rw [expect_sub_expect_sq_signVal, show (1 : ℝ) - (𝔼 x : ι → Bool, signVal (f x)) ^ 2 =
        𝔼 x, 𝔼 y, (1 - signVal (f x) * signVal (f y)) by
      simp [Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.expect_mul, sq]]
    simp_rw [Finset.mul_expect]
    exact Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ => by
      cases f x <;> cases f y <;> norm_num [signVal]
  have hle := Finset.expect_le_expect (s := Finset.univ) fun x _ =>
    Finset.expect_le_expect (s := Finset.univ) fun y _ => hpt x y
  simp_rw [Finset.expect_add_distrib, Fintype.expect_const] at hle
  rw [hinter, expect_queryHybrid t₁ (err t₁), expect_queryHybrid t₁ (err t₂)] at hle
  linarith

/-- **Benjamini–Schramm–Wilson average-error revealment inequality** for randomized decision trees
[Benjamini, Schramm, and Wilson, Theorem 2(1) and Section 3][BenjaminiSchrammWilson2005]: for any
`f : (ι → Bool) → Bool` and any `μ : RandomizedDecisionTree ι Bool`,
`(1 / 8) * Var(signVal ∘ f) - (1 / 4) * |ι| * μ.maxRevealment ^ 2 ≤ μ.avgError f`. -/
theorem randomizedDecisionTree_bsw (f : (ι → Bool) → Bool) (μ : RandomizedDecisionTree ι Bool) :
    (1 / 8 : ℝ) * (𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2) -
        (1 / 4 : ℝ) * (Fintype.card ι : ℝ) * μ.maxRevealment ^ 2 ≤
      μ.avgError f := by
  set v : ℝ := 𝔼 x : ι → Bool, (signVal (f x) - 𝔼 y : ι → Bool, signVal (f y)) ^ 2
  set S := μ.weights.support
  let err (t : DecisionTree ι Bool) : ℝ := 𝔼 x : ι → Bool, if t.eval x = f x then (0 : ℝ) else 1
  have htot : ∑ t ∈ S, μ.weights t = 1 := μ.total
  have hpair : v / 2 ≤ (∑ i : ι, μ.revealment i ^ 2) + 4 * μ.avgError f :=
    calc v / 2
        = ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (v / 2) := by
          rw [show ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ * (v / 2) =
            (∑ t₁ ∈ S, μ.weights t₁) * (∑ t₂ ∈ S, μ.weights t₂) * (v / 2) by sum_ring, htot]
          ring
      _ ≤ ∑ t₁ ∈ S, ∑ t₂ ∈ S, μ.weights t₁ * μ.weights t₂ *
            ((∑ i : ι, t₁.revealment i * t₂.revealment i) + 2 * err t₁ + 2 * err t₂) := by
          gcongr with t₁ _ t₂ _
          exact half_variance_le_revealment_add_err f t₁ t₂
      _ = (∑ i : ι, μ.revealment i ^ 2) +
            (∑ t₂ ∈ S, μ.weights t₂) * (2 * ∑ t₁ ∈ S, μ.weights t₁ * err t₁) +
            (∑ t₁ ∈ S, μ.weights t₁) * (2 * ∑ t₂ ∈ S, μ.weights t₂ * err t₂) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1 <;> sum_ring [RandomizedDecisionTree.revealment, Finsupp.sum, sq, S]
          · sum_ring
      _ = (∑ i : ι, μ.revealment i ^ 2) + 4 * μ.avgError f := by
          rw [htot, show ∑ t ∈ S, μ.weights t * err t = μ.avgError f by
            simp only [RandomizedDecisionTree.avgError, RandomizedDecisionTree.errorProb_eq_sum,
              Finsupp.sum, Finset.expect_sum_comm, Finset.mul_expect, err, S]]
          ring
  linarith [hpair, show ∑ i : ι, μ.revealment i ^ 2 ≤
        (Fintype.card ι : ℝ) * μ.maxRevealment ^ 2 from
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (μ.revealment_nonneg i)
        (μ.revealment_le_maxRevealment i) 2).trans_eq (by simp)]

end BSW

end QueryComplexity

end Cslib
