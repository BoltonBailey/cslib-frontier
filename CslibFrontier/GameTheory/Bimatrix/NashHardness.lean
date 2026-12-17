/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.GameTheory.Bimatrix.FNP
public import CslibFrontier.GameTheory.Bimatrix.Symmetric
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Lattice

/-!
# NP-hardness of Nash equilibrium decision problems

This module formalizes the `NP`-hardness direction of [Papadimitriou2007], Section 2.2.2,
Theorem 2.3 (p. 33; originally Gilboa and Zemel, with the symmetric SAT reduction of Conitzer and
Sandholm sketched on p. 33): even for symmetric two-player games, deciding whether a game admits

1. at least two distinct mixed Nash equilibria (`BimatrixCode.SymGameHasTwoNash`),
2. a mixed Nash equilibrium in which player 1 receives payoff at least `u`
   (`BimatrixCode.SymGameHasNashPayoffGe`),
3. a mixed Nash equilibrium in which the two players receive total payoff at least `u`
   (`BimatrixCode.SymGameHasNashTotalPayoffGe`),
4. a mixed Nash equilibrium whose support has size strictly greater than `k`
   (`BimatrixCode.SymGameHasNashSupportGt`),
5. a mixed Nash equilibrium whose support contains a given pure strategy `s`
   (`BimatrixCode.SymGameHasNashSupportContains`), or
6. a mixed Nash equilibrium whose support omits a given pure strategy `s`
   (`BimatrixCode.SymGameHasNashSupportOmits`)

is `NP`-hard under native multi-tape Turing-machine polynomial-time many-one reductions from `SAT`.
Proving `NP` membership (`InNP`) for these six real-valued Nash decision problems (completing
`NP`-completeness) remains open under #7789.

## Construction

For a CNF formula `φ : CNF (Fin N)` with `2 ≤ N`, `BimatrixGame.gilboaZemelGame N φ` is the
symmetric two-player game `⟨A, Aᵀ⟩` on `GilboaZemelStrategy N φ.length` (literal strategies
`lit v b`, variable-penalty strategies `var v`, clause-penalty strategies `cl c`, and default
strategy `default`) with integer payoffs:

* `A (lit v b) (lit v' b') = 0` if `v = v' ∧ b ≠ b'`, else `N - 1`;
* `A (lit v b) other = -2` for `other ∈ {var, cl, default}`;
* `A (var v) (lit v' b') = 0` if `v = v'`, else `N`; `A (var v) other = -1`;
* `A (cl c) (lit v' b') = 0` if `(v', b') ∈ φ[c]`, else `N`; `A (cl c) other = -1`;
* `A default s = 1` for all `s`.

The theorem `BimatrixGame.isNash_gilboaZemelGame_iff` classifies **all** mixed Nash equilibria
(symmetric and asymmetric alike): `(x, y)` is a Nash equilibrium of `gilboaZemelGame N φ` if and
only if either `(x, y) = (Pi.single .default 1, Pi.single .default 1)` (payoffs `(1, 1)`, support
`{.default}` of size `1`), or `x = y = gilboaZemelAssignmentStrategy φ.length α` for a satisfying
truth assignment `α` of `φ` (payoffs `(N - 1, N - 1)`, support `{lit v (α v)}` of size `N`).

Compacting an arbitrary `φ : CNF ℕ` and padding with three forced-true dummy variables `0, 1, 2`
ensures `N ≥ 3` (hence `N - 1 ≥ 2 > 1`, total payoff `2(N - 1) ≥ 4 > 2`, support size `N ≥ 3 > 1`,
and `lit 0 true` in every satisfying support) and yields a single polynomial-time computable
symmetric `BimatrixCode` reducing `SAT` to all six problems simultaneously.

## Main definitions

* `Cslib.GameTheory.BimatrixGame.GilboaZemelStrategy`, `gilboaZemelGame`,
  `gilboaZemelAssignmentStrategy`: the Conitzer–Sandholm symmetric game for a CNF formula and the
  uniform mixed strategy on a truth assignment.
* `Cslib.GameTheory.BimatrixThresholdInstance`, `encBimatrixThresholdInstance`: encoded pair of a
  rational bimatrix game and a rational payoff threshold.
* `Cslib.GameTheory.BimatrixSupportBoundInstance`, `encBimatrixSupportBoundInstance`: encoded pair
  of a rational bimatrix game and a binary natural support-size threshold.
* `Cslib.GameTheory.BimatrixStrategyIndexInstance`, `encBimatrixStrategyIndexInstance`: encoded
  pair of a rational bimatrix game and a binary natural pure-strategy index.
* `Cslib.GameTheory.BimatrixCode.SymGameHasTwoNash`, `SymGameHasNashPayoffGe`,
  `SymGameHasNashTotalPayoffGe`, `SymGameHasNashSupportGt`, `SymGameHasNashSupportContains`,
  `SymGameHasNashSupportOmits`: the six symmetric two-player Nash decision problems of
  [Papadimitriou2007], Theorem 2.3 (p. 33).

## Main results

* `Cslib.GameTheory.BimatrixGame.isNash_gilboaZemelGame_iff`: complete classification of all
  (symmetric and asymmetric) mixed Nash equilibria of `gilboaZemelGame N φ` for `2 ≤ N`.
* `Cslib.GameTheory.BimatrixCode.polyTimeReducible_SAT_SymGameHasTwoNash`,
  `polyTimeReducible_SAT_SymGameHasNashPayoffGe`,
  `polyTimeReducible_SAT_SymGameHasNashTotalPayoffGe`,
  `polyTimeReducible_SAT_SymGameHasNashSupportGt`,
  `polyTimeReducible_SAT_SymGameHasNashSupportContains`,
  `polyTimeReducible_SAT_SymGameHasNashSupportOmits`: polynomial-time many-one reductions from
  `SAT` to all six problems.
* `Cslib.GameTheory.BimatrixCode.SymGameHasTwoNash_npHard`, `SymGameHasNashPayoffGe_npHard`,
  `SymGameHasNashTotalPayoffGe_npHard`, `SymGameHasNashSupportGt_npHard`,
  `SymGameHasNashSupportContains_npHard`, `SymGameHasNashSupportOmits_npHard`: `NP`-hardness of
  all six Nash equilibrium decision problems on symmetric two-player rational games
  ([Papadimitriou2007], Theorem 2.3, p. 33; `InNP` remains open under #7789).

## References

* [C. H. Papadimitriou, *The Complexity of Finding Nash Equilibria*][Papadimitriou2007],
  Section 2.2.2, Theorem 2.3, p. 33
-/

public section

open Finset Matrix

namespace Cslib.GameTheory.BimatrixGame

/-! ### Section 1: The Conitzer–Sandholm symmetric game for CNF formulas -/

section GilboaZemelGame

open Cslib.Logic.PL

/-- Pure strategies of the Conitzer–Sandholm symmetric game for a CNF formula with `N` variables
and `M` clauses ([Papadimitriou2007], Section 2.2.2, p. 33). -/
inductive GilboaZemelStrategy (N M : ℕ) where
  /-- Literal `(v, b)` for variable `v : Fin N` and polarity `b : Bool`. -/
  | lit (v : Fin N) (b : Bool)
  /-- Variable-penalty strategy for variable `v : Fin N`. -/
  | var (v : Fin N)
  /-- Clause-penalty strategy for clause `c : Fin M`. -/
  | cl (c : Fin M)
  /-- Default strategy (denoted `d` in [Papadimitriou2007], p. 33). -/
  | default
  deriving DecidableEq, Repr

private def gilboaZemelStrategyEquiv (N M : ℕ) :
    GilboaZemelStrategy N M ≃ (Fin N × Bool) ⊕ Fin N ⊕ Fin M ⊕ Unit where
  toFun
    | .lit v b => Sum.inl (v, b)
    | .var v => Sum.inr (Sum.inl v)
    | .cl c => Sum.inr (Sum.inr (Sum.inl c))
    | .default => Sum.inr (Sum.inr (Sum.inr ()))
  invFun
    | Sum.inl (v, b) => .lit v b
    | Sum.inr (Sum.inl v) => .var v
    | Sum.inr (Sum.inr (Sum.inl c)) => .cl c
    | Sum.inr (Sum.inr (Sum.inr ())) => .default
  left_inv s := by cases s <;> rfl
  right_inv x := by
    rcases x with ⟨v, b⟩ | v | c | ⟨⟩ <;> rfl

instance (N M : ℕ) : Fintype (GilboaZemelStrategy N M) :=
  Fintype.ofEquiv ((Fin N × Bool) ⊕ Fin N ⊕ Fin M ⊕ Unit)
    { toFun := fun
        | Sum.inl (v, b) => .lit v b
        | Sum.inr (Sum.inl v) => .var v
        | Sum.inr (Sum.inr (Sum.inl c)) => .cl c
        | Sum.inr (Sum.inr (Sum.inr ())) => .default
      invFun := fun
        | .lit v b => Sum.inl (v, b)
        | .var v => Sum.inr (Sum.inl v)
        | .cl c => Sum.inr (Sum.inr (Sum.inl c))
        | .default => Sum.inr (Sum.inr (Sum.inr ()))
      left_inv := fun x => by rcases x with ⟨v, b⟩ | v | c | ⟨⟩ <;> rfl
      right_inv := fun s => by cases s <;> rfl }

private theorem sum_gilboaZemelStrategy {N M : ℕ} {α : Type*} [AddCommMonoid α]
    (f : GilboaZemelStrategy N M → α) :
    ∑ s : GilboaZemelStrategy N M, f s =
      (∑ v : Fin N, (f (.lit v true) + f (.lit v false))) +
        (∑ v : Fin N, f (.var v)) + (∑ c : Fin M, f (.cl c)) + f .default := by
  rw [Fintype.sum_equiv (gilboaZemelStrategyEquiv N M) f
    (fun x => f ((gilboaZemelStrategyEquiv N M).symm x)) (fun s => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
    gilboaZemelStrategyEquiv, Equiv.coe_fn_symm_mk]
  ac_rfl

/-- The Conitzer–Sandholm symmetric bimatrix game `⟨A, Aᵀ⟩` associated to a CNF formula
`φ : CNF (Fin N)` ([Papadimitriou2007], Section 2.2.2, p. 33). -/
noncomputable def gilboaZemelGame (N : ℕ) (φ : CNF (Fin N)) :
    BimatrixGame (GilboaZemelStrategy N φ.length) (GilboaZemelStrategy N φ.length) :=
  ofSymmetric <| Matrix.of fun s₁ s₂ =>
    match s₁, s₂ with
    | .default, _ => 1
    | .lit v b, .lit v' b' => if v = v' ∧ b ≠ b' then 0 else (N : ℝ) - 1
    | .lit _ _, _ => -2
    | .var v, .lit v' _ => if v = v' then 0 else (N : ℝ)
    | .var _, _ => -1
    | .cl c, .lit v' b' => if (v', b') ∈ φ[c.val] then 0 else (N : ℝ)
    | .cl _, _ => -1

theorem isSymmetric_gilboaZemelGame (N : ℕ) (φ : CNF (Fin N)) :
    (gilboaZemelGame N φ).IsSymmetric :=
  isSymmetric_ofSymmetric _

@[simp]
theorem gilboaZemelGame_A_default (N : ℕ) (φ : CNF (Fin N))
    (s : GilboaZemelStrategy N φ.length) :
    (gilboaZemelGame N φ).A .default s = 1 := by
  cases s <;> simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_lit_lit (N : ℕ) (φ : CNF (Fin N))
    (v v' : Fin N) (b b' : Bool) :
    (gilboaZemelGame N φ).A (.lit v b) (.lit v' b') =
      if v = v' ∧ b ≠ b' then 0 else (N : ℝ) - 1 := by
  simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_lit_var (N : ℕ) (φ : CNF (Fin N)) (v v' : Fin N) (b : Bool) :
    (gilboaZemelGame N φ).A (.lit v b) (.var v') = -2 := by simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_lit_cl (N : ℕ) (φ : CNF (Fin N)) (v : Fin N) (b : Bool)
    (c : Fin φ.length) :
    (gilboaZemelGame N φ).A (.lit v b) (.cl c) = -2 := by simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_lit_default (N : ℕ) (φ : CNF (Fin N)) (v : Fin N) (b : Bool) :
    (gilboaZemelGame N φ).A (.lit v b) .default = -2 := by simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_var_lit (N : ℕ) (φ : CNF (Fin N)) (v v' : Fin N) (b' : Bool) :
    (gilboaZemelGame N φ).A (.var v) (.lit v' b') = if v = v' then 0 else (N : ℝ) := by
  simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_var_var (N : ℕ) (φ : CNF (Fin N)) (v v' : Fin N) :
    (gilboaZemelGame N φ).A (.var v) (.var v') = -1 := by simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_var_cl (N : ℕ) (φ : CNF (Fin N)) (v : Fin N) (c : Fin φ.length) :
    (gilboaZemelGame N φ).A (.var v) (.cl c) = -1 := by simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_var_default (N : ℕ) (φ : CNF (Fin N)) (v : Fin N) :
    (gilboaZemelGame N φ).A (.var v) .default = -1 := by simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_cl_lit (N : ℕ) (φ : CNF (Fin N)) (c : Fin φ.length) (v' : Fin N)
    (b' : Bool) :
    (gilboaZemelGame N φ).A (.cl c) (.lit v' b') =
      if (v', b') ∈ φ[c.val] then 0 else (N : ℝ) := by simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_cl_var (N : ℕ) (φ : CNF (Fin N)) (c : Fin φ.length) (v' : Fin N) :
    (gilboaZemelGame N φ).A (.cl c) (.var v') = -1 := by simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_cl_cl (N : ℕ) (φ : CNF (Fin N)) (c c' : Fin φ.length) :
    (gilboaZemelGame N φ).A (.cl c) (.cl c') = -1 := by simp [gilboaZemelGame]

@[simp]
theorem gilboaZemelGame_A_cl_default (N : ℕ) (φ : CNF (Fin N)) (c : Fin φ.length) :
    (gilboaZemelGame N φ).A (.cl c) .default = -1 := by simp [gilboaZemelGame]

/-- The uniform mixed strategy putting probability `1 / N` on each literal `lit v (α v)` selected
by truth assignment `α : Fin N → Bool`, and `0` on all other strategies. -/
noncomputable def gilboaZemelAssignmentStrategy {N : ℕ} (M : ℕ) (α : Fin N → Bool) :
    GilboaZemelStrategy N M → ℝ
  | .lit v b => if α v = b then 1 / (N : ℝ) else 0
  | _ => 0

@[simp]
theorem gilboaZemelAssignmentStrategy_lit {N : ℕ} (M : ℕ) (α : Fin N → Bool) (v : Fin N)
    (b : Bool) :
    gilboaZemelAssignmentStrategy M α (.lit v b) = if α v = b then 1 / (N : ℝ) else 0 := by
  rw [gilboaZemelAssignmentStrategy]

@[simp]
theorem gilboaZemelAssignmentStrategy_var {N : ℕ} (M : ℕ) (α : Fin N → Bool) (v : Fin N) :
    gilboaZemelAssignmentStrategy M α (.var v) = 0 := by simp [gilboaZemelAssignmentStrategy]

@[simp]
theorem gilboaZemelAssignmentStrategy_cl {N : ℕ} (M : ℕ) (α : Fin N → Bool) (c : Fin M) :
    gilboaZemelAssignmentStrategy M α (.cl c) = 0 := by simp [gilboaZemelAssignmentStrategy]

@[simp]
theorem gilboaZemelAssignmentStrategy_default {N : ℕ} (M : ℕ) (α : Fin N → Bool) :
    gilboaZemelAssignmentStrategy M α .default = 0 := by simp [gilboaZemelAssignmentStrategy]

/-- Probability mass a mixed strategy places on the two literals of variable `v`. -/
private def varMass {N M : ℕ} (y : GilboaZemelStrategy N M → ℝ) (v : Fin N) : ℝ :=
  y (.lit v true) + y (.lit v false)

/-- Total probability mass a mixed strategy places on literal strategies. -/
private def litMass {N M : ℕ} (y : GilboaZemelStrategy N M → ℝ) : ℝ :=
  ∑ v : Fin N, varMass y v

private theorem varMass_assignment {N M : ℕ} (α : Fin N → Bool) (v : Fin N) :
    varMass (gilboaZemelAssignmentStrategy M α) v = 1 / (N : ℝ) := by
  cases h : α v <;> simp [varMass, h]

private theorem litMass_assignment {N M : ℕ} (hN : 0 < N) (α : Fin N → Bool) :
    litMass (gilboaZemelAssignmentStrategy M α) = 1 := by
  simp [litMass, varMass_assignment, nsmul_eq_mul, hN.ne']

/-- For `0 < N`, `gilboaZemelAssignmentStrategy M α` is a valid mixed strategy. -/
theorem isMixedStrategy_gilboaZemelAssignmentStrategy {N : ℕ} (hN : 0 < N) (M : ℕ)
    (α : Fin N → Bool) :
    IsMixedStrategy (gilboaZemelAssignmentStrategy M α) := by
  refine isMixedStrategy_iff.2 ⟨fun s => ?_, ?_⟩
  · cases s with
    | lit v b => simp only [gilboaZemelAssignmentStrategy_lit]; split_ifs <;> positivity
    | _ => simp
  · simp only [sum_gilboaZemelStrategy, gilboaZemelAssignmentStrategy_var,
      gilboaZemelAssignmentStrategy_cl, gilboaZemelAssignmentStrategy_default, sum_const_zero,
      add_zero]
    exact litMass_assignment hN α

/-- The support of `gilboaZemelAssignmentStrategy M α` has cardinality `N` whenever `0 < N`. -/
theorem ncard_support_gilboaZemelAssignmentStrategy {N : ℕ} (hN : 0 < N) (M : ℕ)
    (α : Fin N → Bool) :
    (Function.support (gilboaZemelAssignmentStrategy M α)).ncard = N := by
  have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hsupp : Function.support (gilboaZemelAssignmentStrategy M α) =
      Set.range (fun v : Fin N => GilboaZemelStrategy.lit (M := M) v (α v)) := by
    ext s
    simp only [Function.mem_support, Set.mem_range]
    cases s with
    | lit v b =>
      simp only [gilboaZemelAssignmentStrategy_lit, GilboaZemelStrategy.lit.injEq]
      constructor
      · intro h
        by_cases hb : α v = b
        · exact ⟨v, rfl, hb⟩
        · simp [hb] at h
      · rintro ⟨v', rfl, rfl⟩
        simpa using hpos.ne'
    | var _ => simp
    | cl _ => simp
    | default => simp
  rw [hsupp, Set.ncard_range_of_injective (fun u v h => by injection h), Nat.card_fin]

/-! #### Expected row-payoff formulas for `gilboaZemelGame` -/

private theorem nonLitMass_eq {N M : ℕ} {y : GilboaZemelStrategy N M → ℝ}
    (hy : IsMixedStrategy y) :
    (∑ v : Fin N, y (.var v)) + (∑ c : Fin M, y (.cl c)) + y .default = 1 - litMass y := by
  have hsum := hy.sum_eq_one
  rw [sum_gilboaZemelStrategy] at hsum
  dsimp only [litMass, varMass]
  linarith

private theorem litMass_le_one {N M : ℕ} {y : GilboaZemelStrategy N M → ℝ}
    (hy : IsMixedStrategy y) : litMass y ≤ 1 := by
  have hnn : 0 ≤ (∑ v : Fin N, y (.var v)) + (∑ c : Fin M, y (.cl c)) + y .default :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => hy.nonneg _)
      (Finset.sum_nonneg fun _ _ => hy.nonneg _)) (hy.nonneg _)
  linarith [nonLitMass_eq hy]

private theorem mulVec_default {N : ℕ} (φ : CNF (Fin N))
    {y : GilboaZemelStrategy N φ.length → ℝ} (hy : IsMixedStrategy y) :
    ((gilboaZemelGame N φ).A *ᵥ y) .default = 1 := by
  simp only [mulVec, dotProduct, gilboaZemelGame_A_default, one_mul, hy.sum_eq_one]

private theorem mulVec_lit {N : ℕ} (φ : CNF (Fin N))
    {y : GilboaZemelStrategy N φ.length → ℝ} (hy : IsMixedStrategy y) (v : Fin N) (b : Bool) :
    ((gilboaZemelGame N φ).A *ᵥ y) (.lit v b) =
      ((N : ℝ) - 1) * (litMass y - y (.lit v (!b))) - 2 * (1 - litMass y) := by
  change ∑ s, (gilboaZemelGame N φ).A (.lit v b) s * y s = _
  rw [sum_gilboaZemelStrategy]
  simp only [gilboaZemelGame_A_lit_lit, gilboaZemelGame_A_lit_var, gilboaZemelGame_A_lit_cl,
    gilboaZemelGame_A_lit_default]
  have hterm (v' : Fin N) :
      (if v = v' ∧ b ≠ true then (0 : ℝ) else (N : ℝ) - 1) * y (.lit v' true) +
        (if v = v' ∧ b ≠ false then (0 : ℝ) else (N : ℝ) - 1) * y (.lit v' false) =
        ((N : ℝ) - 1) * (y (.lit v' true) + y (.lit v' false)) -
          if v' = v then ((N : ℝ) - 1) * y (.lit v (!b)) else 0 := by
    by_cases hv : v' = v
    · subst hv; cases b <;> simp <;> ring
    · have hv' : v ≠ v' := Ne.symm hv
      simp [hv, hv']; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← nonLitMass_eq hy]
  sum_ring [litMass, varMass]

private theorem mulVec_var {N : ℕ} (φ : CNF (Fin N))
    {y : GilboaZemelStrategy N φ.length → ℝ} (hy : IsMixedStrategy y) (v : Fin N) :
    ((gilboaZemelGame N φ).A *ᵥ y) (.var v) =
      (N : ℝ) * (litMass y - varMass y v) - (1 - litMass y) := by
  change ∑ s, (gilboaZemelGame N φ).A (.var v) s * y s = _
  rw [sum_gilboaZemelStrategy]
  simp only [gilboaZemelGame_A_var_lit, gilboaZemelGame_A_var_var, gilboaZemelGame_A_var_cl,
    gilboaZemelGame_A_var_default]
  have hterm (v' : Fin N) :
      (if v = v' then (0 : ℝ) else (N : ℝ)) * y (.lit v' true) +
        (if v = v' then (0 : ℝ) else (N : ℝ)) * y (.lit v' false) =
        (N : ℝ) * (y (.lit v' true) + y (.lit v' false)) -
          if v' = v then (N : ℝ) * varMass y v else 0 := by
    by_cases hv : v' = v
    · subst hv; simp [varMass]
    · have hv' : v ≠ v' := Ne.symm hv
      simp [hv, hv']; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← nonLitMass_eq hy]
  sum_ring [litMass, varMass]

private theorem mulVec_cl {N : ℕ} (φ : CNF (Fin N))
    {y : GilboaZemelStrategy N φ.length → ℝ} (hy : IsMixedStrategy y) (c : Fin φ.length) :
    ((gilboaZemelGame N φ).A *ᵥ y) (.cl c) =
      (∑ v' : Fin N,
        ((if (v', true) ∈ φ[c.val] then (0 : ℝ) else (N : ℝ)) * y (.lit v' true) +
          (if (v', false) ∈ φ[c.val] then (0 : ℝ) else (N : ℝ)) * y (.lit v' false))) -
        (1 - litMass y) := by
  change ∑ s, (gilboaZemelGame N φ).A (.cl c) s * y s = _
  rw [sum_gilboaZemelStrategy]
  simp only [gilboaZemelGame_A_cl_lit, gilboaZemelGame_A_cl_var, gilboaZemelGame_A_cl_cl,
    gilboaZemelGame_A_cl_default, ← Finset.mul_sum]
  have hnon := nonLitMass_eq hy
  linarith

/-- A clause deviation against a uniform assignment earns one point for each variable whose
selected literal is absent. Its payoff is at most `N - 1` exactly when the clause holds. -/
private theorem mulVec_cl_assignment_le_iff {N : ℕ} (hN : 0 < N) (φ : CNF (Fin N))
    (α : Fin N → Bool) (c : Fin φ.length) :
    ((gilboaZemelGame N φ).A *ᵥ gilboaZemelAssignmentStrategy φ.length α) (.cl c) ≤ (N : ℝ) - 1 ↔
      φ[c.val].eval α = true := by
  let satisfiedVars := univ.filter fun v : Fin N => (v, α v) ∈ φ[c.val]
  have hpay : ((gilboaZemelGame N φ).A *ᵥ gilboaZemelAssignmentStrategy φ.length α) (.cl c) =
      (N : ℝ) - satisfiedVars.card := calc
    _ = ∑ v : Fin N, (1 - if (v, α v) ∈ φ[c.val] then (1 : ℝ) else 0) := by
      rw [mulVec_cl φ (isMixedStrategy_gilboaZemelAssignmentStrategy hN _ α), litMass_assignment hN,
        sub_self, sub_zero]
      refine Finset.sum_congr rfl fun v _ => ?_
      cases h : α v <;> simp [h, ite_mul, sub_ite, hN.ne']
    _ = _ := by simp [satisfiedVars, Finset.sum_sub_distrib]
  rw [hpay, sub_le_sub_iff_left, ← Nat.cast_one (R := ℝ), Nat.cast_le, Nat.succ_le_iff,
    Finset.card_pos, Clause.eval_eq_true_iff]
  simp [satisfiedVars, Finset.Nonempty, Prod.exists]

/-- Player 1's payoff at the default pure profile `(default, default)` is `1`. -/
theorem payoff₁_gilboaZemelGame_default (N : ℕ) (φ : CNF (Fin N)) :
    (gilboaZemelGame N φ).payoff₁ (Pi.single .default 1) (Pi.single .default 1) = 1 := by
  rw [payoff₁_eq_dotProduct, single_dotProduct, one_mul,
    mulVec_default φ (isMixedStrategy_single .default)]

/-- Player 1's payoff at `(uniform α, uniform α)` is `N - 1` whenever `0 < N`. -/
theorem payoff₁_gilboaZemelGame_assignment {N : ℕ} (hN : 0 < N) (φ : CNF (Fin N))
    (α : Fin N → Bool) :
    (gilboaZemelGame N φ).payoff₁ (gilboaZemelAssignmentStrategy φ.length α)
        (gilboaZemelAssignmentStrategy φ.length α) = (N : ℝ) - 1 := by
  set x := gilboaZemelAssignmentStrategy φ.length α
  have hx : IsMixedStrategy x := isMixedStrategy_gilboaZemelAssignmentStrategy hN φ.length α
  have hxL : litMass x = 1 := litMass_assignment hN α
  rw [payoff₁_eq_dotProduct]
  refine hx.dotProduct_eq_of_forall_pos fun s hs => ?_
  cases s with
  | lit v b =>
    have hb : α v = b := by
      by_contra hne
      simp [x, hne] at hs
    rw [mulVec_lit φ hx v b, hxL]
    have hopp : x (.lit v (!b)) = 0 := by
      simp [x, hb]
    rw [hopp]
    ring
  | var _ => simp [x] at hs
  | cl _ => simp [x] at hs
  | default => simp [x] at hs

/-! #### Complete Nash equilibrium characterization -/

/-- If `x` has zero literal mass, then `default` is the unique pure best response to `x`, forcing
any best response `y` to be `Pi.single .default 1`. -/
private theorem eq_pure_default_of_litMass_eq_zero {N : ℕ} (φ : CNF (Fin N))
    {x y : GilboaZemelStrategy N φ.length → ℝ} (hx : IsMixedStrategy x)
    (hxL : litMass x = 0) (hbr : (gilboaZemelGame N φ).IsBestResponse₁ y x) :
    y = Pi.single .default 1 := by
  have hxLit0 (v : Fin N) (b : Bool) : x (.lit v b) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun v' _ =>
      add_nonneg (hx.nonneg (.lit v' true)) (hx.nonneg (.lit v' false))).1 hxL v (Finset.mem_univ v)
    cases b
    · linarith [hx.nonneg (.lit v true), hx.nonneg (.lit v false)]
    · linarith [hx.nonneg (.lit v true), hx.nonneg (.lit v false)]
  have hlt (s : GilboaZemelStrategy N φ.length) (hs : s ≠ .default) :
      ((gilboaZemelGame N φ).A *ᵥ x) s < ((gilboaZemelGame N φ).A *ᵥ x) .default := by
    rw [mulVec_default φ hx]
    cases s with
    | lit v b => rw [mulVec_lit φ hx v b, hxL, hxLit0]; norm_num
    | var v => rw [mulVec_var φ hx v, hxL]; simp [varMass, hxLit0]
    | cl c => rw [mulVec_cl φ hx c, hxL]; simp [hxLit0]
    | default => exact absurd rfl hs
  have hy0 (s : GilboaZemelStrategy N φ.length) (hs : s ≠ .default) : y s = 0 := by
    by_contra hne
    have hpos : 0 < y s := lt_of_le_of_ne (hbr.isMixedStrategy.nonneg s) (Ne.symm hne)
    have hopt := isPureBestResponse₁_iff.1 ((isBestResponse₁_iff.1 hbr).2 s hpos) .default
    linarith [hlt s hs]
  funext s
  by_cases hs : s = .default
  · subst hs
    have hsum := hbr.isMixedStrategy.sum_eq_one
    rw [Finset.sum_eq_single .default (fun s' _ hs' => hy0 s' hs') (by simp)] at hsum
    simpa using hsum
  · simp [hs, hy0 s hs]

/-- Step 1: whenever `1 ≤ N` and `y` places mass strictly less than `1` on literals, every Nash
equilibrium `(x, y)` must equal `(Pi.single .default 1, Pi.single .default 1)`. -/
private theorem eq_default_of_litMass_lt_one {N : ℕ} (hN : 1 ≤ N) (φ : CNF (Fin N))
    {x y : GilboaZemelStrategy N φ.length → ℝ}
    (hNash : (gilboaZemelGame N φ).IsNash x y) (hyL : litMass y < 1) :
    x = Pi.single .default 1 ∧ y = Pi.single .default 1 := by
  have hsym := isSymmetric_gilboaZemelGame N φ
  have hbr₁ : (gilboaZemelGame N φ).IsBestResponse₁ x y := (isNash_iff.1 hNash).1
  have hbr₂ : (gilboaZemelGame N φ).IsBestResponse₁ y x :=
    hsym.isBestResponse₂_iff_isBestResponse₁.1 (isNash_iff.1 hNash).2
  have hx := hbr₁.isMixedStrategy
  have hy := hbr₂.isMixedStrategy
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.1 hN
  obtain ⟨v₀, hv₀min⟩ := Finite.exists_min (varMass y)
  have hN_mul_le : (N : ℝ) * varMass y v₀ ≤ litMass y := by
    calc (N : ℝ) * varMass y v₀
        = ∑ _v : Fin N, varMass y v₀ := by simp [Finset.sum_const]
      _ ≤ ∑ v : Fin N, varMass y v := Finset.sum_le_sum fun v _ => hv₀min v
      _ = litMass y := rfl
  have hvar_ge :
      ((N : ℝ) - 1) * litMass y - (1 - litMass y) ≤ ((gilboaZemelGame N φ).A *ᵥ y) (.var v₀) := by
    rw [mulVec_var φ hy v₀]
    nlinarith
  have hlit_lt (v : Fin N) (b : Bool) :
      ((gilboaZemelGame N φ).A *ᵥ y) (.lit v b) < ((gilboaZemelGame N φ).A *ᵥ y) (.var v₀) := by
    rw [mulVec_lit φ hy v b]
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by cast_linarith only [hN]
    have hprod : 0 ≤ ((N : ℝ) - 1) * y (.lit v (!b)) := mul_nonneg hN1 (hy.nonneg _)
    linarith
  have hxLit0 (v : Fin N) (b : Bool) : x (.lit v b) = 0 := by
    by_contra hne
    have hpos : 0 < x (.lit v b) := lt_of_le_of_ne (hx.nonneg _) (Ne.symm hne)
    have hopt :=
      isPureBestResponse₁_iff.1 ((isBestResponse₁_iff.1 hbr₁).2 (.lit v b) hpos) (.var v₀)
    linarith [hlit_lt v b]
  have hxL0 : litMass x = 0 := by simp [litMass, varMass, hxLit0]
  have hy_eq : y = Pi.single .default 1 := eq_pure_default_of_litMass_eq_zero φ hx hxL0 hbr₂
  have hyL0 : litMass y = 0 := by simp [hy_eq, litMass, varMass]
  have hx_eq : x = Pi.single .default 1 := eq_pure_default_of_litMass_eq_zero φ hy hyL0 hbr₁
  exact ⟨hx_eq, hy_eq⟩

/-- Step 3 half: when `2 ≤ N`, `x` is a best response to `y`, and both have full literal mass `1`,
every variable has `varMass y v = 1 / N`, the equilibrium payoff is `N - 1`, and opposite literals
to `supp(x)` have probability `0` under `y`. -/
private theorem varMass_eq_and_opp_zero {N : ℕ} (hN : 2 ≤ N) (φ : CNF (Fin N))
    {x y : GilboaZemelStrategy N φ.length → ℝ}
    (hbr : (gilboaZemelGame N φ).IsBestResponse₁ x y) (hy : IsMixedStrategy y)
    (hxL : litMass x = 1) (hyL : litMass y = 1) :
    (∀ v : Fin N, varMass y v = 1 / (N : ℝ)) ∧
      (gilboaZemelGame N φ).payoff₁ x y = (N : ℝ) - 1 ∧
      ∀ v : Fin N, ∀ b : Bool, 0 < x (.lit v b) → y (.lit v (!b)) = 0 := by
  have hx := hbr.isMixedStrategy
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by cast_linarith only [hN]
  have hexLit : ∃ v : Fin N, ∃ b : Bool, 0 < x (.lit v b) := by
    by_contra hall
    push Not at hall
    have hzero (v : Fin N) (b : Bool) := le_antisymm (hall v b) (hx.nonneg _)
    have h0 : litMass x = 0 := by simp [litMass, varMass, hzero]
    linarith
  obtain ⟨v₀, b₀, hv₀pos⟩ := hexLit
  have hpay_le : (gilboaZemelGame N φ).payoff₁ x y ≤ (N : ℝ) - 1 := by
    rw [hbr.payoff₁_eq_of_pos hv₀pos, mulVec_lit φ hy v₀ b₀, hyL]
    have hprod : 0 ≤ ((N : ℝ) - 1) * y (.lit v₀ (!b₀)) := mul_nonneg hN1pos.le (hy.nonneg _)
    linarith
  have hvar_ge (v : Fin N) : (1 : ℝ) ≤ (N : ℝ) * varMass y v := by
    have hle := (hbr.le_payoff₁ (.var v)).trans hpay_le
    rw [mulVec_var φ hy v, hyL] at hle
    linarith
  have hvar_eq (v : Fin N) : (N : ℝ) * varMass y v = 1 := by
    have hsum_eq : ∑ u : Fin N, ((N : ℝ) * varMass y u - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← litMass, hyL,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => sub_nonneg.2 (hvar_ge u)).1 hsum_eq
    linarith [hall0 v (Finset.mem_univ v)]
  have hvar_div (v : Fin N) : varMass y v = 1 / (N : ℝ) := by
    rw [eq_div_iff hNpos.ne', mul_comm]
    exact hvar_eq v
  have hpay_eq : (gilboaZemelGame N φ).payoff₁ x y = (N : ℝ) - 1 := by
    have hle := hbr.le_payoff₁ (.var ⟨0, by omega⟩)
    rw [mulVec_var φ hy ⟨0, by omega⟩, hyL] at hle
    have h0 := hvar_eq ⟨0, by omega⟩
    linarith
  refine ⟨hvar_div, hpay_eq, fun v b hpos => ?_⟩
  have heq := hbr.payoff₁_eq_of_pos hpos
  rw [hpay_eq, mulVec_lit φ hy v b, hyL] at heq
  have hmul0 : ((N : ℝ) - 1) * y (.lit v (!b)) = 0 := by linarith
  exact (mul_eq_zero.1 hmul0).resolve_left hN1pos.ne'

/-- **Complete mixed Nash equilibrium characterization for `gilboaZemelGame`**
([Papadimitriou2007], Section 2.2.2, p. 33): for any `N ≥ 2` and `φ : CNF (Fin N)`, a pair `(x, y)`
is a mixed Nash equilibrium of `gilboaZemelGame N φ` (symmetric or asymmetric) if and only if
either `(x, y) = (Pi.single .default 1, Pi.single .default 1)` or there exists a satisfying truth
assignment `α` of `φ` with `x = y = gilboaZemelAssignmentStrategy φ.length α`. -/
theorem isNash_gilboaZemelGame_iff {N : ℕ} (hN : 2 ≤ N) (φ : CNF (Fin N))
    {x y : GilboaZemelStrategy N φ.length → ℝ} :
    (gilboaZemelGame N φ).IsNash x y ↔
      (x = Pi.single .default 1 ∧ y = Pi.single .default 1) ∨
        ∃ α : Fin N → Bool, φ.eval α = true ∧
          x = gilboaZemelAssignmentStrategy φ.length α ∧
          y = gilboaZemelAssignmentStrategy φ.length α := by
  have hsym := isSymmetric_gilboaZemelGame N φ
  have hNpos : 0 < N := by omega
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  constructor
  · intro hNash
    have hbr₁ : (gilboaZemelGame N φ).IsBestResponse₁ x y := (isNash_iff.1 hNash).1
    have hbr₂ : (gilboaZemelGame N φ).IsBestResponse₁ y x :=
      hsym.isBestResponse₂_iff_isBestResponse₁.1 (isNash_iff.1 hNash).2
    have hx := hbr₁.isMixedStrategy
    have hy := hbr₂.isMixedStrategy
    by_cases hyL : litMass y < 1
    · exact Or.inl (eq_default_of_litMass_lt_one (by omega) φ hNash hyL)
    · by_cases hxL : litMass x < 1
      · obtain ⟨hy', hx'⟩ :=
          eq_default_of_litMass_lt_one (by omega) φ (hsym.isNash_comm.1 hNash) hxL
        exact Or.inl ⟨hx', hy'⟩
      · have hyL1 : litMass y = 1 := le_antisymm (litMass_le_one hy) (not_lt.1 hyL)
        have hxL1 : litMass x = 1 := le_antisymm (litMass_le_one hx) (not_lt.1 hxL)
        obtain ⟨hyVar, hpay₁, hyOpp⟩ := varMass_eq_and_opp_zero hN φ hbr₁ hy hxL1 hyL1
        obtain ⟨hxVar, -, hxOpp⟩ := varMass_eq_and_opp_zero hN φ hbr₂ hx hyL1 hxL1
        have hnonZero {z : GilboaZemelStrategy N φ.length → ℝ} (hz : IsMixedStrategy z)
            (hzL : litMass z = 1) :
            (∀ v, z (.var v) = 0) ∧ (∀ c, z (.cl c) = 0) ∧ z .default = 0 := by
          have hnon := nonLitMass_eq hz
          rw [hzL, sub_self] at hnon
          have hvnn : 0 ≤ ∑ v : Fin N, z (.var v) := Finset.sum_nonneg fun _ _ => hz.nonneg _
          have hcnn : 0 ≤ ∑ c : Fin φ.length, z (.cl c) := Finset.sum_nonneg fun _ _ => hz.nonneg _
          have hdnn : 0 ≤ z .default := hz.nonneg _
          refine ⟨fun v => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hz.nonneg _).1
              (by linarith) v (Finset.mem_univ v),
            fun c => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => hz.nonneg _).1
              (by linarith) c (Finset.mem_univ c),
            by linarith⟩
        obtain ⟨hxVar0, hxCl0, hxDef0⟩ := hnonZero hx hxL1
        obtain ⟨hyVar0, hyCl0, hyDef0⟩ := hnonZero hy hyL1
        have hinv : (0 : ℝ) < 1 / N := by positivity
        have hpos (v : Fin N) : ∃ b, 0 < x (.lit v b) := by
          by_contra! hall
          have h := hxVar v
          dsimp only [varMass] at h
          linarith [hall true, hall false]
        choose α hα using hpos
        have hxyLit (v : Fin N) (b : Bool) :
            x (.lit v b) = gilboaZemelAssignmentStrategy φ.length α (.lit v b) ∧
              y (.lit v b) = gilboaZemelAssignmentStrategy φ.length α (.lit v b) := by
          have selected {z : GilboaZemelStrategy N φ.length → ℝ} (hm : varMass z v = 1 / N)
              (hz : z (.lit v (!(α v))) = 0) : z (.lit v (α v)) = 1 / N := by
            have hsum : varMass z v = z (.lit v (α v)) + z (.lit v (!(α v))) := by
              cases α v <;> simp [varMass, add_comm]
            simpa only [hsum, hz, add_zero] using hm
          have hy0 := hyOpp v (α v) (hα v)
          have hy1 := selected (hyVar v) hy0
          have hx0 := hxOpp v (α v) (hy1.symm ▸ hinv)
          rcases Bool.eq_or_eq_not b (α v) with rfl | rfl
          · simp [selected (hxVar v) hx0, hy1]
          · simp [hx0, hy0]
        have hxy (s) : x s = gilboaZemelAssignmentStrategy φ.length α s ∧
            y s = gilboaZemelAssignmentStrategy φ.length α s := by
          cases s with
          | lit v b => exact hxyLit v b
          | var v => exact ⟨hxVar0 v, hyVar0 v⟩
          | cl c => exact ⟨hxCl0 c, hyCl0 c⟩
          | default => exact ⟨hxDef0, hyDef0⟩
        have hxEq := funext fun s => (hxy s).1
        have hyEq := funext fun s => (hxy s).2
        refine Or.inr ⟨α, ?_, hxEq, hyEq⟩
        rw [CNF.eval_eq_true_iff]
        intro cl hcl
        obtain ⟨c, rfl⟩ := List.mem_iff_get.1 hcl
        apply (mulVec_cl_assignment_le_iff hNpos φ α c).1
        simpa only [← hyEq, ← hpay₁] using hbr₁.le_payoff₁ (.cl c)
  · rintro (⟨rfl, rfl⟩ | ⟨α, hα, rfl, rfl⟩)
    · rw [← IsSymmetricNash, hsym.isSymmetricNash_iff]
      refine ⟨isMixedStrategy_single _, fun s => ?_⟩
      rw [payoff₁_gilboaZemelGame_default, mulVec_single_one, col_apply]
      cases s <;> norm_num
    · rw [← IsSymmetricNash, hsym.isSymmetricNash_iff]
      set x := gilboaZemelAssignmentStrategy φ.length α
      have hx : IsMixedStrategy x :=
        isMixedStrategy_gilboaZemelAssignmentStrategy hNpos φ.length α
      have hxL : litMass x = 1 := litMass_assignment hNpos α
      refine ⟨hx, fun s => ?_⟩
      rw [payoff₁_gilboaZemelGame_assignment hNpos φ α]
      cases s with
      | lit v b =>
        rw [mulVec_lit φ hx v b, hxL]
        simpa using mul_le_of_le_one_right (show 0 ≤ (N : ℝ) - 1 by linarith)
          (sub_le_self 1 (hx.nonneg (.lit v (!b))))
      | var v =>
        rw [mulVec_var φ hx v, hxL, varMass_assignment]
        simp [mul_sub, hNpos.ne']
      | cl c =>
        exact (mulVec_cl_assignment_le_iff hNpos φ α c).2
          ((CNF.eval_eq_true_iff α φ).1 hα _ (List.getElem_mem c.isLt))
      | default =>
        rw [mulVec_default φ hx]
        linarith

end GilboaZemelGame

end Cslib.GameTheory.BimatrixGame

/-! ### Section 2: Encoded symmetric two-player Nash decision problems and NP-hardness -/

namespace Cslib.GameTheory

open Cslib Cslib.Complexity Cslib.GameTheory.BimatrixGame Cslib.Logic.PL
open Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of a bimatrix-game Nash payoff-threshold decision problem: an explicitly presented
two-player rational game paired with a rational utility threshold `threshold`. -/
@[ext]
structure BimatrixThresholdInstance where
  /-- The explicitly presented two-player rational payoff matrices. -/
  game : BimatrixCode
  /-- The rational payoff lower bound. -/
  threshold : ℚ
  deriving DecidableEq, Repr

/-- Framed `encBimatrix` followed by binary `encRat`, encoding `BimatrixThresholdInstance`. -/
enc_structure encBimatrixThresholdInstance : BimatrixThresholdInstance where
  game : encBimatrix,
  threshold : encRat

attribute [fun_prop] encBimatrixThresholdInstance_game_polyTime
  encBimatrixThresholdInstance_threshold_polyTime encBimatrixThresholdInstance_mk_polyTime

/-- An instance of a bimatrix-game Nash support-size decision problem: an explicitly presented
two-player rational game paired with a binary natural support-size threshold `bound`. -/
@[ext]
structure BimatrixSupportBoundInstance where
  /-- The explicitly presented two-player rational payoff matrices. -/
  game : BimatrixCode
  /-- The strict lower bound on support cardinality (`bound < support size`). -/
  bound : ℕ
  deriving DecidableEq, Repr

/-- Framed `encBimatrix` followed by binary `encNat`, encoding `BimatrixSupportBoundInstance`. -/
enc_structure encBimatrixSupportBoundInstance : BimatrixSupportBoundInstance where
  game : encBimatrix,
  bound : encNat

attribute [fun_prop] encBimatrixSupportBoundInstance_game_polyTime
  encBimatrixSupportBoundInstance_bound_polyTime encBimatrixSupportBoundInstance_mk_polyTime

/-- An instance of a bimatrix-game Nash strategy-support decision problem: an explicitly presented
two-player rational game paired with a binary natural pure-strategy index `strategy`. -/
@[ext]
structure BimatrixStrategyIndexInstance where
  /-- The explicitly presented two-player rational payoff matrices. -/
  game : BimatrixCode
  /-- Pure-strategy index of player 1 (valid when `strategy < game.rows`). -/
  strategy : ℕ
  deriving DecidableEq, Repr

/-- Framed `encBimatrix` followed by binary `encNat`, encoding
`BimatrixStrategyIndexInstance`. -/
enc_structure encBimatrixStrategyIndexInstance : BimatrixStrategyIndexInstance where
  game : encBimatrix,
  strategy : encNat

attribute [fun_prop] encBimatrixStrategyIndexInstance_game_polyTime
  encBimatrixStrategyIndexInstance_strategy_polyTime encBimatrixStrategyIndexInstance_mk_polyTime

namespace BimatrixCode

/-- **Second Nash equilibrium** ([Papadimitriou2007], Theorem 2.3, bullet 1, p. 33): well-formed
symmetric rational bimatrix codes (`B = Aᵀ`) admitting at least two distinct mixed Nash
equilibria. -/
@[expose] def SymGameHasTwoNash : Set BimatrixCode :=
  {c | c.IsSymmetric ∧
    ∃ x₁ y₁ x₂ y₂, c.toSymGame.IsNash x₁ y₁ ∧ c.toSymGame.IsNash x₂ y₂ ∧
      (x₁, y₁) ≠ (x₂, y₂)}

/-- **Player-1 Nash payoff lower bound** ([Papadimitriou2007], Theorem 2.3, bullet 2, p. 33):
symmetric rational bimatrix games admitting a mixed Nash equilibrium in which player 1 receives
expected payoff at least `threshold`. -/
@[expose] def SymGameHasNashPayoffGe : Set BimatrixThresholdInstance :=
  {inst | inst.game.IsSymmetric ∧
    ∃ x y, inst.game.toSymGame.IsNash x y ∧
      (inst.threshold : ℝ) ≤ inst.game.toSymGame.payoff₁ x y}

/-- **Total Nash payoff lower bound** ([Papadimitriou2007], Theorem 2.3, bullet 3, p. 33):
symmetric rational bimatrix games admitting a mixed Nash equilibrium in which the sum of both
players' expected payoffs is at least `threshold`. -/
@[expose] def SymGameHasNashTotalPayoffGe : Set BimatrixThresholdInstance :=
  {inst | inst.game.IsSymmetric ∧
    ∃ x y, inst.game.toSymGame.IsNash x y ∧
      (inst.threshold : ℝ) ≤
        inst.game.toSymGame.payoff₁ x y + inst.game.toSymGame.payoff₂ x y}

/-- **Large-support Nash equilibrium** ([Papadimitriou2007], Theorem 2.3, bullet 4, p. 33):
symmetric rational bimatrix games admitting a mixed Nash equilibrium whose player-1 support
cardinality is strictly greater than `bound` (by `IsSymmetric.isNash_comm`, equivalent to player 2
or either player having support size `> bound`). -/
@[expose] def SymGameHasNashSupportGt : Set BimatrixSupportBoundInstance :=
  {inst | inst.game.IsSymmetric ∧
    ∃ x y, inst.game.toSymGame.IsNash x y ∧ inst.bound < (Function.support x).ncard}

/-- **Nash equilibrium containing a strategy** ([Papadimitriou2007], Theorem 2.3, bullet 5, p. 33):
symmetric rational bimatrix games and a valid pure-strategy index `strategy < game.rows` played
with positive probability by player 1 in some mixed Nash equilibrium (by `IsSymmetric.isNash_comm`,
equivalent for player 2 or either player). -/
@[expose] def SymGameHasNashSupportContains : Set BimatrixStrategyIndexInstance :=
  {inst | inst.game.IsSymmetric ∧ ∃ hs : inst.strategy < inst.game.rows,
    ∃ x y, inst.game.toSymGame.IsNash x y ∧ 0 < x ⟨inst.strategy, hs⟩}

/-- **Nash equilibrium omitting a strategy** ([Papadimitriou2007], Theorem 2.3, bullet 6, p. 33):
symmetric rational bimatrix games and a valid pure-strategy index `strategy < game.rows` played
with probability `0` by player 1 in some mixed Nash equilibrium (by `IsSymmetric.isNash_comm`,
equivalent for player 2 or either player). -/
@[expose] def SymGameHasNashSupportOmits : Set BimatrixStrategyIndexInstance :=
  {inst | inst.game.IsSymmetric ∧ ∃ hs : inst.strategy < inst.game.rows,
    ∃ x y, inst.game.toSymGame.IsNash x y ∧ x ⟨inst.strategy, hs⟩ = 0}

/-! #### Relabeling invariance for symmetric bimatrix games -/

private theorem payoff₁_relabel {α β : Type*} [Fintype α] [Fintype β]
    {G₁ : BimatrixGame α α} {G₂ : BimatrixGame β β} (e : α ≃ β)
    (hA : ∀ i j, G₁.A i j = G₂.A (e i) (e j)) (x y : β → ℝ) :
    G₁.payoff₁ (x ∘ e) (y ∘ e) = G₂.payoff₁ x y := by
  simp only [payoff₁_eq_dotProduct, dotProduct, mulVec, Function.comp_apply, hA]
  exact Fintype.sum_equiv e _ _ fun i => by
    congr 1
    exact Fintype.sum_equiv e _ _ fun j => rfl

private theorem isBestResponse₁_relabel {α β : Type*} [Fintype α] [Fintype β]
    {G₁ : BimatrixGame α α} {G₂ : BimatrixGame β β} (e : α ≃ β)
    (hA : ∀ i j, G₁.A i j = G₂.A (e i) (e j)) {x y : β → ℝ} :
    G₁.IsBestResponse₁ (x ∘ e) (y ∘ e) ↔ G₂.IsBestResponse₁ x y := by
  have hmul (i : α) : (G₁.A *ᵥ (y ∘ e)) i = (G₂.A *ᵥ y) (e i) := by
    simp only [mulVec, dotProduct, Function.comp_apply, hA]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [isBestResponse₁_iff_le_payoff₁, isBestResponse₁_iff_le_payoff₁,
    isMixedStrategy_comp_equiv, payoff₁_relabel e hA]
  refine and_congr_right fun _ => ⟨fun h j => ?_, fun h i => ?_⟩
  · simpa only [hmul, Equiv.apply_symm_apply] using h (e.symm j)
  · simpa only [hmul] using h (e i)

private theorem isNash_relabel_symm {α β : Type*} [Fintype α] [Fintype β]
    {G₁ : BimatrixGame α α} {G₂ : BimatrixGame β β} (h₁ : G₁.IsSymmetric) (h₂ : G₂.IsSymmetric)
    (e : α ≃ β) (hA : ∀ i j, G₁.A i j = G₂.A (e i) (e j)) {x y : β → ℝ} :
    G₁.IsNash (x ∘ e) (y ∘ e) ↔ G₂.IsNash x y := by
  rw [isNash_iff, isNash_iff, h₁.isBestResponse₂_iff_isBestResponse₁,
    h₂.isBestResponse₂_iff_isBestResponse₁, isBestResponse₁_relabel e hA,
    isBestResponse₁_relabel e hA]

private theorem ncard_support_comp_equiv {α β : Type*} (e : α ≃ β) (x : β → ℝ) :
    (Function.support (x ∘ e)).ncard = (Function.support x).ncard := by
  have himg : Function.support (x ∘ e) = e.symm '' Function.support x := by
    ext a
    simp only [Function.mem_support, Function.comp_apply, Set.mem_image]
    exact ⟨fun h => ⟨e a, h, e.symm_apply_apply a⟩, fun ⟨b, hb, hba⟩ => by simpa [← hba] using hb⟩
  rw [himg, Set.ncard_image_of_injective _ e.symm.injective]

/-! #### Padded CNF and computable Conitzer–Sandholm matrix code -/

/-- Padded CNF formula over `ℕ`: three forced-true dummy unit clauses on variables `0, 1, 2`
followed by `φ.compact` shifted up by `3`. -/
private def paddedCNF (φ : CNF ℕ) : CNF ℕ :=
  [[(0, true)], [(1, true)], [(2, true)]] ++ φ.compact.relabel (· + 3)

/-- Padded variable count `φ.vars.length + 3` (always at least `3`). -/
private def paddedNumVars (φ : CNF ℕ) : ℕ :=
  φ.vars.length + 3

private theorem paddedNumVars_ge_three (φ : CNF ℕ) : 3 ≤ paddedNumVars φ :=
  Nat.le_add_left 3 _

private theorem mem_vars_paddedCNF_lt (φ : CNF ℕ) {v : ℕ} (hv : v ∈ (paddedCNF φ).vars) :
    v < paddedNumVars φ := by
  obtain ⟨c, hc, b, hmem⟩ := CNF.mem_vars.1 hv
  simp only [paddedCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | hc'
  · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rw [hmem.1]; dsimp [paddedNumVars]; omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rw [hmem.1]; dsimp [paddedNumVars]; omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rw [hmem.1]; dsimp [paddedNumVars]; omega
  · simp only [CNF.relabel, Clause.relabel, List.mem_map] at hc'
    obtain ⟨c₀, hc₀, rfl⟩ := hc'
    simp only [List.mem_map] at hmem
    obtain ⟨⟨u, b₀⟩, hu, heq⟩ := hmem
    have hu_eq : u + 3 = v := (Prod.mk.inj heq).1
    have hu_lt : u < φ.vars.length :=
      CNF.mem_vars_compact_lt φ (CNF.mem_vars.2 ⟨c₀, hc₀, b₀, hu⟩)
    dsimp [paddedNumVars]
    omega

private def toFinVar (N : ℕ) (hN : 0 < N) (v : ℕ) : Fin N :=
  if hv : v < N then ⟨v, hv⟩ else ⟨0, hN⟩

/-- Padded CNF formula over `Fin (paddedNumVars φ)`. -/
private def paddedCNFFin (φ : CNF ℕ) : CNF (Fin (paddedNumVars φ)) :=
  (paddedCNF φ).relabel (toFinVar (paddedNumVars φ) (by dsimp [paddedNumVars]; omega))

private theorem paddedCNFFin_length (φ : CNF ℕ) :
    (paddedCNFFin φ).length = (paddedCNF φ).length := by
  simp [paddedCNFFin, CNF.relabel]

private theorem mem_paddedCNFFin_getElem_iff (φ : CNF ℕ) (c : Fin (paddedCNFFin φ).length)
    (v : Fin (paddedNumVars φ)) (b : Bool) :
    (v, b) ∈ (paddedCNFFin φ)[c.val] ↔
      (v.val, b) ∈ (paddedCNF φ).getD c.val [] := by
  have hc' : c.val < (paddedCNF φ).length := by rw [← paddedCNFFin_length]; exact c.isLt
  rw [List.getD_eq_getElem _ _ hc']
  simp only [paddedCNFFin, CNF.relabel, List.getElem_map, Clause.relabel, List.mem_map]
  constructor
  · rintro ⟨⟨u, b₀⟩, hu, heq⟩
    have hv : toFinVar (paddedNumVars φ) (by dsimp [paddedNumVars]; omega) u = v :=
      (Prod.mk.inj heq).1
    have hb : b₀ = b := (Prod.mk.inj heq).2
    subst hb
    have hu_lt : u < paddedNumVars φ :=
      mem_vars_paddedCNF_lt φ (CNF.mem_vars.2 ⟨(paddedCNF φ)[c.val], List.getElem_mem hc', b₀, hu⟩)
    have hval : (toFinVar (paddedNumVars φ) (by dsimp [paddedNumVars]; omega) u).val = u := by
      simp [toFinVar, hu_lt]
    have huv : u = v.val := by rw [← hval, hv]
    rwa [← huv]
  · intro hmem
    refine ⟨(v.val, b), hmem, ?_⟩
    ext <;> simp [toFinVar, v.isLt]

private theorem paddedCNFFin_eval_zero_true (φ : CNF ℕ) {α : Fin (paddedNumVars φ) → Bool}
    (hα : (paddedCNFFin φ).eval α = true) :
    α ⟨0, by dsimp [paddedNumVars]; omega⟩ = true := by
  have hmem : [(⟨0, by dsimp [paddedNumVars]; omega⟩, true)] ∈ paddedCNFFin φ := by
    simp only [paddedCNFFin, paddedCNF, CNF.relabel, Clause.relabel, List.cons_append,
      List.map_cons, Prod.map_apply, id_eq, toFinVar, paddedNumVars]
    exact List.mem_cons_self
  have hc := (CNF.eval_eq_true_iff α (paddedCNFFin φ)).1 hα _ hmem
  simpa [Clause.eval_eq_true_iff] using hc

private theorem satisfiable_paddedCNFFin_iff (φ : CNF ℕ) :
    (paddedCNFFin φ).Satisfiable ↔ φ.Satisfiable := by
  rw [← CNF.satisfiable_compact φ]
  constructor
  · rintro ⟨α, hα⟩
    rw [paddedCNFFin, CNF.eval_relabel, paddedCNF, CNF.eval_append, Bool.and_eq_true,
      CNF.eval_relabel] at hα
    exact ⟨(α ∘ toFinVar (paddedNumVars φ) (by dsimp [paddedNumVars]; omega)) ∘ (· + 3), hα.2⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v => if v.val < 3 then true else σ (v.val - 3), ?_⟩
    rw [paddedCNFFin, CNF.eval_relabel, paddedCNF, CNF.eval_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp [CNF.eval, Clause.eval, Literal.eval, toFinVar, paddedNumVars]
    · rw [CNF.eval_relabel]
      have hcongr :
          φ.compact.eval
              (((fun v : Fin (paddedNumVars φ) => if v.val < 3 then true else σ (v.val - 3)) ∘
                toFinVar (paddedNumVars φ) (by dsimp [paddedNumVars]; omega)) ∘ (· + 3)) =
            φ.compact.eval σ := by
        apply CNF.eval_congr
        intro u hu
        have hlt : u + 3 < paddedNumVars φ := by
          have := CNF.mem_vars_compact_lt φ hu
          dsimp [paddedNumVars]
          omega
        simp only [Function.comp_apply, toFinVar, hlt, ↓reduceDIte]
        have hge : ¬ (u + 3 < 3) := by omega
        simp [hge]
      rwa [hcongr]

/-- Entry `(i, j)` of player 1's payoff matrix for the padded Conitzer–Sandholm game on
`1 + 3 * N + ψ.length` pure strategies:
* `0`: `default`;
* `1 + 2 * v`: `lit v true`, `1 + 2 * v + 1`: `lit v false` (`v < N`);
* `1 + 2 * N + v`: `var v` (`v < N`);
* `1 + 3 * N + c`: `cl c` (`c < ψ.length`). -/
private def gzEntry (N : ℕ) (ψ : CNF ℕ) (i j : ℕ) : ℚ :=
  if i = 0 then 1
  else if i < 1 + 2 * N then
    if 1 ≤ j ∧ j < 1 + 2 * N then
      if (i - 1) / 2 = (j - 1) / 2 ∧ i ≠ j then 0 else ((N - 1 : ℕ) : ℚ)
    else -2
  else if i < 1 + 3 * N then
    if 1 ≤ j ∧ j < 1 + 2 * N then
      if i - (1 + 2 * N) = (j - 1) / 2 then 0 else (N : ℚ)
    else -1
  else
    if 1 ≤ j ∧ j < 1 + 2 * N then
      if ((j - 1) / 2, decide ((j - 1) % 2 = 0)) ∈ ψ.getD (i - (1 + 3 * N)) [] then 0
      else (N : ℚ)
    else -1

/-- Player 1's `d × d` payoff matrix rows for `(N, ψ)`. -/
private def gzMatA (N : ℕ) (ψ : CNF ℕ) (d : ℕ) : List (List ℚ) :=
  (List.range d).map fun i => (List.range d).map fun j => gzEntry N ψ i j

/-- Player 2's `d × d` payoff matrix rows (`gzMatAᵀ`) for `(N, ψ)`. -/
private def gzMatB (N : ℕ) (ψ : CNF ℕ) (d : ℕ) : List (List ℚ) :=
  (List.range d).map fun i => (List.range d).map fun j => gzEntry N ψ j i

private theorem gzMatA_getD {N d i j : ℕ} {ψ : CNF ℕ} (hi : i < d) (hj : j < d) :
    ((gzMatA N ψ d).getD i []).getD j 0 = gzEntry N ψ i j := by
  simp only [gzMatA, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

private theorem gzMatB_getD {N d i j : ℕ} {ψ : CNF ℕ} (hi : i < d) (hj : j < d) :
    ((gzMatB N ψ d).getD i []).getD j 0 = gzEntry N ψ j i := by
  simp only [gzMatB, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    List.getElem?_range hj, Option.map_some, Option.getD_some]

/-- Symmetric rational `BimatrixCode` (`matB = matAᵀ`) implementing the Conitzer–Sandholm game
for a CNF formula `φ : CNF ℕ`. -/
private def gilboaZemelCode (φ : CNF ℕ) : BimatrixCode :=
  let N := paddedNumVars φ
  let ψ := paddedCNF φ
  let d := 1 + 3 * N + ψ.length
  ⟨gzMatA N ψ d, gzMatB N ψ d⟩

private theorem gilboaZemelCode_rows (φ : CNF ℕ) :
    (gilboaZemelCode φ).rows = 1 + 3 * paddedNumVars φ + (paddedCNF φ).length := by
  simp [gilboaZemelCode, rows, gzMatA]

private theorem gilboaZemelCode_isSymmetric (φ : CNF ℕ) :
    (gilboaZemelCode φ).IsSymmetric := by
  have hd : 0 < 1 + 3 * paddedNumVars φ + (paddedCNF φ).length := by omega
  have hrows : (gilboaZemelCode φ).rows = 1 + 3 * paddedNumVars φ + (paddedCNF φ).length :=
    gilboaZemelCode_rows φ
  have hcols : (gilboaZemelCode φ).cols = 1 + 3 * paddedNumVars φ + (paddedCNF φ).length := by
    simp only [gilboaZemelCode, cols, gzMatA]
    rw [show 1 + 3 * paddedNumVars φ + (paddedCNF φ).length =
      (3 * paddedNumVars φ + (paddedCNF φ).length) + 1 by omega, List.range_succ_eq_map]
    simp
  have hlenA :
      ∀ r ∈ (gilboaZemelCode φ).matA,
        r.length = 1 + 3 * paddedNumVars φ + (paddedCNF φ).length := by
    intro r hr
    simp only [gilboaZemelCode, gzMatA, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  have hlenB :
      ∀ r ∈ (gilboaZemelCode φ).matB,
        r.length = 1 + 3 * paddedNumVars φ + (paddedCNF φ).length := by
    intro r hr
    simp only [gilboaZemelCode, gzMatB, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp
  refine ⟨⟨by omega, by omega, by simp [gilboaZemelCode, rows, gzMatA, gzMatB],
      fun r hr => (hlenA r hr).trans hcols.symm,
      fun r hr => (hlenB r hr).trans hcols.symm⟩, hrows.trans hcols.symm, fun i j => ?_⟩
  have hi : i.val < 1 + 3 * paddedNumVars φ + (paddedCNF φ).length := hrows ▸ i.isLt
  have hj : j.val < 1 + 3 * paddedNumVars φ + (paddedCNF φ).length := hrows ▸ j.isLt
  change ((gzMatB (paddedNumVars φ) (paddedCNF φ) _).getD i.val []).getD j.val 0 =
    ((gzMatA (paddedNumVars φ) (paddedCNF φ) _).getD j.val []).getD i.val 0
  rw [gzMatB_getD hi hj, gzMatA_getD hj hi]

private abbrev gzEquivToFun (φ : CNF ℕ) (i : Fin (gilboaZemelCode φ).rows) :
    GilboaZemelStrategy (paddedNumVars φ) (paddedCNFFin φ).length :=
  let N := paddedNumVars φ
  if h0 : i.val = 0 then .default
  else if h1 : i.val < 1 + 2 * N then
    .lit ⟨(i.val - 1) / 2, by omega⟩ (decide ((i.val - 1) % 2 = 0))
  else if h2 : i.val < 1 + 3 * N then
    .var ⟨i.val - (1 + 2 * N), by omega⟩
  else
    .cl ⟨i.val - (1 + 3 * N), by
      have hi : i.val < 1 + 3 * N + (paddedCNF φ).length := gilboaZemelCode_rows φ ▸ i.isLt
      rw [paddedCNFFin_length]
      omega⟩

private abbrev gzEquivInvFun (φ : CNF ℕ)
    (s : GilboaZemelStrategy (paddedNumVars φ) (paddedCNFFin φ).length) :
    Fin (gilboaZemelCode φ).rows :=
  let N := paddedNumVars φ
  have hrows := gilboaZemelCode_rows φ
  have hlen := paddedCNFFin_length φ
  match s with
  | .default => ⟨0, by rw [hrows]; omega⟩
  | .lit v true => ⟨1 + 2 * v.val, by rw [hrows]; omega⟩
  | .lit v false => ⟨1 + 2 * v.val + 1, by rw [hrows]; omega⟩
  | .var v => ⟨1 + 2 * N + v.val, by rw [hrows]; omega⟩
  | .cl c => ⟨1 + 3 * N + c.val, by rw [hrows, ← hlen]; omega⟩

private theorem gzEquiv_left_inv (φ : CNF ℕ) (i : Fin (gilboaZemelCode φ).rows) :
    gzEquivInvFun φ (gzEquivToFun φ i) = i := by
  ext
  dsimp only [gzEquivToFun, gzEquivInvFun]
  split_ifs with h0 h1 h2
  · exact h0.symm
  · cases hmod : decide ((i.val - 1) % 2 = 0)
    · have : (i.val - 1) % 2 ≠ 0 := of_decide_eq_false hmod
      dsimp only
      omega
    · have : (i.val - 1) % 2 = 0 := of_decide_eq_true hmod
      dsimp only
      omega
  · dsimp only
    omega
  · dsimp only
    omega

private theorem gzEquiv_right_inv (φ : CNF ℕ)
    (s : GilboaZemelStrategy (paddedNumVars φ) (paddedCNFFin φ).length) :
    gzEquivToFun φ (gzEquivInvFun φ s) = s := by
  dsimp only [gzEquivToFun, gzEquivInvFun]
  cases s with
  | default => simp
  | lit v b =>
    cases b
    · have h0 : ¬ (1 + 2 * v.val + 1 = 0) := by omega
      have h1 : 1 + 2 * v.val + 1 < 1 + 2 * paddedNumVars φ := by omega
      simp only [h0, ↓reduceDIte, h1, GilboaZemelStrategy.lit.injEq]
      exact ⟨Fin.ext (by dsimp; omega), decide_eq_false (by omega)⟩
    · have h0 : ¬ (1 + 2 * v.val = 0) := by omega
      have h1 : 1 + 2 * v.val < 1 + 2 * paddedNumVars φ := by omega
      simp only [h0, ↓reduceDIte, h1, GilboaZemelStrategy.lit.injEq]
      exact ⟨Fin.ext (by dsimp; omega), decide_eq_true (by omega)⟩
  | var v =>
    have h0 : ¬ (1 + 2 * paddedNumVars φ + v.val = 0) := by omega
    have h1 : ¬ (1 + 2 * paddedNumVars φ + v.val < 1 + 2 * paddedNumVars φ) := by omega
    have h2 : 1 + 2 * paddedNumVars φ + v.val < 1 + 3 * paddedNumVars φ := by omega
    simp only [h0, ↓reduceDIte, h1, h2, GilboaZemelStrategy.var.injEq]
    exact Fin.ext (by dsimp; omega)
  | cl c =>
    have h0 : ¬ (1 + 3 * paddedNumVars φ + c.val = 0) := by omega
    have h1 : ¬ (1 + 3 * paddedNumVars φ + c.val < 1 + 2 * paddedNumVars φ) := by omega
    have h2 : ¬ (1 + 3 * paddedNumVars φ + c.val < 1 + 3 * paddedNumVars φ) := by omega
    simp only [h0, ↓reduceDIte, h1, h2, GilboaZemelStrategy.cl.injEq]
    exact Fin.ext (by dsimp; omega)

/-- Equivalence between `Fin (gilboaZemelCode φ).rows` and
`GilboaZemelStrategy (paddedNumVars φ) (paddedCNFFin φ).length`, sending `0 ↦ default` and
`1 ↦ lit 0 true`. -/
private def gzEquiv (φ : CNF ℕ) :
    Fin (gilboaZemelCode φ).rows ≃
      GilboaZemelStrategy (paddedNumVars φ) (paddedCNFFin φ).length where
  toFun := gzEquivToFun φ
  invFun := gzEquivInvFun φ
  left_inv := gzEquiv_left_inv φ
  right_inv := gzEquiv_right_inv φ

private theorem gzEquiv_zero (φ : CNF ℕ) :
    gzEquiv φ ⟨0, by rw [gilboaZemelCode_rows]; omega⟩ = .default := by
  simp [gzEquiv, gzEquivToFun]

private theorem gzEquiv_one (φ : CNF ℕ) :
    gzEquiv φ ⟨1, by rw [gilboaZemelCode_rows]; have := paddedNumVars_ge_three φ; omega⟩ =
      .lit ⟨0, by have := paddedNumVars_ge_three φ; omega⟩ true := by
  have h1 : 1 < 1 + 2 * paddedNumVars φ := by have := paddedNumVars_ge_three φ; omega
  simp [gzEquiv, gzEquivToFun, h1]

private theorem gilboaZemelCode_A_eq (φ : CNF ℕ) (i j : Fin (gilboaZemelCode φ).rows) :
    (gilboaZemelCode φ).toSymGame.A i j =
      (gilboaZemelGame (paddedNumVars φ) (paddedCNFFin φ)).A (gzEquiv φ i) (gzEquiv φ j) := by
  have hN1 : 1 ≤ paddedNumVars φ := by have := paddedNumVars_ge_three φ; omega
  have hi : i.val < 1 + 3 * paddedNumVars φ + (paddedCNF φ).length :=
    gilboaZemelCode_rows φ ▸ i.isLt
  have hj : j.val < 1 + 3 * paddedNumVars φ + (paddedCNF φ).length :=
    gilboaZemelCode_rows φ ▸ j.isLt
  have hA_lhs :
      (gilboaZemelCode φ).toSymGame.A i j =
        (gzEntry (paddedNumVars φ) (paddedCNF φ) i.val j.val : ℝ) := by
    change (((gzMatA (paddedNumVars φ) (paddedCNF φ) _).getD i.val []).getD j.val 0 : ℝ) = _
    rw [gzMatA_getD hi hj]
  rw [hA_lhs]
  dsimp only [gzEquiv, gzEquivToFun, Equiv.coe_fn_mk, gzEntry]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte, ↓reduceDIte, gilboaZemelGame_A_default, Rat.cast_one]
  simp only [hi0, ↓reduceIte, ↓reduceDIte]
  by_cases hjlit : 1 ≤ j.val ∧ j.val < 1 + 2 * paddedNumVars φ
  · have hj0 : j.val ≠ 0 := by omega
    simp only [hjlit, and_self, hj0, ↓reduceIte, ↓reduceDIte]
    by_cases hi1 : i.val < 1 + 2 * paddedNumVars φ
    · simp only [hi1, ↓reduceIte, ↓reduceDIte, gilboaZemelGame_A_lit_lit, Fin.mk.injEq]
      have hiff : ((i.val - 1) / 2 = (j.val - 1) / 2 ∧ i.val ≠ j.val) ↔
          ((i.val - 1) / 2 = (j.val - 1) / 2 ∧
            decide ((i.val - 1) % 2 = 0) ≠ decide ((j.val - 1) % 2 = 0)) :=
        ⟨fun ⟨hq, hne⟩ => ⟨hq, fun heq => hne (by have := decide_eq_decide.1 heq; omega)⟩,
         fun ⟨hq, hne⟩ => ⟨hq, fun heq => hne (by rw [heq])⟩⟩
      by_cases hcond : (i.val - 1) / 2 = (j.val - 1) / 2 ∧ i.val ≠ j.val
      · rw [ite_eq_left hcond, ite_eq_left (hiff.1 hcond), Rat.cast_zero]
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hiff.2 h)), Rat.cast_natCast,
          Nat.cast_sub hN1, Nat.cast_one]
    · by_cases hi2 : i.val < 1 + 3 * paddedNumVars φ
      · simp only [hi1, hi2, ↓reduceIte, ↓reduceDIte, gilboaZemelGame_A_var_lit, Fin.mk.injEq]
        split_ifs <;> simp only [Rat.cast_zero, Rat.cast_natCast]
      · simp only [hi1, hi2, ↓reduceIte, ↓reduceDIte, gilboaZemelGame_A_cl_lit]
        let cFin : Fin (paddedCNFFin φ).length :=
          ⟨i.val - (1 + 3 * paddedNumVars φ), by rw [paddedCNFFin_length]; omega⟩
        let vFin : Fin (paddedNumVars φ) := ⟨(j.val - 1) / 2, by omega⟩
        have hmem := mem_paddedCNFFin_getElem_iff φ cFin vFin (decide ((j.val - 1) % 2 = 0))
        by_cases hm : (vFin, decide ((j.val - 1) % 2 = 0)) ∈ (paddedCNFFin φ)[cFin.val]
        · have hm' := hmem.1 hm
          simp only [cFin, vFin] at hm hm'
          simp only [hm, hm', ↓reduceIte, Rat.cast_zero]
        · have hm' : ((j.val - 1) / 2, decide ((j.val - 1) % 2 = 0)) ∉
              (paddedCNF φ).getD cFin.val [] := fun h => hm (hmem.2 h)
          simp only [cFin, vFin] at hm hm'
          simp only [hm, hm', ↓reduceIte, Rat.cast_natCast]
  · simp only [hjlit, ↓reduceIte]
    have hgj : ∀ s, (s = .default ∨ (∃ v, s = .var v) ∨ ∃ c, s = .cl c) →
        (∀ v b, (gilboaZemelGame (paddedNumVars φ) (paddedCNFFin φ)).A (.lit v b) s = -2) ∧
        (∀ v, (gilboaZemelGame (paddedNumVars φ) (paddedCNFFin φ)).A (.var v) s = -1) ∧
        (∀ c, (gilboaZemelGame (paddedNumVars φ) (paddedCNFFin φ)).A (.cl c) s = -1) := by
      rintro _ (rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;>
        exact ⟨fun _ _ => by simp, fun _ => by simp, fun _ => by simp⟩
    have hcase : (gzEquivToFun φ j) = .default ∨
        (∃ v, gzEquivToFun φ j = .var v) ∨ ∃ c, gzEquivToFun φ j = .cl c := by
      dsimp only [gzEquivToFun]
      split_ifs with h0 h1
      · exact .inl rfl
      · omega
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr ⟨_, rfl⟩)
    obtain ⟨hL, hV, hC⟩ := hgj _ hcase
    change _ = (gilboaZemelGame (paddedNumVars φ) (paddedCNFFin φ)).A _ (gzEquivToFun φ j)
    split_ifs
    · rw [hL, Rat.cast_neg, Rat.cast_ofNat]
    · rw [hV, Rat.cast_neg, Rat.cast_one]
    · rw [hC, Rat.cast_neg, Rat.cast_one]

/-- Classification of all mixed Nash equilibria of `(gilboaZemelCode φ).toSymGame` obtained by
transporting `isNash_gilboaZemelGame_iff` along `gzEquiv φ`. -/
private theorem isNash_gilboaZemelCode_iff (φ : CNF ℕ)
    {x y : Fin (gilboaZemelCode φ).rows → ℝ} :
    (gilboaZemelCode φ).toSymGame.IsNash x y ↔
      (x = (Pi.single .default 1) ∘ gzEquiv φ ∧ y = (Pi.single .default 1) ∘ gzEquiv φ) ∨
        ∃ α : Fin (paddedNumVars φ) → Bool, (paddedCNFFin φ).eval α = true ∧
          x = (gilboaZemelAssignmentStrategy (paddedCNFFin φ).length α) ∘ gzEquiv φ ∧
          y = (gilboaZemelAssignmentStrategy (paddedCNFFin φ).length α) ∘ gzEquiv φ := by
  have hsym₁ : (gilboaZemelCode φ).toSymGame.IsSymmetric := rfl
  have hsym₂ := isSymmetric_gilboaZemelGame (paddedNumVars φ) (paddedCNFFin φ)
  have hxComp : (x ∘ (gzEquiv φ).symm) ∘ gzEquiv φ = x := funext fun i => by simp
  have hyComp : (y ∘ (gzEquiv φ).symm) ∘ gzEquiv φ = y := funext fun i => by simp
  have hrel : (gilboaZemelCode φ).toSymGame.IsNash x y ↔
      (gilboaZemelGame (paddedNumVars φ) (paddedCNFFin φ)).IsNash
        (x ∘ (gzEquiv φ).symm) (y ∘ (gzEquiv φ).symm) := by
    rw [← isNash_relabel_symm hsym₁ hsym₂ (gzEquiv φ) (gilboaZemelCode_A_eq φ), hxComp, hyComp]
  rw [hrel, isNash_gilboaZemelGame_iff (by have := paddedNumVars_ge_three φ; omega)]
  have hfunEq (u : Fin (gilboaZemelCode φ).rows → ℝ)
      (v : GilboaZemelStrategy (paddedNumVars φ) (paddedCNFFin φ).length → ℝ) :
      u ∘ (gzEquiv φ).symm = v ↔ u = v ∘ gzEquiv φ :=
    ⟨fun h => by rw [← h]; funext i; simp, fun h => by rw [h]; funext s; simp⟩
  simp only [hfunEq]

/-! #### Semantic equivalences for all six decision problems -/

private theorem gilboaZemelCode_mem_SymGameHasTwoNash_iff (φ : CNF ℕ) :
    φ ∈ SAT ↔ gilboaZemelCode φ ∈ SymGameHasTwoNash := by
  rw [mem_SAT, ← satisfiable_paddedCNFFin_iff φ]
  change _ ↔ (gilboaZemelCode φ).IsSymmetric ∧ _
  rw [and_iff_right (gilboaZemelCode_isSymmetric φ)]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨(Pi.single .default 1) ∘ gzEquiv φ, (Pi.single .default 1) ∘ gzEquiv φ,
      (gilboaZemelAssignmentStrategy (paddedCNFFin φ).length α) ∘ gzEquiv φ,
      (gilboaZemelAssignmentStrategy (paddedCNFFin φ).length α) ∘ gzEquiv φ,
      (isNash_gilboaZemelCode_iff φ).2 (Or.inl ⟨rfl, rfl⟩),
      (isNash_gilboaZemelCode_iff φ).2 (Or.inr ⟨α, hα, rfl, rfl⟩), ?_⟩
    intro heq
    have h0 := congrFun (Prod.mk.inj heq).1 ⟨0, by rw [gilboaZemelCode_rows]; omega⟩
    simp [gzEquiv_zero] at h0
  · rintro ⟨x₁, y₁, x₂, y₂, h₁, h₂, hne⟩
    rcases (isNash_gilboaZemelCode_iff φ).1 h₁ with ⟨rfl, rfl⟩ | ⟨α, hα, -, -⟩
    · rcases (isNash_gilboaZemelCode_iff φ).1 h₂ with ⟨rfl, rfl⟩ | ⟨α, hα, -, -⟩
      · exact absurd rfl hne
      · exact ⟨α, hα⟩
    · exact ⟨α, hα⟩

private theorem gilboaZemelCode_mem_SymGameHasNashPayoffGe_iff (φ : CNF ℕ) :
    φ ∈ SAT ↔ (⟨gilboaZemelCode φ, 2⟩ : BimatrixThresholdInstance) ∈ SymGameHasNashPayoffGe := by
  rw [mem_SAT, ← satisfiable_paddedCNFFin_iff φ]
  change _ ↔ (gilboaZemelCode φ).IsSymmetric ∧ _
  rw [and_iff_right (gilboaZemelCode_isSymmetric φ)]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨_, _, (isNash_gilboaZemelCode_iff φ).2 (Or.inr ⟨α, hα, rfl, rfl⟩), ?_⟩
    rw [payoff₁_relabel (gzEquiv φ) (gilboaZemelCode_A_eq φ),
      payoff₁_gilboaZemelGame_assignment (by have := paddedNumVars_ge_three φ; omega)]
    norm_num
    cast_linarith only [paddedNumVars_ge_three φ]
  · rintro ⟨x, y, hNash, hpay⟩
    rcases (isNash_gilboaZemelCode_iff φ).1 hNash with ⟨rfl, rfl⟩ | ⟨α, hα, -, -⟩
    · rw [payoff₁_relabel (gzEquiv φ) (gilboaZemelCode_A_eq φ),
        payoff₁_gilboaZemelGame_default] at hpay
      norm_num at hpay
    · exact ⟨α, hα⟩

private theorem gilboaZemelCode_mem_SymGameHasNashTotalPayoffGe_iff (φ : CNF ℕ) :
    φ ∈ SAT ↔
      (⟨gilboaZemelCode φ, 4⟩ : BimatrixThresholdInstance) ∈ SymGameHasNashTotalPayoffGe := by
  rw [mem_SAT, ← satisfiable_paddedCNFFin_iff φ]
  change _ ↔ (gilboaZemelCode φ).IsSymmetric ∧ _
  rw [and_iff_right (gilboaZemelCode_isSymmetric φ)]
  have hsym : (gilboaZemelCode φ).toSymGame.IsSymmetric := rfl
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨_, _, (isNash_gilboaZemelCode_iff φ).2 (Or.inr ⟨α, hα, rfl, rfl⟩), ?_⟩
    rw [hsym.payoff₂_eq, payoff₁_relabel (gzEquiv φ) (gilboaZemelCode_A_eq φ),
      payoff₁_gilboaZemelGame_assignment (by have := paddedNumVars_ge_three φ; omega)]
    norm_num
    cast_linarith only [paddedNumVars_ge_three φ]
  · rintro ⟨x, y, hNash, hpay⟩
    rcases (isNash_gilboaZemelCode_iff φ).1 hNash with ⟨rfl, rfl⟩ | ⟨α, hα, -, -⟩
    · rw [hsym.payoff₂_eq, payoff₁_relabel (gzEquiv φ) (gilboaZemelCode_A_eq φ),
        payoff₁_gilboaZemelGame_default] at hpay
      norm_num at hpay
    · exact ⟨α, hα⟩

private theorem gilboaZemelCode_mem_SymGameHasNashSupportGt_iff (φ : CNF ℕ) :
    φ ∈ SAT ↔
      (⟨gilboaZemelCode φ, 1⟩ : BimatrixSupportBoundInstance) ∈ SymGameHasNashSupportGt := by
  rw [mem_SAT, ← satisfiable_paddedCNFFin_iff φ]
  change _ ↔ (gilboaZemelCode φ).IsSymmetric ∧ _
  rw [and_iff_right (gilboaZemelCode_isSymmetric φ)]
  have hN3 := paddedNumVars_ge_three φ
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨_, _, (isNash_gilboaZemelCode_iff φ).2 (Or.inr ⟨α, hα, rfl, rfl⟩), ?_⟩
    rw [ncard_support_comp_equiv, ncard_support_gilboaZemelAssignmentStrategy (by omega)]
    dsimp only
    omega
  · rintro ⟨x, y, hNash, hsupp⟩
    rcases (isNash_gilboaZemelCode_iff φ).1 hNash with ⟨rfl, rfl⟩ | ⟨α, hα, -, -⟩
    · have hsing : Function.support
          (Pi.single (.default : GilboaZemelStrategy (paddedNumVars φ) (paddedCNFFin φ).length)
            (1 : ℝ)) = {.default} := by
        ext s; by_cases hs : s = .default <;> simp [hs]
      rw [ncard_support_comp_equiv, hsing, Set.ncard_singleton] at hsupp
      dsimp only at hsupp
      omega
    · exact ⟨α, hα⟩

private theorem gilboaZemelCode_mem_SymGameHasNashSupportContains_iff (φ : CNF ℕ) :
    φ ∈ SAT ↔
      (⟨gilboaZemelCode φ, 1⟩ : BimatrixStrategyIndexInstance) ∈ SymGameHasNashSupportContains := by
  rw [mem_SAT, ← satisfiable_paddedCNFFin_iff φ]
  change _ ↔ (gilboaZemelCode φ).IsSymmetric ∧ _
  rw [and_iff_right (gilboaZemelCode_isSymmetric φ)]
  have hN3 := paddedNumVars_ge_three φ
  have h1lt : 1 < (gilboaZemelCode φ).rows := by rw [gilboaZemelCode_rows]; omega
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨h1lt, _, _, (isNash_gilboaZemelCode_iff φ).2 (Or.inr ⟨α, hα, rfl, rfl⟩), ?_⟩
    simp only [Function.comp_apply, gzEquiv_one, gilboaZemelAssignmentStrategy_lit,
      paddedCNFFin_eval_zero_true φ hα, ↓reduceIte]
    positivity
  · rintro ⟨hs, x, y, hNash, hpos⟩
    rcases (isNash_gilboaZemelCode_iff φ).1 hNash with ⟨rfl, rfl⟩ | ⟨α, hα, -, -⟩
    · simp only [Function.comp_apply, gzEquiv_one, Pi.single_apply, reduceCtorEq, ↓reduceIte,
        lt_self_iff_false] at hpos
    · exact ⟨α, hα⟩

private theorem gilboaZemelCode_mem_SymGameHasNashSupportOmits_iff (φ : CNF ℕ) :
    φ ∈ SAT ↔
      (⟨gilboaZemelCode φ, 0⟩ : BimatrixStrategyIndexInstance) ∈ SymGameHasNashSupportOmits := by
  rw [mem_SAT, ← satisfiable_paddedCNFFin_iff φ]
  change _ ↔ (gilboaZemelCode φ).IsSymmetric ∧ _
  rw [and_iff_right (gilboaZemelCode_isSymmetric φ)]
  have h0lt : 0 < (gilboaZemelCode φ).rows := by rw [gilboaZemelCode_rows]; omega
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨h0lt, _, _, (isNash_gilboaZemelCode_iff φ).2 (Or.inr ⟨α, hα, rfl, rfl⟩), ?_⟩
    simp [gzEquiv_zero]
  · rintro ⟨hs, x, y, hNash, hzero⟩
    rcases (isNash_gilboaZemelCode_iff φ).1 hNash with ⟨rfl, rfl⟩ | ⟨α, hα, -, -⟩
    · simp [gzEquiv_zero] at hzero
    · exact ⟨α, hα⟩

/-! #### Polynomial-time computability of `gilboaZemelCode` -/

@[local fun_prop]
private theorem computableInPolyTime_paddedNumVars :
    ComputableInPolyTime paddedNumVars encCNF encUnary :=
  unary_add' (SAT.computableInPolyTime_vars_length .id') (const 3)

@[local fun_prop]
private theorem computableInPolyTime_paddedCNF :
    ComputableInPolyTime paddedCNF encCNF encCNF := by
  have hcomp : ComputableInPolyTime (fun φ : CNF ℕ => φ.compact.relabel (· + 3)) encCNF encCNF :=
    (CNF.computableInPolyTime_relabel (by polytime)).comp (CNF.isPolyTime_compact encNat)
  polytime [paddedCNF]

@[local fun_prop]
private theorem computableInPolyTime_gzEntry {α : Type} {encIn : α ↪ List Bool}
    {N i j : α → ℕ} {ψ : α → CNF ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hψ : ComputableInPolyTime ψ encIn encCNF)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => gzEntry (N x) (ψ x) (i x) (j x)) encIn encRat := by
  have hNb : ComputableInPolyTime N encIn encNat := unary_to_binary.comp hN
  have hjb : ComputableInPolyTime j encIn encNat := unary_to_binary.comp hj
  have hCl : ComputableInPolyTime
      (fun x => decide (((j x - 1) / 2, decide ((j x - 1) % 2 = 0)) ∈
        (ψ x).getD (i x - (1 + 3 * N x)) [])) encIn encBool :=
    decide_mem (list := fun x => (ψ x).getD (i x - (1 + 3 * N x)) [])
      (value := fun x => ((j x - 1) / 2, decide ((j x - 1) % 2 = 0))) (by polytime) (by polytime)
  have hJ : ComputableInPolyTime (fun x => decide (1 ≤ j x ∧ j x < 1 + 2 * N x)) encIn encBool := by
    polytime
  have hNrat : ComputableInPolyTime (fun x => (N x : ℚ)) encIn encRat := rat_natCast.comp hNb
  have hN1rat : ComputableInPolyTime (fun x => ((N x - 1 : ℕ) : ℚ)) encIn encRat :=
    rat_natCast.comp (by polytime)
  have hC1 : ComputableInPolyTime
      (fun x => decide ((i x - 1) / 2 = (j x - 1) / 2 ∧ i x ≠ j x)) encIn encBool := by polytime
  have hC2 : ComputableInPolyTime
      (fun x => decide (i x - (1 + 2 * N x) = (j x - 1) / 2)) encIn encBool := by polytime
  have hI0 : ComputableInPolyTime (fun x => decide (i x = 0)) encIn encBool := by polytime
  have hI1 : ComputableInPolyTime (fun x => decide (i x < 1 + 2 * N x)) encIn encBool := by polytime
  have hI2 : ComputableInPolyTime (fun x => decide (i x < 1 + 3 * N x)) encIn encBool := by polytime
  have h0 : ComputableInPolyTime (fun _ : α => (0 : ℚ)) encIn encRat := const 0
  have hBody := hI0.ite (const 1) (hI1.ite (hJ.ite (hC1.ite h0 hN1rat) (const (-2)))
    (hI2.ite (hJ.ite (hC2.ite h0 hNrat) (const (-1))) (hJ.ite (hCl.ite h0 hNrat) (const (-1)))))
  convert hBody using 1
  ext x
  simp only [gzEntry, decide_eq_true_eq]

section PolyTimeCode

attribute [local irreducible] encRat encNat encUnary encCNF encBimatrix

@[local fun_prop]
private theorem computableInPolyTime_gzMatA {α : Type} {encIn : α ↪ List Bool}
    {N d : α → ℕ} {ψ : α → CNF ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hψ : ComputableInPolyTime ψ encIn encCNF)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => gzMatA (N x) (ψ x) (d x))
      encIn (encList (encList encRat)) := by
  polytime [gzMatA]

@[local fun_prop]
private theorem computableInPolyTime_gzMatB {α : Type} {encIn : α ↪ List Bool}
    {N d : α → ℕ} {ψ : α → CNF ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hψ : ComputableInPolyTime ψ encIn encCNF)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => gzMatB (N x) (ψ x) (d x))
      encIn (encList (encList encRat)) := by
  polytime [gzMatB]

private theorem computableInPolyTime_gilboaZemelCode :
    ComputableInPolyTime gilboaZemelCode encCNF encBimatrix := by
  polytime [gilboaZemelCode]

end PolyTimeCode

/-! #### Polynomial-time reductions and NP-hardness headlines (Theorem 2.3, p. 33) -/

/-- Polynomial-time many-one reduction `SAT ≤ₚ SymGameHasTwoNash`. -/
theorem polyTimeReducible_SAT_SymGameHasTwoNash :
    PolyTimeReducible encCNF encBimatrix SAT SymGameHasTwoNash :=
  ⟨gilboaZemelCode, computableInPolyTime_gilboaZemelCode,
    gilboaZemelCode_mem_SymGameHasTwoNash_iff⟩

/-- **Deciding whether a symmetric rational two-player game has at least two distinct mixed Nash
equilibria is `NP`-hard** ([Papadimitriou2007], Theorem 2.3, bullet 1, p. 33; `NP` membership
remains open under #7789). -/
theorem SymGameHasTwoNash_npHard : NPHard encBimatrix SymGameHasTwoNash :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_SymGameHasTwoNash

/-- Polynomial-time many-one reduction `SAT ≤ₚ SymGameHasNashPayoffGe`. -/
theorem polyTimeReducible_SAT_SymGameHasNashPayoffGe :
    PolyTimeReducible encCNF encBimatrixThresholdInstance SAT SymGameHasNashPayoffGe :=
  ⟨fun φ => ⟨gilboaZemelCode φ, 2⟩,
    encBimatrixThresholdInstance_mk_polyTime computableInPolyTime_gilboaZemelCode (const (2 : ℚ)),
    gilboaZemelCode_mem_SymGameHasNashPayoffGe_iff⟩

/-- **Deciding whether a symmetric rational two-player game has a mixed Nash equilibrium with
player-1 payoff at least a given rational threshold is `NP`-hard** ([Papadimitriou2007],
Theorem 2.3, bullet 2, p. 33; `NP` membership remains open under #7789). -/
theorem SymGameHasNashPayoffGe_npHard :
    NPHard encBimatrixThresholdInstance SymGameHasNashPayoffGe :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_SymGameHasNashPayoffGe

/-- Polynomial-time many-one reduction `SAT ≤ₚ SymGameHasNashTotalPayoffGe`. -/
theorem polyTimeReducible_SAT_SymGameHasNashTotalPayoffGe :
    PolyTimeReducible encCNF encBimatrixThresholdInstance SAT SymGameHasNashTotalPayoffGe :=
  ⟨fun φ => ⟨gilboaZemelCode φ, 4⟩,
    encBimatrixThresholdInstance_mk_polyTime computableInPolyTime_gilboaZemelCode (const (4 : ℚ)),
    gilboaZemelCode_mem_SymGameHasNashTotalPayoffGe_iff⟩

/-- **Deciding whether a symmetric rational two-player game has a mixed Nash equilibrium with
total payoff at least a given rational threshold is `NP`-hard** ([Papadimitriou2007],
Theorem 2.3, bullet 3, p. 33; `NP` membership remains open under #7789). -/
theorem SymGameHasNashTotalPayoffGe_npHard :
    NPHard encBimatrixThresholdInstance SymGameHasNashTotalPayoffGe :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_SymGameHasNashTotalPayoffGe

/-- Polynomial-time many-one reduction `SAT ≤ₚ SymGameHasNashSupportGt`. -/
theorem polyTimeReducible_SAT_SymGameHasNashSupportGt :
    PolyTimeReducible encCNF encBimatrixSupportBoundInstance SAT SymGameHasNashSupportGt :=
  ⟨fun φ => ⟨gilboaZemelCode φ, 1⟩,
    encBimatrixSupportBoundInstance_mk_polyTime computableInPolyTime_gilboaZemelCode
      (const (1 : ℕ)),
    gilboaZemelCode_mem_SymGameHasNashSupportGt_iff⟩

/-- **Deciding whether a symmetric rational two-player game has a mixed Nash equilibrium with
support size strictly greater than a given number is `NP`-hard** ([Papadimitriou2007],
Theorem 2.3, bullet 4, p. 33; `NP` membership remains open under #7789). -/
theorem SymGameHasNashSupportGt_npHard :
    NPHard encBimatrixSupportBoundInstance SymGameHasNashSupportGt :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_SymGameHasNashSupportGt

/-- Polynomial-time many-one reduction `SAT ≤ₚ SymGameHasNashSupportContains`. -/
theorem polyTimeReducible_SAT_SymGameHasNashSupportContains :
    PolyTimeReducible encCNF encBimatrixStrategyIndexInstance SAT SymGameHasNashSupportContains :=
  ⟨fun φ => ⟨gilboaZemelCode φ, 1⟩,
    encBimatrixStrategyIndexInstance_mk_polyTime computableInPolyTime_gilboaZemelCode
      (const (1 : ℕ)),
    gilboaZemelCode_mem_SymGameHasNashSupportContains_iff⟩

/-- **Deciding whether a symmetric rational two-player game has a mixed Nash equilibrium whose
support contains a given pure strategy is `NP`-hard** ([Papadimitriou2007], Theorem 2.3,
bullet 5, p. 33; `NP` membership remains open under #7789). -/
theorem SymGameHasNashSupportContains_npHard :
    NPHard encBimatrixStrategyIndexInstance SymGameHasNashSupportContains :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_SymGameHasNashSupportContains

/-- Polynomial-time many-one reduction `SAT ≤ₚ SymGameHasNashSupportOmits`. -/
theorem polyTimeReducible_SAT_SymGameHasNashSupportOmits :
    PolyTimeReducible encCNF encBimatrixStrategyIndexInstance SAT SymGameHasNashSupportOmits :=
  ⟨fun φ => ⟨gilboaZemelCode φ, 0⟩,
    encBimatrixStrategyIndexInstance_mk_polyTime computableInPolyTime_gilboaZemelCode
      (const (0 : ℕ)),
    gilboaZemelCode_mem_SymGameHasNashSupportOmits_iff⟩

/-- **Deciding whether a symmetric rational two-player game has a mixed Nash equilibrium whose
support omits a given pure strategy is `NP`-hard** ([Papadimitriou2007], Theorem 2.3,
bullet 6, p. 33; `NP` membership remains open under #7789). -/
theorem SymGameHasNashSupportOmits_npHard :
    NPHard encBimatrixStrategyIndexInstance SymGameHasNashSupportOmits :=
  CookLevin.SAT_npHard.trans polyTimeReducible_SAT_SymGameHasNashSupportOmits

end BimatrixCode

end Cslib.GameTheory
