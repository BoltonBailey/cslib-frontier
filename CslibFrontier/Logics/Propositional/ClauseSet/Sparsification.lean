/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.Bounds
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.RealLog

/-!
# Combinatorial sparsification covers

The combinatorial (existential) step of the sparsification lemma (after
[ImpagliazzoPaturiZane2001]; [CalabroImpagliazzoPaturi2006]): for every width `k` and every `ε > 0`
there is a constant `c` such that every formula in conjunctive normal form of width `k` over `N`
variables has a family of at most `2 ^ (ε N)` width-`k` formulas in each of which every variable
occurs in at most `c` clauses, each accepting only inputs the original accepts and together covering
all satisfying assignments of the original.

**Scope note:** This module proves only the existential combinatorial cover, not the full
algorithmic sparsification lemma of [ImpagliazzoPaturiZane2001]: it does not assert the
`poly(N) * 2 ^ (ε N)` generation-time bound, does not state an explicit closed-form `c(k, ε)` bound,
and drops the `Refines ψ φ` subclause property (which is proved in
`Cslib.Logic.PL.ClauseSet.Sparsification.exists_leaves` in
`CslibFrontier/Logics/Propositional/ClauseSet/Sparsification/Bounds.lean`).
For the algorithmic machine-level consequence, see
`CslibFrontier.Computability.Complexity.FineGrained.Sparsification`, which proves the native
multi-tape Turing machine depth-first-search decider transfer
`Cslib.Complexity.exists_decidableInExpTime_numVars_of_length` rather than a standalone
`Fs`-emitting transducer.

The proof follows [CalabroImpagliazzoPaturi2006]. While some set
`H` of `h ≥ 1` literals is contained in at least `θ (c - h)` clauses of size `c > h`, branch on
whether `H` is satisfied: either add the clause `H`, or add every *petal* `C \ H`; choose `c`
smallest and then `h` largest, and remove clauses that strictly contain others. The clauses a step
introduces are new along its branch, and fewer than `2 θ (c - h)` new clauses of size `c`
containing a fixed clause of size `h` are present at once. With thresholds
`θ j = α (2 k α) ^ (2 j - 1)`, a branch has length at most `N k (2 k α) ^ (2 k)` and at most
`(k - 1) N / α` petal steps, so the number of leaves is a binomial tail, below `2 ^ (ε N)` once
`α` is large. The leaves have no heavy hearts, so every literal occurs in at most `∑_{c < k} θ c`
of their clauses.

## Main results

* `Cslib.Logic.PL.ClauseSet.Sparsification.exists_sum_choose_le`: the leaf count is below
  `2 ^ (ε N)` for a suitable parameter.
* `Cslib.Logic.PL.ClauseSet.exists_sparse_cover`: combinatorial sparse-cover existence for clause
  sets.
* `Cslib.Logic.PL.CNF.exists_sparse_cover`: combinatorial sparse-cover existence for formulas in
  conjunctive normal form.

## References

* [R. Impagliazzo, R. Paturi, F. Zane, *Which problems have strongly exponential
  complexity?*][ImpagliazzoPaturiZane2001]
* [C. Calabro, R. Impagliazzo, R. Paturi, *A duality between clause width and clause density for
  SAT*][CalabroImpagliazzoPaturi2006]
-/

public section

universe u

namespace Cslib.Logic.PL

open Finset Filter

/-- **The leaves are few.** For every width `k ≥ 1` and every `ε > 0` there is a parameter `α ≥ 1`
for which the bound `∑_{j ≤ (k - 1) N / α} (N k X ^ (2 k) choose j)` on the number of leaves
(`ClauseSet.Sparsification.exists_leaves`) is at most `2 ^ (ε N)`, for every number `N` of
variables. -/
theorem ClauseSet.Sparsification.exists_sum_choose_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℕ, 1 ≤ α ∧ ∀ N : ℕ,
      (∑ j ∈ range ((k - 1) * N / α + 1),
        (N * (k * Sparsification.base k α ^ (2 * k))).choose j : ℝ) ≤ 2 ^ (ε * N) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the parameter `M` controls `exp (Λ / T)`
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (ε * Real.log 2))
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hM1 : 1 ≤ M := by exact_mod_cast hMpos
  have hMε : 1 / (M : ℝ) ≤ ε / 2 * Real.log 2 := by
    rw [div_le_iff₀ hMpos]
    have := (div_lt_iff₀ (by positivity : 0 < ε * Real.log 2)).mp hM
    nlinarith
  -- the parameter `α` controls `T ^ ρ`
  set r : ℝ := (2 : ℝ) ^ (ε / 2) with hr
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) (by positivity)
  set C₀ : ℝ := ((M * k * (2 * k) ^ (2 * k) : ℕ) : ℝ) ^ (k - 1)
  obtain ⟨α, hα, hαbound⟩ :=
    Real.exists_one_le_and_mul_pow_le_pow C₀ (2 * k * (k - 1)) hr1
  refine ⟨α, hα, fun N => ?_⟩
  set X := Sparsification.base k α
  set Λ := N * (k * X ^ (2 * k))
  set ρ := (k - 1) * N / α
  set T := M * (k * X ^ (2 * k))
  have hX : 1 ≤ X := Sparsification.one_le_base hk hα
  have hT : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))))
  have hTR1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsum := sum_choose_le_exp_mul_pow Λ ρ (T : ℝ) hTR1
  -- `exp (Λ / T) ≤ 2 ^ (ε N / 2)`
  have hexp : Real.exp (Λ / T) ≤ (2 : ℝ) ^ (ε / 2 * N) := by
    have hΛT : (Λ : ℝ) / T = N / M := by
      have hKX : (0 : ℝ) < (k * X ^ (2 * k) : ℕ) := by
        exact_mod_cast Nat.mul_pos (by omega) (pow_pos (by omega) _)
      simp only [Λ, T, Nat.cast_mul] at hKX ⊢
      field_simp
    rw [hΛT]
    real_log [hMε, show (0 : ℝ) ≤ N by positivity]
  -- `T ^ ρ ≤ 2 ^ (ε N / 2)`
  have hTK : (T : ℝ) ^ (k - 1) ≤ r ^ α := by
    have hTeq : (T : ℝ) ^ (k - 1) = C₀ * (α : ℝ) ^ (2 * k * (k - 1)) := by
      simp only [T, X, Sparsification.base, C₀, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hTeq]
    exact hαbound
  have hTρ : (T : ℝ) ^ ρ ≤ (2 : ℝ) ^ (ε / 2 * N) := by
    have hαρ : (ρ : ℝ) * α ≤ ((k - 1 : ℕ) : ℝ) * N := by exact_mod_cast Nat.div_mul_le_self _ _
    have hαpos : (0 : ℝ) < α := by exact_mod_cast (by omega : 0 < α)
    rw [hr] at hTK
    real_log [hαρ, hTK, show (0 : ℝ) ≤ N by positivity]
  calc (∑ j ∈ range (ρ + 1), (Λ.choose j : ℝ))
      ≤ Real.exp (Λ / T) * (T : ℝ) ^ ρ := hsum
    _ ≤ (2 : ℝ) ^ (ε / 2 * N) * (2 : ℝ) ^ (ε / 2 * N) := by gcongr
    _ = 2 ^ (ε * N) := by real_log

/-- **Combinatorial (existential) step of the sparsification lemma for clause sets** (after
[ImpagliazzoPaturiZane2001]; [CalabroImpagliazzoPaturi2006]). For every width `k` and every `ε > 0`
there is a constant `c` such that every clause set `φ` over `N` variables whose clauses have at
most `k` literals has a family `Ψ` of at most `2 ^ (ε N)` clause sets whose clauses have at most
`k` literals, in each of which every variable occurs in at most `c` clauses, each having only
solutions of `φ`, and whose solutions together cover those of `φ`. This existential step does not
assert the `poly(N) * 2 ^ (ε N)` generation time, an explicit `c(k, ε)` formula, or the `Refines`
subclause property (available in `ClauseSet.Sparsification.exists_leaves`); see
`CslibFrontier.Computability.Complexity.FineGrained.Sparsification` for the native-TM DFS
decider-transfer `Cslib.Complexity.exists_decidableInExpTime_numVars_of_length`. -/
theorem ClauseSet.exists_sparse_cover (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (φ : ClauseSet V),
      (∀ C ∈ φ, C.card ≤ k) →
      ∃ Ψ : Finset (ClauseSet V), (Ψ.card : ℝ) ≤ 2 ^ (ε * Fintype.card V) ∧
        (∀ ψ ∈ Ψ, (∀ C ∈ ψ, C.card ≤ k) ∧ (∀ v, ψ.occurrences v ≤ c) ∧
          ψ.solutions ⊆ φ.solutions) ∧
        φ.solutions ⊆ Ψ.biUnion ClauseSet.solutions := by
  set K := max k 1
  have hK : 1 ≤ K := le_max_right _ _
  obtain ⟨α, hα, hcount⟩ := Sparsification.exists_sum_choose_le hK hε
  refine ⟨2 * ∑ j ∈ range K, Sparsification.threshold K α j, fun V _ _ φ hφ => ?_⟩
  have hφK : ∀ C ∈ φ, C.card ≤ K := fun C hC => (hφ C hC).trans (le_max_left _ _)
  obtain ⟨Ψ, hcard, hleaves, hcover⟩ := Sparsification.exists_leaves hK hα φ hφK
  refine ⟨Ψ, (Nat.cast_le.mpr hcard).trans (by exact_mod_cast hcount (Fintype.card V)),
    fun ψ hψ => ?_, fun x hx => ?_⟩
  · obtain ⟨hsparse, hrefine, hsat⟩ := hleaves ψ hψ
    have hw {m} (hm : ∀ D ∈ φ, D.card ≤ m) (C) (hC : C ∈ ψ) : C.card ≤ m :=
      let ⟨D, hD, hCD⟩ := hrefine C hC
      (card_le_card hCD).trans (hm D hD)
    exact ⟨hw hφ, Sparsification.occurrences_le_of_sparse
      (Sparsification.one_le_threshold hK hα) hsparse (hw hφK),
      fun x hx => mem_solutions.mpr (hsat x (mem_solutions.mp hx))⟩
  · obtain ⟨ψ, hψ, hψx⟩ := hcover x (mem_solutions.mp hx)
    exact mem_biUnion.mpr ⟨ψ, hψ, mem_solutions.mpr hψx⟩

/-- **Combinatorial (existential) step of the sparsification lemma for CNFs** (after
[ImpagliazzoPaturiZane2001]; [CalabroImpagliazzoPaturi2006]). For every width `k` and every `ε > 0`
there is a constant `c` such that every formula `φ` in conjunctive normal form over `N` variables
whose clauses have at most `k` literals has a list `Fs` of at most `2 ^ (ε N)` width-`k` formulas,
in each of which every variable occurs in at most `c` clauses, each accepting only inputs that `φ`
accepts, and such that every input that `φ` accepts is accepted by some member of `Fs`. This
existential step does not assert `poly(N) * 2 ^ (ε N)` generation time, an explicit `c(k, ε)`
bound, or the `Refines` subclause property (available in `ClauseSet.Sparsification.exists_leaves`);
see `CslibFrontier.Computability.Complexity.FineGrained.Sparsification` for the native-TM DFS
decider-transfer `Cslib.Complexity.exists_decidableInExpTime_numVars_of_length`. -/
theorem CNF.exists_sparse_cover (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (φ : CNF V), (∀ cl ∈ φ, cl.length ≤ k) →
      ∃ Fs : List (CNF V), (Fs.length : ℝ) ≤ 2 ^ (ε * Fintype.card V) ∧
        (∀ F ∈ Fs, (∀ cl ∈ F, cl.length ≤ k) ∧ (∀ v, F.occurrences v ≤ c) ∧
          ∀ x, F.eval x = true → φ.eval x = true) ∧
        ∀ x, φ.eval x = true → ∃ F ∈ Fs, F.eval x = true := by
  obtain ⟨c, hc⟩ := ClauseSet.exists_sparse_cover k hε
  refine ⟨c, fun V _ _ φ hφ => ?_⟩
  obtain ⟨Ψ, hcard, hleaves, hcover⟩ := hc V φ.toClauseSet fun C hC =>
    let ⟨cl, hcl, hle⟩ := CNF.exists_card_le_of_mem_toClauseSet hC
    hle.trans (hφ cl hcl)
  refine ⟨Ψ.toList.map ClauseSet.toCNF, by simpa using hcard, fun F hF => ?_, fun x hx => ?_⟩
  · obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hF
    obtain ⟨hwidth, hocc, hsol⟩ := hleaves ψ (Finset.mem_toList.mp hψ)
    refine ⟨fun _ => ClauseSet.length_le_of_mem_toCNF hwidth,
      fun v => (ClauseSet.occurrences_toCNF ψ v).trans_le (hocc v), fun x hx => ?_⟩
    rw [← CNF.sat_toClauseSet_iff, ← ClauseSet.mem_solutions]
    exact hsol (ClauseSet.mem_solutions.mpr ((ClauseSet.eval_toCNF_eq_true_iff ψ x).mp hx))
  · obtain ⟨ψ, hψ, hψx⟩ := Finset.mem_biUnion.mp
      (hcover (ClauseSet.mem_solutions.mpr ((CNF.sat_toClauseSet_iff φ x).mpr hx)))
    exact ⟨ψ.toCNF, List.mem_map.mpr ⟨ψ, Finset.mem_toList.mpr hψ, rfl⟩,
      (ClauseSet.eval_toCNF_eq_true_iff ψ x).mpr (ClauseSet.mem_solutions.mp hψx)⟩

/-- Boundary check: `CNF.exists_sparse_cover` applies non-vacuously at width `k = 0` (on an
unsatisfiable empty-clause CNF, forcing every leaf in the cover to be unsatisfiable) and at
width `k = 2` (on a nonempty satisfiable `2`-CNF, forcing the cover to contain a satisfying
sparse leaf whose solutions all satisfy `φ`). -/
private example :
    (∃ c : ℕ, ∃ Fs : List (CNF (Fin 1)), (Fs.length : ℝ) ≤ 2 ^ ((1 / 2 : ℝ) * 1) ∧
      ∀ F ∈ Fs, (∀ cl ∈ F, cl.length ≤ 0) ∧ (∀ v, F.occurrences v ≤ c) ∧ ¬ F.Satisfiable) ∧
    (let φ : CNF (Fin 2) := [[(0, true), (1, false)], [(1, true)]]
    ∃ c : ℕ, ∃ Fs : List (CNF (Fin 2)), (Fs.length : ℝ) ≤ 2 ^ ((1 / 2 : ℝ) * 2) ∧
      (∀ F ∈ Fs, (∀ cl ∈ F, cl.length ≤ 2) ∧ (∀ v, F.occurrences v ≤ c) ∧
        ∀ x, F.eval x = true → φ.eval x = true) ∧
      ∃ F ∈ Fs, F.eval (fun _ => true) = true) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := CNF.exists_sparse_cover.{0} 0 (show (0 : ℝ) < 1 / 2 by norm_num)
    obtain ⟨Fs, hlen, hleaves, -⟩ := hc (Fin 1) [[]] (by simp)
    refine ⟨c, Fs, by simpa using hlen, fun F hF => ?_⟩
    obtain ⟨hw, hocc, hsound⟩ := hleaves F hF
    exact ⟨hw, hocc, fun ⟨x, hx⟩ => by simpa using hsound x hx⟩
  · let φ : CNF (Fin 2) := [[(0, true), (1, false)], [(1, true)]]
    obtain ⟨c, hc⟩ := CNF.exists_sparse_cover.{0} 2 (show (0 : ℝ) < 1 / 2 by norm_num)
    obtain ⟨Fs, hlen, hleaves, hcover⟩ := hc (Fin 2) φ (by
      intro cl hcl
      simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl <;> decide)
    obtain ⟨F, hF, hFeval⟩ := hcover (fun _ => true) (by decide)
    exact ⟨c, Fs, by simpa using hlen, hleaves, F, hF, hFeval⟩

end Cslib.Logic.PL
