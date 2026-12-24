/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Quantum.WorstToAverage.Tessellation
public import CslibFrontier.Computability.DecisionTree.QueryTree
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.Bogolyubov
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Probability.Freivalds
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic, Combinatorial, and Query-Complexity Reduction Components (TR26-360 §§4, 7 & App. A)

This module is **Part 2 (Layer B) of Issue #18399**, combining Layer A
(`CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov`) with `Tessellation`,
`Cslib.QueryTree`, `MvPolynomial.shift`, and `Cslib.Probability.Freivalds`
to formalize the algebraic, combinatorial, and query-complexity reduction components and classical
companions of Castro-Silva, Golovnev, Gur, and Wolf (*A Quadratic Bogolyubov Theorem and Quantum
Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000):

> **Scope & quantitative-bound disclosure (`#18399` remains open):**
> * The theorems below formalize the **existential, algebraic, combinatorial, and query-complexity
>   components** of TR26-360 §§4.3, 6-7, and Appendix A, not the full end-to-end quantum circuit /
>   runtime reduction of Theorem 7.1 (or the algorithmic sampler of Theorem 4.9), which remain open
>   in `#18399`.
> * In Appendix A.1, `exists_randomness_avg_success_ge`, `freivalds_vec_eq_error_le`,
>   `tv_advice_amplification_tail_le`, `poly_degree_inclusion_exclusion`, and
>   `poly_inclusion_exclusion_self_correct` formalize only the finite expectation-averaging,
>   scalar-powered Freivalds vector-equality error, scalar exponential-tail arithmetic, and
>   inclusion-exclusion self-correction steps; full Lemmas A.3, A.4, A.5 and Theorem A.1 (with
>   concrete computational models, Trevisan-Vadhan advice/runtime bounds, and a folded-polynomial
>   verifier) remain open in `#18399`.
> * In Appendix A.2, `singleMonomial_queryTree_success_le` formalizes only the single-monomial
>   coefficient-query-tree step of Theorem A.7 (giving an `Ω(n^{d+1})` lower bound for fixed `d`);
>   the two-oracle RSR model with an `ε`-average-case evaluation oracle `𝒪`, elimination of `𝒪_0`
>   and non-multilinear/lower-degree coefficient queries, wiring to
>   `zero_oracle_valid_for_singleMonomial`, and worst-case `∃ P 𝒪` impossibility of Theorem A.7
>   remain open in `#18399`.
> * The unconditional `𝔽₂ⁿ` sparse-shift 7-point recovery results
>   (`exists_quad_bogolyubov_seven_point_f2_exp`, `exists_verified_sparse_shift_recovery_f2_exp`)
>   are restricted to `p = 2` and consume Layer A's `robust_quadratic_bogolyubov_f2_exp` (via
>   Ruzsa's torsion Freiman bound), so the variety complexity `quadBogolyubovExpComplexity (α / 2)`
>   is **exponential** (`2 ^ (Ω(α ^ (-4480)))`), not `poly(1 / α)`.
> * The conditional §4/§7 polynomial-codimension versions
>   (`exists_quad_bogolyubov_seven_point_of_relative_u3_inverse`,
>   `exists_verified_sparse_shift_recovery_of_relative_u3_inverse`) achieve `poly(1 / α)`
>   codimension assuming Layer A's centered-indicator `RelativeU3InverseHypothesis C₀ k₀`.
>   Upgrading the unconditional complexity to `poly(1 / α)`, formalizing the full quantum
>   algorithm of Theorem 7.1, and generalizing to odd primes `p` remain tracked in `#18399`.

1. **Good-set threshold density and quality (`verifiedGoodSet`,
   `verified_goodSet_density_and_quality`, §7.2):**
   if `p(z) ≤ a(z) ≤ p(z) + α / 8`, `a(z) ≤ 1`, `𝔼_z p(z) ≥ α`, and `r_z ∈ [α / 4, α / 2]`, then
   `A_r = {z | r_z ≤ a(z)}` has density `|A_r| / 2^n ≥ α / 2` and every `z ∈ A_r` satisfies
   `p(z) ≥ α / 8`.
2. **Sparse shifts inside quadratic varieties (`exists_sparse_shift_in_quadraticVariety`,
   connecting `Tessellation.exists_sparse_shift_in_zeroLocus` to Layer A's `QuadraticVariety`):**
   representing any nonempty `W : QuadraticVariety n` as the common zero locus of `W.complexity`
   degree-`≤ 2` polynomials over `ZMod 2` (via `Cslib.BitString.orthogonal` and `anf_expansion`),
   every input `x ∈ 𝔽₂ⁿ` admits a sparse shift `s` with `x + s ∈ W.carrier` and
   `|(coordSupp s)| ≤ 320 * W.complexity`.
3. **Existential 7-point Bogolyubov recovery and verified sparse-shift recovery
   (`exists_quad_bogolyubov_seven_point_f2_exp`,
   `exists_quad_bogolyubov_seven_point_of_relative_u3_inverse`,
   `exists_verified_sparse_shift_recovery_f2_exp`,
   `exists_verified_sparse_shift_recovery_of_relative_u3_inverse`, §§4.3, 6, 7.2):**
   genuinely wires `verified_goodSet_density_and_quality`, Layer A robust quadratic Bogolyubov,
   `exists_sparse_shift_in_quadraticVariety`, quantitative punctured-3-cube density,
   `QuadMap.seven_point_recovery`, and `QuadMap.shiftRecover_eq`.
4. **Classical non-uniform WC-to-AC component steps for degree-`d` maps (Appendix A.1):**
   `exists_randomness_avg_success_ge` (finite expectation-averaging step of Lemma A.3 /
   `lem:fromTVtoNU`),
   `freivalds_vec_eq_error_le` (scalar-powered Freivalds vector-equality error-bound step of
   Lemma A.4 / `lem:verification`, via `Cslib.Probability.Freivalds`),
   `tv_advice_amplification_tail_le` (scalar exponential-tail arithmetic step of Lemma A.5 /
   `lem:TV`),
   `poly_degree_inclusion_exclusion` (Eq. `eq:incl-excl`, via `MvPolynomial.shift`), and
   `poly_inclusion_exclusion_self_correct` (randomized inclusion-exclusion self-correction step of
   Theorem A.1 / `thm:nonuniform`).
5. **Single-monomial coefficient-query-tree step for uniform classical RSRs (Appendix A.2):**
   `singleMonomialEval`, `zero_oracle_valid_for_singleMonomial`, `singleMonomialOracle`,
   `card_singleMonomial_tree_wins_le`, and `singleMonomial_queryTree_success_le`
   (single-monomial coefficient-query-tree step of Theorem A.7 over `Cslib.QueryTree`, yielding
   an `Ω(n^{d+1})` lower bound for fixed `d`).

## References

* D. Castro-Silva, A. Golovnev, T. Gur, and J. Wolf, *A Quadratic Bogolyubov Theorem and Quantum
  Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000 (Dec 2026), §4.3, §6,
  §7.2, and Appendix A.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Complexity.Quantum.WorstToAverage

open Finset Module Cslib
open Cslib.BooleanAnalysis.DicksonBent Cslib.BooleanAnalysis.QuadraticBogolyubov
open scoped BigOperators

/-! ### Part 1: Verified Good-Set Density, Sparse Shifts in Varieties, and 7-Point Recovery -/

/-- Good-set `A_r = {z ∈ 𝔽₂ⁿ | r z ≤ a z}` selected by threshold profile `r` (TR26-360 §7.2). -/
@[expose] noncomputable def verifiedGoodSet {n : ℕ} (a r : (Fin n → ZMod 2) → ℝ) :
    Finset (Fin n → ZMod 2) :=
  open Classical in univ.filter fun z => r z ≤ a z

/-- Membership characterization for `verifiedGoodSet`. -/
@[simp, scoped grind =]
theorem mem_verifiedGoodSet {n : ℕ} (a r : (Fin n → ZMod 2) → ℝ) (z : Fin n → ZMod 2) :
    z ∈ verifiedGoodSet a r ↔ r z ≤ a z := by
  classical simp [verifiedGoodSet]

/-- **Good-set density and quality guarantee (TR26-360 §7.2)**:
if `p(z) ≤ a(z) ≤ p(z) + α / 8`, `a(z) ≤ 1`, `𝔼_z p(z) ≥ α`, and `r(z) ∈ [α / 4, α / 2]` for
every `z ∈ 𝔽₂ⁿ`, then `|A_r| / 2^n ≥ α / 2` and every `z ∈ A_r` satisfies `p(z) ≥ α / 8`. -/
theorem verified_goodSet_density_and_quality {n : ℕ} (p a r : (Fin n → ZMod 2) → ℝ)
    {α : ℝ} (ha_lo : ∀ z, p z ≤ a z) (ha_hi : ∀ z, a z ≤ p z + α / 8)
    (ha_le1 : ∀ z, a z ≤ 1) (hp_avg : α ≤ 𝔼 z : Fin n → ZMod 2, p z)
    (hr_lo : ∀ z, α / 4 ≤ r z) (hr_hi : ∀ z, r z ≤ α / 2) :
    α / 2 ≤ ((verifiedGoodSet a r).card : ℝ) / (2 : ℝ) ^ n ∧
    ∀ z ∈ verifiedGoodSet a r, α / 8 ≤ p z := by
  classical
  have hα0 : 0 ≤ α := by linarith [hr_lo 0, hr_hi 0]
  have ha_avg : α ≤ 𝔼 z : Fin n → ZMod 2, a z :=
    hp_avg.trans (Finset.expect_le_expect fun z _ => ha_lo z)
  have hqual : ∀ z ∈ verifiedGoodSet a r, α / 8 ≤ p z := fun z hz => by
    have hrz : r z ≤ a z := (mem_verifiedGoodSet a r z).mp hz
    linarith [hr_lo z, ha_hi z]
  have hmarkov : (𝔼 z : Fin n → ZMod 2, a z) ≤
      α / 2 + ((verifiedGoodSet a r).card : ℝ) / (2 : ℝ) ^ n := by
    have hpt : ∀ z : Fin n → ZMod 2,
        a z ≤ α / 2 + if z ∈ verifiedGoodSet a r then (1 : ℝ) else 0 := fun z => by
      by_cases hz : z ∈ verifiedGoodSet a r
      · rw [ite_eq_left hz]; linarith [ha_le1 z]
      · rw [ite_eq_right hz, add_zero]
        have hlt : a z < r z := lt_of_not_ge (fun h => hz ((mem_verifiedGoodSet a r z).mpr h))
        linarith [hr_hi z]
    refine (Finset.expect_le_expect fun z _ => hpt z).trans_eq ?_
    rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
      Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Finset.sum_boole]
    push_cast
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact ⟨by linarith, hqual⟩

/-- **Sparse shift into any nonempty `QuadraticVariety` over `𝔽₂ⁿ`** (connecting
`Tessellation.exists_sparse_shift_in_zeroLocus` / Theorem 6.3 directly to Layer A's
`QuadraticVariety`): representing `W.carrier` as the common zero locus of `W.complexity`
degree-`≤ 2` polynomials via `Cslib.BitString.orthogonal` and `anf_expansion`, every input
`x : Fin n → ZMod 2` admits a shift `s` with `x + s ∈ W.carrier` and
`|(coordSupp s)| ≤ 320 * W.complexity`. -/
theorem exists_sparse_shift_in_quadraticVariety {n : ℕ} (W : QuadraticVariety n)
    (hne : W.carrier.Nonempty) (x : Fin n → ZMod 2) :
    ∃ s : Fin n → ZMod 2, x + s ∈ W.carrier ∧ (coordSupp s).card ≤ 320 * W.complexity := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Vorth := Cslib.BitString.orthogonal W.dir
  have hdim : Module.finrank (ZMod 2) Vorth = W.linCodim := by
    have h1 := Cslib.BitString.finrank_orthogonal_add_finrank W.dir
    have h2 := W.linCodim_add_finrank
    rw [Fintype.card_fin] at h1
    dsimp only [Vorth]; omega
  let b : Basis (Fin W.linCodim) (ZMod 2) Vorth :=
    (Module.finBasis (ZMod 2) Vorth).reindex (finCongr hdim)
  let linPoly (k : Fin W.linCodim) : MvPolynomial (Fin n) (ZMod 2) :=
    (∑ i : Fin n, MvPolynomial.C ((b k).val i) * MvPolynomial.X i) +
      MvPolynomial.C (dotProduct W.origin (b k).val)
  let quadPoly (j : Fin W.quadCount) : MvPolynomial (Fin n) (ZMod 2) :=
    (∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ 2),
      MvPolynomial.C (boolAnfCoeff (W.quads j) S) * ∏ i ∈ S, MvPolynomial.X i) +
      MvPolynomial.C (W.rhs j)
  let F : Fin (W.linCodim + W.quadCount) → MvPolynomial (Fin n) (ZMod 2) :=
    fun m => Sum.elim linPoly quadPoly (finSumFinEquiv.symm m)
  have hlin_eval (y : Fin n → ZMod 2) (k : Fin W.linCodim) :
      MvPolynomial.eval y (linPoly k) = dotProduct (y + W.origin) (b k).val := by
    rw [add_dotProduct]
    simp only [linPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      dotProduct]
    congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hquad_eval (y : Fin n → ZMod 2) (j : Fin W.quadCount) :
      MvPolynomial.eval y (quadPoly j) = W.quads j y + W.rhs j := by
    simp only [quadPoly, map_add, map_sum, map_mul, map_prod, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    congr 1
    rw [anf_expansion (W.quads j) y]
    refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
    have hgt : 2 < S.card := by simpa using hS
    rw [(boolAlgDeg_le_iff (W.quads j) 2).mp (W.quads_deg j) S hgt, zero_mul]
  have hmem_iff (y : Fin n → ZMod 2) : y ∈ zeroLocus F ↔ y ∈ W.carrier := by
    rw [mem_zeroLocus, QuadraticVariety.mem_carrier]
    have hsplit : (∀ m : Fin (W.linCodim + W.quadCount), MvPolynomial.eval y (F m) = 0) ↔
        (∀ k : Fin W.linCodim, MvPolynomial.eval y (linPoly k) = 0) ∧
        (∀ j : Fin W.quadCount, MvPolynomial.eval y (quadPoly j) = 0) :=
      ⟨fun h => ⟨fun k => by simpa [F] using h (finSumFinEquiv (Sum.inl k)),
          fun j => by simpa [F] using h (finSumFinEquiv (Sum.inr j))⟩,
        fun ⟨hl, hq⟩ m => by
          rcases h : finSumFinEquiv.symm m with k | j <;> simp [F, h, hl, hq]⟩
    rw [hsplit]
    refine and_congr ?_ (forall_congr' fun j => by rw [hquad_eval, CharTwo.add_eq_zero])
    simp_rw [hlin_eval]
    refine ⟨fun h => ?_, fun hy k => Cslib.BitString.mem_orthogonal.mp (b k).property _ hy⟩
    rw [← Cslib.BitString.orthogonal_orthogonal W.dir, Cslib.BitString.mem_orthogonal]
    intro v hv
    have hv_eq : v = ∑ k : Fin W.linCodim, b.repr ⟨v, hv⟩ k • (b k).val := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val (b.sum_repr ⟨v, hv⟩).symm
    rw [hv_eq, sum_dotProduct]
    exact Finset.sum_eq_zero fun k _ => by rw [smul_dotProduct, dotProduct_comm, h k, smul_zero]
  have hdeg : ∀ m : Fin (W.linCodim + W.quadCount), (F m).totalDegree ≤ 2 := fun m => by
    rcases h : finSumFinEquiv.symm m with k | j
    · simp only [F, h, Sum.elim_inl, linPoly]; total_degree
    · simp only [F, h, Sum.elim_inr, quadPoly]
      have hterm : ∀ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≤ 2),
          (MvPolynomial.C (boolAnfCoeff (W.quads j) S) * ∏ i ∈ S, MvPolynomial.X i).totalDegree ≤
            2 := fun S hS => by
        have hSc : S.card ≤ 2 := (mem_filter.mp hS).2
        total_degree
      total_degree
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨s, hs, hcard, _⟩ :=
    exists_sparse_shift_in_zeroLocus F hdeg ⟨w₀, (hmem_iff w₀).mpr hw₀⟩ x
  refine ⟨s, (hmem_iff (x + s)).mp hs, ?_⟩
  rw [QuadraticVariety.complexity_eq]
  omega

/-- Helper: seven lower bounds `c ≤ p_i` (`0 ≤ c`) multiply to `c ^ 7 ≤ p₁ ⋯ p₇`. -/
private theorem pow_seven_le_mul_seven {c p₁ p₂ p₃ p₄ p₅ p₆ p₇ : ℝ} (hc : 0 ≤ c)
    (h1 : c ≤ p₁) (h2 : c ≤ p₂) (h3 : c ≤ p₃) (h4 : c ≤ p₄) (h5 : c ≤ p₅) (h6 : c ≤ p₆)
    (h7 : c ≤ p₇) :
    c ^ 7 ≤ p₁ * p₂ * p₃ * p₄ * p₅ * p₆ * p₇ := by
  have hm : ∀ {u v a b : ℝ}, 0 ≤ u → 0 ≤ a → u ≤ v → a ≤ b → u * a ≤ v * b :=
    fun hu ha huv hab => mul_le_mul huv hab ha (hu.trans huv)
  calc c ^ 7 = c * c * c * c * c * c * c := by ring
    _ ≤ p₁ * p₂ * p₃ * p₄ * p₅ * p₆ * p₇ :=
      hm (by positivity) hc (hm (by positivity) hc (hm (by positivity) hc
        (hm (by positivity) hc (hm (by positivity) hc (hm hc hc h1 h2) h3) h4) h5) h6) h7

/-- **Existential Exponential-Complexity `𝔽₂ⁿ` 7-Point Recovery Corollary** (existential
combinatorial corollary of Layer A `robust_quadratic_bogolyubov_f2_exp`, weakening TR26-360
Theorem 4.2 / Theorem 4.9 to `p = 2` with exponential complexity
`quadBogolyubovExpComplexity α = 2 ^ (Ω(α ^ (-4480)))`; algorithmic sampling and `poly(1 / α)`
complexity remain open in `#18399`). For every dense `A ⊆ 𝔽₂ⁿ` (`|A| / 2^n ≥ α > 0`), there exists
a nonempty quadratic variety `W` of complexity `≤ quadBogolyubovExpComplexity α` and size
`≥ 2 ^ (n - D(α) - 1)` where every `w ∈ W` has local punctured-cube density `≥ α⁷ / 256` on
`W.dir³` and admits a 7-point cube in `A⁷` simultaneously recovering
`Q.eval w = ∑_{ω ≠ 0} Q.eval (w + ω · x)` for every `Q : QuadMap (ZMod 2) n`. -/
theorem exists_quad_bogolyubov_seven_point_f2_exp {n : ℕ} (A : Finset (Fin n → ZMod 2))
    {α : ℝ} (hα0 : 0 < α) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.complexity ≤ quadBogolyubovExpComplexity α ∧
      (2 : ℝ) ^ ((n : ℝ) - (quadBogolyubovExpComplexity α : ℝ) - 1) ≤ (W.carrier.card : ℝ) ∧
      ∀ w ∈ W.carrier,
        let _ : Fintype W.dir := Fintype.ofFinite W.dir
        α ^ 7 / 256 ≤ (cubeDualDiagOn W.dir (indicatorC A) w).re ∧
        ∃ x₁ x₂ x₃ : Fin n → ZMod 2,
          w + x₁ ∈ A ∧ w + x₂ ∈ A ∧ w + x₃ ∈ A ∧
          w + x₁ + x₂ ∈ A ∧ w + x₁ + x₃ ∈ A ∧ w + x₂ + x₃ ∈ A ∧
          w + x₁ + x₂ + x₃ ∈ A ∧
          ∀ Q : QuadMap (ZMod 2) n,
            Q.eval w =
              Q.eval (w + x₁) + Q.eval (w + x₂) + Q.eval (w + x₃) +
              Q.eval (w + x₁ + x₂) + Q.eval (w + x₁ + x₃) + Q.eval (w + x₂ + x₃) +
              Q.eval (w + x₁ + x₂ + x₃) := by
  classical
  obtain ⟨W, hW_ne, _, hW_comp, hW_card, hW_rob⟩ :=
    robust_quadratic_bogolyubov_f2_exp A hα0 hdens
  refine ⟨W, hW_ne, hW_comp, hW_card, fun w hw => ?_⟩
  let _ : Fintype W.dir := Fintype.ofFinite W.dir
  have hre : α ^ 7 / 256 ≤ (cubeDualDiagOn W.dir (indicatorC A) w).re := by
    convert (hW_rob w hw).1
  refine ⟨hre, ?_⟩
  have hpos : (0 : ℝ) < (cubeDualDiagOn W.dir (indicatorC A) w).re :=
    lt_of_lt_of_le (by positivity) hre
  have hne : (∑ x : Fin 3 → W.dir,
      indicatorC A (w + (x 0).val) * indicatorC A (w + (x 1).val) *
      indicatorC A (w + (x 2).val) * indicatorC A (w + (x 0).val + (x 1).val) *
      indicatorC A (w + (x 0).val + (x 2).val) * indicatorC A (w + (x 1).val + (x 2).val) *
      indicatorC A (w + (x 0).val + (x 1).val + (x 2).val)) ≠ 0 := by
    intro h0
    have hcz : cubeDualDiagOn W.dir (indicatorC A) w = 0 := by
      unfold cubeDualDiagOn cubeDualOn
      rw [Fintype.expect_eq_sum_div_card, h0, zero_div]
    rw [hcz, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, _, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmem : ∀ z : Fin n → ZMod 2, indicatorC A z ≠ 0 → z ∈ A := fun z hz => by
    by_contra hnot; exact hz (by simp [indicatorC, hnot])
  simp only [mul_ne_zero_iff] at hxne
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h12⟩, h13⟩, h23⟩, h123⟩ := hxne
  exact ⟨(x 0).val, (x 1).val, (x 2).val, hmem _ h0, hmem _ h1, hmem _ h2,
    hmem _ h12, hmem _ h13, hmem _ h23, hmem _ h123,
    fun Q => Q.seven_point_recovery w (x 0).val (x 1).val (x 2).val⟩

/-- **Conditional §4 Polynomial-Codimension Existential 7-Point Recovery Corollary** (conditional
combinatorial corollary of Layer A `robust_quadratic_bogolyubov_of_relative_u3_inverse`;
algorithmic sampling and the unconditional proof of `RelativeU3InverseHypothesis` remain tracked in
`#18399`). Assuming `RelativeU3InverseHypothesis C₀ k₀`, yields a nonempty quadratic variety `W` of
polynomial codimension `W.quadCount ≤ T`, `W.linCodim ≤ C * T * (T + K)` where every `w ∈ W` has
punctured-cube density `≥ (α⁷ / 4) · 2 ^ (-3 d₁ - 6 d₂)` in `(A ∩ W)⁷` and admits a 7-point cube
in `(A ∩ W)⁷` recovering `Q.eval w` for every `Q : QuadMap (ZMod 2) n`. -/
theorem exists_quad_bogolyubov_seven_point_of_relative_u3_inverse {C₀ k₀ n : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀) (A : Finset (Fin n → ZMod 2))
    {α : ℝ} (hα0 : 0 < α) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    let ε := α ^ 7 / 112
    let C := max C₀ 40
    let K := Nat.clog 2 (Nat.ceil (1 / ε) + 1)
    let T := Nat.floor (4 / ε ^ k₀) + 1
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.RankAtLeast (C * (W.quadCount + K)) ∧
      W.quadCount ≤ T ∧
      W.linCodim ≤ C * T * (T + K) ∧
      ∀ w ∈ W.carrier,
        (α ^ 7 / 4) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) ≤
          (puncturedCubeExpectDiag
            (fun x => indicatorC A (x + w) * indicatorC (W.translate w).carrier x)).re ∧
        ∃ x₁ x₂ x₃ : Fin n → ZMod 2,
          w + x₁ ∈ A ∩ W.carrier ∧ w + x₂ ∈ A ∩ W.carrier ∧ w + x₃ ∈ A ∩ W.carrier ∧
          w + x₁ + x₂ ∈ A ∩ W.carrier ∧ w + x₁ + x₃ ∈ A ∩ W.carrier ∧
          w + x₂ + x₃ ∈ A ∩ W.carrier ∧ w + x₁ + x₂ + x₃ ∈ A ∩ W.carrier ∧
          ∀ Q : QuadMap (ZMod 2) n,
            Q.eval w =
              Q.eval (w + x₁) + Q.eval (w + x₂) + Q.eval (w + x₃) +
              Q.eval (w + x₁ + x₂) + Q.eval (w + x₁ + x₃) + Q.eval (w + x₂ + x₃) +
              Q.eval (w + x₁ + x₂ + x₃) := by
  classical
  intro ε C K T
  obtain ⟨W, hW_ne, hW_r, hW_q, hW_l, hW_rob⟩ :=
    robust_quadratic_bogolyubov_of_relative_u3_inverse hInv A hα0 hdens
  refine ⟨W, hW_ne, hW_r, hW_q, hW_l, fun w hw => ⟨hW_rob w hw, ?_⟩⟩
  have hpos : (0 : ℝ) < (puncturedCubeExpectDiag
      (fun x => indicatorC A (x + w) * indicatorC (W.translate w).carrier x)).re :=
    lt_of_lt_of_le (by positivity) (hW_rob w hw)
  let g : (Fin n → ZMod 2) → ℂ :=
    fun x => indicatorC A (x + w) * indicatorC (W.translate w).carrier x
  have hne : (∑ x : Fin 3 → (Fin n → ZMod 2),
      g (x 0) * g (x 1) * g (x 2) * g (x 0 + x 1) * g (x 0 + x 2) *
      g (x 1 + x 2) * g (x 0 + x 1 + x 2)) ≠ 0 := by
    intro h0
    have hcz : puncturedCubeExpectDiag g = 0 := by
      unfold puncturedCubeExpectDiag puncturedCubeExpect
      rw [Fintype.expect_eq_sum_div_card, h0, zero_div]
    rw [hcz, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, _, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmem : ∀ y : Fin n → ZMod 2, g y ≠ 0 → w + y ∈ A ∩ W.carrier := fun y hy => by
    dsimp only [g] at hy
    rw [mul_ne_zero_iff] at hy
    have hA : w + y ∈ A := by
      by_contra hnot; exact hy.1 (by simp [indicatorC, add_comm y w, hnot])
    have hW : w + y ∈ W.carrier := by
      by_contra hnot
      have hnt : y ∉ (W.translate w).carrier := by
        rw [QuadraticVariety.mem_carrier_translate, add_comm]; exact hnot
      exact hy.2 (by simp [indicatorC, hnt])
    exact mem_inter.mpr ⟨hA, hW⟩
  simp only [mul_ne_zero_iff] at hxne
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h12⟩, h13⟩, h23⟩, h123⟩ := hxne
  have e12 : w + (x 0 + x 1) = w + x 0 + x 1 := by abel
  have e13 : w + (x 0 + x 2) = w + x 0 + x 2 := by abel
  have e23 : w + (x 1 + x 2) = w + x 1 + x 2 := by abel
  have e123 : w + (x 0 + x 1 + x 2) = w + x 0 + x 1 + x 2 := by abel
  exact ⟨x 0, x 1, x 2, hmem _ h0, hmem _ h1, hmem _ h2, e12 ▸ hmem _ h12, e13 ▸ hmem _ h13,
    e23 ▸ hmem _ h23, e123 ▸ hmem _ h123,
    fun Q => Q.seven_point_recovery w (x 0) (x 1) (x 2)⟩

/-- **Unconditional Exponential-Complexity `𝔽₂ⁿ` Verified Sparse-Shift 7-Point Recovery** (algebraic
and combinatorial reduction core for TR26-360 §7.2; does not formalize the end-to-end quantum
algorithm or runtime bound of Theorem 7.1, which remains open in `#18399`, and inherits exponential
variety complexity `quadBogolyubovExpComplexity (α / 2)` from Layer A). Genuinely wires
`verified_goodSet_density_and_quality`, `exists_quad_bogolyubov_seven_point_f2_exp`,
`exists_sparse_shift_in_quadraticVariety`, and `QuadMap.shiftRecover_eq`: for every worst-case
input `x ∈ 𝔽₂ⁿ`, produces a sparse shift `s` (`x + s ∈ W.carrier`, `|supp(s)| ≤ 320 * W.complexity`)
with quantitative punctured-cube density `≥ (α / 2)⁷ / 256` in `A = verifiedGoodSet a r` and a
7-point cube `a₁, …, a₇ ∈ A` with product quality `≥ (α / 8)⁷` recovering `Q.eval x` via
`Q.shiftRecover`. -/
theorem exists_verified_sparse_shift_recovery_f2_exp {n : ℕ}
    (p a r : (Fin n → ZMod 2) → ℝ) {α : ℝ} (hα0 : 0 < α)
    (ha_lo : ∀ z, p z ≤ a z) (ha_hi : ∀ z, a z ≤ p z + α / 8)
    (ha_le1 : ∀ z, a z ≤ 1) (hp_avg : α ≤ 𝔼 z : Fin n → ZMod 2, p z)
    (hr_lo : ∀ z, α / 4 ≤ r z) (hr_hi : ∀ z, r z ≤ α / 2) :
    let A := verifiedGoodSet a r
    α / 2 ≤ (A.card : ℝ) / (2 : ℝ) ^ n ∧
    (∀ z ∈ A, α / 8 ≤ p z) ∧
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.complexity ≤ quadBogolyubovExpComplexity (α / 2) ∧
      let _ : Fintype W.dir := Fintype.ofFinite W.dir
      ∀ x : Fin n → ZMod 2,
        ∃ s : Fin n → ZMod 2,
          x + s ∈ W.carrier ∧
          (coordSupp s).card ≤ 320 * W.complexity ∧
          (α / 2) ^ 7 / 256 ≤ (cubeDualDiagOn W.dir (indicatorC A) (x + s)).re ∧
          ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Fin n → ZMod 2,
            a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₄ ∈ A ∧ a₅ ∈ A ∧ a₆ ∈ A ∧ a₇ ∈ A ∧
            (α / 8) ^ 7 ≤ p a₁ * p a₂ * p a₃ * p a₄ * p a₅ * p a₆ * p a₇ ∧
            ∀ Q : QuadMap (ZMod 2) n,
              Q.shiftRecover x
                (Q.eval a₁ + Q.eval a₂ + Q.eval a₃ + Q.eval a₄ +
                  Q.eval a₅ + Q.eval a₆ + Q.eval a₇) s = Q.eval x := by
  intro A
  obtain ⟨hdens, hqual⟩ :=
    verified_goodSet_density_and_quality p a r ha_lo ha_hi ha_le1 hp_avg hr_lo hr_hi
  obtain ⟨W, hW_ne, hW_comp, _, hW_samp⟩ :=
    exists_quad_bogolyubov_seven_point_f2_exp A (by positivity) hdens
  refine ⟨hdens, hqual, W, hW_ne, hW_comp, fun x => ?_⟩
  obtain ⟨s, hxs, hsupp⟩ := exists_sparse_shift_in_quadraticVariety W hW_ne x
  obtain ⟨hcube, x₁, x₂, x₃, h1, h2, h3, h12, h13, h23, h123, hrec⟩ := hW_samp (x + s) hxs
  refine ⟨s, hxs, hsupp, hcube, x + s + x₁, x + s + x₂, x + s + x₃,
    x + s + x₁ + x₂, x + s + x₁ + x₃, x + s + x₂ + x₃, x + s + x₁ + x₂ + x₃,
    h1, h2, h3, h12, h13, h23, h123,
    pow_seven_le_mul_seven (by positivity) (hqual _ h1) (hqual _ h2) (hqual _ h3)
      (hqual _ h12) (hqual _ h13) (hqual _ h23) (hqual _ h123),
    fun Q => by rw [← hrec Q, QuadMap.shiftRecover_eq]⟩

/-- **Conditional §4/§7 Polynomial-Codimension `𝔽₂ⁿ` Verified Sparse-Shift 7-Point Recovery**
(conditional algebraic/combinatorial reduction core for TR26-360 §7.2 assuming
`RelativeU3InverseHypothesis C₀ k₀`; full end-to-end quantum circuit/runtime bounds for Theorem 7.1
and the unconditional proof of `RelativeU3InverseHypothesis` remain open in `#18399`). Delivers a
nonempty quadratic variety `W` with polynomial codimension `W.quadCount ≤ T`,
`W.linCodim ≤ C * T * (T + K)` such that every worst-case input `x ∈ 𝔽₂ⁿ` has a sparse shift `s`
(`x + s ∈ W.carrier`, `|supp(s)| ≤ 320 * W.complexity`), quantitative punctured-cube density
`≥ ((α / 2)⁷ / 4) · 2 ^ (-3 d₁ - 6 d₂)` in `(A ∩ W)⁷`, and 7-point shift recovery of `Q.eval x`. -/
theorem exists_verified_sparse_shift_recovery_of_relative_u3_inverse {C₀ k₀ n : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀)
    (p a r : (Fin n → ZMod 2) → ℝ) {α : ℝ} (hα0 : 0 < α)
    (ha_lo : ∀ z, p z ≤ a z) (ha_hi : ∀ z, a z ≤ p z + α / 8)
    (ha_le1 : ∀ z, a z ≤ 1) (hp_avg : α ≤ 𝔼 z : Fin n → ZMod 2, p z)
    (hr_lo : ∀ z, α / 4 ≤ r z) (hr_hi : ∀ z, r z ≤ α / 2) :
    let A := verifiedGoodSet a r
    let ε := (α / 2) ^ 7 / 112
    let C := max C₀ 40
    let K := Nat.clog 2 (Nat.ceil (1 / ε) + 1)
    let T := Nat.floor (4 / ε ^ k₀) + 1
    α / 2 ≤ (A.card : ℝ) / (2 : ℝ) ^ n ∧
    (∀ z ∈ A, α / 8 ≤ p z) ∧
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.RankAtLeast (C * (W.quadCount + K)) ∧
      W.quadCount ≤ T ∧
      W.linCodim ≤ C * T * (T + K) ∧
      ∀ x : Fin n → ZMod 2,
        ∃ s : Fin n → ZMod 2,
          x + s ∈ W.carrier ∧
          (coordSupp s).card ≤ 320 * W.complexity ∧
          ((α / 2) ^ 7 / 4) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) ≤
            (puncturedCubeExpectDiag
              (fun y => indicatorC A (y + (x + s)) *
                indicatorC (W.translate (x + s)).carrier y)).re ∧
          ∃ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : Fin n → ZMod 2,
            a₁ ∈ A ∩ W.carrier ∧ a₂ ∈ A ∩ W.carrier ∧ a₃ ∈ A ∩ W.carrier ∧
            a₄ ∈ A ∩ W.carrier ∧ a₅ ∈ A ∩ W.carrier ∧ a₆ ∈ A ∩ W.carrier ∧
            a₇ ∈ A ∩ W.carrier ∧
            (α / 8) ^ 7 ≤ p a₁ * p a₂ * p a₃ * p a₄ * p a₅ * p a₆ * p a₇ ∧
            ∀ Q : QuadMap (ZMod 2) n,
              Q.shiftRecover x
                (Q.eval a₁ + Q.eval a₂ + Q.eval a₃ + Q.eval a₄ +
                  Q.eval a₅ + Q.eval a₆ + Q.eval a₇) s = Q.eval x := by
  intro A ε C K T
  obtain ⟨hdens, hqual⟩ :=
    verified_goodSet_density_and_quality p a r ha_lo ha_hi ha_le1 hp_avg hr_lo hr_hi
  obtain ⟨W, hW_ne, hW_r, hW_q, hW_l, hW_samp⟩ :=
    exists_quad_bogolyubov_seven_point_of_relative_u3_inverse hInv A (by positivity) hdens
  refine ⟨hdens, hqual, W, hW_ne, hW_r, hW_q, hW_l, fun x => ?_⟩
  obtain ⟨s, hxs, hsupp⟩ := exists_sparse_shift_in_quadraticVariety W hW_ne x
  obtain ⟨hcube, x₁, x₂, x₃, h1, h2, h3, h12, h13, h23, h123, hrec⟩ := hW_samp (x + s) hxs
  refine ⟨s, hxs, hsupp, hcube, x + s + x₁, x + s + x₂, x + s + x₃,
    x + s + x₁ + x₂, x + s + x₁ + x₃, x + s + x₂ + x₃, x + s + x₁ + x₂ + x₃,
    h1, h2, h3, h12, h13, h23, h123,
    pow_seven_le_mul_seven (by positivity) (hqual _ (mem_inter.mp h1).1)
      (hqual _ (mem_inter.mp h2).1) (hqual _ (mem_inter.mp h3).1)
      (hqual _ (mem_inter.mp h12).1) (hqual _ (mem_inter.mp h13).1)
      (hqual _ (mem_inter.mp h23).1) (hqual _ (mem_inter.mp h123).1),
    fun Q => by rw [← hrec Q, QuadMap.shiftRecover_eq]⟩

/-! ### Part 2: Classical Non-Uniform WC-to-AC Component Steps for Degree-`d` Maps (App. A.1) -/

/-- **Finite expectation-averaging step of TR26-360 Lemma A.3 (`lem:fromTVtoNU`)**: this lemma
falls short of TR26-360 Lemma A.3 (it formalizes only the finite expectation-averaging step over
arbitrary functions, without a computational model, Trevisan-Vadhan advice string `a(r)`,
advice-length/randomness-length bounds, or runtime/size preservation for `x ↦ B x r₀`, which
remain open in `#18399`). Over finite types `X` and nonempty `R`, there exists a fixed coin string
`r₀ : R` achieving at least the double-expectation agreement with `f : X → Y`. -/
theorem exists_randomness_avg_success_ge {X R Y : Type*} [Fintype X] [Fintype R] [Nonempty R]
    [DecidableEq Y] (f : X → Y) (B : X → R → Y) :
    ∃ r₀ : R,
      (𝔼 r : R, 𝔼 x : X, if B x r = f x then (1 : ℝ) else 0) ≤
        𝔼 x : X, if B x r₀ = f x then (1 : ℝ) else 0 := by
  let g : R → ℝ := fun r => 𝔼 x : X, if B x r = f x then (1 : ℝ) else 0
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (univ : Finset R) g Finset.univ_nonempty
  exact ⟨r₀, (Finset.expect_le_expect fun r _ => hr₀ r (mem_univ r)).trans_eq
    (Finset.expect_const Finset.univ_nonempty (g r₀))⟩

private example :
    let f : Bool → Bool := id
    let B : Bool → Bool → Bool := fun x r => if r then x else !x
    (𝔼 r : Bool, 𝔼 x : Bool, if B x r = f x then (1 : ℝ) else 0) = 1 / 2 ∧
    ∃ r₀ : Bool, r₀ = true ∧
      (𝔼 r : Bool, 𝔼 x : Bool, if B x r = f x then (1 : ℝ) else 0) <
        𝔼 x : Bool, if B x r₀ = f x then (1 : ℝ) else 0 := by
  intro f B
  have havg : (𝔼 r : Bool, 𝔼 x : Bool, if B x r = f x then (1 : ℝ) else 0) = 1 / 2 := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, B, f, id_eq]
    norm_num
  have htrue : (𝔼 x : Bool, if B x true = f x then (1 : ℝ) else 0) = 1 := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, B, f, id_eq]
    norm_num
  have hfalse : (𝔼 x : Bool, if B x false = f x then (1 : ℝ) else 0) = 0 := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool, B, f, id_eq]
    norm_num
  obtain ⟨r₀, hr₀⟩ := exists_randomness_avg_success_ge f B
  have hr₀_eq : r₀ = true := by
    cases r₀
    · rw [havg, hfalse] at hr₀; norm_num at hr₀
    · rfl
  exact ⟨havg, r₀, hr₀_eq, by rw [hr₀_eq, havg, htrue]; norm_num⟩

/-- **Scalar-powered Freivalds vector-equality error-bound step of TR26-360 Lemma A.4
(`lem:verification`)**: this lemma falls short of TR26-360 Lemma A.4 (it proves only the
scalar-powered `acceptOne ^ k` error bound for bare vectors `v, y : Fin n → F`, omitting the
polynomial map `P : Fin n → MvPolynomial (Fin n) F`, folded polynomial `∑ i, r i • P i`,
`k`-repetition sample space, and advice/evaluation-time bounds, which remain open in `#18399`).
Repeating the random linear-combination check `k = ⌈log_{|F|}(1 / ε)⌉` times accepts every valid
`y = v` with probability `1` and bounds `acceptOne ^ k ≤ ε` whenever `y ≠ v`, proved via
`Cslib.Probability.card_filter_mulVec_eq_mul_card_le`. -/
theorem freivalds_vec_eq_error_le {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (v y : Fin n → F) {ε : ℝ} (hε : 0 < ε) :
    let k := Nat.clog (Fintype.card F) (Nat.ceil (1 / ε))
    let acceptOne : ℝ :=
      ((univ.filter fun r : Fin n → F => dotProduct r v = dotProduct r y).card : ℝ) /
        (Fintype.card F : ℝ) ^ n
    (y = v → acceptOne ^ k = 1) ∧
    (y ≠ v → acceptOne ^ k ≤ ε) := by
  intro k acceptOne
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hF0 : (0 : ℝ) < Fintype.card F := by positivity
  refine ⟨fun heq => ?_, fun hne => ?_⟩
  · subst heq
    have h1 : acceptOne = 1 := by
      dsimp only [acceptOne]
      simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow]
      exact div_self (by positivity)
    rw [h1, one_pow]
  · let M : Matrix Unit (Fin n) F := Matrix.of fun _ j => v j
    let N : Matrix Unit (Fin n) F := Matrix.of fun _ j => y j
    have hMN : M ≠ N := fun h => hne (funext fun j => (congrFun (congrFun h ()) j).symm)
    have hcnt := Cslib.Probability.card_filter_mulVec_eq_mul_card_le (e := id)
      (fun d hd => mul_right_injective₀ hd) hMN
    have hflt : (univ.filter fun r : Fin n → F => dotProduct r v = dotProduct r y) =
        univ.filter fun r : Fin n → F => M.mulVec (id ∘ r) = N.mulVec (id ∘ r) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, funext_iff, Unique.forall_iff, Matrix.mulVec,
        Matrix.of_apply, Function.id_comp, M, N, dotProduct_comm r]
    rw [← hflt, Fintype.card_fin] at hcnt
    have hle1 : acceptOne ≤ 1 / (Fintype.card F : ℝ) := by
      dsimp only [acceptOne]
      rw [div_le_div_iff₀ (by positivity) hF0, one_mul]
      exact_mod_cast hcnt
    have hclog : Nat.ceil (1 / ε) ≤ Fintype.card F ^ k := Nat.le_pow_clog hF2 _
    have hpow : (1 / (Fintype.card F : ℝ)) ^ k ≤ ε := by
      rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hε]
      simpa [one_div] using (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hclog)
    exact (pow_le_pow_left₀ (by dsimp only [acceptOne]; positivity) hle1 k).trans hpow

private example :
    let v : Fin 2 → ZMod 2 := ![1, 0]
    let y : Fin 2 → ZMod 2 := ![0, 0]
    let k := Nat.clog (Fintype.card (ZMod 2)) (Nat.ceil (1 / (1 / 4 : ℝ)))
    let accept (u : Fin 2 → ZMod 2) : ℝ :=
      ((univ.filter fun r : Fin 2 → ZMod 2 => dotProduct r v = dotProduct r u).card : ℝ) /
        (Fintype.card (ZMod 2) : ℝ) ^ 2
    k = 2 ∧ accept v ^ k = 1 ∧ accept y ^ k ≤ 1 / 4 ∧ accept y ^ k < 1 := by
  intro v y k accept
  have hk : k = 2 := by
    have hceil : Nat.ceil (1 / (1 / 4 : ℝ)) = 4 := by norm_num
    simp only [k, ZMod.card, hceil]
    decide
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  have h1 := (freivalds_vec_eq_error_le v v hε).1 rfl
  have hne : y ≠ v := fun h => by
    have h0 := congrFun h 0
    simp only [y, v, Matrix.cons_val_zero] at h0
    exact zero_ne_one h0
  have h2 := (freivalds_vec_eq_error_le v y hε).2 hne
  exact ⟨hk, h1, h2, lt_of_le_of_lt h2 (by norm_num)⟩

/-- **Scalar exponential-tail arithmetic step of TR26-360 Lemma A.5 (`lem:TV`)**: this lemma falls
short of TR26-360 Lemma A.5 (it proves only the real-number exponential-tail inequality, with no
randomized solver, verifier, Trevisan-Vadhan advice, probability space, or union bound, which
remain open in `#18399`). For `α ≤ 1`, `β > 0`, and `t ≥ 1` with `Real.log (2 / β) ≤ t * α`,
`(1 - α) ^ t + t * (β / (2 * t)) ≤ β`. -/
theorem tv_advice_amplification_tail_le {α β : ℝ} {t : ℕ} (hα1 : α ≤ 1)
    (hβ0 : 0 < β) (ht1 : 1 ≤ t) (ht : Real.log (2 / β) ≤ (t : ℝ) * α) :
    (1 - α) ^ t + (t : ℝ) * (β / (2 * (t : ℝ))) ≤ β := by
  have ht0 : (0 : ℝ) < t := by positivity
  have h1 : (1 - α) ^ t ≤ Real.exp (-((t : ℝ) * α)) :=
    Real.one_sub_pow_le_exp hα1 le_rfl
  have h2 : Real.exp (-((t : ℝ) * α)) ≤ β / 2 := by
    have h2β : (0 : ℝ) < 2 / β := by positivity
    rw [show β / 2 = (2 / β)⁻¹ by field_simp, ← Real.exp_log h2β, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : (t : ℝ) * (β / (2 * (t : ℝ))) = β / 2 := by field_simp
  linarith

private example :
    (1 - (1 / 2 : ℝ)) ^ (5 : ℕ) + (5 : ℝ) * ((1 / 4 : ℝ) / (2 * (5 : ℝ))) ≤ 1 / 4 := by
  have hexp : (2 / (1 / 4 : ℝ)) ≤ Real.exp ((5 : ℝ) * (1 / 2)) := by
    have hstep : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have hpow : (5 / 4 : ℝ) ^ 10 ≤ (Real.exp (1 / 4)) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hstep 10
    rw [← Real.exp_natCast_mul] at hpow
    have hnum : (2 / (1 / 4 : ℝ)) ≤ (5 / 4 : ℝ) ^ 10 := by norm_num
    have harg : ((10 : ℕ) : ℝ) * (1 / 4 : ℝ) = (5 : ℝ) * (1 / 2) := by norm_num
    rw [harg] at hpow
    exact hnum.trans hpow
  have hlog : Real.log (2 / (1 / 4 : ℝ)) ≤ (5 : ℝ) * (1 / 2) := by
    calc Real.log (2 / (1 / 4 : ℝ))
        ≤ Real.log (Real.exp ((5 : ℝ) * (1 / 2))) := Real.log_le_log (by norm_num) hexp
      _ = (5 : ℝ) * (1 / 2) := Real.log_exp _
  exact tv_advice_amplification_tail_le (α := 1 / 2) (β := 1 / 4) (t := 5)
    (by norm_num) (by norm_num) (by omega) hlog

/-- Splitting a sum over subsets `S : Finset (Fin (d + 2))` according to membership of
`Fin.last (d + 1)` via `Fin.castSuccEmb`. -/
private theorem sum_finset_fin_succ_split {d : ℕ} {R : Type*} [AddCommMonoid R]
    (f : Finset (Fin (d + 2)) → R) :
    (∑ S : Finset (Fin (d + 2)), f S) =
      (∑ T : Finset (Fin (d + 1)), f (T.map Fin.castSuccEmb)) +
      ∑ T : Finset (Fin (d + 1)), f (insert (Fin.last (d + 1)) (T.map Fin.castSuccEmb)) := by
  classical
  let last : Fin (d + 2) := Fin.last (d + 1)
  let e : Finset (Fin (d + 1)) × Bool ≃ Finset (Fin (d + 2)) :=
    { toFun := fun p =>
        if p.2 then insert last (p.1.map Fin.castSuccEmb) else p.1.map Fin.castSuccEmb
      invFun := fun S => (S.preimage Fin.castSuccEmb (fun _ _ _ _ h => Fin.castSuccEmb.injective h),
        decide (last ∈ S))
      left_inv := fun ⟨T, b⟩ => Prod.ext
        (by ext i; cases b <;> simp [last, Fin.castSucc_ne_last])
        (by cases b <;> simp [last, Fin.castSucc_ne_last])
      right_inv := fun S => by
        ext j; by_cases hmem : last ∈ S
        · simp only [hmem, decide_true, ↓reduceIte, mem_insert, mem_map]
          exact ⟨fun h => h.elim (· ▸ hmem) (fun ⟨a, ha, e⟩ => e ▸ Finset.mem_preimage.mp ha),
            fun hj => by
              by_cases hjl : j = last
              · exact Or.inl hjl
              · exact Or.inr ⟨j.castPred hjl, Finset.mem_preimage.mpr (by
                  simpa [Fin.castSucc_castPred] using hj), Fin.castSucc_castPred j hjl⟩⟩
        · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte, mem_map]
          exact ⟨fun ⟨a, ha, e⟩ => e ▸ Finset.mem_preimage.mp ha, fun hj => by
            have hne : j ≠ last := fun h => hmem (h ▸ hj)
            exact ⟨j.castPred hne, Finset.mem_preimage.mpr (by
              simpa [Fin.castSucc_castPred] using hj), Fin.castSucc_castPred j hne⟩⟩ }
  rw [← Fintype.sum_equiv e (fun p => f (e p)) f (fun _ => rfl), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true,
    Finset.sum_add_distrib, add_comm]
  rfl

/-- **Equation `eq:incl-excl` of TR26-360 (Appendix A.1)**: for any commutative ring `R`, any
polynomial `p : MvPolynomial (Fin n) R` of total degree at most `d`, and any `x, r_0, …, r_d ∈ R^n`,
`∑_{S ⊆ Fin (d + 1)} (-1)^|S| · p(x + ∑_{i ∈ S} r_i) = 0`. -/
theorem poly_degree_inclusion_exclusion {n : ℕ} {R : Type*} [CommRing R] :
    ∀ (d : ℕ) (p : MvPolynomial (Fin n) R), p.totalDegree ≤ d →
      ∀ (x : Fin n → R) (r : Fin (d + 1) → (Fin n → R)),
        ∑ S : Finset (Fin (d + 1)),
          (-1 : R) ^ S.card * MvPolynomial.eval (x + ∑ i ∈ S, r i) p = 0
  | 0, p, hp, x, r => by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp),
      show (univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})]
    simp
  | d + 1, p, hp, x, r => by
    let last : Fin (d + 2) := Fin.last (d + 1)
    let r' : Fin (d + 1) → (Fin n → R) := fun i => r i.castSucc
    have hsplit : (∑ S : Finset (Fin (d + 2)),
          (-1 : R) ^ S.card * MvPolynomial.eval (x + ∑ i ∈ S, r i) p) =
        - ∑ T : Finset (Fin (d + 1)), (-1 : R) ^ T.card *
            MvPolynomial.eval (x + ∑ i ∈ T, r' i) (MvPolynomial.shift (r last) p - p) := by
      rw [sum_finset_fin_succ_split, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hnot : last ∉ T.map Fin.castSuccEmb := by simp [last, Fin.castSucc_ne_last]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map, Finset.sum_insert hnot,
        Finset.sum_map, pow_succ, map_sub, MvPolynomial.eval_shift,
        show (fun k => (x + ∑ i ∈ T, r' i) k + r last k) = x + (r last + ∑ i ∈ T, r i.castSucc) by
          ext k; simp only [Pi.add_apply, Finset.sum_apply, r']; abel]
      simp only [Fin.coe_castSuccEmb, r']; ring
    rw [hsplit, poly_degree_inclusion_exclusion d (MvPolynomial.shift (r last) p - p)
      ((MvPolynomial.totalDegree_shift_sub_le (r last) p).trans (by omega)) x r', neg_zero]

/-- Uniformity of a nonempty random subset sum `x + ∑_{i ∈ S} r_i` over `r : Fin m → Fin n → F`:
for any nonempty `S : Finset (Fin m)` and any `f : (Fin n → F) → ℝ`,
`𝔼_r f (x + ∑_{i ∈ S} r_i) = 𝔼_y f y`. -/
private theorem expect_add_sum_subset_eq {n m : ℕ} {F : Type*} [AddCommGroup F] [Fintype F]
    {S : Finset (Fin m)} (hS : S.Nonempty) (x : Fin n → F) (f : (Fin n → F) → ℝ) :
    (𝔼 r : Fin m → (Fin n → F), f (x + ∑ i ∈ S, r i)) = 𝔼 y : Fin n → F, f y := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  rw [← Fintype.expect_expect_update (fun r : Fin m → (Fin n → F) => f (x + ∑ i ∈ S, r i)) i₀]
  have hinner : ∀ r : Fin m → Fin n → F,
      (𝔼 v : Fin n → F, f (x + ∑ i ∈ S, Function.update r i₀ v i)) = 𝔼 y : Fin n → F, f y :=
    fun r => by
      have hrew : ∀ v : Fin n → F,
          x + ∑ i ∈ S, Function.update r i₀ v i = (x + ∑ i ∈ S.erase i₀, r i) + v := fun v => by
        rw [← Finset.add_sum_erase S _ hi₀, Function.update_self,
          Finset.sum_congr rfl fun i hi => Function.update_of_ne (mem_erase.mp hi).1 v r]
        abel
      simpa only [hrew] using Fintype.expect_add_left f (x + ∑ i ∈ S.erase i₀, r i)
  simp only [hinner, Fintype.expect_const]

/-- **Randomized inclusion-exclusion self-correction step of TR26-360 Theorem A.1**:
given a degree-`≤ d` polynomial map `P : Fin n → MvPolynomial (Fin n) F` over a finite commutative
ring `F` and a low-error deterministic solver `C : (Fin n → F) → (Fin n → F)` with average-case
error at most `δ / 2 ^ (d + 1)`, the randomized self-corrector
`x ↦ - ∑_{S ≠ ∅} (-1)^|S| · C(x + ∑_{i ∈ S} r_i)` computes `P(x)` with probability at least
`1 - δ` on every worst-case input `x ∈ F^n`. -/
theorem poly_inclusion_exclusion_self_correct {n d : ℕ} {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F]
    (P : Fin n → MvPolynomial (Fin n) F) (hdeg : ∀ j, (P j).totalDegree ≤ d)
    (C : (Fin n → F) → (Fin n → F)) {δ : ℝ}
    (hC : ((univ.filter fun y : Fin n → F => C y ≠ fun j => MvPolynomial.eval y (P j)).card : ℝ) /
        (Fintype.card F : ℝ) ^ n ≤ δ / (2 : ℝ) ^ (d + 1))
    (x : Fin n → F) :
    let selfCorrect (r : Fin (d + 1) → (Fin n → F)) : Fin n → F :=
      fun j => - ∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
        (-1 : F) ^ S.card * C (x + ∑ i ∈ S, r i) j
    1 - δ ≤
      𝔼 r : Fin (d + 1) → (Fin n → F),
        if selfCorrect r = (fun j => MvPolynomial.eval x (P j)) then (1 : ℝ) else 0 := by
  intro selfCorrect
  let evalP : (Fin n → F) → (Fin n → F) := fun y j => MvPolynomial.eval y (P j)
  let errInd : (Fin n → F) → ℝ := fun y => if C y ≠ evalP y then (1 : ℝ) else 0
  have hδ0 : 0 ≤ δ := by
    have hnn : 0 ≤ ((univ.filter fun y : Fin n → F => C y ≠ evalP y).card : ℝ) /
        (Fintype.card F : ℝ) ^ n := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
    exact (le_div_iff₀ h2).mp (hnn.trans hC) |> fun h => by linarith
  have hcorrect : ∀ r : Fin (d + 1) → (Fin n → F),
      (∀ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
        C (x + ∑ i ∈ S, r i) = evalP (x + ∑ i ∈ S, r i)) →
      selfCorrect r = evalP x := fun r hgood => funext fun j => by
    have hsplit := Finset.add_sum_erase (univ : Finset (Finset (Fin (d + 1))))
      (fun S => (-1 : F) ^ S.card * MvPolynomial.eval (x + ∑ i ∈ S, r i) (P j)) (mem_univ ∅)
    rw [poly_degree_inclusion_exclusion d (P j) (hdeg j) x r] at hsplit
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, add_zero] at hsplit
    dsimp only [selfCorrect, evalP]
    rw [Finset.sum_congr rfl fun S hS => by rw [hgood S hS]]
    exact neg_eq_iff_add_eq_zero.mpr (by
      rw [add_comm]
      exact hsplit)
  have hpt : ∀ r : Fin (d + 1) → (Fin n → F),
      1 - ∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅, errInd (x + ∑ i ∈ S, r i) ≤
        if selfCorrect r = evalP x then (1 : ℝ) else 0 := fun r => by
    have herr_nn : ∀ S, 0 ≤ errInd (x + ∑ i ∈ S, r i) := fun S => by
      dsimp only [errInd]
      split_ifs <;> norm_num
    by_cases heq : selfCorrect r = evalP x
    · rw [ite_eq_left heq]
      have hnn : 0 ≤ ∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
          errInd (x + ∑ i ∈ S, r i) := Finset.sum_nonneg fun S _ => herr_nn S
      linarith
    · rw [ite_eq_right heq]
      obtain ⟨S₀, hS₀, hneS₀⟩ : ∃ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
          C (x + ∑ i ∈ S, r i) ≠ evalP (x + ∑ i ∈ S, r i) := by
        by_contra hall
        push Not at hall
        exact heq (hcorrect r hall)
      have hle := Finset.single_le_sum (f := fun S => errInd (x + ∑ i ∈ S, r i))
        (fun S _ => herr_nn S) hS₀
      dsimp only [errInd] at hle
      rw [ite_eq_left hneS₀] at hle
      linarith
  have herr_sum : (∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
        𝔼 r : Fin (d + 1) → (Fin n → F), errInd (x + ∑ i ∈ S, r i)) ≤ δ := by
    calc _ ≤ ∑ _S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅, (δ / (2 : ℝ) ^ (d + 1)) :=
          Finset.sum_le_sum fun S hS => by
            rw [expect_add_sum_subset_eq (Finset.nonempty_of_ne_empty (mem_erase.mp hS).1) x errInd,
              Fintype.expect_eq_sum_div_card]
            dsimp only [errInd]
            rw [Finset.sum_boole, Fintype.card_fun, Fintype.card_fin]
            simpa [Nat.cast_pow] using hC
      _ ≤ (2 : ℝ) ^ (d + 1) * (δ / (2 : ℝ) ^ (d + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_erase_le.trans_eq (by simp :
            (univ : Finset (Finset (Fin (d + 1)))).card = 2 ^ (d + 1)))
      _ = δ := by field_simp
  calc 1 - δ ≤ 1 - ∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
          𝔼 r : Fin (d + 1) → (Fin n → F), errInd (x + ∑ i ∈ S, r i) := by linarith
    _ = 𝔼 r : Fin (d + 1) → (Fin n → F),
          (1 - ∑ S ∈ (univ : Finset (Finset (Fin (d + 1)))).erase ∅,
            errInd (x + ∑ i ∈ S, r i)) := by
        rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
          Finset.expect_sum_comm]
    _ ≤ 𝔼 r : Fin (d + 1) → (Fin n → F), if selfCorrect r = evalP x then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun r _ => hpt r

/-! ### Part 3: Single-Monomial Query-Tree Step for Uniform Classical RSRs (App. A.2, Thm. A.7) -/

/-- Index type `(i, S)` of single-monomial degree-`d` polynomial maps `p_{i,S} : F^n → F^n`
(`p_i(x) = ∏_{s ∈ S} x_s`, `p_j = 0` for `j ≠ i`, TR26-360 §A.2). -/
abbrev MonomialIdx (n d : ℕ) := Fin n × {S : Finset (Fin n) // S.card = d}

/-- Cardinality of `MonomialIdx n d` is `n * Nat.choose n d`. -/
private theorem card_monomialIdx (n d : ℕ) :
    Fintype.card (MonomialIdx n d) = n * Nat.choose n d := by
  rw [Fintype.card_prod, Fintype.card_fin]
  congr 1
  have h : Fintype.card {S : Finset (Fin n) // S.card = d} =
      (Finset.powersetCard d (univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩⟩
        invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Evaluation of the single-monomial polynomial map `p_{i,S} : F^n → F^n`. -/
@[expose] def singleMonomialEval {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (S : Finset (Fin n)) (x : Fin n → F) : Fin n → F :=
  fun j => if j = i then ∏ s ∈ S, x s else 0

/-- Coordinate formula for `singleMonomialEval`. -/
@[simp, scoped grind =]
theorem singleMonomialEval_apply {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (S : Finset (Fin n)) (x : Fin n → F) (j : Fin n) :
    singleMonomialEval i S x j = if j = i then ∏ s ∈ S, x s else 0 :=
  rfl

/-- At the all-ones vector `1^n`, `p_{i,S}(1^n) = e_i` (standard basis vector). -/
@[simp, scoped grind =]
theorem singleMonomialEval_ones {n : ℕ} {F : Type*} [CommRing F]
    (i : Fin n) (S : Finset (Fin n)) :
    singleMonomialEval i S (fun _ => 1) = Pi.single i (1 : F) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- **Validity of the constant-zero oracle `𝒪_0` for every `p_{i,S}` (TR26-360 §A.2)**:
for any finite field `F` and `d ≥ 1` with `|S| = d`,
`Pr_x[p_{i,S}(x) = 0] = 1 - (1 - 1 / |F|)^d` and `1 / |F| ≤ Pr_x[p_{i,S}(x) = 0]`. -/
theorem zero_oracle_valid_for_singleMonomial {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hd : 1 ≤ d) (i : Fin n) {S : Finset (Fin n)} (hS : S.card = d) :
    ((univ.filter fun x : Fin n → F => singleMonomialEval i S x = 0).card : ℝ) /
        (Fintype.card F : ℝ) ^ n = 1 - (1 - 1 / (Fintype.card F : ℝ)) ^ d ∧
    (1 : ℝ) / (Fintype.card F : ℝ) ≤
      ((univ.filter fun x : Fin n → F => singleMonomialEval i S x = 0).card : ℝ) /
        (Fintype.card F : ℝ) ^ n := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos (α := F)
  have hnz_eq : (univ.filter fun x : Fin n → F => singleMonomialEval i S x ≠ 0) =
      Fintype.piFinset fun j : Fin n => if j ∈ S then univ.erase (0 : F) else univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, ne_eq, funext_iff,
      Pi.zero_apply, singleMonomialEval_apply]
    constructor
    · intro hne j
      by_cases hj : j ∈ S
      · rw [ite_eq_left hj, mem_erase]
        refine ⟨fun hx0 => hne fun k => ?_, mem_univ _⟩
        by_cases hki : k = i
        · subst hki
          rw [ite_eq_left rfl]
          exact Finset.prod_eq_zero hj hx0
        · rw [ite_eq_right hki]
      · simp [hj]
    · intro hall h0
      have hi := h0 i
      rw [ite_eq_left rfl] at hi
      exact (Finset.prod_ne_zero_iff.mpr fun s hs => by simpa [hs] using hall s) hi
  have hnz_card : (univ.filter fun x : Fin n → F => singleMonomialEval i S x ≠ 0).card =
      (Fintype.card F - 1) ^ d * Fintype.card F ^ (n - d) := by
    rw [hnz_eq, Fintype.card_piFinset]
    simp_rw [apply_ite Finset.card, Finset.card_erase_of_mem (mem_univ (0 : F)), Finset.card_univ]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
      Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff, ← Finset.compl_eq_univ_sdiff,
      Finset.card_compl, Fintype.card_fin, hS]
  have hpart : (univ.filter fun x : Fin n → F => singleMonomialEval i S x = 0).card +
      (univ.filter fun x : Fin n → F => singleMonomialEval i S x ≠ 0).card =
      Fintype.card F ^ n := by
    simpa [Fintype.card_fun, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → F)))
        (p := fun x => singleMonomialEval i S x = 0)
  have hd_le_n : d ≤ n := hS ▸ (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  have hnz_div : ((univ.filter fun x : Fin n → F => singleMonomialEval i S x ≠ 0).card : ℝ) /
      (Fintype.card F : ℝ) ^ n = (1 - 1 / (Fintype.card F : ℝ)) ^ d := by
    rw [hnz_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one, show (Fintype.card F : ℝ) ^ n =
        (Fintype.card F : ℝ) ^ d * (Fintype.card F : ℝ) ^ (n - d) by
        rw [← pow_add, Nat.add_sub_cancel' hd_le_n],
      show (Fintype.card F : ℝ) - 1 = (1 - 1 / (Fintype.card F : ℝ)) * Fintype.card F by
        field_simp, mul_pow]
    field_simp
  have hzero_div : ((univ.filter fun x : Fin n → F => singleMonomialEval i S x = 0).card : ℝ) /
      (Fintype.card F : ℝ) ^ n = 1 - (1 - 1 / (Fintype.card F : ℝ)) ^ d := by
    have hpartR : ((univ.filter fun x : Fin n → F => singleMonomialEval i S x = 0).card : ℝ) +
        ((univ.filter fun x : Fin n → F => singleMonomialEval i S x ≠ 0).card : ℝ) =
        (Fintype.card F : ℝ) ^ n := by exact_mod_cast hpart
    have hdiv := congrArg (fun t => t / (Fintype.card F : ℝ) ^ n) hpartR
    rw [add_div, div_self (by positivity), hnz_div] at hdiv
    linarith
  have hpow_le : (1 - 1 / (Fintype.card F : ℝ)) ^ d ≤ 1 - 1 / (Fintype.card F : ℝ) := by
    have hbase : 0 ≤ 1 - 1 / (Fintype.card F : ℝ) := by linarith [(div_le_one hq_pos).mpr hq_ge1]
    have hle1 : 1 - 1 / (Fintype.card F : ℝ) ≤ 1 := by
      linarith [show (0 : ℝ) ≤ 1 / Fintype.card F by positivity]
    simpa using pow_le_pow_of_le_one hbase hle1 hd
  exact ⟨hzero_div, by linarith⟩

private example :
    let S : Finset (Fin 4) := {0, 1}
    ((univ.filter fun x : Fin 4 → ZMod 2 => singleMonomialEval 0 S x = 0).card : ℝ) /
        (Fintype.card (ZMod 2) : ℝ) ^ 4 = 3 / 4 ∧
    (1 / 2 : ℝ) ≤
      ((univ.filter fun x : Fin 4 → ZMod 2 => singleMonomialEval 0 S x = 0).card : ℝ) /
        (Fintype.card (ZMod 2) : ℝ) ^ 4 := by
  intro S
  have h := zero_oracle_valid_for_singleMonomial (n := 4) (d := 2) (F := ZMod 2)
    (by omega) (0 : Fin 4) (S := S) (by decide)
  rw [ZMod.card] at h ⊢
  exact ⟨by rw [h.1]; norm_num, by linarith [h.2]⟩

/-- Coefficient oracle of the single-monomial map `p_{i,S}`: returns `1` at `idx = (i, S)` and
`0` everywhere else. -/
@[expose] def singleMonomialOracle {n d : ℕ} {F : Type*} [Zero F] [One F]
    [DecidableEq (MonomialIdx n d)] (idx : MonomialIdx n d) : MonomialIdx n d → F :=
  fun q => if q = idx then 1 else 0

/-- Evaluation of `singleMonomialOracle` at a query coordinate. -/
@[simp, scoped grind =]
theorem singleMonomialOracle_apply {n d : ℕ} {F : Type*} [Zero F] [One F]
    [DecidableEq (MonomialIdx n d)] (idx q : MonomialIdx n d) :
    singleMonomialOracle (F := F) idx q = if q = idx then 1 else 0 :=
  rfl

/-- **Deterministic winning-instance bound (TR26-360 §A.2)**: any adaptive coefficient-query tree
`T : Cslib.QueryTree (MonomialIdx n d) F (Fin n → F) t` of query budget `t` correctly identifies
`e_i = p_{i,S}(1^n)` on at most `t + Nat.choose n d` pairs `(i, S) ∈ MonomialIdx n d`. -/
theorem card_singleMonomial_tree_wins_le {n d : ℕ} {F : Type*} [Field F] [DecidableEq F] :
    ∀ {t : ℕ} (T : QueryTree (MonomialIdx n d) F (Fin n → F) t),
      (univ.filter fun idx : MonomialIdx n d =>
        T.eval (singleMonomialOracle idx) = Pi.single idx.fst (1 : F)).card ≤
        t + Nat.choose n d
  | t, .ret out => by
    by_cases hex : ∃ i₀ : Fin n, out = Pi.single i₀ (1 : F)
    · obtain ⟨i₀, hi₀⟩ := hex
      have hsub : (univ.filter fun idx : MonomialIdx n d =>
          out = Pi.single idx.fst (1 : F)) ⊆
          ({i₀} : Finset (Fin n)) ×ˢ (univ : Finset {S : Finset (Fin n) // S.card = d}) := by
        intro idx hidx
        have h1 := congrFun (hi₀.symm.trans (mem_filter.mp hidx).2) i₀
        have hi_eq : idx.fst = i₀ := by by_contra hne; simp [Ne.symm hne] at h1
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hi_eq, mem_univ _⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ] at hcard
      have hch : Fintype.card {S : Finset (Fin n) // S.card = d} = Nat.choose n d := by
        have h1 := card_monomialIdx n d
        rw [Fintype.card_prod, Fintype.card_fin] at h1
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ i₀)) h1
      rw [hch] at hcard
      simp only [QueryTree.eval_ret]
      exact hcard.trans (Nat.le_add_left _ t)
    · have hemp : (univ.filter fun idx : MonomialIdx n d =>
          (QueryTree.ret out : QueryTree (MonomialIdx n d) F (Fin n → F) t).eval
            (singleMonomialOracle idx) = Pi.single idx.fst (1 : F)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro idx _ hEq; exact hex ⟨idx.fst, hEq⟩
      rw [hemp, card_empty]; exact Nat.zero_le _
  | _ + 1, .query q next => by
    have hsub : (univ.filter fun idx : MonomialIdx n d =>
        (QueryTree.query q next).eval (singleMonomialOracle idx) =
          Pi.single idx.fst (1 : F)) ⊆
        insert q (univ.filter fun idx : MonomialIdx n d =>
          (next 0).eval (singleMonomialOracle idx) = Pi.single idx.fst (1 : F)) := by
      intro idx hidx
      by_cases hq : idx = q
      · subst hq; exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        have h0 : singleMonomialOracle idx q = (0 : F) := by simp [Ne.symm hq]
        have hev := (mem_filter.mp hidx).2
        rw [QueryTree.eval_query, h0] at hev
        exact hev
    have hih := card_singleMonomial_tree_wins_le (next 0)
    finset_card [hsub, hih]

/-- **Single-monomial coefficient-query-tree step of TR26-360 Theorem A.7**: this lemma falls
short of TR26-360 Theorem A.7 (it bounds only query trees over `MonomialIdx n d` querying the
point function `singleMonomialOracle (i, S)`, omitting the two-oracle RSR model with an
`ε`-average-case evaluation oracle `𝒪`, elimination of `𝒪_0` and non-multilinear/lower-degree
coefficient queries, wiring to `zero_oracle_valid_for_singleMonomial`, and the worst-case `∃ P 𝒪`
impossibility; full Theorem A.7 remains open in `#18399`). For any field `F`, `n ≥ 1`, `d ≤ n`,
and randomized adaptive coefficient-query tree
`alg : Ω → Cslib.QueryTree (MonomialIdx n d) F (Fin n → F) t` over a nonempty finite coin space
`Ω`, the average success probability over uniform `p_{i,S}` at `x = 1^n` is at most
`t / (n * C(n, d)) + 1 / n` (giving an `Ω(n^{d+1})` query lower bound for fixed `d`, where
`t = o(n^{d+1})` makes the bound `o(1)`). -/
theorem singleMonomial_queryTree_success_le {n d t : ℕ} {F Ω : Type*}
    [Field F] [DecidableEq F] [Fintype Ω] [Nonempty Ω]
    (hn : 1 ≤ n) (hdn : d ≤ n)
    (alg : Ω → QueryTree (MonomialIdx n d) F (Fin n → F) t) :
    (𝔼 idx : MonomialIdx n d, 𝔼 ω : Ω,
      let (i, S) := idx
      if (alg ω).eval (singleMonomialOracle (i, S)) = singleMonomialEval i S.val (fun _ => 1)
      then (1 : ℝ) else 0) ≤
    (t : ℝ) / ((n * Nat.choose n d : ℕ) : ℝ) + 1 / (n : ℝ) := by
  have hch_pos : 0 < Nat.choose n d := Nat.choose_pos hdn
  have hN_pos : (0 : ℝ) < ((n * Nat.choose n d : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [Finset.expect_comm]
  refine (Finset.expect_le_expect fun ω _ => ?_).trans_eq
    (Finset.expect_const Finset.univ_nonempty
      ((t : ℝ) / ((n * Nat.choose n d : ℕ) : ℝ) + 1 / (n : ℝ)))
  have hrew : (𝔼 idx : MonomialIdx n d,
      let (i, S) := idx
      if (alg ω).eval (singleMonomialOracle (i, S)) = singleMonomialEval i S.val (fun _ => 1)
      then (1 : ℝ) else 0) =
    𝔼 idx : MonomialIdx n d,
      if (alg ω).eval (singleMonomialOracle idx) = Pi.single idx.fst (1 : F)
      then (1 : ℝ) else 0 :=
    Finset.expect_congr rfl fun ⟨i, S⟩ _ => by simp
  rw [hrew, Fintype.expect_eq_sum_div_card, Finset.sum_boole, card_monomialIdx]
  have hwin := card_singleMonomial_tree_wins_le (alg ω)
  have hwinR : (((univ.filter fun idx : MonomialIdx n d =>
      (alg ω).eval (singleMonomialOracle idx) = Pi.single idx.fst (1 : F)).card : ℕ) : ℝ) ≤
      (t : ℝ) + (Nat.choose n d : ℝ) := by cast_linarith [hwin]
  calc _ ≤ ((t : ℝ) + (Nat.choose n d : ℝ)) / ((n * Nat.choose n d : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hwinR hN_pos.le
    _ = (t : ℝ) / ((n * Nat.choose n d : ℕ) : ℝ) + 1 / (n : ℝ) := by
        rw [add_div, Nat.cast_mul]
        congr 1
        have hchR : (Nat.choose n d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch_pos.ne'
        field_simp

private example (alg : Unit → QueryTree (MonomialIdx 4 2) (ZMod 2) (Fin 4 → ZMod 2) 1) :
    (𝔼 idx : MonomialIdx 4 2, 𝔼 ω : Unit,
      let (i, S) := idx
      if (alg ω).eval (singleMonomialOracle (i, S)) = singleMonomialEval i S.val (fun _ => 1)
      then (1 : ℝ) else 0) < 2 / 3 := by
  have hle := singleMonomial_queryTree_success_le (n := 4) (d := 2) (t := 1) (F := ZMod 2)
    (by omega) (by omega) alg
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hch] at hle
  linarith [show (1 : ℝ) / ((4 * 6 : ℕ) : ℝ) + 1 / (4 : ℝ) < 2 / 3 by norm_num]

end Cslib.Complexity.Quantum.WorstToAverage
