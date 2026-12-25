/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.FactorCounting
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.Regularity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card

import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.RelativeCounting
import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.VarietyCounts
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Complexity `𝔽₂ⁿ` Quadratic Bogolyubov and Conditional §4 Reduction (TR26-360)

This module proves two results over `𝔽₂ⁿ` modeled on Castro-Silva, Golovnev, Gur, and Wolf
(*A Quadratic Bogolyubov Theorem and Quantum Worst-Case to Average-Case Reductions*,
`arXiv:2612.09000v1` / ECCC TR26-360, [CastroSilvaGolovnevGurWolf2026]):

## Part 1 — Unconditional Exponential-Complexity Quadratic Bogolyubov over `𝔽₂ⁿ`

Restricted to `p = 2` (`𝔽₂ⁿ`) and consuming `PureQuadraticFactor.local_koopman_von_neumann_f2_exp`
(which uses Ruzsa's torsion Freiman bound via `u3_inverse_f2`), the complexity bound
`quadBogolyubovExpComplexity α` is **exponential** (`2 ^ (Ω(α ^ (-4480)))`), not `poly(1 / α)`,
and the global punctured-cube density lower bound is **double-exponentially small**
(`(α⁷ / 256) · 2 ^ (-3 · quadBogolyubovExpMaxCodim α) = 2 ^ (-2 ^ (Ω(α ^ (-4480))))`) rather than
`2 ^ (-poly(1 / α))`. Achieving the `poly(1 / α)` complexity of TR26-360 Theorems 1.1 / F.1 (via
Tulsiani–Wolf or proving `RelativeU3InverseHypothesis`) and extending to odd prime `p` remains open
in `#18399`.

* `robust_quadratic_bogolyubov_f2_exp`: produces a nonempty quadratic variety `W ⊆ 𝔽₂ⁿ` of
  complexity `≤ quadBogolyubovExpComplexity α` and size `|W| ≥ 2 ^ (n - D - 1)` such that for every
  `w ∈ W`, both `T_w(1_A) ≥ α⁷ / 256` on `W.dir` and
  `Λ(1_{w + A}) ≥ (α⁷ / 256) · 2 ^ (-3 · quadBogolyubovExpMaxCodim α)`.
* `quadratic_bogolyubov_f2_exp`: extracts `W ⊆ A + A + A` together with simultaneous 7-point local
  self-correction `q w = ∑_{ω ≠ 0} q (w + ω·x)` for every quadratic polynomial `q : 𝔽₂ⁿ → 𝔽₂`.

## Part 2 — Conditional §4 Polynomial-Codimension Reduction over `𝔽₂ⁿ`

* `RelativeU3InverseHypothesis`: explicit hypothesis formalizing the centered-indicator `𝔽₂ⁿ`
  special case of TR26-360 Theorem 4.3 (`thm:relative_U3`) without introducing any axiom (proving
  this hypothesis via Appendix E / Prendiville is tracked in `#18399`).
* `quadratic_uniformity_of_relative_u3_inverse` (conditional §4.1 reduction for Theorem 4.6 /
  `thm:regularisation`), `robust_quadratic_bogolyubov_of_relative_u3_inverse` (conditional §4
  reduction for Theorem 4.2 / `thm:robust_QBogo`), and
  `quadratic_bogolyubov_of_relative_u3_inverse` (conditional §4 reduction for Theorem 4.1 /
  `thm:QBogo`), consuming the unconditional `relative_counting_lemma` (Proposition 4.4) and
  `puncturedCubeExpect_indicator_sub_le` (Lemma 4.5).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

/-! ### Part 1: Unconditional Exponential-Complexity Quadratic Bogolyubov over `𝔽₂ⁿ` -/

/-- Any density lower bound `α ≤ |A| / 2 ^ n` for `A ⊆ 𝔽₂ⁿ` automatically forces `α ≤ 1`. -/
private theorem le_one_of_le_card_div_two_pow {n : ℕ} {A : Finset (Fin n → ZMod 2)} {α : ℝ}
    (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) : α ≤ 1 := by
  have hcard : (A.card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hnat : A.card ≤ 2 ^ n := by
      simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using Finset.card_le_univ A
    exact_mod_cast hnat
  exact hdens.trans ((div_le_one (by positivity)).mpr hcard)

/-- Exponential upper bound on the number of quadratic equations in
`robust_quadratic_bogolyubov_f2_exp` (`2 ^ (Ω(α ^ (-4480)))` via `kvNExpMaxSteps`). -/
private noncomputable def quadBogolyubovExpMaxQuads (α : ℝ) : ℕ :=
  PureQuadraticFactor.kvNExpMaxSteps (α / 4) (α ^ 7 / 2048)

/-- Required factor rank `r(α)` ensuring `2 ^ (6 q - r / 2) ≤ α⁷ / 2048` for all `q ≤ d(α)`. -/
private noncomputable def quadBogolyubovExpRank (α : ℝ) : ℕ :=
  12 * quadBogolyubovExpMaxQuads α + 2 * Nat.clog 2 (Nat.ceil (2048 / α ^ 7) + 1) + 4

/-- Exponential maximum linear codimension `L(α) = d(α) · r(α)` (`2 ^ (Ω(α ^ (-4480)))`) in
`robust_quadratic_bogolyubov_f2_exp` (upgrade to `poly(1 / α)` tracked in `#18399`). -/
noncomputable def quadBogolyubovExpMaxCodim (α : ℝ) : ℕ :=
  quadBogolyubovExpMaxQuads α * quadBogolyubovExpRank α

/-- Exponential total complexity bound `D(α) = L(α) + d(α)` (`2 ^ (Ω(α ^ (-4480)))`) depending only
on `α` in `robust_quadratic_bogolyubov_f2_exp` and `quadratic_bogolyubov_f2_exp` (upgrade to
`poly(1 / α)` tracked in `#18399`). -/
noncomputable def quadBogolyubovExpComplexity (α : ℝ) : ℕ :=
  quadBogolyubovExpMaxCodim α + quadBogolyubovExpMaxQuads α

/-- Rank-parameter error bounds for Appendix F: for `q ≤ quadBogolyubovExpMaxQuads α` and
`0 < α`, both `2 ^ (6 q - r / 2)` and `2 ^ (q - r / 2)` are at most `α⁷ / 2048`, and
`2 ^ (-r / 2) ≤ (1 / 4) * 2 ^ (-q)`. -/
private theorem quadBogolyubovRank_error_bounds {α : ℝ} (hα0 : 0 < α) {q : ℕ}
    (hq : q ≤ quadBogolyubovExpMaxQuads α) :
    let r := quadBogolyubovExpRank α
    (2 : ℝ) ^ (6 * (q : ℝ) - (r : ℝ) / 2) ≤ α ^ 7 / 2048 ∧
    (2 : ℝ) ^ ((q : ℝ) - (r : ℝ) / 2) ≤ α ^ 7 / 2048 ∧
    (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(q : ℝ)) := by
  intro r
  set m : ℕ := Nat.clog 2 (Nat.ceil (2048 / α ^ 7) + 1)
  have h2m_ge : 2048 / α ^ 7 ≤ (2 : ℝ) ^ m := by
    have h1 : Nat.ceil (2048 / α ^ 7) + 1 ≤ 2 ^ m :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : (Nat.ceil (2048 / α ^ 7) : ℝ) ≤ (2 : ℝ) ^ m := by
      have hnat : Nat.ceil (2048 / α ^ 7) ≤ 2 ^ m := le_trans (Nat.le_succ _) h1
      exact_mod_cast hnat
    exact (Nat.le_ceil _).trans h2
  have hinv_m : (2 : ℝ) ^ (-(m : ℝ)) ≤ α ^ 7 / 2048 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    have hpos : (0 : ℝ) < α ^ 7 := by positivity
    calc (1 : ℝ) = (2048 / α ^ 7) * (α ^ 7 / 2048) := by field_simp
      _ ≤ (2 : ℝ) ^ m * (α ^ 7 / 2048) :=
          mul_le_mul_of_nonneg_right h2m_ge (by positivity)
      _ = (α ^ 7 / 2048) * (2 : ℝ) ^ m := mul_comm _ _
  have hr_ge : 12 * q + 2 * m + 4 ≤ r := by
    dsimp only [r, quadBogolyubovExpRank, m]
    omega
  refine ⟨?_, ?_, ?_⟩
  · refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hinv_m
    cast_linarith [hr_ge]
  · refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_).trans hinv_m
    cast_linarith [hr_ge]
  · have hrew : (1 / 4 : ℝ) * (2 : ℝ) ^ (-(q : ℝ)) = (2 : ℝ) ^ (-(q : ℝ) - 2) := by
      have h14 : (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) := by norm_num
      rw [h14, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [hrew]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    cast_linarith [hr_ge]

/-- Comparison between the ambient affine density `B.affineDensity A` and the uniform atom-mean
`𝔼 b, B.atomDensity A b` via Lemma F.4 (`card_factorAtom_sub_le`). -/
private theorem abs_affineDensity_sub_expect_atomDensity_le {n r : ℕ} (B : PureQuadraticFactor n)
    (A : Finset (Fin n → ZMod 2)) (hr : B.RankAtLeast r) :
    |B.affineDensity A - 𝔼 b : Fin B.quadCount → ZMod 2, B.atomDensity A b| ≤
      (2 : ℝ) ^ ((B.quadCount : ℝ) - (r : ℝ) / 2) := by
  classical
  have hpart : (A ∩ B.ambient).card =
      ∑ b : Fin B.quadCount → ZMod 2, (A ∩ B.atom b).card := by
    have hdisj : ((univ : Finset (Fin B.quadCount → ZMod 2)) : Set _).PairwiseDisjoint
        (fun b => A ∩ B.atom b) := fun b₁ _ b₂ _ hne => by
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := ((B.mem_atom b₁ x).mp (mem_inter.mp hx1).right).right
      have h2 := ((B.mem_atom b₂ x).mp (mem_inter.mp hx2).right).right
      exact hne (funext fun j => (h1 j).symm.trans (h2 j))
    have hcov : (univ : Finset (Fin B.quadCount → ZMod 2)).biUnion (fun b => A ∩ B.atom b) =
        A ∩ B.ambient := by
      ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_inter, B.mem_atom, B.mem_ambient]
      exact ⟨fun ⟨_, hxA, hdir, _⟩ => ⟨hxA, hdir⟩,
        fun ⟨hxA, hdir⟩ => ⟨fun j => B.quads j x, hxA, hdir, fun _ => rfl⟩⟩
    rw [← hcov, Finset.card_biUnion hdisj]
  have haff : B.affineDensity A =
      ∑ b : Fin B.quadCount → ZMod 2,
        B.atomDensity A b * (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ)) := by
    rw [PureQuadraticFactor.affineDensity_eq, relDensity_eq, hpart, B.card_ambient, Nat.cast_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [PureQuadraticFactor.atomDensity_eq, relDensity_eq]
    by_cases h0 : (B.atom b).card = 0
    · have hA0 : (A ∩ B.atom b).card = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans h0.le)
      simp [h0, hA0]
    · have hne : ((B.atom b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      push_cast
      field_simp
  have hexp : (𝔼 b : Fin B.quadCount → ZMod 2, B.atomDensity A b) =
      ∑ b : Fin B.quadCount → ZMod 2,
        B.atomDensity A b * (2 : ℝ) ^ (-(B.quadCount : ℝ)) := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [div_eq_mul_inv]
    congr 1
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    push_cast
    rfl
  rw [haff, hexp, ← Finset.sum_sub_distrib]
  have hsub : ∀ b : Fin B.quadCount → ZMod 2,
      B.atomDensity A b * (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ)) -
        B.atomDensity A b * (2 : ℝ) ^ (-(B.quadCount : ℝ)) =
      B.atomDensity A b *
        (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
          (2 : ℝ) ^ (-(B.quadCount : ℝ))) := fun _ => by ring
  simp_rw [hsub]
  calc |∑ b : Fin B.quadCount → ZMod 2,
          B.atomDensity A b *
            (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
              (2 : ℝ) ^ (-(B.quadCount : ℝ)))|
      ≤ ∑ b : Fin B.quadCount → ZMod 2,
          |B.atomDensity A b *
            (((B.atom b).card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
              (2 : ℝ) ^ (-(B.quadCount : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b : Fin B.quadCount → ZMod 2, (2 : ℝ) ^ (-(r : ℝ) / 2) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_of_nonneg (B.atomDensity_bounds A b).left]
        have h1 := (B.atomDensity_bounds A b).right
        have hcar : B.atom b = (B.atomVariety b).carrier := by
          ext x
          simp [PureQuadraticFactor.mem_atom, QuadraticVariety.mem_carrier,
            PureQuadraticFactor.atomVariety]
        have h2 := card_factorAtom_sub_le B.origin B.dir B.quads B.quads_deg hr b
        rw [hcar]
        calc B.atomDensity A b *
              |((B.atomVariety b).carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
                (2 : ℝ) ^ (-(B.quadCount : ℝ))|
            ≤ 1 * (2 : ℝ) ^ (-(r : ℝ) / 2) :=
              mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = (2 : ℝ) ^ (-(r : ℝ) / 2) := one_mul _
    _ = (2 : ℝ) ^ ((B.quadCount : ℝ) - (r : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_add (by norm_num)]
        congr 1
        ring

/-- Pointwise `0`/`1` reduction for the 7-corner indicator product of a punctured 3-cube
rooted at `w`. -/
private theorem indicatorC_seven_prod_eq_ite {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (w : Fin n → ZMod 2) (x : Fin 3 → (Fin n → ZMod 2)) :
    indicatorC A (w + x 0) * indicatorC A (w + x 1) * indicatorC A (w + x 2) *
    indicatorC A (w + (x 0 + x 1)) * indicatorC A (w + (x 0 + x 2)) *
    indicatorC A (w + (x 1 + x 2)) * indicatorC A (w + (x 0 + x 1 + x 2)) =
    Complex.ofReal (if w + x 0 ∈ A ∧ w + x 1 ∈ A ∧ w + x 2 ∈ A ∧
        w + x 0 + x 1 ∈ A ∧ w + x 0 + x 2 ∈ A ∧ w + x 1 + x 2 ∈ A ∧
        w + x 0 + x 1 + x 2 ∈ A then (1 : ℝ) else 0) := by
  classical
  have e12 : w + (x 0 + x 1) = w + x 0 + x 1 := by abel
  have e13 : w + (x 0 + x 2) = w + x 0 + x 2 := by abel
  have e23 : w + (x 1 + x 2) = w + x 1 + x 2 := by abel
  have e123 : w + (x 0 + x 1 + x 2) = w + x 0 + x 1 + x 2 := by abel
  rw [e12, e13, e23, e123]
  by_cases h : w + x 0 ∈ A ∧ w + x 1 ∈ A ∧ w + x 2 ∈ A ∧
      w + x 0 + x 1 ∈ A ∧ w + x 0 + x 2 ∈ A ∧ w + x 1 + x 2 ∈ A ∧ w + x 0 + x 1 + x 2 ∈ A
  · rcases h with ⟨h0, h1, h2, h12, h13, h23, h123⟩
    simp [indicatorC, h0, h1, h2, h12, h13, h23, h123]
  · rw [ite_eq_right h, Complex.ofReal_zero]
    by_contra hne
    simp only [mul_eq_zero, not_or] at hne
    obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h12⟩, h13⟩, h23⟩, h123⟩ := hne
    have hmem : ∀ z, indicatorC A z ≠ 0 → z ∈ A := fun z hz =>
      by_contra fun hn => hz (by simp [indicatorC, hn])
    exact h ⟨hmem _ h0, hmem _ h1, hmem _ h2, hmem _ h12, hmem _ h13, hmem _ h23, hmem _ h123⟩

/-- Global punctured-cube density `Λ(1_{w + A})` dominates `2 ^ (-3 · linCodim) * T_w(1_A)` on any
subspace `V ≤ 𝔽₂ⁿ`. -/
private theorem cubeDualDiagOn_indicatorC_le_puncturedCubeExpectDiag {n : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype V]
    (A : Finset (Fin n → ZMod 2)) (w : Fin n → ZMod 2) :
    (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ))) *
        (cubeDualDiagOn V (indicatorC A) w).re ≤
      (puncturedCubeExpectDiag (fun x => indicatorC A (w + x))).re := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let g : (Fin 3 → (Fin n → ZMod 2)) → ℝ := fun x =>
    if w + x 0 ∈ A ∧ w + x 1 ∈ A ∧ w + x 2 ∈ A ∧
       w + x 0 + x 1 ∈ A ∧ w + x 0 + x 2 ∈ A ∧ w + x 1 + x 2 ∈ A ∧
       w + x 0 + x 1 + x 2 ∈ A then 1 else 0
  have hLHS_re : (cubeDualDiagOn V (indicatorC A) w).re =
      (∑ x : Fin 3 → V, g (fun i => (x i).val)) / (Fintype.card (Fin 3 → V) : ℝ) := by
    unfold cubeDualDiagOn cubeDualOn
    rw [Fintype.expect_eq_sum_div_card]
    have hrew : (∑ x : Fin 3 → V,
        indicatorC A (w + (x 0).val) * indicatorC A (w + (x 1).val) *
        indicatorC A (w + (x 2).val) * indicatorC A (w + (x 0).val + (x 1).val) *
        indicatorC A (w + (x 0).val + (x 2).val) * indicatorC A (w + (x 1).val + (x 2).val) *
        indicatorC A (w + (x 0).val + (x 1).val + (x 2).val)) =
        ((∑ x : Fin 3 → V, g (fun i => (x i).val) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simpa [g, add_assoc] using indicatorC_seven_prod_eq_ite A w (fun i => (x i).val)
    rw [hrew, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hRHS_re : (puncturedCubeExpectDiag (fun x => indicatorC A (w + x))).re =
      (∑ x : Fin 3 → (Fin n → ZMod 2), g x) / (Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ) := by
    unfold puncturedCubeExpectDiag puncturedCubeExpect
    rw [Fintype.expect_eq_sum_div_card]
    have hrew : (∑ x : Fin 3 → (Fin n → ZMod 2),
        indicatorC A (w + x 0) * indicatorC A (w + x 1) * indicatorC A (w + x 2) *
        indicatorC A (w + (x 0 + x 1)) * indicatorC A (w + (x 0 + x 2)) *
        indicatorC A (w + (x 1 + x 2)) * indicatorC A (w + (x 0 + x 1 + x 2))) =
        ((∑ x : Fin 3 → (Fin n → ZMod 2), g x : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun x _ => indicatorC_seven_prod_eq_ite A w x
    rw [hrew, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hLHS_re, hRHS_re]
  have hsum_le : (∑ x : Fin 3 → V, g (fun i => (x i).val)) ≤
      ∑ x : Fin 3 → (Fin n → ZMod 2), g x := by
    let ι : (Fin 3 → V) ↪ (Fin 3 → (Fin n → ZMod 2)) :=
      ⟨fun x i => (x i).val, fun x₁ x₂ h => funext fun i => Subtype.ext (congrFun h i)⟩
    have hmap : (∑ x : Fin 3 → V, g (fun i => (x i).val)) = ∑ x ∈ univ.map ι, g x :=
      (Finset.sum_map univ ι g).symm
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by
      dsimp only [g]
      split_ifs <;> norm_num
  have hcard_ratio : (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ))) /
      (Fintype.card (Fin 3 → V) : ℝ) =
      ((Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ))⁻¹ := by
    have hle : Module.finrank (ZMod 2) V ≤ n := by
      simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le V
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      card_submodule_zmod2, ZMod.card, Real.rpow_neg (by norm_num),
      show (3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ)) =
        ((3 * (n - Module.finrank (ZMod 2) V) : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    push_cast
    rw [div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    congr 1
    omega
  calc (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ))) *
        ((∑ x : Fin 3 → V, g (fun i => (x i).val)) / (Fintype.card (Fin 3 → V) : ℝ))
      = ((2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) V : ℕ) : ℝ))) /
          (Fintype.card (Fin 3 → V) : ℝ)) * (∑ x : Fin 3 → V, g (fun i => (x i).val)) := by ring
    _ = ((Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ))⁻¹ *
          (∑ x : Fin 3 → V, g (fun i => (x i).val)) := by rw [hcard_ratio]
    _ ≤ ((Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ))⁻¹ *
          (∑ x : Fin 3 → (Fin n → ZMod 2), g x) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (∑ x : Fin 3 → (Fin n → ZMod 2), g x) /
          (Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ) := by rw [div_eq_inv_mul]

/-- Lower bound `|B.atomVariety b| ≥ 2 ^ (n - D - 1)` for every atom of a high-rank factor
`B` with `B.linCodim + B.quadCount ≤ D` and `2 ^ (-r / 2) ≤ (1 / 4) * 2 ^ (-B.quadCount)`. -/
private theorem card_atomVariety_ge_two_pow {n r D : ℕ} (B : PureQuadraticFactor n)
    (hBr : B.RankAtLeast r) (hcomp : B.linCodim + B.quadCount ≤ D)
    (h14 : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(B.quadCount : ℝ)))
    (b : Fin B.quadCount → ZMod 2) :
    (2 : ℝ) ^ ((n : ℝ) - (D : ℝ) - 1) ≤ ((B.atomVariety b).carrier.card : ℝ) := by
  have hatom := (abs_le.mp (card_factorAtom_sub_le B.origin B.dir B.quads B.quads_deg hBr b)).left
  have h34 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(B.quadCount : ℝ)) ≤
      ((B.atomVariety b).carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) := by
    have h2q : 0 < (2 : ℝ) ^ (-(B.quadCount : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    change -(2 : ℝ) ^ (-(r : ℝ) / 2) ≤
      ((B.atomVariety b).carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) -
        (2 : ℝ) ^ (-(B.quadCount : ℝ)) at hatom
    linarith
  have hVpos : (0 : ℝ) < (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) := by positivity
  have hmul := (le_div_iff₀ hVpos).mp h34
  have hcod := B.linCodim_add_finrank
  have hexp_le : (n : ℝ) - (D : ℝ) - 1 ≤
      (Module.finrank (ZMod 2) B.dir : ℝ) - (B.quadCount : ℝ) - 1 := by
    cast_linarith [hcomp, hcod]
  calc (2 : ℝ) ^ ((n : ℝ) - (D : ℝ) - 1)
      ≤ (2 : ℝ) ^ ((Module.finrank (ZMod 2) B.dir : ℝ) - (B.quadCount : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
    _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(B.quadCount : ℝ)) * (2 ^ Module.finrank (ZMod 2) B.dir : ℝ) := by
        have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
        rw [h12, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        congr 1
        ring
    _ ≤ ((B.atomVariety b).carrier.card : ℝ) := hmul

/-- Local cube-dual lower bound on a single atom `W = B.atomVariety b` from `U³`-uniformity of
`1_A - 𝔼[1_A | B]`, high rank of `B`, and an atom-kernel lower bound `atomKernel ≥ α⁷ / 128`. -/
private theorem cubeDualDiagOn_indicatorC_ge_of_factor {n r : ℕ} (B : PureQuadraticFactor n)
    [Fintype B.dir] (A : Finset (Fin n → ZMod 2)) {α : ℝ} (hBr : B.RankAtLeast r)
    {b : Fin B.quadCount → ZMod 2} (hbK : (α / 2) ^ 7 ≤ atomKernel (B.atomDensity A) b)
    (hBu3 : gowersNorm 3 (fun v : B.dir =>
      indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) ≤ α ^ 7 / 2048)
    (herr6 : (2 : ℝ) ^ (6 * (B.quadCount : ℝ) - (r : ℝ) / 2) ≤ α ^ 7 / 2048)
    {w : Fin n → ZMod 2} (hw : w ∈ (B.atomVariety b).carrier) :
    α ^ 7 / 256 ≤ (cubeDualDiagOn B.dir (indicatorC A) w).re := by
  have hw_dir : w + B.origin ∈ B.dir := ((QuadraticVariety.mem_carrier _ w).mp hw).left
  have hw_Φ : (fun j => B.quads j w) = b :=
    funext ((QuadraticVariety.mem_carrier _ w).mp hw).right
  have h1 := norm_cubeDualDiagOn_sub_le_seven_u3 B.dir hw_dir
    (f := indicatorC A) (g := fun z => (B.condExpect A z : ℂ))
    (fun v => by
      unfold indicatorC
      split_ifs <;> simp)
    (fun v => by
      rw [PureQuadraticFactor.condExpect_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (B.atomDensity_bounds A _).left]
      exact (B.atomDensity_bounds A _).right)
  have h2 := norm_cubeDualDiagOn_factor_sub_kernel_le B.dir B.quads B.quads_deg hBr
    (B.atomDensity A) (B.atomDensity_bounds A) w
  have htri : ‖cubeDualDiagOn B.dir (indicatorC A) w - (atomKernel (B.atomDensity A) b : ℂ)‖ ≤
      8 * (α ^ 7 / 2048) := by
    have hsplit : cubeDualDiagOn B.dir (indicatorC A) w - (atomKernel (B.atomDensity A) b : ℂ) =
        (cubeDualDiagOn B.dir (indicatorC A) w -
          cubeDualDiagOn B.dir (fun z => (B.condExpect A z : ℂ)) w) +
        (cubeDualDiagOn B.dir (fun z => (B.condExpect A z : ℂ)) w -
          (atomKernel (B.atomDensity A) b : ℂ)) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1' : ‖cubeDualDiagOn B.dir (indicatorC A) w -
        cubeDualDiagOn B.dir (fun z => (B.condExpect A z : ℂ)) w‖ ≤ 7 * (α ^ 7 / 2048) :=
      h1.trans (mul_le_mul_of_nonneg_left hBu3 (by norm_num))
    have h2' : ‖cubeDualDiagOn B.dir (fun z => (B.condExpect A z : ℂ)) w -
        (atomKernel (B.atomDensity A) b : ℂ)‖ ≤ α ^ 7 / 2048 := by
      have h2'' := h2.trans herr6
      simpa [PureQuadraticFactor.condExpect_eq, hw_Φ] using h2''
    linarith
  have hre : |(cubeDualDiagOn B.dir (indicatorC A) w).re - atomKernel (B.atomDensity A) b| ≤
      8 * (α ^ 7 / 2048) := by
    have hsub_re : ((cubeDualDiagOn B.dir (indicatorC A) w -
        (atomKernel (B.atomDensity A) b : ℂ)).re) =
        (cubeDualDiagOn B.dir (indicatorC A) w).re - atomKernel (B.atomDensity A) b := by simp
    rw [← hsub_re]
    exact (Complex.abs_re_le_norm _).trans htri
  have hK_lo : α ^ 7 / 128 ≤ atomKernel (B.atomDensity A) b := by
    have hpow : (α / 2) ^ 7 = α ^ 7 / 128 := by ring
    linarith
  linarith [(abs_le.mp hre).left]

/-- **Unconditional Exponential-Complexity Robust Quadratic Bogolyubov Theorem over `𝔽₂ⁿ`**
(weakening of TR26-360 Theorems 1.1 & F.1 / `thm:simplified`): restricted to `p = 2` (`𝔽₂ⁿ`) with
exponential complexity bound `quadBogolyubovExpComplexity α = 2 ^ (Ω(α ^ (-4480)))` and
double-exponentially small global punctured-cube density lower bound
`(α⁷ / 256) · 2 ^ (-3 · quadBogolyubovExpMaxCodim α) = 2 ^ (-2 ^ (Ω(α ^ (-4480))))` (arising from
Ruzsa's torsion Freiman bound in `u3_inverse_f2`), rather than TR26-360's `poly(1 / α)` complexity
and `2 ^ (-poly(1 / α))` density over general `𝔽_pⁿ` (tracked in `#18399`).
For every `n : ℕ` and every dense `A ⊆ 𝔽₂ⁿ` with `|A| / 2^n ≥ α > 0`, there exists a nonempty
quadratic variety `W ⊆ 𝔽₂ⁿ` of linear codimension `≤ L(α)`, total complexity `≤ D(α)`, and size
`|W| ≥ 2 ^ (n - D(α) - 1)` such that for every `w ∈ W`:
1. `α⁷ / 256 ≤ (T_w(1_A)).re` on `W.dir`, and
2. `(α⁷ / 256) · 2 ^ (-3 L(α)) ≤ (Λ(1_{w + A})).re`. -/
theorem robust_quadratic_bogolyubov_f2_exp {n : ℕ} (A : Finset (Fin n → ZMod 2)) {α : ℝ}
    (hα0 : 0 < α) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.linCodim ≤ quadBogolyubovExpMaxCodim α ∧
      W.complexity ≤ quadBogolyubovExpComplexity α ∧
      (2 : ℝ) ^ ((n : ℝ) - (quadBogolyubovExpComplexity α : ℝ) - 1) ≤ (W.carrier.card : ℝ) ∧
      ∀ w ∈ W.carrier,
        (∀ [Fintype W.dir], α ^ 7 / 256 ≤ (cubeDualDiagOn W.dir (indicatorC A) w).re) ∧
        (α ^ 7 / 256) * (2 : ℝ) ^ (-(3 * (quadBogolyubovExpMaxCodim α : ℝ))) ≤
          (puncturedCubeExpectDiag (fun x => indicatorC A (w + x))).re := by
  classical
  have hα1 : α ≤ 1 := le_one_of_le_card_div_two_pow hdens
  set ε : ℝ := α / 4
  set η : ℝ := α ^ 7 / 2048
  set r : ℕ := quadBogolyubovExpRank α
  set L : ℕ := quadBogolyubovExpMaxCodim α
  set D : ℕ := quadBogolyubovExpComplexity α
  have hε0 : 0 < ε := by positivity
  have hη0 : 0 < η := by positivity
  have hη_le_eps : α ^ 7 / 2048 ≤ α / 4 := by
    have h6 : α ^ 6 ≤ 1 := pow_le_one₀ hα0.le hα1
    have h7 : α ^ 7 ≤ α := by
      calc α ^ 7 = α * α ^ 6 := by ring
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left h6 hα0.le
        _ = α := mul_one α
    linarith
  obtain ⟨B, hBdens, hBq, hBl, hBr, hBu3⟩ :=
    PureQuadraticFactor.local_koopman_von_neumann_f2_exp A hε0 hη0 r
  have herr := quadBogolyubovRank_error_bounds hα0 hBq
  have hμ_ge : α / 2 ≤ 𝔼 b : Fin B.quadCount → ZMod 2, B.atomDensity A b := by
    have hdiff := (abs_le.mp (abs_affineDensity_sub_expect_atomDensity_le B A hBr)).right
    have h2 : (2 : ℝ) ^ ((B.quadCount : ℝ) - (r : ℝ) / 2) ≤ α ^ 7 / 2048 := herr.right.left
    have hBdens' : (A.card : ℝ) / (2 : ℝ) ^ n - α / 4 ≤ B.affineDensity A := hBdens
    linarith
  have hK_avg : (α / 2) ^ 7 ≤ 𝔼 b : Fin B.quadCount → ZMod 2, atomKernel (B.atomDensity A) b := by
    rw [expect_atomKernel_eq_pow_seven]
    exact pow_le_pow_left₀ (by positivity) hμ_ge 7
  have hex_b : ∃ b : Fin B.quadCount → ZMod 2, (α / 2) ^ 7 ≤ atomKernel (B.atomDensity A) b := by
    by_contra hnone
    push Not at hnone
    have hlt : (𝔼 b : Fin B.quadCount → ZMod 2, atomKernel (B.atomDensity A) b) < (α / 2) ^ 7 := by
      rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ => hnone b
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum
    linarith
  obtain ⟨b, hbK⟩ := hex_b
  let W : QuadraticVariety n := B.atomVariety b
  have hW_lin : W.linCodim = B.linCodim := B.atomVariety_linCodim b
  have hcomp_le : B.linCodim + B.quadCount ≤ D := Nat.add_le_add hBl hBq
  have hW_comp : W.complexity ≤ D := by
    rw [QuadraticVariety.complexity_eq, hW_lin]
    exact hcomp_le
  have hW_card : (2 : ℝ) ^ ((n : ℝ) - (D : ℝ) - 1) ≤ (W.carrier.card : ℝ) :=
    card_atomVariety_ge_two_pow B hBr hcomp_le herr.right.right b
  have hW_ne : W.carrier.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - (D : ℝ) - 1) := Real.rpow_pos_of_pos (by norm_num) _
    rw [h0, Finset.card_empty, Nat.cast_zero] at hW_card
    linarith
  refine ⟨W, hW_ne, hW_lin ▸ hBl, hW_comp, hW_card, fun w hw => ?_⟩
  have hTw : ∀ [Fintype W.dir], α ^ 7 / 256 ≤ (cubeDualDiagOn W.dir (indicatorC A) w).re := by
    intro instF
    exact @cubeDualDiagOn_indicatorC_ge_of_factor _ _ B instF A α hBr b hbK
      (@hBu3 instF) herr.left w hw
  refine ⟨hTw, ?_⟩
  have hgl := cubeDualDiagOn_indicatorC_le_puncturedCubeExpectDiag W.dir A w
  have hmono : (2 : ℝ) ^ (-(3 * (L : ℝ))) ≤
      (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) W.dir : ℕ) : ℝ))) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hcod_nat : n - Module.finrank (ZMod 2) W.dir ≤ L := by
      rw [← QuadraticVariety.linCodim_eq, hW_lin]
      exact hBl
    have hcod_r : ((n - Module.finrank (ZMod 2) W.dir : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hcod_nat
    linarith
  calc (α ^ 7 / 256) * (2 : ℝ) ^ (-(3 * (L : ℝ)))
      = (2 : ℝ) ^ (-(3 * (L : ℝ))) * (α ^ 7 / 256) := mul_comm _ _
    _ ≤ (2 : ℝ) ^ (-(3 * ((n - Module.finrank (ZMod 2) W.dir : ℕ) : ℝ))) *
          (cubeDualDiagOn W.dir (indicatorC A) w).re :=
        mul_le_mul hmono hTw (by positivity) (by positivity)
    _ ≤ (puncturedCubeExpectDiag (fun x => indicatorC A (w + x))).re := hgl

/-- **Unconditional Exponential-Complexity Quadratic Bogolyubov Theorem over `𝔽₂ⁿ`** (weakening of
TR26-360 Theorem 1.1): restricted to `p = 2` (`𝔽₂ⁿ`) with exponential complexity bound
`quadBogolyubovExpComplexity α = 2 ^ (Ω(α ^ (-4480)))` (via Ruzsa's torsion Freiman bound in
`u3_inverse_f2`), rather than TR26-360 Theorem 1.1's `poly(1 / α)` complexity over general `𝔽_pⁿ`
(tracked in `#18399`). Every dense `A ⊆ 𝔽₂ⁿ` (`|A| / 2^n ≥ α > 0`) contains in `A + A + A` a
nonempty quadratic variety `W` of complexity `≤ quadBogolyubovExpComplexity α` and size
`|W| ≥ 2 ^ (n - D(α) - 1)` such that every `w ∈ W` admits a punctured 3-cube
`(w + x₁, …, w + x₁ + x₂ + x₃) ∈ A⁷` giving simultaneously `w ∈ A + A + A` and 7-point
self-correction for every quadratic polynomial `q`. -/
theorem quadratic_bogolyubov_f2_exp {n : ℕ} (A : Finset (Fin n → ZMod 2)) {α : ℝ}
    (hα0 : 0 < α) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.complexity ≤ quadBogolyubovExpComplexity α ∧
      (2 : ℝ) ^ ((n : ℝ) - (quadBogolyubovExpComplexity α : ℝ) - 1) ≤ (W.carrier.card : ℝ) ∧
      ∀ w ∈ W.carrier,
        ∃ x₁ x₂ x₃ : Fin n → ZMod 2,
          w + x₁ ∈ A ∧ w + x₂ ∈ A ∧ w + x₃ ∈ A ∧
          w + x₁ + x₂ ∈ A ∧ w + x₁ + x₃ ∈ A ∧ w + x₂ + x₃ ∈ A ∧
          w + x₁ + x₂ + x₃ ∈ A ∧
          (w + x₁) + (w + x₂) + (w + x₁ + x₂) = w ∧
          ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 →
            q w = q (w + x₁) + q (w + x₂) + q (w + x₃) +
              q (w + x₁ + x₂) + q (w + x₁ + x₃) + q (w + x₂ + x₃) + q (w + x₁ + x₂ + x₃) := by
  classical
  obtain ⟨W, hW_ne, _, hW_comp, hW_card, hW_rob⟩ :=
    robust_quadratic_bogolyubov_f2_exp A hα0 hdens
  refine ⟨W, hW_ne, hW_comp, hW_card, fun w hw => ?_⟩
  have hpos : (0 : ℝ) < (cubeDualDiagOn W.dir (indicatorC A) w).re :=
    lt_of_lt_of_le (by positivity) (hW_rob w hw).left
  have hex : ∃ x : Fin 3 → W.dir,
      w + (x 0).val ∈ A ∧ w + (x 1).val ∈ A ∧ w + (x 2).val ∈ A ∧
      w + (x 0).val + (x 1).val ∈ A ∧ w + (x 0).val + (x 2).val ∈ A ∧
      w + (x 1).val + (x 2).val ∈ A ∧ w + (x 0).val + (x 1).val + (x 2).val ∈ A := by
    by_contra hnone
    push Not at hnone
    have hzero : cubeDualDiagOn W.dir (indicatorC A) w = 0 := by
      unfold cubeDualDiagOn cubeDualOn
      rw [Fintype.expect_eq_sum_div_card]
      have hs0 : (∑ x : Fin 3 → W.dir,
          indicatorC A (w + (x 0).val) * indicatorC A (w + (x 1).val) *
          indicatorC A (w + (x 2).val) * indicatorC A (w + (x 0).val + (x 1).val) *
          indicatorC A (w + (x 0).val + (x 2).val) * indicatorC A (w + (x 1).val + (x 2).val) *
          indicatorC A (w + (x 0).val + (x 1).val + (x 2).val)) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have hite := indicatorC_seven_prod_eq_ite A w (fun i => (x i).val)
          simp only [add_assoc] at hite ⊢
          have hneg : ¬ (w + (x 0).val ∈ A ∧ w + (x 1).val ∈ A ∧ w + (x 2).val ∈ A ∧
              w + (x 0).val + (x 1).val ∈ A ∧ w + (x 0).val + (x 2).val ∈ A ∧
              w + (x 1).val + (x 2).val ∈ A ∧ w + (x 0).val + (x 1).val + (x 2).val ∈ A) :=
            fun ⟨h0, h1, h2, h12, h13, h23, h123⟩ => hnone x h0 h1 h2 h12 h13 h23 h123
          rw [hite]
          simp only [add_assoc] at hneg
          simp only [hneg, ite_false, Complex.ofReal_zero]
      rw [hs0, zero_div]
    rw [hzero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, h0, h1, h2, h12, h13, h23, h123⟩ := hex
  exact ⟨(x 0).val, (x 1).val, (x 2).val, h0, h1, h2, h12, h13, h23, h123,
    cube_three_vertices_sum w (x 0).val (x 1).val,
    fun q hq => quad_seven_point_recovery hq w (x 0).val (x 1).val (x 2).val⟩

/-! ### Part 2: Section 4 Conditional Polynomial-Codimension Pipeline (§4.1–4.2) -/

/-- Centered-indicator `𝔽₂ⁿ` specialization of TR26-360 Theorem 4.3 (`thm:relative_U3`),
formulated as an explicit hypothesis (zero custom axioms): constants `C₀, k₀ ≥ 1` such that for
every nonempty quadratic variety `W ⊆ 𝔽₂ⁿ` of rank
`≥ C₀ * (W.quadCount + Nat.clog 2 (Nat.ceil (1 / ε) + 1))` and every `A ⊆ 𝔽₂ⁿ` whose centered
indicator `1_A - δ_W(A)` has relative Gowers bias `quadBias W A ≥ ε` (`0 < ε ≤ 1 / 2`), there
exists a quadratic polynomial `q : 𝔽₂ⁿ → 𝔽₂` (`boolAlgDeg q ≤ 2`) satisfying
`‖𝔼_{x ∈ W} (1_A(x) - δ_W(A)) (-1)^{q(x)}‖ ≥ ε ^ k₀`.
Note: TR26-360 Theorem 4.3 states this for arbitrary `1`-bounded real functions on `W`; the §4
reductions below only consume centered set indicators. Proving `RelativeU3InverseHypothesis`
unconditionally (via Appendix E / Prendiville) is tracked in `#18399`. -/
@[expose] def RelativeU3InverseHypothesis (C₀ k₀ : ℕ) : Prop :=
  1 ≤ C₀ ∧ 1 ≤ k₀ ∧
  ∀ {n : ℕ} (W : QuadraticVariety n) (A : Finset (Fin n → ZMod 2)) {ε : ℝ},
    W.carrier.Nonempty → 0 < ε → ε ≤ 1 / 2 →
    W.RankAtLeast (C₀ * (W.quadCount + Nat.clog 2 (Nat.ceil (1 / ε) + 1))) →
    ε ≤ quadBias W A →
    ∃ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 ∧
      ε ^ k₀ ≤ ‖𝔼 x : W.carrier,
        (indicatorC A x.val - (relDensity W.carrier A : ℂ)) * zmod2SignC (q x.val)‖

/-- **Conditional §4.1 reduction for `arXiv:2612.09000v1` Theorem 4.6 (quadratic uniformity,
`thm:regularisation`) over `𝔽₂ⁿ`**:
assuming `RelativeU3InverseHypothesis C₀ k₀` (whose unconditional proof is tracked in `#18399`),
for every `C ≥ C₀`, `0 < ε ≤ 1 / 2`, and `A ⊆ 𝔽₂ⁿ`, there exists a nonempty quadratic variety `W`
with `δ_W(A) ≥ |A| / 2^n`, `β_W(A) ≤ ε`, `W.RankAtLeast (C * (W.quadCount + K))`,
`W.quadCount ≤ T`, and `W.linCodim ≤ C * T * (T + K)` where `T = ⌊4 / ε ^ k₀⌋ + 1` and
`K = Nat.clog 2 (⌈1 / ε⌉ + 1)`. -/
theorem quadratic_uniformity_of_relative_u3_inverse {C₀ k₀ C n : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀) (hC : C₀ ≤ C)
    (A : Finset (Fin n → ZMod 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let K := Nat.clog 2 (Nat.ceil (1 / ε) + 1)
    let T := Nat.floor (4 / ε ^ k₀) + 1
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      (A.card : ℝ) / (2 : ℝ) ^ n ≤ relDensity W.carrier A ∧
      quadBias W A ≤ ε ∧
      W.RankAtLeast (C * (W.quadCount + K)) ∧
      W.quadCount ≤ T ∧
      W.linCodim ≤ C * T * (T + K) := by
  intro K T
  set γ : ℝ := ε ^ k₀
  have hγ0 : 0 < γ := by positivity
  set Rmax : ℕ := C * (T + K)
  have hstep : ∀ s : ℕ, ∀ U : QuadraticVariety n,
      U.carrier.Nonempty →
      (A.card : ℝ) / (2 : ℝ) ^ n ≤ relDensity U.carrier A →
      U.RankAtLeast (C * (U.quadCount + K)) →
      U.quadCount + s ≤ T →
      1 < relDensity U.carrier A + (s : ℝ) * (γ / 4) →
      ∃ W : QuadraticVariety n,
        W.carrier.Nonempty ∧
        (A.card : ℝ) / (2 : ℝ) ^ n ≤ relDensity W.carrier A ∧
        quadBias W A ≤ ε ∧
        W.RankAtLeast (C * (W.quadCount + K)) ∧
        W.quadCount ≤ U.quadCount + s ∧
        W.linCodim + W.quadCount * Rmax ≤ U.linCodim + U.quadCount * Rmax + s * Rmax := by
    intro s
    induction s with
    | zero =>
      intro U _ _ _ _ hgt
      have hle := relDensity_le_one U.carrier A
      simp only [Nat.cast_zero, zero_mul, add_zero] at hgt
      linarith
    | succ s ih =>
      intro U hU_ne hU_dens hU_rank hq_le hgt
      by_cases hbias : quadBias U A ≤ ε
      · exact ⟨U, hU_ne, hU_dens, hbias, hU_rank, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
      · push Not at hbias
        have hU_rank0 : U.RankAtLeast (C₀ * (U.quadCount + K)) :=
          hU_rank.mono (Nat.mul_le_mul_right _ hC)
        obtain ⟨q, hq_deg, hq_corr⟩ :=
          hInv.right.right U A hU_ne hε0 hε1 hU_rank0 hbias.le
        obtain ⟨b, hUb_ne, _, hUb_dens⟩ :=
          density_increment_of_quad_corr U.carrier A hU_ne hγ0 le_rfl hq_corr
        let U₁ := U.addQuad q hq_deg b
        have hU₁_q : U₁.quadCount = U.quadCount + 1 := rfl
        have hU₁_l : U₁.linCodim = U.linCodim := QuadraticVariety.addQuad_linCodim U q hq_deg b
        have hU₁_ne : U₁.carrier.Nonempty := by
          simpa [U₁, QuadraticVariety.carrier_addQuad] using hUb_ne
        have hU₁_dens : relDensity U.carrier A + γ / 4 ≤ relDensity U₁.carrier A := by
          simpa [U₁, QuadraticVariety.carrier_addQuad] using hUb_dens
        let R := C * (U₁.quadCount + K)
        have hR_le : R ≤ Rmax := Nat.mul_le_mul_left C (by omega)
        obtain ⟨U₂, hU₂_ne, _, _, hU₂_q, hU₂_l, hU₂_r, hU₂_d⟩ :=
          regularisation_step (R := R) U₁ A hU₁_ne
        have hU₂_rank : U₂.RankAtLeast (C * (U₂.quadCount + K)) :=
          hU₂_r.mono (Nat.mul_le_mul_left C (Nat.add_le_add_right hU₂_q K))
        have hgt2 : 1 < relDensity U₂.carrier A + (s : ℝ) * (γ / 4) := by cast_linarith
        obtain ⟨W, hW_ne, hW_d, hW_b, hW_r, hW_q, hW_l⟩ :=
          ih U₂ hU₂_ne (by linarith) hU₂_rank (by omega) hgt2
        refine ⟨W, hW_ne, hW_d, hW_b, hW_r, by omega, ?_⟩
        have hdrop : (U₁.quadCount - U₂.quadCount) * R ≤
            (U₁.quadCount - U₂.quadCount) * Rmax := Nat.mul_le_mul_left _ hR_le
        have hmul_sum : (U₁.quadCount - U₂.quadCount) * Rmax + U₂.quadCount * Rmax =
            (U.quadCount + 1) * Rmax := by
          rw [← add_mul, Nat.sub_add_cancel hU₂_q]
          rfl
        have hstep1 : (U.quadCount + 1) * Rmax = U.quadCount * Rmax + Rmax := by ring
        have hstep2 : (s + 1) * Rmax = Rmax + s * Rmax := by ring
        omega
  let U₀ : QuadraticVariety n :=
    { origin := 0, dir := ⊤, quadCount := 0, quads := Fin.elim0,
      quads_deg := fun j => Fin.elim0 j, rhs := Fin.elim0 }
  have hU₀_car : U₀.carrier = univ := by
    ext x
    simp [U₀]
  have hU₀_codim : U₀.linCodim = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [QuadraticVariety.linCodim_eq]
    change n - Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = 0
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.sub_self]
  have hU₀_gt : 1 < relDensity U₀.carrier A + (T : ℝ) * (γ / 4) := by
    have h1 : 4 < (T : ℝ) * γ := (div_lt_iff₀ hγ0).mp (by
      dsimp only [T]
      push_cast
      exact Nat.lt_floor_add_one _)
    linarith [relDensity_nonneg U₀.carrier A]
  obtain ⟨W, hW_ne, hW_d, hW_b, hW_r, hW_q, hW_l⟩ :=
    hstep T U₀ (hU₀_car ▸ Finset.univ_nonempty) (by rw [hU₀_car, relDensity_univ])
      (QuadraticVariety.rankAtLeast_of_quadCount_zero rfl _) (by simp [U₀]) hU₀_gt
  refine ⟨W, hW_ne, hW_d, hW_b, hW_r, by simpa [U₀] using hW_q, ?_⟩
  have hmul : T * Rmax = C * T * (T + K) := by
    dsimp only [Rmax]
    ring
  have h0 : U₀.quadCount * Rmax = 0 := by simp [U₀]
  omega

/-- Seven-term telescoping bound over `W₀ = W.translate x₀` consuming the unconditional
Relative Counting Lemma (`relative_counting_lemma`): for `g₀ = (1_{x₀ + A} - δ) 1_{W₀}` and
`g₁ = δ 1_{W₀}`, `‖Λ(g₀ + g₁) - δ⁷ Λ(1_{W₀})‖ ≤ 14 ε ‖Λ(1_{W₀})‖`. -/
private theorem puncturedCubeExpect_telescoping_sub_le {n r : ℕ} (W : QuadraticVariety n)
    (A : Finset (Fin n → ZMod 2)) {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ W.carrier)
    (hr : W.RankAtLeast r) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (ε / 64) ^ 8 * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))))
    (hbias : quadBias W A ≤ ε) :
    let W₀ := W.translate x₀
    let δ := relDensity W.carrier A
    ‖puncturedCubeExpectDiag (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x) -
      ((δ ^ 7 : ℝ) : ℂ) * puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ ≤
      14 * ε * ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ := by
  classical
  intro W₀ δ
  have h0W₀ : 0 ∈ W₀.carrier := by
    rw [QuadraticVariety.mem_carrier_translate, zero_add]
    exact hx₀
  have hrW₀ : W₀.RankAtLeast r := (QuadraticVariety.rankAtLeast_translate_iff W x₀ r).mpr hr
  have hδ_nn : 0 ≤ δ := relDensity_nonneg _ _
  have hδ_le1 : δ ≤ 1 := relDensity_le_one _ _
  let g₀ : (Fin n → ZMod 2) → ℂ := fun x =>
    (indicatorC A (x + x₀) - (δ : ℂ)) * indicatorC W₀.carrier x
  let g₁ : (Fin n → ZMod 2) → ℂ := fun x => (δ : ℂ) * indicatorC W₀.carrier x
  let g01 : (Fin n → ZMod 2) → ℂ := fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x
  have hg_sum : ∀ x, g₀ x + g₁ x = g01 x := fun x => by
    dsimp only [g₀, g₁, g01]
    ring
  have hg₀_u3 : localGowersU3 W₀ g₀ ≤ ε := by
    have heq : localGowersU3 W₀ g₀ = quadBias W A := by
      rw [quadBias_eq]
      unfold localGowersU3
      have htr := localGowersU3_translate W x₀ (fun x => indicatorC A x - (δ : ℂ))
      unfold localGowersU3 at htr
      rw [← htr]
      congr 1
      congr 1
      funext x
      dsimp only [g₀, indicatorC]
      split_ifs <;> simp
    rw [heq]
    exact hbias
  have hscale_g1 : puncturedCubeExpectDiag g₁ =
      ((δ ^ 7 : ℝ) : ℂ) * puncturedCubeExpectDiag (indicatorC W₀.carrier) := by
    unfold puncturedCubeExpectDiag puncturedCubeExpect
    rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ => by
      dsimp only [g₁]
      push_cast
      ring
  let h : Fin 8 → ℂ := fun k =>
    puncturedCubeExpect
      (if (0 : ℕ) < k.val then g01 else g₁) (if (1 : ℕ) < k.val then g01 else g₁)
      (if (2 : ℕ) < k.val then g01 else g₁) (if (3 : ℕ) < k.val then g01 else g₁)
      (if (4 : ℕ) < k.val then g01 else g₁) (if (5 : ℕ) < k.val then g01 else g₁)
      (if (6 : ℕ) < k.val then g01 else g₁)
  have htele : puncturedCubeExpectDiag g01 - puncturedCubeExpectDiag g₁ =
      ∑ k : Fin 7, (h k.succ - h k.castSucc) := by
    have h7 : h 7 - h 0 = ∑ k : Fin 7, (h k.succ - h k.castSucc) := by
      simp [Fin.sum_univ_seven]
      ring
    exact h7
  rw [← hscale_g1, htele]
  have hterm : ∀ k : Fin 7,
      ‖h k.succ - h k.castSucc‖ ≤ 2 * ε * ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ :=
    fun k => by
      let fs : Fin 7 → (Fin n → ZMod 2) → ℂ := fun i =>
        if i.val = k.val then g₀ else if i.val < k.val then g01 else g₁
      have hdiff : h k.succ - h k.castSucc =
          puncturedCubeExpect (fs 0) (fs 1) (fs 2) (fs 3) (fs 4) (fs 5) (fs 6) := by
        unfold h puncturedCubeExpect
        rw [← Finset.expect_sub_distrib]
        refine Finset.expect_congr rfl fun x _ => ?_
        fin_cases k <;> (
          dsimp only [fs]
          norm_num
          simp only [← hg_sum]
          ring)
      rw [hdiff]
      have hsupp : ∀ i x, x ∉ W₀.carrier → fs i x = 0 := fun i x hx => by
        dsimp only [fs]
        split_ifs <;> simp only [g₀, g₁, g01, indicatorC, hx, ite_false, mul_zero]
      have hbdd : ∀ i x, x ∈ W₀.carrier → ‖fs i x‖ ≤ 1 := fun i x hx => by
        dsimp only [fs]
        split_ifs
        · dsimp only [g₀]
          simp only [indicatorC, hx, ite_true, mul_one]
          split_ifs
          · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (by linarith)]
            linarith
          · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ_nn]
            exact hδ_le1
        · dsimp only [g01]
          simp only [indicatorC, hx, ite_true, mul_one]
          split_ifs <;> simp
        · dsimp only [g₁]
          simp only [indicatorC, hx, ite_true, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hδ_nn]
          exact hδ_le1
      have hrc := relative_counting_lemma W₀ h0W₀ hrW₀ hε0 hε1 hrank fs hsupp hbdd k
      have hfsk : fs k = g₀ := by simp [fs]
      rw [hfsk] at hrc
      refine hrc.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  calc ‖∑ k : Fin 7, (h k.succ - h k.castSucc)‖
      ≤ ∑ k : Fin 7, ‖h k.succ - h k.castSucc‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin 7, (2 * ε * ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 14 * ε * ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- Reality, norm-equality, and lower bound `(1 / 2) * 2 ^ (-3 d₁ - 6 d₂)` for
`puncturedCubeExpectDiag (indicatorC (W.translate x₀).carrier)` when `W.RankAtLeast r` with
`12 * W.quadCount + 2 ≤ r`. -/
private theorem puncturedCubeExpectDiag_indicatorC_real_and_lo {n r : ℕ} (W : QuadraticVariety n)
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ W.carrier) (hW_rank : W.RankAtLeast r)
    (hr : 12 * W.quadCount + 2 ≤ r) :
    let W₀ := W.translate x₀
    puncturedCubeExpectDiag (indicatorC W₀.carrier) =
      (((puncturedCubeExpectDiag (indicatorC W₀.carrier)).re : ℝ) : ℂ) ∧
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) ≤
      (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re ∧
    ‖puncturedCubeExpectDiag (indicatorC W₀.carrier)‖ =
      (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re := by
  classical
  intro W₀
  have hL_real : puncturedCubeExpectDiag (indicatorC W₀.carrier) =
      (((puncturedCubeExpectDiag (indicatorC W₀.carrier)).re : ℝ) : ℂ) := by
    unfold puncturedCubeExpectDiag puncturedCubeExpect
    rw [Fintype.expect_eq_sum_div_card]
    have hsumR : (∑ x : Fin 3 → (Fin n → ZMod 2),
        indicatorC W₀.carrier (x 0) * indicatorC W₀.carrier (x 1) * indicatorC W₀.carrier (x 2) *
        indicatorC W₀.carrier (x 0 + x 1) * indicatorC W₀.carrier (x 0 + x 2) *
        indicatorC W₀.carrier (x 1 + x 2) * indicatorC W₀.carrier (x 0 + x 1 + x 2)) =
        (((∑ x : Fin 3 → (Fin n → ZMod 2),
          if x 0 ∈ W₀.carrier ∧ x 1 ∈ W₀.carrier ∧ x 2 ∈ W₀.carrier ∧
             x 0 + x 1 ∈ W₀.carrier ∧ x 0 + x 2 ∈ W₀.carrier ∧ x 1 + x 2 ∈ W₀.carrier ∧
             x 0 + x 1 + x 2 ∈ W₀.carrier then (1 : ℝ) else 0) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simpa only [zero_add] using indicatorC_seven_prod_eq_ite W₀.carrier 0 x
    rw [hsumR, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hL_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) ≤
      (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re := by
    have h44 := puncturedCubeExpect_indicator_sub_le W hx₀ hW_rank
    have hre := (Complex.abs_re_le_norm _).trans h44
    have hsub_re : (puncturedCubeExpectDiag (indicatorC W₀.carrier) -
        (((2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) : ℝ) : ℂ)).re =
        (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re -
          (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) := by simp
    rw [hsub_re] at hre
    have hle_half : (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - (r : ℝ) / 2) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) := by
      have h12 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by norm_num
      rw [h12, ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      cast_linarith [hr]
    linarith [(abs_le.mp hre).left]
  have hL_nn : 0 ≤ (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re :=
    le_trans (by positivity) hL_lo
  refine ⟨hL_real, hL_lo, ?_⟩
  conv_lhs => rw [hL_real]
  rw [Complex.norm_real, Real.norm_of_nonneg hL_nn]

/-- **Conditional §4 reduction for TR26-360 Theorem 4.2 (`thm:robust_QBogo`) over `𝔽₂ⁿ`**:
assuming `RelativeU3InverseHypothesis C₀ k₀` (whose unconditional proof is tracked in `#18399`),
for any dense `A ⊆ 𝔽₂ⁿ` (`|A| / 2^n ≥ α > 0`), there exists a nonempty quadratic variety `W` of
polynomial complexity `d₁ + d₂ = O(C · poly(1 / α))` and rank `≥ C * (d₂ + K)` such that for every
`x₀ ∈ W`, `(Λ(1_{(x₀ + A) ∩ (x₀ + W)})).re ≥ (α⁷ / 4) · 2 ^ (-3 d₁ - 6 d₂)` (which in particular
implies `W ⊆ A + A + A`, extracted in `quadratic_bogolyubov_of_relative_u3_inverse`). -/
theorem robust_quadratic_bogolyubov_of_relative_u3_inverse {C₀ k₀ n : ℕ}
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
      ∀ x₀ ∈ W.carrier,
        (α ^ 7 / 4) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) ≤
          (puncturedCubeExpectDiag
            (fun x => indicatorC A (x + x₀) * indicatorC (W.translate x₀).carrier x)).re := by
  classical
  intro ε C K T
  have hα1 : α ≤ 1 := le_one_of_le_card_div_two_pow hdens
  have hε0 : 0 < ε := by positivity
  have hα7_le1 : α ^ 7 ≤ 1 := pow_le_one₀ hα0.le hα1
  have hε_le : ε ≤ 1 / 112 := by
    dsimp only [ε]
    linarith
  have hε1 : ε ≤ 1 / 2 := by linarith
  have hK_ge : 7 ≤ K := by
    have h112 : (112 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      dsimp only [ε]
      linarith
    have hceil : 112 ≤ Nat.ceil (1 / ε) := by exact_mod_cast (h112.trans (Nat.le_ceil _))
    have hle : Nat.ceil (1 / ε) + 1 ≤ 2 ^ K := Nat.le_pow_clog (by decide : 1 < 2) _
    by_contra hlt
    push Not at hlt
    have hp : 2 ^ K ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨W, hW_ne, hW_dens, hW_bias, hW_rank, hW_q, hW_l⟩ :=
    quadratic_uniformity_of_relative_u3_inverse hInv (le_max_left C₀ 40) A hε0 hε1
  have h2K : 1 / ε ≤ (2 : ℝ) ^ K := by
    have h1 : Nat.ceil (1 / ε) ≤ 2 ^ K :=
      le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide : 1 < 2) _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hinvK : (2 : ℝ) ^ (-(K : ℝ)) ≤ ε := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (1 / ε) * ε := by field_simp
      _ ≤ (2 : ℝ) ^ K * ε := mul_le_mul_of_nonneg_right h2K hε0.le
      _ = ε * (2 : ℝ) ^ K := mul_comm _ _
  set r : ℕ := C * (W.quadCount + K)
  have hr_ge : 40 * W.quadCount + 16 * K + 96 ≤ r := by
    have h1 : 40 * (W.quadCount + K) ≤ r := Nat.mul_le_mul_right _ (le_max_right C₀ 40)
    omega
  have hrank : (2 : ℝ) ^ (-(r : ℝ) / 2) ≤ (ε / 64) ^ 8 * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))) := by
    have h64 : ((ε / 64) ^ 8 : ℝ) = ε ^ 8 * (2 : ℝ) ^ (-(48 : ℝ)) := by
      have h1 : ((64 : ℝ) ^ 8)⁻¹ = (2 : ℝ) ^ (-(48 : ℝ)) := by norm_num
      rw [div_pow, div_eq_mul_inv, h1]
    have h8K : (2 : ℝ) ^ (-(8 * (K : ℝ))) ≤ ε ^ 8 := by
      have h1 : (2 : ℝ) ^ (-(8 * (K : ℝ))) = ((2 : ℝ) ^ (-(K : ℝ))) ^ 8 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) hinvK 8
    have hr_real : 40 * (W.quadCount : ℝ) + 16 * (K : ℝ) + 96 ≤ (r : ℝ) := by exact_mod_cast hr_ge
    calc (2 : ℝ) ^ (-(r : ℝ) / 2)
        ≤ (2 : ℝ) ^ (-(8 * (K : ℝ)) + -(48 : ℝ) + -(20 * (W.quadCount : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (-(8 * (K : ℝ))) * (2 : ℝ) ^ (-(48 : ℝ)) *
            (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
      _ ≤ (ε ^ 8 * (2 : ℝ) ^ (-(48 : ℝ))) * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h8K (by positivity)) (by positivity)
      _ = (ε / 64) ^ 8 * (2 : ℝ) ^ (-(20 * (W.quadCount : ℝ))) := by rw [h64]
  refine ⟨W, hW_ne, hW_rank, hW_q, hW_l, fun x₀ hx₀ => ?_⟩
  let W₀ := W.translate x₀
  set δ : ℝ := relDensity W.carrier A
  have hδ_ge : α ≤ δ := hdens.trans hW_dens
  have htele := puncturedCubeExpect_telescoping_sub_le W A hx₀ hW_rank hε0 hε1 hrank hW_bias
  obtain ⟨_, hL_lo, hnormL⟩ :=
    puncturedCubeExpectDiag_indicatorC_real_and_lo W hx₀ hW_rank (by omega)
  have hL_nn : 0 ≤ (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re :=
    le_trans (by positivity) hL_lo
  have hre_tele : |(puncturedCubeExpectDiag
      (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x)).re -
      δ ^ 7 * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re| ≤
      14 * ε * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re := by
    have hsub_re : (puncturedCubeExpectDiag
        (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x) -
        ((δ ^ 7 : ℝ) : ℂ) * puncturedCubeExpectDiag (indicatorC W₀.carrier)).re =
        (puncturedCubeExpectDiag
          (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x)).re -
          δ ^ 7 * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re := by
      rw [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [← hsub_re, ← hnormL]
    exact (Complex.abs_re_le_norm _).trans htele
  have hδ7 : α ^ 7 ≤ δ ^ 7 := pow_le_pow_left₀ hα0.le hδ_ge 7
  have h14ε : 14 * ε = α ^ 7 / 8 := by
    dsimp only [ε]
    ring
  have hdiff_ge : (α ^ 7 / 2) * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re ≤
      (puncturedCubeExpectDiag
        (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x)).re := by
    have h1 := (abs_le.mp hre_tele).left
    nlinarith
  calc (α ^ 7 / 4) * (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ))
      = (α ^ 7 / 2) * ((1 / 2 : ℝ) *
          (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ))) := by ring
    _ ≤ (α ^ 7 / 2) * (puncturedCubeExpectDiag (indicatorC W₀.carrier)).re :=
        mul_le_mul_of_nonneg_left hL_lo (by positivity)
    _ ≤ (puncturedCubeExpectDiag
          (fun x => indicatorC A (x + x₀) * indicatorC W₀.carrier x)).re := hdiff_ge

/-- **Conditional §4 reduction for TR26-360 Theorem 4.1 (`thm:QBogo`) over `𝔽₂ⁿ`**:
assuming `RelativeU3InverseHypothesis C₀ k₀` (whose unconditional proof is tracked in `#18399`),
every dense `A ⊆ 𝔽₂ⁿ` (`|A| / 2^n ≥ α > 0`) contains in `A + A + A` a nonempty quadratic variety
`W` of polynomial codimension `≤ C · T · (T + K) + T` where every `x₀ ∈ W` admits a punctured
3-cube in `(A ∩ W)⁷` giving simultaneously `x₀ ∈ A + A + A` and 7-point local self-correction for
every quadratic polynomial `q : 𝔽₂ⁿ → 𝔽₂`. -/
theorem quadratic_bogolyubov_of_relative_u3_inverse {C₀ k₀ n : ℕ}
    (hInv : RelativeU3InverseHypothesis C₀ k₀) (A : Finset (Fin n → ZMod 2))
    {α : ℝ} (hα0 : 0 < α) (hdens : α ≤ (A.card : ℝ) / (2 : ℝ) ^ n) :
    let ε := α ^ 7 / 112
    let C := max C₀ 40
    let K := Nat.clog 2 (Nat.ceil (1 / ε) + 1)
    let T := Nat.floor (4 / ε ^ k₀) + 1
    ∃ W : QuadraticVariety n,
      W.carrier.Nonempty ∧
      W.complexity ≤ C * T * (T + K) + T ∧
      ∀ x₀ ∈ W.carrier,
        ∃ x₁ x₂ x₃ : Fin n → ZMod 2,
          x₀ + x₁ ∈ A ∩ W.carrier ∧ x₀ + x₂ ∈ A ∩ W.carrier ∧ x₀ + x₃ ∈ A ∩ W.carrier ∧
          x₀ + x₁ + x₂ ∈ A ∩ W.carrier ∧ x₀ + x₁ + x₃ ∈ A ∩ W.carrier ∧
          x₀ + x₂ + x₃ ∈ A ∩ W.carrier ∧ x₀ + x₁ + x₂ + x₃ ∈ A ∩ W.carrier ∧
          (x₀ + x₁) + (x₀ + x₂) + (x₀ + x₁ + x₂) = x₀ ∧
          ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 →
            q x₀ = q (x₀ + x₁) + q (x₀ + x₂) + q (x₀ + x₃) +
              q (x₀ + x₁ + x₂) + q (x₀ + x₁ + x₃) + q (x₀ + x₂ + x₃) + q (x₀ + x₁ + x₂ + x₃) := by
  classical
  intro ε C K T
  obtain ⟨W, hW_ne, _, hW_q, hW_l, hW_rob⟩ :=
    robust_quadratic_bogolyubov_of_relative_u3_inverse hInv A hα0 hdens
  refine ⟨W, hW_ne, by rw [QuadraticVariety.complexity_eq]; exact Nat.add_le_add hW_l hW_q,
    fun x₀ hx₀ => ?_⟩
  have hpos : (0 : ℝ) < (puncturedCubeExpectDiag
      (fun x => indicatorC A (x + x₀) * indicatorC (W.translate x₀).carrier x)).re :=
    lt_of_lt_of_le (by positivity) (hW_rob x₀ hx₀)
  have hex : ∃ x : Fin 3 → (Fin n → ZMod 2),
      x₀ + x 0 ∈ A ∩ W.carrier ∧ x₀ + x 1 ∈ A ∩ W.carrier ∧ x₀ + x 2 ∈ A ∩ W.carrier ∧
      x₀ + x 0 + x 1 ∈ A ∩ W.carrier ∧ x₀ + x 0 + x 2 ∈ A ∩ W.carrier ∧
      x₀ + x 1 + x 2 ∈ A ∩ W.carrier ∧ x₀ + x 0 + x 1 + x 2 ∈ A ∩ W.carrier := by
    by_contra hnone
    push Not at hnone
    have hzero : puncturedCubeExpectDiag
        (fun x => indicatorC A (x + x₀) * indicatorC (W.translate x₀).carrier x) = 0 := by
      unfold puncturedCubeExpectDiag puncturedCubeExpect
      rw [Fintype.expect_eq_sum_div_card]
      have hterm0 : ∀ y : Fin n → ZMod 2,
          indicatorC A (y + x₀) * indicatorC (W.translate x₀).carrier y =
          indicatorC (A ∩ W.carrier) (x₀ + y) := fun y => by
        have htr : y ∈ (W.translate x₀).carrier ↔ x₀ + y ∈ W.carrier := by
          rw [QuadraticVariety.mem_carrier_translate, add_comm]
        rw [add_comm y x₀]
        unfold indicatorC
        by_cases h1 : x₀ + y ∈ A <;> by_cases h2 : x₀ + y ∈ W.carrier <;>
          simp [htr, h1, h2]
      simp_rw [hterm0]
      have hs0 : (∑ x : Fin 3 → (Fin n → ZMod 2),
          indicatorC (A ∩ W.carrier) (x₀ + x 0) * indicatorC (A ∩ W.carrier) (x₀ + x 1) *
          indicatorC (A ∩ W.carrier) (x₀ + x 2) * indicatorC (A ∩ W.carrier) (x₀ + (x 0 + x 1)) *
          indicatorC (A ∩ W.carrier) (x₀ + (x 0 + x 2)) *
          indicatorC (A ∩ W.carrier) (x₀ + (x 1 + x 2)) *
          indicatorC (A ∩ W.carrier) (x₀ + (x 0 + x 1 + x 2))) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have hite := indicatorC_seven_prod_eq_ite (A ∩ W.carrier) x₀ x
          have hneg : ¬ (x₀ + x 0 ∈ A ∩ W.carrier ∧ x₀ + x 1 ∈ A ∩ W.carrier ∧
              x₀ + x 2 ∈ A ∩ W.carrier ∧ x₀ + x 0 + x 1 ∈ A ∩ W.carrier ∧
              x₀ + x 0 + x 2 ∈ A ∩ W.carrier ∧ x₀ + x 1 + x 2 ∈ A ∩ W.carrier ∧
              x₀ + x 0 + x 1 + x 2 ∈ A ∩ W.carrier) :=
            fun ⟨h0, h1, h2, h12, h13, h23, h123⟩ => hnone x h0 h1 h2 h12 h13 h23 h123
          rw [hite]
          simp only [hneg, ite_false, Complex.ofReal_zero]
      rw [hs0, zero_div]
    rw [hzero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨x, h0, h1, h2, h12, h13, h23, h123⟩ := hex
  exact ⟨x 0, x 1, x 2, h0, h1, h2, h12, h13, h23, h123,
    cube_three_vertices_sum x₀ (x 0) (x 1),
    fun q hq => quad_seven_point_recovery hq x₀ (x 0) (x 1) (x 2)⟩

end Cslib.BooleanAnalysis.QuadraticBogolyubov
