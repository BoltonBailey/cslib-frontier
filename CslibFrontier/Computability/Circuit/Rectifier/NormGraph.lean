/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Rectifier.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Norm.Defs
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivConst
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective norm graphs and `Ω(N^{2 - 1 / t})` monotone `OR`-circuit lower bounds

This module formalizes the explicit projective norm-graph construction
([AlonRonyaiSzabo1999], Section 4, Theorem 5; [KollarRonyaiSzabo1996], Theorem 3.3) and wires it
directly into the rectifier (`OR`-circuit) complexity framework of
`CslibFrontier.Computability.Circuit.Rectifier.Basic` and
`CslibFrontier.Foundations.Combinatorics.RectangleFreeMatrix`, establishing explicit unbounded-depth
monotone `OR`-circuit wire lower bounds of order `Ω_t(N^{2 - 1 / t})` for every integer `t ≥ 2`
(`s = t - 1 ≥ 1`). In particular, at `t = 4` (`s = 3`), this yields explicit `N × N` Boolean
matrices with `OR(A) = Ω(N^{7 / 4})`, strictly beating the `Ω(N^{5 / 3})` barrier of Brown's
`K_{3,3}`-free unit-sphere matrix (`CslibFrontier.Foundations.Combinatorics.BrownMatrix`,
[Brown1966]).

## Mathematical overview and Source→Lean mapping

1. **Kollár–Rónyai–Szabó algebraic root bound** (`card_prod_linear_system_le_factorial`;
   [KollarRonyaiSzabo1996], Theorem 3.3): over any field `F` and any `s : ℕ`, given
   `a : Fin s → Fin s → F` with each column `i ↦ a i j` injective and any `b : Fin s → F`, the
   common solution set of the `s` product-of-linear equations `∏ j, (x j - a i j) = b i`
   (`i : Fin s`) has cardinality at most `s!`.
   Our Lean proof is completely self-contained and algebraic over `AlgebraicClosure F`:
   - an elementary induction on `s` bounds the quotient `R / (g_1, ..., g_s)` by `s!` generators;
   - a pigeonhole valuation-ring argument (`iInf_valuationSubring_superset`) proves `R` is integral
     (hence finite) over `A = F'[g_1, ..., g_s]`;
   - a characteristic-uniform minimal-degree `pderiv` and diagonal-Jacobian argument (reusing
     `MvPolynomial.eq_C_of_pderiv_eq_zero`,
     `Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le`, and
     `Cslib.ForMathlib.MvPolynomial.pderiv_aeval`) proves `F'[Y_1, ..., Y_s] → A` is an
     isomorphism, so `A` is a UFD and integrally closed;
   - Nakayama's determinant trick (`Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul`)
     and Gauss's lemma (`minpoly.isIntegrallyClosed_eq_field_fractions`) give every `θ ∈ R` a monic
     annihilating polynomial over `A` of degree `≤ s!`;
   - multivariate Lagrange interpolation evaluates that polynomial at all points of `S` to bound
     `#S ≤ s!`.
2. **Finite-field norm-equation bound** (`card_norm_system_le_factorial`;
   [KollarRonyaiSzabo1996], Theorem 3.3): specializing `card_prod_linear_system_le_factorial` via
   `FiniteField.algebraMap_norm_eq_pow` and the Frobenius homomorphism `x ↦ x ^ (p ^ j)` in
   `GaloisField p s` (`s ≠ 0`), any `s` pairwise distinct shifts `u : Fin s → GaloisField p s` and
   targets `r : Fin s → ZMod p` admit at most `s!` solutions `y : GaloisField p s` to
   `∀ i, Algebra.norm (ZMod p) (y - u i) = r i`.
3. **Projective norm graph matrix** (`NormVertex`, `projectiveNormMatrix`,
   `card_normVertex`, `card_row_projectiveNormMatrix`, `boolMatrixWeight_projectiveNormMatrix`,
   `not_exists_allTrue_submatrix_projectiveNormMatrix`,
   `isRectangleFreeMatrix_projectiveNormMatrix`; [AlonRonyaiSzabo1999], Section 4, Theorem 5):
   - *Source→Lean mapping*: vertex set `L × Kˣ` with `K = ℤ/pℤ`, `L = GF(p^s)` (`s = t - 1 ≥ 1`)
     is modeled by `NormVertex p s` (`coord : GaloisField p s`, `unit : (ZMod p)ˣ`, cardinality
     `N = p ^ s * (p - 1)`); adjacency `N_{L/K}(a + b) = A · B` is modeled by the Boolean matrix
     `projectiveNormMatrix p s`.
   - Every row has exact weight `p ^ s - 1`, so
     `boolMatrixWeight (projectiveNormMatrix p s) = p ^ s * (p - 1) * (p ^ s - 1)`.
   - Eliminating the unit coordinate via the Möbius substitution `y = (a_0 + b)⁻¹` reduces any
     `(s + 1) × (s! + 1)` all-`true` submatrix to `s! + 1` solutions of `s` norm equations, proving
     `projectiveNormMatrix p s` has no `(s + 1) × (s! + 1)` all-`true` submatrix and hence is
     `(s! + 1)`-rectangle-free (`IsRectangleFreeMatrix (projectiveNormMatrix p s) (s! + 1)`).
4. **Unbounded-depth monotone `OR`-circuit wire lower bounds**
   (`weight_le_mul_orComplexity_projectiveNormMatrix`,
   `pow_card_normVertex_le_mul_orComplexity_projectiveNormMatrix`,
   `exists_gt_normGraph_orComplexity_lower_bound`,
   `exists_gt_normGraph_beats_five_thirds`), via the asymmetric Nechiporuk bound
   `boolMatrixWeight_le_mul_orComplexity_of_bipartiteFree` in
   `CslibFrontier.Computability.Circuit.Rectifier.Basic` ([JuknaSergeev2013], §3.3, Theorem 3.9,
   pp. 32–33; [Nechiporuk1970]):
   - For every prime `p` and `s ≥ 1` (`N = p ^ s * (p - 1)`),
     `N ^ (2 * s + 1) ≤ (2 * s * s!) ^ (s + 1) * orComplexity (projectiveNormMatrix p s) ^ (s + 1)`
     (that is, `OR(A) = Ω_s(N^{2 - 1 / (s + 1)})`).
   - At `s = 3` (`t = 4`), `projectiveNormMatrix p 3` has no `4 × 7` all-`true` submatrix, giving
     `boolMatrixWeight ≤ 18 * orComplexity` and `N ^ 7 ≤ 36 ^ 4 * orComplexity ^ 4`, i.e.,
     `OR(A) = Ω(N^{7 / 4})`. Infinitely often (`∀ M, ∃ n > M`), reindexing the `noncomputable`
     family `projectiveNormMatrix p 3` yields `n × n` matrices with
     `C * n ^ 5 < orComplexity A ^ 3`, strictly beating Brown's `Ω(n^{5/3})` exponent.

## Main definitions

* `Cslib.Circuits.NormVertex`: vertex `(coord, unit) ∈ GaloisField p s × (ZMod p)ˣ` of the
  projective norm graph.
* `Cslib.Circuits.projectiveNormMatrix`: Boolean adjacency matrix of the projective norm graph
  over `GaloisField p s × (ZMod p)ˣ`.

## Main results

* `Cslib.Circuits.card_prod_linear_system_le_factorial`: Kollár–Rónyai–Szabó bound `#S ≤ s!` on
  common zeros of `∏ j, (x j - a i j) = b i` over any field.
* `Cslib.Circuits.card_norm_system_le_factorial`: finite-field norm-system root bound `#S ≤ s!`
  in `GaloisField p s`.
* `Cslib.Circuits.card_normVertex`, `Cslib.Circuits.card_row_projectiveNormMatrix`,
  `Cslib.Circuits.boolMatrixWeight_projectiveNormMatrix`: exact vertex count `p ^ s * (p - 1)`,
  row weight `p ^ s - 1`, and weight `p ^ s * (p - 1) * (p ^ s - 1)`.
* `Cslib.Circuits.not_exists_allTrue_submatrix_projectiveNormMatrix`,
  `Cslib.Circuits.isRectangleFreeMatrix_projectiveNormMatrix`: `(s + 1, s! + 1)`-freeness and
  `(s! + 1)`-rectangle-freeness of `projectiveNormMatrix p s`.
* `Cslib.Circuits.weight_le_mul_orComplexity_projectiveNormMatrix`,
  `Cslib.Circuits.pow_card_normVertex_le_mul_orComplexity_projectiveNormMatrix`,
  `Cslib.Circuits.exists_gt_normGraph_orComplexity_lower_bound`,
  `Cslib.Circuits.exists_gt_normGraph_beats_five_thirds`: `Ω_t(N^{2 - 1 / t})` unbounded-depth
  monotone `OR`-circuit wire lower bounds, beating `Ω(N^{5 / 3})` at `t = 4`.

## References

* [N. Alon, L. Rónyai, T. Szabó, *Norm-Graphs: Variations and Applications*][AlonRonyaiSzabo1999],
  Section 4, Theorem 5
* [W. G. Brown, *On graphs that do not contain a Thomsen graph*][Brown1966]
* [S. Jukna, I. Sergeev, *Complexity of linear Boolean operators*][JuknaSergeev2013], §3.3,
  Theorem 3.9, pp. 32–33
* [J. Kollár, L. Rónyai, T. Szabó, *Norm-Graphs and Bipartite Turán
  Numbers*][KollarRonyaiSzabo1996], Theorem 3.3
* [E. I. Nechiporuk, *On the topological principles of self-correction*][Nechiporuk1970]
-/

public section

namespace Cslib.Circuits

open Finset Function

/-! ### Section 1: Kollár–Rónyai–Szabó algebraic root bound (`≤ s!`) -/

section KollarRonyaiSzaboAlgebra

open MvPolynomial

/-- The `i`-th product-of-linear-factors polynomial `∏ j, (X j - C (a i j))`. -/
private noncomputable def prodLinearPoly {F : Type*} [CommRing F] {s : ℕ}
    (a : Fin s → Fin s → F) (i : Fin s) : MvPolynomial (Fin s) F :=
  ∏ j : Fin s, (X j - C (a i j))

/-- Step 2a helper: combining spanning families modulo `J ⊔ (u)` and `J ⊔ (v)` gives a spanning
family modulo `J ⊔ (u * v)`. -/
private theorem exists_span_mod_sup_mul {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {J : Ideal R} {u v : R} {p q : ℕ}
    {e : Fin p → R} (he : ∀ r : R, ∃ c : Fin p → F,
      r - ∑ k, algebraMap F R (c k) * e k ∈ J ⊔ Ideal.span {u})
    {f : Fin q → R} (hf : ∀ r : R, ∃ c : Fin q → F,
      r - ∑ k, algebraMap F R (c k) * f k ∈ J ⊔ Ideal.span {v}) :
    ∃ g : Fin (q + p) → R, ∀ r : R, ∃ c : Fin (q + p) → F,
      r - ∑ k, algebraMap F R (c k) * g k ∈ J ⊔ Ideal.span {u * v} := by
  refine ⟨Fin.append f (fun k => v * e k), fun r => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hf r
  rw [Submodule.mem_sup] at hc₁
  obtain ⟨j₁, hj₁, y₁, hy₁, hr₁⟩ := hc₁
  rw [Ideal.mem_span_singleton] at hy₁
  obtain ⟨t, rfl⟩ := hy₁
  obtain ⟨c₂, hc₂⟩ := he t
  rw [Submodule.mem_sup] at hc₂
  obtain ⟨j₂, hj₂, y₂, hy₂, hr₂⟩ := hc₂
  rw [Ideal.mem_span_singleton] at hy₂
  obtain ⟨w, rfl⟩ := hy₂
  refine ⟨Fin.append c₁ c₂, ?_⟩
  have hsum : ∑ k : Fin (q + p),
      algebraMap F R (Fin.append c₁ c₂ k) * Fin.append f (fun k => v * e k) k =
      (∑ k : Fin q, algebraMap F R (c₁ k) * f k) +
        v * ∑ k : Fin p, algebraMap F R (c₂ k) * e k := by
    sum_ring [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hsub : r - ∑ k : Fin (q + p),
      algebraMap F R (Fin.append c₁ c₂ k) * Fin.append f (fun k => v * e k) k =
      (j₁ + v * j₂) + (u * v) * w := by
    rw [hsum]
    have h1 : r = (∑ k, algebraMap F R (c₁ k) * f k) + j₁ + v * t := by
      have := eq_add_of_sub_eq hr₁.symm
      rw [this]
      ring
    have h2 : t = (∑ k, algebraMap F R (c₂ k) * e k) + j₂ + u * w := by
      have := eq_add_of_sub_eq hr₂.symm
      rw [this]
      ring
    rw [h1, h2]
    ring
  rw [hsub]
  refine Submodule.add_mem_sup (J.add_mem hj₁ (J.mul_mem_left v hj₂)) ?_
  exact Ideal.mem_span_singleton.mpr ⟨w, rfl⟩

/-- Step 2a helper: product over a `Fin m` of factors whose quotients each have `≤ K` generators
yields a quotient with `≤ m * K` generators. -/
private theorem exists_span_mod_sup_fin_prod {F R : Type*} [CommRing F] [CommRing R] [Algebra F R]
    {J : Ideal R} {m K : ℕ} (h : Fin m → R)
    (hh : ∀ j : Fin m, ∃ (d : ℕ) (e : Fin d → R), d ≤ K ∧
      ∀ r : R, ∃ c : Fin d → F, r - ∑ k, algebraMap F R (c k) * e k ∈ J ⊔ Ideal.span {h j}) :
    ∃ (d : ℕ) (e : Fin d → R), d ≤ m * K ∧
      ∀ r : R, ∃ c : Fin d → F,
        r - ∑ k, algebraMap F R (c k) * e k ∈ J ⊔ Ideal.span {∏ j : Fin m, h j} := by
  induction m with
  | zero =>
    refine ⟨0, Fin.elim0, by simp, fun r => ⟨Fin.elim0, ?_⟩⟩
    simp only [Finset.univ_eq_empty, sum_empty, sub_zero, prod_empty, Ideal.span_singleton_one,
      sup_top_eq]
    trivial
  | succ m ih =>
    obtain ⟨d₁, e₁, hd₁, he₁⟩ := ih (fun j => h j.castSucc) (fun j => hh j.castSucc)
    obtain ⟨d₂, e₂, hd₂, he₂⟩ := hh (Fin.last m)
    obtain ⟨g, hg⟩ := exists_span_mod_sup_mul he₁ he₂
    refine ⟨d₂ + d₁, g, ?_, ?_⟩
    · calc d₂ + d₁ ≤ K + m * K := Nat.add_le_add hd₂ hd₁
        _ = (m + 1) * K := by ring
    · intro r
      obtain ⟨c, hc⟩ := hg r
      refine ⟨c, ?_⟩
      rwa [Fin.prod_univ_castSucc]

/-- Applying `(finSuccEquiv F s).symm` to `Polynomial.C p` equals `rename Fin.succ p`. -/
private theorem finSuccEquiv_symm_C_eq {F : Type*} [CommRing F] {s : ℕ}
    (p : MvPolynomial (Fin s) F) :
    (finSuccEquiv F s).symm (Polynomial.C p) = rename Fin.succ p := by
  apply (finSuccEquiv F s).injective
  rw [AlgEquiv.apply_symm_apply]
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [rename_C, finSuccEquiv_apply]
    simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, rename_X, map_mul, finSuccEquiv_X_succ, ← hp]

/-- Evaluating variable `0` at `c` kills `X 0 - C c` and has kernel generated by `X 0 - C c`. -/
private theorem sub_rename_succ_eval_zero_mem_span {F : Type*} [CommRing F] {s : ℕ}
    (c : F) (r : MvPolynomial (Fin (s + 1)) F) :
    r - rename Fin.succ (Polynomial.eval (C c) (finSuccEquiv F s r)) ∈
      Ideal.span {X (0 : Fin (s + 1)) - C c} := by
  set p : Polynomial (MvPolynomial (Fin s) F) := finSuccEquiv F s r
  have hroot : Polynomial.IsRoot (p - Polynomial.C (Polynomial.eval (C c) p)) (C c) := by
    simp [Polynomial.IsRoot]
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hmap := congrArg (finSuccEquiv F s).symm hq
  simp only [map_sub, map_mul] at hmap
  have hp_inv : (finSuccEquiv F s).symm p = r := (finSuccEquiv F s).symm_apply_apply r
  have hC : (finSuccEquiv F s).symm (Polynomial.C (Polynomial.eval (C c) p)) =
      rename Fin.succ (Polynomial.eval (C c) p) := finSuccEquiv_symm_C_eq _
  have hX : (finSuccEquiv F s).symm Polynomial.X = X (0 : Fin (s + 1)) := by
    rw [← finSuccEquiv_X_zero (R := F) (n := s), AlgEquiv.symm_apply_apply]
  have hCc : (finSuccEquiv F s).symm (Polynomial.C (C c)) = C c := by
    rw [finSuccEquiv_symm_C_eq, rename_C]
  rw [hp_inv, hC, hX, hCc] at hmap
  exact Ideal.mem_span_singleton.mpr ⟨(finSuccEquiv F s).symm q, hmap⟩

/-- Lifting the `s`-variable ideal `Ideal.span (range (prodLinearPoly a'))` via swapping variable
`j` to position `0` lands inside `J ⊔ Ideal.span {X j - C (a (Fin.last s) j)}`. -/
private theorem lift_prodLinearPoly_mem_sup {F : Type*} [Field F] {s : ℕ}
    (a : Fin (s + 1) → Fin (s + 1) → F)
    (ha : ∀ j : Fin (s + 1), Function.Injective (fun i => a i j)) (j : Fin (s + 1)) :
    let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 j
    let a' : Fin s → Fin s → F := fun i k => a i.castSucc (σ k.succ)
    let lift : MvPolynomial (Fin s) F →ₐ[F] MvPolynomial (Fin (s + 1)) F :=
      (rename σ.symm).comp (rename Fin.succ)
    let J : Ideal (MvPolynomial (Fin (s + 1)) F) :=
      Ideal.span (Set.range fun i : Fin s => prodLinearPoly a i.castSucc)
    ∀ y ∈ Ideal.span (Set.range (prodLinearPoly a')),
      lift y ∈ J ⊔ Ideal.span {X j - C (a (Fin.last s) j)} := by
  intro σ a' lift J y hy
  refine Submodule.span_induction
    (p := fun y _ => lift y ∈ J ⊔ Ideal.span {X j - C (a (Fin.last s) j)})
    ?_ (by
      rw [map_zero]
      exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by
      rw [map_add]
      exact Submodule.add_mem _ hx hy)
    (fun p _ _ hq => by
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ (lift p) hq) hy
  rintro _ ⟨i, rfl⟩
  have hne : a (Fin.last s) j - a i.castSucc j ≠ 0 :=
    sub_ne_zero.mpr fun heq => Fin.castSucc_ne_last i (ha j heq).symm
  have hprod_eq : prodLinearPoly a i.castSucc =
      (X j - C (a i.castSucc j)) * lift (prodLinearPoly a' i) := by
    unfold prodLinearPoly
    rw [← Fintype.prod_equiv σ (fun l => X (σ l) - C (a i.castSucc (σ l)))
      (fun l => X l - C (a i.castSucc l)) (fun _ => rfl), Fin.prod_univ_succ]
    have hσ0 : σ 0 = j := by simp [σ]
    rw [hσ0]
    congr 1
    simp only [lift, AlgHom.coe_comp, Function.comp_apply, map_prod, map_sub, rename_X, rename_C]
    refine prod_congr rfl fun k _ => ?_
    have hσinv : σ.symm = σ := Equiv.symm_swap 0 j
    simp [a', hσinv]
  have hlin : X j - C (a i.castSucc j) =
      (X j - C (a (Fin.last s) j)) + C (a (Fin.last s) j - a i.castSucc j) := by
    rw [map_sub]
    ring
  have hrew : C (a (Fin.last s) j - a i.castSucc j) * lift (prodLinearPoly a' i) =
      prodLinearPoly a i.castSucc -
        (X j - C (a (Fin.last s) j)) * lift (prodLinearPoly a' i) := by
    rw [hprod_eq, hlin]
    ring
  have hmem_mul : C (a (Fin.last s) j - a i.castSucc j) * lift (prodLinearPoly a' i) ∈
      J ⊔ Ideal.span {X j - C (a (Fin.last s) j)} := by
    rw [hrew]
    refine Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)) ?_
    exact Submodule.mem_sup_right
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
  have hscaled := Ideal.mul_mem_left _ (C (a (Fin.last s) j - a i.castSucc j)⁻¹) hmem_mul
  simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] using hscaled

/-- Single linear-factor reduction step for `exists_span_mod_prodLinearPoly`: given an `s`-variable
spanning family for the projected parameters, lifts it modulo `J ⊔ span {X j - C (a (last s) j)}`.
-/
private theorem exists_span_mod_prodLinearPoly_factor {F : Type*} [Field F] {s : ℕ}
    (a : Fin (s + 1) → Fin (s + 1) → F)
    (ha : ∀ j : Fin (s + 1), Function.Injective (fun i => a i j))
    (j : Fin (s + 1))
    (ih : ∀ a' : Fin s → Fin s → F,
      (∀ k : Fin s, Function.Injective (fun i => a' i k)) →
      ∃ (d : ℕ) (e : Fin d → MvPolynomial (Fin s) F), d ≤ s.factorial ∧
        ∀ r : MvPolynomial (Fin s) F, ∃ c : Fin d → F,
          r - ∑ k, C (c k) * e k ∈ Ideal.span (Set.range (prodLinearPoly a'))) :
    let J : Ideal (MvPolynomial (Fin (s + 1)) F) :=
      Ideal.span (Set.range fun i : Fin s => prodLinearPoly a i.castSucc)
    ∃ (d : ℕ) (e : Fin d → MvPolynomial (Fin (s + 1)) F), d ≤ s.factorial ∧
      ∀ r : MvPolynomial (Fin (s + 1)) F, ∃ c : Fin d → F,
        r - ∑ k, C (c k) * e k ∈ J ⊔ Ideal.span {X j - C (a (Fin.last s) j)} := by
  intro J
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 j
  let a' : Fin s → Fin s → F := fun i k => a i.castSucc (σ k.succ)
  have ha' : ∀ k : Fin s, Function.Injective (fun i => a' i k) := fun k i₁ i₂ h =>
    Fin.castSucc_injective s (ha (σ k.succ) h)
  obtain ⟨d, e, hd, he⟩ := ih a' ha'
  let ψ : MvPolynomial (Fin (s + 1)) F → MvPolynomial (Fin s) F :=
    fun r => Polynomial.eval (C (a (Fin.last s) j)) (finSuccEquiv F s (rename σ r))
  let lift : MvPolynomial (Fin s) F →ₐ[F] MvPolynomial (Fin (s + 1)) F :=
    (rename σ.symm).comp (rename Fin.succ)
  refine ⟨d, fun k => lift (e k), hd, fun r => ?_⟩
  obtain ⟨c, hc⟩ := he (ψ r)
  refine ⟨c, ?_⟩
  have hsub1 : r - lift (ψ r) ∈ Ideal.span {X j - C (a (Fin.last s) j)} := by
    have h0 := sub_rename_succ_eval_zero_mem_span (a (Fin.last s) j) (rename σ r)
    rw [Ideal.mem_span_singleton] at h0 ⊢
    obtain ⟨q, hq⟩ := h0
    refine ⟨rename σ.symm q, ?_⟩
    have hmap := congrArg (rename σ.symm) hq
    rw [map_sub, map_mul, map_sub, rename_X, rename_C, rename_rename, Equiv.symm_comp_self,
      rename_id_apply] at hmap
    have hσ0 : σ.symm 0 = j := by simp [σ]
    rwa [hσ0] at hmap
  have hdecomp : r - ∑ k, C (c k) * lift (e k) =
      (r - lift (ψ r)) + lift (ψ r - ∑ k, C (c k) * e k) := by
    simp only [lift, AlgHom.coe_comp, Function.comp_apply, map_sub, map_sum, map_mul, rename_C]
    ring
  rw [hdecomp]
  exact Submodule.add_mem _ (Submodule.mem_sup_right hsub1)
    (lift_prodLinearPoly_mem_sup a ha j _ hc)

/-- Step 2a: the quotient `MvPolynomial (Fin s) F / (g_0, ..., g_{s-1})` is spanned over `F` by at
most `s!` elements. -/
private theorem exists_span_mod_prodLinearPoly {F : Type*} [Field F] :
    ∀ {s : ℕ} (a : Fin s → Fin s → F),
      (∀ j : Fin s, Function.Injective (fun i => a i j)) →
      ∃ (d : ℕ) (e : Fin d → MvPolynomial (Fin s) F), d ≤ s.factorial ∧
        ∀ r : MvPolynomial (Fin s) F, ∃ c : Fin d → F,
          r - ∑ k, C (c k) * e k ∈ Ideal.span (Set.range (prodLinearPoly a)) := by
  intro s
  induction s with
  | zero =>
    intro a _
    refine ⟨1, fun _ => 1, by simp, fun r => ⟨fun _ => r.coeff 0, ?_⟩⟩
    have hr : r = C (r.coeff 0) := by
      ext m
      have hm : m = 0 := by
        ext i
        exact Fin.elim0 i
      subst hm
      simp
    simp only [Finset.univ_unique, Fin.default_eq_zero, sum_singleton, mul_one]
    rw [← hr, sub_self]
    exact Ideal.zero_mem _
  | succ s ih =>
    intro a ha
    let J : Ideal (MvPolynomial (Fin (s + 1)) F) :=
      Ideal.span (Set.range fun i : Fin s => prodLinearPoly a i.castSucc)
    have hsplit : Ideal.span (Set.range (prodLinearPoly a)) =
        J ⊔ Ideal.span {prodLinearPoly a (Fin.last s)} := by
      rw [← Ideal.span_union]
      congr 1
      ext p
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        exact Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i
      · rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, rfl⟩
        · exact ⟨Fin.last s, rfl⟩
    rw [hsplit]
    simpa only [Nat.factorial_succ, prodLinearPoly, algebraMap_eq] using
      exists_span_mod_sup_fin_prod (J := J) (K := s.factorial)
        (fun j : Fin (s + 1) => X j - C (a (Fin.last s) j))
        (fun j => exists_span_mod_prodLinearPoly_factor a ha j ih)

/-- If a valuation subring `V` of `FractionRing (MvPolynomial (Fin s) F)` contains all constants,
every nonzero constant has valuation `1`. -/
private theorem valuation_C_eq_one_of_mem {F : Type*} [Field F] {s : ℕ}
    (V : ValuationSubring (FractionRing (MvPolynomial (Fin s) F)))
    (hC_mem : ∀ c : F, algebraMap (MvPolynomial (Fin s) F) _ (C c) ∈ V)
    {c : F} (hc : c ≠ 0) :
    V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C c)) = 1 := by
  have hle : ∀ d : F, V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C d)) ≤ 1 := fun d =>
    (ValuationSubring.valuation_le_one_iff V _).mpr (hC_mem d)
  apply le_antisymm (hle c)
  have hmul : V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C c)) *
      V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C c⁻¹)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
  by_contra hlt
  push Not at hlt
  have hlt1 : V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C c)) *
      V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C c⁻¹)) < 1 := by
    calc V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C c)) *
          V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C c⁻¹))
        ≤ V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C c)) * 1 :=
          mul_le_mul_right (hle c⁻¹) _
      _ = V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (C c)) := mul_one _
      _ < 1 := hlt
  exact (ne_of_lt hlt1) hmul

/-- For a fixed coordinate `j`, at most one index `i` can have `v (X j - a i j) < 1` when column `j`
of `a` is injective and `V` contains all constants. -/
private theorem card_small_val_le_one {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j))
    (V : ValuationSubring (FractionRing (MvPolynomial (Fin s) F)))
    (hC_mem : ∀ c : F, algebraMap (MvPolynomial (Fin s) F) _ (C c) ∈ V) (j : Fin s) :
    #(univ.filter fun i : Fin s =>
      V.valuation (algebraMap (MvPolynomial (Fin s) F) _ (X j) -
        algebraMap (MvPolynomial (Fin s) F) _ (C (a i j))) < 1) ≤ 1 := by
  let ι := algebraMap (MvPolynomial (Fin s) F) (FractionRing (MvPolynomial (Fin s) F))
  refine card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => ?_
  by_contra hne
  have h1 : V.valuation (ι (X j) - ι (C (a i₁ j))) < 1 := (mem_filter.mp hi₁).2
  have h2 : V.valuation (ι (X j) - ι (C (a i₂ j))) < 1 := (mem_filter.mp hi₂).2
  have hdiff_ne : a i₂ j - a i₁ j ≠ 0 := sub_ne_zero.mpr fun h => hne (ha j h).symm
  have hdiff_eq : ι (C (a i₂ j - a i₁ j)) =
      (ι (X j) - ι (C (a i₁ j))) - (ι (X j) - ι (C (a i₂ j))) := by
    rw [map_sub, map_sub]
    ring
  have hlt1 : V.valuation (ι (C (a i₂ j - a i₁ j))) < 1 := by
    rw [hdiff_eq]
    exact (Valuation.map_sub V.valuation _ _).trans_lt (max_lt h1 h2)
  exact (ne_of_lt hlt1) (valuation_C_eq_one_of_mem V hC_mem hdiff_ne)

/-- Pigeonhole valuation-subring step: any valuation subring of `FractionRing (MvPolynomial ...)`
containing all constants and all `prodLinearPoly a i` must contain every coordinate `X j`. -/
private theorem valuation_X_mem_of_prodLinearPoly_mem {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j))
    (V : ValuationSubring (FractionRing (MvPolynomial (Fin s) F)))
    (hC_mem : ∀ c : F, algebraMap (MvPolynomial (Fin s) F) _ (C c) ∈ V)
    (hG_mem : ∀ i : Fin s, algebraMap (MvPolynomial (Fin s) F) _ (prodLinearPoly a i) ∈ V)
    (j : Fin s) :
    algebraMap (MvPolynomial (Fin s) F) _ (X j) ∈ V.toSubring := by
  classical
  let ι := algebraMap (MvPolynomial (Fin s) F) (FractionRing (MvPolynomial (Fin s) F))
  set v := V.valuation
  have hC_val_le : ∀ c : F, v (ι (C c)) ≤ 1 := fun c =>
    (ValuationSubring.valuation_le_one_iff V _).mpr (hC_mem c)
  by_contra hj_not
  set bad : Finset (Fin s) := univ.filter fun k => ι (X k) ∉ V.toSubring
  have hbad_ne : bad.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ j, hj_not⟩⟩
  have hbad_gt : ∀ k ∈ bad, ∀ i : Fin s, 1 < v (ι (X k) - ι (C (a i k))) := by
    intro k hk i
    have hgt : 1 < v (ι (X k)) :=
      lt_of_not_ge (mt (ValuationSubring.valuation_le_one_iff V _).mp (mem_filter.mp hk).2)
    have heq : v (ι (X k) - ι (C (a i k))) = v (ι (X k)) :=
      Valuation.map_sub_eq_of_lt_left v ((hC_val_le (a i k)).trans_lt hgt)
    rwa [heq]
  let smallFor (k : Fin s) : Finset (Fin s) :=
    univ.filter fun i => v (ι (X k) - ι (C (a i k))) < 1
  set covered : Finset (Fin s) := (univ \ bad).biUnion smallFor
  have hcov_lt : #covered < s := by
    have hbad_le : #bad ≤ s := by simpa [Fintype.card_fin] using card_le_univ bad
    have hbad_pos : 0 < #bad := hbad_ne.card_pos
    calc #covered ≤ ∑ k ∈ univ \ bad, #(smallFor k) := card_biUnion_le
      _ ≤ ∑ _k ∈ univ \ bad, 1 := sum_le_sum fun k _ => card_small_val_le_one a ha V hC_mem k
      _ = #(univ \ bad) := by simp
      _ = s - #bad := by rw [card_sdiff_of_subset (subset_univ bad), card_univ, Fintype.card_fin]
      _ < s := by omega
  have hcompl_ne : (univ \ covered).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ covered), card_univ, Fintype.card_fin]
    omega
  obtain ⟨i₀, hi₀_mem⟩ := hcompl_ne
  have hgood_ge : ∀ k ∈ univ \ bad, 1 ≤ v (ι (X k) - ι (C (a i₀ k))) := by
    intro k hk
    by_contra hlt
    push Not at hlt
    exact (mem_sdiff.mp hi₀_mem).2 (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩)
  have hprod_gt : 1 < v (ι (prodLinearPoly a i₀)) := by
    have hmap : v (ι (prodLinearPoly a i₀)) = ∏ k : Fin s, v (ι (X k) - ι (C (a i₀ k))) := by
      simp only [prodLinearPoly, map_prod, map_sub]
    rw [hmap, ← prod_sdiff (subset_univ bad)]
    have h1 : 1 ≤ ∏ k ∈ univ \ bad, v (ι (X k) - ι (C (a i₀ k))) :=
      one_le_prod fun k hk => hgood_ge k hk
    obtain ⟨k₀, hk₀⟩ := hbad_ne
    have h2 : 1 < ∏ k ∈ bad, v (ι (X k) - ι (C (a i₀ k))) := by
      rw [← mul_prod_erase _ _ hk₀]
      have hge : 1 ≤ ∏ k ∈ bad.erase k₀, v (ι (X k) - ι (C (a i₀ k))) :=
        one_le_prod fun k hk => (hbad_gt k (mem_of_mem_erase hk) i₀).le
      exact lt_of_lt_of_le (hbad_gt k₀ hk₀ i₀) (le_mul_of_one_le_right' hge)
    exact lt_of_lt_of_le h2 (le_mul_of_one_le_left' h1)
  exact not_lt_of_ge ((ValuationSubring.valuation_le_one_iff V _).mpr (hG_mem i₀)) hprod_gt

/-- Lifting an integral relation in `FractionRing R` over `Subring.closure Sgen` back to a
subalgebra `A ≤ R` whenever `Subring.closure Sgen` lies in the image of `A`. -/
private theorem isIntegral_of_isIntegral_fractionRing_closure {F R : Type*} [CommRing F]
    [CommRing R] [Algebra F R] (A : Subalgebra F R) (Sgen : Set (FractionRing R))
    (hsub : Subring.closure Sgen ≤ ((algebraMap R (FractionRing R)).comp A.val.toRingHom).range)
    {x : R} (hx : IsIntegral (Subring.closure Sgen) (algebraMap R (FractionRing R) x)) :
    IsIntegral A x := by
  let ι : R →+* FractionRing R := algebraMap R (FractionRing R)
  obtain ⟨q, hq_monic, hq_eval⟩ := hx
  have hlift : ∀ n : ℕ, ∃ y : A, ι y.val = (q.coeff n : FractionRing R) := fun n =>
    hsub (q.coeff n).property
  choose coeffA hcoeffA using hlift
  let qA : Polynomial A :=
    Polynomial.X ^ q.natDegree + ∑ n ∈ range q.natDegree, Polynomial.C (coeffA n) * Polynomial.X ^ n
  have hqA_monic : qA.Monic := Polynomial.monic_X_pow_add (by nat_degree)
  refine ⟨qA, hqA_monic, ?_⟩
  apply IsFractionRing.injective R (FractionRing R)
  rw [map_zero]
  have hq_decomp : q = Polynomial.X ^ q.natDegree +
      ∑ n ∈ range q.natDegree, Polynomial.C (q.coeff n) * Polynomial.X ^ n := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow q]
    rw [sum_range_succ, hq_monic.coeff_natDegree, map_one, one_mul, add_comm]
  let evE : Polynomial (Subring.closure Sgen) →+* FractionRing R :=
    Polynomial.eval₂RingHom (algebraMap (Subring.closure Sgen) (FractionRing R)) (ι x)
  let evA : Polynomial A →+* R := Polynomial.eval₂RingHom (algebraMap A R) x
  have hmap : ι (evA qA) = evE q := by
    conv_rhs => rw [hq_decomp]
    simp only [qA, map_add, map_pow, map_sum, map_mul]
    rw [show evA Polynomial.X = x from Polynomial.eval₂_X _ _,
      show evE Polynomial.X = ι x from Polynomial.eval₂_X _ _]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [show evA (Polynomial.C (coeffA n)) = (coeffA n).val from Polynomial.eval₂_C _ _,
      show evE (Polynomial.C (q.coeff n)) = (q.coeff n : FractionRing R) from
        Polynomial.eval₂_C _ _,
      hcoeffA n]
  change ι (evA qA) = 0
  rw [hmap]
  exact hq_eval

/-- Step 2b: every coordinate `X j` is integral over the subalgebra generated by `prodLinearPoly a`,
proved via the valuation-subring intersection characterization of integral closure. -/
private theorem isIntegral_X_over_range_prodLinearPoly {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j)) :
    ∀ j : Fin s,
      IsIntegral (MvPolynomial.aeval (R := F) (prodLinearPoly a)).range
        (X j : MvPolynomial (Fin s) F) := by
  let R := MvPolynomial (Fin s) F
  let E := FractionRing R
  let ι : R →+* E := algebraMap R E
  let φ : R →ₐ[F] R := MvPolynomial.aeval (prodLinearPoly a)
  let A : Subalgebra F R := φ.range
  let Sgen : Set E := Set.range (ι.comp C) ∪ Set.range (fun i => ι (prodLinearPoly a i))
  have hclosure_sub : Subring.closure Sgen ≤ (ι.comp A.val.toRingHom).range := by
    rw [Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨C c, ⟨C c, aeval_C (prodLinearPoly a) c⟩⟩, rfl⟩
    · exact ⟨⟨prodLinearPoly a i, ⟨X i, aeval_X (prodLinearPoly a) i⟩⟩, rfl⟩
  intro j
  have hmem_inf : ι (X j) ∈ ⨅ V : {V : ValuationSubring E // Sgen ⊆ V.toSubring}, V.val.toSubring :=
    Subring.mem_iInf.mpr fun V => valuation_X_mem_of_prodLinearPoly_mem a ha V.val
      (fun c => V.property (Or.inl ⟨c, rfl⟩)) (fun i => V.property (Or.inr ⟨i, rfl⟩)) j
  rw [iInf_valuationSubring_superset] at hmem_inf
  exact isIntegral_of_isIntegral_fractionRing_closure A Sgen hclosure_sub hmem_inf

/-- Derivative of a finite product in `MvPolynomial`. -/
private theorem pderiv_prod_linear {F : Type*} [CommRing F] {s : ℕ}
    (a : Fin s → Fin s → F) (i j : Fin s) :
    pderiv j (prodLinearPoly a i) = ∏ k ∈ univ.erase j, (X k - C (a i k)) := by
  unfold prodLinearPoly
  rw [← mul_prod_erase _ _ (mem_univ j), pderiv_mul]
  have h1 : pderiv j (X j - C (a i j)) = 1 := by simp
  have h2 : pderiv j (∏ k ∈ univ.erase j, (X k - C (a i k))) = 0 := by
    have hprod_zero : ∀ (t : Finset (Fin s)),
        (∀ k ∈ t, k ≠ j) → pderiv j (∏ k ∈ t, (X k - C (a i k))) = 0 := by
      intro t ht
      induction t using Finset.induction_on with
      | empty => simp
      | insert k t hkt ih =>
        rw [prod_insert hkt, pderiv_mul, ih fun l hl => ht l (mem_insert_of_mem hl)]
        have hk_ne : k ≠ j := ht k (mem_insert_self k t)
        simp [pderiv_X_of_ne hk_ne]
    exact hprod_zero (univ.erase j) fun k hk => ne_of_mem_erase hk
  rw [h1, h2, one_mul, mul_zero, add_zero]

/-- If `pderiv i P = 0` for all `i` over an algebraically closed field of prime characteristic `p`,
then `P` is a `p`-th power `Q ^ p`. -/
private theorem exists_pow_char_eq_of_pderiv_eq_zero {F : Type*} [Field F] [IsAlgClosed F]
    {s p : ℕ} [Fact p.Prime] [CharP F p] (P : MvPolynomial (Fin s) F)
    (hder : ∀ i : Fin s, pderiv i P = 0) :
    ∃ Q : MvPolynomial (Fin s) F, Q ^ p = P := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hdvd : ∀ m ∈ P.support, ∀ i : Fin s, p ∣ m i := by
    intro m hm i
    have h0 : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by
      rw [hder i]
      simp
    by_cases hmi : m i = 0
    · rw [hmi]
      exact dvd_zero p
    · have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext k
        by_cases hk : k = i
        · subst hk
          simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hk]
      rw [coeff_pderiv, hadd] at h0
      have hmi_eq : (m - Finsupp.single i 1 : Fin s →₀ ℕ) i + 1 = m i := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      have hmul : P.coeff m * ((m i : ℕ) : F) = 0 := by
        rw [← hmi_eq]
        simpa only [Nat.cast_add, Nat.cast_one] using h0
      have hnat : ((m i : ℕ) : F) = 0 := (mul_eq_zero.mp hmul).resolve_left (mem_support_iff.mp hm)
      exact (CharP.cast_eq_zero_iff F p (m i)).mp hnat
  have hroot : ∀ c : F, ∃ r : F, r ^ p = c := fun c => by
    have hdeg : (Polynomial.X ^ p - Polynomial.C c : Polynomial F).degree ≠ 0 := by
      have hnat : (Polynomial.X ^ p - Polynomial.C c : Polynomial F).natDegree = p := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow p
        · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
          exact hp_pos
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ p - Polynomial.C c) hdeg
    exact ⟨r, sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hr)⟩
  choose r hr using hroot
  let Q : MvPolynomial (Fin s) F :=
    ∑ m ∈ P.support, monomial (m.mapRange (· / p) (Nat.zero_div p)) (r (P.coeff m))
  refine ⟨Q, ?_⟩
  have : CharP (MvPolynomial (Fin s) F) p := inferInstance
  change frobenius (MvPolynomial (Fin s) F) p Q = P
  rw [map_sum]
  simp_rw [frobenius_def]
  conv_rhs => rw [P.as_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [monomial_pow, hr (P.coeff m)]
  refine congrArg (fun d => monomial d (P.coeff m)) ?_
  ext i
  change p * (m i / p) = m i
  exact Nat.mul_div_cancel' (hdvd m hm i)

/-- Over a field of prime characteristic `p`, taking a `p`-th root strictly lowers the total degree
of any polynomial of positive total degree. -/
private theorem totalDegree_lt_of_pow_char_eq {F : Type*} [Field F] {s p : ℕ}
    [Fact p.Prime] [CharP F p] {P Q : MvPolynomial (Fin s) F}
    (hQne : Q ≠ 0) (hQ : Q ^ p = P) (hdeg_pos : 0 < P.totalDegree) :
    Q.totalDegree < P.totalDegree := by
  classical
  have hp : p.Prime := Fact.out
  have hsupp : ∀ m ∈ Q.support, p • m ∈ (Q ^ p).support := by
    intro m hm
    have : CharP (MvPolynomial (Fin s) F) p := inferInstance
    have hQpow : Q ^ p = ∑ d ∈ Q.support, (monomial d (Q.coeff d)) ^ p := by
      conv_lhs => rw [Q.as_sum]
      simpa only [frobenius_def] using
        map_sum (frobenius (MvPolynomial (Fin s) F) p) (fun d => monomial d (Q.coeff d)) Q.support
    rw [mem_support_iff, hQpow, coeff_sum]
    have hsingle : ∀ d ∈ Q.support,
        ((monomial d (Q.coeff d)) ^ p).coeff (p • m) = if d = m then (Q.coeff m) ^ p else 0 := by
      intro d _
      rw [monomial_pow, coeff_monomial]
      by_cases hdm : d = m
      · subst hdm
        simp
      · have hne : p • d ≠ p • m := by
          intro heq
          apply hdm
          ext k
          have hk := DFunLike.congr_fun heq k
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hk
          exact Nat.eq_of_mul_eq_mul_left hp.pos hk
        simp [hne.symm, hdm]
    rw [sum_congr rfl hsingle, sum_ite_eq' Q.support m, ite_eq_left_iff.mpr fun h => (h hm).elim]
    exact pow_ne_zero _ (mem_support_iff.mp hm)
  have hmul : p * Q.totalDegree ≤ P.totalDegree := by
    rw [← hQ]
    obtain ⟨m, hm, hdeg_m⟩ := Finset.exists_mem_eq_sup Q.support
      (MvPolynomial.support_nonempty.mpr hQne) (fun d : Fin s →₀ ℕ => d.sum fun _ e => e)
    rw [totalDegree, hdeg_m]
    have hle := Finset.le_sup (f := fun d : Fin s →₀ ℕ => d.sum fun _ e => e) (hsupp m hm)
    have hsum_smul : (p • m).sum (fun _ e => e) = p * m.sum (fun _ e => e) := by
      rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
      have hsupp_eq : (p • m).support = m.support := by
        ext k
        simp only [Finsupp.mem_support_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          mul_ne_zero_iff, hp.ne_zero, ne_eq, not_false_eq_true, true_and]
      rw [hsupp_eq]
      refine sum_congr rfl fun k _ => ?_
      simp
    exact hsum_smul ▸ hle
  have h2 : 2 ≤ p := hp.two_le
  nlinarith

/-- The Jacobian matrix `(∂g_i / ∂X_j)` of `prodLinearPoly a` has nonzero determinant because its
evaluation at the diagonal point `x₀ k = a k k` is diagonal with nonzero entries. -/
private theorem det_jacobian_prodLinearPoly_ne_zero {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j)) :
    (Matrix.of fun i j : Fin s => pderiv j (prodLinearPoly a i)).det ≠ 0 := by
  intro hdet0
  let J : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) F) :=
    Matrix.of fun i j => pderiv j (prodLinearPoly a i)
  let ev₀ : MvPolynomial (Fin s) F →+* F := eval fun k => a k k
  have hdet_ev : (J.map ev₀).det = 0 := by
    change (ev₀.mapMatrix J).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  have hdiag : J.map ev₀ = Matrix.diagonal fun i => ∏ k ∈ univ.erase i, (a k k - a i k) := by
    ext i j
    simp only [Matrix.map_apply, J, Matrix.of_apply, pderiv_prod_linear, ev₀, map_prod, map_sub,
      eval_X, eval_C, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte]
      exact prod_eq_zero (mem_erase.mpr ⟨hij, mem_univ i⟩) (sub_self _)
  rw [hdiag, Matrix.det_diagonal] at hdet_ev
  have hprod_ne : (∏ i : Fin s, ∏ k ∈ univ.erase i, (a k k - a i k)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun k hk =>
      sub_ne_zero.mpr fun heq => (ne_of_mem_erase hk) (ha k heq)
  exact hprod_ne hdet_ev

/-- Step 2c: over an algebraically closed field `F`, `aeval (prodLinearPoly a)` is injective. -/
private theorem injective_aeval_prodLinearPoly {F : Type*} [Field F] [IsAlgClosed F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j)) :
    Function.Injective (MvPolynomial.aeval (R := F) (prodLinearPoly a)) := by
  by_contra hnot
  have hex : ∃ n : ℕ, ∃ P : MvPolynomial (Fin s) F,
      P ≠ 0 ∧ aeval (R := F) (prodLinearPoly a) P = 0 ∧ P.totalDegree = n := by
    rw [injective_iff_map_eq_zero] at hnot
    push Not at hnot
    obtain ⟨P, hP0, hPne⟩ := hnot
    exact ⟨P.totalDegree, P, hPne, hP0, rfl⟩
  classical
  set n₀ := Nat.find hex
  obtain ⟨P, hPne, hP0, hPdeg⟩ := Nat.find_spec hex
  have hmin : ∀ Q : MvPolynomial (Fin s) F,
      Q ≠ 0 → aeval (R := F) (prodLinearPoly a) Q = 0 → n₀ ≤ Q.totalDegree :=
    fun Q hQne hQ0 => Nat.find_min' hex ⟨Q, hQne, hQ0, rfl⟩
  have hdeg_pos : 0 < n₀ := by
    by_contra h0
    have hP_const : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
    rw [hP_const, aeval_C, algebraMap_eq] at hP0
    have hc0 : P.coeff 0 = 0 := C_injective (Fin s) F (by simpa using hP0)
    exact hPne (by rw [hP_const, hc0, map_zero])
  have hex_pderiv : ∃ i₀ : Fin s, pderiv i₀ P ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases eq_or_ne (ringChar F) 0 with hchar0 | hcharp
    · have : CharP F 0 := hchar0 ▸ ringChar.charP F
      have : CharZero F := CharP.charP_to_charZero F
      have hP_const : P = C (constantCoeff P) := MvPolynomial.eq_C_of_pderiv_eq_zero hall
      have hn0 : P.totalDegree = 0 := by rw [hP_const, totalDegree_C]
      omega
    · have hp_prime : (ringChar F).Prime :=
        (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hcharp
      have : Fact (ringChar F).Prime := ⟨hp_prime⟩
      have : CharP F (ringChar F) := ringChar.charP F
      obtain ⟨Q, hQ⟩ := exists_pow_char_eq_of_pderiv_eq_zero P hall
      have hQne : Q ≠ 0 := fun h => hPne (by rw [← hQ, h, zero_pow hp_prime.ne_zero])
      have hQ0 : aeval (R := F) (prodLinearPoly a) Q = 0 :=
        eq_zero_of_pow_eq_zero (n := ringChar F) (by rw [← map_pow, hQ, hP0])
      have hQdeg_lt : Q.totalDegree < n₀ := by
        have hPdeg' : P.totalDegree = n₀ := hPdeg
        rw [← hPdeg']
        exact totalDegree_lt_of_pow_char_eq hQne hQ (by omega)
      exact not_lt_of_ge (hmin Q hQne hQ0) hQdeg_lt
  obtain ⟨i₀, hi₀⟩ := hex_pderiv
  have hder_lt : (pderiv i₀ P).totalDegree < n₀ := by
    have hle := Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le P i₀
    omega
  have hv_ne : aeval (R := F) (prodLinearPoly a) (pderiv i₀ P) ≠ 0 := fun h0 =>
    not_lt_of_ge (hmin (pderiv i₀ P) hi₀ h0) hder_lt
  let J : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) F) :=
    Matrix.of fun i j => pderiv j (prodLinearPoly a i)
  let v : Fin s → MvPolynomial (Fin s) F :=
    fun i => aeval (R := F) (prodLinearPoly a) (pderiv i P)
  have hvJ : Matrix.vecMul v J = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, v, Pi.zero_apply]
    rw [← Cslib.ForMathlib.MvPolynomial.pderiv_aeval, hP0, map_zero]
  have hdet_mul : J.det * v i₀ = 0 := by
    have hmul : Matrix.vecMul (Matrix.vecMul v J) J.adjugate = 0 := by rw [hvJ, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul i₀
  exact det_jacobian_prodLinearPoly_ne_zero a ha ((mul_eq_zero.mp hdet_mul).resolve_right hv_ne)

/-- `MvPolynomial (Fin s) F` is a finite module over the subalgebra generated by
`prodLinearPoly a`. -/
private theorem moduleFinite_over_range_prodLinearPoly {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j)) :
    Module.Finite (MvPolynomial.aeval (R := F) (prodLinearPoly a)).range
      (MvPolynomial (Fin s) F) := by
  let R := MvPolynomial (Fin s) F
  let φ : R →ₐ[F] R := MvPolynomial.aeval (R := F) (prodLinearPoly a)
  let A : Subalgebra F R := φ.range
  have hadj_top : Algebra.adjoin A (Set.range (X : Fin s → R)) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    induction r using MvPolynomial.induction_on with
    | C c =>
      have hc : (C c : R) = algebraMap A R
          ⟨C c, ⟨C c, aeval_C (prodLinearPoly a) c⟩⟩ := rfl
      rw [hc]
      exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => exact Subalgebra.add_mem _ (hp trivial) (hq trivial)
    | mul_X p k hp => exact Subalgebra.mul_mem _ (hp trivial) (Algebra.subset_adjoin ⟨k, rfl⟩)
  have hfg : (Algebra.adjoin A (Set.range (X : Fin s → R))).toSubmodule.FG :=
    fg_adjoin_of_finite (Set.finite_range _) fun x hx => by
      rcases hx with ⟨j, rfl⟩
      exact isIntegral_X_over_range_prodLinearPoly a ha j
  have htop_sub : (Algebra.adjoin A (Set.range (X : Fin s → R))).toSubmodule =
      (⊤ : Submodule A R) := by
    rw [hadj_top]
    ext x
    simp
  rw [htop_sub] at hfg
  exact Module.finite_def.mpr hfg

/-- Translates the spanning family `e` modulo `Ideal.span (range (prodLinearPoly a))` into the
module decomposition `span A (range e) ⊔ (m₀ • ⊤) = ⊤`. -/
private theorem top_eq_span_sup_smul_prodLinearPoly {F : Type*} [Field F] {s d : ℕ}
    (a : Fin s → Fin s → F) (e : Fin d → MvPolynomial (Fin s) F)
    (he : ∀ r : MvPolynomial (Fin s) F, ∃ c : Fin d → F,
      r - ∑ k, C (c k) * e k ∈ Ideal.span (Set.range (prodLinearPoly a))) :
    let φ : MvPolynomial (Fin s) F →ₐ[F] MvPolynomial (Fin s) F :=
      MvPolynomial.aeval (R := F) (prodLinearPoly a)
    let A : Subalgebra F (MvPolynomial (Fin s) F) := φ.range
    let gA : Fin s → A := fun i => ⟨prodLinearPoly a i, ⟨X i, aeval_X (prodLinearPoly a) i⟩⟩
    let m₀ : Ideal A := Ideal.span (Set.range gA)
    Submodule.span A (Set.range e) ⊔ (m₀ • (⊤ : Submodule A (MvPolynomial (Fin s) F))) = ⊤ := by
  intro φ A gA m₀
  let R := MvPolynomial (Fin s) F
  let W : Submodule A R := Submodule.span A (Set.range e)
  rw [eq_top_iff]
  intro r _
  obtain ⟨c, hc⟩ := he r
  have hsum_mem : (∑ k : Fin d, C (c k) * e k) ∈ W := by
    refine Submodule.sum_mem W fun k _ => ?_
    have hsmul : C (c k) * e k =
        (⟨C (c k), ⟨C (c k), aeval_C (prodLinearPoly a) (c k)⟩⟩ : A) • e k := rfl
    rw [hsmul]
    exact Submodule.smul_mem W _ (Submodule.subset_span ⟨k, rfl⟩)
  have hI_le : ∀ y ∈ Ideal.span (Set.range (prodLinearPoly a)),
      y ∈ m₀ • (⊤ : Submodule A R) := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => y ∈ m₀ • (⊤ : Submodule A R))
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _) ?_ hy
    · rintro _ ⟨i, rfl⟩
      have hgi : prodLinearPoly a i = gA i • (1 : R) := by
        change prodLinearPoly a i = prodLinearPoly a i * 1
        rw [mul_one]
      rw [hgi]
      exact Submodule.smul_mem_smul (Ideal.subset_span ⟨i, rfl⟩) trivial
    · intro p q _ hq
      rw [smul_eq_mul]
      refine Submodule.smul_induction_on hq (fun x hx z _ => ?_) (fun x y hx hy => by
        rw [mul_add]
        exact Submodule.add_mem _ hx hy)
      have heq : p * (x • z) = x • (p * z) := by
        simp only [Algebra.smul_def]
        ring
      rw [heq]
      exact Submodule.smul_mem_smul hx trivial
  have hr_eq : r = (∑ k, C (c k) * e k) + (r - ∑ k, C (c k) * e k) := by ring
  rw [hr_eq]
  exact Submodule.add_mem_sup hsum_mem (hI_le _ hc)

/-- Nakayama determinant step: produces a nonzero scalar `t ∈ A` that sends every element of `R`
into `Submodule.span A (Set.range e)`. -/
private theorem exists_nonzero_smul_mem_span_prodLinearPoly {F : Type*} [Field F] [IsAlgClosed F]
    {s d : ℕ} (a : Fin s → Fin s → F)
    (ha : ∀ j : Fin s, Function.Injective (fun i => a i j))
    (e : Fin d → MvPolynomial (Fin s) F)
    (he : ∀ r : MvPolynomial (Fin s) F, ∃ c : Fin d → F,
      r - ∑ k, C (c k) * e k ∈ Ideal.span (Set.range (prodLinearPoly a))) :
    let A := (MvPolynomial.aeval (R := F) (prodLinearPoly a)).range
    ∃ t : A, t ≠ 0 ∧ ∀ r : MvPolynomial (Fin s) F, t • r ∈ Submodule.span A (Set.range e) := by
  intro A
  let R := MvPolynomial (Fin s) F
  let φ : R →ₐ[F] R := MvPolynomial.aeval (R := F) (prodLinearPoly a)
  let eA : R ≃ₐ[F] A := AlgEquiv.ofInjective φ (injective_aeval_prodLinearPoly a ha)
  have : Module.Finite A R := moduleFinite_over_range_prodLinearPoly a ha
  let gA : Fin s → A := fun i => ⟨prodLinearPoly a i, ⟨X i, aeval_X (prodLinearPoly a) i⟩⟩
  let m₀ : Ideal A := Ideal.span (Set.range gA)
  let W : Submodule A R := Submodule.span A (Set.range e)
  have htop_eq : W ⊔ (m₀ • (⊤ : Submodule A R)) = ⊤ :=
    top_eq_span_sup_smul_prodLinearPoly a e he
  let N := R ⧸ W
  have hN_fg : (⊤ : Submodule A N).FG := Module.Finite.fg_top
  have hN_le : (⊤ : Submodule A N) ≤ m₀ • (⊤ : Submodule A N) := by
    intro x _
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective W x
    have hr : r ∈ W ⊔ (m₀ • (⊤ : Submodule A R)) := htop_eq.symm ▸ trivial
    rw [Submodule.mem_sup] at hr
    obtain ⟨w, hw, y, hy, rfl⟩ := hr
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero W).mpr hw, zero_add]
    have hmap : Submodule.map W.mkQ (m₀ • (⊤ : Submodule A R)) = m₀ • (⊤ : Submodule A N) := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
    rw [← hmap]
    exact Submodule.mem_map_of_mem hy
  obtain ⟨t, ht_sub, ht_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m₀ (⊤ : Submodule A N)
      hN_fg hN_le
  have ht_ne : t ≠ 0 := by
    intro ht0
    let ev0A : A →+* F := (MvPolynomial.eval (0 : Fin s → F)).comp eA.symm.toRingHom
    have hm₀_ker : m₀ ≤ RingHom.ker ev0A := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine SetLike.mem_coe.mpr (RingHom.mem_ker.mpr ?_)
      have heA_X : eA (X i) = gA i := Subtype.ext (by
        change φ (X i) = prodLinearPoly a i
        dsimp [φ]
        rw [aeval_X])
      have hsym : eA.symm (gA i) = X i := by rw [← heA_X, AlgEquiv.symm_apply_apply]
      change MvPolynomial.eval (0 : Fin s → F) (eA.symm (gA i)) = 0
      rw [hsym, eval_X]
      rfl
    have h0 : ev0A (t - 1) = 0 := hm₀_ker ht_sub
    rw [ht0, zero_sub, map_neg, map_one] at h0
    exact neg_ne_zero.mpr one_ne_zero h0
  refine ⟨t, ht_ne, fun r => (Submodule.Quotient.mk_eq_zero W).mp ?_⟩
  simpa only [Submodule.Quotient.mk_smul] using ht_ann (Submodule.Quotient.mk r) trivial

/-- If a nonzero scalar `t ∈ A` maps every `r ∈ R` into `span A (range e)`, then every element of
`R` lies in the `FractionRing A`-span of `e` inside `FractionRing R`. -/
private theorem mem_fractionRing_span_of_smul_mem_span {A R : Type*}
    [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Algebra A R]
    [FaithfulSMul A R] {d : ℕ} (e : Fin d → R) {t : A} (ht : t ≠ 0)
    (hsmul : ∀ r : R, t • r ∈ Submodule.span A (Set.range e)) (r : R) :
    letI : Algebra (FractionRing A) (FractionRing R) := FractionRing.liftAlgebra A (FractionRing R)
    algebraMap R (FractionRing R) r ∈
      Submodule.span (FractionRing A) (Set.range fun k => algebraMap R (FractionRing R) (e k)) := by
  let K := FractionRing A
  let E := FractionRing R
  let _ : Algebra K E := FractionRing.liftAlgebra A E
  have : IsScalarTower A K E := FractionRing.isScalarTower_liftAlgebra A E
  let V : Submodule K E := Submodule.span K (Set.range fun k => algebraMap R E (e k))
  have htK_ne : algebraMap A K t ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr ht
  have htr_map : algebraMap R E (t • r) ∈ V := by
    refine Submodule.span_induction (p := fun x _ => algebraMap R E x ∈ V)
      ?_ (by simp)
      (fun _ _ _ _ hx hy => by
        rw [map_add]
        exact V.add_mem hx hy) (fun p x _ hx => ?_) (hsmul r)
    · rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, rfl⟩
    · have hp : algebraMap R E (p • x) = (algebraMap A K p) • algebraMap R E x := by
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A R E,
          IsScalarTower.algebraMap_apply A K E, Algebra.smul_def]
      rw [hp]
      exact V.smul_mem _ hx
  have hsmul_t : algebraMap R E (t • r) = (algebraMap A K t) • algebraMap R E r := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A R E,
      IsScalarTower.algebraMap_apply A K E, Algebra.smul_def]
  rw [hsmul_t] at htr_map
  have hinv := V.smul_mem (algebraMap A K t)⁻¹ htr_map
  rwa [inv_smul_smul₀ htK_ne] at hinv

/-- Any element `x` whose powers `1, x, ..., x^d` lie in a `d`-generated `K`-subspace has
minimal polynomial over `K` of degree at most `d`. -/
private theorem natDegree_minpoly_le_of_pows_mem_span {K E : Type*} [Field K] [Field E]
    [Algebra K E] {d : ℕ} (eE : Fin d → E) (x : E)
    (hpows : ∀ k : ℕ, x ^ k ∈ Submodule.span K (Set.range eE)) :
    (minpoly K x).natDegree ≤ d := by
  classical
  let V : Submodule K E := Submodule.span K (Set.range eE)
  let pows : Fin (d + 1) → V := fun k => ⟨x ^ k.val, hpows k.val⟩
  have hfinrank_le : Module.finrank K V ≤ d := by
    have hspan_eq : V = Submodule.span K ((univ.image eE : Finset E) : Set E) := by simp [V]
    rw [hspan_eq]
    exact (finrank_span_le_card (R := K) ((univ.image eE : Finset E) : Set E)).trans <| by
      simpa using card_image_le (f := eE) (s := (univ : Finset (Fin d)))
  have : Module.Finite K V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range eE))
  have hnot_indep : ¬ LinearIndependent K pows := fun hind => by
    have hcard := hind.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_indep
  obtain ⟨c, hsum0, k₀, hk₀⟩ := hnot_indep
  let q : Polynomial K := ∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ k.val
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hcoeff : q.coeff k₀.val = c k₀ := by
      change (Polynomial.lcoeff K k₀.val) q = c k₀
      rw [map_sum, sum_eq_single k₀]
      · simp [Polynomial.lcoeff_apply]
      · intro k _ hne
        have hne_val : k₀.val ≠ k.val := fun h => hne (Fin.ext h.symm)
        simp [Polynomial.lcoeff_apply, hne_val]
      · intro h
        exact absurd (mem_univ k₀) h
    rw [hq0, Polynomial.coeff_zero] at hcoeff
    exact hk₀ hcoeff.symm
  have hq_deg : q.natDegree ≤ d := by nat_degree
  have hq_eval : Polynomial.aeval x q = 0 := by
    have hval := congrArg Subtype.val hsum0
    simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero, pows] at hval
    simpa only [q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.smul_def] using hval
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hq_eval) hq_ne).trans hq_deg

/-- Step 2d: over an algebraically closed field `F`, every polynomial `θ` satisfies a monic
polynomial relation of degree `≤ s!` with coefficients in `F[prodLinearPoly a]`. -/
private theorem exists_monic_annihilator_le_factorial {F : Type*} [Field F] [IsAlgClosed F]
    {s : ℕ} (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j))
    (θ : MvPolynomial (Fin s) F) :
    ∃ μ : Polynomial (MvPolynomial (Fin s) F),
      μ.Monic ∧ μ.natDegree ≤ s.factorial ∧
        Polynomial.eval₂ (MvPolynomial.aeval (R := F) (prodLinearPoly a)).toRingHom θ μ = 0 := by
  let R := MvPolynomial (Fin s) F
  let φ : R →ₐ[F] R := MvPolynomial.aeval (R := F) (prodLinearPoly a)
  let A : Subalgebra F R := φ.range
  let eA : R ≃ₐ[F] A := AlgEquiv.ofInjective φ (injective_aeval_prodLinearPoly a ha)
  have : IsIntegrallyClosed R := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv eA.toRingEquiv
  have : Module.Finite A R := moduleFinite_over_range_prodLinearPoly a ha
  have hint_AR : Algebra.IsIntegral A R := Algebra.IsIntegral.of_finite A R
  obtain ⟨d, e, hd, he⟩ := exists_span_mod_prodLinearPoly a ha
  obtain ⟨t, ht_ne, ht_mul_mem⟩ := exists_nonzero_smul_mem_span_prodLinearPoly a ha e he
  let K := FractionRing A
  let E := FractionRing R
  let _ : Algebra K E := FractionRing.liftAlgebra A E
  have : IsScalarTower A K E := FractionRing.isScalarTower_liftAlgebra A E
  have hminK_deg : (minpoly K (algebraMap R E θ)).natDegree ≤ d :=
    natDegree_minpoly_le_of_pows_mem_span (fun k => algebraMap R E (e k)) (algebraMap R E θ)
      fun k => by
        rw [← map_pow]
        exact mem_fractionRing_span_of_smul_mem_span e ht_ne ht_mul_mem (θ ^ k)
  have hθ_int : IsIntegral A θ := hint_AR.isIntegral θ
  have heq_min : minpoly K (algebraMap R E θ) = (minpoly A θ).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions K E hθ_int
  have hminA_deg : (minpoly A θ).natDegree ≤ s.factorial := by
    rw [← (minpoly.monic hθ_int).natDegree_map (algebraMap A K), ← heq_min]
    exact hminK_deg.trans hd
  let μ : Polynomial R := (minpoly A θ).map eA.symm.toRingHom
  refine ⟨μ, (minpoly.monic hθ_int).map eA.symm.toRingHom, ?_, ?_⟩
  · rwa [(minpoly.monic hθ_int).natDegree_map eA.symm.toRingHom]
  · rw [Polynomial.eval₂_map]
    have hcomp : φ.toRingHom.comp eA.symm.toRingHom = algebraMap A R := by
      apply RingHom.ext
      intro x
      exact congrArg Subtype.val (eA.apply_symm_apply x)
    rw [hcomp]
    exact minpoly.aeval A θ

/-- Multivariate Lagrange interpolation: over any field `F`, any finite set `S ⊆ F^s` and target
values `val : (Fin s → F) → F` admit a polynomial `θ` agreeing with `val` on `S`. -/
private theorem exists_mvPolynomial_eval_eq_on {F : Type*} [Field F] {s : ℕ}
    (S : Finset (Fin s → F)) (val : (Fin s → F) → F) :
    ∃ θ : MvPolynomial (Fin s) F, ∀ z ∈ S, MvPolynomial.eval z θ = val z := by
  classical
  have hbasis : ∀ x ∈ S, ∃ L : MvPolynomial (Fin s) F,
      eval x L = 1 ∧ ∀ y ∈ S, y ≠ x → eval y L = 0 := by
    intro x _
    have hsep : ∀ y : Fin s → F, y ≠ x → ∃ j : Fin s, x j ≠ y j := fun y hy => by
      by_contra hall
      push Not at hall
      exact hy (funext fun j => (hall j).symm)
    let L : MvPolynomial (Fin s) F :=
      ∏ y ∈ S.erase x,
        if h : y ≠ x then
          let j := Classical.choose (hsep y h)
          C (x j - y j)⁻¹ * (X j - C (y j))
        else 1
    refine ⟨L, ?_, ?_⟩
    · simp only [L, map_prod]
      refine prod_eq_one fun y hy => ?_
      have hne : y ≠ x := ne_of_mem_erase hy
      split_ifs
      set j := Classical.choose (hsep y hne)
      have hj : x j ≠ y j := Classical.choose_spec (hsep y hne)
      simp only [map_mul, eval_C, map_sub, eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hj)
    · intro y hy hne
      simp only [L, map_prod]
      refine prod_eq_zero (mem_erase.mpr ⟨hne, hy⟩) ?_
      split_ifs
      simp only [map_mul, eval_C, map_sub, eval_X, sub_self, mul_zero]
  choose L hL1 hL0 using hbasis
  refine ⟨∑ x ∈ S.attach, C (val x.val) * L x.val x.property, fun z hz => ?_⟩
  simp only [map_sum, map_mul, eval_C]
  rw [sum_eq_single ⟨z, hz⟩]
  · rw [hL1 z hz, mul_one]
  · intro x _ hne
    have hx_ne : z ≠ x.val := fun h => hne (Subtype.ext h.symm)
    rw [hL0 x.val x.property z hz hx_ne, mul_zero]
  · intro h
    exact absurd (mem_attach S ⟨z, hz⟩) h

/-- Evaluating an annihilating polynomial `μ` for `θ` over `F'[prodLinearPoly a']` at any solution
`z` of `∏ j, (z j - a' i j) = b' i` shows `eval z θ` is a root of `μ.map (eval b')`. -/
private theorem eval_map_annihilator_eq_zero {F' : Type*} [Field F'] {s : ℕ}
    {a' : Fin s → Fin s → F'} {b' z : Fin s → F'} {θ : MvPolynomial (Fin s) F'}
    {μ : Polynomial (MvPolynomial (Fin s) F')}
    (hμ_eval : Polynomial.eval₂
      (MvPolynomial.aeval (R := F') (prodLinearPoly a')).toRingHom θ μ = 0)
    (hz : ∀ i : Fin s, (∏ j : Fin s, (z j - a' i j)) = b' i) :
    (μ.map (MvPolynomial.eval b')).eval (MvPolynomial.eval z θ) = 0 := by
  have hcomp :
      (MvPolynomial.eval z).comp (MvPolynomial.aeval (R := F') (prodLinearPoly a')).toRingHom =
        MvPolynomial.eval b' := by
    ext i
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_X, prodLinearPoly, map_prod, map_sub, eval_X, eval_C]
      exact hz i
  have hev := congrArg (MvPolynomial.eval z) hμ_eval
  rw [map_zero, Polynomial.hom_eval₂, hcomp] at hev
  simpa only [Polynomial.eval_map] using hev

/-- **Kollár–Rónyai–Szabó algebraic root bound** ([KollarRonyaiSzabo1996], Theorem 3.3): over any
field `F` and any `s : ℕ`, if `a : Fin s → Fin s → F` has injective columns
(`∀ j, Injective (a · j)`) and `b : Fin s → F`, then any finite set `S` of common solutions
`x : Fin s → F` to `∀ i, ∏ j, (x j - a i j) = b i` satisfies `#S ≤ s!`.

*Source→Lean mapping*: the `s`-variable system `∏_{j=1}^s (x_j - a_{i,j}) = b_i` (`1 ≤ i ≤ s`)
with `a_{i,j} ≠ a_{i',j}` for `i ≠ i'` is parameterized by `a : Fin s → Fin s → F` and
`b : Fin s → F`; solutions lie in `S : Finset (Fin s → F)`. -/
theorem card_prod_linear_system_le_factorial {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j))
    (b : Fin s → F) (S : Finset (Fin s → F))
    (hS : ∀ x ∈ S, ∀ i : Fin s, (∏ j : Fin s, (x j - a i j)) = b i) :
    #S ≤ s.factorial := by
  classical
  set F' := AlgebraicClosure F
  let ι : F →+* F' := algebraMap F F'
  let a' : Fin s → Fin s → F' := fun i j => ι (a i j)
  have ha' : ∀ j : Fin s, Function.Injective (fun i => a' i j) := fun j i₁ i₂ h =>
    ha j (ι.injective h)
  let b' : Fin s → F' := fun i => ι (b i)
  let emb : (Fin s → F) ↪ (Fin s → F') :=
    ⟨fun x j => ι (x j), fun x₁ x₂ h => funext fun j => ι.injective (congrFun h j)⟩
  set S' : Finset (Fin s → F') := S.map emb
  have hS' : ∀ z ∈ S', ∀ i : Fin s, (∏ j : Fin s, (z j - a' i j)) = b' i := by
    intro z hz i
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    have hx' := congrArg ι (hS x hx i)
    simp only [map_prod, map_sub] at hx'
    exact hx'
  let eS : S' ≃ Fin (Fintype.card S') := Fintype.equivFin S'
  let injNat : ℕ ↪ F' := Infinite.natEmbedding F'
  let val : (Fin s → F') → F' := fun z =>
    if hz : z ∈ S' then injNat (eS ⟨z, hz⟩).val else 0
  have hval_inj : Set.InjOn val (S' : Set (Fin s → F')) := by
    intro z₁ hz₁ z₂ hz₂ heq
    simp only [val, mem_coe.mp hz₁, mem_coe.mp hz₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val (eS.injective (Fin.ext (injNat.injective heq)))
  obtain ⟨θ, hθ⟩ := exists_mvPolynomial_eval_eq_on S' val
  obtain ⟨μ, hμ_monic, hμ_deg, hμ_eval⟩ := exists_monic_annihilator_le_factorial a' ha' θ
  let Q : Polynomial F' := μ.map (MvPolynomial.eval b')
  have hQ_monic : Q.Monic := hμ_monic.map (MvPolynomial.eval b')
  calc #S = #S' := (card_map emb).symm
    _ ≤ Q.natDegree := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hQ_monic.ne_zero
        hval_inj fun z hz => by
          rw [← hθ z hz]
          exact eval_map_annihilator_eq_zero hμ_eval (hS' z hz)
    _ ≤ s.factorial := by rwa [hμ_monic.natDegree_map]

end KollarRonyaiSzaboAlgebra

/-! ### Section 2: Finite-field norm-equation bound and projective norm graphs -/

section ProjectiveNormGraph

variable {p : ℕ} [Fact p.Prime]

/-- Explicit expansion of `Algebra.norm (ZMod p) x` inside `GaloisField p s` (`s ≠ 0`) as the
product of Frobenius conjugates `∏ j : Fin s, x ^ (p ^ j.val)`. -/
private theorem algebraMap_norm_galoisField_eq_prod {s : ℕ} (hs : s ≠ 0) (x : GaloisField p s) :
    algebraMap (ZMod p) (GaloisField p s) (Algebra.norm (ZMod p) x) =
      ∏ j : Fin s, x ^ (p ^ j.val) := by
  rw [FiniteField.algebraMap_norm_eq_pow, GaloisField.card p s hs, Nat.card_eq_fintype_card,
    ZMod.card p]
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range, Nat.geomSum_eq hp]

/-- For `s ≠ 0`, `Algebra.norm (ZMod p) x = 0` iff `x = 0` in `GaloisField p s`. -/
private theorem norm_galoisField_eq_zero_iff {s : ℕ} (hs : s ≠ 0) (x : GaloisField p s) :
    Algebra.norm (ZMod p) x = 0 ↔ x = 0 := by
  have hinj := (algebraMap (ZMod p) (GaloisField p s)).injective
  rw [← hinj.eq_iff, map_zero, algebraMap_norm_galoisField_eq_prod hs, prod_eq_zero_iff]
  constructor
  · rintro ⟨j, -, hj⟩
    exact eq_zero_of_pow_eq_zero hj
  · rintro rfl
    exact ⟨⟨0, Nat.pos_of_ne_zero hs⟩, mem_univ _, by simp⟩

/-- **Finite-field norm-equation root bound** ([KollarRonyaiSzabo1996], Theorem 3.3): for a prime
`p`, extension degree `s ≠ 0`, pairwise distinct shifts `u : Fin s → GaloisField p s`, and targets
`r : Fin s → ZMod p`, any finite set `S` of solutions `y : GaloisField p s` to
`∀ i, Algebra.norm (ZMod p) (y - u i) = r i` has cardinality at most `s!`.

*Source→Lean mapping*: `L = GF(p^s)` is `GaloisField p s`, `K = ℤ/pℤ` is `ZMod p`, and the norm
`N_{L/K}` is `Algebra.norm (ZMod p)`. -/
theorem card_norm_system_le_factorial {s : ℕ} (hs : s ≠ 0)
    (u : Fin s → GaloisField p s) (hu : Function.Injective u) (r : Fin s → ZMod p)
    (S : Finset (GaloisField p s))
    (hS : ∀ y ∈ S, ∀ i : Fin s, Algebra.norm (ZMod p) (y - u i) = r i) :
    #S ≤ s.factorial := by
  classical
  let a : Fin s → Fin s → GaloisField p s := fun i j => (u i) ^ (p ^ j.val)
  have hfrob_inj : ∀ k : ℕ, Function.Injective (fun x : GaloisField p s => x ^ (p ^ k)) := by
    intro k x₁ x₂ h
    dsimp only at h
    have hsub : (x₁ - x₂) ^ (p ^ k) = 0 := by
      rw [sub_pow_char_pow (R := GaloisField p s) (p := p), h, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  have ha : ∀ j : Fin s, Function.Injective (fun i => a i j) := fun j i₁ i₂ h =>
    hu (hfrob_inj j.val h)
  let b : Fin s → GaloisField p s := fun i => algebraMap (ZMod p) (GaloisField p s) (r i)
  let emb : GaloisField p s ↪ (Fin s → GaloisField p s) :=
    ⟨fun y j => y ^ (p ^ j.val), fun y₁ y₂ h => by
      have h0 := congrFun h ⟨0, Nat.pos_of_ne_zero hs⟩
      simpa using h0⟩
  have hmap : ∀ x ∈ S.map emb, ∀ i : Fin s, (∏ j : Fin s, (x j - a i j)) = b i := by
    intro x hx i
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    have heq : ∏ j : Fin s, (y ^ (p ^ j.val) - (u i) ^ (p ^ j.val)) =
        ∏ j : Fin s, (y - u i) ^ (p ^ j.val) :=
      prod_congr rfl fun j _ =>
        (sub_pow_char_pow (R := GaloisField p s) (p := p) (n := j.val) (x := y) (y := u i)).symm
    have hnorm := congrArg (algebraMap (ZMod p) (GaloisField p s)) (hS y hy i)
    rw [algebraMap_norm_galoisField_eq_prod hs] at hnorm
    change (∏ j : Fin s, (y ^ (p ^ j.val) - (u i) ^ (p ^ j.val))) =
      algebraMap (ZMod p) (GaloisField p s) (r i)
    rw [heq]
    exact hnorm
  simpa only [card_map] using card_prod_linear_system_le_factorial a ha b (S.map emb) hmap

/-- Vertex `(coord, unit) ∈ GaloisField p s × (ZMod p)ˣ` of the projective norm graph
([AlonRonyaiSzabo1999], Section 4, Theorem 5). -/
@[ext]
structure NormVertex (p : ℕ) [Fact p.Prime] (s : ℕ) where
  /-- Extension-field coordinate in `GF(p^s)`. -/
  coord : GaloisField p s
  /-- Nonzero base-field unit coordinate in `(ℤ/pℤ)^×`. -/
  unit : (ZMod p)ˣ

private def normVertexEquiv (p : ℕ) [Fact p.Prime] (s : ℕ) :
    NormVertex p s ≃ GaloisField p s × (ZMod p)ˣ where
  toFun v := (v.coord, v.unit)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (p : ℕ) [Fact p.Prime] (s : ℕ) : Fintype (NormVertex p s) :=
  letI : Fintype (GaloisField p s) := Fintype.ofFinite (GaloisField p s)
  Fintype.ofEquiv (GaloisField p s × (ZMod p)ˣ)
    ⟨fun q => ⟨q.1, q.2⟩, fun v => (v.coord, v.unit), fun _ => rfl, fun _ => rfl⟩

/-- Exact vertex count of `NormVertex p s`: `Fintype.card (NormVertex p s) = p ^ s * (p - 1)` for
`s ≠ 0`. -/
theorem card_normVertex (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    Fintype.card (NormVertex p s) = p ^ s * (p - 1) := by
  let _ : Fintype (GaloisField p s) := Fintype.ofFinite (GaloisField p s)
  rw [Fintype.card_congr (normVertexEquiv p s), Fintype.card_prod,
    ← Nat.card_eq_fintype_card (α := GaloisField p s), GaloisField.card p s hs,
    Fintype.card_units, ZMod.card p]

/-- **Projective norm graph Boolean adjacency matrix** ([AlonRonyaiSzabo1999], Section 4,
Theorem 5): entry `(u, v)` is `true` iff
`Algebra.norm (ZMod p) (u.coord + v.coord) = (u.unit * v.unit : ZMod p)`. -/
@[expose] noncomputable def projectiveNormMatrix (p : ℕ) [Fact p.Prime] (s : ℕ) :
    Matrix (NormVertex p s) (NormVertex p s) Bool :=
  Matrix.of fun u v =>
    decide (Algebra.norm (ZMod p) (u.coord + v.coord) = ((u.unit * v.unit : (ZMod p)ˣ) : ZMod p))

/-- Entry characterization of `projectiveNormMatrix`. -/
@[simp] theorem projectiveNormMatrix_apply (p : ℕ) [Fact p.Prime] (s : ℕ)
    (u v : NormVertex p s) :
    projectiveNormMatrix p s u v = true ↔
      Algebra.norm (ZMod p) (u.coord + v.coord) = ((u.unit * v.unit : (ZMod p)ˣ) : ZMod p) := by
  simp only [projectiveNormMatrix, Matrix.of_apply, decide_eq_true_eq]

/-- Every row of `projectiveNormMatrix p s` (`s ≠ 0`) has exact weight `p ^ s - 1`. -/
theorem card_row_projectiveNormMatrix (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0)
    (u : NormVertex p s) :
    #(univ.filter fun v : NormVertex p s => projectiveNormMatrix p s u v = true) = p ^ s - 1 := by
  classical
  let _ : Fintype (GaloisField p s) := Fintype.ofFinite (GaloisField p s)
  have hcardL : Fintype.card (GaloisField p s) = p ^ s := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p s hs]
  have hbij : #(univ.filter fun v : NormVertex p s => projectiveNormMatrix p s u v = true) =
      #((univ : Finset (GaloisField p s)).erase (-u.coord)) := by
    refine card_bij (fun v _ => v.coord) ?_ ?_ ?_
    · intro v hv
      have heq := (projectiveNormMatrix_apply p s u v).mp (mem_filter.mp hv).2
      refine mem_erase.mpr ⟨fun hneg => ?_, mem_univ _⟩
      have hzero : Algebra.norm (ZMod p) (u.coord + v.coord) = 0 := by
        rw [hneg, add_neg_cancel, Algebra.norm_zero]
      rw [heq] at hzero
      exact Units.ne_zero (u.unit * v.unit) hzero
    · intro v₁ hv₁ v₂ hv₂ hcoord
      have heq₁ := (projectiveNormMatrix_apply p s u v₁).mp (mem_filter.mp hv₁).2
      have heq₂ := (projectiveNormMatrix_apply p s u v₂).mp (mem_filter.mp hv₂).2
      have hunit : (u.unit * v₁.unit : (ZMod p)ˣ) = u.unit * v₂.unit := by
        apply Units.ext
        rw [← heq₁, ← heq₂, hcoord]
      exact NormVertex.ext hcoord (mul_left_cancel hunit)
    · intro b hb
      have hne : u.coord + b ≠ 0 := fun h0 =>
        (mem_erase.mp hb).1 (eq_neg_of_add_eq_zero_right h0)
      have hnorm_ne : Algebra.norm (ZMod p) (u.coord + b) ≠ 0 :=
        mt (norm_galoisField_eq_zero_iff hs _).mp hne
      let B : (ZMod p)ˣ := u.unit⁻¹ * Units.mk0 (Algebra.norm (ZMod p) (u.coord + b)) hnorm_ne
      refine ⟨⟨b, B⟩, mem_filter.mpr ⟨mem_univ _, (projectiveNormMatrix_apply p s u ⟨b, B⟩).mpr ?_⟩,
        rfl⟩
      simp [B]
  rw [hbij, card_erase_of_mem (mem_univ _), card_univ, hcardL]

/-- Exact Boolean matrix weight of `projectiveNormMatrix p s`:
`boolMatrixWeight (projectiveNormMatrix p s) = p ^ s * (p - 1) * (p ^ s - 1)` for `s ≠ 0`. -/
theorem boolMatrixWeight_projectiveNormMatrix (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    boolMatrixWeight (projectiveNormMatrix p s) = p ^ s * (p - 1) * (p ^ s - 1) := by
  rw [boolMatrixWeight_eq_sum_row,
    sum_congr rfl fun u _ => card_row_projectiveNormMatrix p hs u,
    sum_const, card_univ, smul_eq_mul, card_normVertex p hs]

/-- Möbius-substitution identity eliminating the unit coordinate `v.unit` from two projective
norm-graph adjacency equations `N(u₀ + v) = u₀.unit * v.unit` and `N(u + v) = u.unit * v.unit`. -/
private theorem norm_mobius_eq_of_projectiveNormMatrix {s : ℕ}
    {u₀ u v : NormVertex p s}
    (h0 : Algebra.norm (ZMod p) (u₀.coord + v.coord) = ((u₀.unit * v.unit : (ZMod p)ˣ) : ZMod p))
    (hu : Algebra.norm (ZMod p) (u.coord + v.coord) = ((u.unit * v.unit : (ZMod p)ˣ) : ZMod p))
    (hdiff : u.coord - u₀.coord ≠ 0) :
    Algebra.norm (ZMod p) ((u₀.coord + v.coord)⁻¹ - (-(u.coord - u₀.coord)⁻¹)) =
      (((u.unit * u₀.unit⁻¹ : (ZMod p)ˣ) : ZMod p) *
        (Algebra.norm (ZMod p) (u.coord - u₀.coord))⁻¹) := by
  have hsum_ne : u₀.coord + v.coord ≠ 0 := by
    intro hzero
    rw [hzero, Algebra.norm_zero] at h0
    exact Units.ne_zero (u₀.unit * v.unit) h0.symm
  have hfactor : (u₀.coord + v.coord)⁻¹ - (-(u.coord - u₀.coord)⁻¹) =
      (u.coord + v.coord) * (u₀.coord + v.coord)⁻¹ * (u.coord - u₀.coord)⁻¹ := by
    rw [sub_neg_eq_add]
    field_simp [hsum_ne, hdiff]
    ring
  rw [hfactor, map_mul, map_mul, Algebra.norm_inv, Algebra.norm_inv, hu, h0]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  have hv_ne : (v.unit : ZMod p) ≠ 0 := Units.ne_zero v.unit
  have hu0_ne : (u₀.unit : ZMod p) ≠ 0 := Units.ne_zero u₀.unit
  field_simp [hv_ne, hu0_ne]

/-- **Bipartite-freeness of the projective norm graph** ([AlonRonyaiSzabo1999], Section 4,
Theorem 5; [KollarRonyaiSzabo1996], Theorem 3.3): for every prime `p` and `s ≠ 0`,
`projectiveNormMatrix p s` contains no `(s + 1) × (s! + 1)` all-`true` submatrix.

*Source→Lean mapping*: absence of `K_{t, (t-1)!+1}` in the projective norm graph `NG(p, t)`
(`t = s + 1`) is stated directly as nonexistence of `I, J : Finset (NormVertex p s)` with
`#I = s + 1`, `#J = s! + 1`, and `∀ u ∈ I, ∀ v ∈ J, projectiveNormMatrix p s u v = true`. -/
theorem not_exists_allTrue_submatrix_projectiveNormMatrix (p : ℕ) [Fact p.Prime] {s : ℕ}
    (hs : s ≠ 0) (I J : Finset (NormVertex p s)) (hI : #I = s + 1) (hJ : #J = s.factorial + 1) :
    ¬ (∀ u ∈ I, ∀ v ∈ J, projectiveNormMatrix p s u v = true) := by
  classical
  intro hall
  have hnorm_eq : ∀ u ∈ I, ∀ v ∈ J,
      Algebra.norm (ZMod p) (u.coord + v.coord) = ((u.unit * v.unit : (ZMod p)ˣ) : ZMod p) :=
    fun u hu v hv => (projectiveNormMatrix_apply p s u v).mp (hall u hu v hv)
  obtain ⟨v₀, hv₀⟩ := card_pos.mp (show 0 < #J by omega)
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (show 0 < #I by omega)
  have hcoord_inj_I : Set.InjOn NormVertex.coord (I : Set (NormVertex p s)) := by
    intro u₁ hu₁ u₂ hu₂ hcoord
    have hunit : (u₁.unit * v₀.unit : (ZMod p)ˣ) = u₂.unit * v₀.unit := by
      apply Units.ext
      rw [← hnorm_eq u₁ (mem_coe.mp hu₁) v₀ hv₀, ← hnorm_eq u₂ (mem_coe.mp hu₂) v₀ hv₀, hcoord]
    exact NormVertex.ext hcoord (mul_right_cancel hunit)
  have herase_card : Fintype.card (I.erase u₀) = s := by
    rw [Fintype.card_coe, card_erase_of_mem hu₀, hI, Nat.add_sub_cancel]
  let eI : Fin s ≃ (I.erase u₀) :=
    (finCongr herase_card).symm.trans (Fintype.equivFin (I.erase u₀)).symm
  let yMap : NormVertex p s → GaloisField p s := fun v => (u₀.coord + v.coord)⁻¹
  have hy_inj : Set.InjOn yMap (J : Set (NormVertex p s)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hcoord : v₁.coord = v₂.coord := add_left_cancel (inv_injective heq)
    have hunit : (u₀.unit * v₁.unit : (ZMod p)ˣ) = u₀.unit * v₂.unit := by
      apply Units.ext
      rw [← hnorm_eq u₀ hu₀ v₁ (mem_coe.mp hv₁), ← hnorm_eq u₀ hu₀ v₂ (mem_coe.mp hv₂), hcoord]
    exact NormVertex.ext hcoord (mul_left_cancel hunit)
  let diff : Fin s → GaloisField p s := fun i => (eI i).val.coord - u₀.coord
  have hdiff_ne : ∀ i : Fin s, diff i ≠ 0 := fun i h0 =>
    (mem_erase.mp (eI i).property).1
      (hcoord_inj_I (mem_of_mem_erase (eI i).property) hu₀ (sub_eq_zero.mp h0))
  let w : Fin s → GaloisField p s := fun i => -(diff i)⁻¹
  have hw_inj : Function.Injective w := fun i₁ i₂ h => by
    have hco : (eI i₁).val.coord = (eI i₂).val.coord :=
      sub_left_injective (inv_injective (neg_injective h))
    exact eI.injective (Subtype.ext (hcoord_inj_I
      (mem_of_mem_erase (eI i₁).property) (mem_of_mem_erase (eI i₂).property) hco))
  let r : Fin s → ZMod p :=
    fun i => (((eI i).val.unit * u₀.unit⁻¹ : (ZMod p)ˣ) : ZMod p) *
      (Algebra.norm (ZMod p) (diff i))⁻¹
  have hsol : ∀ y ∈ J.image yMap, ∀ i : Fin s, Algebra.norm (ZMod p) (y - w i) = r i := by
    intro y hy i
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact norm_mobius_eq_of_projectiveNormMatrix (hnorm_eq u₀ hu₀ v hv)
      (hnorm_eq (eI i).val (mem_of_mem_erase (eI i).property) v hv) (hdiff_ne i)
  have hle : #(J.image yMap) ≤ s.factorial :=
    card_norm_system_le_factorial hs w hw_inj r (J.image yMap) hsol
  rw [card_image_of_injOn hy_inj, hJ] at hle
  omega

/-- Every `projectiveNormMatrix p s` (`s ≠ 0`) is `(s! + 1)`-rectangle-free
(`IsRectangleFreeMatrix (projectiveNormMatrix p s) (s! + 1)`), following [AlonRonyaiSzabo1999],
Section 4, Theorem 5 and [KollarRonyaiSzabo1996], Theorem 3.3. -/
theorem isRectangleFreeMatrix_projectiveNormMatrix (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    IsRectangleFreeMatrix (projectiveNormMatrix p s) (s.factorial + 1) := by
  intro I J hI hJ hall
  have hs_le : s + 1 ≤ s.factorial + 1 := Nat.add_le_add_right (Nat.self_le_factorial s) 1
  obtain ⟨I', hI'sub, hI'card⟩ := exists_subset_card_eq (s := I) (hI ▸ hs_le)
  exact not_exists_allTrue_submatrix_projectiveNormMatrix p hs I' J hI'card hJ
    fun u hu v hv => hall u (hI'sub hu) v hv

/-! ### Section 3: Unbounded-depth monotone `OR`-circuit wire lower bounds -/

/-- Exact asymmetric Nechiporuk wire lower bound for `projectiveNormMatrix p s` (`s ≠ 0`):
`p ^ s * (p - 1) * (p ^ s - 1) ≤ s * s! * orComplexity (projectiveNormMatrix p s)`. -/
theorem weight_le_mul_orComplexity_projectiveNormMatrix (p : ℕ) [Fact p.Prime] {s : ℕ}
    (hs : s ≠ 0) :
    (p ^ s * (p - 1) * (p ^ s - 1) : ℕ) ≤
      (s * s.factorial : ℕ) * orComplexity (projectiveNormMatrix p s) := by
  have hk : 2 ≤ s + 1 := by omega
  have hl : 2 ≤ s.factorial + 1 := Nat.succ_le_succ (Nat.factorial_pos s)
  have h := boolMatrixWeight_le_mul_orComplexity_of_bipartiteFree hk hl
    (not_exists_allTrue_submatrix_projectiveNormMatrix p hs)
  simpa only [boolMatrixWeight_projectiveNormMatrix p hs, Nat.add_sub_cancel] using h

/-- **Explicit `Ω_t(N^{2 - 1 / t})` unbounded-depth monotone `OR`-circuit lower bound**
([AlonRonyaiSzabo1999], Section 4, Theorem 5; [KollarRonyaiSzabo1996], Theorem 3.3; combined with
[JuknaSergeev2013], §3.3, Theorem 3.9, pp. 32–33): for every prime `p` and `s ≠ 0` (`t = s + 1`,
`N = Fintype.card (NormVertex p s) = p ^ s * (p - 1)`),
`N ^ (2 * s + 1) ≤ (2 * s * s!) ^ (s + 1) * orComplexity (projectiveNormMatrix p s) ^ (s + 1)`.

*Source→Lean mapping*: raising `OR(A) ≥ (2 * s * s!)⁻¹ * N^{2 - 1 / (s + 1)}` to the `(s + 1)`-th
power yields `N ^ (2 * s + 1) ≤ (2 * s * s!) ^ (s + 1) * OR(A) ^ (s + 1)`. -/
theorem pow_card_normVertex_le_mul_orComplexity_projectiveNormMatrix (p : ℕ) [Fact p.Prime]
    {s : ℕ} (hs : s ≠ 0) :
    ((Fintype.card (NormVertex p s)) ^ (2 * s + 1) : ℕ) ≤
      ((2 * s * s.factorial) ^ (s + 1) : ℕ) *
        (orComplexity (projectiveNormMatrix p s)) ^ (s + 1) := by
  obtain ⟨_, C, _, hCs⟩ := exists_computes_size_eq_orComplexity (projectiveNormMatrix p s)
  rw [← hCs, ← Nat.cast_pow, ← Nat.cast_mul]
  refine Nat.cast_le.mpr ?_
  rw [card_normVertex p hs]
  set N := p ^ s * (p - 1)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
  have hN_le : N ≤ p ^ (s + 1) := by
    calc p ^ s * (p - 1) ≤ p ^ s * p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      _ = p ^ (s + 1) := (pow_succ p s).symm
  have hps_ge2 : 2 ≤ p ^ s := by
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs1
  have hps_le : p ^ s ≤ 2 * (p ^ s - 1) := by omega
  have hNs_le : N ^ s ≤ 2 ^ (s + 1) * (p ^ s - 1) ^ (s + 1) := by
    calc N ^ s ≤ (p ^ (s + 1)) ^ s := Nat.pow_le_pow_left hN_le s
      _ = (p ^ s) ^ (s + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 * (p ^ s - 1)) ^ (s + 1) := Nat.pow_le_pow_left hps_le (s + 1)
      _ = 2 ^ (s + 1) * (p ^ s - 1) ^ (s + 1) := mul_pow 2 (p ^ s - 1) (s + 1)
  have hW : N * (p ^ s - 1) ≤ s * s.factorial * C.size := by
    have h := weight_le_mul_orComplexity_projectiveNormMatrix p hs
    rw [← hCs, ← Nat.cast_mul] at h
    exact Nat.cast_le.mp h
  calc N ^ (2 * s + 1) = N ^ (s + 1) * N ^ s := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ N ^ (s + 1) * (2 ^ (s + 1) * (p ^ s - 1) ^ (s + 1)) := Nat.mul_le_mul_left _ hNs_le
    _ = 2 ^ (s + 1) * (N * (p ^ s - 1)) ^ (s + 1) := by
        rw [mul_pow]
        ring
    _ ≤ 2 ^ (s + 1) * (s * s.factorial * C.size) ^ (s + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW (s + 1))
    _ = (2 * s * s.factorial) ^ (s + 1) * C.size ^ (s + 1) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow]
        ring

end ProjectiveNormGraph

/-- **Infinitely-often `Fin n × Fin n` `Ω_t(n^{2 - 1 / t})` monotone `OR`-circuit lower bound**
([AlonRonyaiSzabo1999], Section 4, Theorem 5; [KollarRonyaiSzabo1996], Theorem 3.3; combined with
[JuknaSergeev2013], §3.3, Theorem 3.9, pp. 32–33): for every `s ≠ 0` (`t = s + 1`) and every
threshold `M : ℕ`, there exist `n > M` (infinitely often, along `n = p ^ s * (p - 1)` for prime
`p`) and an `n × n` Boolean matrix `A : Matrix (Fin n) (Fin n) Bool` that is
`(s! + 1)`-rectangle-free and satisfies
`n ^ (2 * s + 1) ≤ (2 * s * s!) ^ (s + 1) * (orComplexity A) ^ (s + 1)`.

The existential Lean type erases the matrix identity; in the proof, `A` is witnessed by a
reindexing of the `noncomputable` (via Mathlib's `GaloisField`) explicit matrix family
`projectiveNormMatrix p s`. -/
theorem exists_gt_normGraph_orComplexity_lower_bound {s : ℕ} (hs : s ≠ 0) (M : ℕ) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool),
      M < n ∧
      IsRectangleFreeMatrix A (s.factorial + 1) ∧
      (n ^ (2 * s + 1) : ℕ) ≤
        ((2 * s * s.factorial) ^ (s + 1) : ℕ) * (orComplexity A) ^ (s + 1) := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (M + 2)
  have : Fact p.Prime := ⟨hp_prime⟩
  set n := Fintype.card (NormVertex p s)
  let e : NormVertex p s ≃ Fin n := Fintype.equivFin (NormVertex p s)
  let A : Matrix (Fin n) (Fin n) Bool := Matrix.reindex e e (projectiveNormMatrix p s)
  have hn_gt : M < n := by
    rw [show n = p ^ s * (p - 1) from card_normVertex p hs]
    have hps : p ≤ p ^ s := Nat.le_self_pow hs p
    have hp1 : 1 ≤ p - 1 := by omega
    have hmul : p ≤ p ^ s * (p - 1) := by
      calc p ≤ p ^ s := hps
        _ = p ^ s * 1 := (mul_one _).symm
        _ ≤ p ^ s * (p - 1) := Nat.mul_le_mul_left _ hp1
    omega
  refine ⟨n, A, hn_gt, ?_, ?_⟩
  · rw [isRectangleFreeMatrix_reindex]
    exact isRectangleFreeMatrix_projectiveNormMatrix p hs
  · rw [orComplexity_reindex]
    exact pow_card_normVertex_le_mul_orComplexity_projectiveNormMatrix p hs

/-- **Infinitely-often strict separation over Brown's `Ω(n^{5 / 3})` exponent**: for every
constant `C : ℕ` and threshold `M : ℕ`, there exist `n > M` (infinitely often, along
`n = p ^ 3 * (p - 1)` for prime `p`) and a `7`-rectangle-free `n × n` Boolean matrix `A` with
`C * n ^ 5 < (orComplexity A) ^ 3` (that is, `orComplexity A > C^{1/3} · n^{5/3}`), strictly
beating Brown's `K_{3,3}`-free `Ω(n^{5/3})` lower bound ([Brown1966],
`CslibFrontier.Foundations.Combinatorics.BrownMatrix`).

The existential Lean type erases the matrix identity; in the proof, `A` is witnessed by a
reindexing of the `noncomputable` (via `GaloisField`) explicit matrix `projectiveNormMatrix p 3`. -/
theorem exists_gt_normGraph_beats_five_thirds (C M : ℕ) :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool),
      M < n ∧
      IsRectangleFreeMatrix A 7 ∧
      (C * n ^ 5 : ℕ) < (orComplexity A) ^ 3 := by
  obtain ⟨n, A, hn_gt, hfree, hbound⟩ :=
    exists_gt_normGraph_orComplexity_lower_bound (s := 3) (by decide) (max M (C ^ 4 * 36 ^ 12))
  obtain ⟨_, circ, _, hcirc⟩ := exists_computes_size_eq_orComplexity A
  simp only [Nat.factorial] at hfree hbound
  rw [← hcirc, ← Nat.cast_pow, ← Nat.cast_mul] at hbound
  have hbound_nat : n ^ 7 ≤ 36 ^ 4 * circ.size ^ 4 := Nat.cast_le.mp hbound
  have hnM : M < n := (le_max_left _ _).trans_lt hn_gt
  have hnC : C ^ 4 * 36 ^ 12 < n := (le_max_right _ _).trans_lt hn_gt
  have hn_pos : 0 < n := by omega
  have hpow3 : n ^ 21 ≤ 36 ^ 12 * circ.size ^ 12 := by
    calc n ^ 21 = (n ^ 7) ^ 3 := by ring
      _ ≤ (36 ^ 4 * circ.size ^ 4) ^ 3 := Nat.pow_le_pow_left hbound_nat 3
      _ = 36 ^ 12 * circ.size ^ 12 := by ring
  have hstrict : 36 ^ 12 * (C * n ^ 5) ^ 4 < 36 ^ 12 * (circ.size ^ 3) ^ 4 := by
    calc 36 ^ 12 * (C * n ^ 5) ^ 4 = (C ^ 4 * 36 ^ 12) * n ^ 20 := by ring
      _ < n * n ^ 20 := Nat.mul_lt_mul_of_pos_right hnC (pow_pos hn_pos 20)
      _ = n ^ 21 := by ring
      _ ≤ 36 ^ 12 * circ.size ^ 12 := hpow3
      _ = 36 ^ 12 * (circ.size ^ 3) ^ 4 := by ring
  have hlt4 : (C * n ^ 5) ^ 4 < (circ.size ^ 3) ^ 4 :=
    Nat.lt_of_mul_lt_mul_left hstrict
  have hlt : C * n ^ 5 < circ.size ^ 3 := by
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 4) hlt4
  refine ⟨n, A, hnM, hfree, ?_⟩
  rw [← hcirc, ← Nat.cast_pow]
  exact Nat.cast_lt.mpr hlt

end Cslib.Circuits
