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
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Valuation.LocalSubring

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
  | zero => exact ⟨0, Fin.elim0, by simp, fun _ => ⟨Fin.elim0, by simp [Ideal.span_singleton_one]⟩⟩
  | succ m ih =>
    obtain ⟨d₁, e₁, hd₁, he₁⟩ := ih (fun j => h j.castSucc) fun j => hh j.castSucc
    obtain ⟨d₂, e₂, hd₂, he₂⟩ := hh (Fin.last m)
    refine ⟨d₂ + d₁, Fin.append e₂ (fun k => h (Fin.last m) * e₁ k), by nlinarith, fun r => ?_⟩
    obtain ⟨c₁, hc₁⟩ := he₂ r
    obtain ⟨j₁, hj₁, _, hx₁, hr₁⟩ := Submodule.mem_sup.mp hc₁
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hx₁
    obtain ⟨c₂, hc₂⟩ := he₁ t
    obtain ⟨j₂, hj₂, _, hx₂, hr₂⟩ := Submodule.mem_sup.mp hc₂
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hx₂
    refine ⟨Fin.append c₁ c₂, ?_⟩
    rw [show r - ∑ k : Fin (d₂ + d₁),
        algebraMap F R (Fin.append c₁ c₂ k) * Fin.append e₂ (fun k => h (Fin.last m) * e₁ k) k =
        (j₁ + h (Fin.last m) * j₂) + (∏ j : Fin (m + 1), h j) * w by
      rw [Fin.sum_univ_add, Fin.prod_univ_castSucc]
      simp only [Fin.append_left, Fin.append_right, ← mul_left_comm (h _), ← Finset.mul_sum]
      linear_combination -hr₁ - h (Fin.last m) * hr₂]
    exact Submodule.add_mem_sup (J.add_mem hj₁ (J.mul_mem_left _ hj₂))
      (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩)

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
  let a' : Fin s → Fin s → F := fun i k => a i.castSucc (j.succAbove k)
  obtain ⟨d, e, hd, he⟩ := ih a' fun k _ _ h => Fin.castSucc_injective s (ha (j.succAbove k) h)
  let lift : MvPolynomial (Fin s) F →ₐ[F] MvPolynomial (Fin (s + 1)) F := rename (Fin.succAbove j)
  let ψ : MvPolynomial (Fin (s + 1)) F →ₐ[F] MvPolynomial (Fin s) F :=
    aeval (Fin.insertNth j (C (a (Fin.last s) j)) X)
  have hsub1 (r : MvPolynomial (Fin (s + 1)) F) :
      r - lift (ψ r) ∈ Ideal.span {X j - C (a (Fin.last s) j)} := by
    let I : Ideal (MvPolynomial (Fin (s + 1)) F) := Ideal.span {X j - C (a (Fin.last s) j)}
    refine Ideal.Quotient.eq.mp (RingHom.congr_fun
      (f := Ideal.Quotient.mk I) (g := (Ideal.Quotient.mk I).comp (lift.comp ψ).toRingHom)
      (MvPolynomial.ringHom_ext (fun _ => by simp [lift, ψ]) fun k =>
        j.succAboveCases (Ideal.Quotient.eq.mpr (by simp [I, lift, ψ]))
          (fun _ => by simp [lift, ψ]) k) r)
  have hlift : Ideal.map lift.toRingHom (Ideal.span (Set.range (prodLinearPoly a'))) ≤
      J ⊔ Ideal.span {X j - C (a (Fin.last s) j)} := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have hprod_eq : prodLinearPoly a i.castSucc =
        (X j - C (a i.castSucc j)) * lift (prodLinearPoly a' i) := by
      unfold prodLinearPoly
      rw [Fin.prod_univ_succAbove _ j]
      simp [lift, a', map_prod]
    have hmem : C (a (Fin.last s) j - a i.castSucc j) * lift (prodLinearPoly a' i) ∈
        J ⊔ Ideal.span {X j - C (a (Fin.last s) j)} := by
      rw [show C (a (Fin.last s) j - a i.castSucc j) * lift (prodLinearPoly a' i) =
          prodLinearPoly a i.castSucc - (X j - C (a (Fin.last s) j)) * lift (prodLinearPoly a' i) by
        rw [hprod_eq, map_sub]
        ring]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
        (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    change lift (prodLinearPoly a' i) ∈ J ⊔ Ideal.span {X j - C (a (Fin.last s) j)}
    simpa only [← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr fun h => Fin.castSucc_ne_last i (ha j h).symm),
      map_one, one_mul] using
      Ideal.mul_mem_left _ (C (a (Fin.last s) j - a i.castSucc j)⁻¹) hmem
  refine ⟨d, fun k => lift (e k), hd, fun r => ?_⟩
  obtain ⟨c, hc⟩ := he (ψ r)
  refine ⟨c, ?_⟩
  rw [show r - ∑ k, C (c k) * lift (e k) = (r - lift (ψ r)) + lift (ψ r - ∑ k, C (c k) * e k) by
    simp only [lift, map_sub, map_sum, map_mul, rename_C]
    ring]
  exact Submodule.add_mem _ (Submodule.mem_sup_right (hsub1 r))
    (hlift (Ideal.mem_map_of_mem lift.toRingHom hc))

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
    exact fun _ _ => ⟨1, fun _ => 1, by simp, fun r => ⟨fun _ => r.coeff 0, by
      simp [show C (r.coeff 0) = r from MvPolynomial.ext _ _ fun m => by
        simp [Subsingleton.elim m 0]]⟩⟩
  | succ s ih =>
    intro a ha
    let J : Ideal (MvPolynomial (Fin (s + 1)) F) :=
      Ideal.span (Set.range fun i : Fin s => prodLinearPoly a i.castSucc)
    rw [show Ideal.span (Set.range (prodLinearPoly a)) =
        J ⊔ Ideal.span {prodLinearPoly a (Fin.last s)} by
      rw [← Ideal.span_union]
      exact congrArg Ideal.span (Set.ext fun _ => by simp [Fin.exists_fin_succ', or_comm, eq_comm])]
    simpa only [Nat.factorial_succ, prodLinearPoly, algebraMap_eq] using
      exists_span_mod_sup_fin_prod (J := J) (K := s.factorial)
        (fun j : Fin (s + 1) => X j - C (a (Fin.last s) j))
        (fun j => exists_span_mod_prodLinearPoly_factor a ha j ih)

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
  refine card_le_one.mpr fun i₁ hi₁ i₂ hi₂ => Classical.byContradiction fun hne => ?_
  have hd : a i₂ j - a i₁ j ≠ 0 := sub_ne_zero.mpr fun h => hne (ha j h).symm
  have hlt : V.valuation (ι (C (a i₂ j - a i₁ j))) < 1 :=
    (show ι (C (a i₂ j - a i₁ j)) = (ι (X j) - ι (C (a i₁ j))) - (ι (X j) - ι (C (a i₂ j))) by
      rw [map_sub, map_sub]
      ring) ▸ (Valuation.map_sub V.valuation _ _).trans_lt
      (max_lt (mem_filter.mp hi₁).2 (mem_filter.mp hi₂).2)
  have hmul :
      V.valuation (ι (C (a i₂ j - a i₁ j))) * V.valuation (ι (C (a i₂ j - a i₁ j)⁻¹)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hd, map_one, map_one, map_one]
  exact ((mul_le_mul_right ((ValuationSubring.valuation_le_one_iff V _).mpr (hC_mem _)) _).trans_lt
    (by simpa using hlt)).ne hmul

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
  by_contra hj_not
  set bad : Finset (Fin s) := univ.filter fun k => ι (X k) ∉ V.toSubring
  have hbad_ne : bad.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ j, hj_not⟩⟩
  have hbad_gt (k) (hk : k ∈ bad) (i : Fin s) : 1 < v (ι (X k) - ι (C (a i k))) := by
    have hgt : 1 < v (ι (X k)) :=
      lt_of_not_ge (mt (ValuationSubring.valuation_le_one_iff V _).mp (mem_filter.mp hk).2)
    rwa [Valuation.map_sub_eq_of_lt_left v
      (((ValuationSubring.valuation_le_one_iff V _).mpr (hC_mem (a i k))).trans_lt hgt)]
  let smallFor (k : Fin s) : Finset (Fin s) := univ.filter fun i => v (ι (X k) - ι (C (a i k))) < 1
  have hcov_lt : #((univ \ bad).biUnion smallFor) < #(univ : Finset (Fin s)) :=
    (card_biUnion_le.trans
      (sum_le_sum fun k _ => card_small_val_le_one a ha V hC_mem k)).trans_lt <| by
      rw [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset (subset_univ bad)]
      exact Nat.sub_lt (hbad_ne.card_pos.trans_le (card_le_univ bad)) hbad_ne.card_pos
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_notMem_of_card_lt_card hcov_lt
  obtain ⟨k₀, hk₀⟩ := hbad_ne
  refine not_lt_of_ge ((ValuationSubring.valuation_le_one_iff V _).mpr (hG_mem i₀)) ?_
  simp only [prodLinearPoly, map_prod, map_sub]
  rw [← prod_sdiff (subset_univ bad), ← mul_prod_erase _ _ hk₀]
  exact ((hbad_gt k₀ hk₀ i₀).trans_le (le_mul_of_one_le_right'
    (one_le_prod fun k hk => (hbad_gt k (mem_of_mem_erase hk) i₀).le))).trans_le
    (le_mul_of_one_le_left' (one_le_prod fun k hk => le_of_not_gt fun hlt =>
      hi₀ (mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩)))

/-- Step 2b: every coordinate `X j` is integral over the subalgebra generated by `prodLinearPoly a`,
proved via the valuation-subring intersection characterization of integral closure. -/
private theorem isIntegral_X_over_range_prodLinearPoly {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j)) :
    ∀ j : Fin s,
      IsIntegral (MvPolynomial.aeval (R := F) (prodLinearPoly a)).range
        (X j : MvPolynomial (Fin s) F) := by
  let ι := algebraMap (MvPolynomial (Fin s) F) (FractionRing (MvPolynomial (Fin s) F))
  let A := (MvPolynomial.aeval (R := F) (prodLinearPoly a)).range
  let f : A →+* FractionRing (MvPolynomial (Fin s) F) := ι.comp A.val.toRingHom
  let Sgen : Set (FractionRing (MvPolynomial (Fin s) F)) :=
    Set.range (ι.comp C) ∪ Set.range fun i => ι (prodLinearPoly a i)
  have hsub : Subring.closure Sgen ≤ f.range := Subring.closure_le.mpr fun _ hx =>
    hx.elim (fun ⟨c, hc⟩ => ⟨⟨C c, C c, aeval_C _ c⟩, hc⟩)
      fun ⟨i, hi⟩ => ⟨⟨prodLinearPoly a i, X i, aeval_X _ i⟩, hi⟩
  let e : A ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => Subtype.ext (IsFractionRing.injective _ _ (congrArg Subtype.val h)),
      f.rangeRestrict_surjective⟩
  intro j
  have hmem : ι (X j) ∈ ⨅ V : {V : ValuationSubring _ // Sgen ⊆ V.toSubring}, V.val.toSubring :=
    Subring.mem_iInf.mpr fun V => valuation_X_mem_of_prodLinearPoly_mem a ha V.val
      (fun c => V.property (Or.inl ⟨c, rfl⟩)) (fun i => V.property (Or.inr ⟨i, rfl⟩)) j
  rw [iInf_valuationSubring_superset] at hmem
  obtain ⟨q, hq_monic, hq_eval⟩ := hmem
  refine ⟨q.map (e.symm.toRingHom.comp (Subring.inclusion hsub)), hq_monic.map _, ?_⟩
  apply IsFractionRing.injective (MvPolynomial (Fin s) F) (FractionRing (MvPolynomial (Fin s) F))
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    show (ι.comp (algebraMap A _)).comp (e.symm.toRingHom.comp (Subring.inclusion hsub)) =
      algebraMap (Subring.closure Sgen) _ from
      RingHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hsub y))]
  exact hq_eval

/-- Derivative of a finite product in `MvPolynomial`. -/
private theorem pderiv_prod_linear {F : Type*} [CommRing F] {s : ℕ}
    (a : Fin s → Fin s → F) (i j : Fin s) :
    pderiv j (prodLinearPoly a i) = ∏ k ∈ univ.erase j, (X k - C (a i k)) := by
  unfold prodLinearPoly
  rw [← mul_prod_erase _ _ (mem_univ j), pderiv_mul]
  have h2 : pderiv j (∏ k ∈ univ.erase j, (X k - C (a i k))) = 0 :=
    Finset.prod_induction _ (fun p => pderiv j p = 0)
      (fun _ _ h₁ h₂ => by simp [h₁, h₂]) (by simp)
      fun k hk => by simp [pderiv_X_of_ne (ne_of_mem_erase hk)]
  simp [h2]

/-- If `pderiv i P = 0` for all `i` over an algebraically closed field of prime characteristic `p`,
then `P` is a `p`-th power `Q ^ p` with `p * Q.totalDegree ≤ P.totalDegree`. -/
private theorem exists_pow_char_eq_of_pderiv_eq_zero {F : Type*} [Field F] [IsAlgClosed F]
    {s p : ℕ} [Fact p.Prime] [CharP F p] (P : MvPolynomial (Fin s) F)
    (hder : ∀ i : Fin s, pderiv i P = 0) :
    ∃ Q : MvPolynomial (Fin s) F, Q ^ p = P ∧ p * Q.totalDegree ≤ P.totalDegree := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hdvd (m) (hm : m ∈ P.support) (i : Fin s) : p ∣ m i := by
    rcases Nat.eq_zero_or_pos (m i) with hmi | hmi
    · exact hmi ▸ dvd_zero p
    · have h0 : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by simp [hder i]
      rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmi),
        ← Nat.cast_succ, Finsupp.tsub_apply, Finsupp.single_eq_same,
        Nat.succ_eq_add_one, Nat.sub_add_cancel hmi] at h0
      exact (CharP.cast_eq_zero_iff F p (m i)).mp
        ((mul_eq_zero.mp h0).resolve_left (mem_support_iff.mp hm))
  choose r hr using fun c : F => IsAlgClosed.exists_pow_nat_eq c hp_pos
  let Q : MvPolynomial (Fin s) F :=
    ∑ m ∈ P.support, monomial (m.mapRange (· / p) (Nat.zero_div p)) (r (P.coeff m))
  refine ⟨Q, ?_, ?_⟩
  · rw [← frobenius_def, map_sum]
    conv_rhs => rw [P.as_sum]
    refine sum_congr rfl fun m hm => ?_
    rw [frobenius_def, monomial_pow, hr (P.coeff m)]
    exact congrArg (fun d => monomial d (P.coeff m))
      (Finsupp.ext fun i => Nat.mul_div_cancel' (hdvd m hm i))
  · refine mul_comm Q.totalDegree p ▸ (Nat.le_div_iff_mul_le hp_pos).mp <|
      Finset.sum_induction _ (fun f : MvPolynomial (Fin s) F => f.totalDegree ≤ P.totalDegree / p)
        (fun _ _ h₁ h₂ => (totalDegree_add _ _).trans (max_le h₁ h₂)) (by simp) fun m hm =>
          (totalDegree_monomial_le _ _).trans <| (Nat.le_div_iff_mul_le hp_pos).mpr <| by
            rw [mul_comm, Finsupp.sum_mapRange_index (fun _ => rfl), Finsupp.sum, Finset.mul_sum,
              show ∑ i ∈ m.support, p * id (m i / p) = m.sum fun _ e => e from
                sum_congr rfl fun i _ => Nat.mul_div_cancel' (hdvd m hm i)]
            exact Finset.le_sup (f := fun d : Fin s →₀ ℕ => d.sum fun _ e => e) hm

/-- The Jacobian matrix `(∂g_i / ∂X_j)` of `prodLinearPoly a` has nonzero determinant because its
evaluation at the diagonal point `x₀ k = a k k` is diagonal with nonzero entries. -/
private theorem det_jacobian_prodLinearPoly_ne_zero {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j)) :
    (Matrix.of fun i j : Fin s => pderiv j (prodLinearPoly a i)).det ≠ 0 := fun hdet0 => by
  let ev₀ : MvPolynomial (Fin s) F →+* F := MvPolynomial.eval fun k => a k k
  have hdiag : (Matrix.of fun i j : Fin s => pderiv j (prodLinearPoly a i)).map ev₀ =
      Matrix.diagonal fun i => ∏ k ∈ univ.erase i, (a k k - a i k) := Matrix.ext fun i j => by
    simp only [Matrix.map_apply, Matrix.of_apply, pderiv_prod_linear, ev₀, map_prod, map_sub,
      eval_X, eval_C, Matrix.diagonal_apply]
    split_ifs with hij
    · exact hij ▸ rfl
    · exact prod_eq_zero (mem_erase.mpr ⟨hij, mem_univ i⟩) (sub_self _)
  have h0 : (∏ i : Fin s, ∏ k ∈ univ.erase i, (a k k - a i k)) = 0 := by
    rw [← Matrix.det_diagonal, ← hdiag, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0,
      map_zero]
  exact (prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr fun heq => (ne_of_mem_erase hk) (ha k heq)) h0

/-- Step 2c: over an algebraically closed field `F`, `aeval (prodLinearPoly a)` is injective. -/
private theorem injective_aeval_prodLinearPoly {F : Type*} [Field F] [IsAlgClosed F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j)) :
    Function.Injective (MvPolynomial.aeval (R := F) (prodLinearPoly a)) := by
  rw [injective_iff_map_eq_zero]
  suffices ∀ n (P : MvPolynomial (Fin s) F), P.totalDegree = n →
      aeval (R := F) (prodLinearPoly a) P = 0 → P = 0 from fun P => this P.totalDegree P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hPdeg hP0
    by_contra hPne
    have hdeg_pos : 0 < n := Nat.pos_of_ne_zero fun h0 => hPne <| by
      rw [totalDegree_eq_zero_iff_eq_C.mp (hPdeg.trans h0)] at hP0 ⊢
      simpa [algebraMap_eq] using hP0
    have hex_pderiv : ∃ i₀ : Fin s, pderiv i₀ P ≠ 0 := by
      by_contra hall
      push Not at hall
      rcases eq_or_ne (ringChar F) 0 with hchar0 | hcharp
      · have : CharP F 0 := hchar0 ▸ ringChar.charP F
        have : CharZero F := CharP.charP_to_charZero F
        rw [MvPolynomial.eq_C_of_pderiv_eq_zero hall, totalDegree_C] at hPdeg
        omega
      · have hp : (ringChar F).Prime := (CharP.char_is_prime_or_zero F _).resolve_right hcharp
        have : Fact (ringChar F).Prime := ⟨hp⟩
        have : CharP F (ringChar F) := ringChar.charP F
        obtain ⟨Q, hQ, hQdeg⟩ := exists_pow_char_eq_of_pderiv_eq_zero P hall
        have hQ0 : Q = 0 := ih Q.totalDegree (by nlinarith [hp.two_le]) Q rfl
          (eq_zero_of_pow_eq_zero (n := ringChar F) (by rw [← map_pow, hQ, hP0]))
        exact hPne (by rw [← hQ, hQ0, zero_pow hp.ne_zero])
    obtain ⟨i₀, hi₀⟩ := hex_pderiv
    have hv_ne : aeval (R := F) (prodLinearPoly a) (pderiv i₀ P) ≠ 0 := fun h0 => hi₀ <|
      ih (pderiv i₀ P).totalDegree
        ((Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le P i₀).trans_lt
          (hPdeg.symm ▸ Nat.sub_lt hdeg_pos zero_lt_one)) _ rfl h0
    let J : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) F) :=
      Matrix.of fun i j => pderiv j (prodLinearPoly a i)
    have hvJ : Matrix.vecMul (fun i => aeval (R := F) (prodLinearPoly a) (pderiv i P)) J = 0 :=
      funext fun j => by
        simp only [Matrix.vecMul, dotProduct, J, Matrix.of_apply, Pi.zero_apply]
        rw [← Cslib.ForMathlib.MvPolynomial.pderiv_aeval, hP0, map_zero]
    have hmul := congrArg (Matrix.vecMul · J.adjugate) hvJ
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hmul
    exact det_jacobian_prodLinearPoly_ne_zero a ha
      ((mul_eq_zero.mp (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hmul i₀)).resolve_right
        hv_ne)

/-- `MvPolynomial (Fin s) F` is a finite module over the subalgebra generated by
`prodLinearPoly a`. -/
private theorem moduleFinite_over_range_prodLinearPoly {F : Type*} [Field F] {s : ℕ}
    (a : Fin s → Fin s → F) (ha : ∀ j : Fin s, Function.Injective (fun i => a i j)) :
    Module.Finite (MvPolynomial.aeval (R := F) (prodLinearPoly a)).range
      (MvPolynomial (Fin s) F) := by
  let A := (MvPolynomial.aeval (R := F) (prodLinearPoly a)).range
  have htop : Algebra.adjoin A (Set.range (X : Fin s → MvPolynomial (Fin s) F)) = ⊤ :=
    eq_top_iff.mpr fun r _ => MvPolynomial.induction_on r
      (fun c => Subalgebra.algebraMap_mem _ (⟨C c, C c, aeval_C _ c⟩ : A))
      (fun _ _ => Subalgebra.add_mem _)
      (fun _ k hp => Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨k, rfl⟩))
  have hfg := fg_adjoin_of_finite (R := A) (Set.finite_range (X : Fin s → MvPolynomial (Fin s) F))
    fun _ ⟨j, hj⟩ => hj ▸ isIntegral_X_over_range_prodLinearPoly a ha j
  exact Module.finite_def.mpr (by simpa [htop] using hfg)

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
  let eA : R ≃ₐ[F] A := AlgEquiv.ofInjective _ (injective_aeval_prodLinearPoly a ha)
  have : Module.Finite A R := moduleFinite_over_range_prodLinearPoly a ha
  let gA : Fin s → A := fun i => ⟨prodLinearPoly a i, X i, aeval_X (prodLinearPoly a) i⟩
  let m₀ : Ideal A := Ideal.span (Set.range gA)
  let W : Submodule A R := Submodule.span A (Set.range e)
  have htop : W ⊔ (m₀ • (⊤ : Submodule A R)) = ⊤ := eq_top_iff.mpr fun r _ => by
    obtain ⟨c, hc⟩ := he r
    have hI : m₀ • (⊤ : Submodule A R) =
        (Ideal.span (Set.range (prodLinearPoly a))).restrictScalars A := by
      rw [Ideal.smul_top_eq_map, Ideal.map_span, ← Set.range_comp]
      rfl
    rw [show r = (∑ k, C (c k) * e k) + (r - ∑ k, C (c k) * e k) by ring]
    exact Submodule.add_mem_sup (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ (⟨C (c k), C (c k), aeval_C _ (c k)⟩ : A)
        (Submodule.subset_span ⟨k, rfl⟩)) (hI.symm ▸ hc)
  have hN_le : (⊤ : Submodule A (R ⧸ W)) ≤ m₀ • (⊤ : Submodule A (R ⧸ W)) := by
    have h := congrArg (Submodule.map W.mkQ) htop
    rw [Submodule.map_sup,
      show Submodule.map W.mkQ W = ⊥ from eq_bot_iff.mpr fun _ ⟨_, hw, h⟩ =>
        h ▸ (Submodule.Quotient.mk_eq_zero W).mpr hw,
      bot_sup_eq, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at h
    exact h.symm.le
  obtain ⟨t, ht_sub, ht_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m₀ (⊤ : Submodule A (R ⧸ W))
      Module.Finite.fg_top hN_le
  have ht_ne : t ≠ 0 := fun ht0 => by
    let ev0A : A →+* F := (MvPolynomial.eval (0 : Fin s → F)).comp eA.symm.toRingHom
    have hker : m₀ ≤ RingHom.ker ev0A := Ideal.span_le.mpr fun _ ⟨i, hi⟩ => by
      simp [← hi, ev0A, show eA.symm (gA i) = X i from
        eA.symm_apply_eq.mpr (Subtype.ext (aeval_X (prodLinearPoly a) i).symm)]
    exact (one_ne_zero (α := F)) (by simpa [ht0] using show ev0A (t - 1) = 0 from hker ht_sub)
  exact ⟨t, ht_ne, fun r => (Submodule.Quotient.mk_eq_zero W).mp
    (by simpa only [Submodule.Quotient.mk_smul] using ht_ann (Submodule.Quotient.mk r) trivial)⟩

/-- Any element `x` whose powers `1, x, ..., x^d` lie in a `d`-generated `K`-subspace has
minimal polynomial over `K` of degree at most `d`. -/
private theorem natDegree_minpoly_le_of_pows_mem_span {K E : Type*} [Field K] [Field E]
    [Algebra K E] {d : ℕ} (eE : Fin d → E) (x : E)
    (hpows : ∀ k : ℕ, x ^ k ∈ Submodule.span K (Set.range eE)) :
    (minpoly K x).natDegree ≤ d := by
  classical
  let V : Submodule K E := Submodule.span K (Set.range eE)
  have : Module.Finite K V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range eE))
  have hfinrank_le : Module.finrank K V ≤ d := by
    rw [show V = Submodule.span K ((univ.image eE : Finset E) : Set E) by simp [V]]
    exact (finrank_span_le_card _).trans (by
      simpa using card_image_le (f := eE) (s := (univ : Finset (Fin d))))
  obtain ⟨c, hsum0, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.mp
    (fun hind : LinearIndependent K (fun k : Fin (d + 1) => (⟨x ^ k.val, hpows k.val⟩ : V)) =>
      by linarith [hind.fintype_card_le_finrank, Fintype.card_fin (d + 1)])
  let q : Polynomial K := ∑ k : Fin (d + 1), Polynomial.C (c k) * Polynomial.X ^ k.val
  have hq_ne : q ≠ 0 := fun hq0 => hk₀ <| by
    simpa [q, Polynomial.coeff_C_mul_X_pow, ← Fin.ext_iff] using
      congrArg (fun p : Polynomial K => p.coeff k₀.val) hq0
  have hq_eval : Polynomial.aeval x q = 0 := by
    simpa [q, Algebra.smul_def] using congrArg Subtype.val hsum0
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hq_eval) hq_ne).trans (by nat_degree)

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
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv eA.toRingEquiv
  have : Module.Finite A R := moduleFinite_over_range_prodLinearPoly a ha
  have hθ_int : IsIntegral A θ := (Algebra.IsIntegral.of_finite A R).isIntegral θ
  obtain ⟨d, e, hd, he⟩ := exists_span_mod_prodLinearPoly a ha
  obtain ⟨t, ht_ne, ht_mul⟩ := exists_nonzero_smul_mem_span_prodLinearPoly a ha e he
  let K := FractionRing A
  let E := FractionRing R
  let _ : Algebra K E := FractionRing.liftAlgebra A E
  have : IsScalarTower A K E := FractionRing.isScalarTower_liftAlgebra A E
  let V : Submodule K E := Submodule.span K (Set.range fun k => algebraMap R E (e k))
  have hmap_smul (p : A) (x : R) :
      algebraMap R E (p • x) = algebraMap A K p • algebraMap R E x := by
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A R E,
      IsScalarTower.algebraMap_apply A K E]
  have hminK_deg : (minpoly K (algebraMap R E θ)).natDegree ≤ d :=
    natDegree_minpoly_le_of_pows_mem_span (fun k => algebraMap R E (e k)) (algebraMap R E θ)
      fun k => by
        have htr : algebraMap R E (t • θ ^ k) ∈ V := Submodule.span_induction
          (fun _ ⟨j, hj⟩ => hj ▸ Submodule.subset_span ⟨j, rfl⟩) (by simp)
          (fun _ _ _ _ hx hy => map_add (algebraMap R E) _ _ ▸ V.add_mem hx hy)
          (fun p _ _ hx => hmap_smul p _ ▸ V.smul_mem _ hx) (ht_mul (θ ^ k))
        have hinv := V.smul_mem (algebraMap A K t)⁻¹ (hmap_smul t (θ ^ k) ▸ htr)
        rwa [inv_smul_smul₀ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ht_ne),
          map_pow] at hinv
  refine ⟨(minpoly A θ).map eA.symm.toRingHom, (minpoly.monic hθ_int).map _, ?_, ?_⟩
  · rw [(minpoly.monic hθ_int).natDegree_map,
      ← (minpoly.monic hθ_int).natDegree_map (algebraMap A K),
      ← minpoly.isIntegrallyClosed_eq_field_fractions K E hθ_int]
    exact hminK_deg.trans hd
  · rw [Polynomial.eval₂_map, show φ.toRingHom.comp eA.symm.toRingHom = algebraMap A R from
      RingHom.ext fun x => congrArg Subtype.val (eA.apply_symm_apply x)]
    exact minpoly.aeval A θ

/-- Multivariate Lagrange interpolation: over any field `F`, any finite set `S ⊆ F^s` and target
values `val : (Fin s → F) → F` admit a polynomial `θ` agreeing with `val` on `S`. -/
private theorem exists_mvPolynomial_eval_eq_on {F : Type*} [Field F] {s : ℕ}
    (S : Finset (Fin s → F)) (val : (Fin s → F) → F) :
    ∃ θ : MvPolynomial (Fin s) F, ∀ z ∈ S, MvPolynomial.eval z θ = val z := by
  classical
  let L (x : Fin s → F) : MvPolynomial (Fin s) F :=
    ∏ j : Fin s, ∏ y ∈ S.filter (fun y => y j ≠ x j), C (x j - y j)⁻¹ * (X j - C (y j))
  refine ⟨∑ x ∈ S, C (val x) * L x, fun z hz => ?_⟩
  simp only [map_sum, map_mul, eval_C]
  rw [sum_eq_single z]
  · suffices eval z (L z) = 1 by rw [this, mul_one]
    simp only [L, map_prod, map_mul, eval_C, map_sub, eval_X]
    exact prod_eq_one fun j _ => prod_eq_one fun y hy =>
      inv_mul_cancel₀ (sub_ne_zero.mpr (mem_filter.mp hy).2.symm)
  · intro x _ hxz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hxz.symm
    have h0 : eval z (L x) = 0 := by
      simp only [L, map_prod]
      exact prod_eq_zero (mem_univ j) (prod_eq_zero (mem_filter.mpr ⟨hz, hj⟩) (by simp))
    rw [h0, mul_zero]
  · exact fun h => absurd hz h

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
  let emb : (Fin s → F) ↪ (Fin s → F') :=
    ⟨fun x j => ι (x j), fun _ _ h => funext fun j => ι.injective (congrFun h j)⟩
  set S' : Finset (Fin s → F') := S.map emb
  have hS' : ∀ z ∈ S', ∀ i : Fin s, (∏ j : Fin s, (z j - ι (a i j))) = ι (b i) := fun z hz i => by
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    change (∏ j : Fin s, (ι (x j) - ι (a i j))) = ι (b i)
    simpa [map_prod] using congrArg ι (hS x hx i)
  let val (z : Fin s → F') : F' :=
    if hz : z ∈ S' then Infinite.natEmbedding F' (Fintype.equivFin S' ⟨z, hz⟩) else 0
  have hval_inj : Set.InjOn val (S' : Set (Fin s → F')) := fun _ hz₁ _ hz₂ heq => by
    simp only [val, mem_coe.mp hz₁, mem_coe.mp hz₂, ↓reduceDIte] at heq
    exact congrArg Subtype.val
      ((Fintype.equivFin S').injective (Fin.ext ((Infinite.natEmbedding F').injective heq)))
  obtain ⟨θ, hθ⟩ := exists_mvPolynomial_eval_eq_on S' val
  obtain ⟨μ, hμ_monic, hμ_deg, hμ_eval⟩ := exists_monic_annihilator_le_factorial
    (fun i j => ι (a i j)) (fun j _ _ h => ha j (ι.injective h)) θ
  calc #S = #S' := (card_map emb).symm
    _ ≤ (μ.map (MvPolynomial.eval (ι ∘ b))).natDegree :=
        Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (hμ_monic.map _).ne_zero
          hval_inj fun z hz => by
            have hcomp : (MvPolynomial.eval z).comp
                (aeval (R := F') (prodLinearPoly fun i j => ι (a i j))).toRingHom =
                  MvPolynomial.eval (ι ∘ b) :=
              MvPolynomial.ringHom_ext (fun _ => by simp) fun i => by
                simpa [prodLinearPoly, map_prod] using hS' z hz i
            have hev := congrArg (MvPolynomial.eval z) hμ_eval
            rwa [map_zero, Polynomial.hom_eval₂, hcomp, ← Polynomial.eval_map, hθ z hz] at hev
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
    ZMod.card p, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range,
    Nat.geomSum_eq (Fact.out : p.Prime).one_lt]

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
  let emb : GaloisField p s ↪ (Fin s → GaloisField p s) :=
    ⟨fun y j => y ^ (p ^ j.val), fun _ _ h => by
      simpa using congrFun h ⟨0, Nat.pos_of_ne_zero hs⟩⟩
  simpa only [card_map] using card_prod_linear_system_le_factorial
    (fun i j : Fin s => (u i) ^ (p ^ j.val))
    (fun j _ _ h => hu (sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := p ^ j.val) <| by
      simpa [sub_pow_char_pow (R := GaloisField p s) (p := p)] using sub_eq_zero.mpr h)))
    (fun i => algebraMap (ZMod p) (GaloisField p s) (r i)) (S.map emb) fun x hx i => by
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      rw [← hS y hy i, algebraMap_norm_galoisField_eq_prod hs]
      exact prod_congr rfl fun j _ =>
        (sub_pow_char_pow (R := GaloisField p s) (p := p) (n := j.val) (x := y) (y := u i)).symm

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
  have hbij : #(univ.filter fun v : NormVertex p s => projectiveNormMatrix p s u v = true) =
      #((univ : Finset (GaloisField p s)).erase (-u.coord)) := by
    refine card_bij (fun v _ => v.coord) (fun v hv => mem_erase.mpr ⟨fun hneg => ?_, mem_univ _⟩)
      (fun _ hv₁ _ hv₂ hc => NormVertex.ext hc (mul_left_cancel (a := u.unit) (Units.ext ?_)))
      (fun b hb => ?_)
    · exact Units.ne_zero (u.unit * v.unit) <| by
        simpa [hneg] using ((projectiveNormMatrix_apply p s u v).mp (mem_filter.mp hv).2).symm
    · rw [← (projectiveNormMatrix_apply p s u _).mp (mem_filter.mp hv₁).2,
        ← (projectiveNormMatrix_apply p s u _).mp (mem_filter.mp hv₂).2, hc]
    · have hnorm_ne : Algebra.norm (ZMod p) (u.coord + b) ≠ 0 :=
        mt Algebra.norm_eq_zero_iff.mp fun h0 =>
          (mem_erase.mp hb).1 (eq_neg_of_add_eq_zero_right h0)
      exact ⟨⟨b, u.unit⁻¹ * Units.mk0 _ hnorm_ne⟩,
        mem_filter.mpr ⟨mem_univ _, (projectiveNormMatrix_apply p s u _).mpr (by simp)⟩, rfl⟩
  rw [hbij, card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card,
    GaloisField.card p s hs]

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
  have hsum_ne : u₀.coord + v.coord ≠ 0 := fun hzero =>
    Units.ne_zero (u₀.unit * v.unit) (by rw [← h0, hzero, Algebra.norm_zero])
  have hfactor : (u₀.coord + v.coord)⁻¹ - (-(u.coord - u₀.coord)⁻¹) =
      (u.coord + v.coord) * (u₀.coord + v.coord)⁻¹ * (u.coord - u₀.coord)⁻¹ := by
    rw [sub_neg_eq_add]
    field_simp [hsum_ne, hdiff]
    ring
  rw [hfactor, map_mul, map_mul, Algebra.norm_inv, Algebra.norm_inv, hu, h0]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp [Units.ne_zero v.unit, Units.ne_zero u₀.unit]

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
  have hnorm_eq (u) (hu : u ∈ I) (v) (hv : v ∈ J) :=
    (projectiveNormMatrix_apply p s u v).mp (hall u hu v hv)
  obtain ⟨v₀, hv₀⟩ := card_pos.mp (show 0 < #J by omega)
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (show 0 < #I by omega)
  have hcoord_inj_I : Set.InjOn NormVertex.coord (I : Set (NormVertex p s)) :=
    fun u₁ hu₁ u₂ hu₂ hcoord => NormVertex.ext hcoord <| mul_right_cancel <| Units.ext <| by
      rw [← hnorm_eq u₁ hu₁ v₀ hv₀, ← hnorm_eq u₂ hu₂ v₀ hv₀, hcoord]
  let eI : Fin s ≃ (I.erase u₀) :=
    (finCongr (by rw [Fintype.card_coe, card_erase_of_mem hu₀, hI, Nat.add_sub_cancel])).symm.trans
      (Fintype.equivFin (I.erase u₀)).symm
  let yMap : NormVertex p s → GaloisField p s := fun v => (u₀.coord + v.coord)⁻¹
  have hy_inj : Set.InjOn yMap (J : Set (NormVertex p s)) := fun v₁ hv₁ v₂ hv₂ heq =>
    NormVertex.ext (add_left_cancel (inv_injective heq)) <| mul_left_cancel <| Units.ext <| by
      rw [← hnorm_eq u₀ hu₀ v₁ hv₁, ← hnorm_eq u₀ hu₀ v₂ hv₂, add_left_cancel (inv_injective heq)]
  let diff (i : Fin s) := (eI i).val.coord - u₀.coord
  have hw_inj : Function.Injective (fun i : Fin s => -(diff i)⁻¹) := fun i₁ i₂ h =>
    eI.injective <| Subtype.ext <| hcoord_inj_I
      (mem_of_mem_erase (eI i₁).property) (mem_of_mem_erase (eI i₂).property)
      (sub_left_injective (inv_injective (neg_injective h)))
  have hle : #(J.image yMap) ≤ s.factorial :=
    card_norm_system_le_factorial hs _ hw_inj
      (fun i => (((eI i).val.unit * u₀.unit⁻¹ : (ZMod p)ˣ) : ZMod p) *
        (Algebra.norm (ZMod p) (diff i))⁻¹)
      (J.image yMap) fun y hy i => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
        exact norm_mobius_eq_of_projectiveNormMatrix (hnorm_eq u₀ hu₀ v hv)
          (hnorm_eq (eI i).val (mem_of_mem_erase (eI i).property) v hv) fun h0 =>
            (mem_erase.mp (eI i).property).1
              (hcoord_inj_I (mem_of_mem_erase (eI i).property) hu₀ (sub_eq_zero.mp h0))
  rw [card_image_of_injOn hy_inj, hJ] at hle
  omega

/-- Every `projectiveNormMatrix p s` (`s ≠ 0`) is `(s! + 1)`-rectangle-free
(`IsRectangleFreeMatrix (projectiveNormMatrix p s) (s! + 1)`), following [AlonRonyaiSzabo1999],
Section 4, Theorem 5 and [KollarRonyaiSzabo1996], Theorem 3.3. -/
theorem isRectangleFreeMatrix_projectiveNormMatrix (p : ℕ) [Fact p.Prime] {s : ℕ} (hs : s ≠ 0) :
    IsRectangleFreeMatrix (projectiveNormMatrix p s) (s.factorial + 1) := by
  intro I J hI hJ hall
  obtain ⟨I', hI'sub, hI'card⟩ :=
    exists_subset_card_eq (s := I) (hI ▸ Nat.add_le_add_right (Nat.self_le_factorial s) 1)
  exact not_exists_allTrue_submatrix_projectiveNormMatrix p hs I' J hI'card hJ
    fun u hu v hv => hall u (hI'sub hu) v hv

/-! ### Section 3: Unbounded-depth monotone `OR`-circuit wire lower bounds -/

/-- Exact asymmetric Nechiporuk wire lower bound for `projectiveNormMatrix p s` (`s ≠ 0`):
`p ^ s * (p - 1) * (p ^ s - 1) ≤ s * s! * orComplexity (projectiveNormMatrix p s)`. -/
theorem weight_le_mul_orComplexity_projectiveNormMatrix (p : ℕ) [Fact p.Prime] {s : ℕ}
    (hs : s ≠ 0) :
    (p ^ s * (p - 1) * (p ^ s - 1) : ℕ) ≤
      (s * s.factorial : ℕ) * orComplexity (projectiveNormMatrix p s) := by
  simpa only [boolMatrixWeight_projectiveNormMatrix p hs, Nat.add_sub_cancel] using
    boolMatrixWeight_le_mul_orComplexity_of_bipartiteFree (k := s + 1) (l := s.factorial + 1)
      (by omega) (Nat.succ_le_succ (Nat.factorial_pos s))
      (not_exists_allTrue_submatrix_projectiveNormMatrix p hs)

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
  rw [← hCs, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, card_normVertex p hs]
  set N := p ^ s * (p - 1)
  have hps_ge2 : 2 ≤ p ^ s := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hs p)
  have hNs_le : N ^ s ≤ (2 * (p ^ s - 1)) ^ (s + 1) :=
    (Nat.pow_le_pow_left (pow_succ p s ▸ Nat.mul_le_mul_left _ (Nat.sub_le p 1)) s).trans <|
      (show (p ^ (s + 1)) ^ s = (p ^ s) ^ (s + 1) by rw [← pow_mul, ← pow_mul, mul_comm]).trans_le
        (Nat.pow_le_pow_left (by omega) (s + 1))
  have hW : N * (p ^ s - 1) ≤ s * s.factorial * C.size := by
    simpa only [← hCs, ← Nat.cast_mul, Nat.cast_le] using
      weight_le_mul_orComplexity_projectiveNormMatrix p hs
  calc N ^ (2 * s + 1) = N ^ (s + 1) * N ^ s := by
        rw [← pow_add, show s + 1 + s = 2 * s + 1 by omega]
    _ ≤ N ^ (s + 1) * (2 * (p ^ s - 1)) ^ (s + 1) := Nat.mul_le_mul_left _ hNs_le
    _ = (2 * (N * (p ^ s - 1))) ^ (s + 1) := by rw [← mul_pow, mul_left_comm]
    _ ≤ (2 * (s * s.factorial * C.size)) ^ (s + 1) :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hW) (s + 1)
    _ = (2 * s * s.factorial) ^ (s + 1) * C.size ^ (s + 1) := by
        rw [← mul_assoc, ← mul_assoc, mul_pow]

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
  refine ⟨n, Matrix.reindex e e (projectiveNormMatrix p s), ?_,
    (isRectangleFreeMatrix_reindex e e _ _).mpr (isRectangleFreeMatrix_projectiveNormMatrix p hs),
    by simpa only [orComplexity_reindex] using
      pow_card_normVertex_le_mul_orComplexity_projectiveNormMatrix p hs⟩
  exact (show M < p by omega).trans_le <| (Nat.le_self_pow hs p).trans <|
    (Nat.le_mul_of_pos_right _ (by omega)).trans_eq (card_normVertex p hs).symm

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
  rw [← hcirc, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at hbound
  refine ⟨n, A, (le_max_left _ _).trans_lt hn_gt, hfree, ?_⟩
  rw [← hcirc, ← Nat.cast_pow, Nat.cast_lt]
  refine (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
    (Nat.lt_of_mul_lt_mul_left (a := 36 ^ 12) ?_)
  calc 36 ^ 12 * (C * n ^ 5) ^ 4 = (C ^ 4 * 36 ^ 12) * n ^ 20 := by ring
    _ < n * n ^ 20 :=
        Nat.mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt hn_gt) (pow_pos (by omega) 20)
    _ = (n ^ 7) ^ 3 := by ring
    _ ≤ (36 ^ 4 * circ.size ^ 4) ^ 3 := Nat.pow_le_pow_left hbound 3
    _ = 36 ^ 12 * (circ.size ^ 3) ^ 4 := by ring

end Cslib.Circuits
