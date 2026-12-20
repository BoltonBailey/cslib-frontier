/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.Waring.Basic
public import CslibFrontier.Computability.Circuit.SumOfTerms.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.Catalecticant
public import CslibFrontier.Foundations.Data.MvPolynomial.MixedOperator
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Computability.Circuit.Arithmetic.SeparatingModule
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Ring

/-!
# Differential apolarity, exact monomial Waring rank, and border Waring bounds

This module develops three pillars of symmetric tensor (Waring) complexity over any
characteristic-zero field `K` (including `ℚ`), building on the differential operator
`MvPolynomial.mixedOp (fun _ => True)` from `MixedOperator.lean`:

1. **Differential apolarity and exact monomial Waring rank
   ([CarliniCatalisanoGeramita2012, Section 3], [Fischer1994]):**
   We prove the monomial falling-factorial action (`mixedOp_monomial_monomial`) and the exact power
   rule (`mixedOp_linearCombination_pow`) for `MvPolynomial.mixedOp (fun _ => True)` acting on
   `d`-th powers of linear forms. Using only partial differentiation and finite-dimensional linear
   independence (no Hilbert functions or algebraic closure), we establish the sharp lower bound
   `∏_{i ≠ i₀} (a i + 1) ≤ indices.card` for every Waring representation of a monomial
   `∏ j : Fin (n + 1), X j ^ a j` with `1 ≤ a i₀` (`prod_succ_le_card_of_waring_monomial`).
   We pair this with matching exact upper bounds:
   * Fischer's explicit `2 ^ n`-term representation of the squarefree monomial `∏ j, X j` valid
     over every `[Field K] [CharZero K]` ([Fischer1994], `exists_waring_prod_X_two_pow`), together
     with the `SumOfTerms` circuit endpoint `two_pow_le_cost_prod_X` (sharpening `Waring.lean`'s
     `choose (n + 1) k` to the exact Waring rank `2 ^ n`);
   * an explicit discrete-Fourier representation of any monomial `∏ j, X j ^ a j`
     (`a 0 ≤ a i.succ`) given primitive `(a i.succ + 1)`-st roots of unity
     (`exists_waring_monomial_of_primitiveRoots`) and unconditionally over every
     `[IsAlgClosed K] [CharZero K]` (`exists_waring_monomial_isAlgClosed`).
2. **Unrestricted-pole-order `K⸨X⸩` border Waring lower bounds
   ([LandsbergTeitler2009, Sections 3, 9 & 11, Remark 6.5, Theorems 11.2–11.3]):**
   Combining `rank_map_evalTest_le_of_approximates` ([Grochow2015, Section 3]) with
   `MvPolynomial.catalecticant_linearCombination_pow` over `K⸨X⸩` yields the general catalecticant
   border-Waring bound `rank_catalecticant_le_card_of_approximates` for unrestricted-pole-order
   approximations `Approximates` (defined in `Border.lean`). Applications:
   * squarefree monomial border bounds `choose_le_card_of_border_waring_prod_X` and
     `four_pow_lt_mul_card_of_border_waring_prod_X`;
   * exact border Waring rank `∏ i : Fin n, (a i.succ + 1)` for dominated monomials
     `∑ i, a i.succ ≤ a 0` via the `(k, d - k)`-catalecticant lower bound
     (`prod_succ_le_card_of_border_waring_monomial`, [LandsbergTeitler2009, Theorem 11.3]) and a
     pure-`K⸨X⸩` finite-difference upper bound requiring zero roots of unity
     (`exists_border_waring_monomial`, [LandsbergTeitler2009, Theorem 11.2], valid over `ℚ`);
   * diagonal `k`-matching catalecticant lower bounds `(n.choose k) ^ 2 ≤ indices.card`
     (and `16 ^ m < m ^ 2 * indices.card` at `n = 2 * m`, `m ≥ 4`) for both the generic determinant
     `(genericMatrix K n).det` and the generic permanent `(genericMatrix K n).permanent`, in both
     exact and unrestricted-pole-order border Waring models ([LandsbergTeitler2009, Section 9]).
3. **Exact-vs-border Waring rank separations over every `[Field K] [CharZero K]`:**
   * Binary monomials `X 0 ^ b * X 1 ^ a` (`1 ≤ a ≤ b`): exact border rank `a + 1` vs. exact
     Waring rank `≥ b + 1` (`binary_monomial_waring_border_separation`).
   * Dominated squarefree-tail family `X 0 ^ a₀ * ∏ i : Fin n, X i.succ` (`1 ≤ n ≤ a₀`): exact
     border rank `2 ^ n` vs. exact Waring rank `≥ (a₀ + 1) * 2 ^ (n - 1)`
     (`dominated_tail_waring_border_separation`).

## Scope

All Waring lower and upper bounds assume `[CharZero K]` (genuine requirement: in characteristic
`p`, `p`-th powers of linear forms span only `p`-th powers of variables). For
`X 0 ^ a₀ * ∏ i : Fin n, X i.succ`, the total degree is `d = a₀ + n`, so `a₀ = n ^ c` has
polynomial degree `n ^ c + n` and multiplicative gap `(n ^ c + 1) / 2`, whereas `a₀ = 2 ^ n` has
exponential degree `2 ^ n + n` and multiplicative gap strictly exceeding `2 ^ (n - 1)`.

## Main results

* `Cslib.Circuits.Waring.mixedOp_monomial_monomial`,
  `Cslib.Circuits.Waring.mixedOp_linearCombination_pow`: monomial falling-factorial action and
  exact differential apolar power rule for `MvPolynomial.mixedOp (fun _ => True)`.
* `Cslib.Circuits.Waring.prod_succ_le_card_of_waring_monomial`,
  `Cslib.Circuits.Waring.two_pow_le_card_prod_X`, `Cslib.Circuits.Waring.two_pow_le_cost_prod_X`,
  `Cslib.Circuits.Waring.exists_waring_prod_X_two_pow`,
  `Cslib.Circuits.Waring.exists_waring_monomial_of_primitiveRoots`,
  `Cslib.Circuits.Waring.exists_waring_monomial_isAlgClosed`: exact monomial Waring rank bounds.
* `Cslib.Circuits.Waring.rank_catalecticant_le_card_of_approximates`: general unrestricted-pole
  `K⸨X⸩` catalecticant border-Waring lower bound.
* `Cslib.Circuits.Waring.choose_le_card_of_border_waring_prod_X`,
  `Cslib.Circuits.Waring.four_pow_lt_mul_card_of_border_waring_prod_X`,
  `Cslib.Circuits.Waring.prod_succ_le_card_of_border_waring_monomial`,
  `Cslib.Circuits.Waring.exists_border_waring_monomial`,
  `Cslib.Circuits.Waring.choose_sq_le_card_of_border_waring_det`,
  `Cslib.Circuits.Waring.choose_sq_le_card_of_border_waring_permanent`,
  `Cslib.Circuits.Waring.choose_sq_le_card_of_waring_det`,
  `Cslib.Circuits.Waring.choose_sq_le_card_of_waring_permanent`,
  `Cslib.Circuits.Waring.sixteen_pow_lt_mul_card_of_border_waring_det`,
  `Cslib.Circuits.Waring.sixteen_pow_lt_mul_card_of_border_waring_permanent`: border and exact
  catalecticant Waring bounds.
* `Cslib.Circuits.Waring.binary_monomial_waring_border_separation`,
  `Cslib.Circuits.Waring.dominated_tail_waring_border_separation`: exact-vs-border separations.

## References

* [E. Carlini, M. V. Catalisano, and A. V. Geramita, *The solution to the Waring problem for
  monomials and the sum of coprime monomials*, Section 3][CarliniCatalisanoGeramita2012]
* [I. Fischer, *Sums of Like Powers of Multivariate Linear Forms*][Fischer1994]
* [J. M. Landsberg and Z. Teitler, *On the ranks and border ranks of symmetric tensors*,
  Sections 3, 9 & 11, Remark 6.5, Theorems 11.2–11.3][LandsbergTeitler2009]
* [S. Schlesinger, *Algebraic circuit formalizations in Complexitylib*][Schlesinger2026Algebraic]
* [J. A. Grochow, *Unifying and Generalizing Known Lower Bounds via Geometric Complexity
  Theory*, Section 3][Grochow2015]
-/

public section

namespace Cslib.Circuits.Waring

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped BigOperators LaurentSeries

universe u

/-! ### Part 1: Differential apolar action via `MvPolynomial.mixedOp` -/

section ApolarAction

variable {σ K : Type*} [CommSemiring K]

private theorem mixedOp_X_pow_monomial (v : σ) (e : ℕ) (α : σ →₀ ℕ) (r : K) :
    mixedOp (fun _ : σ => True) (X v ^ e) (monomial α r) =
      if e ≤ α v then
        monomial (α - Finsupp.single v e) (r * ((α v).descFactorial e : K))
      else 0 := by
  classical
  induction e with
  | zero =>
    simp only [pow_zero, map_one, one_apply_eq_self, Nat.zero_le, ↓reduceIte,
      Finsupp.single_zero, tsub_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one]
  | succ e ih =>
    rw [pow_succ', map_mul, mul_apply_eq_comp, ih]
    by_cases h1 : e ≤ α v
    · rw [ite_eq_left h1, mixedOp_X_of_pos trivial, pderiv_monomial]
      by_cases h2 : e + 1 ≤ α v
      · rw [ite_eq_left h2, show α - Finsupp.single v e - Finsupp.single v 1 =
            α - Finsupp.single v (e + 1) by
              ext w
              simp only [Finsupp.tsub_apply, Finsupp.single_apply]
              split_ifs <;> omega,
          Finsupp.tsub_apply, Finsupp.single_eq_same, mul_assoc, ← Nat.cast_mul,
          mul_comm ((α v).descFactorial e), ← Nat.descFactorial_succ]
      · rw [ite_eq_right h2, Finsupp.tsub_apply, Finsupp.single_eq_same,
          show α v - e = 0 by omega, Nat.cast_zero, mul_zero, monomial_zero]
    · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ e + 1 ≤ α v), map_zero]

/-- Monomial-on-monomial differential apolar contraction:
`(monomial β c)(∂) (monomial α r) = (c * r * ∏ v, (α v).descFactorial (β v)) • X ^ (α - β)` when
`β ≤ α`, and `0` otherwise. -/
theorem mixedOp_monomial_monomial (β α : σ →₀ ℕ) (c r : K) :
    mixedOp (fun _ : σ => True) (monomial β c) (monomial α r) =
      if β ≤ α then
        monomial (α - β) (c * r * ((β.prod fun v e => (α v).descFactorial e : ℕ) : K))
      else 0 := by
  classical
  induction β using Finsupp.induction with
  | zero =>
    simp only [monomial_zero', mixedOp_C, smul_monomial, smul_eq_mul, zero_le, ↓reduceIte,
      tsub_zero, Finsupp.prod_zero_index, Nat.cast_one, mul_one]
  | single_add v e β' hv _ ih =>
    have hmon : monomial (Finsupp.single v e + β') c = X v ^ e * monomial β' c := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [hmon, map_mul, mul_apply_eq_comp, ih]
    have hβ'v : β' v = 0 := Finsupp.notMem_support_iff.mp hv
    have hle_iff : Finsupp.single v e + β' ≤ α ↔ e ≤ α v ∧ β' ≤ α := by
      refine ⟨fun h => ⟨by simpa [hβ'v] using h v, fun w => (le_add_left le_rfl).trans (h w)⟩,
        fun ⟨hev, hβ'⟩ w => ?_⟩
      simp only [add_apply, Finsupp.single_apply]
      split_ifs with hvw
      · subst hvw
        simpa only [hβ'v, add_zero] using hev
      · simpa only [zero_add] using hβ' w
    by_cases hβ' : β' ≤ α
    · rw [ite_eq_left hβ', mixedOp_X_pow_monomial, Finsupp.tsub_apply, hβ'v, tsub_zero]
      by_cases hev : e ≤ α v
      · rw [ite_eq_left hev, ite_eq_left (hle_iff.mpr ⟨hev, hβ'⟩), tsub_tsub, add_comm β']
        have hdisj : Disjoint (Finsupp.single v e).support β'.support :=
          Finset.disjoint_left.mpr fun w hw =>
            (Finset.mem_singleton.mp (Finsupp.support_single_subset hw)) ▸ hv
        rw [Finsupp.prod_add_index_of_disjoint hdisj,
          Finsupp.prod_single_index (h := fun w m => (α w).descFactorial m)
            (Nat.descFactorial_zero (α v)), Nat.cast_mul]
        congr 1
        ring
      · rw [ite_eq_right hev, ite_eq_right fun h => hev (hle_iff.mp h).1]
    · rw [ite_eq_right hβ', ite_eq_right fun h => hβ' (hle_iff.mp h).2, map_zero]

/-- Monomial apolar contraction on a `d`-th power of a linear form, valid for all `d : ℕ`. -/
private theorem mixedOp_monomial_linearCombination_pow [Fintype σ]
    (β : σ →₀ ℕ) (d : ℕ) (a : σ → K) :
    mixedOp (fun _ : σ => True) (monomial β (1 : K)) ((∑ j, C (a j) * X j) ^ d) =
      C ((d.descFactorial (β.sum fun _ e => e) : K) * β.prod fun v e => a v ^ e) *
        (∑ j, C (a j) * X j) ^ (d - β.sum fun _ e => e) := by
  classical
  let L : MvPolynomial σ K := ∑ j, C (a j) * X j
  have hX : ∀ (v : σ) (m : ℕ),
      mixedOp (fun _ : σ => True) (X v) (L ^ m) = C ((m : K) * a v) * L ^ (m - 1) := by
    intro v m
    cases m with
    | zero =>
      rw [pow_zero, mixedOp_X_of_pos trivial, pderiv_one]
      simp
    | succ m =>
      rw [mixedOp_X_of_pos trivial, (pderiv v).leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul,
        show pderiv v L = C (a v) by simp [L, pderiv_X, Pi.single_apply], map_mul, map_natCast]
      ring
  have hstep : ∀ (v : σ) (e k : ℕ) (c : K),
      mixedOp (fun _ : σ => True) (X v ^ e) (C ((d.descFactorial k : K) * c) * L ^ (d - k)) =
        C ((d.descFactorial (e + k) : K) * (a v ^ e * c)) * L ^ (d - (e + k)) := by
    intro v e k c
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ', map_mul (mixedOp _), mul_apply_eq_comp, ih, ← smul_eq_C_mul, map_smul, hX,
        smul_eq_C_mul, ← mul_assoc, ← map_mul, Nat.sub_sub, show e + 1 + k = (e + k) + 1 by omega,
        Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      congr 2
      ring
  induction β using Finsupp.induction with
  | zero => simp [monomial_zero']
  | single_add v e β' _ _ ih =>
    rw [show monomial (Finsupp.single v e + β') (1 : K) = X v ^ e * monomial β' 1 by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul],
      map_mul, mul_apply_eq_comp, ih, hstep,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun w m => a w ^ m) (pow_zero _)]

/-- **Exact differential apolar power rule**: for every homogeneous polynomial `D` of degree `k`
and every `d : ℕ`,
`D(∂) ((∑ j, a j * X j) ^ d) = d.descFactorial k * (eval a D) * (∑ j, a j * X j) ^ (d - k)`. -/
theorem mixedOp_linearCombination_pow [Fintype σ]
    {D : MvPolynomial σ K} {k d : ℕ} (hD : D.IsHomogeneous k) (a : σ → K) :
    mixedOp (fun _ : σ => True) D ((∑ j, C (a j) * X j) ^ d) =
      C ((d.descFactorial k : K) * eval a D) * (∑ j, C (a j) * X j) ^ (d - k) := by
  classical
  conv_lhs => rw [D.as_sum]
  rw [map_sum, LinearMap.sum_apply]
  have hterm : ∀ β ∈ D.support,
      mixedOp (fun _ : σ => True) (monomial β (D.coeff β)) ((∑ j, C (a j) * X j) ^ d) =
        C ((d.descFactorial k : K) * (D.coeff β * β.prod fun v e => a v ^ e)) *
          (∑ j, C (a j) * X j) ^ (d - k) := by
    intro β hβ
    have hdeg : β.sum (fun _ e => e) = k := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] using
        hD (mem_support_iff.mp hβ)
    rw [show monomial β (D.coeff β) = C (D.coeff β) * monomial β (1 : K) by
        rw [← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one],
      map_mul, mul_apply_eq_comp, mixedOp_monomial_linearCombination_pow β d a, hdeg,
      mixedOp_C, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    congr 2
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, eval_eq]
  rfl

end ApolarAction

/-! ### Part 2: Exact Waring rank of every monomial -/

section MonomialWaringRank

/-- Exponent vector corresponding to a tuple `a : Fin m → ℕ`. -/
private noncomputable def tupleExp {m : ℕ} (a : Fin m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

@[simp] private theorem tupleExp_apply {m : ℕ} (a : Fin m → ℕ) (i : Fin m) :
    tupleExp a i = a i := rfl

private theorem tupleExp_sum {m : ℕ} (a : Fin m → ℕ) :
    (tupleExp a).sum (fun _ e => e) = ∑ j : Fin m, a j :=
  Finsupp.sum_fintype _ _ fun _ => rfl

/-- Applying `(X 0 ^ a 0)(∂)` to a Waring sum removes terms with `coefficients ℓ 0 = 0` and
normalizes the surviving terms to leading coefficient `1`. -/
private theorem mixedOp_X_pow_waring_sum {K ι : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (a : Fin (n + 1) → ℕ) (ha0 : 1 ≤ a 0) (indices : Finset ι)
    (scale : ι → K) (coefficients : ι → Fin (n + 1) → K) :
    let d : ℕ := ∑ j : Fin (n + 1), a j
    let d' : ℕ := ∑ i : Fin n, a i.succ
    let S₁ : Finset ι := indices.filter fun ℓ => coefficients ℓ 0 ≠ 0
    let βExt : ι → Fin (n + 1) → K := fun ℓ =>
      Fin.cons (α := fun _ => K) 1 fun i => coefficients ℓ i.succ / coefficients ℓ 0
    let c' : ι → K := fun ℓ => scale ℓ * (d.descFactorial (a 0) : K) * (coefficients ℓ 0) ^ d
    mixedOp (fun _ : Fin (n + 1) => True) (X (0 : Fin (n + 1)) ^ a 0)
        (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ d) =
      ∑ ℓ ∈ S₁, C (c' ℓ) * (∑ j : Fin (n + 1), C (βExt ℓ j) * X j) ^ d' := by
  intro d d' S₁ βExt c'
  have hd_eq : d = a 0 + d' := Fin.sum_univ_succ a
  have hd_sub : d - a 0 = d' := by omega
  have hhom : ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) K) ^ a 0).IsHomogeneous (a 0) := by
    simpa only [one_mul] using (isHomogeneous_X K (0 : Fin (n + 1))).pow (a 0)
  rw [map_sum]
  have hrewrite : ∀ ℓ ∈ indices,
      mixedOp (fun _ : Fin (n + 1) => True) (X (0 : Fin (n + 1)) ^ a 0)
          (C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ d) =
        if coefficients ℓ 0 ≠ 0 then
          C (c' ℓ) * (∑ j : Fin (n + 1), C (βExt ℓ j) * X j) ^ d'
        else 0 := by
    intro ℓ _
    rw [← smul_eq_C_mul, map_smul, mixedOp_linearCombination_pow hhom (coefficients ℓ), hd_sub,
      map_pow, eval_X, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    split_ifs with h0
    · have hlin : ∑ j : Fin (n + 1), C (coefficients ℓ j) * X j =
          C (coefficients ℓ 0) * ∑ j : Fin (n + 1), C (βExt ℓ j) * X j := by
        rw [Finset.mul_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
        congr 1
        · simp only [βExt, Fin.cons_zero, map_one, one_mul]
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp only [βExt, Fin.cons_succ, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ h0]
      rw [hlin, mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
      congr 2
      simp only [c', hd_eq, pow_add]
      ring
    · push Not at h0
      rw [h0, zero_pow (by omega), mul_zero, mul_zero, map_zero, zero_mul]
  rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter]

/-- Applying `(X 0 ^ a 0)(∂)` to `∏ j, X j ^ a j` strips `X 0 ^ a 0` and multiplies by `(a 0)!`. -/
private theorem mixedOp_X_pow_prod_X_pow {K : Type*} [CommSemiring K] {n : ℕ}
    (a : Fin (n + 1) → ℕ) :
    mixedOp (fun _ : Fin (n + 1) => True) (X (0 : Fin (n + 1)) ^ a 0)
        (∏ j : Fin (n + 1), (X j : MvPolynomial (Fin (n + 1)) K) ^ a j) =
      monomial (tupleExp (Fin.cons 0 fun i => a i.succ)) ((a 0).factorial : K) := by
  rw [X_pow_eq_monomial, ← MvPolynomial.monomial_equivFunOnFinite_eq_prod,
    show Finsupp.equivFunOnFinite.symm a = tupleExp a from rfl, mixedOp_monomial_monomial]
  have hle : Finsupp.single (0 : Fin (n + 1)) (a 0) ≤ tupleExp a :=
    Fin.cases (by simp) fun i => by simp [Fin.succ_ne_zero]
  rw [ite_eq_left hle, one_mul, one_mul,
    show tupleExp a - Finsupp.single 0 (a 0) = tupleExp (Fin.cons 0 fun i => a i.succ) by
      ext j
      exact Fin.cases (by simp) (fun i => by simp [Fin.succ_ne_zero]) j,
    Finsupp.prod_single_index (h := fun v e => (tupleExp a v).descFactorial e)
      (Nat.descFactorial_zero (tupleExp a 0)),
    tupleExp_apply, Nat.descFactorial_self]

/-- The top-degree monomial term `bStar` contributes the unique nonzero term at `expF' - expD bStar`
when `D = ∑ b ∈ supp, monomial (expD b) (lam b)` acts apolarly on `monomial expF' r`. -/
private theorem coeff_mixedOp_hom_monomial_eq {K : Type*} [CommSemiring K] [NoZeroDivisors K]
    [CharZero K] {n : ℕ} (a : Fin (n + 1) → ℕ) {supp : Finset (∀ i : Fin n, Fin (a i.succ + 1))}
    (lam : (∀ i : Fin n, Fin (a i.succ + 1)) → K) {e : ℕ}
    {bStar : ∀ i : Fin n, Fin (a i.succ + 1)} (hbStar_mem : bStar ∈ supp)
    (hbStar_eq : ∑ i : Fin n, (bStar i).val = e) (r : K) (hr : r ≠ 0) (hlam : lam bStar ≠ 0) :
    let expF' : Fin (n + 1) →₀ ℕ := tupleExp (Fin.cons 0 fun i => a i.succ)
    let expD : (∀ i : Fin n, Fin (a i.succ + 1)) → Fin (n + 1) →₀ ℕ := fun b =>
      tupleExp (Fin.cons (e - ∑ i : Fin n, (b i).val) fun i => (b i).val)
    let D : MvPolynomial (Fin (n + 1)) K := ∑ b ∈ supp, monomial (expD b) (lam b)
    (mixedOp (fun _ : Fin (n + 1) => True) D (monomial expF' r)).coeff
      (expF' - expD bStar) ≠ 0 := by
  classical
  intro expF' expD D
  have hleStar : expD bStar ≤ expF' :=
    Fin.cases (by
      change e - ∑ i, (bStar i).val ≤ 0
      rw [hbStar_eq, tsub_self]) fun i => Nat.lt_succ_iff.mp (bStar i).isLt
  have hcoeff : (mixedOp (fun _ : Fin (n + 1) => True) D (monomial expF' r)).coeff
        (expF' - expD bStar) =
      lam bStar * r * (((expD bStar).prod (fun w m => (expF' w).descFactorial m) : ℕ) : K) := by
    simp only [D, map_sum, LinearMap.sum_apply, coeff_sum]
    rw [Finset.sum_eq_single bStar]
    · rw [mixedOp_monomial_monomial, ite_eq_left hleStar, coeff_monomial, ite_eq_left rfl]
    · intro b _ hne
      rw [mixedOp_monomial_monomial]
      split_ifs with hle
      · rw [coeff_monomial, ite_eq_right]
        intro hEq
        apply hne
        ext i
        have hi := DFunLike.congr_fun hEq i.succ
        simp only [Finsupp.tsub_apply, expD, expF', tupleExp_apply, Fin.cons_succ] at hi
        have hbi : (b i).val ≤ a i.succ := Nat.lt_succ_iff.mp (b i).isLt
        have hbs : (bStar i).val ≤ a i.succ := Nat.lt_succ_iff.mp (bStar i).isLt
        omega
      · rfl
    · intro habs
      exact (habs hbStar_mem).elim
  rw [hcoeff]
  have hpos : 0 < (expD bStar).prod fun w m => (expF' w).descFactorial m :=
    Finset.prod_pos fun j _ =>
      Nat.pos_of_ne_zero (mt Nat.descFactorial_eq_zero_iff_lt.mp (not_lt.mpr (hleStar j)))
  exact mul_ne_zero (mul_ne_zero hlam hr) (Nat.cast_ne_zero.mpr hpos.ne')

/-- Evaluation vectors `v b ℓ = ∏ i, (β ℓ i) ^ (b i)` are `K`-linearly independent whenever the
normalized Waring sum equals `monomial expF' ((a 0)! : K)`. -/
private theorem linearIndependent_monomial_eval_of_mixedOp_eq {K ι : Type*} [Field K] [CharZero K]
    {n : ℕ} (a : Fin (n + 1) → ℕ) (S₁ : Finset ι) (c' : ι → K) (β : ι → Fin n → K)
    (hdiff : ∑ ℓ ∈ S₁, C (c' ℓ) *
        (∑ j : Fin (n + 1), C (Fin.cons (α := fun _ => K) 1 (β ℓ) j) * X j) ^
          (∑ i : Fin n, a i.succ) =
      monomial (tupleExp (Fin.cons 0 fun i => a i.succ)) ((a 0).factorial : K)) :
    LinearIndependent K (fun (b : ∀ i : Fin n, Fin (a i.succ + 1)) (ℓ : S₁) =>
      ∏ i : Fin n, (β ℓ.val i) ^ (b i).val) := by
  classical
  let B := ∀ i : Fin n, Fin (a i.succ + 1)
  let βExt : ι → Fin (n + 1) → K := fun ℓ => Fin.cons (α := fun _ => K) 1 (β ℓ)
  let expF' : Fin (n + 1) →₀ ℕ := tupleExp (Fin.cons 0 fun i => a i.succ)
  rw [Fintype.linearIndependent_iff]
  intro lam hsum
  by_contra hne_all
  push Not at hne_all
  let supp : Finset B := Finset.univ.filter fun b => lam b ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hne_all
    exact ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀⟩⟩
  let e : ℕ := supp.sup' hsupp_ne fun b => ∑ i : Fin n, (b i).val
  obtain ⟨bStar, hbStar_mem, hbStar_eq⟩ := Finset.exists_mem_eq_sup' hsupp_ne
    (fun b : B => ∑ i : Fin n, (b i).val)
  let expD : B → Fin (n + 1) →₀ ℕ := fun b =>
    tupleExp (Fin.cons (e - ∑ i : Fin n, (b i).val) fun i => (b i).val)
  let D : MvPolynomial (Fin (n + 1)) K := ∑ b ∈ supp, monomial (expD b) (lam b)
  have hD_hom : D.IsHomogeneous e := by
    refine IsHomogeneous.sum supp _ _ fun b hb => isHomogeneous_monomial (lam b) ?_
    have hble : ∑ i : Fin n, (b i).val ≤ e := Finset.le_sup' (fun b : B => ∑ i, (b i).val) hb
    change (expD b).sum (fun _ m => m) = e
    rw [tupleExp_sum, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  have hD_eval : ∀ ℓ ∈ S₁, eval (βExt ℓ) D = 0 := by
    intro ℓ hℓ
    have hterm : ∀ b ∈ supp, eval (βExt ℓ) (monomial (expD b) (lam b)) =
        lam b * ∏ i : Fin n, (β ℓ i) ^ (b i).val := fun b _ => by
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
      simp only [βExt, expD, tupleExp_apply, Fin.cons_zero, one_pow, one_mul, Fin.cons_succ]
    rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_subset (Finset.subset_univ _) fun b _ hb =>
      by rw [not_not.mp fun h => hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), zero_mul]]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hsum ⟨ℓ, hℓ⟩
  have hD_ann : mixedOp (fun _ : Fin (n + 1) => True) D
      (monomial expF' ((a 0).factorial : K)) = 0 := by
    rw [← hdiff, map_sum]
    refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    rw [← smul_eq_C_mul, map_smul, mixedOp_linearCombination_pow hD_hom (βExt ℓ),
      hD_eval ℓ hℓ, mul_zero, map_zero, zero_mul, smul_zero]
  have hfac0 : ((a 0).factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (a 0)).ne'
  exact coeff_mixedOp_hom_monomial_eq a lam hbStar_mem hbStar_eq.symm
    ((a 0).factorial : K) hfac0 (Finset.mem_filter.mp hbStar_mem).2 (hD_ann ▸ rfl)

/-- Lower bound for `i₀ = 0`: if `1 ≤ a 0`, every Waring representation of `∏ j, X j ^ a j` over a
characteristic-zero field uses at least `∏ i : Fin n, (a i.succ + 1)` terms. -/
private theorem prod_succ_le_card_of_waring_monomial_zero {K ι : Type*} [Field K] [CharZero K]
    {n : ℕ} (a : Fin (n + 1) → ℕ) (ha0 : 1 ≤ a 0) (indices : Finset ι)
    (scale : ι → K) (coefficients : ι → Fin (n + 1) → K)
    (hcompute : ∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (∑ j, a j) =
      ∏ j : Fin (n + 1), X j ^ a j) :
    ∏ i : Fin n, (a i.succ + 1) ≤ indices.card := by
  classical
  let S₁ : Finset ι := indices.filter fun ℓ => coefficients ℓ 0 ≠ 0
  let β : ι → Fin n → K := fun ℓ i => coefficients ℓ i.succ / coefficients ℓ 0
  let c' : ι → K := fun ℓ =>
    scale ℓ * ((∑ j, a j).descFactorial (a 0) : K) * (coefficients ℓ 0) ^ (∑ j, a j)
  have hdiff : ∑ ℓ ∈ S₁, C (c' ℓ) *
      (∑ j : Fin (n + 1), C (Fin.cons (α := fun _ => K) 1 (β ℓ) j) * X j) ^
        (∑ i : Fin n, a i.succ) =
      monomial (tupleExp (Fin.cons 0 fun i => a i.succ)) ((a 0).factorial : K) := by
    have hact := congrArg (mixedOp (fun _ : Fin (n + 1) => True) (X (0 : Fin (n + 1)) ^ a 0))
      hcompute
    rw [mixedOp_X_pow_waring_sum a ha0 indices scale coefficients,
      mixedOp_X_pow_prod_X_pow a] at hact
    exact hact
  have hli := linearIndependent_monomial_eval_of_mixedOp_eq a S₁ c' β hdiff
  have hcard : Fintype.card (∀ i : Fin n, Fin (a i.succ + 1)) ≤ Fintype.card S₁ := by
    have hfin := hli.fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card] at hfin
  simp only [Fintype.card_pi, Fintype.card_fin, Fintype.card_coe] at hcard
  exact hcard.trans (Finset.card_filter_le _ _)

/-- **Monomial Waring lower bound ([CarliniCatalisanoGeramita2012, Section 3], zero
`IsAlgClosed`)**: over every characteristic-zero field `K`, every Waring representation of
`∏ j : Fin (n + 1), X j ^ a j` has at least `∏ i ∈ univ.erase i₀, (a i + 1)` terms whenever
`1 ≤ a i₀`. -/
theorem prod_succ_le_card_of_waring_monomial {K ι : Type*} [Field K] [CharZero K] {n : ℕ}
    (a : Fin (n + 1) → ℕ) {i₀ : Fin (n + 1)} (ha₀ : 1 ≤ a i₀)
    (indices : Finset ι) (scale : ι → K) (coefficients : ι → Fin (n + 1) → K)
    (hcompute : ∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (∑ j, a j) =
      ∏ j : Fin (n + 1), X j ^ a j) :
    ∏ i ∈ Finset.univ.erase i₀, (a i + 1) ≤ indices.card := by
  let e : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  let a' : Fin (n + 1) → ℕ := fun j => a (e j)
  have hsum_a : ∑ j : Fin (n + 1), a' j = ∑ j : Fin (n + 1), a j := Equiv.sum_comp e a
  have hren := congrArg (MvPolynomial.rename e) hcompute
  rw [map_sum, map_prod] at hren
  have hlhs : ∑ ℓ ∈ indices, rename e (C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^
      (∑ j, a j)) =
      ∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ (e j)) * X j) ^ (∑ j, a' j) := by
    rw [hsum_a]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_mul, rename_C, map_pow, map_sum]
    congr 2
    rw [← Equiv.sum_comp e (fun j => C (coefficients ℓ (e j)) * X j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, rename_C, rename_X]
    simp only [e, Equiv.swap_apply_self]
  have hrhs : ∏ j : Fin (n + 1), rename e ((X j : MvPolynomial (Fin (n + 1)) K) ^ a j) =
      ∏ j : Fin (n + 1), X j ^ a' j := by
    rw [← Equiv.prod_comp e (fun j => (X j : MvPolynomial (Fin (n + 1)) K) ^ a' j)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, rename_X]
    simp only [a', e, Equiv.swap_apply_self]
  rw [hlhs, hrhs] at hren
  have ha'0 : 1 ≤ a' 0 := by simpa only [a', e, Equiv.swap_apply_left] using ha₀
  have hlb := prod_succ_le_card_of_waring_monomial_zero a' ha'0 indices scale
    (fun ℓ j => coefficients ℓ (e j)) hren
  have hprod_eq : ∏ i : Fin n, (a' i.succ + 1) = ∏ i ∈ Finset.univ.erase i₀, (a i + 1) := by
    refine Nat.mul_left_cancel (Nat.succ_pos (a i₀)) ?_
    have h1 : (a i₀ + 1) * ∏ i : Fin n, (a' i.succ + 1) = ∏ j : Fin (n + 1), (a' j + 1) := by
      rw [Fin.prod_univ_succ]
      simp only [a', e, Equiv.swap_apply_left]
    rw [h1, Equiv.prod_comp e (fun j => a j + 1),
      Finset.mul_prod_erase Finset.univ (fun j => a j + 1) (Finset.mem_univ i₀)]
  rwa [hprod_eq] at hlb

/-- **Squarefree monomial Waring lower bound**: every Waring representation of
`∏ j : Fin (n + 1), X j` over any `[Field K] [CharZero K]` uses at least `2 ^ n` terms. -/
theorem two_pow_le_card_prod_X {K ι : Type*} [Field K] [CharZero K] {n : ℕ}
    (indices : Finset ι) (scale : ι → K) (coefficients : ι → Fin (n + 1) → K)
    (hcompute : ∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (n + 1) =
      ∏ j : Fin (n + 1), X j) :
    2 ^ n ≤ indices.card := by
  have hsum1 : ∑ _ : Fin (n + 1), (1 : ℕ) = n + 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hcompute' : ∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^
      (∑ _ : Fin (n + 1), (1 : ℕ)) = ∏ j : Fin (n + 1), X j ^ (1 : ℕ) := by
    simpa only [hsum1, pow_one] using hcompute
  have hlb := prod_succ_le_card_of_waring_monomial (fun _ : Fin (n + 1) => 1)
    (i₀ := 0) le_rfl indices scale coefficients hcompute'
  simpa only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.add_sub_cancel] using hlb

/-- **Sum-of-terms circuit endpoint matching `Waring.lean`**: every zero-input `SumOfTerms`
Waring circuit computing `∏ i : Fin (n + 1), X i` has term cost at least `2 ^ n` (sharpening
`Waring.choose_le_cost` from `choose (n + 1) k` to the exact Waring rank `2 ^ n`). -/
theorem two_pow_le_cost_prod_X {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (c : Circuit (SumOfTerms.signature (Term K (n + 1))) 0 m) (j : Fin m)
    (hcompute : c.eval (SumOfTerms.interpretation Term.polynomial) Fin.elim0 j =
      ∏ i : Fin (n + 1), X i) :
    2 ^ n ≤ c.program.cost SumOfTerms.termCost := by
  classical
  let p := c.program
  let termLines : Finset (Fin c.size) := Finset.univ.filter fun k =>
    match (p.lines k).op with
    | .term _ => true
    | .add => false
  let termOf : Fin c.size → Term K (n + 1) := fun k =>
    match (p.lines k).op with
    | .term t => t
    | .add => ⟨0, fun _ => 0⟩
  have hcard_eq : termLines.card = p.cost SumOfTerms.termCost := by
    rw [Program.cost_eq_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases (p.lines k).op <;> simp only [SumOfTerms.termCost, SumOfTerms.dictionaryCost_add,
      SumOfTerms.dictionaryCost_term, ↓reduceIte, Bool.false_eq_true]
  let P : MvPolynomial (Fin (n + 1)) K → Prop := fun v =>
    ∃ coeff : Fin c.size → ℕ, v = ∑ k ∈ termLines, (coeff k : K) • (termOf k).polynomial
  obtain ⟨coeff, hcoeff⟩ := p.trace_induction (SumOfTerms.interpretation Term.polynomial) Fin.elim0
    (P := P) (fun i => i.elim0) (fun k ih => by
      generalize hline : p.lines k = line at ih ⊢
      rcases line with ⟨op, wires⟩
      cases op with
      | add =>
        obtain ⟨c₀, hc₀⟩ := ih 0
        obtain ⟨c₁, hc₁⟩ := ih 1
        refine ⟨fun r => c₀ r + c₁ r, ?_⟩
        simp only [SumOfTerms.interpretation_add, Function.comp_apply, Nat.cast_add, add_smul,
          Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) hc₀ hc₁
      | term t =>
        refine ⟨fun r => if r = k then 1 else 0, ?_⟩
        rw [Finset.sum_eq_single k]
        · simp [termOf, hline]
        · intro r _ hr
          simp [hr]
        · intro habs
          exact (habs (by simp [termLines, hline])).elim) (c.outputs j)
  have hsum : ∑ k ∈ termLines, C ((coeff k : K) * (termOf k).scale) *
      (∑ i : Fin (n + 1), C ((termOf k).coefficients i) * X i) ^ (n + 1) =
      ∏ i : Fin (n + 1), X i := by
    rw [← hcompute]
    change _ = p.trace (SumOfTerms.interpretation Term.polynomial) Fin.elim0 (c.outputs j)
    rw [hcoeff]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [Term.polynomial, smul_eq_C_mul, map_mul, mul_assoc]
  rw [← hcard_eq]
  exact two_pow_le_card_prod_X termLines (fun k => (coeff k : K) * (termOf k).scale)
    (fun k => (termOf k).coefficients) hsum

/-- Geometric sum of powers of a primitive `m`-th root of unity. -/
private theorem sum_primitiveRoot_pow_eq {K : Type*} [CommRing K] [IsDomain K] {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (t : ℕ) :
    ∑ j : Fin m, (ζ ^ t) ^ j.val = if m ∣ t then (m : K) else 0 := by
  by_cases hdvd : m ∣ t
  · rw [ite_eq_left hdvd, (hζ.pow_eq_one_iff_dvd t).mpr hdvd]
    simp
  · rw [ite_eq_right hdvd]
    have hmul : (ζ ^ t - 1) * ∑ j : Fin m, (ζ ^ t) ^ j.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ t) ^ j), mul_comm, geom_sum_mul, ← pow_mul,
        mul_comm t m, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left
      (sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd t).mp hdvd))

/-- Single Fourier summand coefficient at degree-`d` exponent `b`. -/
private theorem coeff_primitiveRoot_term {K : Type*} [CommSemiring K] {n : ℕ}
    (a : Fin (n + 1) → ℕ) (ζ : Fin n → K) (denomInv : K)
    (ℓ : ∀ i : Fin n, Fin (a i.succ + 1)) {b : Fin (n + 1) →₀ ℕ}
    (hdeg : b.sum (fun _ e => e) = ∑ j : Fin (n + 1), a j) :
    (C (denomInv * ∏ i : Fin n, ζ i ^ (ℓ i).val) *
        (∑ j : Fin (n + 1), C (Fin.cons (α := fun _ => K) 1 (fun i => ζ i ^ (ℓ i).val) j) *
          X j) ^ (∑ j : Fin (n + 1), a j)).coeff b =
      denomInv * (b.multinomial : K) * ∏ i : Fin n, (ζ i ^ (1 + b i.succ)) ^ (ℓ i).val := by
  classical
  let coeff_ℓ : Fin (n + 1) → K := Fin.cons 1 (fun i => ζ i ^ (ℓ i).val)
  have hlin : (∑ j : Fin (n + 1), C (coeff_ℓ j) * X j) = ∑ j : Fin (n + 1), coeff_ℓ j • X j :=
    Finset.sum_congr rfl fun j _ => (smul_eq_C_mul _ _).symm
  rw [coeff_C_mul, hlin, coeff_linearCombination_X_pow_of_fintype, ite_eq_left hdeg,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp only [coeff_ℓ, Fin.cons_zero, one_pow, one_mul, Fin.cons_succ]
  have hcomb : (∏ i : Fin n, ζ i ^ (ℓ i).val) * ∏ i : Fin n, (ζ i ^ (ℓ i).val) ^ b i.succ =
      ∏ i : Fin n, (ζ i ^ (1 + b i.succ)) ^ (ℓ i).val := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  calc denomInv * (∏ i, ζ i ^ (ℓ i).val) * ((b.multinomial : K) * ∏ i, (ζ i ^ (ℓ i).val) ^ b i.succ)
      = denomInv * (b.multinomial : K) *
          ((∏ i, ζ i ^ (ℓ i).val) * ∏ i, (ζ i ^ (ℓ i).val) ^ b i.succ) := by ring
    _ = denomInv * (b.multinomial : K) * ∏ i, (ζ i ^ (1 + b i.succ)) ^ (ℓ i).val := by rw [hcomb]

/-- Every degree-`d` exponent `b ≠ tupleExp a` fails divisibility `(a i.succ + 1) ∣ (1 + b i.succ)`
at some coordinate when `a 0 ≤ a i.succ` for all `i`. -/
private theorem exists_not_dvd_of_ne_tupleExp {n : ℕ} (a : Fin (n + 1) → ℕ)
    (hmin : ∀ i : Fin n, a 0 ≤ a i.succ) {b : Fin (n + 1) →₀ ℕ}
    (hdeg : b.sum (fun _ e => e) = ∑ j : Fin (n + 1), a j) (hba : tupleExp a ≠ b) :
    ∃ i : Fin n, ¬ (a i.succ + 1) ∣ (1 + b i.succ) := by
  by_contra hall
  push Not at hall
  have hge : ∀ i : Fin n, a i.succ ≤ b i.succ := fun i => by
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + b i.succ) (hall i)
    omega
  have hbsum : b 0 + ∑ i : Fin n, b i.succ = a 0 + ∑ i : Fin n, a i.succ := by
    rw [← Fin.sum_univ_succ (fun j => b j), ← Finsupp.sum_fintype b (fun _ e => e) (fun _ => rfl),
      hdeg, ← Fin.sum_univ_succ a]
  have heq_succ : ∀ i : Fin n, b i.succ = a i.succ := fun i₀ => by
    by_contra hne_i
    obtain ⟨q, hq⟩ := hall i₀
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq
      · have := hge i₀
        omega
      · omega
    have hmin0 := hmin i₀
    have hmul : (a i₀.succ + 1) * 2 ≤ (a i₀.succ + 1) * q := Nat.mul_le_mul_left _ hq2
    have hrest : ∑ i ∈ Finset.univ.erase i₀, a i.succ ≤ ∑ i ∈ Finset.univ.erase i₀, b i.succ :=
      Finset.sum_le_sum fun i _ => hge i
    have hs1 := Finset.add_sum_erase Finset.univ (fun i : Fin n => a i.succ) (Finset.mem_univ i₀)
    have hs2 := Finset.add_sum_erase Finset.univ (fun i : Fin n => b i.succ) (Finset.mem_univ i₀)
    omega
  apply hba
  ext j
  refine Fin.cases ?_ (fun i => by simp only [tupleExp_apply, (heq_succ i).symm]) j
  have hss : ∑ i : Fin n, b i.succ = ∑ i : Fin n, a i.succ :=
    Finset.sum_congr rfl fun i _ => heq_succ i
  simp only [tupleExp_apply]
  omega

/-- **Matching discrete-Fourier upper bound given primitive roots**: if `a 0 ≤ a i.succ` for all
`i : Fin n` and `ζ i` is a primitive `(a i.succ + 1)`-st root of unity in `K`, then
`∏ j, X j ^ a j` is a sum of `∏ i : Fin n, (a i.succ + 1)` scaled `d`-th powers of linear forms. -/
theorem exists_waring_monomial_of_primitiveRoots {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (a : Fin (n + 1) → ℕ) (hmin : ∀ i : Fin n, a 0 ≤ a i.succ)
    (ζ : Fin n → K) (hζ : ∀ i, IsPrimitiveRoot (ζ i) (a i.succ + 1)) :
    ∃ (scale : (∀ i : Fin n, Fin (a i.succ + 1)) → K)
      (coefficients : (∀ i : Fin n, Fin (a i.succ + 1)) → Fin (n + 1) → K),
      ∑ ℓ, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (∑ j, a j) =
        ∏ j : Fin (n + 1), X j ^ a j := by
  classical
  let d : ℕ := ∑ j : Fin (n + 1), a j
  let aExp : Fin (n + 1) →₀ ℕ := tupleExp a
  let P : ℕ := ∏ i : Fin n, (a i.succ + 1)
  let denom : K := ((aExp.multinomial * P : ℕ) : K)
  refine ⟨fun ℓ => denom⁻¹ * ∏ i : Fin n, ζ i ^ (ℓ i).val,
    fun ℓ => Fin.cons 1 (fun i => ζ i ^ (ℓ i).val), ?_⟩
  rw [← MvPolynomial.monomial_equivFunOnFinite_eq_prod,
    show Finsupp.equivFunOnFinite.symm a = tupleExp a from rfl]
  ext b
  rw [coeff_sum, coeff_monomial]
  by_cases hdeg : b.sum (fun _ e => e) = d
  · rw [Finset.sum_congr rfl fun ℓ _ => coeff_primitiveRoot_term a ζ denom⁻¹ ℓ hdeg,
      ← Finset.mul_sum, ← Fintype.prod_sum (fun (i : Fin n) (j : Fin (a i.succ + 1)) =>
        (ζ i ^ (1 + b i.succ)) ^ j.val),
      Finset.prod_congr rfl fun i _ => sum_primitiveRoot_pow_eq (hζ i) (1 + b i.succ)]
    by_cases hba : aExp = b
    · subst hba
      rw [ite_eq_left rfl]
      have hP_eq : (∏ i : Fin n, if (a i.succ + 1) ∣ (1 + aExp i.succ) then
          ((a i.succ + 1 : ℕ) : K) else 0) = (P : K) := by
        simp only [P, Nat.cast_prod]
        exact Finset.prod_congr rfl fun i _ => ite_eq_left (by
          simp only [aExp, tupleExp_apply, add_comm 1 (a i.succ), dvd_refl])
      rw [hP_eq, mul_assoc, ← Nat.cast_mul]
      have hPpos : 0 < P := Finset.prod_pos fun i _ => Nat.succ_pos _
      exact inv_mul_cancel₀ (by
        dsimp only [denom]
        rw [Nat.cast_mul]
        exact mul_ne_zero (aExp.cast_multinomial_ne_zero (K := K)) (Nat.cast_ne_zero.mpr hPpos.ne'))
    · rw [ite_eq_right (Ne.symm hba)]
      obtain ⟨i₀, hi₀⟩ := exists_not_dvd_of_ne_tupleExp a hmin hdeg hba
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀), mul_zero]
  · rw [ite_eq_right (fun h : b = aExp => hdeg (h ▸ tupleExp_sum a))]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    have hlin : (∑ j : Fin (n + 1),
          C (Fin.cons (α := fun _ => K) 1 (fun i => ζ i ^ (ℓ i).val) j) * X j) =
        ∑ j : Fin (n + 1), Fin.cons (α := fun _ => K) 1 (fun i => ζ i ^ (ℓ i).val) j • X j :=
      Finset.sum_congr rfl fun j _ => (smul_eq_C_mul _ _).symm
    rw [coeff_C_mul, hlin, coeff_linearCombination_X_pow_of_fintype, ite_eq_right hdeg, mul_zero]

/-- **Exact squarefree upper bound over every `[Field K] [CharZero K]` (incl. `ℚ`)**: Fischer's
`2 ^ n`-term representation of `∏ j : Fin (n + 1), X j` ([Fischer1994]). -/
theorem exists_waring_prod_X_two_pow (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ∃ (scale : (Fin n → Bool) → K) (coefficients : (Fin n → Bool) → Fin (n + 1) → K),
      ∑ ℓ : Fin n → Bool, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (n + 1) =
        ∏ j : Fin (n + 1), X j := by
  obtain ⟨s, c, hsc⟩ := exists_waring_monomial_of_primitiveRoots (K := K)
    (a := fun _ : Fin (n + 1) => 1) (fun _ => le_rfl) (fun _ => (-1 : K))
    (fun _ => IsPrimitiveRoot.neg_one 0 (by norm_num))
  let e : (Fin n → Bool) ≃ (∀ _ : Fin n, Fin 2) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun ℓ => s (e ℓ), fun ℓ => c (e ℓ), ?_⟩
  rw [Equiv.sum_comp e (fun ℓ => C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (n + 1))]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    pow_one] using hsc

/-- **Exact general monomial upper bound over every `[IsAlgClosed K] [CharZero K]`**
([CarliniCatalisanoGeramita2012, Section 3]): any monomial `∏ j, X j ^ a j` with
`a 0 ≤ a i.succ` has a Waring representation with `∏ i : Fin n, (a i.succ + 1)` terms. -/
theorem exists_waring_monomial_isAlgClosed {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n : ℕ} (a : Fin (n + 1) → ℕ) (hmin : ∀ i : Fin n, a 0 ≤ a i.succ) :
    ∃ (scale : (∀ i : Fin n, Fin (a i.succ + 1)) → K)
      (coefficients : (∀ i : Fin n, Fin (a i.succ + 1)) → Fin (n + 1) → K),
      ∑ ℓ, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (∑ j, a j) =
        ∏ j : Fin (n + 1), X j ^ a j := by
  have hex : ∀ i : Fin n, ∃ ζ : K, IsPrimitiveRoot ζ (a i.succ + 1) := by
    intro i
    have hpos : 0 < a i.succ + 1 := Nat.succ_pos _
    have hdeg_pos : 0 < (Polynomial.cyclotomic (a i.succ + 1) K).degree :=
      Polynomial.degree_cyclotomic_pos (a i.succ + 1) K hpos
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (a i.succ + 1) K)
      (ne_of_gt hdeg_pos)
    exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero hpos).mp hζ⟩
  choose ζ hζ using hex
  exact exists_waring_monomial_of_primitiveRoots a hmin ζ hζ

end MonomialWaringRank

/-! ### Part 3: Unrestricted-pole-order `K⸨X⸩` border Waring bounds -/

section BorderWaring

private theorem rank_catalecticant_waring_sum_le {F σ m_idx n_idx ι : Type*}
    [Field F] [CharZero F] [Fintype σ] [Finite n_idx]
    (rows : m_idx → σ →₀ ℕ) (columns : n_idx → σ →₀ ℕ) (d : ℕ)
    (hdegree : ∀ i j, (rows i + columns j).sum (fun _ e => e) = d)
    (indices : Finset ι) (scale : ι → F) (coefficients : ι → σ → F) :
    (catalecticant rows columns
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ d)).rank ≤
      indices.card := by
  classical
  have := Fintype.ofFinite n_idx
  have hterm_rank : ∀ ℓ : ι,
      (catalecticant rows columns
        (C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ d)).rank ≤ 1 := by
    intro ℓ
    rw [← smul_eq_C_mul, map_smul]
    refine (Matrix.rank_smul_le _ _).trans ?_
    have hlin : (∑ j : σ, C (coefficients ℓ j) * X j) = ∑ j : σ, coefficients ℓ j • X j :=
      Finset.sum_congr rfl fun j _ => (smul_eq_C_mul _ _).symm
    rw [hlin, catalecticant_linearCombination_pow _ _ _ _ hdegree]
    exact Matrix.rank_vecMulVec_le _ _
  induction indices using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero, Matrix.rank_zero, Finset.card_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, Finset.card_insert_of_notMem ha]
    have h1 := hterm_rank a
    exact (Cslib.ForMathlib.Matrix.rank_add_le _ _).trans (by omega)

/-- **General catalecticant border-Waring lower bound** ([LandsbergTeitler2009, Section 3 and
Remark 6.5], [Grochow2015, Section 3]): for any unrestricted-pole `K⸨X⸩` approximation
`Approximates Q F` where `Q` is a sum of `indices.card` scaled `d`-th powers of linear forms, every
`(rows, columns)`-catalecticant of total degree `d` satisfies
`(catalecticant rows columns F).rank ≤ indices.card`. -/
theorem rank_catalecticant_le_card_of_approximates {K : Type u} {σ m_idx n_idx ι : Type*}
    [Field K] [CharZero K] [Fintype σ] [Finite m_idx] [Finite n_idx]
    (rows : m_idx → σ →₀ ℕ) (columns : n_idx → σ →₀ ℕ) (d : ℕ)
    (hdegree : ∀ i j, (rows i + columns j).sum (fun _ e => e) = d)
    (F : MvPolynomial σ K) (indices : Finset ι)
    (scale : ι → K⸨X⸩) (coefficients : ι → σ → K⸨X⸩)
    (happrox : Approximates
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ d) F) :
    (catalecticant rows columns F).rank ≤ indices.card := by
  classical
  have := Fintype.ofFinite n_idx
  have : CharZero K⸨X⸩ := ⟨fun m n h =>
    Nat.cast_injective (HahnSeries.C_injective
      (by simpa only [map_natCast] using h : (HahnSeries.C (m : K) : K⸨X⸩) = HahnSeries.C (n : K)))⟩
  let Q : MvPolynomial σ K⸨X⸩ :=
    ∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ d
  let M : Matrix m_idx n_idx (MvPolynomial (σ →₀ ℕ) K) :=
    Matrix.of fun i j =>
      C (((rows i + columns j).multinomial : K)⁻¹) * X (rows i + columns j)
  have hMF : M.map (fun T => evalTest T F) = catalecticant rows columns F := by
    ext i j
    simp only [Matrix.map_apply, M, Matrix.of_apply, evalTest, map_mul, eval_C, eval_X,
      catalecticant_apply, div_eq_inv_mul]
  have hMQ : M.map (fun T => evalTestAlg T Q) = catalecticant rows columns Q := by
    ext i j
    simp only [Matrix.map_apply, M, Matrix.of_apply, evalTestAlg, map_mul, aeval_C, aeval_X,
      catalecticant_apply, div_eq_inv_mul]
    congr 1
    rw [map_inv₀, map_natCast]
  have hrankQ : (catalecticant rows columns Q).rank ≤ indices.card :=
    rank_catalecticant_waring_sum_le rows columns d hdegree indices scale coefficients
  rw [← hMF]
  exact rank_map_evalTest_le_of_approximates M happrox (by rwa [hMQ])

/-- When `rows r + cols c = e ↔ r = c`, the catalecticant of `monomial e 1` is diagonal with
nonzero entries `(e.multinomial)⁻¹`, hence has full rank `Fintype.card α`. -/
private theorem rank_catalecticant_monomial_of_add_eq_iff {K α σ : Type*}
    [Field K] [CharZero K] [Fintype α]
    (rows cols : α → σ →₀ ℕ) (e : σ →₀ ℕ) (hiff : ∀ r c : α, rows r + cols c = e ↔ r = c) :
    (catalecticant rows cols (monomial e (1 : K))).rank = Fintype.card α := by
  classical
  have hdiag : catalecticant rows cols (monomial e (1 : K)) =
      Matrix.diagonal (fun _ : α => (e.multinomial : K)⁻¹) := by
    ext r c
    rw [catalecticant_apply, coeff_monomial, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left rfl, ite_eq_left ((hiff r r).mpr rfl), (hiff r r).mpr rfl, one_div]
    · rw [ite_eq_right hrc, ite_eq_right (fun h => hrc ((hiff r c).mp h)), zero_div]
  have hne : ∀ _ : α, (e.multinomial : K)⁻¹ ≠ 0 :=
    fun _ => inv_ne_zero (e.cast_multinomial_ne_zero (K := K))
  rw [hdiag, Matrix.rank_diagonal, Fintype.card_congr (Equiv.subtypeUnivEquiv hne)]

/-- Squarefree indicator exponent vector on `Fin d`. -/
private noncomputable def sqfExp {d : ℕ} (s : Finset (Fin d)) : Fin d →₀ ℕ :=
  Finsupp.indicator s fun _ _ => 1

private theorem sqfExp_apply {d : ℕ} (s : Finset (Fin d)) (i : Fin d) :
    sqfExp s i = if i ∈ s then 1 else 0 := by
  simp [sqfExp, Finsupp.indicator_apply]

private theorem sqfExp_sum {d : ℕ} (s : Finset (Fin d)) :
    (sqfExp s).sum (fun _ e => e) = s.card := by
  rw [sqfExp, Finsupp.sum_indicator_index (fun _ => (1 : ℕ)) (fun _ _ => rfl)]
  simp

private theorem powersetCard_card_add_compl_card {d k : ℕ}
    (r c : ↥(Finset.powersetCard k (Finset.univ : Finset (Fin d)))) :
    r.val.card + c.valᶜ.card = d := by
  rw [Finset.card_compl, Fintype.card_fin]
  have hr := (Finset.mem_powersetCard.mp r.property).2
  have hc := (Finset.mem_powersetCard.mp c.property).2
  have hle : r.val.card ≤ d := by simpa only [Fintype.card_fin] using Finset.card_le_univ r.val
  omega

/-- **Squarefree monomial border Waring bound** ([LandsbergTeitler2009, Section 3]):
unrestricted-pole `K⸨X⸩` border Waring rank of `∏ j : Fin d, X j` is at least `d.choose k`. -/
theorem choose_le_card_of_border_waring_prod_X {K : Type u} {ι : Type*} [Field K] [CharZero K]
    {d : ℕ} (k : ℕ) (indices : Finset ι)
    (scale : ι → K⸨X⸩) (coefficients : ι → Fin d → K⸨X⸩)
    (happrox : Approximates
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ d)
      (∏ j : Fin d, X j)) :
    d.choose k ≤ indices.card := by
  classical
  let Layer := ↥(Finset.powersetCard k (Finset.univ : Finset (Fin d)))
  let rows : Layer → Fin d →₀ ℕ := fun r => sqfExp r.val
  let cols : Layer → Fin d →₀ ℕ := fun c => sqfExp c.valᶜ
  have hdeg : ∀ r c : Layer, (rows r + cols c).sum (fun _ e => e) = d := fun r c => by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), sqfExp_sum, sqfExp_sum]
    exact powersetCard_card_add_compl_card r c
  have hiff : ∀ r c : Layer, rows r + cols c = sqfExp Finset.univ ↔ r = c := by
    intro r c
    constructor
    · intro h
      apply Subtype.ext
      ext i
      have hi := DFunLike.congr_fun h i
      by_cases hr : i ∈ r.val <;> by_cases hc : i ∈ c.val <;>
        simp [rows, cols, sqfExp_apply, hr, hc] at hi ⊢
    · rintro rfl
      ext i
      by_cases hi : i ∈ r.val <;> simp [rows, cols, sqfExp_apply, hi]
  have htarget : (∏ i : Fin d, (X i : MvPolynomial (Fin d) K)) =
      monomial (sqfExp Finset.univ) 1 := by
    simpa [sqfExp] using prod_X_pow (R := K) (fun _ : Fin d => 1) Finset.univ
  have hrank : (catalecticant rows cols (∏ i : Fin d, (X i : MvPolynomial (Fin d) K))).rank =
      d.choose k := by
    rw [htarget, rank_catalecticant_monomial_of_add_eq_iff rows cols _ hiff]
    simp only [Layer, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]
  have hbound := rank_catalecticant_le_card_of_approximates rows cols d hdeg
    (∏ j : Fin d, X j) indices scale coefficients happrox
  rwa [hrank] at hbound

/-- Exponential border Waring lower bound for the even squarefree monomial (`n ≥ 4`). -/
theorem four_pow_lt_mul_card_of_border_waring_prod_X {K : Type u} {ι : Type*}
    [Field K] [CharZero K] {n : ℕ} (hn : 4 ≤ n) (indices : Finset ι)
    (scale : ι → K⸨X⸩) (coefficients : ι → Fin (2 * n) → K⸨X⸩)
    (happrox : Approximates
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (2 * n))
      (∏ j : Fin (2 * n), X j)) :
    4 ^ n < n * indices.card :=
  (Nat.four_pow_lt_mul_centralBinom n hn).trans_le
    (Nat.mul_le_mul_left n (choose_le_card_of_border_waring_prod_X n indices scale coefficients
      happrox))

/-- **Landsberg–Teitler border Waring lower bound for dominated monomials**
([LandsbergTeitler2009, Theorem 11.3]): if `∑ i : Fin n, a i.succ ≤ a 0`, every unrestricted-pole
`K⸨X⸩` border Waring approximation of `∏ j, X j ^ a j` requires at least
`∏ i : Fin n, (a i.succ + 1)` terms. -/
theorem prod_succ_le_card_of_border_waring_monomial {K : Type u} {ι : Type*}
    [Field K] [CharZero K] {n : ℕ} (a : Fin (n + 1) → ℕ)
    (hdom : ∑ i : Fin n, a i.succ ≤ a 0) (indices : Finset ι)
    (scale : ι → K⸨X⸩) (coefficients : ι → Fin (n + 1) → K⸨X⸩)
    (happrox : Approximates
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (∑ j, a j))
      (∏ j : Fin (n + 1), X j ^ a j)) :
    ∏ i : Fin n, (a i.succ + 1) ≤ indices.card := by
  classical
  let k : ℕ := ∑ i : Fin n, a i.succ
  let d : ℕ := ∑ j : Fin (n + 1), a j
  let B := ∀ i : Fin n, Fin (a i.succ + 1)
  let rows : B → Fin (n + 1) →₀ ℕ := fun b =>
    tupleExp (Fin.cons (k - ∑ i : Fin n, (b i).val) fun i => (b i).val)
  let cols : B → Fin (n + 1) →₀ ℕ := fun g =>
    tupleExp (Fin.cons (a 0 - k + ∑ i : Fin n, (g i).val) fun i => a i.succ - (g i).val)
  have hdeg : ∀ b g : B, (rows b + cols g).sum (fun _ e => e) = d := by
    intro b g
    have hb_le : ∑ i : Fin n, (b i).val ≤ k :=
      Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (b i).isLt
    have hg_le : ∑ i : Fin n, (g i).val ≤ k :=
      Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (g i).isLt
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), tupleExp_sum, tupleExp_sum,
      Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hsub_sum : ∑ i : Fin n, (a i.succ - (g i).val) + ∑ i : Fin n, (g i).val = k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (Nat.lt_succ_iff.mp (g i).isLt)
    have hd_eq : d = a 0 + k := Fin.sum_univ_succ a
    omega
  have hiff : ∀ b g : B, rows b + cols g = tupleExp a ↔ b = g := by
    intro b g
    constructor
    · intro h
      ext i
      have hi := DFunLike.congr_fun h i.succ
      simp only [add_apply, rows, cols, tupleExp_apply, Fin.cons_succ] at hi
      have hgi : (g i).val ≤ a i.succ := Nat.lt_succ_iff.mp (g i).isLt
      omega
    · rintro rfl
      ext j
      refine Fin.cases ?_ (fun i => by
        have hbi : (b i).val ≤ a i.succ := Nat.lt_succ_iff.mp (b i).isLt
        simp only [add_apply, rows, cols, tupleExp_apply, Fin.cons_succ]
        omega) j
      have hb_le : ∑ i : Fin n, (b i).val ≤ k :=
        Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (b i).isLt
      simp only [add_apply, rows, cols, tupleExp_apply, Fin.cons_zero]
      omega
  have hrank : (catalecticant rows cols
      (∏ j : Fin (n + 1), (X j : MvPolynomial (Fin (n + 1)) K) ^ a j)).rank =
      ∏ i : Fin n, (a i.succ + 1) := by
    rw [← MvPolynomial.monomial_equivFunOnFinite_eq_prod,
      show Finsupp.equivFunOnFinite.symm a = tupleExp a from rfl,
      rank_catalecticant_monomial_of_add_eq_iff rows cols _ hiff]
    simp only [B, Fintype.card_pi, Fintype.card_fin]
  have hbound := rank_catalecticant_le_card_of_approximates rows cols d hdeg
    (∏ j : Fin (n + 1), X j ^ a j) indices scale coefficients happrox
  rwa [hrank] at hbound

/-- Iterated forward difference identity at `0` for `t ≤ m`, reusing Mathlib's `fwdDiff`. -/
private theorem sum_fin_neg_one_pow_choose_mul_pow {K : Type*} [CommRing K] {m t : ℕ}
    (h : t ≤ m) :
    ∑ r : Fin (m + 1), (-1 : K) ^ (m - r.val) * (m.choose r.val : K) * (r.val : K) ^ t =
      if t = m then (m.factorial : K) else 0 := by
  rw [Fin.sum_univ_eq_sum_range fun r => (-1 : K) ^ (m - r) * (m.choose r : K) * (r : K) ^ t]
  have key := fwdDiff_iter_eq_sum_shift (1 : K) (fun a : K => a ^ t) m 0
  simp only [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] at key
  rw [← key]
  obtain rfl | hlt := h.eq_or_lt
  · simp [fwdDiff_iter_eq_factorial]
  · simp [fwdDiff_iter_pow_eq_zero_of_lt hlt, hlt.ne]

private theorem prod_hahnSeries_single {K : Type u} [CommRing K] {α : Type*} (s : Finset α)
    (e : α → ℕ) (f : α → K) :
    ∏ i ∈ s, (HahnSeries.single ((e i : ℕ) : ℤ) (f i) : K⸨X⸩) =
      HahnSeries.single ((∑ i ∈ s, e i : ℕ) : ℤ) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
    rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, HahnSeries.single_mul_single, Finset.sum_insert hi,
      Finset.prod_insert hi, Nat.cast_add]

private theorem sum_hahnSeries_single {K : Type u} [CommRing K] {α : Type*} (s : Finset α)
    (E : ℤ) (g : α → K) :
    ∑ ℓ ∈ s, (HahnSeries.single E (g ℓ) : K⸨X⸩) = HahnSeries.single E (∑ ℓ ∈ s, g ℓ) := by
  ext i
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- Single finite-difference summand in `exists_border_waring_monomial` evaluated at degree-`d`
exponent `b`. -/
private theorem coeff_border_waring_term {K : Type u} [CommRing K] {n : ℕ} (a : Fin (n + 1) → ℕ)
    (pref : K) (ℓ : ∀ i : Fin n, Fin (a i.succ + 1)) {b : Fin (n + 1) →₀ ℕ}
    (hdeg : b.sum (fun _ m => m) = ∑ j : Fin (n + 1), a j) :
    let k : ℕ := ∑ i : Fin n, a i.succ
    let sℓ : K⸨X⸩ := HahnSeries.single (-(k : ℤ))
      (pref * ∏ i : Fin n, (-1 : K) ^ (a i.succ - (ℓ i).val) * ((a i.succ).choose (ℓ i).val : K))
    let cℓ : Fin (n + 1) → K⸨X⸩ := Fin.cons 1 (fun i => HahnSeries.single (1 : ℤ) ((ℓ i).val : K))
    (C sℓ * (∑ j, C (cℓ j) * X j) ^ (∑ j : Fin (n + 1), a j)).coeff b =
      HahnSeries.single (((∑ i : Fin n, b i.succ : ℕ) : ℤ) - (k : ℤ))
        (pref * (b.multinomial : K) *
          ∏ i : Fin n, (-1 : K) ^ (a i.succ - (ℓ i).val) *
            ((a i.succ).choose (ℓ i).val : K) * ((ℓ i).val : K) ^ b i.succ) := by
  classical
  intro k sℓ cℓ
  have hlin : (∑ j : Fin (n + 1), C (cℓ j) * X j) = ∑ j : Fin (n + 1), cℓ j • X j :=
    Finset.sum_congr rfl fun j _ => (smul_eq_C_mul _ _).symm
  rw [coeff_C_mul, hlin, coeff_linearCombination_X_pow_of_fintype, ite_eq_left hdeg,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp only [cℓ, Fin.cons_zero, one_pow, one_mul, Fin.cons_succ]
  have hpow : ∀ i : Fin n,
      (HahnSeries.single (1 : ℤ) ((ℓ i).val : K)) ^ b i.succ =
        HahnSeries.single ((b i.succ : ℕ) : ℤ) (((ℓ i).val : K) ^ b i.succ) := fun i => by
    rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one]
  rw [Finset.prod_congr rfl fun i _ => hpow i, prod_hahnSeries_single,
    show (b.multinomial : K⸨X⸩) = HahnSeries.single (0 : ℤ) (b.multinomial : K) by
      rw [← HahnSeries.C_apply, map_natCast],
    HahnSeries.single_mul_single, zero_add]
  simp only [sℓ, HahnSeries.single_mul_single, neg_add_eq_sub]
  congr 1
  simp only [Finset.prod_mul_distrib]
  ring

/-- Normalization check: `((a 0)! / d!) * (tupleExp a).multinomial * ∏ (a i.succ)! = 1`. -/
private theorem border_waring_pref_mul_eq_one {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (a : Fin (n + 1) → ℕ) :
    (((a 0).factorial : K) / ((∑ j : Fin (n + 1), a j).factorial : K)) *
      ((tupleExp a).multinomial : K) * ((∏ i : Fin n, (a i.succ).factorial : ℕ) : K) = 1 := by
  let d : ℕ := ∑ j : Fin (n + 1), a j
  have hspec : ((a 0).factorial * ∏ i : Fin n, (a i.succ).factorial) *
      (tupleExp a).multinomial = d.factorial := by
    have hms := Nat.multinomial_spec (Finset.univ : Finset (Fin (n + 1))) a
    rw [Fin.prod_univ_succ, ← show (tupleExp a).multinomial = Nat.multinomial Finset.univ a from by
      rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
      exact Nat.multinomial_congr fun _ _ => rfl] at hms
    exact hms
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_one_iff_eq (by exact_mod_cast (Nat.factorial_pos d).ne')]
  have hspecK : (((a 0).factorial : K) * ((∏ i : Fin n, (a i.succ).factorial : ℕ) : K)) *
      ((tupleExp a).multinomial : K) = (d.factorial : K) := by
    exact_mod_cast hspec
  rw [mul_right_comm]
  exact hspecK

/-- If `b ≠ tupleExp a` has total degree `∑ a` and tail sum `∑ b i.succ ≤ ∑ a i.succ`, then some
tail coordinate satisfies `b i.succ < a i.succ`. -/
private theorem exists_lt_of_sum_le_of_ne_tupleExp {n : ℕ} (a : Fin (n + 1) → ℕ)
    {b : Fin (n + 1) →₀ ℕ} (hdeg : b.sum (fun _ m => m) = ∑ j : Fin (n + 1), a j)
    (hle : ∑ i : Fin n, b i.succ ≤ ∑ i : Fin n, a i.succ) (hba : tupleExp a ≠ b) :
    ∃ i : Fin n, b i.succ < a i.succ := by
  by_contra hall
  push Not at hall
  have heq_sum : ∑ i : Fin n, a i.succ = ∑ i : Fin n, b i.succ :=
    le_antisymm (Finset.sum_le_sum fun i _ => hall i) hle
  have heq_succ : ∀ i : Fin n, a i.succ = b i.succ := fun i =>
    (Finset.sum_eq_sum_iff_of_le fun j _ => hall j).mp heq_sum i (Finset.mem_univ i)
  apply hba
  ext j
  refine Fin.cases ?_ (fun i => by simp only [tupleExp_apply, heq_succ i]) j
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_succ, Fin.sum_univ_succ] at hdeg
  simp only [tupleExp_apply]
  omega

/-- **Pure `K⸨X⸩` finite-difference border Waring upper bound**
([LandsbergTeitler2009, Theorem 11.2], valid over every `[Field K] [CharZero K]` incl. `ℚ`):
for *every* exponent tuple `a : Fin (n + 1) → ℕ`, the monomial `∏ j, X j ^ a j` is approximated
over `K⸨X⸩` by a sum of `∏ i : Fin n, (a i.succ + 1)` scaled `d`-th powers of linear forms.
Combined with `prod_succ_le_card_of_border_waring_monomial`, this determines the exact border
Waring rank `∏ i : Fin n, (a i.succ + 1)` of every dominated monomial (`∑ i, a i.succ ≤ a 0`)
over every characteristic-zero field. -/
theorem exists_border_waring_monomial (K : Type u) [Field K] [CharZero K] {n : ℕ}
    (a : Fin (n + 1) → ℕ) :
    ∃ (scale : (∀ i : Fin n, Fin (a i.succ + 1)) → K⸨X⸩)
      (coefficients : (∀ i : Fin n, Fin (a i.succ + 1)) → Fin (n + 1) → K⸨X⸩),
      Approximates
        (∑ ℓ, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (∑ j, a j))
        (∏ j : Fin (n + 1), X j ^ a j) := by
  classical
  let d : ℕ := ∑ j : Fin (n + 1), a j
  let k : ℕ := ∑ i : Fin n, a i.succ
  let B := ∀ i : Fin n, Fin (a i.succ + 1)
  let pref : K := ((a 0).factorial : K) / (d.factorial : K)
  let scale : B → K⸨X⸩ := fun ℓ => HahnSeries.single (-(k : ℤ))
    (pref * ∏ i : Fin n, (-1 : K) ^ (a i.succ - (ℓ i).val) * ((a i.succ).choose (ℓ i).val : K))
  let coefficients : B → Fin (n + 1) → K⸨X⸩ := fun ℓ =>
    Fin.cons 1 (fun i => HahnSeries.single (1 : ℤ) ((ℓ i).val : K))
  refine ⟨scale, coefficients, ?_⟩
  intro b e he
  rw [← MvPolynomial.monomial_equivFunOnFinite_eq_prod,
    show Finsupp.equivFunOnFinite.symm a = tupleExp a from rfl, coeff_sum, coeff_monomial]
  by_cases hdeg : b.sum (fun _ m => m) = d
  · rw [Finset.sum_congr rfl fun ℓ _ => coeff_border_waring_term a pref ℓ hdeg,
      sum_hahnSeries_single, ← Finset.mul_sum,
      ← Fintype.prod_sum (fun (i : Fin n) (r : Fin (a i.succ + 1)) =>
        (-1 : K) ^ (a i.succ - r.val) * ((a i.succ).choose r.val : K) * (r.val : K) ^ b i.succ),
      HahnSeries.coeff_single]
    by_cases hba : tupleExp a = b
    · subst hba
      have hE0 : ((∑ i : Fin n, (tupleExp a) i.succ : ℕ) : ℤ) - (k : ℤ) = 0 := by
        simp only [k, tupleExp_apply, sub_self]
      have hfac_prod : (∏ i : Fin n, ∑ r : Fin (a i.succ + 1),
          (-1 : K) ^ (a i.succ - r.val) * ((a i.succ).choose r.val : K) *
            (r.val : K) ^ (tupleExp a) i.succ) =
          ((∏ i : Fin n, (a i.succ).factorial : ℕ) : K) := by
        rw [Nat.cast_prod]
        exact Finset.prod_congr rfl fun i _ => by
          rw [tupleExp_apply, sum_fin_neg_one_pow_choose_mul_pow le_rfl, ite_eq_left rfl]
      rw [hE0, ite_eq_left rfl, hfac_prod, border_waring_pref_mul_eq_one a]
      split_ifs <;> rfl
    · rw [ite_eq_right (Ne.symm hba), ite_self]
      by_cases hle : ∑ i : Fin n, b i.succ ≤ k
      · obtain ⟨i₀, hi₀⟩ := exists_lt_of_sum_le_of_ne_tupleExp a hdeg hle hba
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          rw [sum_fin_neg_one_pow_choose_mul_pow hi₀.le, ite_eq_right hi₀.ne]), mul_zero, ite_self]
      · rw [ite_eq_right (by omega : e ≠ ((∑ i : Fin n, b i.succ : ℕ) : ℤ) - (k : ℤ))]
  · have hne_a : tupleExp a ≠ b := fun h => hdeg (h ▸ tupleExp_sum a)
    rw [ite_eq_right hne_a.symm, ite_self, Finset.sum_eq_zero fun ℓ _ => ?_, HahnSeries.coeff_zero]
    have hlin : (∑ j : Fin (n + 1), C (coefficients ℓ j) * X j) =
        ∑ j : Fin (n + 1), coefficients ℓ j • X j :=
      Finset.sum_congr rfl fun j _ => (smul_eq_C_mul _ _).symm
    rw [coeff_C_mul, hlin, coeff_linearCombination_X_pow_of_fintype, ite_eq_right hdeg, mul_zero]

/-! ### Part 3b: Diagonal `k`-matching catalecticant for `det_n` and `perm_n` -/

/-- Exponent vector of a permutation `σ : Equiv.Perm (Fin n)` inside `Fin (n * n) →₀ ℕ`. -/
private noncomputable def permExp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Fin (n * n) →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (finProdFinEquiv (i, σ i)) 1

private theorem permExp_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permExp σ (finProdFinEquiv (i, j)) = if σ i = j then 1 else 0 := by
  rw [permExp, sum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply, eq_comm]
  · intro i' _ hne
    simp [hne.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem permExp_injective {n : ℕ} : Function.Injective (@permExp n) := by
  intro σ₁ σ₂ h
  ext i
  have hi := DFunLike.congr_fun h (finProdFinEquiv (i, σ₁ i))
  rw [permExp_apply, permExp_apply, ite_eq_left rfl] at hi
  by_cases hEq : σ₂ i = σ₁ i
  · exact congrArg Fin.val hEq.symm
  · rw [ite_eq_right hEq] at hi
    exact absurd hi one_ne_zero

private theorem genericMatrix_perm_prod {K : Type u} [CommSemiring K] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    ∏ i : Fin n, genericMatrix K n (σ i) i = monomial (permExp σ⁻¹) (1 : K) := by
  have h1 : ∏ i : Fin n, genericMatrix K n (σ i) i =
      ∏ i : Fin n, genericMatrix K n i (σ⁻¹ i) := by
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    rw [Equiv.Perm.inv_def, σ.symm_apply_apply]
  rw [h1]
  simpa only [genericMatrix, Matrix.of_apply, permExp] using
    MvPolynomial.prod_X_eq_monomial (R := K) Finset.univ
      (fun i : Fin n => finProdFinEquiv (i, σ⁻¹ i))

private theorem genericMatrix_det_eq_sum {K : Type u} [CommRing K] (n : ℕ) :
    (genericMatrix K n).det =
      ∑ σ : Equiv.Perm (Fin n), monomial (permExp σ) ((Equiv.Perm.sign σ : ℤ) : K) := by
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  rw [genericMatrix_perm_prod, Equiv.inv_apply,
    ← map_intCast (C : K →+* MvPolynomial (Fin (n * n)) K), ← smul_eq_C_mul, smul_monomial,
    smul_eq_mul, mul_one, Equiv.Perm.sign_inv]

private theorem genericMatrix_permanent_eq_sum {K : Type u} [CommSemiring K] (n : ℕ) :
    (genericMatrix K n).permanent =
      ∑ σ : Equiv.Perm (Fin n), monomial (permExp σ) (1 : K) := by
  rw [Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
  rw [genericMatrix_perm_prod, Equiv.inv_apply]

private theorem coeff_sum_permExp {K : Type u} [CommSemiring K] {n : ℕ}
    (w : Equiv.Perm (Fin n) → K) (σ : Equiv.Perm (Fin n)) :
    (∑ τ : Equiv.Perm (Fin n), monomial (permExp τ) (w τ)).coeff (permExp σ) = w σ := by
  rw [coeff_sum, Finset.sum_eq_single σ]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro τ _ hne
    rw [coeff_monomial, ite_eq_right (fun h => hne (permExp_injective h.symm))]
  · intro h
    exact (h (Finset.mem_univ σ)).elim

private theorem coeff_sum_permExp_eq_zero {K : Type u} [CommSemiring K] {n : ℕ}
    (w : Equiv.Perm (Fin n) → K) {μ : Fin (n * n) →₀ ℕ}
    (h : ∀ σ : Equiv.Perm (Fin n), permExp σ ≠ μ) :
    (∑ τ : Equiv.Perm (Fin n), monomial (permExp τ) (w τ)).coeff μ = 0 := by
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun σ _ => by rw [coeff_monomial, ite_eq_right (h σ).symm]

/-- Matching exponent vector induced by a bijection `e : ↥I ≃ ↥J` between subsets `I, J ⊆ Fin n`. -/
private noncomputable def matchingExp {n : ℕ} (I J : Finset (Fin n)) (e : ↥I ≃ ↥J) :
    Fin (n * n) →₀ ℕ :=
  ∑ x : ↥I, Finsupp.single (finProdFinEquiv (x.val, (e x).val)) 1

private theorem matchingExp_sum {n : ℕ} (I J : Finset (Fin n)) (e : ↥I ≃ ↥J) :
    (matchingExp I J e).sum (fun _ m => m) = I.card := by
  rw [matchingExp, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [sum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

private theorem matchingExp_transpose {n : ℕ} (I J : Finset (Fin n)) (e : ↥I ≃ ↥J) (i j : Fin n) :
    matchingExp I J e (finProdFinEquiv (i, j)) =
      matchingExp J I e.symm (finProdFinEquiv (j, i)) := by
  simp only [matchingExp, sum_apply, Finsupp.single_apply, finProdFinEquiv.injective.eq_iff,
    Prod.mk.injEq]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  simp only [e.symm_apply_apply, and_comm]

private theorem sum_row_matchingExp {n : ℕ} (I J : Finset (Fin n)) (e : ↥I ≃ ↥J) (i : Fin n) :
    ∑ j : Fin n, matchingExp I J e (finProdFinEquiv (i, j)) = if i ∈ I then 1 else 0 := by
  simp only [matchingExp, sum_apply, Finsupp.single_apply, finProdFinEquiv.injective.eq_iff,
    Prod.mk.injEq]
  rw [Finset.sum_comm]
  trans ∑ x : ↥I, if i = x.val then (1 : ℕ) else 0
  · exact Finset.sum_congr rfl fun x _ => by by_cases h : i = x.val <;> simp [h]
  · rw [Finset.sum_coe_sort I (fun x => if i = x then (1 : ℕ) else 0), Finset.sum_ite_eq]

private abbrev MatchingIdx (n k : ℕ) :=
  ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n))) ×
    ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n)))

private theorem matchingIdx_card_eq {n k : ℕ} (p : MatchingIdx n k) :
    Fintype.card ↥p.1.val = Fintype.card ↥p.2.val := by
  simp only [Fintype.card_coe, (Finset.mem_powersetCard.mp p.1.property).2,
    (Finset.mem_powersetCard.mp p.2.property).2]

private theorem matchingIdx_compl_card_eq {n k : ℕ} (p : MatchingIdx n k) :
    Fintype.card ↥(p.1.valᶜ) = Fintype.card ↥(p.2.valᶜ) := by
  simp only [Fintype.card_coe, Finset.card_compl, (Finset.mem_powersetCard.mp p.1.property).2,
    (Finset.mem_powersetCard.mp p.2.property).2]

private noncomputable def matchingEquiv {n k : ℕ} (p : MatchingIdx n k) :
    ↥p.1.val ≃ ↥p.2.val :=
  Fintype.equivOfCardEq (matchingIdx_card_eq p)

private noncomputable def matchingComplEquiv {n k : ℕ} (p : MatchingIdx n k) :
    ↥(p.1.valᶜ) ≃ ↥(p.2.valᶜ) :=
  Fintype.equivOfCardEq (matchingIdx_compl_card_eq p)

private noncomputable def detRow {n k : ℕ} (p : MatchingIdx n k) : Fin (n * n) →₀ ℕ :=
  matchingExp p.1.val p.2.val (matchingEquiv p)

private noncomputable def detCol {n k : ℕ} (p : MatchingIdx n k) : Fin (n * n) →₀ ℕ :=
  matchingExp p.1.valᶜ p.2.valᶜ (matchingComplEquiv p)

private theorem detRow_add_detCol_sum {n k : ℕ} (p q : MatchingIdx n k) :
    (detRow p + detCol q).sum (fun _ e => e) = n := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), detRow, detCol,
    matchingExp_sum, matchingExp_sum]
  exact powersetCard_card_add_compl_card p.1 q.1

/-- Canonical permutation associated with the diagonal `(I, J)` matching and its complement. -/
private noncomputable def diagPerm {n k : ℕ} (p : MatchingIdx n k) : Equiv.Perm (Fin n) :=
  let c₁ : {i : Fin n // ¬ i ∈ p.1.val} ≃ ↥(p.1.valᶜ) :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm
  let c₂ : {i : Fin n // ¬ i ∈ p.2.val} ≃ ↥(p.2.valᶜ) :=
    Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm
  (Equiv.sumCompl (· ∈ p.1.val)).symm.trans
    ((Equiv.sumCongr (matchingEquiv p) (c₁.trans ((matchingComplEquiv p).trans c₂.symm))).trans
      (Equiv.sumCompl (· ∈ p.2.val)))

private theorem detRow_add_detCol_self {n k : ℕ} (p : MatchingIdx n k) :
    detRow p + detCol p = permExp (diagPerm p) := by
  rw [permExp, ← Finset.sum_add_sum_compl p.1.val, ← Finset.sum_coe_sort p.1.val,
    ← Finset.sum_coe_sort p.1.valᶜ]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [diagPerm, Equiv.sumCompl_symm_apply_of_pos x.property]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp [diagPerm, Equiv.sumCompl_symm_apply_of_neg (Finset.mem_compl.mp x.property),
      Equiv.subtypeEquivRight_apply, Subtype.coe_eta]

private theorem permExp_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permExp σ (finProdFinEquiv (i, j)) = permExp σ⁻¹ (finProdFinEquiv (j, i)) := by
  rw [permExp_apply, permExp_apply]
  have hiff : σ i = j ↔ σ⁻¹ j = i := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
  simp only [hiff]

private theorem mem_iff_of_matchingExp_add_compl_eq_permExp {n : ℕ}
    {I₁ J₁ I₂ J₂ : Finset (Fin n)} (e₁ : ↥I₁ ≃ ↥J₁) (e₂ : ↥(I₂ᶜ) ≃ ↥J₂)
    (σ : Equiv.Perm (Fin n))
    (h : ∀ i j, matchingExp I₁ J₁ e₁ (finProdFinEquiv (i, j)) +
      matchingExp I₂ᶜ J₂ e₂ (finProdFinEquiv (i, j)) = permExp σ (finProdFinEquiv (i, j)))
    (i : Fin n) : i ∈ I₁ ↔ i ∈ I₂ := by
  have hsum : ∑ j : Fin n, (matchingExp I₁ J₁ e₁ (finProdFinEquiv (i, j)) +
      matchingExp I₂ᶜ J₂ e₂ (finProdFinEquiv (i, j))) = 1 := by
    rw [Finset.sum_congr rfl fun j _ => h i j, Finset.sum_eq_single (σ i)]
    · rw [permExp_apply, ite_eq_left rfl]
    · intro j _ hne
      rw [permExp_apply, ite_eq_right hne.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simp only [Finset.sum_add_distrib, sum_row_matchingExp, Finset.mem_compl] at hsum
  by_cases h1 : i ∈ I₁ <;> by_cases h2 : i ∈ I₂ <;> simp_all

private theorem eq_of_detRow_add_detCol_eq_permExp {n k : ℕ} {p q : MatchingIdx n k}
    {σ : Equiv.Perm (Fin n)} (h : detRow p + detCol q = permExp σ) : p = q := by
  ext i
  · exact mem_iff_of_matchingExp_add_compl_eq_permExp (matchingEquiv p)
      (matchingComplEquiv q) σ (fun r c => by
        simpa only [add_apply, detRow, detCol] using
          DFunLike.congr_fun h (finProdFinEquiv (r, c))) i
  · exact mem_iff_of_matchingExp_add_compl_eq_permExp (matchingEquiv p).symm
      (matchingComplEquiv q).symm σ⁻¹ (fun c r => by
        have hrc := DFunLike.congr_fun h (finProdFinEquiv (r, c))
        simp only [add_apply, detRow, detCol] at hrc
        rwa [matchingExp_transpose p.1.val p.2.val,
          matchingExp_transpose q.1.valᶜ q.2.valᶜ, permExp_transpose] at hrc) i

private theorem card_matchingIdx (n k : ℕ) :
    Fintype.card (MatchingIdx n k) = (n.choose k) ^ 2 := by
  simp only [MatchingIdx, Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, sq]

private theorem choose_sq_le_card_of_border_waring_permSum {K : Type u} {ι : Type*}
    [Field K] [CharZero K] {n : ℕ} (k : ℕ) (w : Equiv.Perm (Fin n) → K) (hw : ∀ σ, w σ ≠ 0)
    (F : MvPolynomial (Fin (n * n)) K)
    (hF : F = ∑ σ : Equiv.Perm (Fin n), monomial (permExp σ) (w σ))
    (indices : Finset ι) (scale : ι → K⸨X⸩) (coefficients : ι → Fin (n * n) → K⸨X⸩)
    (happrox : Approximates
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ n) F) :
    (n.choose k) ^ 2 ≤ indices.card := by
  classical
  let diagVal : MatchingIdx n k → K := fun p =>
    w (diagPerm p) / ((permExp (diagPerm p)).multinomial : K)
  have hdiag : catalecticant (@detRow n k) (@detCol n k) F = Matrix.diagonal diagVal := by
    ext p q
    rw [catalecticant_apply, Matrix.diagonal_apply, hF]
    by_cases hpq : p = q
    · subst hpq
      rw [ite_eq_left rfl, detRow_add_detCol_self, coeff_sum_permExp]
    · rw [ite_eq_right hpq, coeff_sum_permExp_eq_zero, zero_div]
      intro σ hσ
      exact hpq (eq_of_detRow_add_detCol_eq_permExp hσ.symm)
  have hne_diag : ∀ p : MatchingIdx n k, diagVal p ≠ 0 := fun p =>
    div_ne_zero (hw (diagPerm p)) ((permExp (diagPerm p)).cast_multinomial_ne_zero (K := K))
  have hrank : (catalecticant (@detRow n k) (@detCol n k) F).rank = (n.choose k) ^ 2 := by
    rw [hdiag, Matrix.rank_diagonal, Fintype.card_congr (Equiv.subtypeUnivEquiv hne_diag),
      card_matchingIdx]
  have hbound := rank_catalecticant_le_card_of_approximates (@detRow n k) (@detCol n k) n
    detRow_add_detCol_sum F indices scale coefficients happrox
  rwa [hrank] at hbound

/-- **Diagonal `k`-matching border Waring lower bound for `det_n`**
([LandsbergTeitler2009, Section 9]): for every `n, k : ℕ`, every unrestricted-pole `K⸨X⸩` border
Waring approximation of `(genericMatrix K n).det` uses at least `(n.choose k) ^ 2` terms. -/
theorem choose_sq_le_card_of_border_waring_det {K : Type u} {ι : Type*}
    [Field K] [CharZero K] {n : ℕ} (k : ℕ) (indices : Finset ι)
    (scale : ι → K⸨X⸩) (coefficients : ι → Fin (n * n) → K⸨X⸩)
    (happrox : Approximates
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ n)
      ((genericMatrix K n).det)) :
    (n.choose k) ^ 2 ≤ indices.card :=
  choose_sq_le_card_of_border_waring_permSum k (fun σ => ((Equiv.Perm.sign σ : ℤ) : K))
    (fun σ => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
        simp only [h1, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, ne_eq,
          one_ne_zero, neg_eq_zero, not_false_eq_true])
    _ (genericMatrix_det_eq_sum n) indices scale coefficients happrox

/-- **Diagonal `k`-matching border Waring lower bound for `perm_n`**
([LandsbergTeitler2009, Section 9]): for every `n, k : ℕ`, every unrestricted-pole `K⸨X⸩` border
Waring approximation of `(genericMatrix K n).permanent` uses at least `(n.choose k) ^ 2` terms. -/
theorem choose_sq_le_card_of_border_waring_permanent {K : Type u} {ι : Type*}
    [Field K] [CharZero K] {n : ℕ} (k : ℕ) (indices : Finset ι)
    (scale : ι → K⸨X⸩) (coefficients : ι → Fin (n * n) → K⸨X⸩)
    (happrox : Approximates
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ n)
      ((genericMatrix K n).permanent)) :
    (n.choose k) ^ 2 ≤ indices.card :=
  choose_sq_le_card_of_border_waring_permSum k (fun _ => (1 : K)) (fun _ => one_ne_zero)
    _ (genericMatrix_permanent_eq_sum n) indices scale coefficients happrox

/-- Exact Waring representation lifts to a `K⸨X⸩` approximation via `HahnSeries.C`. -/
private theorem approximates_of_waring_eq {K : Type u} {σ ι : Type*} [CommRing K] [Fintype σ]
    {d : ℕ} {F : MvPolynomial σ K} {indices : Finset ι}
    {scale : ι → K} {coefficients : ι → σ → K}
    (hcompute : ∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ d = F) :
    Approximates
      (∑ ℓ ∈ indices, C (HahnSeries.C (scale ℓ)) *
        (∑ j, C (HahnSeries.C (coefficients ℓ j)) * X j) ^ d) F := by
  have hmap : map (HahnSeries.C : K →+* K⸨X⸩) F =
      ∑ ℓ ∈ indices, C (HahnSeries.C (scale ℓ)) *
        (∑ j, C (HahnSeries.C (coefficients ℓ j)) * X j) ^ d := by
    simp only [← hcompute, map_sum, map_mul, map_C, map_pow, map_X]
  exact hmap ▸ approximates_map_C F

/-- Exact Waring lower bound `(n.choose k) ^ 2 ≤ indices.card` for `(genericMatrix K n).det`
([LandsbergTeitler2009, Section 9]). -/
theorem choose_sq_le_card_of_waring_det {K : Type u} {ι : Type*}
    [Field K] [CharZero K] {n : ℕ} (k : ℕ) (indices : Finset ι)
    (scale : ι → K) (coefficients : ι → Fin (n * n) → K)
    (hcompute : ∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ n =
      (genericMatrix K n).det) :
    (n.choose k) ^ 2 ≤ indices.card :=
  choose_sq_le_card_of_border_waring_det k indices _ _ (approximates_of_waring_eq hcompute)

/-- Exact Waring lower bound `(n.choose k) ^ 2 ≤ indices.card` for `(genericMatrix K n).permanent`
([LandsbergTeitler2009, Section 9]). -/
theorem choose_sq_le_card_of_waring_permanent {K : Type u} {ι : Type*}
    [Field K] [CharZero K] {n : ℕ} (k : ℕ) (indices : Finset ι)
    (scale : ι → K) (coefficients : ι → Fin (n * n) → K)
    (hcompute : ∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ n =
      (genericMatrix K n).permanent) :
    (n.choose k) ^ 2 ≤ indices.card :=
  choose_sq_le_card_of_border_waring_permanent k indices _ _ (approximates_of_waring_eq hcompute)

private theorem sixteen_pow_lt_mul_of_choose_sq_le {m c : ℕ} (hm : 4 ≤ m)
    (h : ((2 * m).choose m) ^ 2 ≤ c) : 16 ^ m < m ^ 2 * c := by
  have h2 : (4 ^ m) ^ 2 < (m * Nat.centralBinom m) ^ 2 :=
    Nat.pow_lt_pow_left (Nat.four_pow_lt_mul_centralBinom m hm) (by omega)
  have h16 : 16 ^ m = (4 ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  rw [h16]
  exact h2.trans_le (by
    rw [mul_pow, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.mul_le_mul_left (m ^ 2) h)

/-- Exponential border Waring lower bound `16 ^ m < m ^ 2 * indices.card` for `det_{2m}` (`m ≥ 4`;
sharp since `m = 3` has `16 ^ 3 = 4096 ≥ 9 * 400 = 3600`). -/
theorem sixteen_pow_lt_mul_card_of_border_waring_det {K : Type u} {ι : Type*}
    [Field K] [CharZero K] {m : ℕ} (hm : 4 ≤ m) (indices : Finset ι)
    (scale : ι → K⸨X⸩) (coefficients : ι → Fin ((2 * m) * (2 * m)) → K⸨X⸩)
    (happrox : Approximates
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (2 * m))
      ((genericMatrix K (2 * m)).det)) :
    16 ^ m < m ^ 2 * indices.card :=
  sixteen_pow_lt_mul_of_choose_sq_le hm
    (choose_sq_le_card_of_border_waring_det m indices scale coefficients happrox)

/-- Exponential border Waring lower bound `16 ^ m < m ^ 2 * indices.card` for `perm_{2m}`
(`m ≥ 4`). -/
theorem sixteen_pow_lt_mul_card_of_border_waring_permanent {K : Type u} {ι : Type*}
    [Field K] [CharZero K] {m : ℕ} (hm : 4 ≤ m) (indices : Finset ι)
    (scale : ι → K⸨X⸩) (coefficients : ι → Fin ((2 * m) * (2 * m)) → K⸨X⸩)
    (happrox : Approximates
      (∑ ℓ ∈ indices, C (scale ℓ) * (∑ j, C (coefficients ℓ j) * X j) ^ (2 * m))
      ((genericMatrix K (2 * m)).permanent)) :
    16 ^ m < m ^ 2 * indices.card :=
  sixteen_pow_lt_mul_of_choose_sq_le hm
    (choose_sq_le_card_of_border_waring_permanent m indices scale coefficients happrox)

end BorderWaring

/-! ### Part 4: Exact-vs-border Waring separations -/

section WaringBorderSeparations

/-- **Binary monomial exact-vs-border separation over every `[Field K] [CharZero K]`**
(combining [LandsbergTeitler2009, Theorems 11.2–11.3] and [CarliniCatalisanoGeramita2012,
Section 3]): for `1 ≤ a ≤ b`, the binary monomial `X 0 ^ b * X 1 ^ a` has exact unrestricted-pole
border Waring rank `a + 1` (achieved over `K⸨X⸩` and matched by the catalecticant lower bound),
while every exact Waring representation over `K` requires at least `b + 1` terms. In particular,
`a = 1, b = d - 1` gives constant border rank `2` vs. exact Waring rank `≥ d`. -/
theorem binary_monomial_waring_border_separation (K : Type u) [Field K] [CharZero K]
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∃ (s : Fin (a + 1) → K⸨X⸩) (c : Fin (a + 1) → Fin 2 → K⸨X⸩),
      Approximates (∑ ℓ, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (b + a)) (X 0 ^ b * X 1 ^ a)) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → K⸨X⸩) (c : ι → Fin 2 → K⸨X⸩),
      Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (b + a)) (X 0 ^ b * X 1 ^ a) →
      a + 1 ≤ I.card) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → K) (c : ι → Fin 2 → K),
      ∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (b + a) = X 0 ^ b * X 1 ^ a →
      b + 1 ≤ I.card) := by
  let exp : Fin 2 → ℕ := ![b, a]
  have hsum : ∑ j : Fin 2, exp j = b + a := by
    simp only [exp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  have hprod : (∏ j : Fin 2, (X j : MvPolynomial (Fin 2) K) ^ exp j) = X 0 ^ b * X 1 ^ a := by
    simp only [exp, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, c, hsc⟩ := exists_border_waring_monomial K (n := 1) exp
    let e : Fin (a + 1) ≃ (∀ i : Fin 1, Fin (exp i.succ + 1)) :=
      (Equiv.piUnique fun i : Fin 1 => Fin (exp i.succ + 1)).symm
    refine ⟨fun r => s (e r), fun r => c (e r), ?_⟩
    rw [Equiv.sum_comp e (fun ℓ => C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (b + a))]
    rwa [← hsum, ← hprod]
  · intro ι I s c happrox
    have hdom : ∑ i : Fin 1, exp i.succ ≤ exp 0 := by
      simpa only [exp, Fin.sum_univ_one, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] using hab
    have hlb := prod_succ_le_card_of_border_waring_monomial exp hdom I s c
      (by rwa [hsum, hprod])
    simpa only [exp, Fin.prod_univ_one, Fin.succ_zero_eq_one, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using hlb
  · intro ι I s c hcompute
    have ha1 : 1 ≤ exp 1 := by
      simpa only [exp, Matrix.cons_val_one, Matrix.cons_val_fin_one] using ha
    have hlb := prod_succ_le_card_of_waring_monomial exp (i₀ := 1) ha1 I s c
      (by rwa [hsum, hprod])
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [herase, Finset.prod_singleton] at hlb
    simpa only [exp, Matrix.cons_val_zero] using hlb

/-- **Parametric dominated squarefree-tail separation over every `[Field K] [CharZero K]`**
(combining [LandsbergTeitler2009, Theorems 11.2–11.3] and [CarliniCatalisanoGeramita2012,
Section 3]): for `1 ≤ n ≤ a₀`, the degree-`(a₀ + n)` monomial `X 0 ^ a₀ * ∏ i : Fin n, X i.succ`
has exact unrestricted-pole border Waring rank `2 ^ n` while requiring at least
`(a₀ + 1) * 2 ^ (n - 1)` exact Waring terms. -/
theorem dominated_tail_waring_border_separation (K : Type u) [Field K] [CharZero K]
    {n a₀ : ℕ} (hn : 1 ≤ n) (hdom : n ≤ a₀) :
    (∃ (s : (Fin n → Bool) → K⸨X⸩) (c : (Fin n → Bool) → Fin (n + 1) → K⸨X⸩),
      Approximates (∑ ℓ, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (a₀ + n))
        (X 0 ^ a₀ * ∏ i : Fin n, X i.succ)) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → K⸨X⸩) (c : ι → Fin (n + 1) → K⸨X⸩),
      Approximates (∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (a₀ + n))
        (X 0 ^ a₀ * ∏ i : Fin n, X i.succ) →
      2 ^ n ≤ I.card) ∧
    (∀ {ι : Type*} (I : Finset ι) (s : ι → K) (c : ι → Fin (n + 1) → K),
      ∑ ℓ ∈ I, C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (a₀ + n) = X 0 ^ a₀ * ∏ i : Fin n, X i.succ →
      (a₀ + 1) * 2 ^ (n - 1) ≤ I.card) := by
  let a : Fin (n + 1) → ℕ := Fin.cons a₀ (fun _ => 1)
  have hsum : ∑ j : Fin (n + 1), a j = a₀ + n := by
    rw [Fin.sum_univ_succ]
    simp only [a, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hprod : (∏ j : Fin (n + 1), (X j : MvPolynomial (Fin (n + 1)) K) ^ a j) =
      X 0 ^ a₀ * ∏ i : Fin n, X i.succ := by
    rw [Fin.prod_univ_succ]
    simp only [a, Fin.cons_zero, Fin.cons_succ, pow_one]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s, c, hsc⟩ := exists_border_waring_monomial K a
    let e : (Fin n → Bool) ≃ (∀ i : Fin n, Fin (a i.succ + 1)) :=
      Fintype.equivOfCardEq (by simp [a])
    refine ⟨fun ℓ => s (e ℓ), fun ℓ => c (e ℓ), ?_⟩
    rw [Equiv.sum_comp e (fun ℓ => C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (a₀ + n))]
    rwa [← hsum, ← hprod]
  · intro ι I s c happrox
    have hdom' : ∑ i : Fin n, a i.succ ≤ a 0 := by
      simpa only [a, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] using hdom
    have hlb := prod_succ_le_card_of_border_waring_monomial a hdom' I s c (by rwa [hsum, hprod])
    simpa only [a, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hlb
  · intro ι I s c hcompute
    let i₀ : Fin (n + 1) := Fin.succ ⟨0, hn⟩
    have hai₀ : 1 ≤ a i₀ := by simp only [i₀, a, Fin.cons_succ, le_refl]
    have hlb := prod_succ_le_card_of_waring_monomial a hai₀ I s c (by rwa [hsum, hprod])
    have hprod_erase : ∏ i ∈ Finset.univ.erase i₀, (a i + 1) = (a₀ + 1) * 2 ^ (n - 1) := by
      have h0_mem : (0 : Fin (n + 1)) ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero _).symm, Finset.mem_univ _⟩
      rw [← Finset.mul_prod_erase _ _ h0_mem]
      change (a₀ + 1) * _ = _
      congr 1
      have hconst : ∀ i ∈ (Finset.univ.erase i₀).erase 0, a i + 1 = 2 := by
        intro i hi
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hi).1
        simp only [a, Fin.cons_succ]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem h0_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
      congr 1
    rwa [hprod_erase] at hlb

end WaringBorderSeparations

end Cslib.Circuits.Waring
