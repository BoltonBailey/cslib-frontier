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
public import CslibFrontier.Computability.Circuit.SumOfTerms
public import CslibFrontier.Foundations.Data.MvPolynomial.Catalecticant
public import CslibFrontier.Foundations.Data.MvPolynomial.MixedOperator
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Computability.Circuit.Arithmetic.SeparatingModule
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Nat.Choose.Central
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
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
      · rw [ite_eq_left h2]
        have hsub : α - Finsupp.single v e - Finsupp.single v 1 =
            α - Finsupp.single v (e + 1) := by
          ext w
          simp only [Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs <;> omega
        have hv : (α - Finsupp.single v e) v = α v - e := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        rw [hsub, hv, mul_assoc, ← Nat.cast_mul, mul_comm ((α v).descFactorial e),
          ← Nat.descFactorial_succ]
      · have heq : α v = e := by omega
        have hv0 : (α - Finsupp.single v e) v = 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, heq, tsub_self]
        rw [ite_eq_right h2, hv0, Nat.cast_zero, mul_zero, monomial_zero]
    · have h2 : ¬ (e + 1 ≤ α v) := by omega
      rw [ite_eq_right h1, ite_eq_right h2, map_zero]

private theorem mixedOp_monomial_one_monomial (β α : σ →₀ ℕ) (r : K) :
    mixedOp (fun _ : σ => True) (monomial β (1 : K)) (monomial α r) =
      if β ≤ α then
        monomial (α - β) (r * ((β.prod fun v e => (α v).descFactorial e : ℕ) : K))
      else 0 := by
  classical
  induction β using Finsupp.induction with
  | zero =>
    simp only [monomial_zero', map_one, one_apply_eq_self, zero_le, ↓reduceIte, tsub_zero,
      Finsupp.prod_zero_index, Nat.cast_one, mul_one]
  | single_add v e β' hv he ih =>
    have hmon : monomial (Finsupp.single v e + β') (1 : K) = X v ^ e * monomial β' 1 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    rw [hmon, map_mul, mul_apply_eq_comp, ih]
    have hβ'v : β' v = 0 := Finsupp.notMem_support_iff.mp hv
    have hle_iff : Finsupp.single v e + β' ≤ α ↔ e ≤ α v ∧ β' ≤ α := by
      constructor
      · intro h
        refine ⟨?_, fun w => le_trans (le_add_left le_rfl) (h w)⟩
        have hv' := h v
        simp only [add_apply, Finsupp.single_eq_same, hβ'v, add_zero] at hv'
        exact hv'
      · rintro ⟨hev, hβ'⟩ w
        simp only [add_apply, Finsupp.single_apply]
        split_ifs with hvw
        · subst hvw
          simpa only [hβ'v, add_zero] using hev
        · simpa only [zero_add] using hβ' w
    by_cases hβ' : β' ≤ α
    · rw [ite_eq_left hβ', mixedOp_X_pow_monomial]
      have hαv : (α - β') v = α v := by
        simp only [Finsupp.tsub_apply, hβ'v, tsub_zero]
      rw [hαv]
      by_cases hev : e ≤ α v
      · have hboth : Finsupp.single v e + β' ≤ α := hle_iff.mpr ⟨hev, hβ'⟩
        rw [ite_eq_left hev, ite_eq_left hboth, tsub_tsub, add_comm β']
        have hdisj : Disjoint (Finsupp.single v e).support β'.support := by
          rw [Finset.disjoint_left]
          intro w hw
          have hwv : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
          exact hwv ▸ hv
        have hprod : (Finsupp.single v e + β').prod (fun w m => (α w).descFactorial m) =
            (α v).descFactorial e * β'.prod (fun w m => (α w).descFactorial m) := by
          rw [Finsupp.prod_add_index_of_disjoint hdisj,
            Finsupp.prod_single_index (h := fun w m => (α w).descFactorial m)
              (Nat.descFactorial_zero (α v))]
        rw [hprod, Nat.cast_mul]
        congr 1
        ring
      · have hnot : ¬ (Finsupp.single v e + β' ≤ α) := fun h => hev (hle_iff.mp h).1
        rw [ite_eq_right hev, ite_eq_right hnot]
    · have hnot : ¬ (Finsupp.single v e + β' ≤ α) := fun h => hβ' (hle_iff.mp h).2
      rw [ite_eq_right hβ', ite_eq_right hnot, map_zero]

/-- Monomial-on-monomial differential apolar contraction:
`(monomial β c)(∂) (monomial α r) = (c * r * ∏ v, (α v).descFactorial (β v)) • X ^ (α - β)` when
`β ≤ α`, and `0` otherwise. -/
theorem mixedOp_monomial_monomial (β α : σ →₀ ℕ) (c r : K) :
    mixedOp (fun _ : σ => True) (monomial β c) (monomial α r) =
      if β ≤ α then
        monomial (α - β) (c * r * ((β.prod fun v e => (α v).descFactorial e : ℕ) : K))
      else 0 := by
  have hm : monomial β c = C c * monomial β (1 : K) := by
    rw [← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_mul, mul_apply_eq_comp, mixedOp_monomial_one_monomial, mixedOp_C]
  split_ifs
  · rw [smul_monomial, smul_eq_mul, mul_assoc]
  · rw [smul_zero]

/-- Monomial apolar contraction on a `d`-th power of a linear form, valid for all `k d : ℕ`. -/
private theorem mixedOp_monomial_linearCombination_pow [Fintype σ]
    {β : σ →₀ ℕ} {k d : ℕ} (hβ : β.sum (fun _ e => e) = k) (a : σ → K) :
    mixedOp (fun _ : σ => True) (monomial β (1 : K)) ((∑ j, C (a j) * X j) ^ d) =
      C ((d.descFactorial k : K) * β.prod fun v e => a v ^ e) *
        (∑ j, C (a j) * X j) ^ (d - k) := by
  classical
  induction k generalizing β with
  | zero =>
    have hβ0 : β = 0 := by
      ext v
      have hle : β v ≤ β.sum fun _ e => e := by
        by_cases hv : v ∈ β.support
        · exact Finset.single_le_sum (f := fun w => β w) (fun _ _ => Nat.zero_le _) hv
        · rw [Finsupp.notMem_support_iff.mp hv]
          exact Nat.zero_le _
      simp only [FunLike.coe_zero, Pi.zero_apply]
      omega
    subst hβ0
    rw [Nat.descFactorial_zero, Finsupp.prod_zero_index, Nat.cast_one, mul_one, C_1, one_mul,
      Nat.sub_zero, monomial_zero', C_1, map_one, one_apply_eq_self]
  | succ k ih =>
    have hne : β.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [Finsupp.sum, hempty, Finset.sum_empty] at hβ
      omega
    obtain ⟨v, hv⟩ := hne
    have hv_pos : 1 ≤ β v := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
    let β' : σ →₀ ℕ := β - Finsupp.single v 1
    have hβ_eq : Finsupp.single v 1 + β' = β := by
      ext w
      simp only [β', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hvw
      · subst hvw
        omega
      · omega
    have hβ'_sum : β'.sum (fun _ e => e) = k := by
      have hadd := Finsupp.sum_add_index' (f := Finsupp.single v 1) (g := β')
        (h := fun _ (e : ℕ) => e) (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hβ_eq, hβ, Finsupp.sum_single_index rfl] at hadd
      omega
    have hmon : monomial β (1 : K) = X v * monomial β' 1 := by
      rw [X, monomial_mul_monomial, one_mul, hβ_eq]
    rw [hmon, map_mul, mul_apply_eq_comp, ih hβ'_sum, mixedOp_X_of_pos trivial]
    by_cases hkd : k < d
    · have hL_pderiv : pderiv v (∑ j, C (a j) * X j) = C (a v) := by
        simp [pderiv_X, Pi.single_apply]
      have hsub_eq : d - k = (d - (k + 1)) + 1 := by omega
      rw [(pderiv v).leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hsub_eq,
        (pderiv v).leibniz_pow, hL_pderiv, nsmul_eq_mul,
        show (d - (k + 1) + 1 : ℕ) = d - k by omega]
      have hprod : β.prod (fun w e => a w ^ e) = a v * β'.prod (fun w e => a w ^ e) := by
        rw [← hβ_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
        congr 1
        rw [Finsupp.prod_single_index (h := fun w e => a w ^ e) (pow_zero (a v)), pow_one]
      rw [hprod, Nat.descFactorial_succ d k, show d - k - 1 = d - (k + 1) by omega]
      simp only [Nat.cast_mul, map_mul, map_natCast]
      ring
    · have hd0 : d - k = 0 := by omega
      have hdf0 : d.descFactorial (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [hd0, pow_zero, mul_one, pderiv_C, hdf0, Nat.cast_zero, zero_mul, map_zero, zero_mul]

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
      have h := hD (mem_support_iff.mp hβ)
      simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] using h
    have hm : monomial β (D.coeff β) = C (D.coeff β) * monomial β (1 : K) := by
      rw [← smul_eq_C_mul, smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_mul, mul_apply_eq_comp, mixedOp_monomial_linearCombination_pow hdeg a,
      mixedOp_C, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    congr 2
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, eval_eq']
  congr 3
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  rw [Finsupp.prod]
  exact Finset.prod_subset (Finset.subset_univ _) fun v _ hv => by
    rw [Finsupp.notMem_support_iff.mp hv, pow_zero]

end ApolarAction

/-! ### Part 2: Exact Waring rank of every monomial -/

section MonomialWaringRank

/-- Exponent vector corresponding to a tuple `a : Fin m → ℕ`. -/
private noncomputable def tupleExp {m : ℕ} (a : Fin m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

@[simp] private theorem tupleExp_apply {m : ℕ} (a : Fin m → ℕ) (i : Fin m) :
    tupleExp a i = a i := rfl

private theorem tupleExp_sum {m : ℕ} (a : Fin m → ℕ) :
    (tupleExp a).sum (fun _ e => e) = ∑ j : Fin m, a j := by
  rw [Finsupp.sum]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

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
  have hle : Finsupp.single (0 : Fin (n + 1)) (a 0) ≤ tupleExp a := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simp only [Finsupp.single_eq_same, tupleExp_apply, le_refl]
    · rw [Finsupp.single_eq_of_ne hj]
      exact Nat.zero_le _
  rw [ite_eq_left hle, one_mul, one_mul]
  have hsub : tupleExp a - Finsupp.single 0 (a 0) = tupleExp (Fin.cons 0 fun i => a i.succ) := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [Finsupp.tsub_apply, tupleExp_apply, Finsupp.single_eq_same, tsub_self,
        Fin.cons_zero]
    · intro i
      rw [Finsupp.tsub_apply, tupleExp_apply, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),
        tsub_zero, tupleExp_apply, Fin.cons_succ]
  have hfac : ((Finsupp.single (0 : Fin (n + 1)) (a 0)).prod
      fun v e => (tupleExp a v).descFactorial e) = (a 0).factorial := by
    rw [Finsupp.prod_single_index (h := fun v e => (tupleExp a v).descFactorial e)
        (Nat.descFactorial_zero (tupleExp a 0)),
      tupleExp_apply, Nat.descFactorial_self]
  rw [hsub, hfac]

/-- The top-degree monomial term `bStar` contributes the unique nonzero term at `expF' - expD bStar`
when `D = ∑ b ∈ supp, monomial (expD b) (lam b)` acts apolarly on `monomial expF' r`. -/
private theorem coeff_mixedOp_hom_monomial_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (a : Fin (n + 1) → ℕ) {supp : Finset (∀ i : Fin n, Fin (a i.succ + 1))}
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
  have hleStar : expD bStar ≤ expF' := by
    intro j
    refine Fin.cases ?_ ?_ j
    · change e - ∑ i : Fin n, (bStar i).val ≤ 0
      rw [hbStar_eq, tsub_self]
    · intro i
      change (bStar i).val ≤ a i.succ
      exact Nat.lt_succ_iff.mp (bStar i).isLt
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
        exfalso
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
  have hpos : 0 < (expD bStar).prod fun w m => (expF' w).descFactorial m := by
    rw [Finsupp.prod]
    refine Finset.prod_pos fun j _ =>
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
    change ∑ j ∈ (expD b).support, expD b j = e
    have hsum_exp : ∑ j ∈ (expD b).support, expD b j = ∑ j : Fin (n + 1), expD b j :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => Finsupp.notMem_support_iff.mp hj
    rw [hsum_exp, Fin.sum_univ_succ]
    simp only [expD, tupleExp_apply, Fin.cons_zero, Fin.cons_succ]
    omega
  have hD_eval : ∀ ℓ ∈ S₁, eval (βExt ℓ) D = 0 := by
    intro ℓ hℓ
    have hterm : ∀ b ∈ supp, eval (βExt ℓ) (monomial (expD b) (lam b)) =
        lam b * ∏ i : Fin n, (β ℓ i) ^ (b i).val := by
      intro b _
      rw [eval_monomial]
      congr 1
      rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero], Fin.prod_univ_succ]
      simp only [βExt, expD, tupleExp_apply, Fin.cons_zero, one_pow, one_mul, Fin.cons_succ]
    rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_subset (Finset.subset_univ _) fun b _ hb =>
      by
        have h0 : lam b = 0 := by
          by_contra hne
          exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [h0, zero_mul]]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hsum ⟨ℓ, hℓ⟩
  have hD_ann : mixedOp (fun _ : Fin (n + 1) => True) D
      (monomial expF' ((a 0).factorial : K)) = 0 := by
    rw [← hdiff, map_sum]
    refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    rw [← smul_eq_C_mul, map_smul, mixedOp_linearCombination_pow hD_hom (βExt ℓ),
      hD_eval ℓ hℓ, mul_zero, map_zero, zero_mul, smul_zero]
  have hfac0 : ((a 0).factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (a 0)).ne'
  have hne := coeff_mixedOp_hom_monomial_eq a lam hbStar_mem hbStar_eq.symm
    ((a 0).factorial : K) hfac0 (Finset.mem_filter.mp hbStar_mem).2
  exact hne (hD_ann ▸ rfl)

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
    refine Finset.prod_bij (fun i _ => e i.succ) ?_ (fun _ _ _ _ h => Fin.succ_injective _
      (e.injective h)) ?_ (fun _ _ => rfl)
    · intro i _
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
      have h0 : e i.succ = e 0 := by simpa only [e, Equiv.swap_apply_left] using h
      exact Fin.succ_ne_zero i (e.injective h0)
    · intro j hj
      have hne : e j ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (by
        have := congrArg e h
        simpa only [e, Equiv.swap_apply_self, Equiv.swap_apply_left] using this)
      obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hne
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [hi]
      simp only [e, Equiv.swap_apply_self]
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
  have hstep : ∀ (k : Fin c.size) (op : SumOfTerms.Op (Term K (n + 1)))
      (args : Fin op.arity → MvPolynomial (Fin (n + 1)) K),
      op = (p.lines k).op → (∀ a, P (args a)) →
      P (SumOfTerms.interpretation Term.polynomial op args) := by
    intro k op args hop ih
    cases op with
    | add =>
      obtain ⟨c₀, hc₀⟩ := ih 0
      obtain ⟨c₁, hc₁⟩ := ih 1
      refine ⟨fun r => c₀ r + c₁ r, ?_⟩
      simp only [SumOfTerms.interpretation_add, hc₀, hc₁, Nat.cast_add, add_smul,
        Finset.sum_add_distrib]
    | term t =>
      refine ⟨fun r => if r = k then 1 else 0, ?_⟩
      have hk_mem : k ∈ termLines := by
        simp only [termLines, Finset.mem_filter, Finset.mem_univ, true_and, ← hop]
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte, Nat.cast_one, one_smul, SumOfTerms.interpretation_term, termOf,
          ← hop]
      · intro r _ hr
        simp only [hr, ↓reduceIte, Nat.cast_zero, zero_smul]
      · intro habs
        exact (habs hk_mem).elim
  obtain ⟨coeff, hcoeff⟩ := p.trace_induction (SumOfTerms.interpretation Term.polynomial) Fin.elim0
    (fun i => i.elim0) (fun k ih => hstep k _ _ rfl ih) (c.outputs j)
  have hsum : ∑ k ∈ termLines, C ((coeff k : K) * (termOf k).scale) *
      (∑ i : Fin (n + 1), C ((termOf k).coefficients i) * X i) ^ (n + 1) =
      ∏ i : Fin (n + 1), X i := by
    rw [← hcompute]
    change _ = p.trace (SumOfTerms.interpretation Term.polynomial) Fin.elim0 (c.outputs j)
    rw [hcoeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Term.polynomial, smul_eq_C_mul, map_mul, mul_assoc]
  rw [← hcard_eq]
  exact two_pow_le_card_prod_X termLines (fun k => (coeff k : K) * (termOf k).scale)
    (fun k => (termOf k).coefficients) hsum

/-- Geometric sum of powers of a primitive `m`-th root of unity. -/
private theorem sum_primitiveRoot_pow_eq {K : Type*} [Field K] {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (t : ℕ) :
    ∑ j : Fin m, (ζ ^ t) ^ j.val = if m ∣ t then (m : K) else 0 := by
  by_cases hdvd : m ∣ t
  · rw [ite_eq_left hdvd]
    have h1 : ζ ^ t = 1 := (hζ.pow_eq_one_iff_dvd t).mpr hdvd
    simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  · rw [ite_eq_right hdvd]
    have hne : ζ ^ t ≠ 1 := mt (hζ.pow_eq_one_iff_dvd t).mp hdvd
    have hmul : (ζ ^ t - 1) * ∑ j : Fin m, (ζ ^ t) ^ j.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ t) ^ j), mul_comm, geom_sum_mul, ← pow_mul,
        mul_comm t m, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

/-- Single Fourier summand coefficient at degree-`d` exponent `b`. -/
private theorem coeff_primitiveRoot_term {K : Type*} [Field K] {n : ℕ}
    (a : Fin (n + 1) → ℕ) (ζ : Fin n → K) (denom : K)
    (ℓ : ∀ i : Fin n, Fin (a i.succ + 1)) {b : Fin (n + 1) →₀ ℕ}
    (hdeg : b.sum (fun _ e => e) = ∑ j : Fin (n + 1), a j) :
    (C (denom⁻¹ * ∏ i : Fin n, ζ i ^ (ℓ i).val) *
        (∑ j : Fin (n + 1), C (Fin.cons (α := fun _ => K) 1 (fun i => ζ i ^ (ℓ i).val) j) *
          X j) ^ (∑ j : Fin (n + 1), a j)).coeff b =
      denom⁻¹ * (b.multinomial : K) * ∏ i : Fin n, (ζ i ^ (1 + b i.succ)) ^ (ℓ i).val := by
  classical
  let coeff_ℓ : Fin (n + 1) → K := Fin.cons 1 (fun i => ζ i ^ (ℓ i).val)
  have hlin : (∑ j : Fin (n + 1), C (coeff_ℓ j) * X j) = ∑ j : Fin (n + 1), coeff_ℓ j • X j :=
    Finset.sum_congr rfl fun j _ => (smul_eq_C_mul _ _).symm
  rw [coeff_C_mul, hlin, coeff_linearCombination_X_pow_of_fintype, ite_eq_left hdeg]
  have hprod : b.prod (fun j e => coeff_ℓ j ^ e) = ∏ i : Fin n, (ζ i ^ (ℓ i).val) ^ b i.succ := by
    rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
      rw [Finsupp.notMem_support_iff.mp hj, pow_zero], Fin.prod_univ_succ]
    simp only [coeff_ℓ, Fin.cons_zero, one_pow, one_mul, Fin.cons_succ]
  rw [hprod]
  have hcomb : (∏ i : Fin n, ζ i ^ (ℓ i).val) * ∏ i : Fin n, (ζ i ^ (ℓ i).val) ^ b i.succ =
      ∏ i : Fin n, (ζ i ^ (1 + b i.succ)) ^ (ℓ i).val := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  calc denom⁻¹ * (∏ i, ζ i ^ (ℓ i).val) * ((b.multinomial : K) * ∏ i, (ζ i ^ (ℓ i).val) ^ b i.succ)
      = denom⁻¹ * (b.multinomial : K) *
          ((∏ i, ζ i ^ (ℓ i).val) * ∏ i, (ζ i ^ (ℓ i).val) ^ b i.succ) := by ring
    _ = denom⁻¹ * (b.multinomial : K) * ∏ i, (ζ i ^ (1 + b i.succ)) ^ (ℓ i).val := by rw [hcomb]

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
    have h1 : b.sum (fun _ e => e) = ∑ j : Fin (n + 1), b j :=
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => Finsupp.notMem_support_iff.mp hj
    rw [← Fin.sum_univ_succ (fun j => b j), ← h1, hdeg, ← Fin.sum_univ_succ a]
  have heq_succ : ∀ i : Fin n, b i.succ = a i.succ := by
    intro i₀
    by_contra hne_i
    have hgt : a i₀.succ < b i₀.succ := lt_of_le_of_ne (hge i₀) (Ne.symm hne_i)
    obtain ⟨q, hq⟩ := hall i₀
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · rw [mul_zero] at hq
        omega
      · omega
      · omega
    have hmin0 := hmin i₀
    have hmul : 2 * (a i₀.succ + 1) ≤ (a i₀.succ + 1) * q := by nlinarith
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
  · rw [Finset.sum_congr rfl fun ℓ _ => coeff_primitiveRoot_term a ζ denom ℓ hdeg,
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
      have hmpos : 0 < aExp.multinomial := by
        rw [Finsupp.multinomial_eq]
        exact Nat.multinomial_pos _ _
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_pos hmpos hPpos).ne')
    · rw [ite_eq_right (Ne.symm hba)]
      obtain ⟨i₀, hi₀⟩ := exists_not_dvd_of_ne_tupleExp a hmin hdeg hba
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀), mul_zero]
  · have hne : aExp ≠ b := fun h => hdeg (h ▸ tupleExp_sum a)
    rw [ite_eq_right hne.symm]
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
  have hneg1 : IsPrimitiveRoot (-1 : K) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  obtain ⟨s, c, hsc⟩ := exists_waring_monomial_of_primitiveRoots (K := K)
    (a := fun _ : Fin (n + 1) => 1) (fun _ => le_rfl) (fun _ => (-1 : K)) (fun _ => hneg1)
  let e : (Fin n → Bool) ≃ (∀ _ : Fin n, Fin 2) :=
    Equiv.piCongrRight fun _ =>
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => decide (i.val = 1)
        left_inv := fun b => by cases b <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
  refine ⟨fun ℓ => s (e ℓ), fun ℓ => c (e ℓ), ?_⟩
  have hsum1 : ∑ _ : Fin (n + 1), (1 : ℕ) = n + 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  rw [Equiv.sum_comp e (fun ℓ => C (s ℓ) * (∑ j, C (c ℓ j) * X j) ^ (n + 1))]
  simpa only [hsum1, pow_one] using hsc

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
  have : CharZero K⸨X⸩ := ⟨fun m n h => by
    have hC : (HahnSeries.C (m : K) : K⸨X⸩) = HahnSeries.C (n : K) := by
      simpa only [map_natCast] using h
    exact Nat.cast_injective (HahnSeries.C_injective hC)⟩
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
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (g i).val ≤ a i.succ := Nat.lt_succ_iff.mp (g i).isLt
      omega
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
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, map_zero]
  | insert ℓ s hℓ ih =>
    rw [Finset.sum_insert hℓ, ih, Finset.sum_insert hℓ, ← HahnSeries.single_add]

/-- Single finite-difference summand in `exists_border_waring_monomial` evaluated at degree-`d`
exponent `b`. -/
private theorem coeff_border_waring_term {K : Type u} [Field K] {n : ℕ} (a : Fin (n + 1) → ℕ)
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
  rw [coeff_C_mul, hlin, coeff_linearCombination_X_pow_of_fintype, ite_eq_left hdeg]
  have hprod : b.prod (fun j m => cℓ j ^ m) =
      HahnSeries.single ((∑ i : Fin n, b i.succ : ℕ) : ℤ)
        (∏ i : Fin n, ((ℓ i).val : K) ^ b i.succ) := by
    rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ _) fun j _ hj => by
      rw [Finsupp.notMem_support_iff.mp hj, pow_zero], Fin.prod_univ_succ]
    simp only [cℓ, Fin.cons_zero, one_pow, one_mul, Fin.cons_succ]
    have hpow : ∀ i : Fin n,
        (HahnSeries.single (1 : ℤ) ((ℓ i).val : K)) ^ b i.succ =
          HahnSeries.single ((b i.succ : ℕ) : ℤ) (((ℓ i).val : K) ^ b i.succ) := fun i => by
      rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one]
    rw [Finset.prod_congr rfl fun i _ => hpow i]
    exact prod_hahnSeries_single Finset.univ (fun i => b i.succ)
      (fun i => ((ℓ i).val : K) ^ b i.succ)
  have hnat : (b.multinomial : K⸨X⸩) = HahnSeries.single (0 : ℤ) (b.multinomial : K) := by
    rw [← HahnSeries.C_apply, map_natCast]
  rw [hprod, hnat, HahnSeries.single_mul_single, zero_add]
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
    rw [Fin.prod_univ_succ] at hms
    have hmeq : (tupleExp a).multinomial = Nat.multinomial Finset.univ a := by
      rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
      exact Nat.multinomial_congr fun _ _ => rfl
    rwa [← hmeq] at hms
  have hd_ne : (d.factorial : K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_one_iff_eq hd_ne]
  have hspecK : (((a 0).factorial : K) * ((∏ i : Fin n, (a i.succ).factorial : ℕ) : K)) *
      ((tupleExp a).multinomial : K) = (d.factorial : K) := by
    exact_mod_cast hspec
  calc ((a 0).factorial : K) * ((tupleExp a).multinomial : K) *
        ((∏ i : Fin n, (a i.succ).factorial : ℕ) : K)
      = (((a 0).factorial : K) * ((∏ i : Fin n, (a i.succ).factorial : ℕ) : K)) *
          ((tupleExp a).multinomial : K) := by ring
    _ = (d.factorial : K) := hspecK

/-- If `b ≠ tupleExp a` has total degree `∑ a` and tail sum `∑ b i.succ ≤ ∑ a i.succ`, then some
tail coordinate satisfies `b i.succ < a i.succ`. -/
private theorem exists_lt_of_sum_le_of_ne_tupleExp {n : ℕ} (a : Fin (n + 1) → ℕ)
    {b : Fin (n + 1) →₀ ℕ} (hdeg : b.sum (fun _ m => m) = ∑ j : Fin (n + 1), a j)
    (hle : ∑ i : Fin n, b i.succ ≤ ∑ i : Fin n, a i.succ) (hba : tupleExp a ≠ b) :
    ∃ i : Fin n, b i.succ < a i.succ := by
  by_contra hall
  push Not at hall
  have heq_sum : ∑ i : Fin n, b i.succ = ∑ i : Fin n, a i.succ :=
    le_antisymm hle (Finset.sum_le_sum fun i _ => hall i)
  have heq_succ : ∀ i : Fin n, b i.succ = a i.succ := fun i => by
    by_contra hne_i
    have hlt_i : a i.succ < b i.succ := lt_of_le_of_ne (hall i) (Ne.symm hne_i)
    have hgt_s : ∑ j : Fin n, a j.succ < ∑ j : Fin n, b j.succ :=
      Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt_i⟩
    exact hgt_s.ne heq_sum.symm
  apply hba
  ext j
  refine Fin.cases ?_ (fun i => by simp only [tupleExp_apply, (heq_succ i).symm]) j
  have h1 : b.sum (fun _ m => m) = ∑ r : Fin (n + 1), b r :=
    Finset.sum_subset (Finset.subset_univ _) fun r _ hr => Finsupp.notMem_support_iff.mp hr
  rw [h1, Fin.sum_univ_succ] at hdeg
  have hd_eq : ∑ j : Fin (n + 1), a j = a 0 + ∑ i : Fin n, a i.succ := Fin.sum_univ_succ a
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
  · let E : ℤ := ((∑ i : Fin n, b i.succ : ℕ) : ℤ) - (k : ℤ)
    rw [Finset.sum_congr rfl fun ℓ _ => coeff_border_waring_term a pref ℓ hdeg,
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
      by_cases he0 : e = 0
      · subst he0
        simp only [↓reduceIte]
      · rw [ite_eq_right he0, ite_eq_right he0]
    · rw [ite_eq_right (Ne.symm hba), ite_self]
      by_cases hle : ∑ i : Fin n, b i.succ ≤ k
      · obtain ⟨i₀, hi₀⟩ := exists_lt_of_sum_le_of_ne_tupleExp a hdeg hle hba
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
          rw [sum_fin_neg_one_pow_choose_mul_pow hi₀.le, ite_eq_right hi₀.ne]), mul_zero, ite_self]
      · have hne_e : e ≠ E := by
          dsimp only [E]
          omega
        rw [ite_eq_right hne_e]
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
  · simp only [Finsupp.single_apply, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, true_and]
    exact if_congr eq_comm rfl rfl
  · intro i' _ hne
    rw [Finsupp.single_apply, ite_eq_right]
    intro h
    exact hne (Prod.mk.inj (finProdFinEquiv.injective h.symm)).1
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

/-- Sorted matching exponent vector between two equal-size subsets `I, J ⊆ Fin n`. -/
private noncomputable def sortedMatching {n : ℕ} (I J : Finset (Fin n)) (h : I.card = J.card) :
    Fin (n * n) →₀ ℕ :=
  ∑ t : Fin I.card,
    Finsupp.single (finProdFinEquiv ((I.orderIsoOfFin rfl t).val, (J.orderIsoOfFin h.symm t).val)) 1

private theorem sortedMatching_sum {n : ℕ} (I J : Finset (Fin n)) (h : I.card = J.card) :
    (sortedMatching I J h).sum (fun _ e => e) = I.card := by
  classical
  have hlin : ∀ (s : Finset (Fin I.card)) (f : Fin I.card → Fin (n * n) →₀ ℕ),
      (∑ t ∈ s, f t).sum (fun _ e => e) = ∑ t ∈ s, (f t).sum (fun _ e => e) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Finsupp.sum_zero_index]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih,
        Finset.sum_insert ha]
  rw [sortedMatching, hlin]
  simp only [Finsupp.sum_single_index, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

private theorem orderIsoOfFin_finCongr {n m : ℕ} (S : Finset (Fin n)) (h : S.card = m)
    (t : Fin S.card) : (S.orderIsoOfFin h (finCongr h t)).val = (S.orderIsoOfFin rfl t).val := by
  subst h
  rfl

private theorem sortedMatching_transpose {n : ℕ} (I J : Finset (Fin n)) (h : I.card = J.card)
    (i j : Fin n) :
    sortedMatching I J h (finProdFinEquiv (i, j)) =
      sortedMatching J I h.symm (finProdFinEquiv (j, i)) := by
  simp only [sortedMatching, sum_apply, Finsupp.single_apply,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  refine Fintype.sum_equiv (finCongr h) _ _ fun t => ?_
  have hI : (I.orderIsoOfFin h (finCongr h t)).val = (I.orderIsoOfFin rfl t).val :=
    orderIsoOfFin_finCongr I h t
  have hJ : (J.orderIsoOfFin h.symm t).val = (J.orderIsoOfFin rfl (finCongr h t)).val := by
    have h' := orderIsoOfFin_finCongr J h.symm (finCongr h t)
    have hinv : finCongr h.symm (finCongr h t) = t := by
      ext
      rfl
    rwa [hinv] at h'
  simp only [hI, hJ, and_comm]

private theorem sum_row_sortedMatching {n : ℕ} (I J : Finset (Fin n)) (h : I.card = J.card)
    (i : Fin n) :
    ∑ j : Fin n, sortedMatching I J h (finProdFinEquiv (i, j)) = if i ∈ I then 1 else 0 := by
  simp only [sortedMatching, sum_apply, Finsupp.single_apply,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq]
  rw [Finset.sum_comm]
  have hinner : ∀ t : Fin I.card,
      (∑ j : Fin n, if i = (I.orderIsoOfFin rfl t).val ∧ j = (J.orderIsoOfFin h.symm t).val
        then (1 : ℕ) else 0) = if (I.orderIsoOfFin rfl t).val = i then 1 else 0 := by
    intro t
    rw [Finset.sum_eq_single (J.orderIsoOfFin h.symm t).val]
    · simp [eq_comm]
    · intro j _ hne
      rw [ite_eq_right (fun hc => hne hc.2)]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl fun t _ => hinner t]
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi]
    let t₀ : Fin I.card := (I.orderIsoOfFin rfl).symm ⟨i, hi⟩
    have ht₀ : (I.orderIsoOfFin rfl t₀).val = i :=
      congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)
    rw [Finset.sum_eq_single t₀]
    · rw [ite_eq_left ht₀]
    · intro t _ hne
      rw [ite_eq_right]
      intro hEq
      exact hne ((I.orderIsoOfFin rfl).injective (Subtype.ext (hEq.trans ht₀.symm)))
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [ite_eq_right]
    intro hEq
    exact hi (hEq ▸ (I.orderIsoOfFin rfl t).property)

private abbrev MatchingIdx (n k : ℕ) :=
  ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n))) ×
    ↥(Finset.powersetCard k (Finset.univ : Finset (Fin n)))

private theorem matchingIdx_card_eq {n k : ℕ} (p : MatchingIdx n k) :
    p.1.val.card = p.2.val.card :=
  (Finset.mem_powersetCard.mp p.1.property).2.trans (Finset.mem_powersetCard.mp p.2.property).2.symm

private theorem matchingIdx_compl_card_eq {n k : ℕ} (p : MatchingIdx n k) :
    p.1.valᶜ.card = p.2.valᶜ.card := by
  rw [Finset.card_compl, Finset.card_compl, matchingIdx_card_eq p]

private noncomputable def detRow {n k : ℕ} (p : MatchingIdx n k) : Fin (n * n) →₀ ℕ :=
  sortedMatching p.1.val p.2.val (matchingIdx_card_eq p)

private noncomputable def detCol {n k : ℕ} (p : MatchingIdx n k) : Fin (n * n) →₀ ℕ :=
  sortedMatching p.1.valᶜ p.2.valᶜ (matchingIdx_compl_card_eq p)

private theorem detRow_add_detCol_sum {n k : ℕ} (p q : MatchingIdx n k) :
    (detRow p + detCol q).sum (fun _ e => e) = n := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), detRow, detCol,
    sortedMatching_sum, sortedMatching_sum]
  exact powersetCard_card_add_compl_card p.1 q.1

/-- Canonical permutation associated with the diagonal `(I, J)` matching and its complement. -/
private noncomputable def diagPerm {n k : ℕ} (p : MatchingIdx n k) : Equiv.Perm (Fin n) :=
  let eI : Fin p.1.val.card ≃o ↥p.1.val := p.1.val.orderIsoOfFin rfl
  let eJ : Fin p.1.val.card ≃o ↥p.2.val := p.2.val.orderIsoOfFin (matchingIdx_card_eq p).symm
  let eIc : Fin p.1.valᶜ.card ≃o ↥(p.1.valᶜ) := p.1.valᶜ.orderIsoOfFin rfl
  let eJc : Fin p.1.valᶜ.card ≃o ↥(p.2.valᶜ) :=
    p.2.valᶜ.orderIsoOfFin (matchingIdx_compl_card_eq p).symm
  { toFun := fun i =>
      if hi : i ∈ p.1.val then (eJ (eI.symm ⟨i, hi⟩)).val
      else (eJc (eIc.symm ⟨i, Finset.mem_compl.mpr hi⟩)).val
    invFun := fun j =>
      if hj : j ∈ p.2.val then (eI (eJ.symm ⟨j, hj⟩)).val
      else (eIc (eJc.symm ⟨j, Finset.mem_compl.mpr hj⟩)).val
    left_inv := fun i => by
      by_cases hi : i ∈ p.1.val
      · simp only [hi, ↓reduceDIte, (eJ (eI.symm ⟨i, hi⟩)).property, Subtype.coe_eta]
        change (eI (eJ.symm (eJ (eI.symm ⟨i, hi⟩)))).val = i
        rw [eJ.symm_apply_apply, eI.apply_symm_apply]
      · have hnot : (eJc (eIc.symm ⟨i, Finset.mem_compl.mpr hi⟩)).val ∉ p.2.val :=
          Finset.mem_compl.mp (eJc (eIc.symm ⟨i, Finset.mem_compl.mpr hi⟩)).property
        simp only [hi, ↓reduceDIte, hnot, Subtype.coe_eta]
        change (eIc (eJc.symm (eJc (eIc.symm ⟨i, Finset.mem_compl.mpr hi⟩)))).val = i
        rw [eJc.symm_apply_apply, eIc.apply_symm_apply]
    right_inv := fun j => by
      by_cases hj : j ∈ p.2.val
      · simp only [hj, ↓reduceDIte, (eI (eJ.symm ⟨j, hj⟩)).property, Subtype.coe_eta]
        change (eJ (eI.symm (eI (eJ.symm ⟨j, hj⟩)))).val = j
        rw [eI.symm_apply_apply, eJ.apply_symm_apply]
      · have hnot : (eIc (eJc.symm ⟨j, Finset.mem_compl.mpr hj⟩)).val ∉ p.1.val :=
          Finset.mem_compl.mp (eIc (eJc.symm ⟨j, Finset.mem_compl.mpr hj⟩)).property
        simp only [hj, ↓reduceDIte, hnot, Subtype.coe_eta]
        change (eJc (eIc.symm (eIc (eJc.symm ⟨j, Finset.mem_compl.mpr hj⟩)))).val = j
        rw [eIc.symm_apply_apply, eJc.apply_symm_apply] }

private theorem sortedMatching_eq_sum_of_map {n : ℕ} (I J : Finset (Fin n)) (h : I.card = J.card)
    (f : Fin n → Fin n)
    (hf : ∀ t : Fin I.card, f (I.orderIsoOfFin rfl t).val = (J.orderIsoOfFin h.symm t).val) :
    sortedMatching I J h = ∑ i ∈ I, Finsupp.single (finProdFinEquiv (i, f i)) 1 := by
  let eI : Fin I.card ≃o ↥I := I.orderIsoOfFin rfl
  rw [sortedMatching]
  refine Finset.sum_bij (fun t _ => (eI t).val) (fun t _ => (eI t).property)
    (fun _ _ _ _ hEq => eI.injective (Subtype.ext hEq))
    (fun i hi => ⟨eI.symm ⟨i, hi⟩, Finset.mem_univ _,
      congrArg Subtype.val (eI.apply_symm_apply ⟨i, hi⟩)⟩)
    (fun t _ => by rw [hf t])

private theorem detRow_add_detCol_self {n k : ℕ} (p : MatchingIdx n k) :
    detRow p + detCol p = permExp (diagPerm p) := by
  rw [permExp, ← Finset.sum_add_sum_compl p.1.val,
    detRow, sortedMatching_eq_sum_of_map p.1.val p.2.val (matchingIdx_card_eq p) (diagPerm p),
    detCol, sortedMatching_eq_sum_of_map p.1.valᶜ p.2.valᶜ (matchingIdx_compl_card_eq p)
      (diagPerm p)]
  · intro t
    have hnot : (p.1.valᶜ.orderIsoOfFin rfl t).val ∉ p.1.val :=
      Finset.mem_compl.mp (p.1.valᶜ.orderIsoOfFin rfl t).property
    simp only [diagPerm, Equiv.coe_fn_mk, hnot, ↓reduceDIte, Subtype.coe_eta]
    exact congrArg (fun x => (p.2.valᶜ.orderIsoOfFin (matchingIdx_compl_card_eq p).symm x).val)
      ((p.1.valᶜ.orderIsoOfFin rfl).symm_apply_apply t)
  · intro t
    have hmem : (p.1.val.orderIsoOfFin rfl t).val ∈ p.1.val :=
      (p.1.val.orderIsoOfFin rfl t).property
    simp only [diagPerm, Equiv.coe_fn_mk, hmem, ↓reduceDIte, Subtype.coe_eta]
    exact congrArg (fun x => (p.2.val.orderIsoOfFin (matchingIdx_card_eq p).symm x).val)
      ((p.1.val.orderIsoOfFin rfl).symm_apply_apply t)

private theorem iff_of_ite_add_ite_compl_eq_one {P Q : Prop} [Decidable P] [Decidable Q]
    (h : (if P then (1 : ℕ) else 0) + (if ¬ Q then 1 else 0) = 1) : P ↔ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp only [hp, hq, not_true_eq_false,
    not_false_eq_true, ↓reduceIte] at h ⊢ <;> omega

private theorem permExp_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permExp σ (finProdFinEquiv (i, j)) = permExp σ⁻¹ (finProdFinEquiv (j, i)) := by
  rw [permExp_apply, permExp_apply]
  have hiff : σ i = j ↔ σ⁻¹ j = i := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, eq_comm]
  simp only [hiff]

private theorem mem_iff_of_sortedMatching_add_compl_eq_permExp {n : ℕ}
    {I₁ J₁ I₂ J₂ : Finset (Fin n)} (h₁ : I₁.card = J₁.card) (h₂ : I₂ᶜ.card = J₂.card)
    (σ : Equiv.Perm (Fin n))
    (h : ∀ i j, sortedMatching I₁ J₁ h₁ (finProdFinEquiv (i, j)) +
      sortedMatching I₂ᶜ J₂ h₂ (finProdFinEquiv (i, j)) = permExp σ (finProdFinEquiv (i, j)))
    (i : Fin n) : i ∈ I₁ ↔ i ∈ I₂ := by
  have hsum : ∑ j : Fin n, (sortedMatching I₁ J₁ h₁ (finProdFinEquiv (i, j)) +
      sortedMatching I₂ᶜ J₂ h₂ (finProdFinEquiv (i, j))) =
      ∑ j : Fin n, permExp σ (finProdFinEquiv (i, j)) :=
    Finset.sum_congr rfl fun j _ => h i j
  simp only [Finset.sum_add_distrib, sum_row_sortedMatching, Finset.mem_compl] at hsum
  have hrhs : ∑ j : Fin n, permExp σ (finProdFinEquiv (i, j)) = 1 := by
    rw [Finset.sum_eq_single (σ i)]
    · rw [permExp_apply, ite_eq_left rfl]
    · intro j _ hne
      rw [permExp_apply, ite_eq_right hne.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  exact iff_of_ite_add_ite_compl_eq_one (hsum.trans hrhs)

private theorem eq_of_detRow_add_detCol_eq_permExp {n k : ℕ} {p q : MatchingIdx n k}
    {σ : Equiv.Perm (Fin n)} (h : detRow p + detCol q = permExp σ) : p = q := by
  ext i
  · exact mem_iff_of_sortedMatching_add_compl_eq_permExp (matchingIdx_card_eq p)
      (matchingIdx_compl_card_eq q) σ (fun r c => by
        simpa only [add_apply, detRow, detCol] using
          DFunLike.congr_fun h (finProdFinEquiv (r, c))) i
  · exact mem_iff_of_sortedMatching_add_compl_eq_permExp (matchingIdx_card_eq p).symm
      (matchingIdx_compl_card_eq q).symm σ⁻¹ (fun c r => by
        have hrc := DFunLike.congr_fun h (finProdFinEquiv (r, c))
        simp only [add_apply, detRow, detCol] at hrc
        rwa [sortedMatching_transpose p.1.val p.2.val,
          sortedMatching_transpose q.1.valᶜ q.2.valᶜ, permExp_transpose] at hrc) i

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
    rw [← hcompute, map_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [map_mul, map_C, map_pow, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_C, map_X]
  rw [← hmap]
  exact approximates_map_C F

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
  have h1 : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm
  have h2 : (4 ^ m) ^ 2 < (m * Nat.centralBinom m) ^ 2 := Nat.pow_lt_pow_left h1 (by omega)
  have h3 : 16 ^ m = (4 ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  have h4 : (m * Nat.centralBinom m) ^ 2 = m ^ 2 * ((2 * m).choose m) ^ 2 := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    ring
  rw [h3]
  exact h2.trans_le (h4 ▸ Nat.mul_le_mul_left (m ^ 2) h)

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
      { toFun := fun r i => Fin.cast (by
          fin_cases i
          rfl) r
        invFun := fun f => Fin.cast rfl (f 0)
        left_inv := fun r => Fin.ext rfl
        right_inv := fun f => funext fun i => by
          fin_cases i
          exact Fin.ext rfl }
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
      Equiv.piCongrRight fun i =>
        { toFun := fun b => if b then ⟨1, by simp [a]⟩ else ⟨0, by simp [a]⟩
          invFun := fun r => decide (r.val = 1)
          left_inv := fun b => by cases b <;> rfl
          right_inv := fun r => by
            apply Fin.ext
            have hlt : r.val < 2 := by simpa only [a, Fin.cons_succ] using r.isLt
            have hcases : r.val = 0 ∨ r.val = 1 := by omega
            rcases hcases with h0 | h1
            · simp [h0]
            · simp [h1] }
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
