/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate (Mathlib, implicit root and fixed-point formal power series)

public import CslibFrontier.Foundations.RingTheory.PowerSeries.FurstenbergDiagonal

import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Data.Rat.Init -- shake: keep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Implicit Root and Fixed-Point Power Series

This module defines coefficientwise locally-finite formal summation (`SummableCoeff`, `formalSum`,
`HasFormalSum`) and bivariate `y`-coefficient extraction (`bivarCoeffY`, `bivarCoeffYInt`), then
derives non-iterative formal series and explicit degree truncations for implicit power-series roots
and fixed points inside `namespace Cslib.RingTheory.PowerSeries`.

The characteristic-zero fixed-point and Lagrange-inversion theorems formalize the formal-sum
expansion step for an already-supplied root or fixed point `φ` (leaving root existence to
downstream Hensel lifting), citing [Stanley1999; Gessel2016] as classical background and deriving
them here via the diagonal-extraction framework of `FurstenbergDiagonal.lean` [Furstenberg1967].
The arbitrary-characteristic `∂_y P` root series and the positive-characteristic Hasse-derivative
series and `2 * e * (d + p ^ ℓ)` truncation for `φ(t) ^ (p ^ ℓ)` are original algebraic derivations
in this library from the factored diagonal identities of `FurstenbergDiagonal.lean`.

## Main definitions

* `Cslib.RingTheory.PowerSeries.SummableCoeff`, `Cslib.RingTheory.PowerSeries.formalSum`,
  `Cslib.RingTheory.PowerSeries.HasFormalSum`: coefficientwise local finiteness and formal
  summation of univariate power-series families.
* `Cslib.RingTheory.PowerSeries.bivarCoeffY`, `Cslib.RingTheory.PowerSeries.bivarCoeffYInt`:
  nonnegative and integer-indexed `y`-coefficient extraction on bivariate power series.

## Main results

* `Cslib.RingTheory.PowerSeries.HasFormalSum.hasSum`: formal sums converge in Mathlib's product
  topology `PowerSeries.WithPiTopology`.
* `Cslib.RingTheory.PowerSeries.exists_eq_X_one_sub_mul_of_subst_eq_zero`: Weierstrass linear
  division for implicit power-series roots over any commutative ring.
* `Cslib.RingTheory.PowerSeries.hasFormalSum_implicit_root_pderiv`,
  `Cslib.RingTheory.PowerSeries.trunc_implicit_root_eq_sum`: arbitrary-field formal series and
  `2 * d`-truncated formula for simple power-series roots.
* `Cslib.RingTheory.PowerSeries.hasFormalSum_fixedPoint_charZero`,
  `Cslib.RingTheory.PowerSeries.hasFormalSum_implicit_root_charZero`: characteristic-zero
  fixed-point and `(1 / m)` Lagrange-inversion root series.
* `Cslib.RingTheory.PowerSeries.hasFormalSum_implicit_root_charP`,
  `Cslib.RingTheory.PowerSeries.trunc_implicit_root_charP_eq_sum`: positive-characteristic
  Hasse-derivative formal series and `2 * e * (d + p ^ ℓ)` truncation for `φ(t) ^ (p ^ ℓ)`.

## References

* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
* [R. P. Stanley, *Enumerative Combinatorics*, Volume 2][Stanley1999].
* [I. M. Gessel, *Lagrange inversion*][Gessel2016].
-/

public section

namespace Cslib.RingTheory.PowerSeries

open Finset Polynomial
open scoped _root_.PowerSeries

/-! ### Formal locally-finite summation of univariate power series -/

section FormalSum

variable {ι R : Type*} [Semiring R]

/-- A family `f : ι → R⟦X⟧` of univariate formal power series is *coefficientwise locally finite*
if for each degree `k : ℕ`, only finitely many indices `i : ι` have nonzero `X ^ k`-coefficient. -/
def SummableCoeff (f : ι → R⟦X⟧) : Prop :=
  ∀ k : ℕ, {i : ι | PowerSeries.coeff k (f i) ≠ 0}.Finite

/-- Characterization of `SummableCoeff` in terms of degreewise finite support. -/
theorem summableCoeff_iff (f : ι → R⟦X⟧) :
    SummableCoeff f ↔ ∀ k : ℕ, {i : ι | PowerSeries.coeff k (f i) ≠ 0}.Finite :=
  Iff.rfl

/-- The formal coefficientwise sum of a family `f : ι → R⟦X⟧` of formal power series. -/
noncomputable def formalSum (f : ι → R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ ∑ᶠ i, PowerSeries.coeff k (f i)

/-- `HasFormalSum f g` asserts that `f` is coefficientwise locally finite and its formal sum is
`g`, avoiding any totalized junk value on non-locally-finite families. -/
def HasFormalSum (f : ι → R⟦X⟧) (g : R⟦X⟧) : Prop :=
  SummableCoeff f ∧ formalSum f = g

/-- Characterization of `HasFormalSum` as local finiteness together with `formalSum f = g`. -/
theorem hasFormalSum_iff (f : ι → R⟦X⟧) (g : R⟦X⟧) :
    HasFormalSum f g ↔ SummableCoeff f ∧ formalSum f = g :=
  Iff.rfl

/-- The `k`-th coefficient of `formalSum f` is the `finsum` of the `k`-th coefficients. -/
@[simp]
theorem coeff_formalSum (f : ι → R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (formalSum f) = ∑ᶠ i, PowerSeries.coeff k (f i) :=
  PowerSeries.coeff_mk k _

/-- Extract local finiteness from `HasFormalSum`. -/
theorem HasFormalSum.summableCoeff {f : ι → R⟦X⟧} {g : R⟦X⟧} (h : HasFormalSum f g) :
    SummableCoeff f :=
  h.1

/-- Extract the formal sum identity from `HasFormalSum`. -/
theorem HasFormalSum.formalSum_eq {f : ι → R⟦X⟧} {g : R⟦X⟧} (h : HasFormalSum f g) :
    formalSum f = g :=
  h.2

/-- Uniqueness of formal sums. -/
theorem HasFormalSum.unique {f : ι → R⟦X⟧} {g₁ g₂ : R⟦X⟧}
    (h₁ : HasFormalSum f g₁) (h₂ : HasFormalSum f g₂) : g₁ = g₂ :=
  h₁.2.symm.trans h₂.2

/-- Criterion for `HasFormalSum` via explicit finite support bounds at each degree `k`. -/
theorem hasFormalSum_of_support_subset_finset {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (s : ℕ → Finset ι)
    (hsupp : ∀ k i, i ∉ s k → PowerSeries.coeff k (f i) = 0)
    (hsum : ∀ k, ∑ i ∈ s k, PowerSeries.coeff k (f i) = PowerSeries.coeff k g) :
    HasFormalSum f g := by
  refine ⟨fun k ↦ (s k).finite_toSet.subset fun i hi ↦ ?_, PowerSeries.ext fun k ↦ ?_⟩
  · by_contra hmem
    exact hi (hsupp k i hmem)
  · rw [coeff_formalSum, finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_, hsum k]
    by_contra hmem
    exact hi (hsupp k i hmem)

open scoped _root_.PowerSeries.WithPiTopology in
/-- Any `HasFormalSum` converges in Mathlib's product topology `PowerSeries.WithPiTopology` for any
topological structure on the coefficient semiring `R`. -/
theorem HasFormalSum.hasSum [TopologicalSpace R] {f : ι → R⟦X⟧} {g : R⟦X⟧}
    (h : HasFormalSum f g) : HasSum f g := by
  rw [_root_.PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  let s := (h.1 d).toFinset
  have hzero : ∀ i ∉ s, PowerSeries.coeff d (f i) = 0 := by
    intro i hi
    by_contra hne
    exact hi ((h.1 d).mem_toFinset.mpr hne)
  have hval : ∑ i ∈ s, PowerSeries.coeff d (f i) = PowerSeries.coeff d g := by
    rw [← finsum_eq_sum_of_support_subset _ (fun i hi ↦ (h.1 d).mem_toFinset.mpr hi),
      ← coeff_formalSum, h.2]
  exact hval ▸ hasSum_sum_of_ne_finset_zero hzero

end FormalSum

/-! ### Bivariate `y`-coefficient extraction -/

section BivarCoeffY

variable {R : Type*} [Semiring R]

/-- The coefficient `[y ^ b] F(t, y)` of a bivariate formal power series `F`, as a univariate
formal power series in `t`. -/
noncomputable def bivarCoeffY (b : ℕ) (F : MvPowerSeries (Fin 2) R) : R⟦X⟧ :=
  PowerSeries.mk fun a ↦ MvPowerSeries.coeff (bivarIdx a b) F

/-- The `a`-th `t`-coefficient of `bivarCoeffY b F` is the `(a, b)`-coefficient of `F`. -/
@[simp]
theorem coeff_bivarCoeffY (b : ℕ) (F : MvPowerSeries (Fin 2) R) (a : ℕ) :
    PowerSeries.coeff a (bivarCoeffY b F) = MvPowerSeries.coeff (bivarIdx a b) F :=
  PowerSeries.coeff_mk a _

@[simp]
theorem bivarCoeffY_zero_right (b : ℕ) : bivarCoeffY b (0 : MvPowerSeries (Fin 2) R) = 0 := by
  ext a
  simp

theorem bivarCoeffY_add (b : ℕ) (F G : MvPowerSeries (Fin 2) R) :
    bivarCoeffY b (F + G) = bivarCoeffY b F + bivarCoeffY b G := by
  ext a
  simp

theorem bivarCoeffY_smul (b : ℕ) (c : R) (F : MvPowerSeries (Fin 2) R) :
    bivarCoeffY b (c • F) = c • bivarCoeffY b F := by
  ext a
  simp

/-- Integer-indexed `y`-coefficient `[y ^ k] F(t, y)` (`0` for `k < 0`), matching Laurent-series
coefficient extraction on bivariate power series. -/
noncomputable def bivarCoeffYInt (k : ℤ) (F : MvPowerSeries (Fin 2) R) : R⟦X⟧ :=
  if k < 0 then 0 else bivarCoeffY k.toNat F

@[simp]
theorem bivarCoeffYInt_of_lt_zero {k : ℤ} (hk : k < 0) (F : MvPowerSeries (Fin 2) R) :
    bivarCoeffYInt k F = 0 :=
  ite_eq_left hk

@[simp]
theorem bivarCoeffYInt_natCast (b : ℕ) (F : MvPowerSeries (Fin 2) R) :
    bivarCoeffYInt (b : ℤ) F = bivarCoeffY b F := by
  simp [bivarCoeffYInt]

end BivarCoeffY

/-! ### Implicit root division, formal series, and degree truncations -/

section ImplicitSeries

private lemma weight_bivarIdx (w : Fin 2 → ℕ) (a b : ℕ) :
    Finsupp.weight w (bivarIdx a b) = a * w 0 + b * w 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp

private lemma coeff_X_one_pow_mul {R : Type*} [Semiring R] (M : MvPowerSeries (Fin 2) R)
    (r a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a (b + r)) (MvPowerSeries.X 1 ^ r * M) =
      MvPowerSeries.coeff (bivarIdx a b) M := by
  have hidx : bivarIdx a (b + r) = Finsupp.single (1 : Fin 2) r + bivarIdx a b := by
    ext i
    fin_cases i <;> simp [Nat.add_comm]
  rw [hidx, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_add_monomial_mul, one_mul]

private theorem coeff_subst_X_zero {R : Type*} [CommRing R]
    (G : MvPowerSeries (Fin 2) R) (a : ℕ) :
    PowerSeries.coeff a (G.subst ![(PowerSeries.X : R⟦X⟧), 0]) =
      MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) a) G := by
  have hsub : MvPowerSeries.HasSubst ![(PowerSeries.X : R⟦X⟧), 0] :=
    hasSubst_finTwo _root_.PowerSeries.HasSubst.X' _root_.PowerSeries.HasSubst.zero'
  change MvPowerSeries.coeff (Finsupp.single () a) (G.subst _) = _
  rw [MvPowerSeries.coeff_subst hsub, finsum_eq_single _ (Finsupp.single 0 a)]
  · simp [Finsupp.prod_single_index, PowerSeries.X, MvPowerSeries.X_pow_eq]
  · intro d hd
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases eq_or_ne (d 1) 0 with h1 | h1
    · have hne : a ≠ d 0 := fun h ↦ hd (by
        ext i
        fin_cases i <;> simp [h, h1])
      simp [h1, PowerSeries.X, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, hne]
    · simp [zero_pow h1]

/-- **Weierstrass linear division for power-series roots.** Over any commutative ring `R`, if
`P(t, φ(t)) = 0` with `φ(0) = 0`, then `P(t, y) = (y - φ(t)) * Q(t, y)` for a bivariate power
series `Q` satisfying `Q(0, 0) = (∂_y P)(0, 0)`. -/
theorem exists_eq_X_one_sub_mul_of_subst_eq_zero {R : Type*} [CommRing R]
    {P : MvPowerSeries (Fin 2) R} {φ : R⟦X⟧}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0) :
    ∃ Q : MvPowerSeries (Fin 2) R,
      P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) * Q ∧
      MvPowerSeries.constantCoeff Q = MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) := by
  have hφ_mv0 : MvPowerSeries.constantCoeff (φ.toMvPowerSeries (0 : Fin 2)) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.toMvPowerSeries_coeff_eq_zero (by simp) hφ0]
  let vpos : Fin 2 → MvPowerSeries (Fin 2) R :=
    ![MvPowerSeries.X 0, MvPowerSeries.X 1 + φ.toMvPowerSeries (0 : Fin 2)]
  let vneg : Fin 2 → MvPowerSeries (Fin 2) R :=
    ![MvPowerSeries.X 0, MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)]
  have hsub_pos : MvPowerSeries.HasSubst vpos :=
    hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0)
      ((_root_.PowerSeries.HasSubst.X 1).add
        (_root_.PowerSeries.HasSubst.of_constantCoeff_zero hφ_mv0))
  have hsub_neg : MvPowerSeries.HasSubst vneg :=
    hasSubst_finTwo (_root_.PowerSeries.HasSubst.X 0) (by
      rw [sub_eq_add_neg]
      exact (_root_.PowerSeries.HasSubst.X 1).add
        (_root_.PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hφ_mv0])))
  set P₁ := P.subst vpos
  have hP₁_dvd : MvPowerSeries.X 1 ∣ P₁ := by
    refine MvPowerSeries.X_dvd_iff.mpr fun d hd ↦ ?_
    have hd_eq : d = Finsupp.single (0 : Fin 2) (d 0) := by
      ext i
      fin_cases i <;> simp [hd]
    let vev : Fin 2 → R⟦X⟧ := ![(PowerSeries.X : R⟦X⟧), 0]
    have hsub_ev : MvPowerSeries.HasSubst vev :=
      hasSubst_finTwo _root_.PowerSeries.HasSubst.X' _root_.PowerSeries.HasSubst.zero'
    rw [hd_eq, ← coeff_subst_X_zero P₁ (d 0)]
    change PowerSeries.coeff (d 0) ((MvPowerSeries.subst vev ∘ MvPowerSeries.subst vpos) P) = 0
    rw [MvPowerSeries.subst_comp_subst hsub_pos hsub_ev]
    have hcomp : (fun i : Fin 2 ↦ (vpos i).subst vev) = ![PowerSeries.X, φ] :=
      funext (Fin.forall_fin_two.mpr ⟨by
        simpa [vpos, vev] using MvPowerSeries.subst_X hsub_ev (0 : Fin 2), by
        dsimp only [vpos]
        rw [Matrix.cons_val_one, Matrix.cons_val_zero, ← MvPowerSeries.substAlgHom_apply hsub_ev,
          map_add, MvPowerSeries.substAlgHom_apply hsub_ev, MvPowerSeries.subst_X hsub_ev 1,
          MvPowerSeries.substAlgHom_apply hsub_ev, PowerSeries.subst_toMvPowerSeries hsub_ev]
        simp [vev, PowerSeries.X_subst]⟩)
    rw [hcomp, hroot, map_zero]
  obtain ⟨Q₁, hP₁_eq⟩ := hP₁_dvd
  let Q := Q₁.subst vneg
  have hP_recover : P₁.subst vneg = P := by
    change (MvPowerSeries.subst vneg ∘ MvPowerSeries.subst vpos) P = P
    rw [MvPowerSeries.subst_comp_subst hsub_pos hsub_neg]
    have hid : (fun i : Fin 2 ↦ (vpos i).subst vneg) = MvPowerSeries.X :=
      funext (Fin.forall_fin_two.mpr ⟨by
        simpa [vpos, vneg] using MvPowerSeries.subst_X hsub_neg (0 : Fin 2), by
        dsimp only [vpos]
        rw [Matrix.cons_val_one, Matrix.cons_val_zero, ← MvPowerSeries.substAlgHom_apply hsub_neg,
          map_add, MvPowerSeries.substAlgHom_apply hsub_neg, MvPowerSeries.subst_X hsub_neg 1,
          MvPowerSeries.substAlgHom_apply hsub_neg, PowerSeries.subst_toMvPowerSeries hsub_neg]
        simp [vneg, ← PowerSeries.toMvPowerSeries_eq_subst]⟩)
    rw [hid, MvPowerSeries.subst_self]
    rfl
  have hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) * Q := by
    rw [← hP_recover, hP₁_eq, ← MvPowerSeries.substAlgHom_apply hsub_neg]
    simpa [Q, vneg, MvPowerSeries.subst_X hsub_neg (1 : Fin 2)] using
      map_mul (MvPowerSeries.substAlgHom hsub_neg) (MvPowerSeries.X 1) Q₁
  refine ⟨Q, hfac, ?_⟩
  rw [hfac, Derivation.leibniz, pderiv_one_X_one_sub_toMvPowerSeries, smul_eq_mul, smul_eq_mul,
    mul_one, map_add, map_mul, map_sub, MvPowerSeries.constantCoeff_X, hφ_mv0, sub_zero, zero_mul,
    zero_add]

/-- Weighted order bound for `α y ^ (q * e) - P(t, y)` when `P = (y ^ q - B) ^ e * Q` with
`t ^ q ∣ B` and `Q(0, 0) = α`: with weights `w = ![e + 1, 1]`, the weighted order is at least
`q * e + 1`. -/
private theorem weightedOrder_sub_pow_mul_ge {R : Type*} [CommRing R]
    {P Q B : MvPowerSeries (Fin 2) R} {q e : ℕ} {α : R}
    (hq : 1 ≤ q) (hQ0 : MvPowerSeries.constantCoeff Q = α)
    (hB : ∀ a b, a < q → MvPowerSeries.coeff (bivarIdx a b) B = 0)
    (hP : P = (MvPowerSeries.X 1 ^ q - B) ^ e * Q) :
    ((q * e + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P).weightedOrder ![e + 1, 1] := by
  let w : Fin 2 → ℕ := ![e + 1, 1]
  have hsplit : MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P =
      MvPowerSeries.X 1 ^ (q * e) * (MvPowerSeries.C α - Q) +
        (MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e) * Q := by
    rw [hP]
    ring
  rw [hsplit]
  have h1 : ((q * e + 1 : ℕ) : ℕ∞) ≤
      (MvPowerSeries.X 1 ^ (q * e) * (MvPowerSeries.C α - Q)).weightedOrder w := by
    have hX : ((q * e : ℕ) : ℕ∞) ≤
        (MvPowerSeries.X 1 ^ (q * e) : MvPowerSeries (Fin 2) R).weightedOrder w := by
      refine MvPowerSeries.nat_le_weightedOrder w fun d hd ↦ ?_
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
      split_ifs with hdeq
      · subst hdeq
        simp [w, Finsupp.weight, Finsupp.linearCombination_single] at hd
      · rfl
    have hQ : ((1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.C α - Q).weightedOrder w := by
      refine MvPowerSeries.nat_le_weightedOrder w fun d hd ↦ ?_
      rw [eq_bivarIdx d, weight_bivarIdx] at hd
      have hd0 : d = 0 := by
        ext i
        fin_cases i <;> simp [w] at hd ⊢ <;> omega
      rw [hd0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub,
        MvPowerSeries.constantCoeff_C, hQ0, sub_self]
    exact (Nat.cast_add (R := ℕ∞) (q * e) 1 ▸ add_le_add hX hQ).trans
      (MvPowerSeries.le_weightedOrder_mul w)
  have h2 : ((q * e + 1 : ℕ) : ℕ∞) ≤
      ((MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e) * Q).weightedOrder w := by
    have hB_ord : (((e + 1) * q : ℕ) : ℕ∞) ≤ B.weightedOrder w := by
      refine MvPowerSeries.nat_le_weightedOrder w fun d hd ↦ ?_
      rw [eq_bivarIdx d] at hd ⊢
      rw [weight_bivarIdx] at hd
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hd
      exact hB (d 0) (d 1) (by nlinarith)
    obtain ⟨K, hK⟩ : B ∣ (MvPowerSeries.X 1 ^ q - B) ^ e - MvPowerSeries.X 1 ^ (q * e) := by
      have hd := sub_dvd_pow_sub_pow (MvPowerSeries.X 1 ^ q - B) (MvPowerSeries.X 1 ^ q) e
      rw [sub_sub_cancel_left, neg_dvd, ← pow_mul] at hd
      exact hd
    have hneg : MvPowerSeries.X 1 ^ (q * e) - (MvPowerSeries.X 1 ^ q - B) ^ e = -(B * K) := by
      linear_combination -hK
    have hle : ((q * e + 1 : ℕ) : ℕ∞) ≤ (((e + 1) * q : ℕ) : ℕ∞) := by
      exact_mod_cast (show q * e + 1 ≤ (e + 1) * q by nlinarith)
    rw [hneg, neg_mul, MvPowerSeries.weightedOrder_neg, mul_assoc]
    exact hle.trans (hB_ord.trans (le_self_add.trans (MvPowerSeries.le_weightedOrder_mul w)))
  exact (le_min h1 h2).trans (MvPowerSeries.min_weightedOrder_le_add w)

/-- Sharp degreewise vanishing of `bivarCoeffYInt (q * (e * (m + 1) - 2)) (D * R₀ ^ m)` whenever
`((e + 1) * k + q * (e - 2) : ℤ) < m`. -/
private theorem coeff_bivarCoeffYInt_mul_pow_eq_zero {R : Type*} [CommRing R]
    {P Q D B : MvPowerSeries (Fin 2) R} {q e : ℕ} {α : R}
    (hq : 1 ≤ q) (hQ0 : MvPowerSeries.constantCoeff Q = α)
    (hB : ∀ a b, a < q → MvPowerSeries.coeff (bivarIdx a b) B = 0)
    (hP : P = (MvPowerSeries.X 1 ^ q - B) ^ e * Q)
    (k m : ℕ) (hm : (e + 1 : ℤ) * k + (q : ℤ) * ((e : ℤ) - 2) < m) :
    PowerSeries.coeff k
      (bivarCoeffYInt ((q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2))
        (D * (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P) ^ m)) = 0 := by
  let w : Fin 2 → ℕ := ![e + 1, 1]
  set R₀ := MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P
  set idx : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
  rcases lt_or_ge idx 0 with hneg | hnonneg
  · rw [bivarCoeffYInt_of_lt_zero hneg, map_zero]
  · rw [← Int.toNat_of_nonneg hnonneg, bivarCoeffYInt_natCast, coeff_bivarCoeffY]
    have hord_R : ((q * e + 1 : ℕ) : ℕ∞) ≤ R₀.weightedOrder w :=
      weightedOrder_sub_pow_mul_ge hq hQ0 hB hP
    have hord : ((m * (q * e + 1) : ℕ) : ℕ∞) ≤ (D * R₀ ^ m).weightedOrder w := by
      have hpow : ((m * (q * e + 1) : ℕ) : ℕ∞) ≤ (R₀ ^ m).weightedOrder w := by
        simpa only [nsmul_eq_mul, ← Nat.cast_mul] using
          (nsmul_le_nsmul_right hord_R m).trans (MvPowerSeries.le_weightedOrder_pow w m)
      exact hpow.trans (le_add_self.trans (MvPowerSeries.le_weightedOrder_mul w))
    have hlt_nat : Finsupp.weight w (bivarIdx k idx.toNat) < m * (q * e + 1) := by
      rw [weight_bivarIdx]
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
      zify
      rw [Int.toNat_of_nonneg hnonneg]
      linarith
    exact MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder w
      ((Nat.cast_lt.mpr hlt_nat).trans_le hord)

private lemma coeff_X_one_pow_mul_bivarBlowup_eq_bivarCoeffYInt {R : Type*} [CommRing R]
    {q e : ℕ} (M : MvPowerSeries (Fin 2) R) (k m : ℕ) :
    MvPowerSeries.coeff (bivarIdx k (k + q * e + q * e * m))
      (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup M) =
      PowerSeries.coeff k (bivarCoeffYInt ((q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)) M) := by
  set idx : ℤ := (q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)
  rcases lt_or_ge idx 0 with hneg | hnonneg
  · rw [bivarCoeffYInt_of_lt_zero hneg, map_zero, MvPowerSeries.coeff_mul]
    have hlt_2q : k + q * e + q * e * m < k + 2 * q := by
      zify
      nlinarith
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at huv
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial]
    split_ifs with huv1
    · have hu0 : uv.2 0 = k := by simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) huv
      have hb : 2 * q + uv.2 1 = k + q * e + q * e * m := by
        simpa [huv1] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) huv
      rw [eq_bivarIdx uv.2, hu0, coeff_bivarBlowup, ite_eq_right (by omega), mul_zero]
    · exact zero_mul _
  · rw [← Int.toNat_of_nonneg hnonneg, bivarCoeffYInt_natCast, coeff_bivarCoeffY]
    have hsum_eq : k + q * e + q * e * m = idx.toNat + k + 2 * q := by
      zify
      rw [Int.toNat_of_nonneg hnonneg]
      ring
    rw [hsum_eq, coeff_X_one_pow_mul _ (2 * q) k (idx.toNat + k), coeff_bivarBlowup,
      ite_eq_left (Nat.le_add_left k idx.toNat), Nat.add_sub_cancel]

/-- Geometric-series coefficient expansion connecting a blowup diagonal quotient to the finite sum
of `y`-coefficients of `D * (α y ^ (q * e) - P) ^ m` for any truncation bound `N` above the sharp
vanishing threshold `(e + 1) * k + q * (e - 2)`. -/
private theorem coeff_bivarDiag_quotient_eq_sum {F : Type*} [Field F]
    {P Q D B : MvPowerSeries (Fin 2) F} {q e : ℕ} {α c : F}
    (hq : 1 ≤ q) (hc : c ≠ 0) (hα : α ≠ 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α)
    (hB : ∀ a b, a < q → MvPowerSeries.coeff (bivarIdx a b) B = 0)
    (hP : P = (MvPowerSeries.X 1 ^ q - B) ^ e * Q)
    (k N : ℕ) (hN : (e + 1 : ℤ) * k + (q : ℤ) * ((e : ℤ) - 2) ≤ N)
    {U_P V_P S : MvPowerSeries (Fin 2) F}
    (hUP : bivarBlowup P = MvPowerSeries.X 1 ^ (q * e) * U_P)
    (hUP0 : MvPowerSeries.constantCoeff U_P = α)
    (hUV_P : U_P * V_P = 1)
    (hS : MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D = S * (MvPowerSeries.C c * bivarBlowup P)) :
    PowerSeries.coeff k (bivarDiag S) =
      ∑ m ∈ range (N + 1),
        PowerSeries.coeff k ((c⁻¹ * (α ^ (m + 1))⁻¹) •
          bivarCoeffYInt ((q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2))
            (D * (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P) ^ m)) := by
  set R₀ := MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) - P
  set E : MvPowerSeries (Fin 2) F := 1 - MvPowerSeries.C α⁻¹ * U_P
  have hE0 : MvPowerSeries.constantCoeff E = 0 := by simp [E, hUP0, inv_mul_cancel₀ hα]
  have hα_inv : MvPowerSeries.C α⁻¹ * MvPowerSeries.C α = (1 : MvPowerSeries (Fin 2) F) := by
    rw [← map_mul MvPowerSeries.C, inv_mul_cancel₀ hα, map_one]
  have hc_inv : MvPowerSeries.C c⁻¹ * MvPowerSeries.C c = (1 : MvPowerSeries (Fin 2) F) := by
    rw [← map_mul MvPowerSeries.C, inv_mul_cancel₀ hc, map_one]
  have hR₀_blow : bivarBlowup R₀ = MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e) * E := by
    have hCα : bivarBlowup (MvPowerSeries.C α) = MvPowerSeries.C α := AlgHom.commutes bivarBlowup α
    simp only [R₀, E, map_sub, map_mul, map_pow, hCα, bivarBlowup_X_one, hUP]
    linear_combination MvPowerSeries.X 1 ^ (q * e) * U_P * hα_inv
  have hS_cancel : MvPowerSeries.X 1 ^ (q * e) * S =
      MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D * V_P) := by
    rw [hS, hUP]
    linear_combination -MvPowerSeries.X 1 ^ (q * e) * S * hc_inv -
      MvPowerSeries.C c⁻¹ * MvPowerSeries.C c * MvPowerSeries.X 1 ^ (q * e) * S * hUV_P
  rw [coeff_bivarDiag, ← coeff_X_one_pow_mul S (q * e) k k, hS_cancel]
  set N₁ := max N (2 * k + q * e + 1)
  have hsum_eq :
      ∑ m ∈ range (N + 1), PowerSeries.coeff k ((c⁻¹ * (α ^ (m + 1))⁻¹) •
        bivarCoeffYInt ((q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)) (D * R₀ ^ m)) =
      ∑ m ∈ range (N₁ + 1), PowerSeries.coeff k ((c⁻¹ * (α ^ (m + 1))⁻¹) •
        bivarCoeffYInt ((q : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2)) (D * R₀ ^ m)) :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _))) fun m _ hm ↦ by
      rw [PowerSeries.coeff_smul,
        coeff_bivarCoeffYInt_mul_pow_eq_zero hq hQ0 hB hP k m (by
          rw [mem_range] at hm
          omega),
        smul_zero]
  rw [hsum_eq]
  have hVP_geom : V_P = MvPowerSeries.C α⁻¹ * (∑ m ∈ range (N₁ + 1), E ^ m) +
      E ^ (N₁ + 1) * V_P := by
    have h1 : (1 - E) * (MvPowerSeries.C α * V_P) = 1 := by
      rw [show 1 - E = MvPowerSeries.C α⁻¹ * U_P by simp [E]]
      linear_combination hα_inv + MvPowerSeries.C α⁻¹ * MvPowerSeries.C α * hUV_P
    linear_combination -(1 - E ^ (N₁ + 1)) * V_P * hα_inv +
      MvPowerSeries.C α⁻¹ * (∑ m ∈ range (N₁ + 1), E ^ m) * h1 -
      MvPowerSeries.C α⁻¹ * (MvPowerSeries.C α * V_P) * geom_sum_mul_neg E (N₁ + 1)
  rw [hVP_geom, mul_add, mul_add, map_add]
  have htail_zero : MvPowerSeries.coeff (bivarIdx k (k + q * e))
      (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
        (E ^ (N₁ + 1) * V_P))) = 0 := by
    have hord : ((N₁ + 1 : ℕ) : ℕ∞) ≤ (E ^ (N₁ + 1) *
        (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D * V_P))).order :=
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero (N₁ + 1) hE0).trans
        (le_self_add.trans MvPowerSeries.le_order_mul)
    have hdeg : Finsupp.degree (bivarIdx k (k + q * e)) < N₁ + 1 := by
      rw [Finsupp.degree_eq_weight_one, weight_bivarIdx]
      simp only [mul_one]
      omega
    rw [show MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
        (E ^ (N₁ + 1) * V_P)) = E ^ (N₁ + 1) *
        (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D * V_P)) by ring]
    exact MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr hdeg).trans_le hord)
  rw [htail_zero, add_zero]
  simp_rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← coeff_X_one_pow_mul _ (q * e * m) k (k + q * e)]
  have hpow_E : MvPowerSeries.X 1 ^ (q * e * m) *
      (MvPowerSeries.C c⁻¹ * (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup D *
        (MvPowerSeries.C α⁻¹ * E ^ m))) =
      MvPowerSeries.C (c⁻¹ * (α ^ (m + 1))⁻¹) *
        (MvPowerSeries.X 1 ^ (2 * q) * bivarBlowup (D * R₀ ^ m)) := by
    have hEm : (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (q * e)) ^ m * E ^ m =
        bivarBlowup (R₀ ^ m) := by rw [map_pow, hR₀_blow, ← mul_pow]
    have hαm :
        MvPowerSeries.C (α ^ m)⁻¹ * (MvPowerSeries.C α : MvPowerSeries (Fin 2) F) ^ m = 1 := by
      rw [← map_pow MvPowerSeries.C, ← map_mul MvPowerSeries.C,
        inv_mul_cancel₀ (pow_ne_zero m hα), map_one]
    rw [map_mul bivarBlowup, ← hEm, pow_succ, mul_inv_rev, map_mul MvPowerSeries.C,
      map_mul MvPowerSeries.C, pow_mul (MvPowerSeries.X 1), mul_pow (MvPowerSeries.C α)]
    linear_combination -MvPowerSeries.C c⁻¹ * MvPowerSeries.C α⁻¹ * MvPowerSeries.X 1 ^ (2 * q) *
      bivarBlowup D * ((MvPowerSeries.X 1 ^ (q * e)) ^ m * E ^ m) * hαm
  rw [hpow_E, MvPowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul,
    coeff_X_one_pow_mul_bivarBlowup_eq_bivarCoeffYInt]

private theorem coeff_implicit_root_pderiv_eq_sum {F : Type*} [Field F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) :
    let gterm : ℕ → F⟦X⟧ := fun m ↦ if m = 0 then 0 else
      (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
        (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)
    (∀ k m, 2 * k < m → PowerSeries.coeff k (gterm m) = 0) ∧
    ∀ k N, 2 * k ≤ N → PowerSeries.coeff k φ = ∑ m ∈ Icc 1 N, PowerSeries.coeff k (gterm m) := by
  intro gterm
  obtain ⟨Q, hfac, hQ0'⟩ := exists_eq_X_one_sub_mul_of_subst_eq_zero hφ0 hroot
  have hQ0 : MvPowerSeries.constantCoeff Q = α := hQ0'.trans hα_eq
  have hB : ∀ a b, a < 1 →
      MvPowerSeries.coeff (bivarIdx a b) (φ.toMvPowerSeries (0 : Fin 2)) = 0 := fun a b ha ↦
    PowerSeries.toMvPowerSeries_coeff_eq_zero (by
      simp only [bivarIdx_apply_zero]
      omega) hφ0
  have hP1 : P = (MvPowerSeries.X 1 ^ 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ 1 * Q := by
    simpa using hfac
  have hterm_eq (m : ℕ) : gterm m =
      ((1 : F)⁻¹ * (α ^ (m + 1))⁻¹) •
        bivarCoeffYInt (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2))
          (MvPowerSeries.pderiv 1 P *
            (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (1 * 1) - P) ^ m) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [gterm]
    · have hexp : (((1 : ℕ) : ℤ) * (((1 : ℕ) : ℤ) * ((m : ℤ) + 1) - 2)) = ((m - 1 : ℕ) : ℤ) := by
        omega
      dsimp only [gterm]
      rw [ite_eq_right hm0, hexp, bivarCoeffYInt_natCast, inv_one, one_mul, mul_one, pow_one]
  have hvan : ∀ k m, 2 * k < m → PowerSeries.coeff k (gterm m) = 0 := fun k m hm ↦ by
    rw [hterm_eq, PowerSeries.coeff_smul,
      coeff_bivarCoeffYInt_mul_pow_eq_zero (q := 1) (e := 1) le_rfl hQ0 hB hP1 k m (by omega),
      smul_zero]
  have hpderivP : MvPowerSeries.pderiv 1 P =
      MvPowerSeries.C (1 : F) *
          (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (1 * (1 - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (1 * 1) *
          MvPowerSeries.pderiv 1 Q := by
    rw [hfac, Derivation.leibniz, pderiv_one_X_one_sub_toMvPowerSeries, smul_eq_mul, smul_eq_mul,
      mul_one, add_comm]
    simp
  obtain ⟨V, U_P, V_P, S, hUP, hUP0, hUV_P, hS_eq, hVdiag, hdiag⟩ :=
    exists_bivarBlowup_quotient_of_leibniz (q := 1) (e := 1) le_rfl le_rfl one_ne_zero hφ0 hQ0 hα
      (by simpa [one_mul] using hfac) hpderivP
  refine ⟨hvan, fun k N hN ↦ ?_⟩
  have h1 := coeff_bivarDiag_quotient_eq_sum (D := MvPowerSeries.pderiv 1 P) (q := 1) (e := 1)
    (c := 1) le_rfl one_ne_zero hα hQ0 hB hP1 k N (by omega) hUP hUP0 hUV_P hS_eq
  rw [hdiag, pow_one, hVdiag] at h1
  rw [h1]
  have hsub : Icc 1 N ⊆ range (N + 1) := fun m hm ↦ by
    rw [mem_Icc] at hm
    rw [mem_range]
    omega
  rw [Finset.sum_congr rfl fun m _ ↦ congrArg (PowerSeries.coeff k) (hterm_eq m).symm]
  symm
  refine Finset.sum_subset hsub fun m hm' hm ↦ ?_
  rw [mem_range] at hm'
  rw [mem_Icc, not_and_or] at hm
  have hm0 : m = 0 := by omega
  simp [hm0, gterm]

/-- Arbitrary-field implicit power-series root formula (original derivation from
`FurstenbergDiagonal.lean`): if `P(t, y) ∈ F⟦t, y⟧` and `φ(t) ∈ F⟦t⟧` satisfy `φ(0) = 0`,
`P(t, φ(t)) = 0`, and `(∂_y P)(0, 0) = α ≠ 0`, then
`φ(t) = ∑_{m ≥ 1} α^{-(m + 1)} [y ^ (m - 1)] (∂_y P · (α y - P) ^ m)`. -/
theorem hasFormalSum_implicit_root_pderiv {F : Type*} [Field F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) :
    HasFormalSum
      (fun m : ℕ ↦ if m = 0 then 0 else
        (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
          (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m))
      φ := by
  obtain ⟨hvan, hsum_k⟩ := coeff_implicit_root_pderiv_eq_sum hφ0 hroot hα_eq hα
  refine hasFormalSum_of_support_subset_finset (fun k ↦ Icc 1 (2 * k))
    (fun k m hm ↦ ?_) (fun k ↦ (hsum_k k (2 * k) le_rfl).symm)
  rw [mem_Icc, not_and_or] at hm
  rcases hm with hm0 | hmgt
  · simp [show m = 0 by omega]
  · exact hvan k m (by omega)

/-- Degree-truncated implicit root formula (arbitrary field): when `φ(0) = 0`, `P(t, φ(t)) = 0`,
and `(∂_y P)(0, 0) = α ≠ 0`, truncating the `∂_y P` root series at any `N ≥ 2 * d` recovers
`PowerSeries.trunc (d + 1) φ`. -/
theorem trunc_implicit_root_eq_sum {F : Type*} [Field F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) {d N : ℕ} (hN : 2 * d ≤ N) :
    PowerSeries.trunc (d + 1) φ =
      PowerSeries.trunc (d + 1) (∑ m ∈ Icc 1 N,
        (α ^ (m + 1))⁻¹ • bivarCoeffY (m - 1)
          (MvPowerSeries.pderiv 1 P * (MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)) := by
  obtain ⟨_, hsum_k⟩ := coeff_implicit_root_pderiv_eq_sum hφ0 hroot hα_eq hα
  ext k
  simp only [PowerSeries.coeff_trunc]
  split_ifs with hk
  · rw [hsum_k k N (by omega), map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by
      have := (mem_Icc.mp hm).1
      omega
    simp only [ite_eq_right hm0]
  · rfl

private lemma sum_bivarCoeffY_one_sub_pderiv_mul_pow {F : Type*} [Field F] [CharZero F]
    (G : MvPowerSeries (Fin 2) F) (k N : ℕ) :
    ∑ m ∈ Icc 1 N,
        PowerSeries.coeff k (bivarCoeffY (m - 1) ((1 - MvPowerSeries.pderiv 1 G) * G ^ m)) =
      ∑ m ∈ Icc 1 N, ((m : F)⁻¹ * MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m)) -
        (N : F) * ((N : F) + 1)⁻¹ * MvPowerSeries.coeff (bivarIdx k N) (G ^ (N + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)),
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih, Nat.add_sub_cancel,
      coeff_bivarCoeffY, sub_mul, one_mul, map_sub]
    have hp := congrArg (MvPowerSeries.coeff (bivarIdx k N))
      (MvPowerSeries.pderiv_pow (i := (1 : Fin 2)) G (N + 1 + 1))
    rw [MvPowerSeries.coeff_pderiv] at hp
    have hidx : bivarIdx k N + Finsupp.single 1 1 = bivarIdx k (N + 1) :=
      Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
    have hcast : ((N + 1 + 1 : ℕ) : MvPowerSeries (Fin 2) F) * G ^ (N + 1 + 1 - 1) *
        MvPowerSeries.pderiv 1 G =
        MvPowerSeries.C ((N : F) + 1 + 1) * (MvPowerSeries.pderiv 1 G * G ^ (N + 1)) := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [show ((N : ℕ) : MvPowerSeries (Fin 2) F) + 1 + 1 = MvPowerSeries.C ((N : F) + 1 + 1) by
        simp]
      ring
    rw [hidx, bivarIdx_apply_one, hcast, MvPowerSeries.coeff_C_mul] at hp
    have hN1 : ((N : F) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hN2 : ((N : F) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
    have hd : MvPowerSeries.coeff (bivarIdx k N) (MvPowerSeries.pderiv 1 G * G ^ (N + 1)) =
        ((N : F) + 1) * ((N : F) + 1 + 1)⁻¹ *
          MvPowerSeries.coeff (bivarIdx k (N + 1)) (G ^ (N + 1 + 1)) := by
      field_simp
      linear_combination -hp
    rw [hd]
    push_cast
    field_simp
    ring

/-- Formal-sum expansion step for an already-supplied characteristic-zero implicit fixed point
(classical background: [Stanley1999; Gessel2016]; root existence is proved separately via Hensel
lifting): over a field `F` of characteristic zero, if `φ(0) = 0`, `G(x, φ(x)) = φ(x)`, and
`(∂_y G)(0, 0) = 0`, then `φ(x) = ∑_{m ≥ 1} (1 / m) [y ^ (m - 1)] (G(x, y) ^ m)`. -/
theorem hasFormalSum_fixedPoint_charZero {F : Type*} [Field F] [CharZero F]
    {G : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hfix : G.subst ![PowerSeries.X, φ] = φ)
    (hG_pderiv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 G) = 0) :
    HasFormalSum
      (fun m : ℕ ↦ if m = 0 then 0 else ((m : F)⁻¹) • bivarCoeffY (m - 1) (G ^ m)) φ := by
  set P : MvPowerSeries (Fin 2) F := MvPowerSeries.X 1 - G
  have hsub_ev : MvPowerSeries.HasSubst ![(PowerSeries.X : F⟦X⟧), φ] :=
    hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
      (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)
  have hroot : P.subst ![PowerSeries.X, φ] = 0 := by
    rw [← MvPowerSeries.substAlgHom_apply hsub_ev, map_sub, MvPowerSeries.substAlgHom_apply hsub_ev,
      MvPowerSeries.subst_X hsub_ev (1 : Fin 2), MvPowerSeries.substAlgHom_apply hsub_ev, hfix]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_self]
  have hpderivP : MvPowerSeries.pderiv 1 P = 1 - MvPowerSeries.pderiv 1 G := by simp [P, map_sub]
  have hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = 1 := by
    rw [hpderivP, map_sub, map_one, hG_pderiv, sub_zero]
  have hG0 : MvPowerSeries.constantCoeff G = 0 := by
    have h0 := MvPowerSeries.constantCoeff_subst_eq_zero hsub_ev
      (Fin.forall_fin_two.mpr ⟨PowerSeries.constantCoeff_X, hφ0⟩)
      (f := G - MvPowerSeries.C (MvPowerSeries.constantCoeff G)) (by simp)
    have hCsub :
        (MvPowerSeries.substAlgHom hsub_ev) (MvPowerSeries.C (MvPowerSeries.constantCoeff G)) =
          PowerSeries.C (MvPowerSeries.constantCoeff G) :=
      AlgHom.commutes (MvPowerSeries.substAlgHom hsub_ev) _
    rw [← MvPowerSeries.substAlgHom_apply hsub_ev, map_sub,
      MvPowerSeries.substAlgHom_apply hsub_ev, hCsub, hfix, map_sub,
      show MvPowerSeries.constantCoeff φ = 0 from hφ0,
      show MvPowerSeries.constantCoeff (PowerSeries.C (MvPowerSeries.constantCoeff G)) =
        MvPowerSeries.constantCoeff G from PowerSeries.constantCoeff_C _,
      zero_sub, neg_eq_zero] at h0
    exact h0
  have hG_ord : ((2 : ℕ) : ℕ∞) ≤ G.weightedOrder ![2, 1] := by
    refine MvPowerSeries.nat_le_weightedOrder ![2, 1] fun d hd ↦ ?_
    rw [eq_bivarIdx d, weight_bivarIdx] at hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at hd
    rcases eq_or_ne (d 1) 0 with hd1 | hd1
    · have hd0 : d = 0 := Finsupp.ext (Fin.forall_fin_two.mpr
        ⟨by change d 0 = 0; lia, hd1⟩)
      rw [hd0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
    · have hdeq : d = Finsupp.single 1 1 := Finsupp.ext (Fin.forall_fin_two.mpr
        ⟨(by omega : d 0 = 0).trans (by simp), (by omega : d 1 = 1).trans (by simp)⟩)
      rw [hdeq]
      simpa [MvPowerSeries.coeff_pderiv] using
        (MvPowerSeries.coeff_zero_eq_constantCoeff_apply (MvPowerSeries.pderiv 1 G)).trans hG_pderiv
  have hvanG (k m : ℕ) (hm : 2 * k < m) :
      MvPowerSeries.coeff (bivarIdx k (m - 1)) (G ^ m) = 0 :=
    MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder ![2, 1]
      ((Nat.cast_lt.mpr (by
        rw [weight_bivarIdx]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
        omega : Finsupp.weight ![2, 1] (bivarIdx k (m - 1)) < m * 2)).trans_le (by
        simpa [nsmul_eq_mul] using
          (nsmul_le_nsmul_right hG_ord m).trans (MvPowerSeries.le_weightedOrder_pow ![2, 1] m)))
  refine hasFormalSum_of_support_subset_finset (fun k ↦ Icc 1 (2 * k))
    (fun k m hm ↦ ?_) (fun k ↦ ?_)
  · rw [mem_Icc, not_and_or] at hm
    rcases hm with hm0 | hmgt
    · simp [show m = 0 by omega]
    · simp only [ite_eq_right (by omega : m ≠ 0), PowerSeries.coeff_smul, coeff_bivarCoeffY,
        hvanG k m (by omega), smul_zero]
  · have htr := congrArg (fun p : F[X] ↦ p.coeff k)
      (trunc_implicit_root_eq_sum hφ0 hroot hα_eq one_ne_zero (d := k) (N := 2 * k) le_rfl)
    rw [PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self k),
      PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self k), map_sum] at htr
    have hYG : MvPowerSeries.C (1 : F) * MvPowerSeries.X 1 - P = G := by simp [P]
    simp only [one_pow, inv_one, one_smul, hpderivP, hYG] at htr
    have hvan2 : MvPowerSeries.coeff (bivarIdx k (2 * k)) (G ^ (2 * k + 1)) = 0 :=
      hvanG k (2 * k + 1) (by omega)
    rw [sum_bivarCoeffY_one_sub_pderiv_mul_pow G k (2 * k), hvan2, mul_zero, sub_zero] at htr
    rw [htr]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp [Nat.ne_of_gt (mem_Icc.mp hm).1, coeff_bivarCoeffY]

/-- Formal-sum expansion step for an already-supplied characteristic-zero implicit power-series root
(classical background: [Stanley1999; Gessel2016]; root existence is proved separately via Hensel
lifting): over a field `F` of characteristic zero, if `φ(0) = 0`, `P(t, φ(t)) = 0`, and
`(∂_y P)(0, 0) = α ≠ 0`, then `φ(t) = ∑_{m ≥ 1} (m * α ^ m)⁻¹ [y ^ (m - 1)] ((α y - P) ^ m)`. -/
theorem hasFormalSum_implicit_root_charZero {F : Type*} [Field F] [CharZero F]
    {P : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {α : F}
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hroot : P.subst ![PowerSeries.X, φ] = 0)
    (hα_eq : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 P) = α)
    (hα : α ≠ 0) :
    HasFormalSum
      (fun m : ℕ ↦ if m = 0 then 0 else
        ((m : F) * α ^ m)⁻¹ • bivarCoeffY (m - 1)
          ((MvPowerSeries.C α * MvPowerSeries.X 1 - P) ^ m)) φ := by
  let G : MvPowerSeries (Fin 2) F :=
    MvPowerSeries.C α⁻¹ * (MvPowerSeries.C α * MvPowerSeries.X 1 - P)
  have hsub_ev : MvPowerSeries.HasSubst ![(PowerSeries.X : F⟦X⟧), φ] :=
    hasSubst_finTwo _root_.PowerSeries.HasSubst.X'
      (_root_.PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)
  have hG_eq : G = MvPowerSeries.X 1 - MvPowerSeries.C α⁻¹ * P := by
    simp only [G, mul_sub, ← mul_assoc, ← map_mul MvPowerSeries.C, inv_mul_cancel₀ hα, map_one,
      one_mul]
  have hfix : G.subst ![PowerSeries.X, φ] = φ := by
    rw [← MvPowerSeries.substAlgHom_apply hsub_ev, hG_eq, map_sub, map_mul,
      MvPowerSeries.substAlgHom_apply hsub_ev, MvPowerSeries.subst_X hsub_ev (1 : Fin 2),
      MvPowerSeries.substAlgHom_apply hsub_ev P, hroot, mul_zero, sub_zero]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hG_pderiv : MvPowerSeries.constantCoeff (MvPowerSeries.pderiv 1 G) = 0 := by
    rw [hG_eq, map_sub, MvPowerSeries.pderiv_X_self, ← MvPowerSeries.smul_eq_C_mul,
      Derivation.map_smul, map_sub, map_one, MvPowerSeries.constantCoeff_smul, hα_eq,
      smul_eq_mul, inv_mul_cancel₀ hα, sub_self]
  have hmain := hasFormalSum_fixedPoint_charZero hφ0 hfix hG_pderiv
  convert hmain using 2 with m
  split_ifs with hm0
  · rfl
  · dsimp only [G]
    rw [← MvPowerSeries.smul_eq_C_mul _ α⁻¹, _root_.smul_pow, bivarCoeffY_smul, smul_smul, inv_pow,
      mul_inv_rev, mul_comm]

private theorem coeff_implicit_root_charP_eq_sum {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {ℓ e : ℕ} {α : F}
    (hpe : Nat.Coprime p e)
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) * Q) :
    let term : ℕ → F⟦X⟧ := fun m ↦
      ((e : F)⁻¹ * (α ^ (m + 1))⁻¹) •
        bivarCoeffYInt ((p ^ ℓ : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2))
          (bivarHasseDerivY (p ^ ℓ) P *
            (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (p ^ ℓ * e) - P) ^ m)
    (∀ k m, 2 * e * (k + p ^ ℓ) < m → PowerSeries.coeff k (term m) = 0) ∧
    ∀ k N, 2 * e * (k + p ^ ℓ) ≤ N →
      PowerSeries.coeff k (φ ^ (p ^ ℓ)) = ∑ m ∈ range (N + 1), PowerSeries.coeff k (term m) := by
  intro term
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp.ne'
  have : ExpChar F p := ExpChar.prime hp_prime
  have : ExpChar (MvPowerSeries (Fin 2) F) p :=
    expChar_of_injective_ringHom MvPowerSeries.C_injective p
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero fun he0 ↦ by
    rw [he0, Nat.coprime_zero_right] at hpe
    exact hp_prime.ne_one hpe
  have he : (e : F) ≠ 0 :=
    mt (CharP.cast_eq_zero_iff F p e).mp (hp_prime.coprime_iff_not_dvd.mp hpe)
  have hpℓ_pos : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp
  obtain ⟨ψ, hψ⟩ := PowerSeries.X_dvd_iff.mpr hφ0
  have hP_frob : P =
      (MvPowerSeries.X 1 ^ (p ^ ℓ) - (φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2)) ^ e * Q := by
    rw [hfac, pow_mul, sub_pow_expChar_pow, map_pow]
  have hB : ∀ a b, a < p ^ ℓ →
      MvPowerSeries.coeff (bivarIdx a b) ((φ ^ (p ^ ℓ)).toMvPowerSeries (0 : Fin 2)) = 0 := by
    intro a b ha
    rw [coeff_toMvPowerSeries_zero]
    split_ifs with hb
    · rw [hψ, mul_pow]
      exact (PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)) a ha
    · rfl
  have hDP : bivarHasseDerivY (p ^ ℓ) P =
      MvPowerSeries.C (e : F) *
          (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * (e - 1)) * Q +
        (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) *
          bivarHasseDerivY (p ^ ℓ) Q :=
    hfac ▸ bivarHasseDerivY_pow_charP_mul p φ Q ℓ e
  obtain ⟨V, U_P, V_P, S, hUP, hUP0, hUV_P, hS_eq, hVdiag, hdiag⟩ :=
    exists_bivarBlowup_quotient_of_leibniz hpℓ_pos he1 he hφ0 hQ0 hα hfac hDP
  have hS_diag : bivarDiag S = φ ^ (p ^ ℓ) := by
    rw [hdiag, bivarDiag_pow_char_pow p (MvPowerSeries.X 1 * V) ℓ, hVdiag]
  have hbound (k : ℕ) :
      (e + 1 : ℤ) * k + (p ^ ℓ : ℤ) * ((e : ℤ) - 2) ≤ (2 * e * (k + p ^ ℓ) : ℕ) := by
    push_cast
    have hez : (1 : ℤ) ≤ e := by exact_mod_cast he1
    have hqz : (1 : ℤ) ≤ p ^ ℓ := by exact_mod_cast hpℓ_pos
    nlinarith
  refine ⟨fun k m hm ↦ ?_, fun k N hN ↦ ?_⟩
  · rw [PowerSeries.coeff_smul, ← Nat.cast_pow,
      coeff_bivarCoeffYInt_mul_pow_eq_zero hpℓ_pos hQ0 hB hP_frob k m
        ((hbound k).trans_lt (by exact_mod_cast hm)),
      smul_zero]
  · rw [← hS_diag]
    simpa only [Nat.cast_pow] using
      coeff_bivarDiag_quotient_eq_sum (D := bivarHasseDerivY (p ^ ℓ) P) (q := p ^ ℓ) (e := e)
        (c := (e : F)) hpℓ_pos he hα hQ0 hB hP_frob k N
        ((hbound k).trans (by exact_mod_cast hN)) hUP hUP0 hUV_P hS_eq

/-- Positive-characteristic Hasse-derivative implicit root series (original derivation from
`FurstenbergDiagonal.lean`): over a field `F` of characteristic `p > 0`, if
`P(t, y) = (y - φ(t)) ^ (p ^ ℓ * e) * Q(t, y)` with `Nat.Coprime p e`, `φ(0) = 0`, and
`Q(0, 0) = α ≠ 0`, then
`φ(t) ^ (p ^ ℓ) = ∑_{m ≥ 0} [y ^ (p ^ ℓ * (e * (m + 1) - 2))]
  ((e * α ^ (m + 1))⁻¹ * D_y^{(p ^ ℓ)}(P) * (α y ^ (p ^ ℓ * e) - P) ^ m)`. -/
theorem hasFormalSum_implicit_root_charP {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {ℓ e : ℕ} {α : F}
    (hpe : Nat.Coprime p e)
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) * Q) :
    HasFormalSum
      (fun m : ℕ ↦
        ((e : F)⁻¹ * (α ^ (m + 1))⁻¹) •
          bivarCoeffYInt ((p ^ ℓ : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2))
            (bivarHasseDerivY (p ^ ℓ) P *
              (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (p ^ ℓ * e) - P) ^ m))
      (φ ^ (p ^ ℓ)) := by
  obtain ⟨hvan, hsum⟩ := coeff_implicit_root_charP_eq_sum hp hpe hφ0 hQ0 hα hfac
  exact hasFormalSum_of_support_subset_finset (fun k ↦ range (2 * e * (k + p ^ ℓ) + 1))
    (fun k m hm ↦ hvan k m (by
      rw [mem_range] at hm
      omega))
    (fun k ↦ (hsum k (2 * e * (k + p ^ ℓ)) le_rfl).symm)

/-- Positive-characteristic `2 * e * (d + p ^ ℓ)` truncation formula (original derivation from
`FurstenbergDiagonal.lean`): under the same hypotheses as `hasFormalSum_implicit_root_charP`,
truncating the sum at any `N ≥ 2 * e * (d + p ^ ℓ)` recovers
`PowerSeries.trunc (d + 1) (φ ^ (p ^ ℓ))`. -/
theorem trunc_implicit_root_charP_eq_sum {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : 0 < p) {P Q : MvPowerSeries (Fin 2) F} {φ : F⟦X⟧} {ℓ e : ℕ} {α : F}
    (hpe : Nat.Coprime p e)
    (hφ0 : PowerSeries.constantCoeff φ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q = α) (hα : α ≠ 0)
    (hfac : P = (MvPowerSeries.X 1 - φ.toMvPowerSeries (0 : Fin 2)) ^ (p ^ ℓ * e) * Q)
    {d N : ℕ} (hN : 2 * e * (d + p ^ ℓ) ≤ N) :
    PowerSeries.trunc (d + 1) (φ ^ (p ^ ℓ)) =
      PowerSeries.trunc (d + 1) (∑ m ∈ range (N + 1),
        ((e : F)⁻¹ * (α ^ (m + 1))⁻¹) •
          bivarCoeffYInt ((p ^ ℓ : ℤ) * ((e : ℤ) * ((m : ℤ) + 1) - 2))
            (bivarHasseDerivY (p ^ ℓ) P *
              (MvPowerSeries.C α * MvPowerSeries.X 1 ^ (p ^ ℓ * e) - P) ^ m)) := by
  obtain ⟨_, hsum⟩ := coeff_implicit_root_charP_eq_sum hp hpe hφ0 hQ0 hα hfac
  ext k
  simp only [PowerSeries.coeff_trunc]
  split_ifs with hk
  · have hle : 2 * e * (k + p ^ ℓ) ≤ N :=
      (Nat.mul_le_mul_left (2 * e) (Nat.add_le_add_right (by omega) _)).trans hN
    rw [hsum k N hle, map_sum]
  · rfl

end ImplicitSeries

/-! ### Checked non-vacuity and sharpness witnesses -/

/-- Negative sharpness witness for `HasFormalSum` and `SummableCoeff`: a constant nonzero family
is never formally summable. -/
private example {R : Type*} [Semiring R] [Nontrivial R] (g : R⟦X⟧) :
    ¬ HasFormalSum (fun _ : ℕ ↦ (1 : R⟦X⟧)) g := by
  intro h
  have hfin := (summableCoeff_iff _).mp h.summableCoeff 0
  have huniv : {i : ℕ | PowerSeries.coeff 0 ((fun _ : ℕ ↦ (1 : R⟦X⟧)) i) ≠ 0} = Set.univ := by
    ext i
    simp
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Weierstrass linear division on `P(t, y) = (y - t) * (1 + y)` over `ℚ` recovers a cofactor `Q`
with `Q(0, 0) = 1`. -/
private example :
    let P : MvPowerSeries (Fin 2) ℚ :=
      (MvPowerSeries.X 1 - MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1)
    ∃ Q : MvPowerSeries (Fin 2) ℚ,
      P = (MvPowerSeries.X 1 - (PowerSeries.X : ℚ⟦X⟧).toMvPowerSeries (0 : Fin 2)) * Q ∧
      MvPowerSeries.constantCoeff Q = 1 := by
  intro P
  let v : Fin 2 → ℚ⟦X⟧ := ![PowerSeries.X, PowerSeries.X]
  have hsub : MvPowerSeries.HasSubst v :=
    hasSubst_finTwo PowerSeries.HasSubst.X' PowerSeries.HasSubst.X'
  have hroot : P.subst v = (0 : ℚ⟦X⟧) := by
    rw [← MvPowerSeries.substAlgHom_apply hsub]
    dsimp only [P]
    rw [map_mul, map_sub, map_add, map_one, MvPowerSeries.substAlgHom_apply hsub,
      MvPowerSeries.substAlgHom_apply hsub, MvPowerSeries.subst_X hsub (0 : Fin 2),
      MvPowerSeries.subst_X hsub (1 : Fin 2)]
    simp [v]
  obtain ⟨Q, hQfac, hQ0⟩ :=
    exists_eq_X_one_sub_mul_of_subst_eq_zero PowerSeries.constantCoeff_X hroot
  exact ⟨Q, hQfac, by simpa [P, Derivation.leibniz] using hQ0⟩

/-- Fixed-point Lagrange-inversion series on `G(t, y) = t * (1 + y)` over `ℚ`, whose fixed point is
the non-polynomial geometric series `φ(t) = ∑_{n ≥ 1} t^n`. -/
private example :
    let G : MvPowerSeries (Fin 2) ℚ := MvPowerSeries.X 0 * (1 + MvPowerSeries.X 1)
    let φ : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ if n = 0 then 0 else 1
    HasFormalSum (fun m : ℕ ↦ if m = 0 then 0 else ((m : ℚ)⁻¹) • bivarCoeffY (m - 1) (G ^ m))
      φ := by
  intro G φ
  have hφ0 : PowerSeries.constantCoeff φ = 0 := by simp [φ]
  let v : Fin 2 → ℚ⟦X⟧ := ![PowerSeries.X, φ]
  have hsub : MvPowerSeries.HasSubst v :=
    hasSubst_finTwo PowerSeries.HasSubst.X' (PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)
  have hfix : G.subst v = φ := by
    rw [← MvPowerSeries.substAlgHom_apply hsub]
    dsimp only [G]
    rw [map_mul, map_add, map_one, MvPowerSeries.substAlgHom_apply hsub,
      MvPowerSeries.substAlgHom_apply hsub, MvPowerSeries.subst_X hsub (0 : Fin 2),
      MvPowerSeries.subst_X hsub (1 : Fin 2)]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext n
    cases n with
    | zero => simp [φ]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_one]
      cases n <;> simp [φ]
  exact hasFormalSum_fixedPoint_charZero (F := ℚ) hφ0 hfix (by simp [G, Derivation.leibniz])

section

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Concrete non-degenerate positive-characteristic witness for `trunc_implicit_root_charP_eq_sum`
over `ZMod 2` on `P(t, y) = (y - t) ^ 6 * (1 + y)` (`p = 2`, `ℓ = 1`, `e = 3`, `d = 2`):
retains the nonzero degree-2 term `Polynomial.X ^ 2` of `φ ^ 2` and exercises `e ≥ 2` (so the
`m = 0` summand has nonnegative `y`-index `2`). -/
private example :
    let P : MvPowerSeries (Fin 2) (ZMod 2) :=
      (MvPowerSeries.X 1 - MvPowerSeries.X 0) ^ (2 ^ 1 * 3) * (1 + MvPowerSeries.X 1)
    PowerSeries.trunc 3 ((PowerSeries.X : (ZMod 2)⟦X⟧) ^ (2 ^ 1)) = Polynomial.X ^ 2 ∧
      (Polynomial.X ^ 2 : (ZMod 2)[X]) ≠ 0 ∧
      PowerSeries.trunc 3 ((PowerSeries.X : (ZMod 2)⟦X⟧) ^ (2 ^ 1)) =
        PowerSeries.trunc 3 (∑ m ∈ range (2 * 3 * (2 + 2 ^ 1) + 1),
          (((3 : ℕ) : ZMod 2)⁻¹ * ((1 : ZMod 2) ^ (m + 1))⁻¹) •
            bivarCoeffYInt ((2 ^ 1 : ℤ) * ((3 : ℤ) * ((m : ℤ) + 1) - 2))
              (bivarHasseDerivY (2 ^ 1) P *
                (MvPowerSeries.C (1 : ZMod 2) * MvPowerSeries.X 1 ^ (2 ^ 1 * 3) - P) ^ m)) := by
  intro P
  have hfac : P = (MvPowerSeries.X 1 -
      (PowerSeries.X : (ZMod 2)⟦X⟧).toMvPowerSeries (0 : Fin 2)) ^ (2 ^ 1 * 3) *
      (1 + MvPowerSeries.X 1) := by
    simp [P, PowerSeries.toMvPowerSeries_X]
  refine ⟨?_, ?_, trunc_implicit_root_charP_eq_sum (p := 2) (ℓ := 1) (e := 3)
      (Q := 1 + MvPowerSeries.X 1) (by decide) (by decide) PowerSeries.constantCoeff_X (by simp)
      one_ne_zero hfac (d := 2) (N := 2 * 3 * (2 + 2 ^ 1)) le_rfl⟩
  · ext k
    simp only [PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow, Polynomial.coeff_X_pow]
    split_ifs <;> first | rfl | omega
  · intro h0
    have h1 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) h0
    simp at h1

end

end Cslib.RingTheory.PowerSeries
