/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Fooling
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Probability.Fooling.OneSided
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sandwiching polynomials, Farkas LP duality, and `k`-wise independence

A real function `F` on the cube `ι → Bool` is *upper-sandwiched* (`IsUpperSandwiched k ε F`) if a
polynomial `U ∈ lowDegree ℝ ι k` dominates `F` pointwise with uniform expected gap at most `ε`,
*lower-sandwiched* (`IsLowerSandwiched k ε F`) by symmetry from below, *sandwiched*
(`IsSandwiched k ε F`) if both one-sided bounds hold at `ε`, and *gap-sandwiched*
(`IsGapSandwiched k ε F`) if a single low-degree pair `(L, U)` brackets `F` with
`𝔼 x, (U x - L x) ≤ ε`.

By Farkas' lemma (`Matrix.exists_mulVec_le_iff`, [Schrijver1986]), upper sandwiching is equivalent
to one-sided fooling by all `k`-wise independent distributions
(`isUpperSandwiched_iff_forall_expect_sub_le`, following L. M. J. Bazzi, *Polylogarithmic
Independence Can Fool DNF Formulas*, SIAM J. Comput. 38(6), 2220–2272, 2009), two-sided sandwiching
is equivalent to `ε`-fooling by all `k`-wise independent distributions
(`isSandwiched_iff_forall_fools`), and gap sandwiching is equivalent to bounding the expectation
oscillation across any two `k`-wise independent distributions
(`isGapSandwiched_iff_forall_oscillation`).

While `k`-wise `ε`-fooling implies `(2 * ε)`-gap sandwiching
(`isGapSandwiched_two_mul_of_forall_fools`), the factor of `2` is sharp even on Boolean functions:
`gatedParity n m k` is `2 ^ (-(m + 1))`-fooled by every `k`-wise independent distribution, yet its
minimum degree-`k` gap-sandwiching error is `2 ^ (-m)` (`gatedParity_sharp_factor_two_dichotomy`).

This module also provides closure and composition lemmas used downstream by Bazzi–Razborov DNF
sandwiches and Håstad multi-switching fooling: Boolean negation (`IsGapSandwiched.not_bool`),
range-free disjoint `AND` (`isGapSandwiched_and_two_disjoint`), Bonferroni `OR`
(`isGapSandwiched_or_bonferroni`), Braverman's squaring trick from zero-energy approximations
(`isGapSandwiched_of_zeroEnergy`, [Braverman2010]), and a `k`-wise independent
`BitString (max 1 (Nat.clog 2 n) * k)` sample-space empirical-mean approximation bound for
arbitrary `(k, ε)`-sandwiched functions `G : BitString n → ℝ` via polynomial hashing over
`Cslib.BinaryField` (`IsSandwiched.exists_bitString_kWiseIndependent_approx`, [Vadhan2012];
distributional only, with no circuit model, machine (`WordRAM`/`MultiTapeTM`), or runtime
certificate).

## Main definitions

* `Cslib.BitString.IsUpperSandwiched`, `Cslib.BitString.IsLowerSandwiched`: one-sided degree-`k`
  sandwiching polynomials.
* `Cslib.BitString.IsSandwiched`, `Cslib.BitString.IsGapSandwiched`: two-sided and coupled-gap
  degree-`k` sandwiching polynomials.
* `Cslib.BitString.gatedParity`: conjunction of `m` prefix bits with an odd parity on `k + 1`
  disjoint coordinates, witnessing the sharp factor-`2` gap between fooling and gap sandwiching.

## Main results

* `Cslib.BitString.isUpperSandwiched_iff_forall_expect_sub_le`,
  `Cslib.BitString.isSandwiched_iff_forall_fools`,
  `Cslib.BitString.isGapSandwiched_iff_forall_oscillation`: Farkas LP dualities for one-sided,
  two-sided, and oscillation sandwiching.
* `Cslib.BitString.isGapSandwiched_two_mul_of_forall_fools`,
  `Cslib.BitString.gatedParity_sharp_factor_two_dichotomy`: `2 * ε` transfer from fooling to gap
  sandwiching and its sharpness on Boolean functions.
* `Cslib.BitString.IsGapSandwiched.not_bool`,
  `Cslib.BitString.isGapSandwiched_and_two_disjoint`,
  `Cslib.BitString.isGapSandwiched_or_bonferroni`,
  `Cslib.BitString.isGapSandwiched_of_zeroEnergy`: Boolean combinators and zero-energy lifting for
  gap sandwiching.
* `Cslib.BitString.IsSandwiched.exists_bitString_kWiseIndependent_approx`: `k`-wise independent
  `BitString (max 1 (Nat.clog 2 n) * k)` sample-space empirical-mean approximation for
  `(k, ε)`-sandwiched functions `G : BitString n → ℝ` (distributional; no circuit or machine
  runtime certificate).

## References

* L. M. J. Bazzi, *Polylogarithmic Independence Can Fool DNF Formulas*, SIAM J. Comput. 38(6),
  2220–2272, 2009.
* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986]
* [S. P. Vadhan, *Pseudorandomness*][Vadhan2012]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {ε : ℝ} {F : (ι → Bool) → ℝ}

/-- A real function `F` on `ι → Bool` is *upper-sandwiched* at degree `k` and error `ε` if some
polynomial `U ∈ lowDegree ℝ ι k` dominates `F` pointwise and `𝔼 x, (U x - F x) ≤ ε`. -/
@[expose] def IsUpperSandwiched (k : ℕ) (ε : ℝ) (F : (ι → Bool) → ℝ) : Prop :=
  ∃ U ∈ lowDegree ℝ ι k, (∀ x, F x ≤ U x) ∧ 𝔼 x, (U x - F x) ≤ ε

/-- A real function `F` on `ι → Bool` is *lower-sandwiched* at degree `k` and error `ε` if some
polynomial `L ∈ lowDegree ℝ ι k` satisfies `L ≤ F` pointwise and `𝔼 x, (F x - L x) ≤ ε`. -/
@[expose] def IsLowerSandwiched (k : ℕ) (ε : ℝ) (F : (ι → Bool) → ℝ) : Prop :=
  ∃ L ∈ lowDegree ℝ ι k, (∀ x, L x ≤ F x) ∧ 𝔼 x, (F x - L x) ≤ ε

/-- A real function `F` is *sandwiched* at degree `k` and error `ε` if it is both lower- and
upper-sandwiched at degree `k` and error `ε`. -/
@[expose] def IsSandwiched (k : ℕ) (ε : ℝ) (F : (ι → Bool) → ℝ) : Prop :=
  IsLowerSandwiched k ε F ∧ IsUpperSandwiched k ε F

/-- A real function `F` is *gap-sandwiched* at degree `k` and error `ε` if some pair
`L, U ∈ lowDegree ℝ ι k` brackets `F` pointwise with total expected gap `𝔼 x, (U x - L x) ≤ ε`. -/
@[expose] def IsGapSandwiched (k : ℕ) (ε : ℝ) (F : (ι → Bool) → ℝ) : Prop :=
  ∃ L ∈ lowDegree ℝ ι k, ∃ U ∈ lowDegree ℝ ι k,
    (∀ x, L x ≤ F x ∧ F x ≤ U x) ∧ 𝔼 x, (U x - L x) ≤ ε

/-! ### Farkas LP sandwich dualities -/

/-- Reconstruct a degree-`k` upper sandwiching polynomial from Farkas Fourier coefficients. -/
private theorem isUpperSandwiched_of_fourier_coeffs
    (c : {S : Finset ι // #S ≤ k} → ℝ)
    (hdom : ∀ x, F x ≤ ∑ S : {S : Finset ι // #S ≤ k}, c S * chi ℝ S.val x)
    (hconst : c ⟨∅, Nat.zero_le k⟩ ≤ (𝔼 x, F x) + ε) :
    IsUpperSandwiched k ε F := by
  let κ := {S : Finset ι // #S ≤ k}
  let s₀ : κ := ⟨∅, Nat.zero_le k⟩
  let U : (ι → Bool) → ℝ := fun x => ∑ S : κ, c S * chi ℝ S.val x
  have hU_mem : U ∈ lowDegree ℝ ι k := by
    have hU_eq : U = ∑ S : κ, c S • chi ℝ S.val := funext fun x => by
      simp only [U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hU_eq]
    exact Submodule.sum_mem _ fun S _ =>
      Submodule.smul_mem _ (c S) (lowDegree_mono S.property (chi_mem_lowDegree S.val))
  have hexp_U : 𝔼 x, U x = c s₀ := by
    simp only [U]
    rw [expect_sum_comm]
    simp only [← mul_expect, expect_chi]
    rw [sum_eq_single s₀]
    · simp only [s₀, ↓reduceIte, mul_one]
    · intro S _ hS
      simp only [show S.val ≠ ∅ from fun h0 => hS (Subtype.ext h0), ↓reduceIte, mul_zero]
    · exact fun h0 => absurd (mem_univ s₀) h0
  refine ⟨U, hU_mem, hdom, ?_⟩
  rw [expect_sub_distrib, hexp_U]
  linarith

/-- **Farkas LP one-sided sandwich duality** (after L. M. J. Bazzi, *Polylogarithmic Independence
Can Fool DNF Formulas*, SIAM J. Comput. 38(6), 2220–2272, 2009; proved directly via
`Cslib.ForMathlib.Matrix.exists_le_mulVec_and_dotProduct_le_iff_prob` [Schrijver1986]): `F` has a
degree-`k` upper
sandwiching polynomial with expected gap at most `ε` iff every `k`-wise independent distribution `X`
gives `F` expectation at most `(𝔼 x, F x) + ε`. -/
theorem isUpperSandwiched_iff_forall_expect_sub_le : IsUpperSandwiched k ε F ↔
    ∀ X : PMF (ι → Bool), IsKWiseIndependent k X → (∑ x, (X x).toReal * F x) - 𝔼 x, F x ≤ ε := by
  constructor
  · rintro ⟨U, hU, hFU, hexp⟩ X hX
    have hXU : ∑ x, (X x).toReal * F x ≤ 0 + 1 * ∑ x, (X x).toReal * U x :=
      Cslib.Probability.PMF.sum_le_affine X fun x => by simpa only [zero_add, one_mul] using hFU x
    rw [hX.sum_mul_eq_expect_of_mem_lowDegree hU] at hXU
    rw [expect_sub_distrib] at hexp
    linarith
  · intro h
    let κ := {S : Finset ι // #S ≤ k}
    let s₀ : κ := ⟨∅, Nat.zero_le k⟩
    let M : Matrix (ι → Bool) κ ℝ := fun x S => chi ℝ S.val x
    let d : κ → ℝ := Pi.single s₀ 1
    have hM₁ : M *ᵥ d = 1 := funext fun x => by
      simp [M, d, Matrix.mulVec, dotProduct_single, s₀]
    have hd₁ : d ⬝ᵥ d = 1 := by simp [d]
    obtain ⟨c, hdom, hconst⟩ :=
      (Cslib.ForMathlib.Matrix.exists_le_mulVec_and_dotProduct_le_iff_prob M F d
        ((𝔼 x, F x) + ε) hM₁ hd₁).2
        fun p hp hp1 hpM => by
          have hp_sum : ∑ x, ENNReal.ofReal (p x) = 1 := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hp x, hp1, ENNReal.ofReal_one]
          let X : PMF (ι → Bool) := PMF.ofFintype (fun x => ENNReal.ofReal (p x)) hp_sum
          have hX_toReal (x : ι → Bool) : (X x).toReal = p x := by
            simp only [X, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp x)]
          have hX_kwise : IsKWiseIndependent k X := fun S hSne hSk => by
            have hs_ne : (⟨S, hSk⟩ : κ) ≠ s₀ := fun heq => hSne.ne_empty (congrArg Subtype.val heq)
            have hcol := congrFun hpM ⟨S, hSk⟩
            simp only [Matrix.vecMul, dotProduct, M, d, Pi.single_apply, ite_eq_right hs_ne] at hcol
            simp only [bias, hX_toReal, hcol, abs_zero, le_rfl]
          have hXF := h X hX_kwise
          simp only [hX_toReal] at hXF
          change ∑ x, p x * F x ≤ (𝔼 x, F x) + ε
          linarith
    refine isUpperSandwiched_of_fourier_coeffs c (fun x => ?_) ?_
    · simpa only [Matrix.mulVec, dotProduct, M, mul_comm] using hdom x
    · simpa only [d, single_dotProduct, one_mul] using hconst

/-- Lower sandwiching `F` is upper sandwiching `-F`. -/
private theorem isLowerSandwiched_iff_isUpperSandwiched_neg :
    IsLowerSandwiched k ε F ↔ IsUpperSandwiched k ε (-F) := by
  refine ⟨fun ⟨L, hL, hLF, hexp⟩ => ⟨-L, Submodule.neg_mem _ hL, fun x => neg_le_neg (hLF x), ?_⟩,
    fun ⟨U, hU, hFU, hexp⟩ => ⟨-U, Submodule.neg_mem _ hU, fun x => neg_le.mp (hFU x), ?_⟩⟩
  · simpa only [Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub] using hexp
  · simpa only [Pi.neg_apply, sub_neg_eq_add, add_comm] using hexp

/-- Dual characterization of `IsLowerSandwiched` via one-sided `k`-wise expectations. -/
private theorem isLowerSandwiched_iff_forall_expect_sub_le : IsLowerSandwiched k ε F ↔
    ∀ X : PMF (ι → Bool), IsKWiseIndependent k X → (𝔼 x, F x) - ∑ x, (X x).toReal * F x ≤ ε := by
  rw [isLowerSandwiched_iff_isUpperSandwiched_neg, isUpperSandwiched_iff_forall_expect_sub_le]
  refine forall₂_congr fun X _ => ?_
  simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, expect_neg_distrib]
  constructor <;> intro h <;> linarith

/-- Combining lower and upper sandwiches yields a gap sandwich with summed expected gap. -/
private theorem isGapSandwiched_of_lower_upper {εL εU : ℝ}
    (hL : IsLowerSandwiched k εL F) (hU : IsUpperSandwiched k εU F) :
    IsGapSandwiched k (εL + εU) F := by
  obtain ⟨L, hLmem, hLF, hexpL⟩ := hL
  obtain ⟨U, hUmem, hFU, hexpU⟩ := hU
  refine ⟨L, hLmem, U, hUmem, fun x => ⟨hLF x, hFU x⟩, ?_⟩
  have hsplit : (fun x => U x - L x) = fun x => (U x - F x) + (F x - L x) :=
    funext fun x => by ring
  rw [hsplit, expect_add_distrib]
  linarith

/-- **Two-sided Farkas sandwich duality** (after L. M. J. Bazzi, 2009; deduced from
`isUpperSandwiched_iff_forall_expect_sub_le` via [Schrijver1986]): `F` is `(k, ε)`-sandwiched iff
every `k`-wise independent distribution `ε`-fools `F`. -/
theorem isSandwiched_iff_forall_fools :
    IsSandwiched k ε F ↔ ∀ X : PMF (ι → Bool), IsKWiseIndependent k X → Fools X ε F := by
  rw [IsSandwiched, isLowerSandwiched_iff_forall_expect_sub_le,
    isUpperSandwiched_iff_forall_expect_sub_le, ← forall_and]
  refine forall_congr' fun X => ?_
  rw [← imp_and]
  refine imp_congr_right fun _ => ?_
  rw [Fools, abs_sub_le_iff, and_comm]

/-- Bounded expectation oscillation across `k`-wise independent distributions yields a gap sandwich
via the extrema of achievable `k`-wise expectations. -/
private theorem isGapSandwiched_of_forall_oscillation
    (hosc : ∀ X Y : PMF (ι → Bool), IsKWiseIndependent k X → IsKWiseIndependent k Y →
      |(∑ x, (X x).toReal * F x) - ∑ x, (Y x).toReal * F x| ≤ ε) :
    IsGapSandwiched k ε F := by
  let X₀ : PMF (ι → Bool) := Cslib.Probability.PMF.uniformOfFintype (ι → Bool)
  have hX₀ : IsKWiseIndependent k X₀ := isKWiseIndependent_uniformOfFintype k
  have hX₀_val : ∑ x, (X₀ x).toReal * F x = 𝔼 x, F x := sum_uniformOfFintype_mul F
  let V : Set ℝ := {v | ∃ X : PMF (ι → Bool), IsKWiseIndependent k X ∧
    v = ∑ x, (X x).toReal * F x}
  have hVne : V.Nonempty := ⟨𝔼 x, F x, X₀, hX₀, hX₀_val.symm⟩
  have hBddAbove : BddAbove V := ⟨(𝔼 x, F x) + ε, by
    rintro v ⟨X, hX, rfl⟩
    linarith [(abs_sub_le_iff.mp (hosc X X₀ hX hX₀)).left]⟩
  have hBddBelow : BddBelow V := ⟨(𝔼 x, F x) - ε, by
    rintro v ⟨X, hX, rfl⟩
    linarith [(abs_sub_le_iff.mp (hosc X X₀ hX hX₀)).right]⟩
  have hUpper : IsUpperSandwiched k (sSup V - 𝔼 x, F x) F := by
    rw [isUpperSandwiched_iff_forall_expect_sub_le]
    intro X hX
    linarith [le_csSup hBddAbove ⟨X, hX, rfl⟩]
  have hLower : IsLowerSandwiched k ((𝔼 x, F x) - sInf V) F := by
    rw [isLowerSandwiched_iff_forall_expect_sub_le]
    intro Y hY
    linarith [csInf_le hBddBelow ⟨Y, hY, rfl⟩]
  have hsup_sub_inf : sSup V - sInf V ≤ ε := by
    have hle_inf : sSup V - ε ≤ sInf V := le_csInf hVne <| by
      rintro w ⟨Y, hY, rfl⟩
      have hsup_le : sSup V ≤ (∑ x, (Y x).toReal * F x) + ε := csSup_le hVne <| by
        rintro v ⟨X, hX, rfl⟩
        linarith [(abs_sub_le_iff.mp (hosc X Y hX hY)).left]
      linarith
    linarith
  obtain ⟨L, hL, U, hU, hLU, hexp⟩ := isGapSandwiched_of_lower_upper hLower hUpper
  exact ⟨L, hL, U, hU, hLU, by linarith⟩

/-- **Oscillation sandwich duality**: `F` is `(k, ε)`-gap-sandwiched iff the expectations of `F`
under any two `k`-wise independent distributions differ by at most `ε`. -/
theorem isGapSandwiched_iff_forall_oscillation : IsGapSandwiched k ε F ↔
    ∀ X Y : PMF (ι → Bool), IsKWiseIndependent k X → IsKWiseIndependent k Y →
      |(∑ x, (X x).toReal * F x) - ∑ x, (Y x).toReal * F x| ≤ ε := by
  refine ⟨?_, isGapSandwiched_of_forall_oscillation⟩
  rintro ⟨L, hL, U, hU, hLU, hexp⟩ X Y hX hY
  have hdiff (A B : PMF (ι → Bool)) (hA : IsKWiseIndependent k A)
      (hB : IsKWiseIndependent k B) :
      (∑ x, (A x).toReal * F x) - ∑ x, (B x).toReal * F x ≤ ε := by
    have hAU : ∑ x, (A x).toReal * F x ≤ 0 + 1 * ∑ x, (A x).toReal * U x :=
      Cslib.Probability.PMF.sum_le_affine A fun x => by
        simpa only [zero_add, one_mul] using (hLU x).right
    have hBL : ∑ x, (B x).toReal * L x ≤ 0 + 1 * ∑ x, (B x).toReal * F x :=
      Cslib.Probability.PMF.sum_le_affine B fun x => by
        simpa only [zero_add, one_mul] using (hLU x).left
    rw [hA.sum_mul_eq_expect_of_mem_lowDegree hU] at hAU
    rw [hB.sum_mul_eq_expect_of_mem_lowDegree hL] at hBL
    rw [expect_sub_distrib] at hexp
    linarith
  exact abs_sub_le_iff.mpr ⟨hdiff X Y hX hY, hdiff Y X hY hX⟩

/-- If every `k`-wise independent distribution `ε`-fools `F`, then `F` is `(k, 2 * ε)`-gap
sandwiched by combining its lower and upper sandwiching polynomials. -/
theorem isGapSandwiched_two_mul_of_forall_fools
    (h : ∀ X : PMF (ι → Bool), IsKWiseIndependent k X → Fools X ε F) :
    IsGapSandwiched k (2 * ε) F := by
  have hsand := isSandwiched_iff_forall_fools.mpr h
  simpa only [two_mul] using isGapSandwiched_of_lower_upper hsand.left hsand.right

/-! ### Sharp Boolean factor-`2` dichotomy -/

/-- Conjunction of the first `m` coordinates with the odd-parity event on the next `k + 1`
coordinates, separating `k`-wise fooling error `2 ^ (-(m + 1))` from minimum degree-`k`
gap-sandwiching error `2 ^ (-m)`. -/
@[expose] def gatedParity (n m k : ℕ) (x : BitString n) : Bool :=
  decide ((∀ i : Fin n, i.val < m → x i = true) ∧
    (#(univ.filter fun i : Fin n => m ≤ i.val ∧ i.val < m + k + 1 ∧ x i = true)) % 2 = 1)

omit [Fintype ι] [DecidableEq ι] in
/-- Expansion of a `{0, 1}` monomial in the Fourier character basis on `S.powerset`. -/
private theorem monomial_eq_sum_powerset_chi (S : Finset ι) (x : ι → Bool) :
    monomial ℝ S x = (1 / (2 : ℝ) ^ #S) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ #T * chi ℝ T x := by
  classical
  have hsum := sum_powerset_chi_mul_chi (R := ℝ) S x (fun _ => true)
  simp only [chi_const_true, mul_comm _ ((-1 : ℝ) ^ #_)] at hsum
  rw [hsum, monomial_apply]
  have hne : (2 : ℝ) ^ #S ≠ 0 := pow_ne_zero #S two_ne_zero
  split_ifs with hall
  · exact (one_div_mul_cancel hne).symm
  · simp only [mul_zero]

/-- Uniform expectation of a monomial of `S` is `1 / 2 ^ #S`. -/
private theorem expect_monomial_eq (S : Finset ι) :
    𝔼 x : ι → Bool, monomial ℝ S x = 1 / (2 : ℝ) ^ #S := by
  simp only [monomial_eq_sum_powerset_chi, ← mul_expect]
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_chi]
  rw [sum_eq_single ∅]
  · simp only [card_empty, pow_zero, ↓reduceIte, mul_one]
  · intro T _ hT
    simp only [hT, ↓reduceIte, mul_zero]
  · intro h0
    exact absurd (mem_powerset.mpr (empty_subset S)) h0

/-- A monomial on `A` is orthogonal under the uniform cube to any non-empty character disjoint from
`A`. -/
private theorem expect_monomial_mul_chi_eq_zero {A B : Finset ι} (hdisj : Disjoint A B)
    (hBne : B.Nonempty) :
    𝔼 x : ι → Bool, monomial ℝ A x * chi ℝ B x = 0 := by
  have hexp_fn (x : ι → Bool) :
      monomial ℝ A x * chi ℝ B x =
        (1 / (2 : ℝ) ^ #A) * ∑ T ∈ A.powerset, (-1 : ℝ) ^ #T * (chi ℝ T x * chi ℝ B x) := by
    sum_ring [monomial_eq_sum_powerset_chi]
  simp only [hexp_fn, ← mul_expect]
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_chi_mul_chi]
  have hsum0 : ∑ T ∈ A.powerset, (-1 : ℝ) ^ #T * (if T = B then (1 : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun T hT => ?_
    have hTB : T ≠ B := by
      rintro rfl
      obtain ⟨b, hb⟩ := hBne
      exact disjoint_left.mp hdisj (mem_powerset.mp hT hb) hb
    simp only [hTB, ↓reduceIte, mul_zero]
  rw [hsum0, mul_zero]

/-- Prefix coordinate set `{0, ..., m - 1}` inside `Fin n`. -/
private def gpPrefix (n m : ℕ) (hmn : m ≤ n) : Finset (Fin n) :=
  univ.map (Fin.castLEEmb hmn)

/-- Parity-block coordinate set `{m, ..., m + k}` inside `Fin n`. -/
private def gpBlock (n m k : ℕ) (hn : m + k + 1 ≤ n) : Finset (Fin n) :=
  univ.map ⟨fun j : Fin (k + 1) => ⟨m + j.val, by omega⟩, fun a b h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

/-- Membership in `gpPrefix n m` characterizes coordinates `< m`. -/
private theorem mem_gpPrefix {n m : ℕ} (hmn : m ≤ n) (i : Fin n) :
    i ∈ gpPrefix n m hmn ↔ i.val < m := by
  simp only [gpPrefix, mem_map, mem_univ, true_and, Fin.castLEEmb_apply]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hi => ⟨⟨i.val, hi⟩, rfl⟩⟩

/-- Membership in `gpBlock n m k` characterizes coordinates in `[m, m + k + 1)`. -/
private theorem mem_gpBlock {n m : ℕ} (hn : m + k + 1 ≤ n) (i : Fin n) :
    i ∈ gpBlock n m k hn ↔ m ≤ i.val ∧ i.val < m + k + 1 := by
  simp only [gpBlock, mem_map, mem_univ, true_and]
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨i.val - m, by omega⟩, Fin.ext (by
    change m + (i.val - m) = i.val
    omega)⟩⟩
  rintro ⟨j, rfl⟩
  change m ≤ m + j.val ∧ m + j.val < m + k + 1
  omega

/-- Algebraic expression of `bitVal ℝ ∘ gatedParity n m k` in terms of `gpPrefix` and `gpBlock`. -/
private theorem bitVal_gatedParity_eq {n m : ℕ} (hn : m + k + 1 ≤ n) (x : BitString n) :
    bitVal ℝ (gatedParity n m k x) =
      monomial ℝ (gpPrefix n m (by omega)) x * (1 - chi ℝ (gpBlock n m k hn) x) / 2 := by
  have hfilt : (univ.filter fun i : Fin n => m ≤ i.val ∧ i.val < m + k + 1 ∧ x i = true) =
      (gpBlock n m k hn).filter fun i => x i = true := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_gpBlock, and_assoc]
  have hall_iff : (∀ i : Fin n, i.val < m → x i = true) ↔
      ∀ i ∈ gpPrefix n m (by omega), x i = true := by
    simp only [mem_gpPrefix]
  have hpar : (1 - chi ℝ (gpBlock n m k hn) x) / 2 = bitVal ℝ (parityOn (gpBlock n m k hn) x) := by
    rw [chi_eq_signVal_parityOn, signVal_eq_one_sub_two_mul_bitVal]
    ring
  dsimp only [gatedParity]
  rw [mul_div_assoc, hpar, monomial_apply]
  unfold parityOn bitVal
  simp only [decide_eq_true_eq, hall_iff, hfilt]
  by_cases h1 : ∀ i ∈ gpPrefix n m (by omega), x i = true
  · by_cases h2 : (#((gpBlock n m k hn).filter fun i => x i = true)) % 2 = 1
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right (not_and_of_not_right _ h2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (not_and_of_not_left _ h1), ite_eq_right h1, zero_mul]

/-- The parity-biased distribution `(1 + s * chi B x) / 2 ^ n` for `|s| = 1` and `B.Nonempty`. -/
private noncomputable def chiBiasedPMF {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty)
    (s : ℝ) (hs : |s| = 1) : PMF (BitString n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal ((1 + s * chi ℝ B x) / 2 ^ n)) <| by
    have hw_nonneg (x : BitString n) : 0 ≤ (1 + s * chi ℝ B x) / 2 ^ n := by
      have hprod : |s * chi ℝ B x| = 1 := by rw [abs_mul, hs, abs_chi, mul_one]
      exact div_nonneg (by linarith [(abs_le.mp hprod.le).left]) (by positivity)
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hw_nonneg x, ← sum_div, sum_add_distrib,
      ← mul_sum, sum_chi, ite_eq_right hB.ne_empty, mul_zero, add_zero]
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_self (pow_ne_zero n two_ne_zero), ENNReal.ofReal_one]

/-- Real mass of `chiBiasedPMF`. -/
private theorem chiBiasedPMF_toReal {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty)
    (s : ℝ) (hs : |s| = 1) (x : BitString n) :
    (chiBiasedPMF B hB s hs x).toReal = (1 + s * chi ℝ B x) / 2 ^ n := by
  have hprod : |s * chi ℝ B x| = 1 := by rw [abs_mul, hs, abs_chi, mul_one]
  have hw_nonneg : 0 ≤ (1 + s * chi ℝ B x) / 2 ^ n :=
    div_nonneg (by linarith [(abs_le.mp hprod.le).left]) (by positivity)
  simp only [chiBiasedPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal hw_nonneg]

/-- `chiBiasedPMF B` is `k`-wise independent whenever `#B = k + 1`. -/
private theorem isKWiseIndependent_chiBiasedPMF {n : ℕ} (B : Finset (Fin n)) (hB : B.Nonempty)
    (hcardB : #B = k + 1) (s : ℝ) (hs : |s| = 1) :
    IsKWiseIndependent k (chiBiasedPMF B hB s hs) := by
  have hcard_cube : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  intro T hTne hTk
  have hBT : B ≠ T := fun hBT => by
    have hcB := hBT ▸ hcardB
    omega
  have hbias : bias (chiBiasedPMF B hB s hs) T =
      (𝔼 x : BitString n, chi ℝ T x) + s * 𝔼 x : BitString n, chi ℝ B x * chi ℝ T x := by
    sum_ring [bias, chiBiasedPMF_toReal, Fintype.expect_eq_sum_div_card, hcard_cube]
  rw [hbias, expect_chi, ite_eq_right hTne.ne_empty, expect_chi_mul_chi, ite_eq_right hBT,
    mul_zero, add_zero, abs_zero]

/-- No degree-`k` gap sandwich for `gatedParity n m k` has expected gap strictly below `1 / 2 ^ m`.
-/
private theorem gatedParity_not_isGapSandwiched_of_lt {n m : ℕ} (hn : m + k + 1 ≤ n)
    (hexp_G : 𝔼 x : BitString n, bitVal ℝ (gatedParity n m k x) = 1 / 2 ^ (m + 1))
    {c : ℝ} (hc : c < (1 : ℝ) / 2 ^ m) :
    ¬ IsGapSandwiched k c (fun x => bitVal ℝ (gatedParity n m k x)) := by
  intro hgap
  let A := gpPrefix n m (by omega)
  let B := gpBlock n m k hn
  have hcardB : #B = k + 1 := by simp only [B, gpBlock, card_map, card_univ, Fintype.card_fin]
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hcard_cube : (Fintype.card (BitString n) : ℝ) = 2 ^ n := by
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  let Xneg := chiBiasedPMF B hBne (-1) (by norm_num)
  let Xpos := chiBiasedPMF B hBne 1 (by norm_num)
  have hXneg_val : ∑ x, (Xneg x).toReal * bitVal ℝ (gatedParity n m k x) = 1 / 2 ^ m := by
    have hpt (x : BitString n) :
        (Xneg x).toReal * bitVal ℝ (gatedParity n m k x) =
          (2 * bitVal ℝ (gatedParity n m k x)) / 2 ^ n := by
      have hsq : (1 + (-1 : ℝ) * chi ℝ B x) * (1 - chi ℝ B x) = 2 * (1 - chi ℝ B x) := by
        linear_combination chi_mul_self (R := ℝ) B x
      rw [chiBiasedPMF_toReal B hBne (-1) (by norm_num) x, bitVal_gatedParity_eq hn x]
      calc (1 + -1 * chi ℝ B x) / 2 ^ n * (monomial ℝ A x * (1 - chi ℝ B x) / 2)
          = monomial ℝ A x * ((1 + -1 * chi ℝ B x) * (1 - chi ℝ B x)) / (2 * 2 ^ n) := by ring
        _ = monomial ℝ A x * (2 * (1 - chi ℝ B x)) / (2 * 2 ^ n) := by rw [hsq]
        _ = 2 * (monomial ℝ A x * (1 - chi ℝ B x) / 2) / 2 ^ n := by ring
    simp only [hpt, ← sum_div, ← mul_sum]
    have hexp' : (∑ x : BitString n, bitVal ℝ (gatedParity n m k x)) / 2 ^ n =
        1 / 2 ^ (m + 1) := by
      rwa [Fintype.expect_eq_sum_div_card, hcard_cube] at hexp_G
    rw [mul_div_assoc, hexp', pow_succ]
    ring
  have hXpos_val : ∑ x, (Xpos x).toReal * bitVal ℝ (gatedParity n m k x) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    have hsq : (1 + (1 : ℝ) * chi ℝ B x) * (1 - chi ℝ B x) = 0 := by
      linear_combination -chi_mul_self (R := ℝ) B x
    rw [chiBiasedPMF_toReal B hBne 1 (by norm_num) x, bitVal_gatedParity_eq hn x]
    calc (1 + 1 * chi ℝ B x) / 2 ^ n * (monomial ℝ A x * (1 - chi ℝ B x) / 2)
        = monomial ℝ A x * ((1 + 1 * chi ℝ B x) * (1 - chi ℝ B x)) / (2 * 2 ^ n) := by ring
      _ = 0 := by rw [hsq, mul_zero, zero_div]
  have hosc := isGapSandwiched_iff_forall_oscillation.mp hgap Xneg Xpos
    (isKWiseIndependent_chiBiasedPMF B hBne hcardB (-1) (by norm_num))
    (isKWiseIndependent_chiBiasedPMF B hBne hcardB 1 (by norm_num))
  rw [hXneg_val, hXpos_val, sub_zero, abs_of_nonneg (by positivity)] at hosc
  linarith

/-- **Sharp Boolean factor-`2` dichotomy**: for `m ≤ k` and `m + k + 1 ≤ n`, `gatedParity n m k`
is `1 / 2 ^ (m + 1)`-fooled by every `k`-wise independent distribution on `BitString n`, admits a
degree-`k` gap sandwich of expected gap `1 / 2 ^ m`, and admits no degree-`k` gap sandwich of any
strictly smaller gap `c < 1 / 2 ^ m`. -/
theorem gatedParity_sharp_factor_two_dichotomy {n m : ℕ} (hmk : m ≤ k) (hn : m + k + 1 ≤ n) :
    let G : BitString n → ℝ := fun x => bitVal ℝ (gatedParity n m k x)
    (∀ X : PMF (BitString n), IsKWiseIndependent k X → Fools X (1 / 2 ^ (m + 1)) G) ∧
    IsGapSandwiched k (1 / 2 ^ m) G ∧ ∀ c < (1 : ℝ) / 2 ^ m, ¬ IsGapSandwiched k c G := by
  intro G
  let A := gpPrefix n m (by omega)
  let B := gpBlock n m k hn
  have hcardA : #A = m := by simp only [A, gpPrefix, card_map, card_univ, Fintype.card_fin]
  have hcardB : #B = k + 1 := by simp only [B, gpBlock, card_map, card_univ, Fintype.card_fin]
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro i hiA hiB
    rw [mem_gpPrefix] at hiA
    rw [mem_gpBlock] at hiB
    omega
  have hA_deg : monomial ℝ A ∈ lowDegree ℝ (Fin n) k :=
    monomial_mem_lowDegree (hcardA.trans_le hmk)
  have hexp_A : 𝔼 x : BitString n, monomial ℝ A x = 1 / 2 ^ m := by
    rw [expect_monomial_eq A, hcardA]
  have hexp_G : 𝔼 x : BitString n, G x = 1 / 2 ^ (m + 1) := by
    have hlin : G = fun x => (1 / 2 : ℝ) * (monomial ℝ A x - monomial ℝ A x * chi ℝ B x) :=
      funext fun x => by
        dsimp only [G]
        rw [bitVal_gatedParity_eq hn x]
        ring
    rw [hlin, ← mul_expect, expect_sub_distrib, hexp_A,
      expect_monomial_mul_chi_eq_zero hdisj (card_pos.mp (by omega)), sub_zero, pow_succ]
    ring
  have hG_bounds (x : BitString n) : 0 ≤ G x ∧ G x ≤ monomial ℝ A x := by
    dsimp only [G]
    rw [bitVal_gatedParity_eq hn x]
    have hchi_le := abs_le.mp (abs_chi B x).le
    have hmon_nonneg : 0 ≤ monomial ℝ A x := by
      rw [monomial_apply]
      split_ifs <;> norm_num
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨?_, ?_, fun c hc => gatedParity_not_isGapSandwiched_of_lt hn hexp_G hc⟩
  · intro X hX
    have hX_nonneg : 0 ≤ ∑ x, (X x).toReal * G x :=
      sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (hG_bounds x).left
    have hX_le : ∑ x, (X x).toReal * G x ≤ 0 + 1 * ∑ x, (X x).toReal * monomial ℝ A x :=
      Cslib.Probability.PMF.sum_le_affine X fun x => by
        simpa only [zero_add, one_mul] using (hG_bounds x).right
    rw [hX.sum_mul_eq_expect_of_mem_lowDegree hA_deg, hexp_A] at hX_le
    have hm_split : (1 : ℝ) / 2 ^ m = 2 * (1 / 2 ^ (m + 1)) := by
      rw [pow_succ]
      ring
    rw [Fools, hexp_G, abs_le]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨0, Submodule.zero_mem _, monomial ℝ A, hA_deg, hG_bounds, ?_⟩
    simp only [Pi.zero_apply, sub_zero, hexp_A, le_refl]

/-! ### Boolean combinators and zero-energy lifting -/

/-- Boolean negation preserves degree-`k` gap sandwiching with identical expected gap. -/
theorem IsGapSandwiched.not_bool {f : (ι → Bool) → Bool}
    (h : IsGapSandwiched k ε (fun x => bitVal ℝ (f x))) :
    IsGapSandwiched k ε (fun x => bitVal ℝ (!f x)) := by
  obtain ⟨L, hL, U, hU, hLU, hexp⟩ := h
  refine ⟨1 - U, one_sub_mem_lowDegree hU, 1 - L, one_sub_mem_lowDegree hL, fun x => ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.one_apply, bitVal_not]
    exact ⟨by linarith [(hLU x).right], by linarith [(hLU x).left]⟩
  · have hdiff : (fun x => (1 - L) x - (1 - U) x) = fun x => U x - L x := funext fun x => by
      simp only [Pi.sub_apply, Pi.one_apply]
      ring
    rwa [hdiff]

/-- Functions depending on disjoint coordinate sets are uncorrelated under the uniform cube. -/
private theorem expect_mul_of_disjoint {B₁ B₂ : Finset ι} (hd : Disjoint B₁ B₂)
    {g₁ g₂ : (ι → Bool) → ℝ} (hg₁ : ∀ x y, (∀ i ∈ B₁, x i = y i) → g₁ x = g₁ y)
    (hg₂ : ∀ x y, (∀ i ∈ B₂, x i = y i) → g₂ x = g₂ y) :
    𝔼 x, g₁ x * g₂ x = (𝔼 x, g₁ x) * 𝔼 x, g₂ x := by
  let splice (x y : ι → Bool) : ι → Bool := fun i => if i ∈ B₁ then x i else y i
  let swapB₁ : ((ι → Bool) × (ι → Bool)) ≃ ((ι → Bool) × (ι → Bool)) :=
    { toFun := fun p => (splice p.fst p.snd, splice p.snd p.fst)
      invFun := fun p => (splice p.fst p.snd, splice p.snd p.fst)
      left_inv := fun p => Prod.ext (funext fun i => by dsimp only [splice]; split_ifs <;> rfl)
        (funext fun i => by dsimp only [splice]; split_ifs <;> rfl)
      right_inv := fun p => Prod.ext (funext fun i => by dsimp only [splice]; split_ifs <;> rfl)
        (funext fun i => by dsimp only [splice]; split_ifs <;> rfl) }
  have hprod (p : (ι → Bool) × (ι → Bool)) :
      g₁ p.fst * g₂ p.snd = g₁ (swapB₁ p).fst * g₂ (swapB₁ p).fst := by
    have h1 : g₁ p.fst = g₁ (swapB₁ p).fst :=
      hg₁ p.fst (swapB₁ p).fst fun i hi => by
        simp only [swapB₁, Equiv.coe_fn_mk, splice, hi, ↓reduceIte]
    have h2 : g₂ p.snd = g₂ (swapB₁ p).fst :=
      hg₂ p.snd (swapB₁ p).fst fun i hi => by
        have hi1 : i ∉ B₁ := disjoint_right.mp hd hi
        simp only [swapB₁, Equiv.coe_fn_mk, splice, hi1, ↓reduceIte]
    rw [h1, h2]
  have hcard : (Fintype.card ((ι → Bool) × (ι → Bool)) : ℝ) =
      (Fintype.card (ι → Bool) : ℝ) * Fintype.card (ι → Bool) := by
    rw [Fintype.card_prod, Nat.cast_mul]
  have hpair_prod :
      (𝔼 x, g₁ x) * (𝔼 y, g₂ y) = 𝔼 p : (ι → Bool) × (ι → Bool), g₁ p.fst * g₂ p.snd := by
    simp only [Fintype.expect_eq_sum_div_card, hcard, div_mul_div_comm]
    rw [sum_mul_sum, ← Fintype.sum_prod_type']
  have hpair_fst :
      (𝔼 q : (ι → Bool) × (ι → Bool), g₁ q.fst * g₂ q.fst) = 𝔼 x, g₁ x * g₂ x := by
    have hne : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hcard,
      Fintype.sum_prod_type]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [← mul_sum, mul_div_mul_left _ _ hne]
  calc 𝔼 x, g₁ x * g₂ x
      = 𝔼 q : (ι → Bool) × (ι → Bool), g₁ q.fst * g₂ q.fst := hpair_fst.symm
    _ = 𝔼 p : (ι → Bool) × (ι → Bool), g₁ (swapB₁ p).fst * g₂ (swapB₁ p).fst :=
        (Fintype.expect_equiv swapB₁ (fun p => g₁ (swapB₁ p).fst * g₂ (swapB₁ p).fst)
          (fun q => g₁ q.fst * g₂ q.fst) fun _ => rfl).symm
    _ = 𝔼 p : (ι → Bool) × (ι → Bool), g₁ p.fst * g₂ p.snd :=
        expect_congr rfl fun p _ => (hprod p).symm
    _ = (𝔼 x, g₁ x) * 𝔼 y, g₂ y := hpair_prod.symm

/-- Pointwise range-free bracketing for the conjunction of two Boolean functions. -/
private theorem and_two_sandwich_pointwise {b₁ b₂ : Bool} {l₁ u₁ l₂ u₂ : ℝ}
    (hb₁ : l₁ ≤ bitVal ℝ b₁ ∧ bitVal ℝ b₁ ≤ u₁)
    (hb₂ : l₂ ≤ bitVal ℝ b₂ ∧ bitVal ℝ b₂ ≤ u₂) :
    u₁ * l₂ + l₁ * u₂ - u₁ * u₂ ≤ bitVal ℝ (b₁ && b₂) ∧ bitVal ℝ (b₁ && b₂) ≤ u₁ * u₂ := by
  cases b₁ <;> cases b₂ <;>
    simp only [Bool.false_and, Bool.true_and, bitVal_false, bitVal_true] at hb₁ hb₂ ⊢
  · exact ⟨by nlinarith [mul_nonneg hb₁.right (sub_nonneg.mpr (hb₂.left.trans hb₂.right)),
      mul_nonneg (neg_nonneg.mpr hb₁.left) hb₂.right], mul_nonneg hb₁.right hb₂.right⟩
  · have hu₂ : 0 ≤ u₂ := zero_le_one.trans hb₂.right
    exact ⟨by nlinarith [mul_nonneg hb₁.right (sub_nonneg.mpr (hb₂.left.trans hb₂.right)),
      mul_nonneg (neg_nonneg.mpr hb₁.left) hu₂], mul_nonneg hb₁.right hu₂⟩
  · have hu₁ : 0 ≤ u₁ := zero_le_one.trans hb₁.right
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr (hb₁.left.trans hb₁.right)) hb₂.right,
      mul_nonneg hu₁ (neg_nonneg.mpr hb₂.left)], mul_nonneg hu₁ hb₂.right⟩
  · have hu₁ : 0 ≤ u₁ := zero_le_one.trans hb₁.right
    have hu₂ : 0 ≤ u₂ := zero_le_one.trans hb₂.right
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hb₁.right) (sub_nonneg.mpr hb₂.right),
      mul_nonneg hu₁ (sub_nonneg.mpr hb₂.left), mul_nonneg (sub_nonneg.mpr hb₁.left) hu₂],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hb₁.right) (sub_nonneg.mpr hb₂.right)]⟩

/-- Expectation bounds on the upper sandwiching polynomial of a Boolean function. -/
private theorem expect_upper_bounds_of_bool_sandwich {f : (ι → Bool) → Bool}
    {L' U' : (ι → Bool) → ℝ} {δ : ℝ}
    (hLU' : ∀ x, L' x ≤ bitVal ℝ (f x) ∧ bitVal ℝ (f x) ≤ U' x)
    (hexp' : 𝔼 x, (U' x - L' x) ≤ δ) :
    0 ≤ (𝔼 x, U' x) ∧ 0 ≤ (𝔼 x, (U' x - L' x)) ∧ (𝔼 x, U' x) ≤ 1 + δ := by
  have hU_nonneg (x : ι → Bool) : 0 ≤ U' x := by
    have hb := (hLU' x).right
    cases hf : f x <;> simp only [hf, bitVal_false, bitVal_true] at hb <;> linarith
  have hU_le (x : ι → Bool) : U' x ≤ 1 + (U' x - L' x) := by
    have hb : bitVal ℝ (f x) ≤ 1 := by cases f x <;> norm_num
    linarith [(hLU' x).left]
  have hle : 𝔼 x, U' x ≤ 𝔼 x, (1 + (U' x - L' x)) := expect_le_expect fun x _ => hU_le x
  rw [expect_add_distrib, expect_const univ_nonempty] at hle
  exact ⟨expect_nonneg fun x _ => hU_nonneg x,
    expect_nonneg fun x _ => sub_nonneg.mpr ((hLU' x).left.trans (hLU' x).right), by linarith⟩

/-- **Range-free disjoint `AND` gap sandwich**: given degree-`k₁` and degree-`k₂` gap sandwiches
`(L₁, U₁)` and `(L₂, U₂)` for Boolean functions `f₁` and `f₂` such that `(L₁, U₁)` depends only on
`B₁` and `(L₂, U₂)` depends only on `B₂` for disjoint coordinate sets `B₁` and `B₂` (`hs` constrains
the support of `(L₁, U₁)` and `(L₂, U₂)`, not `f₁, f₂`, with no `[0, 1]` range assumption on `Lᵢ`
or `Uᵢ`), the polynomials `U = U₁ * U₂` and `L = U₁ * L₂ + L₁ * U₂ - U₁ * U₂` gap-sandwich
`f₁ && f₂` at degree `k₁ + k₂` with expected gap at most `ε₁ + ε₂ + 2 * ε₁ * ε₂`. -/
theorem isGapSandwiched_and_two_disjoint {B₁ B₂ : Finset ι} (hd : Disjoint B₁ B₂) {k₁ k₂ : ℕ}
    {ε₁ ε₂ : ℝ} {f₁ f₂ : (ι → Bool) → Bool} {L₁ U₁ L₂ U₂ : (ι → Bool) → ℝ}
    (h₁ : L₁ ∈ lowDegree ℝ ι k₁ ∧ U₁ ∈ lowDegree ℝ ι k₁ ∧
      (∀ x, L₁ x ≤ bitVal ℝ (f₁ x) ∧ bitVal ℝ (f₁ x) ≤ U₁ x) ∧ 𝔼 x, (U₁ x - L₁ x) ≤ ε₁)
    (h₂ : L₂ ∈ lowDegree ℝ ι k₂ ∧ U₂ ∈ lowDegree ℝ ι k₂ ∧
      (∀ x, L₂ x ≤ bitVal ℝ (f₂ x) ∧ bitVal ℝ (f₂ x) ≤ U₂ x) ∧ 𝔼 x, (U₂ x - L₂ x) ≤ ε₂)
    (hs : (∀ x y, (∀ i ∈ B₁, x i = y i) → L₁ x = L₁ y ∧ U₁ x = U₁ y) ∧
      ∀ x y, (∀ i ∈ B₂, x i = y i) → L₂ x = L₂ y ∧ U₂ x = U₂ y) :
    IsGapSandwiched (k₁ + k₂) (ε₁ + ε₂ + 2 * ε₁ * ε₂) (fun x => bitVal ℝ (f₁ x && f₂ x)) := by
  obtain ⟨hL₁, hU₁, hLU₁, hexp₁⟩ := h₁
  obtain ⟨hL₂, hU₂, hLU₂, hexp₂⟩ := h₂
  obtain ⟨hs₁, hs₂⟩ := hs
  let U : (ι → Bool) → ℝ := U₁ * U₂
  let L : (ι → Bool) → ℝ := U₁ * L₂ + L₁ * U₂ - U₁ * U₂
  have hU_mem : U ∈ lowDegree ℝ ι (k₁ + k₂) := mul_mem_lowDegree hU₁ hU₂
  have hL_mem : L ∈ lowDegree ℝ ι (k₁ + k₂) :=
    Submodule.sub_mem _
      (Submodule.add_mem _ (mul_mem_lowDegree hU₁ hL₂) (mul_mem_lowDegree hL₁ hU₂)) hU_mem
  have hgap_eq : (fun x => U x - L x) =
      fun x => U₁ x * (U₂ x - L₂ x) + (U₁ x - L₁ x) * U₂ x := funext fun x => by
    dsimp only [U, L, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    ring
  obtain ⟨_, hexp_gap₁_nonneg, hexp_U₁_le⟩ := expect_upper_bounds_of_bool_sandwich hLU₁ hexp₁
  obtain ⟨hexp_U₂_nonneg, hexp_gap₂_nonneg, hexp_U₂_le⟩ :=
    expect_upper_bounds_of_bool_sandwich hLU₂ hexp₂
  have hind₁ : 𝔼 x, U₁ x * (U₂ x - L₂ x) = (𝔼 x, U₁ x) * 𝔼 x, (U₂ x - L₂ x) :=
    expect_mul_of_disjoint hd (fun x y hxy => (hs₁ x y hxy).right)
      fun x y hxy => by rw [(hs₂ x y hxy).left, (hs₂ x y hxy).right]
  have hind₂ : 𝔼 x, (U₁ x - L₁ x) * U₂ x = (𝔼 x, (U₁ x - L₁ x)) * 𝔼 x, U₂ x :=
    expect_mul_of_disjoint hd (fun x y hxy => by rw [(hs₁ x y hxy).left, (hs₁ x y hxy).right])
      fun x y hxy => (hs₂ x y hxy).right
  refine ⟨L, hL_mem, U, hU_mem, fun x => and_two_sandwich_pointwise (hLU₁ x) (hLU₂ x), ?_⟩
  rw [hgap_eq, expect_add_distrib, hind₁, hind₂]
  have hm₁ : (𝔼 x, U₁ x) * 𝔼 x, (U₂ x - L₂ x) ≤ (1 + ε₁) * ε₂ :=
    mul_le_mul hexp_U₁_le hexp₂ hexp_gap₂_nonneg (by linarith [hexp_gap₁_nonneg, hexp₁])
  have hm₂ : (𝔼 x, (U₁ x - L₁ x)) * 𝔼 x, U₂ x ≤ ε₁ * (1 + ε₂) :=
    mul_le_mul hexp₁ hexp_U₂_le hexp_U₂_nonneg (by linarith [hexp_gap₂_nonneg, hexp₂])
  linarith

/-- Sum of `r`-fold products of `{0, 1}` indicators counts `r`-subsets of the active set. -/
private theorem sum_powersetCard_prod_bitVal {M : ℕ} (f : Fin M → Bool) (r : ℕ) :
    ∑ S ∈ powersetCard r (univ : Finset (Fin M)), ∏ j ∈ S, bitVal ℝ (f j) =
      ((#(univ.filter fun j : Fin M => f j = true)).choose r : ℝ) := by
  let A := univ.filter fun j : Fin M => f j = true
  have hprod (S : Finset (Fin M)) :
      ∏ j ∈ S, bitVal ℝ (f j) = if S ⊆ A then 1 else 0 := by
    by_cases hsub : S ⊆ A
    · rw [ite_eq_left hsub]
      refine prod_eq_one fun j hj => ?_
      have hjf : f j = true := (mem_filter.mp (hsub hj)).right
      simp only [hjf, bitVal_true]
    · rw [ite_eq_right hsub]
      obtain ⟨j, hjS, hjA⟩ := not_subset.mp hsub
      refine prod_eq_zero hjS ?_
      have hjf : f j = false :=
        Bool.eq_false_iff.mpr fun ht => hjA (mem_filter.mpr ⟨mem_univ j, ht⟩)
      simp only [hjf, bitVal_false]
  simp only [hprod, sum_boole]
  have hfilt : ((powersetCard r (univ : Finset (Fin M))).filter fun S => S ⊆ A) =
      powersetCard r A := by
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun ⟨hcard, hsub⟩ => ⟨hsub, hcard⟩, fun ⟨hsub, hcard⟩ => ⟨hcard, hsub⟩⟩
  rw [hfilt, card_powersetCard]

/-- Degree-`r` Bonferroni layer of `M` Boolean functions. -/
private def bonfLayer {M : ℕ} (f : Fin M → (ι → Bool) → Bool) (r : ℕ) (x : ι → Bool) : ℝ :=
  ∑ S ∈ powersetCard r univ, ∏ j ∈ S, bitVal ℝ (f j x)

/-- Depth-`t` inclusion-exclusion truncation for the disjunction of `M` Boolean functions. -/
private def bonfSum {M : ℕ} (f : Fin M → (ι → Bool) → Bool) (t : ℕ) (x : ι → Bool) : ℝ :=
  ∑ r ∈ range t, (-1 : ℝ) ^ r * bonfLayer f (r + 1) x

omit [Fintype ι] [DecidableEq ι] in
/-- Degree bound for the truncated inclusion-exclusion polynomial `bonfSum`. -/
private theorem bonfSum_mem_lowDegree {M w t D : ℕ} (f : Fin M → (ι → Bool) → Bool)
    (hdeg : ∀ j, (fun x => bitVal ℝ (f j x)) ∈ lowDegree ℝ ι w) (ht : t ≤ D) :
    bonfSum f t ∈ lowDegree ℝ ι (D * w) := by
  have hlayer {r : ℕ} (hr : r ≤ D) : bonfLayer f r ∈ lowDegree ℝ ι (D * w) := by
    have h_eq : bonfLayer f r = ∑ S ∈ powersetCard r (univ : Finset (Fin M)),
        ∏ j ∈ S, fun x : ι → Bool => bitVal ℝ (f j x) := funext fun x => by
      simp only [bonfLayer, Finset.sum_apply, Finset.prod_apply]
    rw [h_eq]
    refine sum_mem_lowDegree _ fun S hS => ?_
    have hcard : #S = r := (mem_powersetCard.mp hS).right
    exact lowDegree_mono (hcard ▸ Nat.mul_le_mul_right w hr)
      (prod_mem_lowDegree S fun j _ => hdeg j)
  have h_eq : bonfSum f t = ∑ r ∈ range t, (-1 : ℝ) ^ r • bonfLayer f (r + 1) := funext fun x => by
    simp only [bonfSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h_eq]
  exact sum_mem_lowDegree _ fun r hr => Submodule.smul_mem _ _
    (hlayer (Nat.succ_le_of_lt (mem_range.mp hr) |>.trans ht))

omit [Fintype ι] [DecidableEq ι] in
/-- Closed binomial evaluation of `bonfSum f t x` in terms of the number of active indices. -/
private theorem bonfSum_apply {M : ℕ} (f : Fin M → (ι → Bool) → Bool) (t : ℕ) (x : ι → Bool) :
    bonfSum f t x = if #(univ.filter fun j : Fin M => f j x = true) = 0 then 0
      else 1 - (-1 : ℝ) ^ t *
        (((#(univ.filter fun j : Fin M => f j x = true)) - 1).choose t : ℝ) := by
  have hlay (r : ℕ) : bonfLayer f (r + 1) x =
      ((#(univ.filter fun j : Fin M => f j x = true)).choose (r + 1) : ℝ) :=
    sum_powersetCard_prod_bitVal (fun j => f j x) (r + 1)
  simp only [bonfSum, hlay]
  rcases hm : #(univ.filter fun j : Fin M => f j x = true) with _ | m
  · simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, sum_const_zero, ↓reduceIte]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hpascal : ∑ r ∈ range (t + 1), (-1 : ℝ) ^ r * ((m + 1).choose r : ℝ) =
        (-1 : ℝ) ^ t * (m.choose t : ℝ) := by
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast] using
        congrArg (Int.cast (R := ℝ)) (Int.alternating_sum_range_choose_eq_choose (n := m) (m := t))
    rw [sum_range_succ'] at hpascal
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ', neg_mul,
      one_mul, sum_neg_distrib] at hpascal
    linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Pointwise Bonferroni inequalities at even level `2 * h + 2` and odd level `2 * h + 1`. -/
private theorem bonfSum_pointwise {M h : ℕ} (f : Fin M → (ι → Bool) → Bool) (x : ι → Bool) :
    bonfSum f (2 * h + 2) x ≤ bitVal ℝ (decide (∃ j, f j x = true)) ∧
      bitVal ℝ (decide (∃ j, f j x = true)) ≤ bonfSum f (2 * h + 1) x := by
  have hor_iff : (∃ j, f j x = true) ↔ 0 < #(univ.filter fun j : Fin M => f j x = true) := by
    rw [card_pos, Finset.Nonempty]
    simp only [mem_filter, mem_univ, true_and]
  rw [bonfSum_apply f (2 * h + 2) x, bonfSum_apply f (2 * h + 1) x]
  rcases hm : #(univ.filter fun j : Fin M => f j x = true) with _ | m
  · have hfalse : decide (∃ j, f j x = true) = false :=
      decide_eq_false_iff_not.mpr (by rw [hor_iff, hm]; omega)
    simp only [hfalse, bitVal_false, ↓reduceIte, le_refl, and_self]
  · have htrue : decide (∃ j, f j x = true) = true :=
      decide_eq_true_iff.mpr (by rw [hor_iff, hm]; omega)
    have heven : (-1 : ℝ) ^ (2 * h + 2) = 1 := by
      rw [pow_add, pow_mul]
      norm_num
    have hodd : (-1 : ℝ) ^ (2 * h + 1) = -1 := by
      rw [pow_add, pow_mul, pow_one]
      norm_num
    simp only [htrue, bitVal_true, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      heven, hodd, one_mul, neg_one_mul]
    have hc1 : (0 : ℝ) ≤ (m.choose (2 * h + 2) : ℝ) := Nat.cast_nonneg _
    have hc2 : (0 : ℝ) ≤ (m.choose (2 * h + 1) : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩

/-- **Bonferroni `OR` gap sandwich**: if `f : Fin M → (ι → Bool) → Bool` consists of `M` Boolean
functions each of degree at most `w`, then truncating inclusion-exclusion at even level `2 * h + 2`
(lower bound) and odd level `2 * h + 1` (upper bound) gap-sandwiches `∃ j, f j x = true` at degree
`(2 * h + 2) * w`. -/
theorem isGapSandwiched_or_bonferroni {M w h : ℕ} (f : Fin M → (ι → Bool) → Bool)
    (hdeg : ∀ j, (fun x => bitVal ℝ (f j x)) ∈ lowDegree ℝ ι w) :
    IsGapSandwiched ((2 * h + 2) * w)
      (𝔼 x, ∑ S ∈ powersetCard (2 * h + 2) univ, ∏ j ∈ S, bitVal ℝ (f j x))
      (fun x => bitVal ℝ (decide (∃ j, f j x = true))) := by
  refine ⟨bonfSum f (2 * h + 2), bonfSum_mem_lowDegree f hdeg le_rfl,
    bonfSum f (2 * h + 1), bonfSum_mem_lowDegree f hdeg (by omega),
    fun x => bonfSum_pointwise f x, expect_le_expect fun x _ => ?_⟩
  have hstep := sum_range_succ (fun r => (-1 : ℝ) ^ r * bonfLayer f (r + 1) x) (2 * h + 1)
  have hodd : (-1 : ℝ) ^ (2 * h + 1) = -1 := by
    rw [pow_add, pow_mul, pow_one]
    norm_num
  rw [show 2 * h + 1 + 1 = 2 * h + 2 by ring, hodd] at hstep
  change bonfSum f (2 * h + 1) x - bonfSum f (2 * h + 2) x ≤ bonfLayer f (2 * h + 2) x
  dsimp only [bonfSum]
  linarith

/-- **Zero-energy squaring lift** [Braverman2010]: if `g ∈ lowDegree ℝ ι d₁` vanishes where
`f = false` and `h ∈ lowDegree ℝ ι d₂` vanishes where `f = true`, then `L = 1 - (1 - g) ^ 2` and
`U = (1 - h) ^ 2` gap-sandwich `bitVal ℝ ∘ f` at degree `2 * max d₁ d₂` with expected gap
`(𝔼 x, (bitVal ℝ (f x) - g x) ^ 2) + 𝔼 x, (1 - bitVal ℝ (f x) - h x) ^ 2`. -/
theorem isGapSandwiched_of_zeroEnergy {d₁ d₂ : ℕ} {f : (ι → Bool) → Bool}
    {g h : (ι → Bool) → ℝ} (hg : g ∈ lowDegree ℝ ι d₁) (hh : h ∈ lowDegree ℝ ι d₂)
    (hg0 : ∀ x, f x = false → g x = 0) (hh0 : ∀ x, f x = true → h x = 0) :
    IsGapSandwiched (2 * max d₁ d₂)
      ((𝔼 x, (bitVal ℝ (f x) - g x) ^ 2) + 𝔼 x, (1 - bitVal ℝ (f x) - h x) ^ 2)
      (fun x => bitVal ℝ (f x)) := by
  let L : (ι → Bool) → ℝ := fun x => 1 - (1 - g x) ^ 2
  let U : (ι → Bool) → ℝ := fun x => (1 - h x) ^ 2
  have hL_mem : L ∈ lowDegree ℝ ι (2 * max d₁ d₂) :=
    lowDegree_mono (Nat.mul_le_mul_left 2 (le_max_left d₁ d₂)) (one_sub_one_sub_sq_mem_lowDegree hg)
  have hU_mem : U ∈ lowDegree ℝ ι (2 * max d₁ d₂) :=
    lowDegree_mono (Nat.mul_le_mul_left 2 (le_max_right d₁ d₂))
      (pow_mem_lowDegree (one_sub_mem_lowDegree hh) 2)
  have hh0' (x : ι → Bool) (hx : (!f x) = false) : h x = 0 :=
    hh0 x (by cases hf : f x <;> simp_all only [Bool.not_false, Bool.not_true])
  have hLU_pt (x : ι → Bool) : L x ≤ bitVal ℝ (f x) ∧ bitVal ℝ (f x) ≤ U x := by
    refine ⟨one_sub_one_sub_sq_le_bitVal (hg0 x), ?_⟩
    have hnot := one_sub_one_sub_sq_le_bitVal (F' := fun y => !f y) (hh0' x)
    rw [bitVal_not] at hnot
    dsimp only [U]
    linarith
  have hexpL : 𝔼 x, (bitVal ℝ (f x) - L x) = 𝔼 x, (bitVal ℝ (f x) - g x) ^ 2 :=
    expect_bitVal_sub_one_sub_one_sub_sq hg0
  have hexpU : 𝔼 x, (U x - bitVal ℝ (f x)) = 𝔼 x, (1 - bitVal ℝ (f x) - h x) ^ 2 := by
    have hnot := expect_bitVal_sub_one_sub_one_sub_sq (F' := fun y => !f y) hh0'
    simp only [bitVal_not] at hnot
    refine (expect_congr rfl fun x _ => ?_).trans hnot
    dsimp only [U]
    ring
  refine ⟨L, hL_mem, U, hU_mem, hLU_pt, ?_⟩
  have hsplit : (fun x => U x - L x) =
      fun x => (bitVal ℝ (f x) - L x) + (U x - bitVal ℝ (f x)) := funext fun x => by ring
  rw [hsplit, expect_add_distrib, hexpL, hexpU]

/-! ### `k`-wise independent sample-space approximation -/

/-- **`k`-wise independent sample-space empirical-mean approximation** (via
`Cslib.Probability.polynomialHash` [Vadhan2012]): if `G : BitString n → ℝ` is `(k, ε)`-sandwiched,
then there exists a `k`-wise independent sample map
`sample : BitString (max 1 (Nat.clog 2 n) * k) → BitString n` (of sample-space size
`2 ^ (max 1 (Nat.clog 2 n) * k)`) whose empirical mean `𝔼 s, G (sample s)` approximates `𝔼 x, G x`
within `ε`.

This is a distributional sample-space bound for arbitrary real functions `G : BitString n → ℝ`; no
circuit model, machine (`WordRAM`/`MultiTapeTM`), or runtime certificate is formalized here. -/
theorem IsSandwiched.exists_bitString_kWiseIndependent_approx {n : ℕ} {G : BitString n → ℝ}
    (hG : IsSandwiched k ε G) :
    ∃ sample : BitString (max 1 (Nat.clog 2 n) * k) → BitString n,
      Cslib.Probability.IsKWiseIndependentHash k sample ∧
      |(𝔼 s, G (sample s)) - 𝔼 x, G x| ≤ ε := by
  let w : ℕ := max 1 (Nat.clog 2 n)
  have hw : w ≠ 0 := by omega
  have hnw : n ≤ 2 ^ w :=
    (Nat.le_pow_clog (by omega : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2) (le_max_right 1 (Nat.clog 2 n)))
  let emb : Fin n → Cslib.BinaryField w :=
    fun i => (Cslib.BinaryField.equivFin hw).symm (Fin.castLE hnw i)
  have hemb : Function.Injective emb :=
    (Cslib.BinaryField.equivFin hw).symm.injective.comp (Fin.castLE_injective hnw)
  let j₀ : Fin w := ⟨0, Nat.pos_of_ne_zero hw⟩
  let proj : Cslib.BinaryField w →+ Bool :=
    (Pi.evalAddMonoidHom (fun _ : Fin w => Bool) j₀).comp
      (Cslib.BinaryField.equivBits hw).toAddMonoidHom
  have hproj : Function.Surjective proj := fun b =>
    ⟨(Cslib.BinaryField.equivBits hw).symm (fun _ => b), by
      simp only [proj, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply, Pi.evalAddMonoidHom_apply]⟩
  let eSeed : BitString (w * k) ≃ (Fin k → Cslib.BinaryField w) :=
    ((Equiv.arrowCongr (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)) (Equiv.refl Bool)).trans
      (Equiv.curry _ _ _)).trans
      (Equiv.piCongrRight fun _ => (Cslib.BinaryField.equivBits hw).toEquiv.symm)
  let sample : BitString (w * k) → BitString n :=
    fun s i => proj (Cslib.Probability.polynomialHash (eSeed s) (emb i))
  have hh : Cslib.Probability.IsKWiseIndependentHash k sample :=
    (((Cslib.Probability.isKWiseIndependentHash_polynomialHash (F := Cslib.BinaryField w) k).comp
      hemb).comp_surjective_addMonoidHom proj hproj).comp_seedEquiv eSeed
  have hfools : Fools ((Cslib.Probability.PMF.uniformOfFintype (BitString (w * k))).map sample)
      ε G :=
    isSandwiched_iff_forall_fools.mp hG _ hh.isKWiseIndependent_map
  rw [Fools, Cslib.Probability.PMF.sum_uniformOfFintype_map_mul] at hfools
  exact ⟨sample, hh, hfools⟩

end Cslib.BitString

end
