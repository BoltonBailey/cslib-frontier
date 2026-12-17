/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Matrix.TotallyRegular
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.Chebotarev
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.PositiveChar
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tao's prime-order Fourier uncertainty principle and characteristic-2 counterexample

Purely algebraic formalization (without `Real` or `Complex`) of the cyclic and finite-abelian
discrete Fourier transforms `Matrix.zmodDFT` and `Matrix.abelianDFT`, Tao's `p + 1` uncertainty
principle for cyclic groups of prime order over characteristic zero (including exact bijective
support attainment and scalar uniqueness), and an explicit `𝔽_8` counterexample showing failure of
both Chebotarev's theorem and Tao's uncertainty bound at `p = 7` in characteristic `2`.

## Main definitions

* `Matrix.zmodDFT`: discrete Fourier transform on `ZMod n` associated with `ζ`.
* `Matrix.abelianDFT`: discrete Fourier transform on a finite abelian product
  `∀ t : Fin r, ZMod (ns t)`.
* `Matrix.HasExactZModDFTSupport`: `Prop`-valued structure certifying exact time and frequency
  supports `A, B` together with one-dimensional scalar uniqueness.
* `Matrix.IsCharTwoSevenCounterexample`: `Prop`-valued structure packaging a characteristic-`2`
  order-`8` field counterexample to Chebotarev's theorem and Tao's `p + 1` bound at `p = 7`.

## Main results

* `Matrix.tao_prime_uncertainty`: over characteristic-zero fields, every nonzero `f : ZMod p → K`
  satisfies `p + 1 ≤ |supp(f)| + |supp(zmodDFT ζ f)|`.
* `Matrix.tao_exists_exact_support_and_unique`: exact bijective support attainment and scalar
  uniqueness for every nonempty `A, B ⊆ ZMod p` with `A.card + B.card = p + 1`.
* `Matrix.exists_charTwo_rootDFTMatrix_seven_counterexample`: explicit failure over
  `𝔽_8 = 𝔽_2[X] / (X ^ 3 + X + 1)` with `|supp(f)| = 3` and `|supp(zmodDFT ζ f)| = 4`.

## Implementation notes

* The multi-conjunct conclusions of Tao's exact-support converse and the `𝔽_8` counterexample are
  packaged as `Prop`-valued `structure`s (`HasExactZModDFTSupport` and
  `IsCharTwoSevenCounterexample`), eliminating inline `letI` bindings and positional `.2.1`
  projection chains at call sites.
* `Matrix.zmodDFT` and `Matrix.abelianDFT` are defined over an arbitrary commutative ring `R` so
  characteristic-zero and positive-characteristic theorems share one definition.

## References

* T. Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett.
  12(1):121–127, 2005 (exact locator not verified offline).
-/

assert_not_exists Real

public section

namespace Matrix

open scoped BigOperators

section Definitions

variable {R : Type*} [CommRing R]

/-- Discrete Fourier transform on `ZMod n` associated with `ζ : R`. -/
@[expose] def zmodDFT {n : ℕ} [NeZero n] (ζ : R) (f : ZMod n → R) (j : ZMod n) : R :=
  ∑ i : ZMod n, f i * ζ ^ (i.val * j.val)

/-- Discrete Fourier transform on a finite abelian product `∀ t : Fin r, ZMod (ns t)`. -/
@[expose] def abelianDFT {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)]
    (ζ : Fin r → R) (f : (∀ t : Fin r, ZMod (ns t)) → R)
    (ξ : ∀ t : Fin r, ZMod (ns t)) : R :=
  ∑ x : (∀ t : Fin r, ZMod (ns t)), f x * ∏ t : Fin r, ζ t ^ ((x t).val * (ξ t).val)

end Definitions

section TaoPrime

/-- `HasExactZModDFTSupport ζ A B f` states that `f : ZMod p → K` has exact support `A`,
exact Fourier support `B`, and generates (up to scalar multiples) every function supported in `A`
whose Fourier transform is supported in `B`. -/
structure HasExactZModDFTSupport {p : ℕ} [NeZero p] {K : Type*} [Field K]
    (ζ : K) (A B : Finset (ZMod p)) (f : ZMod p → K) : Prop where
  /-- `f` is nonzero on precisely the elements of `A`. -/
  supp_iff : ∀ i : ZMod p, f i ≠ 0 ↔ i ∈ A
  /-- `zmodDFT ζ f` is nonzero on precisely the elements of `B`. -/
  dft_supp_iff : ∀ j : ZMod p, zmodDFT ζ f j ≠ 0 ↔ j ∈ B
  /-- Any function supported in `A` with Fourier transform supported in `B` is a scalar multiple
  of `f`. -/
  unique_of_supp_subset : ∀ g : ZMod p → K,
    (∀ i ∉ A, g i = 0) → (∀ j ∉ B, zmodDFT ζ g j = 0) → ∃ c : K, g = c • f

variable {K : Type*} [Field K] [CharZero K]

/-- **Tao's uncertainty principle for cyclic groups of prime order** (Tao, 2005; exact locator not
verified offline): for every prime `p`, `[Field K] [CharZero K]`, `IsPrimitiveRoot ζ p`, and
nonzero `f : ZMod p → K`, `p + 1 ≤ |supp(f)| + |supp(zmodDFT ζ f)|`. -/
theorem tao_prime_uncertainty {p : ℕ} [Fact p.Prime]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {f : ZMod p → K} (hf : f ≠ 0) :
    p + 1 ≤ {i : ZMod p | f i ≠ 0}.ncard + {j : ZMod p | zmodDFT ζ f j ≠ 0}.ncard := by
  classical
  have hp : p.Prime := Fact.out
  let A : Finset (ZMod p) := Finset.univ.filter fun i => f i ≠ 0
  let B : Finset (ZMod p) := Finset.univ.filter fun j => zmodDFT ζ f j ≠ 0
  have hncard_A : {i : ZMod p | f i ≠ 0}.ncard = A.card := by
    rw [← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_
    ext i
    simp [A]
  have hncard_B : {j : ZMod p | zmodDFT ζ f j ≠ 0}.ncard = B.card := by
    rw [← Set.ncard_coe_finset]
    refine congrArg Set.ncard ?_
    ext j
    simp [B]
  rw [hncard_A, hncard_B]
  -- If `|A| + |B| ≤ p`, then `|A| ≤ |Bᶜ|`, so Chebotarev's theorem forces `f = 0`.
  by_contra hlt
  have hsum_le : A.card + B.card ≤ p := by omega
  let Z : Finset (ZMod p) := Bᶜ
  have hBZ : B.card + Z.card = p := by
    dsimp only [Z]
    rw [Finset.card_compl, ZMod.card]
    have hle : B.card ≤ p := (Finset.card_le_univ B).trans_eq (ZMod.card p)
    omega
  have hAZ : A.card ≤ Z.card := by omega
  let e : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  let cols : Finset (Fin p) := A.image e.symm
  let rows : Finset (Fin p) := Z.image e.symm
  have hcard_cr : cols.card ≤ rows.card := by
    dsimp only [cols, rows]
    rw [Finset.card_image_of_injective _ e.symm.injective,
      Finset.card_image_of_injective _ e.symm.injective]
    exact hAZ
  let v : Fin p → K := fun j => f (e j)
  have hv_supp : ∀ j ∉ cols, v j = 0 := fun j hj => by
    by_contra hne
    exact hj (Finset.mem_image.mpr ⟨e j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      e.symm_apply_apply j⟩)
  have hAv_zero : ∀ i ∈ rows, (rootDFTMatrix K p ζ *ᵥ v) i = 0 := by
    intro i hi
    obtain ⟨z, hzZ, rfl⟩ := Finset.mem_image.mp hi
    have hzB : z ∉ B := Finset.mem_compl.mp hzZ
    have hdft0 : zmodDFT ζ f z = 0 := by
      by_contra hne
      exact hzB (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne⟩)
    rw [← hdft0, Matrix.mulVec, dotProduct]
    dsimp only [zmodDFT, v]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    change rootDFTMatrix K p ζ ((ZMod.finEquiv p).symm z) j * f (ZMod.finEquiv p j) =
      f (ZMod.finEquiv p j) * ζ ^ ((ZMod.finEquiv p j).val * z.val)
    rw [rootDFTMatrix_apply, ZMod.val_finEquiv, ZMod.val_finEquiv_symm, mul_comm z.val j.val,
      mul_comm (f _)]
  have hv0 : v = 0 :=
    (isTotallyRegular_rootDFTMatrix_of_prime hp hζ).eq_zero_of_mulVec_eq_zero hcard_cr
      hv_supp hAv_zero
  refine hf (funext fun x => ?_)
  have hx := congrFun hv0 (e.symm x)
  dsimp only [v] at hx
  rwa [e.apply_symm_apply] at hx

/-- **Tao's converse bijective attainment and scalar uniqueness** (Tao, 2005; exact locator not
verified offline): for every pair of nonempty `A, B : Finset (ZMod p)` with
`A.card + B.card = p + 1`, there exists `f : ZMod p → K` satisfying
`HasExactZModDFTSupport ζ A B f`. -/
theorem tao_exists_exact_support_and_unique {p : ℕ} [Fact p.Prime]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hcard : A.card + B.card = p + 1) :
    ∃ f : ZMod p → K, HasExactZModDFTSupport ζ A B f := by
  classical
  let k := A.card
  have hk1 : 1 ≤ k := Finset.Nonempty.card_pos hA
  have hB1 : 1 ≤ B.card := Finset.Nonempty.card_pos hB
  let Z : Finset (ZMod p) := Bᶜ
  have hZ_card : Z.card = k - 1 := by
    dsimp only [Z]
    rw [Finset.card_compl, ZMod.card]
    have hBle : B.card ≤ p := (Finset.card_le_univ B).trans_eq (ZMod.card p)
    omega
  -- Pad the `(k - 1) × k` Fourier constraint system with a zero row to get a nonzero kernel vector.
  let eA : Fin k ≃ {i : ZMod p // i ∈ A} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe])
  let eZ : Fin (k - 1) ≃ {j : ZMod p // j ∈ Z} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hZ_card])
  let M_sq : Matrix (Fin k) (Fin k) K :=
    Matrix.of fun r c =>
      if hr : r.val < k - 1 then
        ζ ^ ((eA c).val.val * (eZ ⟨r.val, hr⟩).val.val)
      else 0
  have hM_det0 : M_sq.det = 0 := by
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    let last_r : Fin k := ⟨k - 1, by omega⟩
    have hprod0 : (∏ c : Fin k, M_sq (σ c) c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm last_r)) (by simp [M_sq, last_r])
    rw [hprod0, smul_zero]
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM_det0
  let f : ZMod p → K := fun i => if hi : i ∈ A then v₀ (eA.symm ⟨i, hi⟩) else 0
  have hf_ne0 : f ≠ 0 := by
    intro hf0
    refine hv₀_ne (funext fun c => ?_)
    have hc := congrFun hf0 (eA c).val
    simpa [f, (eA c).property] using hc
  have hf_out_A : ∀ i ∉ A, f i = 0 := fun i hi => by simp [f, hi]
  have hf_dft_Z : ∀ j ∈ Z, zmodDFT ζ f j = 0 := by
    intro j hj
    let r0 : Fin (k - 1) := eZ.symm ⟨j, hj⟩
    have hr0_lt : r0.val < k - 1 := r0.isLt
    have hrow := congrFun hv₀_ker ⟨r0.val, by omega⟩
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
    simp only [M_sq, Matrix.of_apply, hr0_lt, ↓reduceDIte] at hrow
    have heZ_r0 : (eZ r0).val = j := by
      dsimp only [r0]
      rw [Equiv.apply_symm_apply]
    simp only [Fin.eta, heZ_r0] at hrow
    dsimp only [zmodDFT]
    rw [← Finset.sum_subset (Finset.subset_univ A) fun i _ hi => by rw [hf_out_A i hi, zero_mul]]
    have himgA : A = Finset.univ.image (fun c : Fin k => (eA c).val) := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hi => ⟨eA.symm ⟨i, hi⟩, by rw [Equiv.apply_symm_apply]⟩,
        fun ⟨c, hc⟩ => hc ▸ (eA c).property⟩
    rw [himgA, Finset.sum_image (fun c₁ _ c₂ _ h => eA.injective (Subtype.ext h))]
    have hterm_eq : ∀ c : Fin k,
        f (eA c).val * ζ ^ ((eA c).val.val * j.val) =
          ζ ^ ((eA c).val.val * j.val) * v₀ c := fun c => by
      dsimp only [f]
      simp only [(eA c).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
      ring
    simp_rw [hterm_eq]
    exact hrow
  -- Tao's lower bound forces `supp(f) = A` and `supp(zmodDFT ζ f) = B` with zero slack.
  have hsupp_f_sub : {i : ZMod p | f i ≠ 0} ⊆ (A : Set (ZMod p)) := fun i hi => by
    by_contra hni
    exact hi (hf_out_A i hni)
  have hsupp_dft_sub : {j : ZMod p | zmodDFT ζ f j ≠ 0} ⊆ (B : Set (ZMod p)) := fun j hj => by
    by_contra hnj
    exact hj (hf_dft_Z j (Finset.mem_compl.mpr hnj))
  have hncard_f_le : {i : ZMod p | f i ≠ 0}.ncard ≤ A.card :=
    (Set.ncard_le_ncard hsupp_f_sub A.finite_toSet).trans_eq (Set.ncard_coe_finset A)
  have hncard_dft_le : {j : ZMod p | zmodDFT ζ f j ≠ 0}.ncard ≤ B.card :=
    (Set.ncard_le_ncard hsupp_dft_sub B.finite_toSet).trans_eq (Set.ncard_coe_finset B)
  have htao := tao_prime_uncertainty hζ hf_ne0
  have hncard_f_eq : {i : ZMod p | f i ≠ 0}.ncard = A.card := by omega
  have hncard_dft_eq : {j : ZMod p | zmodDFT ζ f j ≠ 0}.ncard = B.card := by omega
  have hsupp_f_eq : {i : ZMod p | f i ≠ 0} = (A : Set (ZMod p)) :=
    Set.eq_of_subset_of_ncard_le hsupp_f_sub
      ((Set.ncard_coe_finset A).trans hncard_f_eq.symm).le A.finite_toSet
  have hsupp_dft_eq : {j : ZMod p | zmodDFT ζ f j ≠ 0} = (B : Set (ZMod p)) :=
    Set.eq_of_subset_of_ncard_le hsupp_dft_sub
      ((Set.ncard_coe_finset B).trans hncard_dft_eq.symm).le B.finite_toSet
  have hf_iff : ∀ i : ZMod p, f i ≠ 0 ↔ i ∈ A := fun i => by
    have hm := Set.ext_iff.mp hsupp_f_eq i
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe] using hm
  have hdft_iff : ∀ j : ZMod p, zmodDFT ζ f j ≠ 0 ↔ j ∈ B := fun j => by
    have hm := Set.ext_iff.mp hsupp_dft_eq j
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe] using hm
  -- Scalar uniqueness: cancel `g` and `f` at `a₀ ∈ A` and apply Tao's bound to `g - c • f`.
  refine ⟨f, ⟨hf_iff, hdft_iff, fun g hgA hgB => ?_⟩⟩
  obtain ⟨a₀, ha₀⟩ := hA
  have hfa₀ : f a₀ ≠ 0 := (hf_iff a₀).mpr ha₀
  let c : K := g a₀ * (f a₀)⁻¹
  refine ⟨c, ?_⟩
  let d : ZMod p → K := g - c • f
  suffices hd0 : d = 0 by
    funext i
    have hi := congrFun hd0 i
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact sub_eq_zero.mp hi
  by_contra hd_ne
  have hda₀ : d a₀ = 0 := by
    simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [mul_assoc, inv_mul_cancel₀ hfa₀, mul_one, sub_self]
  have hd_sub : {i : ZMod p | d i ≠ 0} ⊆ ((A.erase a₀ : Finset (ZMod p)) : Set (ZMod p)) := by
    intro i hi
    rw [Set.mem_ofPred_eq] at hi
    rw [Finset.mem_coe, Finset.mem_erase]
    refine ⟨fun hia => hi (hia ▸ hda₀), ?_⟩
    by_contra hni
    apply hi
    simp [d, hgA i hni, hf_out_A i hni]
  have hdft_d : ∀ j : ZMod p, zmodDFT ζ d j = zmodDFT ζ g j - c * zmodDFT ζ f j := fun j => by
    dsimp only [zmodDFT, d]
    simp [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hd_dft_sub : {j : ZMod p | zmodDFT ζ d j ≠ 0} ⊆ (B : Set (ZMod p)) := by
    intro j hj
    rw [Set.mem_ofPred_eq, hdft_d j] at hj
    rw [Finset.mem_coe]
    by_contra hnj
    apply hj
    have hfj0 : zmodDFT ζ f j = 0 := by
      by_contra hne
      exact hnj ((hdft_iff j).mp hne)
    rw [hgB j hnj, hfj0, mul_zero, sub_self]
  have hd_card1 : {i : ZMod p | d i ≠ 0}.ncard ≤ k - 1 := by
    calc {i : ZMod p | d i ≠ 0}.ncard
        ≤ ((A.erase a₀ : Finset (ZMod p)) : Set (ZMod p)).ncard :=
          Set.ncard_le_ncard hd_sub (A.erase a₀).finite_toSet
      _ = (A.erase a₀).card := Set.ncard_coe_finset _
      _ = k - 1 := Finset.card_erase_of_mem ha₀
  have hd_card2 : {j : ZMod p | zmodDFT ζ d j ≠ 0}.ncard ≤ B.card :=
    (Set.ncard_le_ncard hd_dft_sub B.finite_toSet).trans_eq (Set.ncard_coe_finset B)
  have htao_d := tao_prime_uncertainty hζ hd_ne
  omega

end TaoPrime

section CharTwoCounterexample

/-- Witness that `(K, ζ, f)` refutes both Chebotarev's theorem and Tao's `p + 1` uncertainty
bound at `p = 7` in characteristic `2` over a field of order `8`, achieving support sizes `3` and
`4` (`3 + 4 = 7 < 8`). -/
structure IsCharTwoSevenCounterexample (K : Type*) [Field K] [Fintype K]
    (ζ : K) (f : ZMod 7 → K) : Prop where
  /-- The base field `K` has characteristic `2`. -/
  charTwo : CharP K 2
  /-- The base field `K` has cardinality `8` (`𝔽_8`). -/
  card_eq_eight : Fintype.card K = 8
  /-- `ζ` is a primitive `7`-th root of unity in `K`. -/
  isPrimitiveRoot : IsPrimitiveRoot ζ 7
  /-- `rootDFTMatrix K 7 ζ` fails total regularity. -/
  not_isTotallyRegular : ¬ (rootDFTMatrix K 7 ζ).IsTotallyRegular
  /-- The witness function `f` is nonzero. -/
  ne_zero : f ≠ 0
  /-- The time-domain support of `f` has cardinality `3`. -/
  supp_ncard : {i : ZMod 7 | f i ≠ 0}.ncard = 3
  /-- The frequency-domain support of `zmodDFT ζ f` has cardinality `4`. -/
  dft_supp_ncard : {j : ZMod 7 | zmodDFT ζ f j ≠ 0}.ncard = 4

/-- Explicit positive-characteristic failure of Chebotarev's theorem and Tao's `p + 1` uncertainty
bound at `p = 7` in characteristic `2` (over `𝔽_8`), achieving `|supp(f)| = 3` and
`|supp(zmodDFT ζ f)| = 4` (`3 + 4 = 7 < 8`). -/
theorem exists_charTwo_rootDFTMatrix_seven_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (ζ : K) (f : ZMod 7 → K),
      IsCharTwoSevenCounterexample K ζ f := by
  have hc_z2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hev0_z2 : (0 : ZMod 2) ^ 3 + 0 + 1 ≠ 0 := by decide
  have hev1_z2 : (1 : ZMod 2) ^ 3 + 1 + 1 ≠ 0 := by decide
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  let S : Finset (ZMod 7) := {1, 2, 4}
  let T : Finset (ZMod 7) := {0, 3, 5, 6}
  -- Construct `𝔽_8 = 𝔽_2[X] / (X ^ 3 + X + 1)` and prove irreducibility of `P = X ^ 3 + X + 1`.
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  have hP_coeff3 : P.coeff 3 = 1 := by
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  have hP_deg : P.natDegree = 3 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_)
      (Polynomial.le_natDegree_of_ne_zero (by
        rw [hP_coeff3]
        exact one_ne_zero))
    have hn3 : n ≠ 3 := by omega
    have hn1 : n ≠ 1 := by lia
    have hn0 : n ≠ 0 := by omega
    simp [P, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one, hn3, hn1, hn0]
  have hP_monic : P.Monic := by rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff3]
  have hP_eval : ∀ c : ZMod 2, P.eval c ≠ 0 := fun c => by
    rcases hc_z2 c with rfl | rfl
    · simpa only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] using hev0_z2
    · simpa only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] using hev1_z2
  have hP_irr : Irreducible P := by
    refine irreducible_of_monic_no_nontrivial_factor hP_monic (by omega)
      fun A B hAB _ hAdeg hBdeg hsum => ?_
    rw [hP_deg] at hsum
    have hroot_of_deg1 : ∀ Q : Polynomial (ZMod 2), Q.natDegree = 1 →
        ∃ c : ZMod 2, Q.eval c = 0 := fun Q hQ1 => by
      let q1 := Q.coeff 1
      let q0 := Q.coeff 0
      have hQ_eq : Q = Polynomial.C q1 * Polynomial.X + Polynomial.C q0 := by
        ext n
        rcases n with _ | _ | n'
        · simp [q0]
        · simp [q1]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n' + 2)]
          simp
      have hlc : q1 ≠ 0 := by
        have h0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h => by
          rw [h, Polynomial.natDegree_zero] at hQ1
          omega
        rwa [Polynomial.leadingCoeff, hQ1] at h0
      refine ⟨-q1⁻¹ * q0, ?_⟩
      rw [hQ_eq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hlc, neg_one_mul, neg_add_cancel]
    rcases (by omega : A.natDegree = 1 ∨ B.natDegree = 1) with hA1 | hB1
    · obtain ⟨c, hc⟩ := hroot_of_deg1 A hA1
      exact hP_eval c (by rw [hAB, Polynomial.eval_mul, hc, zero_mul])
    · obtain ⟨c, hc⟩ := hroot_of_deg1 B hB1
      exact hP_eval c (by rw [hAB, Polynomial.eval_mul, hc, mul_zero])
  -- Establish `CharP L 2`, `Fintype.card L = 8`, and `IsPrimitiveRoot ζ 7` for `ζ = root P`.
  have : Fact (Irreducible P) := ⟨hP_irr⟩
  let L : Type := AdjoinRoot P
  let hF : Field L := inferInstance
  let eL : L ≃ (Fin P.natDegree → ZMod 2) :=
    (AdjoinRoot.powerBasisAux' hP_monic).equivFun.toEquiv
  let hfin : Fintype L := Fintype.ofEquiv (Fin P.natDegree → ZMod 2) eL.symm
  have h2L : (2 : L) = 0 := by
    have hm := map_natCast (AdjoinRoot.of P) 2
    rw [h2z, map_zero] at hm
    exact hm.symm
  have hrchar : ringChar L = 2 := CharP.ringChar_of_prime_eq_zero Nat.prime_two h2L
  have hcharL : CharP L 2 := hrchar ▸ ringChar.charP L
  have hcardL : @Fintype.card L hfin = 8 := by
    rw [Fintype.ofEquiv_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hP_deg]
    rfl
  let ζ : L := AdjoinRoot.root P
  have hroot : ζ ^ 3 + ζ + 1 = 0 := by
    simpa only [P, ζ, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using AdjoinRoot.eval₂_root P
  have hζ7 : ζ ^ 7 = 1 := by
    linear_combination
      (ζ ^ 4 + ζ ^ 2 + ζ + 1) * hroot - (ζ ^ 5 + ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) * h2L
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hroot
    exact one_ne_zero (by linear_combination hroot - h2L : (1 : L) = 0)
  have hζ_prim : IsPrimitiveRoot ζ 7 := by
    have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    exact IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime hζ7 hζ_ne1)
  have hnot_reg : ¬ (rootDFTMatrix L 7 ζ).IsTotallyRegular := fun hreg =>
    (isTotallyRegular_rootDFTMatrix_seven_iff hζ_prim).mp hreg hrchar
  -- Define `f = 1_{1, 2, 4}` and verify `zmodDFT ζ f = 1_{0, 3, 5, 6}` using `ζ + ζ² + ζ⁴ = 0`.
  let f : ZMod 7 → L := fun i => if i ∈ S then 1 else 0
  have hf_ne0 : f ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    have hm : (1 : ZMod 7) ∈ S := by decide
    simp [f, hm] at h1
  have hsupp_f : {i : ZMod 7 | f i ≠ 0} = (S : Set (ZMod 7)) := by
    ext i
    by_cases hi : i ∈ S <;> simp [f, hi]
  have hncard_f : {i : ZMod 7 | f i ≠ 0}.ncard = 3 := by
    rw [hsupp_f, Set.ncard_coe_finset]
    decide
  have hη0 : ζ + ζ ^ 2 + ζ ^ 4 = 0 := by linear_combination ζ * hroot
  have hη'1 : ζ ^ 3 + ζ ^ 5 + ζ ^ 6 = 1 := by
    linear_combination (ζ ^ 3 + ζ ^ 2 + ζ + 1) * hroot - (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) * h2L
  have hdft_eval : ∀ j : ZMod 7, zmodDFT ζ f j = if j ∈ T then 1 else 0 := by
    intro j
    have hsum : zmodDFT ζ f j =
        ζ ^ (1 * j.val) + ζ ^ (2 * j.val) + ζ ^ (4 * j.val) := by
      dsimp only [zmodDFT]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by simp [f, hi]]
      change ∑ i ∈ ({1, 2, 4} : Finset (ZMod 7)), f i * ζ ^ (i.val * j.val) = _
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hf1 : f 1 = 1 := by simp [f, S]
      have hf2 : f 2 = 1 := by simp [f, S]
      have hf4 : f 4 = 1 := by simp [f, S]
      rw [hf1, hf2, hf4, one_mul, one_mul, one_mul]
      change ζ ^ (1 * j.val) + (ζ ^ (2 * j.val) + ζ ^ (4 * j.val)) = _
      ring
    rw [hsum]
    have h7 : ∀ z : ZMod 7, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by decide
    rcases h7 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hm : (0 : ZMod 7) ∈ T := by decide
      simp only [hm, ↓reduceIte]
      change ζ ^ 0 + ζ ^ 0 + ζ ^ 0 = 1
      linear_combination h2L
    · have hm : (1 : ZMod 7) ∉ T := by decide
      simp only [hm, ↓reduceIte]
      change ζ ^ 1 + ζ ^ 2 + ζ ^ 4 = 0
      linear_combination hη0
    · have hm : (2 : ZMod 7) ∉ T := by decide
      simp only [hm, ↓reduceIte]
      change ζ ^ 2 + ζ ^ 4 + ζ ^ 8 = 0
      linear_combination hη0 + ζ * hζ7
    · have hm : (3 : ZMod 7) ∈ T := by decide
      simp only [hm, ↓reduceIte]
      change ζ ^ 3 + ζ ^ 6 + ζ ^ 12 = 1
      linear_combination hη'1 + ζ ^ 5 * hζ7
    · have hm : (4 : ZMod 7) ∉ T := by decide
      simp only [hm, ↓reduceIte]
      change ζ ^ 4 + ζ ^ 8 + ζ ^ 16 = 0
      linear_combination hη0 + (ζ + ζ ^ 2 + ζ ^ 9) * hζ7
    · have hm : (5 : ZMod 7) ∈ T := by decide
      simp only [hm, ↓reduceIte]
      change ζ ^ 5 + ζ ^ 10 + ζ ^ 20 = 1
      linear_combination hη'1 + (ζ ^ 3 + ζ ^ 6 + ζ ^ 13) * hζ7
    · have hm : (6 : ZMod 7) ∈ T := by decide
      simp only [hm, ↓reduceIte]
      change ζ ^ 6 + ζ ^ 12 + ζ ^ 24 = 1
      linear_combination hη'1 + (ζ ^ 3 + ζ ^ 5 + ζ ^ 10 + ζ ^ 17) * hζ7
  have hsupp_dft : {j : ZMod 7 | zmodDFT ζ f j ≠ 0} = (T : Set (ZMod 7)) := by
    ext j
    by_cases hj : j ∈ T <;> simp [hdft_eval j, hj]
  have hncard_dft : {j : ZMod 7 | zmodDFT ζ f j ≠ 0}.ncard = 4 := by
    rw [hsupp_dft, Set.ncard_coe_finset]
    decide
  exact ⟨L, hF, hfin, ζ, f,
    ⟨hcharL, hcardL, hζ_prim, hnot_reg, hf_ne0, hncard_f, hncard_dft⟩⟩

end CharTwoCounterexample

end Matrix
