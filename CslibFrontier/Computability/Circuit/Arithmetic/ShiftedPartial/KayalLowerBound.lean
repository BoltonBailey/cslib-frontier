/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.Basic
public import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.DepthFourBound
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Combinatorics.SetFamily.PairwiseIntersection
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sum-of-powers and characteristic-free depth-four lower bounds via shifted partials

This module proves characteristic-free lower bounds on the shifted partial derivative dimension
`shiftedPartialDim` (using Hasse derivatives `mvHasseDeriv` rather than ordinary iterated partial
derivatives) for multilinear Nisan–Wigderson design polynomials `nwDesignPoly` and instantiates
them with the Reed–Solomon design `Cslib.rsDesign` over `ZMod q`
(`CslibFrontier/Foundations/Combinatorics/Design/ReedSolomon.lean`), following
[KayalSaptharishi2014, §9.2–9.3.2, pp. 27–33] and
[Saptharishi2026Survey, `chap_d4botfanin.tex`]:

1. **Shifted-partial lower bound for design polynomials (`nwDesignPoly_shiftedPartialDim_ge`):**
   isolates design blocks via divided-power Hasse derivatives
   (`mvHasseDeriv_indicator_nwDesignPoly`, analogous to [KayalSaptharishi2014, §9.3.2 Obs. 54,
   p. 32]) and applies pairwise-intersection incidence counting on shifted monomial sets
   ([KayalSaptharishi2014, §9.3.2 Lemma 55, p. 32];
   [Saptharishi2026Survey, `chap_d4botfanin.tex`, Lemma `lem:cm-inc-exc`]).
2. **Sum-of-powers lower bound for `rsDesignPoly` (`kayal_sum_pow_lower_bound`):**
   combines Kayal's sum-of-powers upper bound (`shiftedPartialDim_sum_pow_le`, generalizing
   [KayalSaptharishi2014, §9.2 Lemma 44, p. 28]) with the lower bound for `rsDesignPoly F q d k`
   over any field `F` of arbitrary characteristic (whereas Kayal 2012 proved a sum-of-powers lower
   bound for `∏ X_i` in characteristic `0`).
3. **Explicit depth-four `ΣΠΣΠ^{[t]}` lower bounds** for sums of bounded-fan-in products,
   unbounded-fan-in `SPFormula`s of `productDepth ≤ 2` with syntactic `formalDegree ≤ D` and
   `HasBottomProdFanInLe t` (constraining `productDepth = 1` product gates), and `LaurentSeries`
   border approximations (`nwDesignPoly_sigmaPiSigmaPi_lower_bound`,
   `nwDesignPoly_spFormula_depth4_lower_bound`,
   `nwDesignPoly_border_spFormula_depth4_lower_bound`).
4. **Asymptotic subexponential exact and border depth-four lower bounds** over every field `F` and
   every prime `q ∈ [100 * d, 200 * d]` (which exists for every `d ≥ 1` by Bertrand's postulate)
   (`eventually_two_pow_le_border_spFormula_depth4_nwDesignPoly`,
   `eventually_two_pow_le_spFormula_depth4_nwDesignPoly`).

### Source-to-Lean notes

* `rsDesignPoly F q d k` (`NW_{q, d, k}`) is a degree-`d` multilinear polynomial in `d * q`
  variables indexed over `ZMod q` (prime `q ≥ d`), adapting the `n^2`-variate `𝔽_n` construction
  of [KayalSaptharishi2014, §9.3.2 Def. 53, pp. 31–32].
* In the asymptotic theorems, the design degree parameter
  `k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))` depends on the bottom product fan-in schedule
  `t d`, so the target polynomial `rsDesignPoly F q d k` depends on `t`.
* Choosing the uniform shift parameter `ℓ = t * (d * q)` yields a subexponential lower bound of
  `2 ^ (n ^ δ)` for every `δ < 1 / 2 - ε` whenever `t(d) ≤ C₀ * d ^ (2 * ε)` (i.e.,
  `2 ^ (Ω(d / (t log d)))`, giving `2 ^ (n ^ (1 / 4 - o(1)))` at `t = √d`). This is strictly
  weaker than the `exp(Ω(√d log n))` bound of [KayalSaptharishi2014, §9.3.2 Thms 56–57, pp. 32–33]
  and [Saptharishi2026Survey, `chap_d4botfanin.tex`], which uses the sharper shift parameter
  `ℓ = Θ(n √d / log n)`.

## Main definitions

* `Cslib.Circuits.Arithmetic.nwDesignPoly`: multilinear design polynomial
  `∑ u ∈ U, C (c u) * ∏ i ∈ S u, X i`.
* `Cslib.Circuits.Arithmetic.rsDesignFin`: Reed–Solomon design blocks transported to `Fin (d * q)`.
* `Cslib.Circuits.Arithmetic.rsDesignPoly`: canonical Nisan–Wigderson polynomial `NW_{q, d, k}` in
  `MvPolynomial (Fin (d * q)) F`.

## Main results

* `Cslib.Circuits.Arithmetic.isHomogeneous_nwDesignPoly`,
  `Cslib.Circuits.Arithmetic.totalDegree_nwDesignPoly_le`,
  `Cslib.Circuits.Arithmetic.isHomogeneous_rsDesignPoly`,
  `Cslib.Circuits.Arithmetic.totalDegree_rsDesignPoly_le`: homogeneity and degree of design
  polynomials.
* `Cslib.Circuits.Arithmetic.mvHasseDeriv_indicator_nwDesignPoly`: characteristic-free block
  isolation via divided-power Hasse derivatives.
* `Cslib.Circuits.Arithmetic.nwDesignPoly_shiftedPartialDim_ge`: monomial-distance lower bound
  `m * choose (n + ℓ) n ≤ 2 * Γ_{k, ℓ}(nwDesignPoly S U c)`.
* `Cslib.Circuits.Arithmetic.kayal_sum_pow_lower_bound`: exponential lower bound for sums of powers
  of degree-`≤ t` polynomials computing `rsDesignPoly` over any field `F`.
* `Cslib.Circuits.Arithmetic.nwDesignPoly_sigmaPiSigmaPi_lower_bound`,
  `Cslib.Circuits.Arithmetic.nwDesignPoly_spFormula_depth4_lower_bound`,
  `Cslib.Circuits.Arithmetic.nwDesignPoly_border_spFormula_depth4_lower_bound`: explicit depth-four
  `ΣΠΣΠ^{[t]}` and border lower bounds over any field `F`.
* `Cslib.Circuits.Arithmetic.eventually_two_pow_le_border_spFormula_depth4_nwDesignPoly`,
  `Cslib.Circuits.Arithmetic.eventually_two_pow_le_spFormula_depth4_nwDesignPoly`: asymptotic
  subexponential depth-four lower bounds over any field `F`.

## References

* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994]
* [N. Kayal, R. Saptharishi, *A Selection of Lower Bounds for Arithmetic
  Circuits*][KayalSaptharishi2014]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

open Cslib.ForMathlib.Finset (sq_sum_card_le_card_mul_sum_sum_card_inter)

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib Cslib.Combinatorics.Kakeya
open scoped LaurentSeries

/-! ### 1. Multilinear design polynomials and shifted partial derivative lower bound -/

section NWDesignPoly

/-- Multilinear Nisan–Wigderson design polynomial `∑ u ∈ U, C (c u) * ∏ i ∈ S u, X i`. -/
@[expose] noncomputable def nwDesignPoly {R : Type*} [CommSemiring R] {σ ι : Type*}
    (S : ι → Finset σ) (U : Finset ι) (c : ι → R) : MvPolynomial σ R :=
  ∑ u ∈ U, MvPolynomial.C (c u) * ∏ i ∈ S u, MvPolynomial.X i

private theorem sum_single_one_apply {σ : Type*} [DecidableEq σ] (A : Finset σ) (x : σ) :
    (∑ i ∈ A, Finsupp.single i (1 : ℕ)) x = if x ∈ A then 1 else 0 := by
  simp [sum_apply, Finsupp.single_apply]

/-- When every block `S u` (`u ∈ U`) has cardinality `d`, `nwDesignPoly S U c` is homogeneous
of degree `d`. -/
theorem isHomogeneous_nwDesignPoly {R : Type*} [CommSemiring R] {σ ι : Type*}
    {S : ι → Finset σ} {U : Finset ι} {c : ι → R} {d : ℕ}
    (hS : ∀ u ∈ U, (S u).card = d) : (nwDesignPoly S U c).IsHomogeneous d := by
  classical
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun u hu => by
    rw [MvPolynomial.prod_X_eq_monomial _ (fun x => x), MvPolynomial.C_mul_monomial, mul_one]
    exact MvPolynomial.isHomogeneous_monomial (c u) (by simp [map_sum, hS u hu])

/-- When every block `S u` (`u ∈ U`) has cardinality at most `d`, `nwDesignPoly S U c` has total
degree at most `d`. -/
theorem totalDegree_nwDesignPoly_le {R : Type*} [CommSemiring R] {σ ι : Type*}
    {S : ι → Finset σ} {U : Finset ι} {c : ι → R} {d : ℕ}
    (hS : ∀ u ∈ U, (S u).card ≤ d) : (nwDesignPoly S U c).totalDegree ≤ d := by
  classical
  refine Finset.sum_induction _ (fun p : MvPolynomial σ R => p.totalDegree ≤ d)
    (fun _ _ hp hq => (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq)) (by simp)
    fun u hu => ?_
  rw [MvPolynomial.prod_X_eq_monomial _ (fun x => x), MvPolynomial.C_mul_monomial, mul_one]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans
    (show (∑ i ∈ S u, Finsupp.single i (1 : ℕ)).degree ≤ d by simpa [map_sum] using hS u hu)

private theorem mvHasseDeriv_indicator_prod_X {R : Type*} [CommSemiring R] {σ : Type*}
    [DecidableEq σ] (A B : Finset σ) :
    mvHasseDeriv (∑ i ∈ A, Finsupp.single i 1) (∏ j ∈ B, (MvPolynomial.X j : MvPolynomial σ R)) =
      if A ⊆ B then ∏ j ∈ B \ A, (MvPolynomial.X j : MvPolynomial σ R) else 0 := by
  rw [MvPolynomial.prod_X_eq_monomial _ (fun x => x), mvHasseDeriv_monomial]
  have hsupp : (∑ i ∈ A, Finsupp.single i (1 : ℕ)).support = A := by
    ext x; simp [Finsupp.mem_support_iff, -sum_apply, sum_single_one_apply]
  split_ifs with hAB
  · rw [show (∑ j ∈ B, Finsupp.single j 1) - (∑ i ∈ A, Finsupp.single i 1) =
        ∑ j ∈ B \ A, Finsupp.single j 1 from by
      ext x; simp only [Finsupp.tsub_apply, sum_single_one_apply, Finset.mem_sdiff]
      by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ A <;> simp [hxB, hxA],
      hsupp, Finset.prod_eq_one fun i hi => by simp [-sum_apply, sum_single_one_apply, hi, hAB hi],
      Nat.cast_one, one_mul, MvPolynomial.prod_X_eq_monomial _ (fun x => x)]
  · obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hAB
    rw [hsupp, Finset.prod_eq_zero haA (by simp [-sum_apply, sum_single_one_apply, haA, haB]),
      Nat.cast_zero, zero_mul, MvPolynomial.monomial_zero]

/-- **Block-isolation identity** (characteristic-free version of
[KayalSaptharishi2014, §9.3.2 Obs. 54, p. 32]): for a `(d, s)`-design `S`
(`Cslib.IsDesign S d s`), if `A ⊆ S u` has cardinality `> s`, then
`mvHasseDeriv (∑ i ∈ A, single i 1) (nwDesignPoly S U c)` annihilates every other block `v ≠ u`
and equals `C (c u) * ∏ j ∈ S u \ A, X j` in every characteristic. -/
theorem mvHasseDeriv_indicator_nwDesignPoly {R : Type*} [CommSemiring R] {σ ι : Type*}
    [DecidableEq σ] {S : ι → Finset σ} {U : Finset ι} {c : ι → R} {d s : ℕ}
    (hS : IsDesign S d s) {u : ι} (hu : u ∈ U) {A : Finset σ}
    (hAu : A ⊆ S u) (hAs : s < A.card) :
    mvHasseDeriv (∑ i ∈ A, Finsupp.single i 1) (nwDesignPoly S U c) =
      MvPolynomial.C (c u) * ∏ j ∈ S u \ A, MvPolynomial.X j := by
  classical
  rw [nwDesignPoly, mvHasseDeriv, map_sum (MvPolynomial.shift _), MvPolynomial.coeff_sum,
    Finset.sum_eq_single u]
  · change mvHasseDeriv _ _ = _
    simp only [← MvPolynomial.smul_eq_C_mul, mvHasseDeriv_smul, mvHasseDeriv_indicator_prod_X,
      hAu, ↓reduceIte]
  · intro v _ hvu
    have hnot : ¬ A ⊆ S v := fun hAv =>
      not_lt.mpr ((Finset.card_le_card (Finset.subset_inter hAu hAv)).trans (hS.2 u v hvu.symm)) hAs
    change mvHasseDeriv _ _ = 0
    simp [← MvPolynomial.smul_eq_C_mul, mvHasseDeriv_smul, mvHasseDeriv_indicator_prod_X, hnot]
  · exact fun hnu => (hnu hu).elim

private theorem card_shift_inter_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    {Tu Tv : Finset σ} {ℓ r Δ : ℕ}
    (hTu : Tu.card = r) (hunion : r + Δ ≤ (Tu ∪ Tv).card) :
    let ind : Finset σ → (σ →₀ ℕ) := fun T => ∑ j ∈ T, Finsupp.single j 1
    (((monomialExponentsLe σ ℓ).image (· + ind Tu)) ∩
        ((monomialExponentsLe σ ℓ).image (· + ind Tv))).card ≤
      if Δ ≤ ℓ then Nat.choose (Fintype.card σ + ℓ - Δ) (Fintype.card σ) else 0 := by
  intro ind
  set I := ((monomialExponentsLe σ ℓ).image (· + ind Tu)) ∩
    ((monomialExponentsLe σ ℓ).image (· + ind Tv))
  have hle_ind : ∀ δ ∈ I, ind (Tu ∪ Tv) ≤ δ := fun δ hδ x => by
    obtain ⟨⟨_, _, hδu⟩, ⟨_, _, hδv⟩⟩ :=
      And.imp Finset.mem_image.mp Finset.mem_image.mp (Finset.mem_inter.mp hδ)
    have hxu := (hδu ▸ le_add_self : ind Tu ≤ δ) x
    have hxv := (hδv ▸ le_add_self : ind Tv ≤ δ) x
    by_cases hx₁ : x ∈ Tu <;> by_cases hx₂ : x ∈ Tv <;>
      simp_all [ind, -sum_apply, sum_single_one_apply]
  have hdeg : ∀ δ ∈ I, (δ - ind (Tu ∪ Tv)).degree + Δ ≤ ℓ := fun δ hδ => by
    obtain ⟨βu, hβu, hδu⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hδ).1
    have h1 : (δ - ind (Tu ∪ Tv)).degree + (Tu ∪ Tv).card = δ.degree := by
      simpa [ind, map_sum] using congrArg Finsupp.degree (tsub_add_cancel_of_le (hle_ind δ hδ))
    have h2 : δ.degree = βu.degree + r := by
      simpa [ind, map_sum, hTu] using congrArg Finsupp.degree hδu.symm
    have := mem_monomialExponentsLe.mp hβu
    omega
  split_ifs with hΔ
  · exact (Finset.card_le_card (t := (monomialExponentsLe σ (ℓ - Δ)).image (· + ind (Tu ∪ Tv)))
      fun δ hδ => Finset.mem_image.mpr ⟨δ - ind (Tu ∪ Tv),
        mem_monomialExponentsLe.mpr (Nat.le_sub_of_add_le (hdeg δ hδ)),
        tsub_add_cancel_of_le (hle_ind δ hδ)⟩).trans
      (Finset.card_image_le.trans_eq (by rw [card_monomialExponentsLe, Nat.add_sub_assoc hΔ]))
  · exact (Finset.eq_empty_iff_forall_notMem.mpr fun δ hδ =>
      hΔ (le_trans (Nat.le_add_left Δ _) (hdeg δ hδ))) ▸ Nat.le_refl 0

/-- **Nisan–Wigderson monomial-distance lower bound on `Γ_{k, ℓ}`**
([KayalSaptharishi2014, §9.3.2 Lemma 55, p. 32];
[Saptharishi2026Survey, `chap_d4botfanin.tex`, Lemma `lem:cm-inc-exc`]): for any field `F`, finite
variable type `σ` of cardinality `n`, `(d, s)`-design `S` (`Cslib.IsDesign S d s`), index subset
`U` with `c u ≠ 0` on `U`, `s < k`, `k + s ≤ d`, `Δ = d - k - s`, and `m ≤ U.card` satisfying
`m * choose (n + ℓ - Δ) n ≤ choose (n + ℓ) n` (when `Δ ≤ ℓ`), we have
`m * choose (n + ℓ) n ≤ 2 * shiftedPartialDim F k ℓ (nwDesignPoly S U c)`. -/
theorem nwDesignPoly_shiftedPartialDim_ge {F : Type*} [Field F] {σ ι : Type*} [Fintype σ]
    [DecidableEq σ] {S : ι → Finset σ} {U : Finset ι} {c : ι → F} {d s k ℓ m : ℕ}
    (hS : IsDesign S d s) (hc : ∀ u ∈ U, c u ≠ 0)
    (hsk : s < k) (hks : k + s ≤ d) (hmU : m ≤ U.card)
    (hcond : d - k - s ≤ ℓ →
      m * Nat.choose (Fintype.card σ + ℓ - (d - k - s)) (Fintype.card σ) ≤
        Nat.choose (Fintype.card σ + ℓ) (Fintype.card σ)) :
    m * Nat.choose (Fintype.card σ + ℓ) (Fintype.card σ) ≤
      2 * shiftedPartialDim F k ℓ (nwDesignPoly S U c) := by
  classical
  let n := Fintype.card σ
  let C := Nat.choose (n + ℓ) n
  let B := if d - k - s ≤ ℓ then Nat.choose (n + ℓ - (d - k - s)) n else 0
  obtain ⟨U', hU'U, hU'card⟩ := Finset.exists_subset_card_eq hmU
  choose A hAS hAc using fun u => Finset.exists_subset_card_eq (hS.1 u ▸ by omega : k ≤ (S u).card)
  let T : ι → Finset σ := fun u => S u \ A u
  let M : ι → Finset (σ →₀ ℕ) := fun u =>
    (monomialExponentsLe σ ℓ).image (· + ∑ j ∈ T u, Finsupp.single j 1)
  have hdim_ge : (U'.biUnion M).card ≤ shiftedPartialDim F k ℓ (nwDesignPoly S U c) := by
    let b : U'.biUnion M → shiftedPartialSpace F k ℓ (nwDesignPoly S U c) := fun δ =>
      ⟨MvPolynomial.monomial δ.val 1, by
        obtain ⟨u, hu, hδu⟩ := Finset.mem_biUnion.mp δ.property
        obtain ⟨β, hβB, hβeq⟩ := Finset.mem_image.mp hδu
        have hsp := monomial_mul_mvHasseDeriv_mem_shiftedPartialSpace (nwDesignPoly S U c)
          (k := k) (α := ∑ i ∈ A u, Finsupp.single i 1)
          (by simp [map_sum, hAc u]) (mem_monomialExponentsLe.mp hβB)
        rw [mvHasseDeriv_indicator_nwDesignPoly (R := F) hS (hU'U hu) (hAS u) (hAc u ▸ hsk),
          MvPolynomial.prod_X_eq_monomial _ (fun x => x), ← MvPolynomial.smul_eq_C_mul,
          mul_smul_comm] at hsp
        simpa [← hβeq, smul_smul, inv_mul_cancel₀ (hc u (hU'U hu)),
          MvPolynomial.monomial_mul_monomial] using Submodule.smul_mem _ (c u)⁻¹ hsp⟩
    exact (Fintype.card_coe _).symm.trans_le
      (LinearIndependent.of_comp (shiftedPartialSpace F k ℓ (nwDesignPoly S U c)).subtype
        ((MvPolynomial.basisMonomials σ F).linearIndependent.comp Subtype.val
          Subtype.val_injective) :
        LinearIndependent F b).fintype_card_le_finrank
  have hMcard : ∀ u ∈ U', (M u).card = C := fun _ _ => by
    rw [Finset.card_image_of_injective _ (add_left_injective _), card_monomialExponentsLe]
  have hTcard (u) : (T u).card = d - k := by rw [Finset.card_sdiff_of_subset (hAS u), hS.1 u, hAc u]
  have hdbl : ∑ u ∈ U', ∑ v ∈ U', (M u ∩ M v).card ≤ 2 * (m * C) := by
    have hmB : m * B ≤ C := by dsimp only [B]; split_ifs with hΔ <;> [exact hcond hΔ; simp]
    refine (Finset.sum_le_sum (g := fun _ => C + (m - 1) * B) fun u hu => ?_).trans ?_
    · rw [← Finset.add_sum_erase _ _ hu, Finset.inter_self, hMcard u hu]
      refine Nat.add_le_add_left ((Finset.sum_le_sum (g := fun _ => B) fun v hv => ?_).trans_eq
        (by simp [Finset.card_erase_of_mem hu, hU'card])) C
      have hcap : (T u ∩ T v).card ≤ s := (Finset.card_le_card
        (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)).trans
        (hS.2 u v (Finset.ne_of_mem_erase hv).symm)
      have hcard := Finset.card_union_add_card_inter (T u) (T v)
      rw [hTcard u, hTcard v] at hcard
      exact card_shift_inter_le (hTcard u) (by omega)
    · rw [Finset.sum_const, smul_eq_mul, hU'card]
      nlinarith [Nat.sub_le m 1, Nat.mul_le_mul_left (m - 1) hmB]
  rcases Nat.eq_zero_or_pos (m * C) with h0 | hpos
  · exact h0.trans_le (Nat.zero_le _)
  · have hcs := sq_sum_card_le_card_mul_sum_sum_card_inter U' M
      fun u hu => Finset.subset_biUnion_of_mem M hu
    rw [Finset.sum_congr rfl hMcard, Finset.sum_const, smul_eq_mul, hU'card, sq] at hcs
    exact (Nat.le_of_mul_le_mul_right
      (hcs.trans ((Nat.mul_le_mul_left _ hdbl).trans_eq (by ring))) hpos).trans
      (Nat.mul_le_mul_left 2 hdim_ge)

end NWDesignPoly

/-! ### 2. Canonical Reed–Solomon Nisan–Wigderson polynomial `rsDesignPoly` -/

section RSDesignPoly

/-- The Reed–Solomon design `Cslib.rsDesign q d k` transported to `Fin (d * q)`. -/
@[expose] noncomputable def rsDesignFin (q d k : ℕ) [NeZero q] (c : Fin k → ZMod q) :
    Finset (Fin (d * q)) :=
  (rsDesign q d k c).map
    ((Equiv.prodCongr (Equiv.refl (Fin d)) (ZMod.finEquiv q).symm.toEquiv).trans
      finProdFinEquiv).toEmbedding

theorem isDesign_rsDesignFin {q d k : ℕ} [Fact q.Prime] (hd : d ≤ q) :
    IsDesign (rsDesignFin q d k) d (k - 1) := by
  have hRS := isDesign_rsDesign (q := q) (m := d) (k := k) hd
  refine ⟨fun c => by rw [rsDesignFin, Finset.card_map, hRS.1 c], fun c c' hne => ?_⟩
  rw [rsDesignFin, rsDesignFin, ← Finset.map_inter, Finset.card_map]
  exact hRS.2 c c' hne

/-- The canonical multilinear Nisan–Wigderson polynomial `NW_{q, d, k}` over any commutative
semiring `R` in `d * q` variables, summing the `q ^ k` degree-`d` monomials of
`rsDesignFin q d k` (adapting [KayalSaptharishi2014, §9.3.2 Def. 53, pp. 31–32] to `ZMod q`). -/
@[expose] noncomputable def rsDesignPoly (R : Type*) [CommSemiring R] (q d k : ℕ) [NeZero q] :
    MvPolynomial (Fin (d * q)) R :=
  nwDesignPoly (rsDesignFin q d k) Finset.univ (fun _ => (1 : R))

/-- `rsDesignPoly R q d k` is homogeneous of degree `d` whenever `q` is prime and `d ≤ q`. -/
theorem isHomogeneous_rsDesignPoly {R : Type*} [CommSemiring R] {q d k : ℕ} [Fact q.Prime]
    (hd : d ≤ q) : (rsDesignPoly R q d k).IsHomogeneous d :=
  isHomogeneous_nwDesignPoly fun c _ => (isDesign_rsDesignFin (k := k) hd).1 c

/-- `rsDesignPoly R q d k` has total degree at most `d` whenever `q` is prime and `d ≤ q`. -/
theorem totalDegree_rsDesignPoly_le {R : Type*} [CommSemiring R] {q d k : ℕ} [Fact q.Prime]
    (hd : d ≤ q) : (rsDesignPoly R q d k).totalDegree ≤ d :=
  totalDegree_nwDesignPoly_le fun c _ => ((isDesign_rsDesignFin (k := k) hd).1 c).le

end RSDesignPoly

/-! ### 3. Elementary binomial ratio estimates and explicit depth-four lower bounds -/

section KayalBounds

private theorem multichoose_succ_eq_choose (n a : ℕ) :
    (n + 1).multichoose a = Nat.choose (n + a) n := by
  rw [Nat.multichoose_eq, show n + 1 + a - 1 = n + a by omega,
    ← Nat.choose_symm (Nat.le_add_right n a), Nat.add_sub_cancel_left]

private theorem choose_add_add_mul_pow_le (n ℓ M : ℕ) :
    Nat.choose (n + ℓ + M) n * ℓ ^ M ≤ Nat.choose (n + ℓ) n * (n + ℓ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hstep : Nat.choose (n + ℓ + M + 1) n * ℓ ≤ Nat.choose (n + ℓ + M) n * (n + ℓ) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos (ℓ + M))
      have hid := Nat.multichoose_succ_mul (n + 1) (ℓ + M)
      simp only [multichoose_succ_eq_choose, ← add_assoc] at hid
      rw [mul_right_comm, hid, mul_assoc, mul_assoc]
      exact Nat.mul_le_mul_left _ (by nlinarith)
    rw [← add_assoc, pow_succ, pow_succ', ← mul_assoc, mul_right_comm _ (ℓ ^ M)]
    exact (Nat.mul_le_mul_right _ hstep).trans
      (by simpa only [mul_right_comm, mul_assoc] using Nat.mul_le_mul_right (n + ℓ) ih)

private theorem pow_succ_ge_two_mul {t : ℕ} (ht : 1 ≤ t) : 2 * t ^ t ≤ (t + 1) ^ t := by
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have h := one_add_mul_le_pow (a := (1 : ℝ) / t) (by linarith [div_nonneg zero_le_one htR.le]) t
  rw [mul_one_div_cancel htR.ne', one_add_one_eq_two, one_add_div htR.ne',
    div_pow, le_div_iff₀ (pow_pos htR t)] at h
  exact_mod_cast h

private theorem pow_le_three_mul (t : ℕ) : (t + 1) ^ (t - 1) ≤ 3 * t ^ (t - 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · decide
  have htR : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hdiv : ((t + 1 : ℝ) / t) ^ (t - 1) ≤ 3 :=
    (pow_le_pow_left₀ (by positivity)
      (by rw [add_div, div_self htR.ne', add_comm]; exact Real.add_one_le_exp _) _).trans <|
    (Real.exp_natCast_mul _ _).symm.trans_le <|
    (Real.exp_le_exp.mpr (by
      rw [mul_one_div, div_le_one htR]
      exact_mod_cast Nat.sub_le t 1)).trans (by linarith [Real.exp_one_lt_d9])
  rw [div_pow, div_le_iff₀ (pow_pos htR (t - 1))] at hdiv
  exact_mod_cast hdiv

private theorem rsDesignPoly_gamma_ge_at_tn {F : Type*} [Field F]
    {q d k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) * Nat.choose (d * q + t * (d * q)) (d * q) ≤
      2 * shiftedPartialDim F k (t * (d * q)) (rsDesignPoly F q d k) := by
  let n := d * q
  let Δ := d + 1 - 2 * k
  rw [rsDesignPoly]
  simpa only [Fintype.card_fin, n, Δ] using
    nwDesignPoly_shiftedPartialDim_ge (F := F) (isDesign_rsDesignFin hd)
      (fun _ _ => one_ne_zero) (by omega) (by omega)
      (m := min (q ^ k) (2 ^ (Δ / t)))
      (by
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        exact min_le_left _ _)
      fun hΔle => by
        rw [Fintype.card_fin n]
        rw [show d - k - (k - 1) = Δ by omega] at hΔle ⊢
        have hpow_t :
            2 ^ (Δ / t) * t ^ (t * (Δ / t) + Δ % t) ≤ (t + 1) ^ (t * (Δ / t) + Δ % t) := by
          rw [pow_add, pow_add, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
          exact Nat.mul_le_mul (Nat.pow_le_pow_left (pow_succ_ge_two_mul ht) _)
            (Nat.pow_le_pow_left (Nat.le_succ t) _)
        rw [Nat.div_add_mod] at hpow_t
        have hpow_ge : 2 ^ (Δ / t) * (t * n) ^ Δ ≤ (n + t * n) ^ Δ := by
          rw [show n + t * n = (t + 1) * n by ring, mul_pow (t + 1) n Δ, mul_pow t n Δ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ hpow_t
        have hmc := Nat.multichoose_succ_sub_mul_pow_le n (show Δ ≤ t * n from hΔle)
        rw [multichoose_succ_eq_choose, multichoose_succ_eq_choose,
          ← Nat.add_sub_assoc (show Δ ≤ t * n from hΔle) n, add_comm (t * n) n] at hmc
        have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) (Fact.out : q.Prime).pos
        exact Nat.le_of_mul_le_mul_right
          (((mul_assoc _ _ _).trans_le (Nat.mul_le_mul (min_le_right _ _) hmc)).trans <|
            (by ring : _ = Nat.choose (n + t * n) n * (2 ^ (Δ / t) * (t * n) ^ Δ)).trans_le
              (Nat.mul_le_mul_left _ hpow_ge))
          (Nat.one_le_pow Δ (n + t * n) (by omega))

private theorem choose_tn_shift_le_three_pow {n t k : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    Nat.choose (n + (t * n + k * (t - 1))) n ≤ 3 ^ k * Nat.choose (n + t * n) n := by
  have hpow : (n + t * n) ^ (k * (t - 1)) ≤ 3 ^ k * (t * n) ^ (k * (t - 1)) := by
    rw [show n + t * n = (t + 1) * n by ring, mul_pow, mul_pow, mul_comm k (t - 1),
      pow_mul, pow_mul]
    exact (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (pow_le_three_mul t) k).trans_eq
      (mul_pow _ _ _))).trans_eq (by ring)
  rw [← add_assoc]
  exact Nat.le_of_mul_le_mul_right
    ((choose_add_add_mul_pow_le n (t * n) (k * (t - 1))).trans <|
      (Nat.mul_le_mul_left _ hpow).trans_eq (by ring))
    (Nat.one_le_pow _ _ (Nat.mul_pos ht hn))

private theorem design_lower_bound_of_shiftedPartialDim_le {F : Type*} [Field F]
    {q d k t M : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1)
    (hub : shiftedPartialDim F k (t * (d * q)) (rsDesignPoly F q d k) ≤
      M * Nat.choose (d * q + (t * (d * q) + k * (t - 1))) (d * q)) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * M := by
  let n := d * q
  have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) (Fact.out : q.Prime).pos
  exact Nat.le_of_mul_le_mul_right
    ((rsDesignPoly_gamma_ge_at_tn (F := F) hd ht hk h2k).trans <|
      (Nat.mul_le_mul_left 2 (hub.trans (Nat.mul_le_mul_left _
        (choose_tn_shift_le_three_pow ht hn_pos)))).trans_eq (by ring))
    (Nat.choose_pos (Nat.le_add_right n (t * n)))

/-- **Sum-of-powers lower bound for `rsDesignPoly`**: applying Kayal's shifted-partial
sum-of-powers upper bound (`shiftedPartialDim_sum_pow_le`, generalizing
[KayalSaptharishi2014, §9.2 Lemma 44, p. 28]) to `rsDesignPoly F q d k` over any field `F` of
arbitrary characteristic (unlike Kayal 2012, which studied `∏ X_i` in characteristic `0`), for any
prime `q ≥ d`, `t ≥ 1`, `k ≥ 1`, and `2 * k ≤ d + 1`, any representation
`rsDesignPoly F q d k = ∑ i ∈ s, c i • Q i ^ m i` with `(Q i).totalDegree ≤ t` requires
`min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * s.card`. -/
theorem kayal_sum_pow_lower_bound {F : Type*} [Field F] {ι : Type*}
    {q d k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1)
    (s : Finset ι) (c : ι → F) (Q : ι → MvPolynomial (Fin (d * q)) F) (m : ι → ℕ)
    (hQ : ∀ i ∈ s, (Q i).totalDegree ≤ t)
    (hrep : rsDesignPoly F q d k = ∑ i ∈ s, c i • Q i ^ m i) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * s.card :=
  design_lower_bound_of_shiftedPartialDim_le hd ht hk h2k (by
    have h := shiftedPartialDim_sum_pow_le s c Q m hQ k (t * (d * q))
    rwa [Fintype.card_fin, ← hrep] at h)

/-- **Explicit depth-four `ΣΠΣΠ^{[t]}` lower bound** for sums of bounded-fan-in products over any
field `F` ([KayalSaptharishi2014, §9.2 Cor. 46 & §9.3.2]): if
`rsDesignPoly F q d k = ∑ i ∈ s, c i • (L i).prod` with at most `a` factors of degree `≤ t`, then
`min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * choose a k * s.card`. -/
theorem nwDesignPoly_sigmaPiSigmaPi_lower_bound {F : Type*} [Field F] {ι : Type*}
    {q d a k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (hka : k ≤ a)
    (h2k : 2 * k ≤ d + 1) (s : Finset ι) (c : ι → F) (L : ι → List (MvPolynomial (Fin (d * q)) F))
    (ha : ∀ i ∈ s, (L i).length ≤ a) (hdeg : ∀ i ∈ s, ∀ Q ∈ L i, Q.totalDegree ≤ t)
    (hrep : rsDesignPoly F q d k = ∑ i ∈ s, c i • (L i).prod) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤ 2 * 3 ^ k * Nat.choose a k * s.card :=
  (design_lower_bound_of_shiftedPartialDim_le hd ht hk h2k (by
    have h := shiftedPartialDim_sum_prod_le s c L ha hdeg hka (t * (d * q))
    rwa [Fintype.card_fin, ← hrep] at h)).trans_eq (by ring)

/-- **Explicit border depth-four `ΣΠΣΠ^{[t]}` formula lower bound** over any field `F`: if an
`SPFormula` `C` over `F⸨X⸩` of `productDepth ≤ 2`, bottom product fan-in `≤ t`
(`HasBottomProdFanInLe t`, constraining `productDepth = 1` product gates), and syntactic
`formalDegree ≤ D` border-approximates `rsDesignPoly F q d k`, then
`min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t))` is bounded by
`2 * 3 ^ k * choose (2 * D / (t + 1) + 1) k * C.nodeCount`. -/
theorem nwDesignPoly_border_spFormula_depth4_lower_bound {F : Type*} [Field F]
    {q d D k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1)
    (hka : k ≤ 2 * D / (t + 1) + 1) {C : SPFormula F⸨X⸩ (d * q)}
    (hdepth : SPFormula.productDepth C ≤ 2) (hbot : SPFormula.HasBottomProdFanInLe t C)
    (hdeg : SPFormula.formalDegree C ≤ D)
    (happrox : Approximates (SPFormula.polynomial C) (rsDesignPoly F q d k)) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      2 * 3 ^ k * Nat.choose (2 * D / (t + 1) + 1) k * C.nodeCount :=
  (design_lower_bound_of_shiftedPartialDim_le hd ht hk h2k
    (SPFormula.border_shiftedPartialDim_le ht hdepth hbot hdeg hka happrox)).trans_eq (by ring)

/-- **Explicit exact depth-four `ΣΠΣΠ^{[t]}` formula lower bound** over any field `F`. -/
theorem nwDesignPoly_spFormula_depth4_lower_bound {F : Type*} [Field F]
    {q d D k t : ℕ} [Fact q.Prime] (hd : d ≤ q) (ht : 1 ≤ t) (hk : 1 ≤ k) (h2k : 2 * k ≤ d + 1)
    (hka : k ≤ 2 * D / (t + 1) + 1) {C : SPFormula F (d * q)}
    (hdepth : SPFormula.productDepth C ≤ 2) (hbot : SPFormula.HasBottomProdFanInLe t C)
    (hdeg : SPFormula.formalDegree C ≤ D)
    (hpoly : SPFormula.polynomial C = rsDesignPoly F q d k) :
    min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      2 * 3 ^ k * Nat.choose (2 * D / (t + 1) + 1) k * C.nodeCount :=
  (design_lower_bound_of_shiftedPartialDim_le hd ht hk h2k
    (hpoly ▸ SPFormula.shiftedPartialDim_le_depth4 ht hdepth hbot hdeg hka)).trans_eq (by ring)

end KayalBounds

/-! ### 4. Asymptotic subexponential depth-four lower bounds -/

section Asymptotics

private theorem two_pow_le_of_explicit_depth4_bound {q d k t M : ℕ}
    (hd1 : 1 ≤ d) (hq_lo : 100 * d ≤ q) (ht : 1 ≤ t)
    (hk_def : k = d / (4 * t * (Nat.log 2 (6 * d) + 3))) (hk1 : 1 ≤ k)
    (hlb : min (q ^ k) (2 ^ ((d + 1 - 2 * k) / t)) ≤
      2 * 3 ^ k * Nat.choose (2 * d / (t + 1) + 1) k * M) :
    2 ^ k ≤ M := by
  let L := Nat.log 2 (6 * d) + 1
  have hk_mul : 4 * t * (L + 2) * k ≤ d := by
    rw [hk_def]; exact Nat.mul_div_le d (4 * t * (Nat.log 2 (6 * d) + 3))
  refine Nat.le_of_mul_le_mul_left
    ((by rw [pow_succ]; ring : 2 * (6 * d) ^ k * 2 ^ k = 2 ^ (k + 1) * (6 * d) ^ k).trans_le <|
      (le_min ?_ ?_).trans <| hlb.trans ?_) (by positivity)
  · exact (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega : k + 1 ≤ 4 * k))).trans <|
      (by rw [pow_mul, ← mul_pow] : 2 ^ (4 * k) * (6 * d) ^ k = (2 ^ 4 * (6 * d)) ^ k).trans_le
        (Nat.pow_le_pow_left (by omega) k)
  · have h6dk : (6 * d) ^ k ≤ 2 ^ (k * L) :=
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (b := 2) (by decide) (6 * d)).le k).trans_eq
        (by rw [← pow_mul, mul_comm])
    have hexp : k + 1 + k * L ≤ (d + 1 - 2 * k) / t := (Nat.le_div_iff_mul_le ht).mpr (by
      have : (k + 1 + k * L) * t + 2 * k ≤ 4 * t * (L + 2) * k := by
        nlinarith [Nat.zero_le (k * L * t)]
      omega)
    exact ((Nat.mul_le_mul_left _ h6dk).trans_eq (pow_add 2 _ _).symm).trans
      (Nat.pow_le_pow_right (by decide) hexp)
  · have hdiv := Nat.div_le_of_le_mul (by nlinarith : 2 * d ≤ (t + 1) * d)
    rw [mul_assoc 2 (3 ^ k)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 <|
      (Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_left (by omega : 2 * d / (t + 1) + 1 ≤ 2 * d) k))).trans_eq
        (by rw [← mul_pow]; ring_nf))

private theorem eventually_rpow_le_two_pow_k
    {ε δ C₀ : ℝ} (hε0 : 0 ≤ ε) (hC₀ : 0 < C₀) (hδ0 : 0 < δ) (hδε : δ < 1 / 2 - ε)
    (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_ub : ∀ᶠ d in Filter.atTop, (t d : ℝ) ≤ C₀ * (d : ℝ) ^ (2 * ε)) :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
      1 ≤ d ∧ 1 ≤ k ∧ 2 * k ≤ d + 1 ∧ k ≤ 2 * d / (t d + 1) + 1 ∧
      ∀ q, q ≤ 200 * d → (2 : ℝ) ^ (((d * q : ℕ) : ℝ) ^ δ) ≤ ((2 ^ k : ℕ) : ℝ) := by
  let η : ℝ := (1 / 2 - ε - δ) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  let K : ℝ := 4 * C₀ * (2 * ((6 : ℝ) ^ η / η) + 3)
  have hpow_big :
      ∀ᶠ d : ℕ in Filter.atTop, K * ((200 : ℝ) ^ δ + 2) ≤ (d : ℝ) ^ (1 - 2 * ε - η - 2 * δ) :=
    ((tendsto_rpow_atTop (by dsimp only [η]; linarith)).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  filter_upwards [ht_ub, hpow_big, Filter.eventually_ge_atTop 10] with d htd hMd hd10
  let D_nat := 4 * t d * (Nat.log 2 (6 * d) + 3)
  let k := d / D_nat
  have ht_d := ht1 d
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hD_le : (D_nat : ℝ) ≤ K * (d : ℝ) ^ (2 * ε + η) := by
    have hlog2 : (Nat.log 2 (6 * d) : ℝ) * Real.log 2 ≤ ((6 : ℝ) ^ η / η) * (d : ℝ) ^ η :=
      ((Real.log_pow 2 _).symm.trans_le (Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ _ ≤ 6 * d))).trans <| by
        simpa [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hd_pos.le, mul_div_right_comm] using
          Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 6 * d) hη
    have hlog : ((Nat.log 2 (6 * d) + 3 : ℕ) : ℝ) ≤ (2 * ((6 : ℝ) ^ η / η) + 3) * (d : ℝ) ^ η := by
      push_cast
      nlinarith [Real.log_two_gt_d9,
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ d) hη.le]
    rw [show (D_nat : ℝ) = 4 * (t d : ℝ) * ((Nat.log 2 (6 * d) + 3 : ℕ) : ℝ) by simp [D_nat],
      Real.rpow_add hd_pos]
    exact (by gcongr : _ ≤ 4 * (C₀ * (d : ℝ) ^ (2 * ε)) *
      ((2 * ((6 : ℝ) ^ η / η) + 3) * (d : ℝ) ^ η)).trans_eq (by dsimp only [K]; ring)
  have hmid : ((200 : ℝ) ^ δ + 2) * (d : ℝ) ^ (2 * δ) < (k : ℝ) + 1 := by
    refine lt_of_mul_lt_mul_left (a := K * (d : ℝ) ^ (2 * ε + η)) ?_ (by positivity)
    calc K * (d : ℝ) ^ (2 * ε + η) * (((200 : ℝ) ^ δ + 2) * (d : ℝ) ^ (2 * δ))
        = K * ((200 : ℝ) ^ δ + 2) * ((d : ℝ) ^ (2 * ε + η) * (d : ℝ) ^ (2 * δ)) := by ring
      _ ≤ (d : ℝ) ^ (1 - 2 * ε - η - 2 * δ) * ((d : ℝ) ^ (2 * ε + η) * (d : ℝ) ^ (2 * δ)) := by
          gcongr
      _ = d := by rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos,
          show 1 - 2 * ε - η - 2 * δ + (2 * ε + η + 2 * δ) = 1 by ring, Real.rpow_one]
      _ < (D_nat : ℝ) * ((k : ℝ) + 1) := by
          exact_mod_cast
            (Nat.lt_div_mul_add (a := d) (by positivity : 0 < D_nat)).trans_eq (by ring)
      _ ≤ K * (d : ℝ) ^ (2 * ε + η) * ((k : ℝ) + 1) := by gcongr
  have h200_le_k : (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) + 1 < (k : ℝ) := by
    nlinarith [Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ d) : (1 : ℝ) ≤ d)
      (by linarith : (0 : ℝ) ≤ 2 * δ)]
  have hk4 : 4 * t d * k ≤ d :=
    (Nat.mul_le_mul_right k
      (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ Nat.log 2 (6 * d) + 3))).trans
      (Nat.mul_div_le d D_nat)
  refine ⟨by omega,
    by exact_mod_cast (show (1 : ℝ) ≤ k by
      linarith [show (0 : ℝ) ≤ (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) by positivity]),
    (by nlinarith : 2 * k ≤ d + 1),
    ((Nat.le_div_iff_mul_le (by omega)).mpr
      (by nlinarith : k * (t d + 1) ≤ 2 * d)).trans (Nat.le_succ _),
    fun q hq_hi => ?_⟩
  have h1 : ((d * q : ℕ) : ℝ) ^ δ ≤ (200 : ℝ) ^ δ * (d : ℝ) ^ (2 * δ) := by
    refine (Real.rpow_le_rpow (y := 200 * (d : ℝ) ^ 2) (by positivity)
      (by exact_mod_cast (Nat.mul_le_mul_left d hq_hi).trans_eq (by ring)) hδ0.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (d : ℝ) 2,
      ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat]
  simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat] using
    Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) (show _ ≤ (k : ℝ) by linarith)

/-- **Asymptotic subexponential border depth-four `ΣΠΣΠ^{[t]}` lower bound** over every field `F`:
for any `0 ≤ ε < 1 / 2`, `0 < δ < 1 / 2 - ε`, and bottom product fan-in schedule
`1 ≤ t(d) ≤ C₀ * d ^ (2 * ε)` (covering fixed constant `t` at `ε = 0` and `t(d) ≤ √d` at
`ε = 1 / 4`, `C₀ = 1`), for all sufficiently large `d` and every prime `q ∈ [100 * d, 200 * d]`,
every depth-four `SPFormula` over `F⸨X⸩` in `n = d * q` variables with `HasBottomProdFanInLe (t d)`
and syntactic `formalDegree ≤ d` border-approximating `rsDesignPoly F q d k` (with
`k = d / (4 * t d * (Nat.log 2 (6 * d) + 3))`) satisfies
`(2 : ℝ) ^ ((n : ℝ) ^ δ) ≤ (C.nodeCount : ℝ)`.

Note: this gives `2 ^ (Ω(d / (t log d)))` (`2 ^ (n ^ (1 / 4 - o(1)))` at `t = √d`), which is
strictly weaker than the `exp(Ω(√d log n))` bound of [KayalSaptharishi2014, §9.3.2 Thm. 57, p. 33]
and [Saptharishi2026Survey, `chap_d4botfanin.tex`]. -/
theorem eventually_two_pow_le_border_spFormula_depth4_nwDesignPoly {F : Type*} [Field F]
    {ε δ C₀ : ℝ} (hε0 : 0 ≤ ε) (hC₀ : 0 < C₀) (hδ0 : 0 < δ) (hδε : δ < 1 / 2 - ε)
    (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_ub : ∀ᶠ d in Filter.atTop, (t d : ℝ) ≤ C₀ * (d : ℝ) ^ (2 * ε)) :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
      1 ≤ k ∧
      ∀ (q : ℕ) [Fact q.Prime], 100 * d ≤ q → q ≤ 200 * d →
        ∀ (C : SPFormula F⸨X⸩ (d * q)),
          SPFormula.productDepth C ≤ 2 → SPFormula.HasBottomProdFanInLe (t d) C →
          SPFormula.formalDegree C ≤ d →
          Approximates (SPFormula.polynomial C) (rsDesignPoly F q d k) →
          (2 : ℝ) ^ (((d * q : ℕ) : ℝ) ^ δ) ≤ (C.nodeCount : ℝ) := by
  filter_upwards [eventually_rpow_le_two_pow_k hε0 hC₀ hδ0 hδε t ht1 ht_ub]
    with d ⟨hd1, hk1, h2k, hka, hle⟩
  exact ⟨hk1, fun q _ hq_lo hq_hi C hdepth hbot hdeg happrox => (hle q hq_hi).trans <| by
    exact_mod_cast two_pow_le_of_explicit_depth4_bound hd1 hq_lo (ht1 d) rfl hk1
      (nwDesignPoly_border_spFormula_depth4_lower_bound (by omega) (ht1 d) hk1 h2k hka
        hdepth hbot hdeg happrox)⟩

/-- **Asymptotic subexponential exact depth-four `ΣΠΣΠ^{[t]}` lower bound** over every field `F`
(see `eventually_two_pow_le_border_spFormula_depth4_nwDesignPoly` for parameter conventions and
comparison with [KayalSaptharishi2014, §9.3.2 Thm. 57, p. 33]). -/
theorem eventually_two_pow_le_spFormula_depth4_nwDesignPoly {F : Type*} [Field F]
    {ε δ C₀ : ℝ} (hε0 : 0 ≤ ε) (hC₀ : 0 < C₀) (hδ0 : 0 < δ) (hδε : δ < 1 / 2 - ε)
    (t : ℕ → ℕ) (ht1 : ∀ d, 1 ≤ t d)
    (ht_ub : ∀ᶠ d in Filter.atTop, (t d : ℝ) ≤ C₀ * (d : ℝ) ^ (2 * ε)) :
    ∀ᶠ d in Filter.atTop,
      let k := d / (4 * t d * (Nat.log 2 (6 * d) + 3))
      1 ≤ k ∧
      ∀ (q : ℕ) [Fact q.Prime], 100 * d ≤ q → q ≤ 200 * d →
        ∀ (C : SPFormula F (d * q)),
          SPFormula.productDepth C ≤ 2 → SPFormula.HasBottomProdFanInLe (t d) C →
          SPFormula.formalDegree C ≤ d →
          SPFormula.polynomial C = rsDesignPoly F q d k →
          (2 : ℝ) ^ (((d * q : ℕ) : ℝ) ^ δ) ≤ (C.nodeCount : ℝ) := by
  filter_upwards [eventually_rpow_le_two_pow_k hε0 hC₀ hδ0 hδε t ht1 ht_ub]
    with d ⟨hd1, hk1, h2k, hka, hle⟩
  exact ⟨hk1, fun q _ hq_lo hq_hi C hdepth hbot hdeg hpoly => (hle q hq_hi).trans <| by
    exact_mod_cast two_pow_le_of_explicit_depth4_bound hd1 hq_lo (ht1 d) rfl hk1
      (nwDesignPoly_spFormula_depth4_lower_bound (by omega) (ht1 d) hk1 h2k hka
        hdepth hbot hdeg hpoly)⟩

end Asymptotics

end Cslib.Circuits.Arithmetic
