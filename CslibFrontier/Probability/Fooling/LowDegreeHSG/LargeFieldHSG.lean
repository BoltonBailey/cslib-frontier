/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.HittingSet
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
import CslibFrontier.Foundations.FieldTheory.Finite.Extension
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Probability.Fooling.LowDegreeHSG.F2HSG
import CslibFrontier.Probability.SmallBias.Powering
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree

/-!
# Elementary Large-Field Low-Degree Hitting Set Generator with Almost Optimal Density

This module bridges to `Cslib.Circuits.Arithmetic.IsHittingSet`
(`CslibFrontier/Foundations/Data/MvPolynomial/HittingSet.lean`),
`MvPolynomial.card_filter_eval_eq_zero_mul_card_le`
(`CslibFrontier/Foundations/Data/MvPolynomial/SchwartzZippel.lean`),
`MvPolynomial.shift` (`CslibFrontier/Foundations/Data/MvPolynomial/Shift.lean`), and reuses the
adaptive supermartingale `Cslib.BitString.prob_pos_iterState_le` from
`CslibFrontier/Probability/Fooling/LowDegreeHSG/F2HSG.lean`.

This module gives a self-contained elementary clean-room formalization inspired by
[Yankovitz2026] (using no algebraic-geometry codes) over every finite field `F` with
`d < Fintype.card F` for `n`-variate polynomials `P : MvPolynomial (Fin n) F` of total degree at
most `d`, achieving density `(1 - 2 ^ (-t)) * (1 - d / |F|)` (approaching the Schwartz–Zippel
density barrier `1 - d / |F|` as `t → ∞`, losing the multiplicative factor `1 - 2 ^ (-t)` at finite
`t`) with seed length `largeFieldSeedExp |F| n d t = (4 * q / (q - d) + 1) * (d + t) * (2 * e + 1)`
field elements (`q = |F|`, `e = max 1 ⌈log_q (2n)⌉`) — carrying an explicit
`Θ((d + t) / (1 - d / q))` factor in `q, d, t` while remaining `O_{q, d, t}(log_q n)` in `n`, so
the resulting hitting-set cardinality is polynomial in `n` and strictly beats both `|F| ^ n` and
the trivial interpolation grid `(d + 1) ^ n` for sufficiently large `n`. Only the public ECCC
TR26-267 abstract was consulted; no primary-source theorem or section locators are claimed, and all
definitions, proofs, and constants below are self-contained constructions.

## Source → Lean mapping and scope

Clean-room formalization inspired by [Yankovitz2026] (public abstract only; no primary-source
theorem or section locators are claimed):

* **Schwartz–Zippel `1 - d / |F|` density optimality barrier** →
  `Cslib.Circuits.Arithmetic.exists_largeField_density_le` (for `n ≥ 1`, `d ≤ |F|`, every
  `PMF (Fin n → F)` has nonvanishing probability `≤ 1 - d / |F|` on some nonzero degree-`≤ d`
  polynomial).
* **Elementary trace-powering linear-subspace generator (no AG codes)** →
  `Cslib.Circuits.Arithmetic.largeFieldExtDeg`, `Cslib.Circuits.Arithmetic.largeFieldStepBlock`,
  `Cslib.Circuits.Arithmetic.largeFieldNumDirs`, `Cslib.Circuits.Arithmetic.largeFieldSeedExp`,
  `Cslib.Circuits.Arithmetic.largeFieldLinearGen`,
  `Cslib.Circuits.Arithmetic.largeFieldLinearGen_density_ge`, and
  `Cslib.Circuits.Arithmetic.isHittingSet_image_largeFieldLinearGen` (computable explicit algebraic
  density bound `(1 - (1 / 2) ^ t) * (1 - d / |F|)` and direct `IsHittingSet` theorem over any
  caller-supplied extension `K / F` with `2 * n ≤ |K|` and nonzero `τ : K →ₗ[F] F`).
* **Noncomputable finite-field HSG wrapper, canonical `IsHittingSet` bridge, and sub-exponential
  cardinality win** →
  `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHSG`,
  `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHSG_density_ge`,
  `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHittingSet`,
  `Cslib.Circuits.Arithmetic.card_largeFieldLowDegreeHittingSet_le`,
  `Cslib.Circuits.Arithmetic.isHittingSet_largeFieldLowDegreeHittingSet`, and
  `Cslib.Circuits.Arithmetic.exists_n_largeField_beats_pow`.
* **Modeling choices and scope limits:** Requires the large-field condition `d < Fintype.card F`.
  `largeFieldLinearGen` is a computable explicit algebraic formula over any caller-supplied finite
  extension `K / F` (`2 * n ≤ |K|`) and nonzero `τ : K →ₗ[F] F`, certified directly by
  `largeFieldLinearGen_density_ge` and `isHittingSet_image_largeFieldLinearGen`. By contrast,
  `largeFieldLowDegreeHSG` and `largeFieldLowDegreeHittingSet` are `noncomputable` wrappers
  instantiating `largeFieldLinearGen` on `Fin (largeFieldSeedExp |F| n d t) → F` via
  `Classical.choose` on `Cslib.exists_finField_extension` / `exists_nonzero_linearForm` and
  `Fintype.equivOfCardEq`, rather than computable explicit generators on raw `F`-seeds.
  Machine-level `ComputableInPolyTime` / `WordRAM` evaluation complexity is not certified here. The
  proved density `(1 - 2 ^ (-t)) * (1 - d / |F|)` is trivial (`= 0`) at `t = 0` and nontrivial
  (strictly positive) only for `t ≥ 1` (approaching the Schwartz–Zippel bound `1 - d / |F|` as
  `t → ∞`, instantiated at `t = 1` in `isHittingSet_image_largeFieldLinearGen` and
  `largeFieldLowDegreeHittingSet`), and the seed length `largeFieldSeedExp q n d t` carries the
  explicit `(4 * q / (q - d) + 1) * (d + t)` factor (scaling as `(d + t) / (1 - d / q)`).

## Mathematical overview

1. **Schwartz–Zippel `1 - d / |F|` optimality barrier** (`exists_largeField_density_le`): for
   every `n ≥ 1`, `d ≤ |F|`, and distribution `D : PMF (Fin n → F)`, averaging over monic degree-`d`
   univariate products `∏ c ∈ S, (X 0 - C c)` yields a nonzero polynomial of total degree `≤ d`
   whose nonvanishing probability under `D` is at most `1 - d / |F|`.
2. **Shift expansion and Frobenius-root directional derivative drop** (`mvDiffDir`,
   `totalDegree_mvDiffDir_lt`, `tracePowering_prob_mvDiffDir_ne_zero`): over a degree-`e` finite
   extension `K / F` (`|K| = |F| ^ e ≥ 2 * n`) with a nonzero `F`-linear functional `τ : K →ₗ[F] F`,
   define trace-powering vectors `w (u, v)_i = τ (v * u ^ i)`. For any nonconstant `P` of total
   degree `r ≤ d < |F|`, extracting the largest power `p ^ t` of `char F` dividing all top-degree
   exponents produces a univariate coefficient polynomial of exact degree `p ^ t ≤ d < |F|`
   vanishing at `0`, whose leading coefficient is a `p ^ t`-th power of a nonzero `F`-linear form.
   Scaling `v` by `Fˣ` gives `Pr_{(u, v)}[mvDiffDir (w u v) P ≠ 0] ≥ (1 - d / |F|) / 2`.
3. **Iterative linear-subspace HSG and `IsHittingSet` bridge** (`largeFieldLinearGen`,
   `largeFieldLinearGen_density_ge`, `isHittingSet_image_largeFieldLinearGen`,
   `largeFieldLowDegreeHSG`, `largeFieldLowDegreeHSG_density_ge`,
   `largeFieldLowDegreeHittingSet`, `card_largeFieldLowDegreeHittingSet_le`,
   `isHittingSet_largeFieldLowDegreeHittingSet`, `exists_n_largeField_beats_pow`): combining the
   single-step drop with `Cslib.BitString.prob_pos_iterState_le` (`C = 2`), an alternating-sum
   subspace nonvanishing invariant, and `MvPolynomial.card_filter_eval_eq_zero_mul_card_le` yields
   density `≥ (1 - 2 ^ (-t)) * (1 - d / |F|)` with `largeFieldSeedExp q n d t` field elements of
   seed, directly realizing `Cslib.Circuits.Arithmetic.IsHittingSet` with strictly sub-exponential
   (polynomial in `n`) cardinality.

## Main definitions

* `Cslib.Circuits.Arithmetic.largeFieldExtDeg`: extension degree `max 1 (Nat.clog q (2 * n))`.
* `Cslib.Circuits.Arithmetic.largeFieldStepBlock`: block length `4 * q / (q - d) + 1` in the
  large-field regime `d < q`.
* `Cslib.Circuits.Arithmetic.largeFieldNumDirs`: number of trace-powering directions
  `largeFieldStepBlock q d * (d + t)`.
* `Cslib.Circuits.Arithmetic.largeFieldSeedExp`: total seed length in field elements
  `largeFieldNumDirs q d t * (2 * largeFieldExtDeg q n + 1)`.
* `Cslib.Circuits.Arithmetic.largeFieldLinearGen`: linear-subspace trace-powering generator.
* `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHSG`: named `noncomputable` large-field HSG on
  `Fin (largeFieldSeedExp |F| n d t) → F` instantiating `largeFieldLinearGen`.
* `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHittingSet`: `noncomputable` finite hitting set
  obtained as the image of `largeFieldLowDegreeHSG F n d 1`.

## Main results

* `Cslib.Circuits.Arithmetic.exists_largeField_density_le`: exact `1 - d / |F|` optimality barrier
  over any finite field `F`.
* `Cslib.Circuits.Arithmetic.largeFieldLinearGen_density_ge`: explicit density lower bound for
  `largeFieldLinearGen` over any caller-supplied extension `K / F` with `2 * n ≤ |K|` and nonzero
  `τ : K →ₗ[F] F`.
* `Cslib.Circuits.Arithmetic.isHittingSet_image_largeFieldLinearGen`: direct `IsHittingSet` theorem
  for `Finset.univ.image (largeFieldLinearGen τ)` at `t = 1` over any caller-supplied extension
  `K / F` with `2 * n ≤ |K|`, `τ ≠ 0`, and `d < |F|`.
* `Cslib.Circuits.Arithmetic.largeFieldLowDegreeHSG_density_ge`: density lower bound
  `(1 - (1 / 2) ^ t) * (1 - d / |F|)` on the `noncomputable` wrapper
  `largeFieldLowDegreeHSG F n d t` over every finite field `F` with `d < |F|` and seed length
  `largeFieldSeedExp (Fintype.card F) n d t`.
* `Cslib.Circuits.Arithmetic.card_largeFieldLowDegreeHittingSet_le` and
  `Cslib.Circuits.Arithmetic.isHittingSet_largeFieldLowDegreeHittingSet`: cardinality bound and
  direct bridge to `Cslib.Circuits.Arithmetic.IsHittingSet` on `largeFieldLowDegreeHittingSet`.
* `Cslib.Circuits.Arithmetic.exists_n_largeField_beats_pow`: for every `q ≥ 2`, `d < q`, and base
  `B ≥ 2` (in particular `B = d + 1` and `B = q`), the hitting-set cardinality
  `q ^ largeFieldSeedExp q n d t` strictly beats `B ^ n` for all sufficiently large `n`.

## References

* [T. Yankovitz, *Hitting Set Generators for low-degree `𝔽₂`-polynomials with almost optimal
  density*, ECCC TR26-267 (2026)][Yankovitz2026]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

/-! ### Section 1: Explicit Seed-Length Parameters and Linear-Subspace Generator -/

/-- Finite-field extension degree `e = max 1 ⌈log_q (2n)⌉` ensuring `|K| = q ^ e ≥ 2n`. -/
@[expose] def largeFieldExtDeg (q n : ℕ) : ℕ :=
  max 1 (Nat.clog q (2 * n))

/-- Number of independent steps per halving of the supermartingale failure probability,
`4 * q / (q - d) + 1` in the intended large-field regime `d < q` (when `q ≤ d`, truncated `ℕ`
subtraction yields `q - d = 0` and this block formula is outside its regime). -/
@[expose] def largeFieldStepBlock (q d : ℕ) : ℕ :=
  4 * q / (q - d) + 1

/-- Total number of trace-powering directions `k = largeFieldStepBlock q d * (d + t)`. -/
@[expose] def largeFieldNumDirs (q d t : ℕ) : ℕ :=
  largeFieldStepBlock q d * (d + t)

/-- Total seed length measured in `F`-elements: `k * (2 * e + 1)`. The generator outputs points in
`Fin n → F` from a seed space of cardinality `|F| ^ largeFieldSeedExp |F| n d t`. -/
@[expose] def largeFieldSeedExp (q n d t : ℕ) : ℕ :=
  largeFieldNumDirs q d t * (2 * largeFieldExtDeg q n + 1)

/-- Elementary trace-powering linear-subspace generator over an `F`-algebra `K` with `F`-linear
functional `τ : K →ₗ[F] F`: given `k` pairs `(u_j, v_j) ∈ K × K` and scalars `y ∈ F ^ k`, outputs
the vector `i ↦ ∑ j, y_j * τ (v_j * u_j ^ i)`. -/
@[expose] def largeFieldLinearGen {F K : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
    {n k : ℕ} (τ : K →ₗ[F] F) (p : (Fin k → K × K) × (Fin k → F)) : Fin n → F :=
  fun i => ∑ j : Fin k, p.2 j * τ ((p.1 j).2 * (p.1 j).1 ^ i.val)

/-! ### Section 2: Schwartz–Zippel `1 - d / |F|` Optimality Barrier -/

private theorem card_mul_choose_sub_one (q d : ℕ) (hdq : d ≤ q) :
    q * (q - 1).choose d = (q - d) * q.choose d := by
  rcases eq_or_lt_of_le hdq with rfl | hlt
  · cases d <;> simp
  · rw [← Nat.choose_symm (show d ≤ q - 1 by omega), ← Nat.choose_symm hdq,
      show q - 1 - d = q - d - 1 by omega]
    have h := Nat.add_one_mul_choose_eq (q - 1) (q - d - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega),
      mul_comm _ (q - d)] at h

/-- **Schwartz–Zippel optimality barrier over any finite field `F`**: for every `n ≥ 1`,
`d ≤ |F|`, and distribution `D : PMF (Fin n → F)`, there exists a nonzero polynomial
`P : MvPolynomial (Fin n) F` of total degree at most `d` whose nonvanishing probability under `D`
is at most `1 - d / |F|`. Thus no hitting set generator over `F` can exceed density `1 - d / |F|`
simultaneously on all nonzero degree-`≤ d` polynomials. -/
theorem exists_largeField_density_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hn : 1 ≤ n) (hd : d ≤ Fintype.card F) (D : PMF (Fin n → F)) :
    ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧ P ≠ 0 ∧
      (∑ x : Fin n → F, if MvPolynomial.eval x P ≠ 0 then (D x).toReal else 0) ≤
        1 - (d : ℝ) / Fintype.card F := by
  classical
  let q := Fintype.card F
  let i0 : Fin n := ⟨0, hn⟩
  let polyOf : Finset F → MvPolynomial (Fin n) F :=
    fun S => ∏ c ∈ S, (MvPolynomial.X i0 - MvPolynomial.C c)
  have hdeg : ∀ S : Finset F, (polyOf S).totalDegree ≤ S.card := fun S => by total_degree
  have hne : ∀ S : Finset F, polyOf S ≠ 0 := by
    intro S
    refine Finset.prod_ne_zero_iff.2 fun c _ h0 => ?_
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin n => c + 1)) h0
    simp at hev
  have heval_iff : ∀ (S : Finset F) (x : Fin n → F),
      MvPolynomial.eval x (polyOf S) ≠ 0 ↔ x i0 ∉ S := by
    intro S x
    simp only [polyOf, map_prod, map_sub, eval_X, eval_C, Finset.prod_ne_zero_iff, sub_ne_zero]
    constructor
    · intro h hmem; exact h (x i0) hmem rfl
    · intro h c hc hxc; exact h (hxc ▸ hc)
  -- Sum the nonvanishing probability over all `S ∈ univ.powersetCard d`.
  let fam : Finset (Finset F) := (univ : Finset F).powersetCard d
  have hfam_card : fam.card = q.choose d := by
    simp [fam, q]
  have hfam_pos : (0 : ℝ) < (fam.card : ℝ) := by
    rw [hfam_card]
    exact_mod_cast Nat.choose_pos hd
  have hcount : ∀ a : F,
      #{S ∈ fam | a ∉ S} = (q - 1).choose d := by
    intro a
    have hfilt : fam.filter (fun S => a ∉ S) = (univ.erase a).powersetCard d := by
      ext S
      simp only [fam, mem_filter, mem_powersetCard, subset_univ, true_and, subset_erase]
      exact and_comm
    rw [hfilt, card_powersetCard, card_erase_of_mem (mem_univ a), card_univ]
  have hsum_eq : (∑ S ∈ fam, ∑ x : Fin n → F,
      if MvPolynomial.eval x (polyOf S) ≠ 0 then (D x).toReal else 0) =
      ((q - 1).choose d : ℝ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin n → F,
        (∑ S ∈ fam, if MvPolynomial.eval x (polyOf S) ≠ 0 then (D x).toReal else 0) =
          ((q - 1).choose d : ℝ) * (D x).toReal := by
      intro x
      have hcongr : ∀ S ∈ fam,
          (if MvPolynomial.eval x (polyOf S) ≠ 0 then (D x).toReal else 0) =
            if x i0 ∉ S then (D x).toReal else 0 :=
        fun S _ => if_congr (heval_iff S x) rfl rfl
      rw [sum_congr rfl hcongr, ← sum_filter, sum_const, nsmul_eq_mul, hcount (x i0)]
    rw [sum_congr rfl fun x _ => hinner x, ← mul_sum, Cslib.Probability.PMF.sum_toReal D,
      mul_one]
  -- By averaging, some `S ∈ fam` achieves density `≤ (q - 1).choose d / q.choose d = 1 - d / q`.
  have havg : ((q - 1).choose d : ℝ) / (fam.card : ℝ) = 1 - (d : ℝ) / q := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 Fintype.card_pos
    have hrel : (q : ℝ) * ((q - 1).choose d : ℝ) = ((q - d : ℕ) : ℝ) * (q.choose d : ℝ) := by
      exact_mod_cast card_mul_choose_sub_one q d hd
    have hsub : ((q - d : ℕ) : ℝ) = (q : ℝ) - (d : ℝ) := Nat.cast_sub hd
    rw [hsub] at hrel
    rw [hfam_card]
    have hch_pos : (0 : ℝ) < (q.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
    field_simp [hq_pos.ne', hch_pos.ne']
    linarith
  by_contra hall
  push Not at hall
  have hgt : ∀ S ∈ fam, 1 - (d : ℝ) / q <
      ∑ x : Fin n → F, if MvPolynomial.eval x (polyOf S) ≠ 0 then (D x).toReal else 0 := by
    intro S hS
    have hcardS : S.card = d := (mem_powersetCard.1 hS).2
    exact hall (polyOf S) (hcardS ▸ hdeg S) (hne S)
  have hfam_ne : fam.Nonempty := Finset.card_pos.1 (by rw [hfam_card]; exact Nat.choose_pos hd)
  have hsum_gt : (fam.card : ℝ) * (1 - (d : ℝ) / q) <
      ∑ S ∈ fam, ∑ x : Fin n → F,
        if MvPolynomial.eval x (polyOf S) ≠ 0 then (D x).toReal else 0 := by
    calc (fam.card : ℝ) * (1 - (d : ℝ) / q)
        = ∑ _S ∈ fam, (1 - (d : ℝ) / q) := by rw [sum_const, nsmul_eq_mul]
      _ < _ := Finset.sum_lt_sum_of_nonempty hfam_ne hgt
  rw [hsum_eq, ← havg, mul_div_cancel₀ _ hfam_pos.ne'] at hsum_gt
  exact lt_irrefl _ hsum_gt

/-! ### Section 3: Finite Field Extensions and Nonzero `F`-Linear Functionals -/

private theorem exists_nonzero_linearForm (F K : Type*) [Field F] [Field K] [Algebra F K] :
    ∃ τ : K →ₗ[F] F, τ ≠ 0 := by
  let b := Module.Basis.ofVectorSpace F K
  have h1 : b.repr (1 : K) ≠ 0 :=
    fun h => one_ne_zero (b.repr.injective (h.trans (map_zero _).symm))
  have hex : ∃ i, b.repr (1 : K) i ≠ 0 := by
    by_contra h
    push Not at h
    exact h1 (Finsupp.ext h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨b.coord i, fun h0 => hi ?_⟩
  have := congrArg (fun f : K →ₗ[F] F => f (1 : K)) h0
  simpa using this

private theorem card_filter_linearForm_mul_ne_zero {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {τ : K →ₗ[F] F} (hτ : τ ≠ 0) {z : K} (hz : z ≠ 0) :
    #{v : K | τ (v * z) ≠ 0} * Fintype.card F = (Fintype.card F - 1) * Fintype.card K := by
  classical
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : K, τ v₀ ≠ 0 := by
    by_contra h; push Not at h; exact hτ (LinearMap.ext h)
  let φ : K →ₗ[F] F :=
    { toFun := fun v => τ (v * z)
      map_add' := fun x y => by rw [add_mul, map_add]
      map_smul' := fun c x => by
        rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def, map_smul, RingHom.id_apply] }
  have hsurj : Function.Surjective φ := by
    intro c
    refine ⟨(c * (τ v₀)⁻¹) • (v₀ * z⁻¹), ?_⟩
    change τ (((c * (τ v₀)⁻¹) • (v₀ * z⁻¹)) * z) = c
    rw [smul_mul_assoc, map_smul, inv_mul_cancel_right₀ hz, smul_eq_mul, inv_mul_cancel_right₀ hv₀]
  have htotal : Fintype.card K = Fintype.card F * #{v : K | φ v = 0} := by
    rw [mul_comm, AddMonoidHom.card_filter_eq_mul_card_of_surjective φ hsurj 0]
  have hsplit : #{v : K | φ v = 0} + #{v : K | φ v ≠ 0} = Fintype.card K := by
    simpa only [card_univ] using
      card_filter_add_card_filter_not (s := (univ : Finset K)) (p := fun v => φ v = 0)
  have h1 : #{v : K | φ v ≠ 0} * Fintype.card F + Fintype.card K =
      (Fintype.card F - 1) * Fintype.card K + Fintype.card K := by
    rw [← add_one_mul, Nat.sub_add_cancel (show 1 ≤ Fintype.card F from Fintype.card_pos),
      ← hsplit, mul_add, ← htotal, mul_comm (Fintype.card F), add_comm, hsplit]
  exact Nat.add_right_cancel h1

/-! ### Section 4: Shift Coefficient Formula and Directional Derivative Degree Drop -/

private theorem coeff_prod_sum_X_pow {n : ℕ} {A : Type*} [CommSemiring A]
    (s : Finset (Fin n)) (α : Fin n → ℕ) (f : Fin n → ℕ → A) (m : Fin n →₀ ℕ) :
    (∏ i ∈ s, ∑ k ∈ Finset.range (α i + 1),
        MvPolynomial.monomial (Finsupp.single i k) (f i k)).coeff m =
      if (∀ i ∈ s, m i ≤ α i) ∧ (∀ i ∉ s, m i = 0) then
        ∏ i ∈ s, f i (m i)
      else 0 := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simp only [prod_empty, notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
      not_false_eq_true, forall_const, MvPolynomial.coeff_one]
    exact if_congr (by simp [Finsupp.ext_iff, eq_comm]) rfl rfl
  | insert j s hj ih =>
    rw [prod_insert hj, Finset.sum_mul, MvPolynomial.coeff_sum]
    let Ps : MvPolynomial (Fin n) A :=
      ∏ i ∈ s, ∑ k ∈ Finset.range (α i + 1), MvPolynomial.monomial (Finsupp.single i k) (f i k)
    have hiff (k : ℕ) :
        (Finsupp.single j k ≤ m ∧ (∀ i ∈ s, (m - Finsupp.single j k) i ≤ α i) ∧
          (∀ i ∉ s, (m - Finsupp.single j k) i = 0)) ↔
        (k = m j ∧ (∀ i ∈ s, m i ≤ α i) ∧ (∀ i ∉ insert j s, m i = 0)) := by
      simp only [Finsupp.single_le_iff, Finsupp.tsub_apply, Finsupp.single_apply]
      constructor
      · rintro ⟨hk, h1, h2⟩
        have hmj : m j - k = 0 := by simpa using h2 j hj
        refine ⟨by omega, fun i hi => ?_, fun i hi => ?_⟩
        · have hij : j ≠ i := fun h => hj (h ▸ hi)
          simpa [hij.symm] using h1 i hi
        · simp only [mem_insert, not_or] at hi
          simpa [hi.1] using h2 i hi.2
      · rintro ⟨rfl, h1, h2⟩
        refine ⟨le_rfl, fun i hi => ?_, fun i hi => ?_⟩
        · have hij : j ≠ i := fun h => hj (h ▸ hi)
          simpa [hij.symm] using h1 i hi
        · by_cases hij : j = i
          · subst hij
            simp
          · simpa [Ne.symm hij] using h2 i (by simp [Ne.symm hij, hi])
    have hterm (k : ℕ) :
        (MvPolynomial.monomial (Finsupp.single j k) (f j k) * Ps).coeff m =
          if k = m j then
            if (∀ i ∈ s, m i ≤ α i) ∧ (∀ i ∉ insert j s, m i = 0) then
              f j (m j) * ∏ i ∈ s, f i (m i)
            else 0
          else 0 := by
      rw [MvPolynomial.coeff_monomial_mul']
      by_cases hcond : k = m j ∧ (∀ i ∈ s, m i ≤ α i) ∧ (∀ i ∉ insert j s, m i = 0)
      · obtain ⟨hle, h1, h2⟩ := (hiff k).2 hcond
        rw [ite_eq_left hle, ih, ite_eq_left ⟨h1, h2⟩, ite_eq_left hcond.1, ite_eq_left hcond.2,
          hcond.1]
        congr 1
        refine prod_congr rfl fun i hi => ?_
        have hij : j ≠ i := fun h => hj (h ▸ hi)
        simp [Finsupp.tsub_apply, hij]
      · have hrhs :
            (if k = m j then
              if (∀ i ∈ s, m i ≤ α i) ∧ (∀ i ∉ insert j s, m i = 0) then
                f j (m j) * ∏ i ∈ s, f i (m i)
              else 0
            else 0) = 0 := by
          split_ifs with h1 h2
          · exact absurd ⟨h1, h2⟩ hcond
          · rfl
          · rfl
        rw [hrhs]
        by_cases hle : Finsupp.single j k ≤ m
        · rw [ite_eq_left hle, ih, ite_eq_right (fun h => hcond ((hiff k).1 ⟨hle, h⟩)), mul_zero]
        · rw [ite_eq_right hle]
    rw [sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq']
    by_cases hfull : (∀ i ∈ insert j s, m i ≤ α i) ∧ (∀ i ∉ insert j s, m i = 0)
    · have hmj : m j ∈ Finset.range (α j + 1) :=
        Finset.mem_range.2 (Nat.lt_succ_of_le (hfull.1 j (mem_insert_self j s)))
      rw [ite_eq_left hmj, ite_eq_left ⟨fun i hi => hfull.1 i (mem_insert_of_mem hi), hfull.2⟩,
        ite_eq_left hfull, prod_insert hj]
    · rw [ite_eq_right hfull]
      split_ifs with hmj hrest
      · exfalso
        apply hfull
        refine ⟨fun i hi => ?_, hrest.2⟩
        rcases mem_insert.1 hi with rfl | hi'
        · exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hmj)
        · exact hrest.1 i hi'
      · rfl
      · rfl

private theorem coeff_shift_monomial {n : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (a : Fin n → A) (α : Fin n →₀ ℕ) (c : R) (m : Fin n →₀ ℕ) :
    (MvPolynomial.shift a (MvPolynomial.monomial α c)).coeff m =
      if ∀ i, m i ≤ α i then
        algebraMap R A c * ∏ i : Fin n, (((α i).choose (m i) : A) * a i ^ (α i - m i))
      else 0 := by
  have hmon : MvPolynomial.monomial α c =
      MvPolynomial.C c * ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (α i) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hmon, map_mul, map_prod, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_apply, MvPolynomial.coeff_C_mul]
  have hfac : ∀ i : Fin n,
      MvPolynomial.shift a ((MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (α i)) =
        ∑ k ∈ Finset.range (α i + 1),
          MvPolynomial.monomial (Finsupp.single i k)
            (((α i).choose k : A) * a i ^ (α i - k)) := by
    intro i
    rw [map_pow, MvPolynomial.shift_X, add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [← MvPolynomial.C_pow, ← MvPolynomial.C_eq_natCast, MvPolynomial.X_pow_eq_monomial,
      mul_assoc, ← map_mul, mul_comm (a i ^ _), ← MvPolynomial.monomial_zero',
      MvPolynomial.monomial_mul_monomial, add_zero, one_mul]
  rw [prod_congr rfl fun i _ => hfac i]
  have hprod := coeff_prod_sum_X_pow (univ : Finset (Fin n)) (fun i => α i)
    (fun i k => ((α i).choose k : A) * a i ^ (α i - k)) m
  rw [hprod]
  by_cases hle : ∀ i, m i ≤ α i
  · rw [ite_eq_left ⟨fun i _ => hle i, fun i hi => absurd (mem_univ i) hi⟩, ite_eq_left hle]
  · rw [ite_eq_right (fun h => hle fun i => h.1 i (mem_univ i)), ite_eq_right hle, mul_zero]

private theorem coeff_shift_eq_sum {n : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (a : Fin n → A) (P : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) :
    (MvPolynomial.shift a P).coeff m =
      ∑ α ∈ P.support, if ∀ i, m i ≤ α i then
        algebraMap R A (P.coeff α) *
          ∏ i : Fin n, (((α i).choose (m i) : A) * a i ^ (α i - m i))
      else 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  exact sum_congr rfl fun α _ => coeff_shift_monomial a α (P.coeff α) m

/-- Directional discrete derivative `Δ_a P = shift a P - P` over a commutative ring. -/
private noncomputable def mvDiffDir {n : ℕ} {F : Type*} [CommRing F] (a : Fin n → F)
    (P : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  MvPolynomial.shift a P - P

private theorem eval_mvDiffDir {n : ℕ} {F : Type*} [CommRing F] (a x : Fin n → F)
    (P : MvPolynomial (Fin n) F) :
    MvPolynomial.eval x (mvDiffDir a P) =
      MvPolynomial.eval (fun i => x i + a i) P - MvPolynomial.eval x P := by
  simp only [mvDiffDir, map_sub, MvPolynomial.eval_shift]

private theorem coeff_shift_eq_self_of_totalDegree_le {n : ℕ} {F : Type*} [CommRing F]
    (a : Fin n → F) (P : MvPolynomial (Fin n) F) (m : Fin n →₀ ℕ)
    (hm : P.totalDegree ≤ m.sum fun _ e => e) :
    (MvPolynomial.shift a P).coeff m = P.coeff m := by
  classical
  rw [coeff_shift_eq_sum]
  have hterm : ∀ α ∈ P.support,
      (if ∀ i, m i ≤ α i then
        algebraMap F F (P.coeff α) *
          ∏ i : Fin n, (((α i).choose (m i) : F) * a i ^ (α i - m i))
      else 0) = if α = m then P.coeff m else 0 := by
    intro α hα
    have hα_le : (α.sum fun _ e => e) ≤ m.sum fun _ e => e :=
      (MvPolynomial.le_totalDegree hα).trans hm
    have hsum_α : (α.sum fun _ e => e) = ∑ i : Fin n, α i :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    have hsum_m : (m.sum fun _ e => e) = ∑ i : Fin n, m i :=
      Finsupp.sum_fintype _ _ (fun _ => rfl)
    by_cases hle : ∀ i, m i ≤ α i
    · have heq_coord : ∀ i : Fin n, m i = α i := by
        have hsum_eq : ∑ i : Fin n, m i = ∑ i : Fin n, α i :=
          le_antisymm (sum_le_sum fun i _ => hle i) (by linarith)
        intro i
        by_contra hne
        have hlt : m i < α i := lt_of_le_of_ne (hle i) hne
        have hstrict := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, mem_univ i, hlt⟩
        omega
      have hαm : α = m := Finsupp.ext fun i => (heq_coord i).symm
      subst hαm
      simp [Nat.choose_self]
    · have hne : α ≠ m := fun h => hle (fun i => by rw [h])
      rw [ite_eq_right hle, ite_eq_right hne]
  rw [sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hm_mem
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 hm_mem).symm

private theorem totalDegree_mvDiffDir_le {n : ℕ} {F : Type*} [CommRing F]
    (a : Fin n → F) (P : MvPolynomial (Fin n) F) :
    (mvDiffDir a P).totalDegree ≤ P.totalDegree - 1 := by
  change (mvDiffDir a P).support.sup (fun s => s.sum fun _ e => e) ≤ P.totalDegree - 1
  refine Finset.sup_le fun m hm => ?_
  by_contra hgt
  have hge : P.totalDegree ≤ m.sum fun _ e => e := by omega
  have hc : (mvDiffDir a P).coeff m = 0 := by
    simp only [mvDiffDir, AddMonoidAlgebra.coeff_sub_apply,
      coeff_shift_eq_self_of_totalDegree_le a P m hge, sub_self]
  exact MvPolynomial.mem_support_iff.1 hm hc

private theorem totalDegree_mvDiffDir_lt {n : ℕ} {F : Type*} [CommRing F]
    (a : Fin n → F) {P : MvPolynomial (Fin n) F} (hpos : 0 < P.totalDegree) :
    (mvDiffDir a P).totalDegree < P.totalDegree :=
  lt_of_le_of_lt (totalDegree_mvDiffDir_le a P) (Nat.sub_lt hpos zero_lt_one)

/-- Explicit `F[X]` expansion of the `m`-th coefficient of `shift (X • w) P - P`. -/
private theorem coeff_shift_scale_X {n : ℕ} {F : Type*} [CommRing F]
    (w : Fin n → F) (P : MvPolynomial (Fin n) F) (m : Fin n →₀ ℕ) :
    (MvPolynomial.shift (fun i => Polynomial.C (w i) * Polynomial.X) P -
        MvPolynomial.map Polynomial.C P).coeff m =
      (∑ α ∈ P.support, if ∀ i, m i ≤ α i then
        Polynomial.C (P.coeff α *
          ∏ i : Fin n, (((α i).choose (m i) : F) * w i ^ (α i - m i))) *
          Polynomial.X ^ (∑ i : Fin n, (α i - m i))
      else 0) - Polynomial.C (P.coeff m) := by
  classical
  rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_map, coeff_shift_eq_sum]
  congr 1
  refine sum_congr rfl fun α _ => ?_
  split_ifs with hle
  · rw [Polynomial.algebraMap_eq]
    have hfac (i : Fin n) :
        ((α i).choose (m i) : Polynomial F) *
          (Polynomial.C (w i) * Polynomial.X) ^ (α i - m i) =
        Polynomial.C (((α i).choose (m i) : F) * w i ^ (α i - m i)) *
          Polynomial.X ^ (α i - m i) := by
      rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, ← mul_assoc, ← map_mul]
    rw [prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib, ← map_prod,
      Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← map_mul]
  · rfl

/-- Evaluating the univariate scaling polynomial of `shift (X • w) P - P` at `c` gives the
corresponding coefficient of `mvDiffDir (c • w) P`. -/
private theorem eval_coeff_shift_scale_X {n : ℕ} {F : Type*} [CommRing F]
    (w : Fin n → F) (P : MvPolynomial (Fin n) F) (m : Fin n →₀ ℕ) (c : F) :
    ((MvPolynomial.shift (fun i => Polynomial.C (w i) * Polynomial.X) P -
        MvPolynomial.map Polynomial.C P).coeff m).eval c =
      (mvDiffDir (fun i => c * w i) P).coeff m := by
  let ev : Polynomial F →ₐ[F] F := Polynomial.aeval c
  have hmap : MvPolynomial.map (ev : Polynomial F →+* F)
      (MvPolynomial.shift (fun i => Polynomial.C (w i) * Polynomial.X) P -
        MvPolynomial.map Polynomial.C P) = mvDiffDir (fun i => c * w i) P := by
    rw [map_sub, MvPolynomial.map_shift ev, MvPolynomial.map_map]
    have harg : (fun i => ev (Polynomial.C (w i) * Polynomial.X)) = fun i => c * w i := by
      funext i
      simp only [ev, Polynomial.coe_aeval_eq_eval, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, mul_comm]
    have hcomp : (ev : Polynomial F →+* F).comp Polynomial.C = RingHom.id F := by
      ext x
      simp only [ev, RingHom.comp_apply, AlgHom.coe_toRingHom, Polynomial.coe_aeval_eq_eval,
        Polynomial.eval_C, RingHom.id_apply]
    rw [harg, hcomp, MvPolynomial.map_id, mvDiffDir]
  have hc := congrArg (fun Q => Q.coeff m) hmap
  rw [MvPolynomial.coeff_map] at hc
  simpa only [ev, AlgHom.coe_toRingHom, Polynomial.coe_aeval_eq_eval] using hc

/-! ### Section 5: Frobenius-Root Single-Step Derivative Drop Over Any Finite Field -/

/-- In characteristic `p`, `((p ^ t * c).choose (p ^ t) : F) = (c : F)`, proved directly from
Freshman's Dream `(X + 1) ^ (p ^ t * c) = (X ^ (p ^ t) + 1) ^ c` in `F[X]`. -/
private theorem choose_pow_char_mul_cast {F : Type*} [CommRing F] (p : ℕ) [Fact p.Prime]
    [CharP F p] (t c : ℕ) :
    (((p ^ t * c).choose (p ^ t) : ℕ) : F) = (c : F) := by
  have hp_pos : 0 < p ^ t := pow_pos (Fact.out : p.Prime).pos t
  have hEq := congrArg (fun f : Polynomial F => f.coeff (p ^ t))
    (show (Polynomial.X + 1 : Polynomial F) ^ (p ^ t * c) =
      (Polynomial.X ^ (p ^ t) + 1 : Polynomial F) ^ c by rw [pow_mul, add_pow_char_pow, one_pow])
  have hiff (k : ℕ) : p ^ t = p ^ t * k ↔ k = 1 :=
    ⟨fun h => (Nat.mul_left_cancel hp_pos (by simpa using h)).symm, fun h => by simp [h]⟩
  rw [add_pow, add_pow, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at hEq
  simp only [one_pow, mul_one, ← pow_mul, ← Polynomial.C_eq_natCast, mul_comm _ (Polynomial.C _),
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hiff, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_range] at hEq
  split_ifs at hEq with h1 h2
  · simpa [Nat.choose_one_right] using hEq
  · obtain rfl : c = 0 := by omega
    simpa using hEq
  · rw [Nat.choose_eq_zero_of_lt (by omega : p ^ t * c < p ^ t), Nat.cast_zero]
    simpa [Nat.choose_one_right] using hEq
  · obtain rfl : c = 0 := by omega
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < p ^ t)]

/-- A nonzero univariate polynomial `H ∈ F[X]` vanishing at `0` has at most `H.natDegree - 1`
roots in `Fˣ`. -/
private theorem card_filter_eval_eq_zero_units_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {H : Polynomial F} (hH : H ≠ 0) (h0 : H.eval 0 = 0) :
    #{u : Fˣ | H.eval (u : F) = 0} ≤ H.natDegree - 1 := by
  have hzero : (0 : F) ∈ H.roots.toFinset :=
    Multiset.mem_toFinset.2 ((Polynomial.mem_roots hH).2 h0)
  have hcard_le : #{u : Fˣ | H.eval (u : F) = 0} ≤ (H.roots.toFinset.erase 0).card :=
    Finset.card_le_card_of_injOn (fun u : Fˣ => (u : F))
      (fun u hu => mem_erase.2 ⟨u.ne_zero, Multiset.mem_toFinset.2
        ((Polynomial.mem_roots hH).2 (mem_filter.1 hu).2)⟩)
      (fun _ _ _ _ h => Units.ext h)
  have hroots_le : H.roots.toFinset.card ≤ H.natDegree :=
    (Multiset.toFinset_card_le H.roots).trans (Polynomial.card_roots' H)
  have := Finset.card_erase_of_mem hzero
  omega

/-- Leading-coefficient and root-counting step for `exists_linearForm_for_mvDiffDir`: given
characteristic `p` (`Fact p.Prime`), an exponent `t` with `p ^ t ∣ α i` for all top-degree
monomials `α` of `P`, a target monomial `mstar` of weight `P.totalDegree - p ^ t` with
`p ^ t ∣ mstar i`, and `p ^ t`-th roots `b'` of the shifted top coefficients, any direction `w`
with `∑ j, b' j * w j ≠ 0` yields at least `|F| - d` nonzero scalars `u ∈ Fˣ` with
`mvDiffDir (u • w) P ≠ 0`. -/
private theorem card_units_mvDiffDir_ne_zero_of_pPow_dvd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d p t : ℕ} [CharP F p] [Fact p.Prime] {P : MvPolynomial (Fin n) F}
    (hd : P.totalDegree ≤ d) (hdq : d < Fintype.card F) (hpt_le_r : p ^ t ≤ P.totalDegree)
    (ht_dvd : ∀ α ∈ P.support, (α.sum fun _ e => e) = P.totalDegree → ∀ i : Fin n, p ^ t ∣ α i)
    {mstar : Fin n →₀ ℕ} (hmstar_dvd : ∀ i : Fin n, p ^ t ∣ mstar i)
    (hmstar_sum : ∑ i : Fin n, mstar i = P.totalDegree - p ^ t)
    {b' : Fin n → F}
    (hb' : ∀ j : Fin n, b' j ^ (p ^ t) =
      P.coeff (mstar + Finsupp.single j (p ^ t)) * (((mstar j + p ^ t).choose (mstar j) : ℕ) : F))
    {w : Fin n → F} (hw : (∑ j : Fin n, b' j * w j) ≠ 0) :
    Fintype.card F - d ≤ #{u : Fˣ | mvDiffDir (fun i => (u : F) * w i) P ≠ 0} := by
  classical
  have hpt_pos : 0 < p ^ t := pow_pos (Fact.out : p.Prime).pos t
  let H : Polynomial F :=
    (MvPolynomial.shift (fun i => Polynomial.C (w i) * Polynomial.X) P -
      MvPolynomial.map Polynomial.C P).coeff mstar
  have hH_eq := coeff_shift_scale_X w P mstar
  have hsum_add {α : Fin n →₀ ℕ} (hle : ∀ i, mstar i ≤ α i) :
      ∑ i : Fin n, (α i - mstar i) + ∑ i : Fin n, mstar i = ∑ i : Fin n, α i :=
    (Finset.sum_add_distrib).symm.trans (sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i))
  have hH_deg_le : H.natDegree ≤ p ^ t := by
    rw [show H = _ from hH_eq]
    nat_degree
    rename_i α hα
    split_ifs with hle
    · nat_degree
      have hα_le : ∑ i : Fin n, α i ≤ P.totalDegree :=
        (Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)).symm ▸ MvPolynomial.le_totalDegree hα
      have := hsum_add hle
      omega
    · nat_degree
  have hH_lead : H.coeff (p ^ t) = (∑ j : Fin n, b' j * w j) ^ (p ^ t) := by
    rw [show H = _ from hH_eq, Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right hpt_pos.ne',
      sub_zero, Polynomial.finsetSum_coeff]
    let term (α : Fin n →₀ ℕ) : F :=
      if (∀ i, mstar i ≤ α i) ∧ ∑ i : Fin n, (α i - mstar i) = p ^ t then
        P.coeff α * ∏ i : Fin n, (((α i).choose (mstar i) : F) * w i ^ (α i - mstar i))
      else 0
    rw [sum_congr rfl fun α _ => show (if ∀ i, mstar i ≤ α i then
        Polynomial.C (P.coeff α *
          ∏ i : Fin n, (((α i).choose (mstar i) : F) * w i ^ (α i - mstar i))) *
          Polynomial.X ^ (∑ i : Fin n, (α i - mstar i)) else 0).coeff (p ^ t) = term α by
      dsimp only [term]
      split_ifs with h1 h2 h3
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left h2.2.symm, mul_one]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (fun h => h2 ⟨h1, h.symm⟩), mul_zero]
      · exact absurd h3.1 h1
      · exact Polynomial.coeff_zero _]
    let T : Finset (Fin n →₀ ℕ) := univ.image fun j : Fin n => mstar + Finsupp.single j (p ^ t)
    have hsupp_sub : ∀ α ∈ P.support, term α ≠ 0 → α ∈ T := fun α hα hne => by
      obtain ⟨hle, hsum⟩ : (∀ i, mstar i ≤ α i) ∧ ∑ i : Fin n, (α i - mstar i) = p ^ t :=
        by_contra fun h => hne (ite_eq_right h)
      have hα_top : (α.sum fun _ e => e) = P.totalDegree := by
        rw [Finsupp.sum_fintype α (fun _ e => e) (fun _ => rfl)]
        have := hsum_add hle
        omega
      obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.symm ▸ hpt_pos.ne')
      have hj_ge : p ^ t ≤ α j - mstar j :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hj_ne) (Nat.dvd_sub (ht_dvd α hα hα_top j) (hmstar_dvd j))
      have hj_le : α j - mstar j ≤ p ^ t :=
        hsum ▸ Finset.single_le_sum (f := fun i => α i - mstar i) (fun _ _ => Nat.zero_le _)
          (mem_univ j)
      refine mem_image.2 ⟨j, mem_univ j, Finsupp.ext fun i => ?_⟩
      simp only [add_apply, Finsupp.single_apply]
      by_cases hij : j = i
      · subst hij
        have := hle j
        simp only [↓reduceIte]
        omega
      · have hpair := (Finset.sum_pair hij).symm.trans_le
          (Finset.sum_le_sum_of_subset (f := fun k => α k - mstar k)
            (subset_univ ({j, i} : Finset (Fin n))))
        have := hle i
        simp only [Ne.symm hij, ↓reduceIte, add_zero]
        omega
    have hsum_eq : ∑ α ∈ P.support, term α = ∑ α ∈ T, term α :=
      (Finset.sum_subset Finset.subset_union_left fun α _ hna => by
        dsimp only [term]
        split_ifs <;> simp [MvPolynomial.notMem_support_iff.1 hna]).trans
      (Finset.sum_subset Finset.subset_union_right fun α hα hnt => by_contra fun hne =>
        (Finset.mem_union.1 hα).elim (fun hs => hnt (hsupp_sub α hs hne)) hnt).symm
    have hinj : Set.InjOn (fun j : Fin n => mstar + Finsupp.single j (p ^ t))
        ((univ : Finset (Fin n)) : Set (Fin n)) := fun _ _ _ _ h =>
      Finsupp.single_left_injective hpt_pos.ne' (add_left_cancel h)
    rw [hsum_eq, Finset.sum_image hinj, _root_.sum_pow_char_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [show term _ = _ from ite_eq_left
      ⟨fun i => by simp [add_apply], by simp [add_apply, Finsupp.single_apply]⟩,
      Finset.prod_eq_single j (fun i _ hij => by simp [add_apply, Ne.symm hij])
        (fun h => absurd (mem_univ j) h)]
    simp only [add_apply, Finsupp.single_eq_same, Nat.add_sub_cancel_left, mul_pow, hb' j]
    ring
  have hH_eval0 : H.eval 0 = 0 := (eval_coeff_shift_scale_X w P mstar 0).trans <| by
    simp [mvDiffDir, MvPolynomial.shift, MvPolynomial.aeval_X_left_apply]
  have hroots_le : #{u : Fˣ | H.eval (u : F) = 0} ≤ p ^ t - 1 :=
    (card_filter_eval_eq_zero_units_le
      (fun h => pow_ne_zero (p ^ t) hw (by rw [← hH_lead, h, Polynomial.coeff_zero]))
      hH_eval0).trans (Nat.sub_le_sub_right hH_deg_le 1)
  have hsub : #{u : Fˣ | H.eval (u : F) ≠ 0} ≤
      #{u : Fˣ | mvDiffDir (fun i => (u : F) * w i) P ≠ 0} :=
    Finset.card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, fun h0 =>
      (mem_filter.1 hu).2 (by rw [eval_coeff_shift_scale_X, h0]; rfl)⟩
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset Fˣ))
    (p := fun u : Fˣ => H.eval (u : F) = 0)
  simp only [← ne_eq, card_univ, Fintype.card_units] at hpart
  omega

/-- **Frobenius-root linear-form extraction**: for any nonconstant `P : MvPolynomial (Fin n) F` of
total degree `r ≤ d < |F|` over a finite field `F` of characteristic `p`, there exist an exponent
`t` with `1 ≤ p ^ t ≤ r`, a target monomial `m*`, and a nonzero coefficient vector `b' : Fin n → F`
such that for every direction `w : Fin n → F` satisfying `∑ j, b' j * w j ≠ 0`, at least
`|F| - d` nonzero scalars `λ ∈ Fˣ` satisfy `mvDiffDir (λ • w) P ≠ 0`. -/
private theorem exists_linearForm_for_mvDiffDir {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} {P : MvPolynomial (Fin n) F} (hpos : 0 < P.totalDegree) (hd : P.totalDegree ≤ d)
    (hdq : d < Fintype.card F) :
    ∃ (b' : Fin n → F), (∃ i₀ : Fin n, b' i₀ ≠ 0) ∧
      ∀ w : Fin n → F, (∑ j : Fin n, b' j * w j) ≠ 0 →
        Fintype.card F - d ≤ #{u : Fˣ | mvDiffDir (fun i => (u : F) * w i) P ≠ 0} := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  have : CharP F p := hp
  have hprime : p.Prime := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hprime⟩
  set r := P.totalDegree
  have hP0 : P ≠ 0 := fun h => by simp [r, h] at hpos
  let S_top : Finset (Fin n →₀ ℕ) := P.support.filter fun α => (α.sum fun _ e => e) = r
  obtain ⟨α₀, hα₀_sup, hα₀_deg⟩ :=
    Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.2 hP0)
      (fun α => α.sum fun _ e => e)
  have hα₀ : α₀ ∈ S_top := mem_filter.2 ⟨hα₀_sup, hα₀_deg.symm⟩
  have hα₀_sum : ∑ i : Fin n, α₀ i = r :=
    (Finsupp.sum_fintype α₀ (fun _ e => e) (fun _ => rfl)).symm.trans hα₀_deg.symm
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin n, 0 < α₀ i := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin n, α₀ i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.1 (hall i)
    omega
  let validT : Finset ℕ :=
    (Finset.range (r + 1)).filter fun t => ∀ α ∈ S_top, ∀ i : Fin n, p ^ t ∣ α i
  have h0_mem : 0 ∈ validT := mem_filter.2 ⟨Finset.mem_range.2 (by omega), fun _ _ _ => one_dvd _⟩
  set t := validT.max' ⟨0, h0_mem⟩
  have ht_dvd : ∀ α ∈ S_top, ∀ i : Fin n, p ^ t ∣ α i :=
    (mem_filter.1 (Finset.max'_mem validT ⟨0, h0_mem⟩)).2
  have hpt_pos : 0 < p ^ t := pow_pos hprime.pos t
  have hα₀_le : α₀ i₁ ≤ r := hα₀_sum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i₁)
  have hpt_le_r : p ^ t ≤ r := (Nat.le_of_dvd hi₁ (ht_dvd α₀ hα₀ i₁)).trans hα₀_le
  have hnot_succ : ∃ α ∈ S_top, ∃ i : Fin n, ¬ p ^ (t + 1) ∣ α i := by
    by_contra hall
    push Not at hall
    have h1 : t + 1 < p ^ (t + 1) := Nat.lt_pow_self hprime.one_lt
    have h2 : p ^ (t + 1) ≤ α₀ i₁ := Nat.le_of_dvd hi₁ (hall α₀ hα₀ i₁)
    have hle := Finset.le_max' validT (t + 1) (mem_filter.2 ⟨Finset.mem_range.2 (by omega), hall⟩)
    omega
  obtain ⟨αstar, hαstar_top, i₀, hi₀_ndvd⟩ := hnot_succ
  obtain ⟨c₀, hc₀_eq⟩ := ht_dvd αstar hαstar_top i₀
  have hc₀_ndvd : ¬ p ∣ c₀ := fun ⟨k, hk⟩ => hi₀_ndvd ⟨k, by rw [hc₀_eq, hk, pow_succ]; ring⟩
  have hpt_le_αstar : p ^ t ≤ αstar i₀ :=
    hc₀_eq ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => hc₀_ndvd (h ▸ dvd_zero p))
  let mstar : Fin n →₀ ℕ := αstar - Finsupp.single i₀ (p ^ t)
  have hmstar_add : mstar + Finsupp.single i₀ (p ^ t) = αstar := Finsupp.ext fun i => by
    simp only [mstar, add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact Nat.sub_add_cancel hpt_le_αstar
    · simp
  have hmstar_dvd (i : Fin n) : p ^ t ∣ mstar i := by
    simp only [mstar, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h
    · subst i
      exact Nat.dvd_sub (ht_dvd αstar hαstar_top i₀) (dvd_refl _)
    · simpa using ht_dvd αstar hαstar_top i
  have hmstar_sum : ∑ i : Fin n, mstar i = r - p ^ t := by
    have hadd : ∑ i : Fin n, (mstar i + (Finsupp.single i₀ (p ^ t)) i) = r := by
      have hα : ∑ i : Fin n, αstar i = r :=
        (Finsupp.sum_fintype αstar (fun _ e => e) (fun _ => rfl)).symm.trans
          (mem_filter.1 hαstar_top).2
      simpa only [← hmstar_add, add_apply] using hα
    rw [Finset.sum_add_distrib] at hadd
    have hsing : ∑ i : Fin n, (Finsupp.single i₀ (p ^ t)) i = p ^ t := by
      simp [Finsupp.single_apply]
    omega
  let b : Fin n → F := fun j =>
    P.coeff (mstar + Finsupp.single j (p ^ t)) * (((mstar j + p ^ t).choose (mstar j) : ℕ) : F)
  have hbi₀_ne : b i₀ ≠ 0 := by
    dsimp only [b]
    rw [hmstar_add]
    have h1 : mstar i₀ + p ^ t = αstar i₀ := by
      simpa [add_apply] using congrArg (· i₀) hmstar_add
    have hch : (((mstar i₀ + p ^ t).choose (mstar i₀) : ℕ) : F) = (c₀ : F) := by
      rw [h1, show mstar i₀ = αstar i₀ - p ^ t by omega, Nat.choose_symm hpt_le_αstar, hc₀_eq]
      exact choose_pow_char_mul_cast p t c₀
    rw [hch]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.1 (mem_filter.1 hαstar_top).1)
      (fun h0 => hc₀_ndvd ((CharP.cast_eq_zero_iff F p c₀).1 h0))
  have hfrob_surj : Function.Surjective (fun x : F => x ^ (p ^ t)) :=
    Finite.injective_iff_surjective.1 fun x y hxy => sub_eq_zero.1 <| eq_zero_of_pow_eq_zero <| by
      rw [sub_pow_char_pow, hxy, sub_self]
  choose b' hb' using fun j : Fin n => hfrob_surj (b j)
  dsimp only at hb'
  exact ⟨b', ⟨i₀, fun h0 => hbi₀_ne (by rw [← hb' i₀, h0, zero_pow hpt_pos.ne'])⟩, fun w hw =>
    card_units_mvDiffDir_ne_zero_of_pPow_dvd hd hdq hpt_le_r
      (fun α hα hdeg => ht_dvd α (mem_filter.2 ⟨hα, hdeg⟩)) hmstar_dvd hmstar_sum hb' hw⟩

/-- **Single-step trace-powering derivative drop**: for any finite extension `K / F` with
`2 * n ≤ |K|`, any nonzero `F`-linear functional `τ : K →ₗ[F] F`, and any nonconstant
`P : MvPolynomial (Fin n) F` with `P.totalDegree ≤ d < |F|`, a uniform pair `(u, v) : K × K`
yields a nonzero directional derivative `mvDiffDir (w u v) P` with probability at least
`(1 - d / |F|) / 2`. -/
private theorem tracePowering_prob_mvDiffDir_ne_zero {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Fintype K] [Algebra F K]
    {τ : K →ₗ[F] F} (hτ : τ ≠ 0) {n d : ℕ} (hK_ge : 2 * n ≤ Fintype.card K)
    {P : MvPolynomial (Fin n) F} (hpos : 0 < P.totalDegree) (hd : P.totalDegree ≤ d)
    (hdq : d < Fintype.card F) :
    (1 - (d : ℝ) / Fintype.card F) / 2 ≤
      (#{uv : K × K | mvDiffDir (fun i : Fin n => τ (uv.2 * uv.1 ^ i.val)) P ≠ 0} : ℝ) /
        Fintype.card (K × K) := by
  classical
  set q := Fintype.card F
  have hq1_pos : 0 < q - 1 := by
    have := Fintype.one_lt_card (α := F)
    omega
  obtain ⟨b', ⟨i₀, hb'i₀⟩, hscale⟩ := exists_linearForm_for_mvDiffDir hpos hd hdq
  let evalSum (u : K) : K := ∑ j : Fin n, algebraMap F K (b' j) * u ^ (j : ℕ)
  have hgood_u : Fintype.card K ≤ 2 * #{u : K | evalSum u ≠ 0} := by
    have hα_ne : (fun j : Fin n => algebraMap F K (b' j)) ≠ 0 := fun h0 =>
      hb'i₀ ((algebraMap F K).injective ((congrFun h0 i₀).trans (map_zero _).symm))
    have hroots_le := Cslib.BitString.card_filter_sum_mul_pow_eq_zero_le (F := K) hα_ne
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (Fin.pos i₀).ne'
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset K))
      (p := fun u : K => evalSum u = 0)
    simp only [← ne_eq, card_univ] at hpart
    change #{u : K | evalSum u = 0} ≤ n - 1 at hroots_le
    omega
  have hgood_v (u : K) (hu : evalSum u ≠ 0) :
      (q - d) * Fintype.card K ≤
        q * #{v : K | mvDiffDir (fun i : Fin n => τ (v * u ^ i.val)) P ≠ 0} := by
    have hlin (v : K) : (∑ j : Fin n, b' j * τ (v * u ^ j.val)) = τ (v * evalSum u) := by
      simp only [evalSum, Finset.mul_sum, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← smul_eq_mul, ← map_smul, Algebra.smul_def]
      congr 1
      ring
    have hconst (c : Fˣ) :
        #{v : K | mvDiffDir (fun i : Fin n => (c : F) * τ (v * u ^ i.val)) P ≠ 0} =
          #{v : K | mvDiffDir (fun i : Fin n => τ (v * u ^ i.val)) P ≠ 0} := by
      have hcK : algebraMap F K (c : F) ≠ 0 :=
        fun h0 => c.ne_zero ((algebraMap F K).injective (h0.trans (map_zero _).symm))
      refine Finset.card_equiv (Equiv.mulLeft₀ (algebraMap F K (c : F)) hcK) fun v => ?_
      simp only [mem_filter, mem_univ, true_and, Equiv.mulLeft₀_apply]
      have heq : (fun i : Fin n => τ (algebraMap F K (c : F) * v * u ^ i.val)) =
          (fun i : Fin n => (c : F) * τ (v * u ^ i.val)) := funext fun i => by
        rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul]
      rw [heq]
    have hdouble : (q - 1) * #{v : K | mvDiffDir (fun i : Fin n => τ (v * u ^ i.val)) P ≠ 0} =
        ∑ v : K, #{c : Fˣ | mvDiffDir (fun i : Fin n => (c : F) * τ (v * u ^ i.val)) P ≠ 0} := by
      calc (q - 1) * #{v : K | mvDiffDir (fun i : Fin n => τ (v * u ^ i.val)) P ≠ 0}
          = ∑ c : Fˣ,
              #{v : K | mvDiffDir (fun i : Fin n => (c : F) * τ (v * u ^ i.val)) P ≠ 0} := by
            rw [sum_congr rfl fun c _ => hconst c, sum_const, card_univ, Fintype.card_units,
              smul_eq_mul]
        _ = ∑ v : K,
              #{c : Fˣ | mvDiffDir (fun i : Fin n => (c : F) * τ (v * u ^ i.val)) P ≠ 0} := by
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
    have hsum_ge : #{v : K | τ (v * evalSum u) ≠ 0} * (q - d) ≤
        (q - 1) * #{v : K | mvDiffDir (fun i : Fin n => τ (v * u ^ i.val)) P ≠ 0} := by
      rw [hdouble]
      calc #{v : K | τ (v * evalSum u) ≠ 0} * (q - d)
          = ∑ _v ∈ univ.filter (fun v : K => τ (v * evalSum u) ≠ 0), (q - d) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ univ.filter (fun v : K => τ (v * evalSum u) ≠ 0),
              #{c : Fˣ | mvDiffDir (fun i : Fin n => (c : F) * τ (v * u ^ i.val)) P ≠ 0} :=
            sum_le_sum fun v hv => hscale _ (hlin v ▸ (mem_filter.1 hv).2)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hlin_card := card_filter_linearForm_mul_ne_zero hτ hu
    exact Nat.le_of_mul_le_mul_left (calc
      (q - 1) * ((q - d) * Fintype.card K)
          = (q - d) * ((q - 1) * Fintype.card K) := by ring
      _ = (q - d) * (q * #{v : K | τ (v * evalSum u) ≠ 0}) := by
            rw [← hlin_card, mul_comm _ (Fintype.card F)]
      _ = q * (#{v : K | τ (v * evalSum u) ≠ 0} * (q - d)) := by ring
      _ ≤ q * ((q - 1) * #{v : K | mvDiffDir (fun i : Fin n => τ (v * u ^ i.val)) P ≠ 0}) :=
            Nat.mul_le_mul_left q hsum_ge
      _ = (q - 1) * (q * #{v : K | mvDiffDir (fun i : Fin n => τ (v * u ^ i.val)) P ≠ 0}) := by
            ring) hq1_pos
  have hpair_card : #{uv : K × K | mvDiffDir (fun i : Fin n => τ (uv.2 * uv.1 ^ i.val)) P ≠ 0} =
      ∑ u : K, #{v : K | mvDiffDir (fun i : Fin n => τ (v * u ^ i.val)) P ≠ 0} := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
  have hsum_u : #{u : K | evalSum u ≠ 0} * ((q - d) * Fintype.card K) ≤
      q * #{uv : K × K | mvDiffDir (fun i : Fin n => τ (uv.2 * uv.1 ^ i.val)) P ≠ 0} := by
    rw [hpair_card, Finset.mul_sum]
    calc #{u : K | evalSum u ≠ 0} * ((q - d) * Fintype.card K)
        = ∑ _u ∈ univ.filter (fun u : K => evalSum u ≠ 0), ((q - d) * Fintype.card K) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ univ.filter (fun u : K => evalSum u ≠ 0),
            q * #{v : K | mvDiffDir (fun i : Fin n => τ (v * u ^ i.val)) P ≠ 0} :=
          sum_le_sum fun u hu => hgood_v u (mem_filter.1 hu).2
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have htotal_nat : (q - d) * (Fintype.card K * Fintype.card K) ≤
      2 * q * #{uv : K × K | mvDiffDir (fun i : Fin n => τ (uv.2 * uv.1 ^ i.val)) P ≠ 0} :=
    calc (q - d) * (Fintype.card K * Fintype.card K)
        = Fintype.card K * ((q - d) * Fintype.card K) := by ring
      _ ≤ (2 * #{u : K | evalSum u ≠ 0}) * ((q - d) * Fintype.card K) :=
          Nat.mul_le_mul_right _ hgood_u
      _ = 2 * (#{u : K | evalSum u ≠ 0} * ((q - d) * Fintype.card K)) := by ring
      _ ≤ 2 * (q * #{uv : K × K | mvDiffDir (fun i : Fin n => τ (uv.2 * uv.1 ^ i.val)) P ≠ 0}) :=
          Nat.mul_le_mul_left 2 hsum_u
      _ = _ := by ring
  have hq_rpos : (0 : ℝ) < q := Nat.cast_pos.2 Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1 - (d : ℝ) / q) * ((Fintype.card K : ℝ) * Fintype.card K) =
      (((q : ℝ) - d) * ((Fintype.card K : ℝ) * Fintype.card K)) / q := by
    field_simp [hq_rpos.ne']
  rw [h1, div_le_iff₀ hq_rpos, ← Nat.cast_sub hdq.le]
  cast_linarith only [htotal_nat]

/-! ### Section 6: Adaptive Step, Subspace Invariant, and Linear-Subspace HSG Density -/

open Classical in
private noncomputable def mvStep {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (a : Fin n → F) : MvPolynomial (Fin n) F :=
  if mvDiffDir a P ≠ 0 then mvDiffDir a P else P

private theorem iterState_mvStep_ne_zero {n k : ℕ} {F : Type*} [CommRing F]
    {P : MvPolynomial (Fin n) F} (hP : P ≠ 0) (aseq : Fin k → Fin n → F) :
    Cslib.BitString.iterState mvStep P aseq ≠ 0 := by
  induction k generalizing P with
  | zero => exact hP
  | succ k ih =>
    simp only [Cslib.BitString.iterState]
    refine ih ?_ (Fin.tail aseq)
    dsimp only [mvStep]
    split_ifs with h
    · exact h
    · exact hP

private theorem iterState_mvStep_eval_zero_of_subspace_zero {n k : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (aseq : Fin k → Fin n → F) (x : Fin n → F)
    (hzero : ∀ S : Finset (Fin k),
      MvPolynomial.eval (fun i => x i + ∑ j ∈ S, aseq j i) P = 0) :
    MvPolynomial.eval x (Cslib.BitString.iterState mvStep P aseq) = 0 := by
  induction k generalizing P x with
  | zero =>
    simpa only [Cslib.BitString.iterState, sum_empty, add_zero] using hzero ∅
  | succ k ih =>
    simp only [Cslib.BitString.iterState]
    refine ih (mvStep P (aseq 0)) (Fin.tail aseq) x fun T => ?_
    let T0 : Finset (Fin (k + 1)) := T.map ⟨Fin.succ, Fin.succ_injective k⟩
    have h0not : (0 : Fin (k + 1)) ∉ T0 := by
      simp [T0]
    have hsumT0 : ∀ i : Fin n, ∑ j ∈ T0, aseq j i = ∑ j ∈ T, Fin.tail aseq j i := by
      intro i
      simp [T0, Fin.tail]
    have hev0 : MvPolynomial.eval (fun i => x i + ∑ j ∈ T, Fin.tail aseq j i) P = 0 := by
      simpa only [hsumT0] using hzero T0
    have hev1 : MvPolynomial.eval
        (fun i => (x i + ∑ j ∈ T, Fin.tail aseq j i) + aseq 0 i) P = 0 := by
      have hsumT1 : ∀ i : Fin n,
          x i + ∑ j ∈ insert 0 T0, aseq j i = (x i + ∑ j ∈ T, Fin.tail aseq j i) + aseq 0 i := by
        intro i
        rw [Finset.sum_insert h0not, hsumT0]
        ring
      simpa only [hsumT1] using hzero (insert 0 T0)
    dsimp only [mvStep]
    split_ifs
    · rw [eval_mvDiffDir, hev1, hev0, sub_self]
    · exact hev0

private theorem bernoulli_inv_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {b : ℕ} (hbx : 1 ≤ (b : ℝ) * x) :
    (1 - x) ^ b ≤ 1 / 2 := by
  have h2_le : (2 : ℝ) ≤ (1 + x) ^ b := by
    linarith [one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) b]
  have hprod : (1 - x) ^ b * (1 + x) ^ b ≤ 1 := by
    rw [← mul_pow]
    have hmul : (1 - x) * (1 + x) = 1 - x ^ 2 := by ring
    rw [hmul]
    have hx2 : x ^ 2 ≤ 1 := by simpa [sq] using mul_le_mul hx1 hx1 hx0 zero_le_one
    exact pow_le_one₀ (sub_nonneg.mpr hx2) (sub_le_self 1 (sq_nonneg x))
  have hpos : (0 : ℝ) < (1 + x) ^ b := by linarith
  have hle1 : (1 - x) ^ b ≤ 1 / (1 + x) ^ b := (le_div_iff₀ hpos).2 hprod
  have hle2 : 1 / (1 + x) ^ b ≤ 1 / 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (by norm_num) h2_le
  exact hle1.trans hle2

/-- Block-size calibration for `largeFieldNumDirs`: with per-step drop probability
`p_step = (1 - d / q) / 2`, `largeFieldNumDirs q d t` steps reduce the supermartingale factor
`(1 - p_step / 2) ^ k * 2 ^ d` below `(1 / 2) ^ t`. -/
private theorem largeFieldNumDirs_potential_le {q d t : ℕ} (hdq : d < q) :
    (1 - ((1 - (d : ℝ) / q) / 2) * (1 - 1 / (2 : ℝ))) ^ largeFieldNumDirs q d t * (2 : ℝ) ^ d ≤
      (1 / 2 : ℝ) ^ t := by
  set b := largeFieldStepBlock q d
  set x : ℝ := ((q : ℝ) - d) / (4 * q)
  have hq_rpos : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  have hbx : 1 ≤ (b : ℝ) * x := by
    have hnat : 4 * q ≤ b * (q - d) := by
      have hlt := Nat.lt_div_mul_add (a := 4 * q) (Nat.sub_pos_of_lt hdq)
      have heq : b * (q - d) = 4 * q / (q - d) * (q - d) + (q - d) := by
        dsimp only [b, largeFieldStepBlock]
        ring
      omega
    rw [show (b : ℝ) * x = ((b : ℝ) * ((q : ℝ) - d)) / (4 * q) by dsimp only [x]; ring,
      one_le_div (by positivity), ← Nat.cast_sub hdq.le]
    cast_linarith only [hnat]
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hbern : (1 - x) ^ b ≤ 1 / 2 :=
    bernoulli_inv_le_half (div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hdq.le)) (by positivity)) hx1 hbx
  rw [show 1 - ((1 - (d : ℝ) / q) / 2) * (1 - 1 / (2 : ℝ)) = 1 - x by
    dsimp only [x]; field_simp; ring]
  calc (1 - x) ^ largeFieldNumDirs q d t * (2 : ℝ) ^ d
      = ((1 - x) ^ b) ^ d * ((1 - x) ^ b) ^ t * (2 : ℝ) ^ d := by
        change (1 - x) ^ (b * (d + t)) * _ = _
        rw [pow_mul, pow_add]
    _ ≤ (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ t * (2 : ℝ) ^ d := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (pow_nonneg (by linarith) b) hbern d)
            (pow_le_pow_left₀ (pow_nonneg (by linarith) b) hbern t) (by positivity) (by positivity))
          (by positivity)
    _ = (1 / 2 : ℝ) ^ t := by rw [mul_right_comm, ← mul_pow]; norm_num

/-- If iterating `mvStep` along directions `aseq` reduces a nonzero degree-`≤ d` polynomial `P`
to degree `0`, then restricting `P` to the linear subspace spanned by `aseq` yields a nonzero
degree-`≤ d` polynomial, so Schwartz–Zippel gives density `≥ 1 - d / |F|` on that subspace. -/
private theorem card_filter_eval_linearSpan_ne_zero_ge {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n k d : ℕ} {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d)
    (hP0 : P ≠ 0) (hdq : d < Fintype.card F) (aseq : Fin k → Fin n → F)
    (hdeg0 : (Cslib.BitString.iterState mvStep P aseq).totalDegree = 0) :
    (1 - (d : ℝ) / Fintype.card F) * (Fintype.card F : ℝ) ^ k ≤
      (#{y : Fin k → F | MvPolynomial.eval (fun i => ∑ j : Fin k, y j * aseq j i) P ≠ 0} : ℝ) := by
  set q := Fintype.card F
  let Qy : MvPolynomial (Fin k) F :=
    Cslib.ForMathlib.MvPolynomial.linearSubst (fun i j => aseq j i) P
  have hQy_eval (y : Fin k → F) :
      MvPolynomial.eval y Qy = MvPolynomial.eval (fun i => ∑ j : Fin k, y j * aseq j i) P := by
    have h := MvPolynomial.comp_aeval_apply
      (f := fun i : Fin n => ∑ j : Fin k, MvPolynomial.C (aseq j i) * MvPolynomial.X j)
      (MvPolynomial.aeval y : MvPolynomial (Fin k) F →ₐ[F] F) P
    simp only [MvPolynomial.aeval_eq_eval] at h
    rw [show Qy = MvPolynomial.aeval _ P from rfl, h]
    congr 2
    funext i
    simp [mul_comm]
  have hQy_deg : Qy.totalDegree ≤ d :=
    (Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun _ => by total_degree) P).trans hP
  have hQy_ne : Qy ≠ 0 := by
    intro h0
    have hev0 := iterState_mvStep_eval_zero_of_subspace_zero P aseq 0 fun S => by
      have hev := hQy_eval (fun j => if j ∈ S then 1 else 0)
      rw [h0, map_zero] at hev
      rw [hev]
      congr 2
      funext i
      simp [Finset.sum_ite_mem]
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hdeg0
    have hc0 : (Cslib.BitString.iterState mvStep P aseq).coeff 0 = 0 := by
      simpa only [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hev0
    exact iterState_mvStep_ne_zero hP0 aseq (by rw [hC, hc0, map_zero])
  have hsz : #{y : Fin k → F | MvPolynomial.eval y Qy = 0} * q ≤ d * q ^ k :=
    MvPolynomial.card_filter_eval_eq_zero_mul_card_le hQy_ne hQy_deg
  have hsplit : #{y : Fin k → F | MvPolynomial.eval y Qy = 0} +
      #{y : Fin k → F | MvPolynomial.eval y Qy ≠ 0} = q ^ k := by
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin k → F)))
        (p := fun y => MvPolynomial.eval y Qy = 0)
  have hge_nat : (q - d) * q ^ k ≤ #{y : Fin k → F | MvPolynomial.eval y Qy ≠ 0} * q := by
    have hmul : #{y : Fin k → F | MvPolynomial.eval y Qy = 0} * q +
        #{y : Fin k → F | MvPolynomial.eval y Qy ≠ 0} * q = q ^ k * q := by
      rw [← add_mul, hsplit]
    have hsub : (q - d) * q ^ k + d * q ^ k = q ^ k * q := by
      rw [← add_mul, Nat.sub_add_cancel hdq.le, mul_comm]
    omega
  have hcard_eq : #{y : Fin k → F | MvPolynomial.eval y Qy ≠ 0} =
      #{y : Fin k → F | MvPolynomial.eval (fun i => ∑ j : Fin k, y j * aseq j i) P ≠ 0} :=
    congrArg card (filter_congr fun y _ => by rw [hQy_eval])
  rw [hcard_eq] at hge_nat
  have hq_rpos : (0 : ℝ) < q := Nat.cast_pos.2 Fintype.card_pos
  rw [show (1 - (d : ℝ) / q) * (q : ℝ) ^ k = (((q : ℝ) - d) * (q : ℝ) ^ k) / q by
    field_simp [hq_rpos.ne'], div_le_iff₀ hq_rpos, ← Nat.cast_sub hdq.le]
  cast_linarith only [hge_nat]

/-- **General density lower bound for `largeFieldLinearGen`** (clean-room formalization inspired by
[Yankovitz2026]): over any finite field `F`, any finite
extension `K / F` with `2 * n ≤ |K|`, and any nonzero `F`-linear functional `τ : K →ₗ[F] F`, taking
`k = largeFieldNumDirs |F| d t` trace-powering directions hits every nonzero `n`-variate polynomial
of total degree `≤ d < |F|` with density at least `(1 - (1 / 2) ^ t) * (1 - d / |F|)` (nontrivial
for `t ≥ 1`). -/
theorem largeFieldLinearGen_density_ge {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra F K]
    {τ : K →ₗ[F] F} (hτ : τ ≠ 0) {n d t : ℕ} (hK_ge : 2 * n ≤ Fintype.card K)
    (hdq : d < Fintype.card F)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) (hP0 : P ≠ 0) :
    (1 - (1 / 2 : ℝ) ^ t) * (1 - (d : ℝ) / Fintype.card F) ≤
      (#{p : (Fin (largeFieldNumDirs (Fintype.card F) d t) → K × K) ×
            (Fin (largeFieldNumDirs (Fintype.card F) d t) → F) |
          MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) /
        ((Fintype.card (K × K) : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t *
          (Fintype.card F : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t) := by
  set q := Fintype.card F
  set k := largeFieldNumDirs q d t
  let w (uv : K × K) (i : Fin n) : F := τ (uv.2 * uv.1 ^ i.val)
  let step (Q : MvPolynomial (Fin n) F) (uv : K × K) : MvPolynomial (Fin n) F := mvStep Q (w uv)
  have hstep_mono (Q : MvPolynomial (Fin n) F) (uv : K × K) :
      (step Q uv).totalDegree ≤ Q.totalDegree := by
    dsimp only [step, mvStep]
    split_ifs
    · exact (totalDegree_mvDiffDir_le _ Q).trans (Nat.sub_le _ 1)
    · exact le_rfl
  let p_step : ℝ := (1 - (d : ℝ) / q) / 2
  have hq_rpos : (0 : ℝ) < q := Nat.cast_pos.2 Fintype.card_pos
  have hd_le_one : (d : ℝ) / q ≤ 1 := (div_le_one hq_rpos).2 (Nat.cast_le.2 hdq.le)
  have hstep_drop (Q : MvPolynomial (Fin n) F) (hQpos : 0 < Q.totalDegree)
      (hQle : Q.totalDegree ≤ d) :
      p_step ≤ (#{uv : K × K | (step Q uv).totalDegree < Q.totalDegree} : ℝ) /
        Fintype.card (K × K) := by
    refine (tracePowering_prob_mvDiffDir_ne_zero hτ hK_ge hQpos hQle hdq).trans ?_
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun uv huv => ?_))
      (Nat.cast_nonneg _)
    simp only [mem_filter, mem_univ, true_and] at huv ⊢
    dsimp only [step, mvStep, w]
    rw [ite_eq_left huv]
    exact totalDegree_mvDiffDir_lt _ hQpos
  let degSub (Q : {Q : MvPolynomial (Fin n) F // Q.totalDegree ≤ d}) : ℕ := Q.val.totalDegree
  let stepSub (Q : {Q : MvPolynomial (Fin n) F // Q.totalDegree ≤ d}) (uv : K × K) :
      {Q : MvPolynomial (Fin n) F // Q.totalDegree ≤ d} :=
    ⟨step Q.val uv, (hstep_mono Q.val uv).trans Q.property⟩
  have hp1 : p_step ≤ 1 := by
    dsimp only [p_step]
    linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) d) hq_rpos.le]
  have hfail_sub := Cslib.BitString.prob_pos_iterState_le (Ω := K × K) degSub stepSub
    (p := p_step) (C := 2) hp1 (by norm_num)
    (fun Q uv => hstep_mono Q.val uv) (fun Q hpos => hstep_drop Q.val hpos Q.property) k ⟨P, hP⟩
  have hiter_sub : ∀ {m : ℕ} (Q : {Q : MvPolynomial (Fin n) F // Q.totalDegree ≤ d})
      (s : Fin m → K × K),
      (Cslib.BitString.iterState stepSub Q s).val =
        Cslib.BitString.iterState mvStep Q.val (fun j => w (s j)) := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro Q s
      simp only [Cslib.BitString.iterState]
      exact ihm (stepSub Q (s 0)) (Fin.tail s)
  have hfail_le : (#{s : Fin k → K × K |
        0 < (Cslib.BitString.iterState mvStep P (fun j => w (s j))).totalDegree} : ℝ) /
        (Fintype.card (K × K) : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ t := by
    have hcard_eq : #{s : Fin k → K × K |
          0 < (Cslib.BitString.iterState mvStep P (fun j => w (s j))).totalDegree} =
        #{s : Fin k → K × K | 0 < degSub (Cslib.BitString.iterState stepSub ⟨P, hP⟩ s)} :=
      congrArg card (filter_congr fun s _ => by simp only [degSub, hiter_sub ⟨P, hP⟩ s])
    rw [hcard_eq]
    have hpot : (1 - p_step * (1 - 1 / (2 : ℝ))) ^ k * (2 : ℝ) ^ P.totalDegree ≤ (1 / 2 : ℝ) ^ t :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hP)
        (pow_nonneg (by linarith) k)).trans (largeFieldNumDirs_potential_le hdq)
    exact hfail_sub.trans hpot
  set goodS : Finset (Fin k → K × K) :=
    univ.filter fun s => (Cslib.BitString.iterState mvStep P (fun j => w (s j))).totalDegree = 0
  have hK2_pos : (0 : ℝ) < (Fintype.card (K × K) : ℝ) ^ k :=
    pow_pos (Nat.cast_pos.2 Fintype.card_pos) k
  have hgood_card : (1 - (1 / 2 : ℝ) ^ t) * (Fintype.card (K × K) : ℝ) ^ k ≤ (goodS.card : ℝ) := by
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin k → K × K)))
      (p := fun s => 0 < (Cslib.BitString.iterState mvStep P (fun j => w (s j))).totalDegree)
    have hgood_eq : goodS = univ.filter (fun s =>
        ¬ 0 < (Cslib.BitString.iterState mvStep P (fun j => w (s j))).totalDegree) :=
      filter_congr fun _ _ => by omega
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, ← hgood_eq] at hpart
    have hfail_mul := (div_le_iff₀ hK2_pos).1 hfail_le
    cast_linarith only [hpart, hfail_mul]
  have hpair_card : (#{p : (Fin k → K × K) × (Fin k → F) |
        MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) =
      ∑ s : Fin k → K × K,
        (#{y : Fin k → F | MvPolynomial.eval (largeFieldLinearGen τ (s, y)) P ≠ 0} : ℝ) := by
    exact_mod_cast show #{p : (Fin k → K × K) × (Fin k → F) |
        MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} = _ by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      exact sum_congr rfl fun s _ => (Finset.card_filter _ _).symm
  refine (le_div_iff₀ (mul_pos hK2_pos (pow_pos hq_rpos k))).2 ?_
  rw [hpair_card]
  calc (1 - (1 / 2 : ℝ) ^ t) * (1 - (d : ℝ) / q) *
        ((Fintype.card (K × K) : ℝ) ^ k * (q : ℝ) ^ k)
      = ((1 - (1 / 2 : ℝ) ^ t) * (Fintype.card (K × K) : ℝ) ^ k) *
          ((1 - (d : ℝ) / q) * (q : ℝ) ^ k) := by ring
    _ ≤ (goodS.card : ℝ) * ((1 - (d : ℝ) / q) * (q : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_right hgood_card (mul_nonneg (by linarith) (pow_nonneg hq_rpos.le k))
    _ = ∑ _s ∈ goodS, ((1 - (d : ℝ) / q) * (q : ℝ) ^ k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ goodS,
          (#{y : Fin k → F | MvPolynomial.eval (largeFieldLinearGen τ (s, y)) P ≠ 0} : ℝ) :=
        sum_le_sum fun s hs =>
          card_filter_eval_linearSpan_ne_zero_ge hP hP0 hdq (fun j => w (s j)) (mem_filter.1 hs).2
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _

/-- **Direct `IsHittingSet` theorem for `largeFieldLinearGen`**: over any finite field `F`, any
caller-supplied finite extension `K / F` with `2 * n ≤ |K|`, and any nonzero `F`-linear functional
`τ : K →ₗ[F] F`, the image `Finset.univ.image (largeFieldLinearGen τ)` at `t = 1`
(`k = largeFieldNumDirs |F| d 1` directions) is a hitting set
(`Cslib.Circuits.Arithmetic.IsHittingSet`) for all `n`-variate polynomials of total degree at
most `d < |F|`. Unlike `largeFieldLowDegreeHittingSet`, this acts directly on the computable
explicit algebraic generator `largeFieldLinearGen τ` without `Classical.choose` or
`Fintype.equivOfCardEq`. -/
theorem isHittingSet_image_largeFieldLinearGen {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra F K]
    {τ : K →ₗ[F] F} (hτ : τ ≠ 0) {n d : ℕ} (hK_ge : 2 * n ≤ Fintype.card K)
    (hdq : d < Fintype.card F) :
    IsHittingSet
      (univ.image
        (largeFieldLinearGen (n := n) (k := largeFieldNumDirs (Fintype.card F) d 1) τ))
      {P : MvPolynomial (Fin n) F | P.totalDegree ≤ d} := by
  intro P hP hP0
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hpos : (0 : ℝ) < (1 - (1 / 2 : ℝ) ^ 1) * (1 - (d : ℝ) / Fintype.card F) :=
    mul_pos (by norm_num) (sub_pos.2 ((div_lt_one hq_pos).2 (Nat.cast_lt.2 hdq)))
  have hden_pos : (0 : ℝ) <
      (Fintype.card (K × K) : ℝ) ^ largeFieldNumDirs (Fintype.card F) d 1 *
        (Fintype.card F : ℝ) ^ largeFieldNumDirs (Fintype.card F) d 1 :=
    mul_pos (pow_pos (Nat.cast_pos.2 Fintype.card_pos) _) (pow_pos hq_pos _)
  have hcard_pos : (0 : ℝ) <
      (#{p : (Fin (largeFieldNumDirs (Fintype.card F) d 1) → K × K) ×
            (Fin (largeFieldNumDirs (Fintype.card F) d 1) → F) |
        MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) :=
    (div_pos_iff_of_pos_right hden_pos).1
      (hpos.trans_le (largeFieldLinearGen_density_ge (t := 1) hτ hK_ge hdq hP hP0))
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (Nat.cast_pos.1 hcard_pos)
  exact ⟨largeFieldLinearGen τ p, mem_image_of_mem _ (mem_univ p), (mem_filter.1 hp).2⟩

/-! ### Section 7: Headline Elementary Large-Field HSG, `IsHittingSet` Bridge, and Seed Bounds -/

private theorem largeFieldExtDeg_pos (q n : ℕ) : 0 < largeFieldExtDeg q n :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

private theorem largeFieldSeedExp_card_eq (F K : Type*) [Fintype F] [Fintype K]
    (n d t : ℕ)
    (hK : Fintype.card K = Fintype.card F ^ largeFieldExtDeg (Fintype.card F) n) :
    Fintype.card (Fin (largeFieldSeedExp (Fintype.card F) n d t) → F) =
      Fintype.card ((Fin (largeFieldNumDirs (Fintype.card F) d t) → K × K) ×
        (Fin (largeFieldNumDirs (Fintype.card F) d t) → F)) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [hK]
  simp only [← pow_add, ← pow_mul, largeFieldSeedExp]
  congr 1
  ring

/-- **Noncomputable large-field low-degree hitting set generator wrapper** (clean-room construction
inspired by [Yankovitz2026], without algebraic-geometry codes): for any finite field `F` and
parameters `n, d, t : ℕ`, wraps the computable algebraic formula `largeFieldLinearGen` by choosing
a degree-`largeFieldExtDeg |F| n` finite field extension `K / F` via
`Cslib.exists_finField_extension` and a nonzero `F`-linear functional `τ : K →ₗ[F] F` via
`exists_nonzero_linearForm`, then reindexing seeds from `Fin (largeFieldSeedExp |F| n d t) → F`
via `Fintype.equivOfCardEq`.

Because of `Classical.choose` and `Fintype.equivOfCardEq`, this is a `noncomputable` wrapper
rather than a computable explicit generator on raw `F`-seeds; for a computable explicit map on a
caller-supplied `(K, τ)`, use `largeFieldLinearGen`, `largeFieldLinearGen_density_ge`, and
`isHittingSet_image_largeFieldLinearGen`. Machine-level `ComputableInPolyTime` evaluation is not
certified here. -/
noncomputable def largeFieldLowDegreeHSG (F : Type*) [Field F] [Fintype F] (n d t : ℕ)
    (s : Fin (largeFieldSeedExp (Fintype.card F) n d t) → F) : Fin n → F :=
  let hExt := Cslib.exists_finField_extension F (largeFieldExtDeg_pos (Fintype.card F) n)
  let K := Classical.choose hExt
  let hF := Classical.choose_spec hExt
  letI : Field K := Classical.choose hF
  let hFin := Classical.choose_spec hF
  letI : Fintype K := Classical.choose hFin
  let hAlg := Classical.choose_spec hFin
  letI : Algebra F K := Classical.choose hAlg
  let hK_card : Fintype.card K = Fintype.card F ^ largeFieldExtDeg (Fintype.card F) n :=
    Classical.choose_spec hAlg
  let τ : K →ₗ[F] F := Classical.choose (exists_nonzero_linearForm F K)
  let eqv := Fintype.equivOfCardEq (largeFieldSeedExp_card_eq F K n d t hK_card)
  largeFieldLinearGen τ (eqv s)

/-- **Density lower bound for `largeFieldLowDegreeHSG`** (clean-room formalization inspired by
[Yankovitz2026]): for every finite field `F` with `d < Fintype.card F` and all `n, t : ℕ`
(nontrivial for `t ≥ 1`), every nonzero `n`-variate polynomial `P : MvPolynomial (Fin n) F` of
total degree at most `d` evaluates to a nonzero value on at least a
`(1 - (1 / 2) ^ t) * (1 - d / |F|)` fraction of seeds of `largeFieldLowDegreeHSG F n d t`
(approaching the Schwartz–Zippel barrier `1 - d / |F|` as `t → ∞` with finite-`t` loss factor
`1 - 2 ^ (-t)`, using seed length `largeFieldSeedExp |F| n d t` scaling as
`Θ(((d + t) / (1 - d / |F|)) * log_{|F|} n)`). -/
theorem largeFieldLowDegreeHSG_density_ge (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n d t : ℕ) (hdq : d < Fintype.card F)
    {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) (hP0 : P ≠ 0) :
    (1 - (1 / 2 : ℝ) ^ t) * (1 - (d : ℝ) / Fintype.card F) ≤
      (#{s : Fin (largeFieldSeedExp (Fintype.card F) n d t) → F |
          MvPolynomial.eval (largeFieldLowDegreeHSG F n d t s) P ≠ 0} : ℝ) /
        (Fintype.card F : ℝ) ^ largeFieldSeedExp (Fintype.card F) n d t := by
  classical
  let hExt := Cslib.exists_finField_extension F (largeFieldExtDeg_pos (Fintype.card F) n)
  let K := Classical.choose hExt
  let hF := Classical.choose_spec hExt
  let _ : Field K := Classical.choose hF
  let hFin := Classical.choose_spec hF
  let _ : Fintype K := Classical.choose hFin
  let hAlg := Classical.choose_spec hFin
  let _ : Algebra F K := Classical.choose hAlg
  let hK_card : Fintype.card K = Fintype.card F ^ largeFieldExtDeg (Fintype.card F) n :=
    Classical.choose_spec hAlg
  let τ : K →ₗ[F] F := Classical.choose (exists_nonzero_linearForm F K)
  have hτ : τ ≠ 0 := Classical.choose_spec (exists_nonzero_linearForm F K)
  let eqv := Fintype.equivOfCardEq (largeFieldSeedExp_card_eq F K n d t hK_card)
  have hgen : ∀ s, largeFieldLowDegreeHSG F n d t s = largeFieldLinearGen τ (eqv s) := fun _ => rfl
  have hK_ge : 2 * n ≤ Fintype.card K :=
    hK_card ▸ (Nat.le_pow_clog Fintype.one_lt_card (2 * n)).trans
      (Nat.pow_le_pow_right Fintype.card_pos (le_max_right 1 _))
  have hcard_hits : #{s : Fin (largeFieldSeedExp (Fintype.card F) n d t) → F |
        MvPolynomial.eval (largeFieldLowDegreeHSG F n d t s) P ≠ 0} =
      #{p : (Fin (largeFieldNumDirs (Fintype.card F) d t) → K × K) ×
            (Fin (largeFieldNumDirs (Fintype.card F) d t) → F) |
        MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} :=
    Finset.card_bij (fun s _ => eqv s)
      (fun _ hs => by simpa only [mem_filter, mem_univ, true_and, hgen] using hs)
      (fun _ _ _ _ h => eqv.injective h)
      (fun p hp => ⟨eqv.symm p,
        by simpa only [mem_filter, mem_univ, true_and, hgen, Equiv.apply_symm_apply] using hp,
        eqv.apply_symm_apply p⟩)
  have hdenom : (Fintype.card (K × K) : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t *
        (Fintype.card F : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t =
      (Fintype.card F : ℝ) ^ largeFieldSeedExp (Fintype.card F) n d t := by
    simp only [Fintype.card_prod, hK_card, Nat.cast_pow, ← pow_add, ← pow_mul, largeFieldSeedExp]
    ring
  rw [hcard_hits, ← hdenom]
  exact largeFieldLinearGen_density_ge (t := t) hτ hK_ge hdq hP hP0

/-- Noncomputable finite hitting set for `n`-variate degree-`≤ d` polynomials over `F`, given by
the image of `largeFieldLowDegreeHSG F n d 1` (wrapping `largeFieldLinearGen` via `Classical.choose`
and `Fintype.equivOfCardEq`; for the direct computable image on a caller-supplied `(K, τ)`, see
`isHittingSet_image_largeFieldLinearGen`). -/
noncomputable def largeFieldLowDegreeHittingSet (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    Finset (Fin n → F) :=
  open scoped Classical in
  univ.image (largeFieldLowDegreeHSG F n d 1)

/-- Cardinality upper bound for `largeFieldLowDegreeHittingSet F n d`: at most
`|F| ^ largeFieldSeedExp |F| n d 1` points (polynomial in `n` for fixed `|F|` and `d`). -/
theorem card_largeFieldLowDegreeHittingSet_le (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    (largeFieldLowDegreeHittingSet F n d).card ≤
      Fintype.card F ^ largeFieldSeedExp (Fintype.card F) n d 1 := by
  classical
  simpa only [largeFieldLowDegreeHittingSet, card_univ, Fintype.card_fun, Fintype.card_fin] using
    (Finset.card_image_le (f := largeFieldLowDegreeHSG F n d 1) (s := univ))

/-- **Canonical `IsHittingSet` bridge** (clean-room formalization inspired by [Yankovitz2026]): for
every finite field `F` with `d < Fintype.card F` and every `n : ℕ`,
`largeFieldLowDegreeHittingSet F n d` is a hitting set (`Cslib.Circuits.Arithmetic.IsHittingSet`)
for all `n`-variate polynomials of total degree at most `d`. -/
theorem isHittingSet_largeFieldLowDegreeHittingSet (F : Type*) [Field F] [Fintype F]
    (n d : ℕ) (hdq : d < Fintype.card F) :
    IsHittingSet (largeFieldLowDegreeHittingSet F n d)
      {P : MvPolynomial (Fin n) F | P.totalDegree ≤ d} := by
  classical
  intro P hP hP0
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hpos : (0 : ℝ) < (1 - (1 / 2 : ℝ) ^ 1) * (1 - (d : ℝ) / Fintype.card F) :=
    mul_pos (by norm_num) (sub_pos.2 ((div_lt_one hq_pos).2 (Nat.cast_lt.2 hdq)))
  have hcard_pos : (0 : ℝ) <
      (#{s : Fin (largeFieldSeedExp (Fintype.card F) n d 1) → F |
        MvPolynomial.eval (largeFieldLowDegreeHSG F n d 1 s) P ≠ 0} : ℝ) :=
    (div_pos_iff_of_pos_right (pow_pos hq_pos _)).1
      (hpos.trans_le (largeFieldLowDegreeHSG_density_ge F n d 1 hdq hP hP0))
  obtain ⟨s, hs⟩ := Finset.card_pos.1 (Nat.cast_pos.1 hcard_pos)
  exact ⟨largeFieldLowDegreeHSG F n d 1 s,
    mem_image_of_mem (largeFieldLowDegreeHSG F n d 1) (mem_univ s), (mem_filter.1 hs).2⟩

/-- Elementary non-triviality of `largeFieldSeedExp`: for every `q ≥ 2`, `d < q`, `t : ℕ`, and
base `B ≥ 2` (in particular both `B = d + 1` for `d ≥ 1` and `B = q`), the hitting-set cardinality
`q ^ largeFieldSeedExp q n d t` strictly beats `B ^ n` (and `largeFieldSeedExp q n d t < n`) for
all sufficiently large `n`. -/
theorem exists_n_largeField_beats_pow {q d t B : ℕ} (hq : 2 ≤ q) (hdq : d < q) (hB : 2 ≤ B) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      largeFieldSeedExp q n d t < n ∧ q ^ largeFieldSeedExp q n d t < B ^ n := by
  have _ := hdq
  set k := largeFieldNumDirs q d t
  set c := Nat.clog 2 q
  have hq_le_2c : q ≤ 2 ^ c := Nat.le_pow_clog one_lt_two q
  set C := max 1 (k * (c + 1))
  have hexp_dom (u : ℕ) : C * (2 * (2 * C + 5 + u + 2) + 1) < 2 ^ (2 * C + 5 + u) := by
    induction u with
    | zero =>
      have h2C : C + 1 ≤ 2 ^ C := Nat.lt_pow_self one_lt_two
      have hpow : 32 * (C + 1) ^ 2 ≤ 2 ^ (2 * C + 5) := by
        rw [pow_add, mul_comm 2 C, pow_mul, mul_comm _ (2 ^ 5)]
        exact Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h2C 2)
      have hpoly : C * (2 * (2 * C + 5 + 0 + 2) + 1) ≤ 15 * (C + 1) ^ 2 :=
        (Nat.mul_le_mul (Nat.le_succ C) (by omega : 2 * (2 * C + 5 + 0 + 2) + 1 ≤ 15 * (C + 1)))
          |>.trans (by rw [show (C + 1) * (15 * (C + 1)) = 15 * (C + 1) ^ 2 by ring])
      have hpos : 0 < (C + 1) ^ 2 := pow_pos (Nat.succ_pos C) 2
      change _ < 2 ^ (2 * C + 5)
      omega
    | succ u ih =>
      have hstep : 2 ^ (2 * C + 5 + (u + 1)) = 2 * 2 ^ (2 * C + 5 + u) := by
        rw [← add_assoc, pow_succ']
      have hlin : C * (2 * (2 * C + 5 + (u + 1) + 2) + 1) ≤
          2 * (C * (2 * (2 * C + 5 + u + 2) + 1)) := by
        rw [← mul_assoc, mul_comm 2 C, mul_assoc]
        exact Nat.mul_le_mul_left C (by omega)
      omega
  refine ⟨2 ^ (2 * C + 6), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos two_pos _) hn
  set r := Nat.clog 2 (2 * n)
  have hr_ge : 2 * C + 7 ≤ r := by
    calc 2 * C + 7 = Nat.clog 2 (2 ^ (2 * C + 7)) := (Nat.clog_pow 2 _ one_lt_two).symm
      _ ≤ Nat.clog 2 (2 * n) := Nat.clog_mono_right 2 (by
          rw [show 2 * C + 7 = (2 * C + 6) + 1 by omega, pow_succ']
          exact Nat.mul_le_mul_left 2 hn)
  have hr2_lt : 2 ^ (r - 2) < n := by
    have h1 : 2 ^ (r - 1) < 2 * n := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < 2 * n)
    have h2 : 2 * 2 ^ (r - 2) = 2 ^ (r - 1) := by
      rw [← pow_succ', show (r - 2) + 1 = r - 1 by omega]
    omega
  have he_le_r : largeFieldExtDeg q n ≤ r :=
    max_le (by omega) ((Nat.clog_le_iff_le_pow (by omega : 1 < q)).2
      ((Nat.le_pow_clog one_lt_two (2 * n)).trans (Nat.pow_le_pow_left hq r)))
  have hdom : C * (2 * r + 1) < n := by
    have h := hexp_dom (r - 2 - (2 * C + 5))
    rw [Nat.add_sub_cancel' (by omega : 2 * C + 5 ≤ r - 2), show r - 2 + 2 = r by omega] at h
    exact h.trans hr2_lt
  have hseed_lt : largeFieldSeedExp q n d t < n :=
    (Nat.mul_le_mul ((Nat.le_mul_of_pos_right k (Nat.succ_pos c)).trans (le_max_right 1 _))
      (by omega : 2 * largeFieldExtDeg q n + 1 ≤ 2 * r + 1)).trans_lt hdom
  have hexp_lt : c * largeFieldSeedExp q n d t < n := by
    have hmul : c * largeFieldSeedExp q n d t = (k * c) * (2 * largeFieldExtDeg q n + 1) := by
      dsimp only [largeFieldSeedExp]; ring
    rw [hmul]
    exact (Nat.mul_le_mul ((Nat.mul_le_mul_left k (Nat.le_succ c)).trans (le_max_right 1 _))
      (by omega)).trans_lt hdom
  refine ⟨hseed_lt, ?_⟩
  calc q ^ largeFieldSeedExp q n d t
      ≤ (2 ^ c) ^ largeFieldSeedExp q n d t := Nat.pow_le_pow_left hq_le_2c _
    _ = 2 ^ (c * largeFieldSeedExp q n d t) := (pow_mul 2 c _).symm
    _ < 2 ^ n := Nat.pow_lt_pow_right one_lt_two hexp_lt
    _ ≤ B ^ n := Nat.pow_le_pow_left hB n

end Cslib.Circuits.Arithmetic
