/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.Sumcheck
public import CslibFrontier.Crypto.Protocols.Spartan.AffineIOP
public import CslibFrontier.Crypto.Protocols.Spartan.MultilinearPCS
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Zero-Knowledge Sumcheck Blinding for Spartan (`Spartan/ZKBlinding`)

This module formalizes **separable masking-polynomial zero-knowledge blinding** for the sumcheck
protocol and specializes it to the outer (degree-3) and inner (degree-2) sumchecks of sparse affine
Spartan (motivated by Setty [Setty2020], CRYPTO 2020, `doi:10.1007/978-3-030-56877-1_25`, and the
Chiesa–Forbes–Spooner / Hyrax masking-polynomial technique; original formalization, not a
primary-source audited `register_result` theorem — see `#13571`):

1. **Separable masking polynomials (`MaskCoins`, `maskPoly`, `maskSum`, `maskPolyCoeffs`)**:
   * A masking polynomial in `n` variables of individual degree at most `d` has the separable form
     `g(X₁, …, Xₙ) = a₀ + ∑_{i < n} ∑_{j < d} a_{i,j} * X_i^{j+1}`, parameterized by `1 + n * d`
     field elements (`MaskCoins F n d`).
   * Its Boolean-hypercube sum is `maskSum a = 2^n * a₀ + ∑_i 2^{n-1} * ∑_j a_{i,j}`
     (`partialSum_maskPoly_zero`), its individual degrees are at most `d` (`degreeOf_maskPoly_le`),
     and `maskPolyCoeffs` recovers `a` exactly (`maskPolyCoeffs_maskPoly`, `maskPoly_injective`).
   * **Triangular affine decoupling (`coeff_roundPoly_blinded_succ`, `maskToTranscriptEquiv`)**:
     in round `i < n` of sumcheck on `ρ * P + maskPoly a`, the `(j + 1)`-st coefficient of the
     round polynomial is `ρ * (roundPoly P r).coeff (j + 1) + 2^{n - (i + 1)} * a.coeffs i j`.
     Over any field with `(2 : F) ≠ 0`, the constant term of any degree-`≤ d` polynomial satisfying
     `g(0) + g(1) = e` is uniquely determined by `e` and its higher coefficients
     (`eq_polyOfSumAndHighCoeffs`), yielding an explicit bijection
     `maskToTranscriptEquiv : MaskCoins F n d ≃ F × (Fin n → Fin d → F)` for every fixed `(P, ρ, r)`
     (including `ρ = 0`).
2. **Linear-size masking polynomial commitments (`directMaskPCS`, `pedersenMaskPCS`)**:
   * `directMaskPCS`: transparent `PolyCommitScheme` for separable masking polynomials with
     `EvalComplete` and unconditional `CommitmentBinding`.
   * `PedersenMaskKey`, `pedersenMaskCommit`, `pedersenMaskPCS`: Pedersen commitment with
     `1 + n * d + 1` generators (instantiating the shared `VectorPedersenKey` /
     `vectorPedersenCommit` machinery of `Spartan/MultilinearPCS`), proving `EvalComplete`, exact
     `PerfectHiding` when all basis generators lie in the `F`-span of `key.blind`
     (`pedersenMaskPCS_perfectHiding`), and a commitment-binding reduction to nontrivial
     discrete-logarithm relations (`succProbability_pedersenMask_commitmentBinding_le`).
3. **Zero-knowledge blinded sumcheck (`zkSumcheckReduction`, `zkSumcheckVerifier`,
   `zkSumcheckSim`)**:
   * Round 0 sends `(c_g := maskSum a, comm_g := Com.commit (maskPoly a) rand)` for uniform
     `a ← MaskCoins F n d` and `rand ← randSampler`; the verifier sends uniform `ρ : F`; Stage 2
     runs `n` rounds of canonical `Sumcheck.round d` on `C ρ * poly x w + maskPoly a` with initial
     claim `ρ * claimVal x + c_g` and named Stage-1 header `ZKSumcheckHeader`.
   * `zkSumcheck_complete`: exact `0`-error completeness.
   * `zkSumcheck_rbrSound`, `zkSumcheck_sound`, `zkSumcheck_sound_le`: round-by-round and total
     soundness with error `(n * d + 1) / |F|` under `Com.CommitmentBinding`.
   * `zkSumcheck_perfectHVZK`: exact `0`-error `Reduction.PerfectHVZK` under `(2 : F) ≠ 0` and
     `Com.PerfectHiding randSampler`.
   * `zkSumcheck_hvzk_of_statHiding`: `δ`-statistical `Reduction.HVZK` under `(2 : F) ≠ 0` and
     `Com.StatHiding randSampler δ`.
4. **Spartan outer (degree-3) and inner (degree-2) ZK-blinded sumcheck specializations**:
   * `affineOuterPoly`, `spartanOuterZKSumcheck`: degree-3, `(s + 1)`-variable outer zero-check
     (`claimVal = 0`) with completeness, exact `PerfectHVZK` / statistical `HVZK`, and RBR soundness
     `(3 * (s + 1) + 1) / |F|` on the same verifier.
   * `affineInnerPoly`, `affineInnerShiftedPoly`, `spartanInnerRelIn`, `spartanInnerZKSumcheck`:
     degree-2, `(s + 1)`-variable inner sumcheck shifted by a secret claimed inner-fold sum
     `vClaim` (witness `(w, vClaim)`, non-vacuous input relation
     `Sumcheck.partialSum (affineInnerPoly x w rx r) Fin.elim0 = vClaim`), so `claimVal = 0` stays
     public while `vClaim` stays hidden, with completeness, exact `PerfectHVZK` / statistical
     `HVZK`, and RBR soundness `(2 * (s + 1) + 1) / |F|` all governing the exact same verifier and
     shifted polynomial.

## Scope and model boundary

* This module is an original formalization motivated by [Setty2020] (the conference PDF was not
  audited locally; no internal PDF theorem/section locators are claimed).
* Over any field `F` (`|F| ≥ 2`), `Com.CommitmentBinding` (required by `zkSumcheck_rbrSound`) and
  `Com.PerfectHiding` / `Com.StatHiding randSampler δ` for any `δ < 1` (required by
  `zkSumcheck_perfectHVZK` / `zkSumcheck_hvzk_of_statHiding`) are **mutually exclusive** for any
  single commitment scheme `Com`: `0 = maskPoly 0` and `C 1 = maskPoly ⟨1, 0⟩` are distinct valid
  masking polynomials, so perfect binding forces disjoint commitment supports and statistical
  distance `1`. Soundness and HVZK are therefore proved in separate information-theoretic regimes
  (`directMaskPCS` witnesses `CommitmentBinding`; `pedersenMaskPCS` witnesses `PerfectHiding` plus
  DL-reduced computational binding); simultaneous computational soundness and hiding requires a
  computational commitment-collision bad-event reduction (tracked in `#13571`).
* `pedersenMaskPCS.openEval` reveals `(maskPolyCoeffs p, r)` in the clear and is not a hiding
  evaluation proof.
* `zkSumcheckReduction` reduces a hypercube sum claim `∑_b P(b) = v` to the blinded final
  evaluation relation `eval r (C ρ * P + g) = e_n` against the committed masking polynomial `g`.
  `spartanOuterZKSumcheck_rbrSound` and `spartanInnerZKSumcheck_rbrSound` fix the witness `w` (and
  secret claimed inner sum `vClaim`) in the verifier's soundness language; end-to-end outer-to-inner
  claim linking and Fiat–Shamir ROM NIZK compilation are tracked in `#13571`.

## Main definitions

* `Cslib.Crypto.Protocols.Spartan.MaskCoins`, `.maskCoinsEquivProd`, `.MaskCoins.toVec`,
  `.maskPoly`, `.maskSum`, `.maskPolyCoeffs`, `.polyOfSumAndHighCoeffs`, `.maskToTranscriptEquiv`.
* `Cslib.Crypto.Protocols.Spartan.directMaskPCS`, `.PedersenMaskKey`, `.pedersenMaskCommit`,
  `.IsMaskDLRelation`, `.pedersenMaskPCS`, `.pedersenMaskCollisionToDL`.
* `Cslib.Crypto.Protocols.Spartan.zkMaskSpec`, `.zkSumcheckSpec`, `.ZKSumcheckHeader`,
  `.ZKSumcheckMid`, `.ZKSumcheckEnd`, `.zkMaskVerifier`, `.zkSumcheckVerifier`,
  `.zkSumcheckReduction`, `.zkSumcheckRbrError`, `.zkSumcheckRelIn`, `.zkSumcheckRelOut`,
  `.zkSumcheckSim`.
* `Cslib.Crypto.Protocols.Spartan.affineOuterPoly`, `.spartanOuterZKSumcheck`,
  `.affineInnerPoly`, `.affineInnerShiftedPoly`, `.spartanInnerRelIn`, `.spartanInnerZKSumcheck`.

## Main results

* `degreeOf_maskPoly_le`, `partialSum_maskPoly_zero`, `coeff_roundPoly_maskPoly_succ`,
  `coeff_roundPoly_blinded_succ`, `eq_polyOfSumAndHighCoeffs`, `maskPolyCoeffs_maskPoly`.
* `directMaskPCS_evalComplete`, `directMaskPCS_commitmentBinding`,
  `pedersenMaskPCS_evalComplete`, `pedersenMaskPCS_perfectHiding`,
  `succProbability_pedersenMask_commitmentBinding_le`.
* `zkSumcheck_complete`, `zkSumcheck_rbrSound`, `sum_zkSumcheckRbrError`, `zkSumcheck_sound`,
  `zkSumcheck_sound_le`, `zkSumcheck_perfectHVZK`, `zkSumcheck_hvzk_of_statHiding`.
* `spartanOuterZKSumcheck_complete`, `spartanOuterZKSumcheck_rbrSound`,
  `spartanOuterZKSumcheck_perfectHVZK`, `spartanOuterZKSumcheck_hvzk_of_statHiding`,
  `spartanInnerZKSumcheck_complete`, `spartanInnerZKSumcheck_rbrSound`,
  `spartanInnerZKSumcheck_perfectHVZK`, `spartanInnerZKSumcheck_hvzk_of_statHiding`.

## References

* S. Setty, *Spartan: Efficient and General-Purpose zkSNARKs Without Trusted Setup* ([Setty2020],
  CRYPTO 2020, doi:10.1007/978-3-030-56877-1_25).
-/

public section

namespace Cslib.Crypto.Protocols.Spartan

open MvPolynomial Cslib Cslib.BitString Cslib.Interactive Cslib.Interactive.Spec
open Cslib.Crypto.Protocols Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Separable Masking Polynomials and Triangular Decoupling -/

section MaskingPolynomials

/-- Randomness coins defining a separable `n`-variate masking polynomial of individual degree at
most `d`: a constant term `constTerm` and `n * d` higher univariate coefficients `coeffs i j` for
monomial `X i ^ (j + 1)`. -/
@[ext]
structure MaskCoins (F : Type) (n d : ℕ) where
  /-- Constant coefficient `a₀`. -/
  constTerm : F
  /-- Higher univariate coefficients `a_{i, j}` on `X i ^ (j.val + 1)`. -/
  coeffs : Fin n → Fin d → F
  deriving DecidableEq

/-- Canonical equivalence between `MaskCoins F n d` and `F × (Fin n → Fin d → F)`. -/
@[expose] def maskCoinsEquivProd (F : Type) (n d : ℕ) :
    MaskCoins F n d ≃ F × (Fin n → Fin d → F) where
  toFun a := (a.constTerm, a.coeffs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {F : Type} [Fintype F] {n d : ℕ} : Fintype (MaskCoins F n d) :=
  Fintype.ofEquiv _ (maskCoinsEquivProd F n d).symm

instance {F : Type} [h : Nonempty F] {n d : ℕ} : Nonempty (MaskCoins F n d) :=
  let ⟨x⟩ := h; ⟨⟨x, fun _ _ => x⟩⟩

instance {F : Type} [Zero F] {n d : ℕ} : Zero (MaskCoins F n d) :=
  ⟨⟨0, fun _ _ => 0⟩⟩

/-- Constant term of the zero masking coins. -/
@[simp, scoped grind =]
theorem MaskCoins.zero_constTerm {F : Type} [Zero F] {n d : ℕ} :
    (0 : MaskCoins F n d).constTerm = 0 := by
  rfl

/-- Higher coefficients of the zero masking coins. -/
@[simp, scoped grind =]
theorem MaskCoins.zero_coeffs {F : Type} [Zero F] {n d : ℕ} (i : Fin n) (j : Fin d) :
    (0 : MaskCoins F n d).coeffs i j = 0 := by
  rfl

/-- Flatten `MaskCoins F n d` into a vector indexed by `Unit ⊕ (Fin n × Fin d)`. -/
@[expose] def MaskCoins.toVec {F : Type} {n d : ℕ} (a : MaskCoins F n d) :
    Unit ⊕ (Fin n × Fin d) → F
  | .inl () => a.constTerm
  | .inr (i, j) => a.coeffs i j

/-- Separable masking polynomial
`a.constTerm + ∑ i : Fin n, ∑ j : Fin d, C (a.coeffs i j) * X i ^ (j.val + 1)`. -/
@[expose] noncomputable def maskPoly {F : Type} [CommRing F] {n d : ℕ}
    (a : MaskCoins F n d) : MvPolynomial (Fin n) F :=
  C a.constTerm + ∑ i : Fin n, ∑ j : Fin d, C (a.coeffs i j) * X i ^ (j.val + 1)

/-- Closed-form Boolean-hypercube sum of `maskPoly a`:
`2 ^ n * a.constTerm + ∑ i, 2 ^ (n - 1) * ∑ j, a.coeffs i j`. -/
@[expose] def maskSum {F : Type} [CommRing F] {n d : ℕ} (a : MaskCoins F n d) : F :=
  (2 : F) ^ n * a.constTerm + ∑ i : Fin n, (2 : F) ^ (n - 1) * ∑ j : Fin d, a.coeffs i j

/-- Extract the constant and univariate `X i ^ (j + 1)` coefficients of an `n`-variate polynomial
into `MaskCoins F n d`. -/
@[expose] noncomputable def maskPolyCoeffs {F : Type} [CommRing F] {n d : ℕ}
    (p : MvPolynomial (Fin n) F) : MaskCoins F n d where
  constTerm := p.coeff 0
  coeffs i j := p.coeff (Finsupp.single i (j.val + 1))

/-- The zero masking coins produce the zero polynomial. -/
@[simp, scoped grind =]
theorem maskPoly_zero {F : Type} [CommRing F] {n d : ℕ} :
    maskPoly (0 : MaskCoins F n d) = 0 := by
  simp [maskPoly]

/-- The zero masking coins have zero hypercube sum. -/
@[simp, scoped grind =]
theorem maskSum_zero {F : Type} [CommRing F] {n d : ℕ} :
    maskSum (0 : MaskCoins F n d) = 0 := by
  simp [maskSum]

private theorem coeff_C_mul_X_pow {F : Type} [CommRing F] {n : ℕ} (c : F) (i : Fin n) (k : ℕ)
    (m : Fin n →₀ ℕ) :
    (C c * (X i : MvPolynomial (Fin n) F) ^ k).coeff m =
      if m = Finsupp.single i k then c else 0 := by
  simp only [X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]

/-- `maskPolyCoeffs` is a left inverse to `maskPoly`. -/
@[simp, scoped grind =]
theorem maskPolyCoeffs_maskPoly {F : Type} [CommRing F] {n d : ℕ}
    (a : MaskCoins F n d) : maskPolyCoeffs (maskPoly a) = a := by
  ext
  · simp only [maskPolyCoeffs, maskPoly, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
      coeff_zero_C, coeff_sum, coeff_C_mul_X_pow]
    have h0 (i : Fin n) (j : Fin d) : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i (j.val + 1) := by
      intro h
      have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
      simp at hi
    have hsum : (∑ i : Fin n, ∑ j : Fin d,
        if (0 : Fin n →₀ ℕ) = Finsupp.single i (j.val + 1) then a.coeffs i j else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ite_eq_right (h0 i j)
    rw [hsum, add_zero]
  · rename_i i j
    simp only [maskPolyCoeffs, maskPoly, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply,
      coeff_C, coeff_sum, coeff_C_mul_X_pow]
    have hne : Finsupp.single i (j.val + 1) ≠ (0 : Fin n →₀ ℕ) := by
      intro h
      have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
      simp at hi
    rw [ite_eq_right hne, zero_add]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        refine ite_eq_right fun h => hj' (Fin.ext ?_)
        have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
        simp only [Finsupp.single_eq_same] at hi
        omega
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun j' _ => ite_eq_right fun h => hi' ?_
      have hi := congrArg (fun f : Fin n →₀ ℕ => f i) h
      simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hi')] at hi
      omega
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Distinct `MaskCoins` yield distinct masking polynomials. -/
theorem maskPoly_injective {F : Type} [CommRing F] {n d : ℕ} :
    Function.Injective (maskPoly (F := F) (n := n) (d := d)) :=
  Function.LeftInverse.injective maskPolyCoeffs_maskPoly

private theorem degreeOf_sum_le {F : Type} [CommRing F] {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → MvPolynomial (Fin n) F) (i : Fin n) (b : ℕ)
    (h : ∀ x ∈ s, (f x).degreeOf i ≤ b) : (∑ x ∈ s, f x).degreeOf i ≤ b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (degreeOf_add_le i _ _).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- Every variable has individual degree at most `d` in `maskPoly a`. -/
theorem degreeOf_maskPoly_le {F : Type} [CommRing F] {n d : ℕ}
    (a : MaskCoins F n d) (i : Fin n) : (maskPoly a).degreeOf i ≤ d := by
  unfold maskPoly
  refine (degreeOf_add_le i _ _).trans (max_le (by simp) ?_)
  refine degreeOf_sum_le Finset.univ _ i d fun k _ => ?_
  refine degreeOf_sum_le Finset.univ _ i d fun j _ => ?_
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [X_pow_eq_monomial, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm => ?_
  have hm' : m = Finsupp.single k (j.val + 1) := by
    rw [mem_support_iff, coeff_monomial] at hm
    by_contra hne
    exact hm (ite_eq_right hne)
  subst hm'
  by_cases hki : k = i
  · subst hki; simp [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hki)]; exact Nat.zero_le d

private theorem sum_bitPoint_pow_succ {F : Type} [CommRing F] {n : ℕ} (i : Fin n) (m : ℕ) :
    ∑ b : Fin n → Bool, bitPoint (R := F) b i ^ (m + 1) = (2 : F) ^ (n - 1) := by
  have hterm (b : Fin n → Bool) :
      bitPoint (R := F) b i ^ (m + 1) = if b i then 1 else 0 := by
    simp only [bitPoint, bitVal]
    cases b i
    · simp [zero_pow (Nat.succ_ne_zero m)]
    · simp
  simp_rw [hterm]
  let e : (Fin n → Bool) ≃ Bool × ({j : Fin n // j ≠ i} → Bool) :=
    Equiv.piSplitAt i (fun _ => Bool)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hhead (c : Bool) (rest : {j : Fin n // j ≠ i} → Bool) : e.symm (c, rest) i = c := by
    simp [e, Equiv.piSplitAt]
  simp_rw [hhead]
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, mul_zero, add_zero, Fintype.card_fun, Fintype.card_bool]
  have hcard : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- The Boolean-hypercube sum of `maskPoly a` equals `maskSum a`. -/
@[simp, scoped grind =]
theorem partialSum_maskPoly_zero {F : Type} [Field F] {n d : ℕ} (a : MaskCoins F n d) :
    Sumcheck.partialSum (maskPoly a) Fin.elim0 = maskSum a := by
  rw [Sumcheck.partialSum_zero_eq_sum]
  simp only [maskPoly, maskSum, map_add, map_sum, map_mul, map_pow, eval_C, eval_X,
    Finset.sum_add_distrib]
  congr 1
  · simp [Fintype.card_bool]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, sum_bitPoint_pow_succ, mul_comm]

/-- In round `i < n`, the `(j + 1)`-st coefficient of `roundPoly (maskPoly a) r` depends only on
`a.coeffs ⟨i, hi⟩ j`, scaled by `2 ^ (n - (i + 1))`. -/
theorem coeff_roundPoly_maskPoly_succ {F : Type} [Field F] {n d i : ℕ} (hi : i < n)
    (a : MaskCoins F n d) (r : Fin i → F) (j : Fin d) :
    (Sumcheck.roundPoly (maskPoly a) r).coeff (j.val + 1) =
      (2 : F) ^ (n - (i + 1)) * a.coeffs ⟨i, hi⟩ j := by
  have hsumCoeff {ι : Type} (s : Finset ι) (f : ι → Polynomial F) (m : ℕ) :
      (∑ x ∈ s, f x).coeff m = ∑ x ∈ s, (f x).coeff m :=
    map_sum (Polynomial.lcoeff F m) f s
  rw [Sumcheck.roundPoly, hsumCoeff]
  have hcongr : (∑ b : Fin (n - (i + 1)) → Bool,
      (MvPolynomial.aeval (fun k : Fin n =>
        if h : k.val < i then Polynomial.C (r ⟨k.val, h⟩)
        else if h' : k.val = i then Polynomial.X
        else Polynomial.C (if b ⟨k.val - (i + 1), by omega⟩ then 1 else 0))
        (maskPoly a)).coeff (j.val + 1)) =
      ∑ _b : Fin (n - (i + 1)) → Bool, a.coeffs ⟨i, hi⟩ j := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [maskPoly, map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X,
      Polynomial.algebraMap_eq, Polynomial.coeff_add, hsumCoeff,
      Polynomial.coeff_C_succ, zero_add]
    rw [Finset.sum_eq_single (⟨i, hi⟩ : Fin n)]
    · have hni : ¬ i < i := Nat.lt_irrefl i
      simp only [hni, ↓reduceDIte]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        have hne : j.val + 1 ≠ j'.val + 1 := fun h => hj' (Fin.ext (by omega))
        rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro k _ hk
      have hkval : k.val ≠ i := fun h => hk (Fin.ext h)
      refine Finset.sum_eq_zero fun j' _ => ?_
      by_cases hlt : k.val < i
      · simp only [hlt, ↓reduceDIte, ← Polynomial.C_pow, ← Polynomial.C_mul,
          Polynomial.coeff_C_succ]
      · simp only [hlt, hkval, ↓reduceDIte, ← Polynomial.C_pow, ← Polynomial.C_mul,
          Polynomial.coeff_C_succ]
    · intro h; exact absurd (Finset.mem_univ (⟨i, hi⟩ : Fin n)) h
  rw [hcongr]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

/-- **Decoupling identity for blinded sumcheck**: in round `i < n`, the `(j + 1)`-st coefficient
of `roundPoly (C ρ * P + maskPoly a) r` is an invertible affine shift of `a.coeffs ⟨i, hi⟩ j`. -/
theorem coeff_roundPoly_blinded_succ {F : Type} [Field F] {n d i : ℕ} (hi : i < n)
    (P : MvPolynomial (Fin n) F) (ρ : F) (a : MaskCoins F n d) (r : Fin i → F) (j : Fin d) :
    (Sumcheck.roundPoly (C ρ * P + maskPoly a) r).coeff (j.val + 1) =
      ρ * (Sumcheck.roundPoly P r).coeff (j.val + 1) +
        (2 : F) ^ (n - (i + 1)) * a.coeffs ⟨i, hi⟩ j := by
  rw [Sumcheck.roundPoly_add, Sumcheck.roundPoly_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, coeff_roundPoly_maskPoly_succ hi]

/-- Reconstruct the unique univariate polynomial of degree at most `d` whose values at `0` and `1`
sum to `e` and whose coefficients on `X ^ (j + 1)` are `hi j` (over a field with `2 ≠ 0`). -/
@[expose] noncomputable def polyOfSumAndHighCoeffs {F : Type} [Field F] {d : ℕ}
    (e : F) (hi : Fin d → F) : Polynomial F :=
  Polynomial.C ((2 : F)⁻¹ * (e - ∑ j : Fin d, hi j)) +
    ∑ j : Fin d, Polynomial.C (hi j) * Polynomial.X ^ (j.val + 1)

/-- `polyOfSumAndHighCoeffs e hi` has degree at most `d`. -/
theorem natDegree_polyOfSumAndHighCoeffs_le {F : Type} [Field F] {d : ℕ}
    (e : F) (hi : Fin d → F) : (polyOfSumAndHighCoeffs e hi).natDegree ≤ d := by
  unfold polyOfSumAndHighCoeffs
  nat_degree

/-- Over a field with `2 ≠ 0`, `polyOfSumAndHighCoeffs e hi` satisfies `g(0) + g(1) = e`. -/
@[simp, scoped grind =]
theorem eval_zero_add_one_polyOfSumAndHighCoeffs {F : Type} [Field F] {d : ℕ}
    (h2 : (2 : F) ≠ 0) (e : F) (hi : Fin d → F) :
    (polyOfSumAndHighCoeffs e hi).eval 0 + (polyOfSumAndHighCoeffs e hi).eval 1 = e := by
  simp only [polyOfSumAndHighCoeffs, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero, one_pow, mul_one]
  field_simp [h2]
  ring

/-- The `(j + 1)`-st coefficient of `polyOfSumAndHighCoeffs e hi` is `hi j`. -/
@[simp, scoped grind =]
theorem coeff_polyOfSumAndHighCoeffs_succ {F : Type} [Field F] {d : ℕ}
    (e : F) (hi : Fin d → F) (j : Fin d) :
    (polyOfSumAndHighCoeffs e hi).coeff (j.val + 1) = hi j := by
  have hsumCoeff {ι : Type} (s : Finset ι) (f : ι → Polynomial F) (m : ℕ) :
      (∑ x ∈ s, f x).coeff m = ∑ x ∈ s, (f x).coeff m :=
    map_sum (Polynomial.lcoeff F m) f s
  simp only [polyOfSumAndHighCoeffs, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
    hsumCoeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    have hne : j.val + 1 ≠ j'.val + 1 := fun h => hj' (Fin.ext (by omega))
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **Uniqueness of round polynomials**: over a field with `2 ≠ 0`, every univariate polynomial `g`
of degree at most `d` with `g(0) + g(1) = e` equals `polyOfSumAndHighCoeffs e` applied to its
higher coefficients `fun j : Fin d => g.coeff (j + 1)`. -/
theorem eq_polyOfSumAndHighCoeffs {F : Type} [Field F] {d : ℕ} (h2 : (2 : F) ≠ 0)
    {g : Polynomial F} {e : F} (hdeg : g.natDegree ≤ d) (hsum : g.eval 0 + g.eval 1 = e) :
    g = polyOfSumAndHighCoeffs e (fun j : Fin d => g.coeff (j.val + 1)) := by
  ext m
  cases m with
  | zero =>
    have heval0 : g.eval 0 = g.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero g).symm
    have heval1 : g.eval 1 = g.coeff 0 + ∑ j : Fin d, g.coeff (j.val + 1) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ']
      simp only [one_pow, mul_one, add_comm]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun k => g.coeff (k + 1)) d]
    have hcoeff0 :
        (polyOfSumAndHighCoeffs e (fun j : Fin d => g.coeff (j.val + 1))).coeff 0 =
          (2 : F)⁻¹ * (e - ∑ j : Fin d, g.coeff (j.val + 1)) := by
      simp [polyOfSumAndHighCoeffs]
    rw [hcoeff0]
    rw [heval0, heval1] at hsum
    have h2c : (2 : F) * g.coeff 0 = e - ∑ j : Fin d, g.coeff (j.val + 1) := by
      rw [← hsum]; ring
    rw [← h2c, inv_mul_cancel_left₀ h2]
  | succ k =>
    by_cases hk : k < d
    · exact (coeff_polyOfSumAndHighCoeffs_succ e (fun j : Fin d => g.coeff (j.val + 1))
        ⟨k, hk⟩).symm
    · have hgt : g.natDegree < k + 1 := by omega
      have hgt' : (polyOfSumAndHighCoeffs e (fun j : Fin d => g.coeff (j.val + 1))).natDegree <
          k + 1 := lt_of_le_of_lt (natDegree_polyOfSumAndHighCoeffs_le e _) (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt']

/-- Prefix of `r : Fin n → F` of length `i ≤ n`. -/
private def prefixChallenge {F : Type} {n : ℕ} (i : ℕ) (hi : i ≤ n) (r : Fin n → F) :
    Fin i → F :=
  fun k => r ⟨k.val, lt_of_lt_of_le k.isLt hi⟩

/-- **Triangular affine bijection**: for any fixed polynomial `P`, fold challenge `ρ` (including
`ρ = 0`), and sumcheck challenges `r : Fin n → F`, over any field with `2 ≠ 0`, the map sending
`MaskCoins` to
`(maskSum a, fun i j => (roundPoly (C ρ * P + maskPoly a) (prefix i r)).coeff (j + 1))`
is a bijection `MaskCoins F n d ≃ F × (Fin n → Fin d → F)`. -/
@[expose] noncomputable def maskToTranscriptEquiv {F : Type} [Field F] {n d : ℕ}
    (h2 : (2 : F) ≠ 0) (P : MvPolynomial (Fin n) F) (ρ : F) (r : Fin n → F) :
    MaskCoins F n d ≃ F × (Fin n → Fin d → F) where
  toFun a :=
    (maskSum a, fun i j =>
      ρ * (Sumcheck.roundPoly P (fun k : Fin i.val => r ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)).coeff
          (j.val + 1) +
        (2 : F) ^ (n - (i.val + 1)) * a.coeffs i j)
  invFun p :=
    let coeffs' : Fin n → Fin d → F := fun i j =>
      ((2 : F) ^ (n - (i.val + 1)))⁻¹ *
        (p.2 i j - ρ * (Sumcheck.roundPoly P
          (fun k : Fin i.val => r ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)).coeff (j.val + 1))
    { constTerm :=
        ((2 : F) ^ n)⁻¹ * (p.1 - ∑ i : Fin n, (2 : F) ^ (n - 1) * ∑ j : Fin d, coeffs' i j)
      coeffs := coeffs' }
  left_inv a := by
    have hcoeff : ∀ i j,
        ((2 : F) ^ (n - (i.val + 1)))⁻¹ *
          ((ρ * (Sumcheck.roundPoly P
            (fun k : Fin i.val => r ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)).coeff (j.val + 1) +
            (2 : F) ^ (n - (i.val + 1)) * a.coeffs i j) -
            ρ * (Sumcheck.roundPoly P
              (fun k : Fin i.val => r ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)).coeff (j.val + 1)) =
          a.coeffs i j := fun i j => by
      rw [add_sub_cancel_left, inv_mul_cancel_left₀ (pow_ne_zero _ h2)]
    ext
    · dsimp only
      simp_rw [hcoeff]
      simp only [maskSum, add_sub_cancel_right, inv_mul_cancel_left₀ (pow_ne_zero _ h2)]
    · rename_i i j
      exact hcoeff i j
  right_inv p := by
    rcases p with ⟨c, hi⟩
    have hcoeff : ∀ i j,
        ρ * (Sumcheck.roundPoly P
          (fun k : Fin i.val => r ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)).coeff (j.val + 1) +
          (2 : F) ^ (n - (i.val + 1)) *
            (((2 : F) ^ (n - (i.val + 1)))⁻¹ *
              (hi i j - ρ * (Sumcheck.roundPoly P
                (fun k : Fin i.val => r ⟨k.val, Nat.lt_trans k.isLt i.isLt⟩)).coeff (j.val + 1))) =
          hi i j := fun i j => by
      rw [mul_inv_cancel_left₀ (pow_ne_zero _ h2), add_sub_cancel]
    refine Prod.ext ?_ (funext fun i => funext fun j => hcoeff i j)
    dsimp only [maskSum]
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ h2), sub_add_cancel]

end MaskingPolynomials

/-! ### Section 2: Linear-Size Masking Polynomial Commitment Schemes -/

section MaskingCommitments

/-- Transparent commitment scheme for separable masking polynomials (`ValidPoly` holds iff
`∃ a, p = maskPoly a`). Satisfies `EvalComplete` and unconditional `CommitmentBinding`. -/
@[expose] noncomputable def directMaskPCS (F : Type) [CommRing F] (n d : ℕ) :
    PolyCommitScheme (MvPolynomial (Fin n) F) Unit (Fin n → F) F (MaskCoins F n d) Unit where
  eval p r := MvPolynomial.eval r p
  ValidPoly p := ∃ a : MaskCoins F n d, p = maskPoly a
  commit p _ := maskPolyCoeffs p
  openEval p _ r := { value := MvPolynomial.eval r p, proof := () }
  verifyEval c r y _ :=
    open Classical in
    decide (MvPolynomial.eval r (maskPoly c) = y)

/-- `directMaskPCS` satisfies `EvalComplete`. -/
theorem directMaskPCS_evalComplete {F : Type} [CommRing F] (n d : ℕ) :
    (directMaskPCS F n d).EvalComplete := by
  rintro p _ r ⟨a, rfl⟩
  refine ⟨rfl, ?_⟩
  simp [directMaskPCS]

/-- `directMaskPCS` satisfies unconditional `CommitmentBinding`. -/
theorem directMaskPCS_commitmentBinding {F : Type} [CommRing F] (n d : ℕ) :
    (directMaskPCS F n d).CommitmentBinding := by
  rintro p₁ p₂ _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩ hcomm
  simp only [directMaskPCS, maskPolyCoeffs_maskPoly] at hcomm
  rw [hcomm]

/-- Key material for a linear-size (`1 + n * d + 1` generators) Pedersen hiding commitment to
separable masking polynomials over an `F`-module `G`. -/
abbrev PedersenMaskKey (F G : Type) (n d : ℕ) : Type :=
  VectorPedersenKey (Unit ⊕ (Fin n × Fin d)) F G

/-- Pedersen commitment to separable masking coins `a : MaskCoins F n d` with blinding `r : F`. -/
@[expose] def pedersenMaskCommit {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {n d : ℕ} (key : PedersenMaskKey F G n d) (a : MaskCoins F n d) (r : F) : G :=
  vectorPedersenCommit key a.toVec r

/-- Nontrivial discrete-logarithm relation among the generators of `PedersenMaskKey`. -/
@[expose] def IsMaskDLRelation {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {n d : ℕ} (key : PedersenMaskKey F G n d) (rel : (Unit ⊕ (Fin n × Fin d) → F) × F) : Prop :=
  IsVectorDLRelation key rel

/-- Linear-size Pedersen commitment scheme for separable masking polynomials. -/
@[expose] noncomputable def pedersenMaskPCS {F G : Type} [CommRing F] [AddCommGroup G]
    [Module F G] {n d : ℕ} (key : PedersenMaskKey F G n d) :
    PolyCommitScheme (MvPolynomial (Fin n) F) F (Fin n → F) F G (MaskCoins F n d × F) where
  eval p r := MvPolynomial.eval r p
  ValidPoly p := ∃ a : MaskCoins F n d, p = maskPoly a
  commit p r := pedersenMaskCommit key (maskPolyCoeffs p) r
  openEval p r z := { value := MvPolynomial.eval z p, proof := (maskPolyCoeffs p, r) }
  verifyEval c z y π :=
    open Classical in
    decide (pedersenMaskCommit key π.1 π.2 = c ∧ MvPolynomial.eval z (maskPoly π.1) = y)

/-- `pedersenMaskPCS` satisfies `EvalComplete`. -/
theorem pedersenMaskPCS_evalComplete {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {n d : ℕ} (key : PedersenMaskKey F G n d) :
    (pedersenMaskPCS key).EvalComplete := by
  rintro p r z ⟨a, rfl⟩
  refine ⟨rfl, ?_⟩
  simp [pedersenMaskPCS]

/-- **Exact perfect hiding of `pedersenMaskPCS`**: when all basis generators lie in the `F`-span
of `key.blind`, a uniform blinding scalar `r ← F` makes the commitment distribution independent of
the masking polynomial. -/
theorem pedersenMaskPCS_perfectHiding {F G : Type} [Field F] [Fintype F]
    [AddCommGroup G] [Module F G] {n d : ℕ} (key : PedersenMaskKey F G n d)
    (hspan : ∀ idx : Unit ⊕ (Fin n × Fin d), ∃ α : F, key.gens idx = α • key.blind) :
    (pedersenMaskPCS key).PerfectHiding (ProbComp.uniform F) := fun p₁ p₂ _ _ => by
  change (ProbComp.eval (ProbComp.uniform F)).map
      (vectorPedersenCommit key (maskPolyCoeffs (d := d) p₁).toVec) =
    (ProbComp.eval (ProbComp.uniform F)).map
      (vectorPedersenCommit key (maskPolyCoeffs (d := d) p₂).toVec)
  rw [vectorPedersenCommit_law_eq key hspan, vectorPedersenCommit_law_eq key hspan]

/-- Extract a candidate DL relation from a commitment collision on `pedersenMaskPCS`. -/
@[expose] noncomputable def pedersenMaskCollisionToDL {F : Type} [CommRing F] {n d : ℕ}
    (col : PolyCommitScheme.CommitmentCollision (MvPolynomial (Fin n) F) F) :
    (Unit ⊕ (Fin n × Fin d) → F) × F :=
  (fun idx => (maskPolyCoeffs (d := d) col.poly₁).toVec idx -
      (maskPolyCoeffs (d := d) col.poly₂).toVec idx,
    col.rand₁ - col.rand₂)

/-- Every valid commitment collision on `pedersenMaskPCS key` produces a nontrivial DL relation. -/
theorem isMaskDLRelation_of_collision {F G : Type} [CommRing F] [AddCommGroup G] [Module F G]
    {n d : ℕ} (key : PedersenMaskKey F G n d)
    {col : PolyCommitScheme.CommitmentCollision (MvPolynomial (Fin n) F) F}
    (hcol : (pedersenMaskPCS key).IsCommitmentCollision col) :
    IsMaskDLRelation key (pedersenMaskCollisionToDL col) := by
  rcases hcol with ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, hne, hcomm⟩
  refine isVectorDLRelation_of_commit_eq key (fun hvec => hne ?_) hcomm
  have ha : a₁ = a₂ := by
    ext
    · simpa [h₁, h₂, MaskCoins.toVec] using congrFun hvec (.inl ())
    · rename_i i j
      simpa [h₁, h₂, MaskCoins.toVec] using congrFun hvec (.inr (i, j))
  rw [h₁, h₂, ha]

/-- Concrete commitment-binding reduction for keyed `pedersenMaskPCS` families via
`PolyCommitScheme.succProbability_commitmentBindingGame_le`. -/
theorem succProbability_pedersenMask_commitmentBinding_le
    {Key F G : Type} [CommRing F] [AddCommGroup G] [DecidableEq G] [Module F G]
    {n d : ℕ} (setup : PMF Key) (pub : Key → PedersenMaskKey F G n d)
    [DecidableEq (MvPolynomial (Fin n) F)]
    [∀ pk : PedersenMaskKey F G n d, DecidablePred (pedersenMaskPCS pk).ValidPoly]
    (adversary : PedersenMaskKey F G n d →
      ProbComp (PolyCommitScheme.CommitmentCollision (MvPolynomial (Fin n) F) F)) :
    open Classical in
    (PolyCommitScheme.commitmentBindingGame setup pub
        (fun pk => pedersenMaskPCS pk) adversary).succProbability ≤
      (Game.witnessSearch setup pub
        (fun k rel => decide (IsMaskDLRelation (pub k) rel))
        (fun pk => pedersenMaskCollisionToDL <$> adversary pk)).succProbability := by
  classical
  exact PolyCommitScheme.succProbability_commitmentBindingGame_le setup pub
    (fun pk => pedersenMaskPCS pk)
    (fun k rel => decide (IsMaskDLRelation (pub k) rel))
    (fun _ => pedersenMaskCollisionToDL)
    (fun k _ col hcol => decide_eq_true (isMaskDLRelation_of_collision (pub k) hcol))
    adversary

end MaskingCommitments

/-! ### Section 3: Zero-Knowledge Blinded Sumcheck Reduction -/

section ZKSumcheck

variable {F Rand Commit Proof StmtIn WitIn : Type} [Field F] [Fintype F] [DecidableEq F]
  {n : ℕ}

/-- Stage-1 round specification for ZK-blinded sumcheck: prover sends `(c_g, comm_g)` (hypercube
sum and commitment to the masking polynomial `g`), verifier samples folding challenge `ρ : F`. -/
abbrev zkMaskSpec (F Commit : Type) : Spec :=
  [.prover (F × Commit) (OracleInterface.full (F × Commit)), .verifier F]

/-- Full round specification for `n`-variable ZK-blinded sumcheck: Stage 1 masking commitment + fold
challenge followed by `n` standard sumcheck rounds. -/
abbrev zkSumcheckSpec (F Commit : Type) [Semiring F] (n : ℕ) : Spec :=
  zkMaskSpec F Commit ++ iterSpec (fun _ => Sumcheck.roundSpec F) n

/-- Stage-1 transcript header carried into the `n` sumcheck rounds of `zkSumcheckReduction`:
input statement `stmt`, claimed masking sum `maskSum`, masking commitment `maskCommit`, and
verifier folding challenge `foldChallenge`. -/
@[ext]
structure ZKSumcheckHeader (F Commit StmtIn : Type) where
  /-- Input statement of the ZK-blinded sumcheck. -/
  stmt : StmtIn
  /-- Claimed Boolean-hypercube sum `c_g` of the masking polynomial. -/
  maskSum : F
  /-- Commitment `comm_g` to the masking polynomial. -/
  maskCommit : Commit
  /-- Verifier folding challenge `ρ`. -/
  foldChallenge : F

/-- Intermediate statement between Stage 1 (mask commitment and fold challenge `ρ`) and Stage 2
(`n` rounds of sumcheck): tags the round-0 sumcheck claim with `ZKSumcheckHeader`. -/
abbrev ZKSumcheckMid (F Commit StmtIn : Type) : Type :=
  Σ _ : ZKSumcheckHeader F Commit StmtIn, Sumcheck.Claim F 0

/-- Output statement of `n`-variable ZK-blinded sumcheck: tags the final evaluation claim
`Sumcheck.Claim F n` with `ZKSumcheckHeader`. -/
abbrev ZKSumcheckEnd (F Commit StmtIn : Type) (n : ℕ) : Type :=
  Σ _ : ZKSumcheckHeader F Commit StmtIn, Sumcheck.Claim F n

/-- Stage-1 witness-independent verifier: reads `(c_g, comm_g)` and outputs the folded initial
sumcheck claim `ρ * claimVal x + c_g`. -/
@[expose] noncomputable def zkMaskVerifier (F Commit StmtIn : Type) [Field F] [Fintype F]
    (claimVal : StmtIn → F) :
    Verifier OracleSpec.empty (zkMaskSpec F Commit) StmtIn (ZKSumcheckMid F Commit StmtIn) where
  samplers := (ProbComp.uniform F, ())
  decide x c := do
    let msg ← OracleComp.query (spec := OracleSpec.empty ⊕ₒ msgSpec (zkMaskSpec F Commit))
      (.inr (.inl ()))
    let ρ : F := c.1
    return some ⟨⟨x, msg.1, msg.2, ρ⟩, ⟨Fin.elim0, ρ * claimVal x + msg.1⟩⟩

/-- Witness-independent verifier for `n`-variable degree-`d` ZK-blinded sumcheck: composes
`zkMaskVerifier` with canonical `Sumcheck.bundleVerifier`. -/
noncomputable def zkSumcheckVerifier (F Commit StmtIn : Type) [Field F] [Fintype F]
    [DecidableEq F] (d n : ℕ) (claimVal : StmtIn → F) :
    Verifier OracleSpec.empty (zkSumcheckSpec F Commit n) StmtIn
      (ZKSumcheckEnd F Commit StmtIn n) :=
  (zkMaskVerifier F Commit StmtIn claimVal).append
    (Sumcheck.bundleVerifier F (ZKSumcheckHeader F Commit StmtIn) d n)

/-- Input relation for ZK-blinded sumcheck: the Boolean-hypercube sum of `poly x w` equals
`claimVal x`. -/
@[expose] def zkSumcheckRelIn (claimVal : StmtIn → F)
    (poly : StmtIn → WitIn → MvPolynomial (Fin n) F) (x : StmtIn) (w : WitIn) : Prop :=
  Sumcheck.partialSum (poly x w) Fin.elim0 = claimVal x

/-- Output relation for ZK-blinded sumcheck: there exists a valid committed degree-`≤ d` masking
polynomial `g` opening `y.1.maskCommit` such that
`(C y.1.foldChallenge * poly y.1.stmt w + g)(y.2.challenges) = y.2.value`. -/
@[expose] def zkSumcheckRelOut
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (d : ℕ) (poly : StmtIn → WitIn → MvPolynomial (Fin n) F)
    (y : ZKSumcheckEnd F Commit StmtIn n) (w : WitIn) : Prop :=
  ∃ g : MvPolynomial (Fin n) F, ∃ rand : Rand,
    Com.ValidPoly g ∧ (∀ i : Fin n, g.degreeOf i ≤ d) ∧
    Com.commit g rand = y.1.maskCommit ∧
    MvPolynomial.eval y.2.challenges (C y.1.foldChallenge * poly y.1.stmt w + g) = y.2.value

/-- Zero-knowledge blinded sumcheck interactive reduction over `zkSumcheckSpec F Commit n`.
Samples a fresh separable masking polynomial `maskPoly a` and commitment randomness
`rand ← randSampler`, sends `(maskSum a, Com.commit (maskPoly a) rand)`, receives folding
challenge `ρ`, and runs `n` rounds of canonical `Sumcheck.round d` on
`C ρ * poly x w + maskPoly a`. -/
noncomputable def zkSumcheckReduction
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ) (claimVal : StmtIn → F)
    (poly : StmtIn → WitIn → MvPolynomial (Fin n) F) :
    Reduction OracleSpec.empty OracleSpec.empty (zkSumcheckSpec F Commit n)
      StmtIn WitIn (ZKSumcheckEnd F Commit StmtIn n) WitIn where
  prover x w := do
    let a ← ProbOracleComp.sample (spec := OracleSpec.empty) (ProbComp.uniform (MaskCoins F n d))
    let rand ← ProbOracleComp.sample (spec := OracleSpec.empty) randSampler
    let c_g := maskSum a
    let comm_g := Com.commit (maskPoly a) rand
    return (show ProbOracleComp OracleSpec.empty
        ((F × Commit) × (F → ProbOracleComp OracleSpec.empty
          (ProverStrategy (ProbOracleComp OracleSpec.empty)
            (iterSpec (fun _ => Sumcheck.roundSpec F) n)
            (ZKSumcheckEnd F Commit StmtIn n × WitIn)))) from
      pure ((c_g, comm_g), fun ρ => do
        let st ← (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F)
            (S := Sumcheck.Claim F) (W := fun _ => Unit)
            (Sumcheck.round d (C ρ * poly x w + maskPoly a)) n).prover
          ⟨Fin.elim0, ρ * claimVal x + c_g⟩ ()
        ProverStrategy.bindLeaf (iterSpec (fun _ => Sumcheck.roundSpec F) n) st fun _ out =>
          pure ((⟨⟨x, c_g, comm_g, ρ⟩, out.1⟩ : ZKSumcheckEnd F Commit StmtIn n), w)))
  verifier := zkSumcheckVerifier F Commit StmtIn d n claimVal

/-- The verifier of `zkSumcheckReduction` is `zkSumcheckVerifier`, independent of `poly`, `Com`,
and `randSampler`. -/
theorem zkSumcheckReduction_verifier
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ) (claimVal : StmtIn → F)
    (poly : StmtIn → WitIn → MvPolynomial (Fin n) F) :
    (zkSumcheckReduction Com randSampler d claimVal poly).verifier =
      zkSumcheckVerifier F Commit StmtIn d n claimVal := by
  rfl

/-- Round-by-round soundness error profile for ZK-blinded sumcheck: `1 / |F|` for the folding
challenge `ρ` plus `d / |F|` for each of the `n` sumcheck rounds. -/
@[expose] noncomputable def zkSumcheckRbrError (F Commit : Type) [Field F] [Fintype F]
    (d n : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (zkSumcheckSpec F Commit n) :=
  PerChallenge.append (zkMaskSpec F Commit) (iterSpec (fun _ => Sumcheck.roundSpec F) n)
    ((1 : ℝ≥0∞) / Fintype.card F, ())
    (PerChallenge.iterate (fun _ => ((d : ℝ≥0∞) / Fintype.card F, ())) n)

omit [DecidableEq F] in
/-- Total per-challenge soundness error of ZK-blinded sumcheck is `(n * d + 1) / |F|`. -/
theorem sum_zkSumcheckRbrError (d : ℕ) :
    PerChallenge.sum (zkSumcheckSpec F Commit n) (zkSumcheckRbrError F Commit d n) =
      ((n * d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  simp only [zkSumcheckRbrError, PerChallenge.sum_append, PerChallenge.sum_iterate,
    PerChallenge.sum, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, div_eq_mul_inv]
  ring

/-! #### Deterministic Transcript Evaluation and Simulator -/

/-- Deterministic `k`-round honest sumcheck transcript and final claim on polynomial `Q` given
initial claim `cl₀` and challenges `r : Fin k → F`. -/
private noncomputable def evalIterSumcheck (Q : MvPolynomial (Fin n) F) :
    (k : ℕ) → Sumcheck.Claim F 0 → (Fin k → F) →
      Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) k) × Sumcheck.Claim F k
  | 0, cl₀, _ => ((), cl₀)
  | k + 1, cl₀, r =>
    let res := evalIterSumcheck Q k cl₀ (Fin.init r)
    let g := Sumcheck.roundPoly Q res.2.challenges
    let z := r (Fin.last k)
    (Transcript.append (iterSpec (fun _ => Sumcheck.roundSpec F) k) (Sumcheck.roundSpec F)
      res.1 (g, (z, ())), ⟨Fin.snoc res.2.challenges z, g.eval z⟩)

private def snocEquiv (F : Type) (k : ℕ) : (Fin k → F) × F ≃ (Fin (k + 1) → F) where
  toFun p := Fin.snoc p.1 p.2
  invFun r := (Fin.init r, r (Fin.last k))
  left_inv p := by ext <;> simp
  right_inv r := Fin.snoc_init_self r

private theorem plainLaw_run_iterate_sumcheck (d : ℕ) (Q : MvPolynomial (Fin n) F) (k : ℕ)
    (cl₀ : Sumcheck.Claim F 0) :
    plainLaw ((Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d Q) k).prover cl₀ () >>=
      runStrategy (iterSpec (fun _ => Sumcheck.roundSpec F) k) (Sumcheck.samplers F k)) =
    (PMF.uniformOfFintype (Fin k → F)).map fun r =>
      let res := evalIterSumcheck Q k cl₀ r
      (res.1, (res.2, ())) := by
  induction k with
  | zero =>
    have huniq : PMF.uniformOfFintype (Fin 0 → F) = PMF.pure Fin.elim0 := by
      ext r
      rw [Subsingleton.elim r Fin.elim0]
      simp [PMF.uniformOfFintype_apply, Fintype.card_unique]
    rw [huniq, PMF.pure_map]
    simp only [Reduction.iterate, Reduction.id, iterSpec, Sumcheck.samplers, evalIterSumcheck,
      runStrategy, plainLaw_bind, plainLaw_pure, PMF.pure_bind]
  | succ k ih =>
    let Rk := Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
      (W := fun _ => Unit) (Sumcheck.round d Q) k
    rw [← Sumcheck.samplers_iterate_round d Q (k + 1)]
    have hstep := Reduction.plainLaw_run_append Rk (Sumcheck.round d Q k) cl₀ ()
    rw [Sumcheck.samplers_iterate_round d Q k] at hstep
    refine hstep.trans ?_
    rw [ih, PMF.bind_map]
    conv_lhs =>
      arg 2; ext rInit
      simp only [Function.comp_apply, Sumcheck.round, Sumcheck.roundSpec, runStrategy,
        plainLaw_bind, plainLaw_pure, plainLaw_sample, ProbComp.eval_uniform, PMF.map,
        PMF.bind_bind, PMF.pure_bind]
    relabel_uniform (snocEquiv F k) with p
    simp only [Function.comp_apply, snocEquiv, Equiv.coe_fn_mk, evalIterSumcheck, Fin.init_snoc,
      Fin.snoc_last]
    rfl

omit [Fintype F] [DecidableEq F] in
private theorem evalIterSumcheck_claim (Q : MvPolynomial (Fin n) F) (k : ℕ)
    (cl₀ : Sumcheck.Claim F 0) (hcl₀ : Sumcheck.partialSum Q cl₀.challenges = cl₀.value)
    (r : Fin k → F) :
    let res := evalIterSumcheck Q k cl₀ r
    Sumcheck.partialSum Q res.2.challenges = res.2.value ∧ res.2.challenges = r := by
  induction k with
  | zero => exact ⟨hcl₀, Subsingleton.elim _ _⟩
  | succ k ih =>
    obtain ⟨_, hch⟩ := ih (Fin.init r)
    refine ⟨(Sumcheck.eval_roundPoly_eq Q _ _).symm, ?_⟩
    change Fin.snoc (evalIterSumcheck Q k cl₀ (Fin.init r)).2.challenges (r (Fin.last k)) = r
    rw [hch]
    exact Fin.snoc_init_self r

private theorem evalIterSumcheck_correct (d : ℕ) (Q : MvPolynomial (Fin n) F)
    (hQ : ∀ i, Q.degreeOf i ≤ d) (k : ℕ) (hk : k ≤ n) (cl₀ : Sumcheck.Claim F 0)
    (hcl₀ : Sumcheck.partialSum Q cl₀.challenges = cl₀.value) (r : Fin k → F) :
    let res := evalIterSumcheck Q k cl₀ r
    ((Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d Q) k).verifier).outputOn cl₀ res.1 =
      some res.2 ∧
    Sumcheck.partialSum Q res.2.challenges = res.2.value ∧
    res.2.challenges = r := by
  refine ⟨?_, evalIterSumcheck_claim Q k cl₀ hcl₀ r⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < n := hk
    obtain ⟨hsum, _⟩ := evalIterSumcheck_claim Q k cl₀ hcl₀ (Fin.init r)
    set res := evalIterSumcheck Q k cl₀ (Fin.init r)
    set g := Sumcheck.roundPoly Q res.2.challenges
    set z := r (Fin.last k)
    have hacc : Sumcheck.accepts d res.2.value g :=
      ⟨Sumcheck.natDegree_roundPoly_le d Q hQ hlt res.2.challenges,
        (Sumcheck.roundPoly_eval_zero_add_one Q hlt res.2.challenges).trans hsum⟩
    dsimp only [evalIterSumcheck]
    have happ := outputOn_append
      (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d Q) k).verifier
      (Sumcheck.round d Q k).verifier cl₀
      (Transcript.append (iterSpec (fun _ => Sumcheck.roundSpec F) k) (Sumcheck.roundSpec F)
        res.1 (g, (z, ())))
    rw [Transcript.split_append, ih (Nat.le_of_lt hk) (Fin.init r)] at happ
    refine happ.trans ?_
    simp only [Option.bind_some, Verifier.outputOn, Sumcheck.round]
    exact ite_eq_left hacc

/-- Deterministic simulated `k`-round sumcheck transcript built purely from the folded initial
claim `e₀`, sampled higher coefficients `hi : Fin n → Fin d → F`, and challenges `r : Fin k → F`
(completely independent of the witness polynomial `P`). -/
private noncomputable def simIterSumcheck {d : ℕ} :
    (k : ℕ) → (hk : k ≤ n) → F → (Fin n → Fin d → F) → (Fin k → F) →
      Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) k) × Sumcheck.Claim F k
  | 0, _, e₀, _, _ => ((), ⟨Fin.elim0, e₀⟩)
  | k + 1, hk, e₀, hi, r =>
    let res := simIterSumcheck k (Nat.le_of_lt hk) e₀ hi (Fin.init r)
    let g := polyOfSumAndHighCoeffs res.2.value (hi ⟨k, hk⟩)
    let z := r (Fin.last k)
    (Transcript.append (iterSpec (fun _ => Sumcheck.roundSpec F) k) (Sumcheck.roundSpec F)
      res.1 (g, (z, ())), ⟨Fin.snoc res.2.challenges z, g.eval z⟩)

omit [Fintype F] [DecidableEq F] in
private theorem evalIterSumcheck_eq_simIterSumcheck {d : ℕ} (h2 : (2 : F) ≠ 0)
    (P : MvPolynomial (Fin n) F) (hP : ∀ i, P.degreeOf i ≤ d) (v : F)
    (hv : Sumcheck.partialSum P Fin.elim0 = v) (ρ : F) (a : MaskCoins F n d)
    (rFull : Fin n → F) :
    ∀ (k : ℕ) (hk : k ≤ n),
      evalIterSumcheck (C ρ * P + maskPoly a) k ⟨Fin.elim0, ρ * v + maskSum a⟩
          (prefixChallenge k hk rFull) =
        simIterSumcheck k hk (ρ * v + maskSum a)
          (maskToTranscriptEquiv h2 P ρ rFull a).2 (prefixChallenge k hk rFull) := by
  have hQdeg (i : Fin n) : (C ρ * P + maskPoly a).degreeOf i ≤ d :=
    (degreeOf_add_le i _ _).trans
      (max_le ((degreeOf_C_mul_le P i ρ).trans (hP i)) (degreeOf_maskPoly_le a i))
  have hQsum : Sumcheck.partialSum (C ρ * P + maskPoly a) Fin.elim0 = ρ * v + maskSum a := by
    rw [Sumcheck.partialSum_zero_eq_sum]
    simp only [map_add, map_mul, eval_C, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Sumcheck.partialSum_zero_eq_sum, hv, partialSum_maskPoly_zero]
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hinit : Fin.init (prefixChallenge (k + 1) hk rFull) =
        prefixChallenge k (Nat.le_of_lt hk) rFull := funext fun _ => rfl
    obtain ⟨hsumE, hchE⟩ := evalIterSumcheck_claim (C ρ * P + maskPoly a) k
      ⟨Fin.elim0, ρ * v + maskSum a⟩ hQsum (prefixChallenge k (Nat.le_of_lt hk) rFull)
    have hih := ih (Nat.le_of_lt hk)
    simp only [evalIterSumcheck, simIterSumcheck, hinit]
    set resE := evalIterSumcheck (C ρ * P + maskPoly a) k ⟨Fin.elim0, ρ * v + maskSum a⟩
      (prefixChallenge k (Nat.le_of_lt hk) rFull)
    set resS := simIterSumcheck k (Nat.le_of_lt hk) (ρ * v + maskSum a)
      (maskToTranscriptEquiv h2 P ρ rFull a).2 (prefixChallenge k (Nat.le_of_lt hk) rFull)
    have hgEq : Sumcheck.roundPoly (C ρ * P + maskPoly a) resE.2.challenges =
        polyOfSumAndHighCoeffs resS.2.value
          ((maskToTranscriptEquiv h2 P ρ rFull a).2 ⟨k, hk⟩) := by
      have hdeg := Sumcheck.natDegree_roundPoly_le d _ hQdeg hk resE.2.challenges
      have hsum : (Sumcheck.roundPoly (C ρ * P + maskPoly a) resE.2.challenges).eval 0 +
          (Sumcheck.roundPoly (C ρ * P + maskPoly a) resE.2.challenges).eval 1 = resS.2.value := by
        rw [← hih]
        exact (Sumcheck.roundPoly_eval_zero_add_one _ hk _).trans hsumE
      rw [eq_polyOfSumAndHighCoeffs h2 hdeg hsum]
      congr 1; funext j
      rw [hchE, coeff_roundPoly_blinded_succ hk]
      rfl
    rw [hgEq, hih]

/-- Honest-verifier zero-knowledge simulator for `zkSumcheckReduction`: draws independent uniform
`(ρ, r, c_g, hi)`, commits to the dummy zero polynomial `0` using `randSampler`, and constructs
the `n`-round transcript deterministically via `simIterSumcheck`. -/
noncomputable def zkSumcheckSim
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ) (claimVal : StmtIn → F) (x : StmtIn) :
    ProbComp (Transcript (zkSumcheckSpec F Commit n)) := do
  let ρ ← ProbComp.uniform F
  let r ← ProbComp.uniform (Fin n → F)
  let c_g ← ProbComp.uniform F
  let hi ← ProbComp.uniform (Fin n → Fin d → F)
  let rand ← randSampler
  let comm_g := Com.commit 0 rand
  return ((c_g, comm_g), (ρ, (simIterSumcheck n le_rfl (ρ * claimVal x + c_g) hi r).1))

omit [DecidableEq F] in
/-- `zkSumcheckSim` depends on the statement only through `claimVal x`. -/
theorem zkSumcheckSim_congr {Stmt₁ Stmt₂ : Type}
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ)
    (claimVal₁ : Stmt₁ → F) (claimVal₂ : Stmt₂ → F) {x₁ : Stmt₁} {x₂ : Stmt₂}
    (h : claimVal₁ x₁ = claimVal₂ x₂) :
    zkSumcheckSim Com randSampler d claimVal₁ x₁ =
      zkSumcheckSim Com randSampler d claimVal₂ x₂ := by
  simp only [zkSumcheckSim, h]

/-! #### Completeness, Soundness, and Zero Knowledge -/

private theorem verifier_iterate_round_eq_zero (d : ℕ) (Q : MvPolynomial (Fin n) F) (k : ℕ) :
    (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d (0 : MvPolynomial (Fin 0) F)) k).verifier =
      (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d Q) k).verifier := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    change (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d (0 : MvPolynomial (Fin 0) F)) m).verifier.append
          (Sumcheck.round d (0 : MvPolynomial (Fin 0) F) m).verifier =
      (Reduction.iterate (s := fun _ => Sumcheck.roundSpec F) (S := Sumcheck.Claim F)
        (W := fun _ => Unit) (Sumcheck.round d Q) m).verifier.append
          (Sumcheck.round d Q m).verifier
    rw [ihm]; rfl

private theorem plainLaw_zkSumcheck_run
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ) (claimVal : StmtIn → F)
    (poly : StmtIn → WitIn → MvPolynomial (Fin n) F) (x : StmtIn) (w : WitIn) :
    plainLaw ((zkSumcheckReduction Com randSampler d claimVal poly).prover x w >>=
        runStrategy (zkSumcheckSpec F Commit n)
          (zkSumcheckVerifier F Commit StmtIn d n claimVal).samplers) =
      (PMF.uniformOfFintype (MaskCoins F n d)).bind fun a =>
        (ProbComp.eval randSampler).bind fun rand =>
          (PMF.uniformOfFintype F).bind fun ρ =>
            (PMF.uniformOfFintype (Fin n → F)).map fun r =>
              let c_g := maskSum a
              let comm_g := Com.commit (maskPoly a) rand
              let res := evalIterSumcheck (C ρ * poly x w + maskPoly a) n
                ⟨Fin.elim0, ρ * claimVal x + c_g⟩ r
              (((c_g, comm_g), (ρ, res.1)), (⟨⟨x, c_g, comm_g, ρ⟩, res.2⟩, w)) := by
  simp only [zkSumcheckReduction, zkSumcheckVerifier, zkMaskSpec,
    List.cons_append, List.nil_append, Verifier.append, zkMaskVerifier, Sumcheck.bundleVerifier,
    Verifier.bundle, PerChallenge.append, runStrategy, plainLaw_bind, plainLaw_pure,
    plainLaw_sample, ProbComp.eval_uniform, PMF.pure_bind, PMF.bind_bind]
  congr 1 with a : 1
  congr 1 with rand : 1
  congr 1 with ρ : 1
  let post : Transcript (iterSpec (fun _ => Sumcheck.roundSpec F) n) ×
      (ZKSumcheckEnd F Commit StmtIn n × WitIn) →
      Transcript (zkSumcheckSpec F Commit n) × (ZKSumcheckEnd F Commit StmtIn n × WitIn) :=
    fun r => (((maskSum a, Com.commit (maskPoly a) rand), (ρ, r.1)), r.2)
  have hleaf (st : ProverStrategy (ProbOracleComp OracleSpec.empty)
      (iterSpec (fun _ => Sumcheck.roundSpec F) n) (Sumcheck.Claim F n × Unit)) :
      (plainLaw (ProverStrategy.bindLeaf (iterSpec (fun _ => Sumcheck.roundSpec F) n) st
          fun _ out =>
            pure ((⟨⟨x, maskSum a, Com.commit (maskPoly a) rand, ρ⟩, out.1⟩ :
              ZKSumcheckEnd F Commit StmtIn n), w))).bind
        (fun st' => (plainLaw (runStrategy (iterSpec (fun _ => Sumcheck.roundSpec F) n)
            (Sumcheck.samplers F n) st')).bind fun r => PMF.pure (post r)) =
      (plainLaw (runStrategy (iterSpec (fun _ => Sumcheck.roundSpec F) n)
          (Sumcheck.samplers F n) st)).map fun r =>
        post (r.1, ((⟨⟨x, maskSum a, Com.commit (maskPoly a) rand, ρ⟩, r.2.1⟩ :
          ZKSumcheckEnd F Commit StmtIn n), w)) := by
    change (plainLaw _).bind (fun st' => (plainLaw (runStrategy _ _ st')).map post) = _
    rw [← PMF.map_bind, ← plainLaw_bind, plainLaw_bindLeaf_pure_run, PMF.map_comp]
    rfl
  refine (congrArg (PMF.bind _) (funext hleaf)).trans ?_
  rw [← PMF.map_bind, ← plainLaw_bind, plainLaw_run_iterate_sumcheck, PMF.map_comp]
  rfl

/-- **Exact `0`-error completeness of `zkSumcheckReduction`** whenever every honest polynomial
`poly x w` has individual degrees at most `d` and every separable masking polynomial is valid for
`Com`. -/
theorem zkSumcheck_complete
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ) (claimVal : StmtIn → F)
    (poly : StmtIn → WitIn → MvPolynomial (Fin n) F)
    (hDeg : ∀ x w, zkSumcheckRelIn claimVal poly x w → ∀ i, (poly x w).degreeOf i ≤ d)
    (hMaskValid : ∀ a : MaskCoins F n d, Com.ValidPoly (maskPoly a)) :
    (zkSumcheckReduction Com randSampler d claimVal poly).Complete World.plain
      (zkSumcheckRelIn claimVal poly) (zkSumcheckRelOut Com d poly) 0 := by
  intro x w hxw
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply,
    zkSumcheckReduction_verifier, plainLaw_zkSumcheck_run]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a => ?_
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun rand => ?_
  refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun ρ => ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine le_of_eq (tsum_eq_zero_iff.mpr fun r => Set.indicator_of_notMem ?_ _)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not]
  have hQdeg (i : Fin n) : (C ρ * poly x w + maskPoly a).degreeOf i ≤ d :=
    (degreeOf_add_le i _ _).trans
      (max_le ((degreeOf_C_mul_le (poly x w) i ρ).trans (hDeg x w hxw i))
        (degreeOf_maskPoly_le a i))
  have hQsum : Sumcheck.partialSum (C ρ * poly x w + maskPoly a) Fin.elim0 =
      ρ * claimVal x + maskSum a := by
    rw [Sumcheck.partialSum_zero_eq_sum]
    simp only [map_add, map_mul, eval_C, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Sumcheck.partialSum_zero_eq_sum, partialSum_maskPoly_zero]
    rw [show Sumcheck.partialSum (poly x w) Fin.elim0 = claimVal x from hxw]
  obtain ⟨hout, hsum, _⟩ := evalIterSumcheck_correct d (C ρ * poly x w + maskPoly a) hQdeg n
    le_rfl ⟨Fin.elim0, ρ * claimVal x + maskSum a⟩ hQsum r
  set res := evalIterSumcheck (C ρ * poly x w + maskPoly a) n
    ⟨Fin.elim0, ρ * claimVal x + maskSum a⟩ r
  have hVout : (zkSumcheckVerifier F Commit StmtIn d n claimVal).outputOn x
      ((maskSum a, Com.commit (maskPoly a) rand), (ρ, res.1)) =
      some ⟨⟨x, maskSum a, Com.commit (maskPoly a) rand, ρ⟩, res.2⟩ := by
    rw [zkSumcheckVerifier, outputOn_append]
    have h1 : (zkMaskVerifier F Commit StmtIn claimVal).outputOn x
        ((maskSum a, Com.commit (maskPoly a) rand), (ρ, ())) =
        some ⟨⟨x, maskSum a, Com.commit (maskPoly a) rand, ρ⟩,
          ⟨Fin.elim0, ρ * claimVal x + maskSum a⟩⟩ := rfl
    rw [show Transcript.split (zkMaskSpec F Commit) _
        ((maskSum a, Com.commit (maskPoly a) rand), (ρ, res.1)) =
        (((maskSum a, Com.commit (maskPoly a) rand), (ρ, ())), res.1) from rfl,
      h1, Option.bind_some, Sumcheck.bundleVerifier, Verifier.outputOn_bundle,
      verifier_iterate_round_eq_zero d (C ρ * poly x w + maskPoly a) n, hout]
    rfl
  exact ⟨hVout, ⟨maskPoly a, rand, hMaskValid a, degreeOf_maskPoly_le a, rfl,
    (Sumcheck.partialSum_self _ _).symm.trans hsum⟩⟩

private noncomputable def chosenMaskPoly
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (d : ℕ) (comm : Commit) : MvPolynomial (Fin n) F :=
  open Classical in
  if h : ∃ g : MvPolynomial (Fin n) F, ∃ rand : Rand,
      Com.ValidPoly g ∧ (∀ i : Fin n, g.degreeOf i ≤ d) ∧ Com.commit g rand = comm
  then h.choose
  else 0

omit [Fintype F] [DecidableEq F] in
private theorem degreeOf_chosenMaskPoly_le
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (d : ℕ) (comm : Commit) (i : Fin n) : (chosenMaskPoly Com d comm).degreeOf i ≤ d := by
  classical
  unfold chosenMaskPoly
  split_ifs with h
  · exact h.choose_spec.choose_spec.2.1 i
  · simp

omit [Fintype F] [DecidableEq F] in
private theorem chosenMaskPoly_eq_of_binding
    {Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof}
    (hBind : Com.CommitmentBinding) {d : ℕ} {comm : Commit}
    {g : MvPolynomial (Fin n) F} {rand : Rand} (hg : Com.ValidPoly g)
    (hdeg : ∀ i : Fin n, g.degreeOf i ≤ d) (hcomm : Com.commit g rand = comm) :
    g = chosenMaskPoly Com d comm := by
  classical
  have hex : ∃ g' : MvPolynomial (Fin n) F, ∃ rand' : Rand,
      Com.ValidPoly g' ∧ (∀ i : Fin n, g'.degreeOf i ≤ d) ∧ Com.commit g' rand' = comm :=
    ⟨g, rand, hg, hdeg, hcomm⟩
  unfold chosenMaskPoly
  rw [dite_eq_left hex]
  obtain ⟨rand', hvalid', _, hcomm'⟩ := hex.choose_spec
  exact hBind g rand hex.choose rand' hg hvalid' (hcomm.trans hcomm'.symm)

private def ValidMaskComm
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (d : ℕ) (comm : Commit) : Prop :=
  ∃ g : MvPolynomial (Fin n) F, ∃ rand : Rand,
    Com.ValidPoly g ∧ (∀ i : Fin n, g.degreeOf i ≤ d) ∧ Com.commit g rand = comm

omit [DecidableEq F] in
private theorem zkMaskVerifier_rbrSound
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (d : ℕ) (claimVal : StmtIn → F) (P : StmtIn → MvPolynomial (Fin n) F) :
    (zkMaskVerifier F Commit StmtIn claimVal).RbrSound
      {x | Sumcheck.partialSum (P x) Fin.elim0 = claimVal x}
      {y | ValidMaskComm Com d y.1.maskCommit ∧
          y.2 ∈ language (Sumcheck.rel
            (C y.1.foldChallenge * P y.1.stmt + chosenMaskPoly Com d y.1.maskCommit) 0)}
      ((1 : ℝ≥0∞) / Fintype.card F, ()) := by
  refine ⟨fun x p => match p with
    | none => Sumcheck.partialSum (P x) Fin.elim0 = claimVal x
    | some (_, none) => Sumcheck.partialSum (P x) Fin.elim0 = claimVal x
    | some ((c_g, comm_g), some (ρ, _)) => ValidMaskComm Com d comm_g ∧
      Sumcheck.partialSum (C ρ * P x + chosenMaskPoly Com d comm_g) Fin.elim0 =
        ρ * claimVal x + c_g,
    fun x hx h => hx h, fun x => ⟨fun hS _ h => hS h, fun ⟨c_g, comm_g⟩ => ⟨?_, ?_⟩⟩⟩
  · intro hS
    have hΔ : Sumcheck.partialSum (P x) Fin.elim0 - claimVal x ≠ 0 := sub_ne_zero.mpr hS
    let ρ₀ : F := (c_g - Sumcheck.partialSum (chosenMaskPoly Com d comm_g) Fin.elim0) *
      (Sumcheck.partialSum (P x) Fin.elim0 - claimVal x)⁻¹
    have hsub : {ρ : F | ValidMaskComm Com d comm_g ∧
        Sumcheck.partialSum (C ρ * P x + chosenMaskPoly Com d comm_g) Fin.elim0 =
          ρ * claimVal x + c_g} ⊆ {ρ₀} := by
      rintro ρ ⟨_, heq⟩
      rw [Sumcheck.partialSum_zero_eq_sum] at heq
      simp only [map_add, map_mul, eval_C, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Sumcheck.partialSum_zero_eq_sum] at heq
      have hlin : ρ * (Sumcheck.partialSum (P x) Fin.elim0 - claimVal x) =
          c_g - Sumcheck.partialSum (chosenMaskPoly Com d comm_g) Fin.elim0 := by
        linear_combination heq
      exact show ρ = ρ₀ from by rw [← mul_inv_cancel_right₀ hΔ ρ, hlin]
    refine (MeasureTheory.measure_mono hsub).trans_eq ?_
    rw [zkMaskVerifier, ProbComp.eval_uniform, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply, one_div]
  · rintro ρ hS ⟨y, ⟨hcomm, _, hrel⟩, hout⟩
    obtain rfl := Option.some.inj hout
    exact hS ⟨hcomm, hrel⟩

/-- **Round-by-round soundness of `zkSumcheckVerifier`** under `Com.CommitmentBinding`: any false
sum claim `∑_b (P x)(b) ≠ claimVal x` is rejected except with per-challenge error
`zkSumcheckRbrError F Commit d n` (total `(n * d + 1) / |F|`). -/
theorem zkSumcheck_rbrSound
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (hBind : Com.CommitmentBinding) (d : ℕ) (claimVal : StmtIn → F)
    (P : StmtIn → MvPolynomial (Fin n) F) (hDeg : ∀ x i, (P x).degreeOf i ≤ d) :
    (zkSumcheckVerifier F Commit StmtIn d n claimVal).RbrSound
      {x | Sumcheck.partialSum (P x) Fin.elim0 = claimVal x}
      {y | zkSumcheckRelOut Com d (fun x _ => P x) y ()}
      (zkSumcheckRbrError F Commit d n) := by
  let Q (θ : ZKSumcheckHeader F Commit StmtIn) : MvPolynomial (Fin n) F :=
    C θ.foldChallenge * P θ.stmt + chosenMaskPoly Com d θ.maskCommit
  have hQdeg : ∀ θ i, (Q θ).degreeOf i ≤ d := fun θ i =>
    (degreeOf_add_le i _ _).trans
      (max_le ((degreeOf_C_mul_le (P θ.stmt) i θ.foldChallenge).trans (hDeg θ.stmt i))
        (degreeOf_chosenMaskPoly_le Com d θ.maskCommit i))
  have hbun := Sumcheck.bundleRounds_rbrSound d le_rfl Q hQdeg
  rw [Sumcheck.bundleRounds_verifier] at hbun
  obtain ⟨Sb, hinitB, hfromB⟩ := hbun
  have h2 : (Sumcheck.bundleVerifier F (ZKSumcheckHeader F Commit StmtIn) d n).RbrSound
      {y | ValidMaskComm Com d y.1.maskCommit ∧ y.2 ∈ language (Sumcheck.rel (Q y.1) 0)}
      {y | ValidMaskComm Com d y.1.maskCommit ∧ y.2 ∈ language (Sumcheck.rel (Q y.1) n)}
      (PerChallenge.iterate (fun _ => ((d : ℝ≥0∞) / Fintype.card F, ())) n) := by
    classical
    refine ⟨fun y p => if ValidMaskComm Com d y.1.maskCommit then Sb y p else False,
      fun y hy => by
        dsimp only
        split_ifs with hv
        · exact hinitB y (fun h => hy ⟨hv, h⟩)
        · exact not_false,
      fun y => ?_⟩
    by_cases hv : ValidMaskComm Com d y.1.maskCommit
    · simp only [hv, ↓reduceIte]
      exact RbrFrom.mono_wins (fun τ ⟨y', hy', ho⟩ => ⟨y', hy'.2, ho⟩) (hfromB y)
    · simp only [hv, ↓reduceIte]
      refine RbrFrom.congr (fun _ => Iff.rfl) (fun τ => ?_) (rbrFrom_false _ _ _)
      simp only [false_iff, not_exists, not_and]
      intro y' hy' ho
      simp only [Sumcheck.bundleVerifier, Verifier.outputOn_bundle, Option.map_eq_some_iff] at ho
      obtain ⟨_, _, rfl⟩ := ho
      exact hv hy'.1
  obtain ⟨S, hinit, hfrom⟩ := (zkMaskVerifier_rbrSound Com d claimVal P).append h2
  refine ⟨S, hinit, fun x => RbrFrom.mono_wins (fun τ ⟨y, hy, hout⟩ => ⟨y, ?_, hout⟩) (hfrom x)⟩
  obtain ⟨g, rand, hvalid, hdeg, hcomm, heval⟩ := hy
  refine ⟨⟨g, rand, hvalid, hdeg, hcomm⟩, (), ?_⟩
  rw [Sumcheck.rel, Sumcheck.partialSum_self]
  simpa only [Q, ← chosenMaskPoly_eq_of_binding hBind hvalid hdeg hcomm] using heval

/-- Plain-model `ENNReal` soundness of `zkSumcheckVerifier`: `(n * d + 1) / |F|`. -/
theorem zkSumcheck_sound
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (hBind : Com.CommitmentBinding) (d : ℕ) (claimVal : StmtIn → F)
    (P : StmtIn → MvPolynomial (Fin n) F) (hDeg : ∀ x i, (P x).degreeOf i ≤ d) :
    (zkSumcheckVerifier F Commit StmtIn d n claimVal).Sound (oP := OracleSpec.empty) World.plain
      {x | Sumcheck.partialSum (P x) Fin.elim0 = claimVal x}
      {y | zkSumcheckRelOut Com d (fun x _ => P x) y ()}
      (((n * d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  simpa only [sum_zkSumcheckRbrError] using
    (zkSumcheck_rbrSound Com hBind d claimVal P hDeg).sound

/-- Real-valued soundness bound for `zkSumcheckVerifier`: `((n * d + 1 : ℕ) : ℝ) / |F|`. -/
theorem zkSumcheck_sound_le
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (hBind : Com.CommitmentBinding) (d : ℕ) (claimVal : StmtIn → F)
    (P : StmtIn → MvPolynomial (Fin n) F) (hDeg : ∀ x i, (P x).degreeOf i ≤ d)
    (x : StmtIn) (hx : Sumcheck.partialSum (P x) Fin.elim0 ≠ claimVal x) {α : Type}
    (Pstar : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (zkSumcheckSpec F Commit n) α)) :
    ((World.plain.eval
        ((zkSumcheckVerifier F Commit StmtIn d n claimVal).execute x Pstar)).toOuterMeasure
      {r | ∃ y ∈ {y | zkSumcheckRelOut Com d (fun x _ => P x) y ()}, r.output = some y}).toReal ≤
        ((n * d + 1 : ℕ) : ℝ) / Fintype.card F := by
  have hsnd := zkSumcheck_sound Com hBind d claimVal P hDeg x hx α Pstar
  ennreal_to_real at hsnd
  exact hsnd.trans_eq (by push_cast; rfl)

private theorem honestTranscript_zkSumcheck_eq_hybrid
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ) (claimVal : StmtIn → F)
    (poly : StmtIn → WitIn → MvPolynomial (Fin n) F) (h2 : (2 : F) ≠ 0)
    (x : StmtIn) (w : WitIn) (hsum : zkSumcheckRelIn claimVal poly x w)
    (hdeg : ∀ i, (poly x w).degreeOf i ≤ d) :
    (zkSumcheckReduction Com randSampler d claimVal poly).honestTranscript x w =
      (PMF.uniformOfFintype F).bind fun ρ =>
        (PMF.uniformOfFintype (Fin n → F)).bind fun r =>
          (PMF.uniformOfFintype (MaskCoins F n d)).bind fun a =>
            ((ProbComp.eval randSampler).map (Com.commit (maskPoly a))).map fun comm_g =>
              let e := maskToTranscriptEquiv h2 (poly x w) ρ r a
              ((e.1, comm_g), (ρ, (simIterSumcheck n le_rfl (ρ * claimVal x + e.1) e.2 r).1)) := by
  rw [Reduction.honestTranscript_eq_plainLaw, zkSumcheckReduction_verifier, plainLaw_zkSumcheck_run,
    PMF.map_bind]
  simp only [PMF.map_bind, PMF.map_comp]
  have hsim (a : MaskCoins F n d) (rand : Rand) (ρ : F) (r : Fin n → F) :
      ((maskSum a, Com.commit (maskPoly a) rand),
        (ρ, (evalIterSumcheck (C ρ * poly x w + maskPoly a) n
          ⟨Fin.elim0, ρ * claimVal x + maskSum a⟩ r).1)) =
      let e := maskToTranscriptEquiv h2 (poly x w) ρ r a
      ((e.1, Com.commit (maskPoly a) rand),
        (ρ, (simIterSumcheck n le_rfl (ρ * claimVal x + e.1) e.2 r).1)) := by
    have hpre : prefixChallenge n le_rfl r = r := rfl
    have heq := evalIterSumcheck_eq_simIterSumcheck h2 (poly x w) hdeg (claimVal x) hsum ρ a r n
      le_rfl
    rw [hpre] at heq
    rw [heq]
    rfl
  simp only [Function.comp_def, hsim, PMF.map]
  pmf_swap

omit [DecidableEq F] in
private theorem simTranscript_zkSumcheck_eq_hybrid
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ) (claimVal : StmtIn → F)
    (h2 : (2 : F) ≠ 0) (P : MvPolynomial (Fin n) F) (x : StmtIn) :
    ProbComp.eval (zkSumcheckSim Com randSampler d claimVal x) =
      (PMF.uniformOfFintype F).bind fun ρ =>
        (PMF.uniformOfFintype (Fin n → F)).bind fun r =>
          (PMF.uniformOfFintype (MaskCoins F n d)).bind fun a =>
            ((ProbComp.eval randSampler).map (Com.commit 0)).map fun comm_g =>
              let e := maskToTranscriptEquiv h2 P ρ r a
              ((e.1, comm_g), (ρ, (simIterSumcheck n le_rfl (ρ * claimVal x + e.1) e.2 r).1)) := by
  have hInner (ρ : F) (r : Fin n → F) :
      (PMF.uniformOfFintype (MaskCoins F n d)).bind (fun a =>
        ((ProbComp.eval randSampler).map (Com.commit 0)).map fun comm_g =>
          let e := maskToTranscriptEquiv h2 P ρ r a
          ((e.1, comm_g), (ρ, (simIterSumcheck n le_rfl (ρ * claimVal x + e.1) e.2 r).1))) =
      (PMF.uniformOfFintype F).bind fun c_g =>
        (PMF.uniformOfFintype (Fin n → Fin d → F)).bind fun hi =>
          (ProbComp.eval randSampler).bind fun rand =>
            PMF.pure ((c_g, Com.commit 0 rand),
              (ρ, (simIterSumcheck n le_rfl (ρ * claimVal x + c_g) hi r).1)) := by
    relabel_uniform (maskToTranscriptEquiv h2 P ρ r) with a
  simp_rw [hInner]
  simp only [zkSumcheckSim, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]

/-- **Exact `0`-error Perfect HVZK of `zkSumcheckReduction`**: over any finite field with `2 ≠ 0`
and any `PerfectHiding` commitment scheme `Com`, the honest transcript distribution matches
`zkSumcheckSim` with statistical distance `0`. -/
theorem zkSumcheck_perfectHVZK
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) (d : ℕ) (claimVal : StmtIn → F)
    (poly : StmtIn → WitIn → MvPolynomial (Fin n) F) (h2 : (2 : F) ≠ 0)
    (hHide : Com.PerfectHiding randSampler)
    (hDeg : ∀ x w, zkSumcheckRelIn claimVal poly x w → ∀ i, (poly x w).degreeOf i ≤ d)
    (hMaskValid : ∀ a : MaskCoins F n d, Com.ValidPoly (maskPoly a)) :
    (zkSumcheckReduction Com randSampler d claimVal poly).PerfectHVZK
      (zkSumcheckRelIn claimVal poly) (zkSumcheckSim Com randSampler d claimVal) := by
  intro x w hxw
  rw [honestTranscript_zkSumcheck_eq_hybrid Com randSampler d claimVal poly h2 x w hxw
      (hDeg x w hxw),
    simTranscript_zkSumcheck_eq_hybrid Com randSampler d claimVal h2 (poly x w) x]
  have hzero : Com.ValidPoly 0 := by
    rw [← maskPoly_zero (F := F) (n := n) (d := d)]
    exact hMaskValid 0
  congr 1 with ρ : 1
  congr 1 with r : 1
  congr 1 with a : 1
  rw [hHide (maskPoly a) 0 (hMaskValid a) hzero]

/-- **Statistical `δ`-HVZK of `zkSumcheckReduction`**: over any finite field with `2 ≠ 0` and any
`δ`-statistically hiding commitment scheme `Com`, the honest transcript distribution is within
statistical distance `δ` of `zkSumcheckSim`. -/
theorem zkSumcheck_hvzk_of_statHiding
    (Com : PolyCommitScheme (MvPolynomial (Fin n) F) Rand (Fin n → F) F Commit Proof)
    (randSampler : ProbComp Rand) {δ : ℝ≥0∞} (d : ℕ) (claimVal : StmtIn → F)
    (poly : StmtIn → WitIn → MvPolynomial (Fin n) F) (h2 : (2 : F) ≠ 0)
    (hHide : Com.StatHiding randSampler δ)
    (hDeg : ∀ x w, zkSumcheckRelIn claimVal poly x w → ∀ i, (poly x w).degreeOf i ≤ d)
    (hMaskValid : ∀ a : MaskCoins F n d, Com.ValidPoly (maskPoly a)) :
    (zkSumcheckReduction Com randSampler d claimVal poly).HVZK
      (zkSumcheckRelIn claimVal poly) (zkSumcheckSim Com randSampler d claimVal) δ := by
  intro x w hxw
  change CloseTo ((zkSumcheckReduction Com randSampler d claimVal poly).honestTranscript x w)
    (ProbComp.eval (zkSumcheckSim Com randSampler d claimVal x)) δ
  rw [honestTranscript_zkSumcheck_eq_hybrid Com randSampler d claimVal poly h2 x w hxw
      (hDeg x w hxw),
    simTranscript_zkSumcheck_eq_hybrid Com randSampler d claimVal h2 (poly x w) x]
  have hzero : Com.ValidPoly 0 := by
    rw [← maskPoly_zero (F := F) (n := n) (d := d)]
    exact hMaskValid 0
  peel_binds ρ r a
  exact (hHide (maskPoly a) 0 (hMaskValid a) hzero).map _

end ZKSumcheck

/-! ### Section 4: Spartan Outer (Degree-3) & Inner (Degree-2) ZK-Blinded Sumchecks -/

section SpartanZKSpecializations

variable {F Rand Commit Proof : Type} [Field F] [Fintype F] [DecidableEq F] {s k : ℕ}

/-- Sparse affine Spartan outer zero-check polynomial in `s + 1` variables (individual degree `≤ 3`)
for instance `x`, witness `w`, and challenge `τ : Fin (s + 1) → F`. -/
@[expose] noncomputable def affineOuterPoly (x : SparseAffineInstance F s k)
    (w : (Fin s → Bool) → F) (τ : Fin (s + 1) → F) : MvPolynomial (Fin (s + 1)) F :=
  eqPoly τ *
    (multilinearExtension (matVec x.r1cs.toDense.A (affineAssign x.io w)) *
        multilinearExtension (matVec x.r1cs.toDense.B (affineAssign x.io w)) -
      multilinearExtension (matVec x.r1cs.toDense.C (affineAssign x.io w)))

omit [Fintype F] [DecidableEq F] in
/-- Every variable has individual degree at most `3` in `affineOuterPoly`. -/
theorem degreeOf_affineOuterPoly_le (x : SparseAffineInstance F s k)
    (w : (Fin s → Bool) → F) (τ : Fin (s + 1) → F) (i : Fin (s + 1)) :
    (affineOuterPoly x w τ).degreeOf i ≤ 3 := by
  have heq := degreeOf_eqPoly_le_one τ i
  have hA := degreeOf_multilinearExtension_le_one
    (matVec x.r1cs.toDense.A (affineAssign x.io w)) i
  have hB := degreeOf_multilinearExtension_le_one
    (matVec x.r1cs.toDense.B (affineAssign x.io w)) i
  have hC := degreeOf_multilinearExtension_le_one
    (matVec x.r1cs.toDense.C (affineAssign x.io w)) i
  have hAB : (multilinearExtension (matVec x.r1cs.toDense.A (affineAssign x.io w)) *
      multilinearExtension (matVec x.r1cs.toDense.B (affineAssign x.io w))).degreeOf i ≤ 2 :=
    (degreeOf_mul_le i _ _).trans (by omega)
  have hsub : (multilinearExtension (matVec x.r1cs.toDense.A (affineAssign x.io w)) *
      multilinearExtension (matVec x.r1cs.toDense.B (affineAssign x.io w)) -
      multilinearExtension (matVec x.r1cs.toDense.C (affineAssign x.io w))).degreeOf i ≤ 2 :=
    (degreeOf_sub_le i _ _).trans (max_le hAB (by omega))
  exact (degreeOf_mul_le i _ _).trans (by omega)

omit [Fintype F] [DecidableEq F] in
/-- Whenever `x.Sat w`, the hypercube sum of `affineOuterPoly x w τ` vanishes for every `τ`. -/
theorem partialSum_affineOuterPoly_zero_of_sat {x : SparseAffineInstance F s k}
    {w : (Fin s → Bool) → F} (hsat : x.Sat w) (τ : Fin (s + 1) → F) :
    Sumcheck.partialSum (affineOuterPoly x w τ) Fin.elim0 = 0 := by
  rw [Sumcheck.partialSum_zero_eq_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp only [affineOuterPoly, map_mul, map_sub, eval_multilinearExtension]
  rw [hsat b, sub_self, mul_zero]

/-- **Spartan outer ZK-blinded sumcheck** (`d = 3`, `s + 1` variables, zero-check `claimVal = 0`)
for sparse affine R1CS instances `(x, τ)` with secret witness `w`. -/
noncomputable def spartanOuterZKSumcheck
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) :
    Reduction OracleSpec.empty OracleSpec.empty (zkSumcheckSpec F Commit (s + 1))
      (SparseAffineInstance F s k × (Fin (s + 1) → F)) ((Fin s → Bool) → F)
      (ZKSumcheckEnd F Commit (SparseAffineInstance F s k × (Fin (s + 1) → F)) (s + 1))
      ((Fin s → Bool) → F) :=
  zkSumcheckReduction Com randSampler 3 (fun _ => 0) (fun p w => affineOuterPoly p.1 w p.2)

/-- The verifier of `spartanOuterZKSumcheck` is `zkSumcheckVerifier`. -/
theorem spartanOuterZKSumcheck_verifier
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) :
    (spartanOuterZKSumcheck (k := k) Com randSampler).verifier =
      zkSumcheckVerifier F Commit (SparseAffineInstance F s k × (Fin (s + 1) → F)) 3 (s + 1)
        (fun _ => 0) := by
  rfl

/-- `spartanOuterZKSumcheck` does not depend on `Com.ValidPoly`. -/
theorem spartanOuterZKSumcheck_with_validPoly
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) (P : MvPolynomial (Fin (s + 1)) F → Prop) :
    spartanOuterZKSumcheck (k := k) { Com with ValidPoly := P } randSampler =
      spartanOuterZKSumcheck (k := k) Com randSampler := by
  rfl

/-- Exact `0`-error completeness of `spartanOuterZKSumcheck` on satisfying sparse affine
witnesses. -/
theorem spartanOuterZKSumcheck_complete
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand)
    (hMaskValid : ∀ a : MaskCoins F (s + 1) 3, Com.ValidPoly (maskPoly a)) :
    (spartanOuterZKSumcheck (k := k) Com randSampler).Complete World.plain
      (fun p w => p.1.Sat w)
      (zkSumcheckRelOut Com 3 (fun p w => affineOuterPoly p.1 w p.2)) 0 := by
  have h := zkSumcheck_complete Com randSampler 3
    (fun _ : SparseAffineInstance F s k × (Fin (s + 1) → F) => (0 : F))
    (fun p w => affineOuterPoly p.1 w p.2)
    (fun p w _ i => degreeOf_affineOuterPoly_le p.1 w p.2 i) hMaskValid
  intro p w hsat
  exact h p w (partialSum_affineOuterPoly_zero_of_sat hsat p.2)

/-- Exact `PerfectHVZK` of `spartanOuterZKSumcheck` on satisfying sparse affine witnesses whenever
`2 ≠ 0` and `Com` is `PerfectHiding`. -/
theorem spartanOuterZKSumcheck_perfectHVZK
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) (h2 : (2 : F) ≠ 0)
    (hHide : Com.PerfectHiding randSampler)
    (hMaskValid : ∀ a : MaskCoins F (s + 1) 3, Com.ValidPoly (maskPoly a)) :
    (spartanOuterZKSumcheck (k := k) Com randSampler).PerfectHVZK
      (fun p w => p.1.Sat w)
      (zkSumcheckSim Com randSampler 3 (fun _ => 0)) := by
  have h := zkSumcheck_perfectHVZK Com randSampler 3
    (fun _ : SparseAffineInstance F s k × (Fin (s + 1) → F) => (0 : F))
    (fun p w => affineOuterPoly p.1 w p.2)
    h2 hHide (fun p w _ i => degreeOf_affineOuterPoly_le p.1 w p.2 i) hMaskValid
  intro p w hsat
  exact h p w (partialSum_affineOuterPoly_zero_of_sat hsat p.2)

/-- Statistical `δ`-HVZK of `spartanOuterZKSumcheck` under `Com.StatHiding randSampler δ`. -/
theorem spartanOuterZKSumcheck_hvzk_of_statHiding
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) {δ : ℝ≥0∞} (h2 : (2 : F) ≠ 0)
    (hHide : Com.StatHiding randSampler δ)
    (hMaskValid : ∀ a : MaskCoins F (s + 1) 3, Com.ValidPoly (maskPoly a)) :
    (spartanOuterZKSumcheck (k := k) Com randSampler).HVZK
      (fun p w => p.1.Sat w)
      (zkSumcheckSim Com randSampler 3 (fun _ => 0)) δ := by
  have h := zkSumcheck_hvzk_of_statHiding Com randSampler 3
    (fun _ : SparseAffineInstance F s k × (Fin (s + 1) → F) => (0 : F))
    (fun p w => affineOuterPoly p.1 w p.2) h2 hHide
    (fun p w _ i => degreeOf_affineOuterPoly_le p.1 w p.2 i) hMaskValid
  intro p w hsat
  exact h p w (partialSum_affineOuterPoly_zero_of_sat hsat p.2)

/-- Round-by-round soundness of `spartanOuterZKSumcheck` for any fixed witness `w` under
`Com.CommitmentBinding` (total error `(3 * (s + 1) + 1) / |F|`). -/
theorem spartanOuterZKSumcheck_rbrSound
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) (hBind : Com.CommitmentBinding) (w : (Fin s → Bool) → F) :
    (spartanOuterZKSumcheck (k := k) Com randSampler).verifier.RbrSound
      {p | Sumcheck.partialSum (affineOuterPoly p.1 w p.2) Fin.elim0 = 0}
      {y | zkSumcheckRelOut Com 3 (fun p _ => affineOuterPoly p.1 w p.2) y ()}
      (zkSumcheckRbrError F Commit 3 (s + 1)) := by
  rw [spartanOuterZKSumcheck_verifier]
  exact zkSumcheck_rbrSound Com hBind 3
    (fun _ : SparseAffineInstance F s k × (Fin (s + 1) → F) => (0 : F))
    (fun p => affineOuterPoly p.1 w p.2)
    (fun p i => degreeOf_affineOuterPoly_le p.1 w p.2 i)

/-- Sparse affine Spartan inner sumcheck polynomial in `s + 1` variables (individual degree `≤ 2`)
for instance `x`, witness `w`, outer point `rx`, and fold weights `r : Fin 3 → F`. -/
@[expose] noncomputable def affineInnerPoly (x : SparseAffineInstance F s k)
    (w : (Fin s → Bool) → F) (rx : Fin (s + 1) → F) (r : Fin 3 → F) :
    MvPolynomial (Fin (s + 1)) F :=
  (C (r 0) * multilinearExtension (fun y => x.r1cs.A.evalMLE rx (bitPoint y)) +
    C (r 1) * multilinearExtension (fun y => x.r1cs.B.evalMLE rx (bitPoint y)) +
    C (r 2) * multilinearExtension (fun y => x.r1cs.C.evalMLE rx (bitPoint y))) *
    multilinearExtension (affineAssign x.io w)

/-- Shifted Spartan inner sumcheck polynomial subtracting `(2 ^ (s + 1))⁻¹ * vClaim` for a secret
claimed inner-fold sum `vClaim : F`, so its Boolean-hypercube sum vanishes iff
`∑_b affineInnerPoly(b) = vClaim` (keeping `claimVal = 0` public while hiding `vClaim`). -/
@[expose] noncomputable def affineInnerShiftedPoly (x : SparseAffineInstance F s k)
    (w : (Fin s → Bool) → F) (rx : Fin (s + 1) → F) (r : Fin 3 → F) (vClaim : F) :
    MvPolynomial (Fin (s + 1)) F :=
  affineInnerPoly x w rx r - C (((2 : F) ^ (s + 1))⁻¹ * vClaim)

omit [Fintype F] [DecidableEq F] in
/-- Every variable has individual degree at most `2` in `affineInnerPoly`. -/
theorem degreeOf_affineInnerPoly_le (x : SparseAffineInstance F s k)
    (w : (Fin s → Bool) → F) (rx : Fin (s + 1) → F) (r : Fin 3 → F) (i : Fin (s + 1)) :
    (affineInnerPoly x w rx r).degreeOf i ≤ 2 := by
  have hA : (C (r 0) * multilinearExtension (fun y => x.r1cs.A.evalMLE rx (bitPoint y))).degreeOf i
      ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hB : (C (r 1) * multilinearExtension (fun y => x.r1cs.B.evalMLE rx (bitPoint y))).degreeOf i
      ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hC : (C (r 2) * multilinearExtension (fun y => x.r1cs.C.evalMLE rx (bitPoint y))).degreeOf i
      ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_multilinearExtension_le_one _ i)
  have hlin : (C (r 0) * multilinearExtension (fun y => x.r1cs.A.evalMLE rx (bitPoint y)) +
      C (r 1) * multilinearExtension (fun y => x.r1cs.B.evalMLE rx (bitPoint y)) +
      C (r 2) * multilinearExtension (fun y => x.r1cs.C.evalMLE rx (bitPoint y))).degreeOf i ≤ 1 :=
    (degreeOf_add_le i _ _).trans (max_le ((degreeOf_add_le i _ _).trans (max_le hA hB)) hC)
  have hZ := degreeOf_multilinearExtension_le_one (affineAssign x.io w) i
  exact (degreeOf_mul_le i _ _).trans (by omega)

omit [Fintype F] [DecidableEq F] in
/-- Every variable has individual degree at most `2` in `affineInnerShiftedPoly`. -/
theorem degreeOf_affineInnerShiftedPoly_le (x : SparseAffineInstance F s k)
    (w : (Fin s → Bool) → F) (rx : Fin (s + 1) → F) (r : Fin 3 → F) (vClaim : F)
    (i : Fin (s + 1)) :
    (affineInnerShiftedPoly x w rx r vClaim).degreeOf i ≤ 2 :=
  (degreeOf_sub_le i _ _).trans
    (max_le (degreeOf_affineInnerPoly_le x w rx r i) (by rw [degreeOf_C]; exact Nat.zero_le 2))

omit [Fintype F] [DecidableEq F] in
/-- Over any field with `2 ≠ 0`, the Boolean-hypercube sum of `affineInnerShiftedPoly` equals
`Sumcheck.partialSum (affineInnerPoly x w rx r) Fin.elim0 - vClaim`. -/
theorem partialSum_affineInnerShiftedPoly_eq (h2 : (2 : F) ≠ 0)
    (x : SparseAffineInstance F s k) (w : (Fin s → Bool) → F) (rx : Fin (s + 1) → F)
    (r : Fin 3 → F) (vClaim : F) :
    Sumcheck.partialSum (affineInnerShiftedPoly x w rx r vClaim) Fin.elim0 =
      Sumcheck.partialSum (affineInnerPoly x w rx r) Fin.elim0 - vClaim := by
  rw [Sumcheck.partialSum_zero_eq_sum]
  simp only [affineInnerShiftedPoly, map_sub, eval_C, Finset.sum_sub_distrib,
    ← Sumcheck.partialSum_zero_eq_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ h2)]

omit [Fintype F] [DecidableEq F] in
/-- Over any field with `2 ≠ 0`, `affineInnerShiftedPoly x w rx r vClaim` has Boolean-hypercube
sum `0` iff `Sumcheck.partialSum (affineInnerPoly x w rx r) Fin.elim0 = vClaim`. -/
theorem partialSum_affineInnerShiftedPoly_eq_zero_iff (h2 : (2 : F) ≠ 0)
    (x : SparseAffineInstance F s k) (w : (Fin s → Bool) → F) (rx : Fin (s + 1) → F)
    (r : Fin 3 → F) (vClaim : F) :
    Sumcheck.partialSum (affineInnerShiftedPoly x w rx r vClaim) Fin.elim0 = 0 ↔
      Sumcheck.partialSum (affineInnerPoly x w rx r) Fin.elim0 = vClaim := by
  rw [partialSum_affineInnerShiftedPoly_eq h2, sub_eq_zero]

/-- Non-vacuous input relation for `spartanInnerZKSumcheck`: the secret witness `w` and secret
claimed inner-fold sum `vClaim` satisfy `∑_b affineInnerPoly x w rx r (b) = vClaim`. -/
@[expose] def spartanInnerRelIn :
    (SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F)) →
    (((Fin s → Bool) → F) × F) → Prop
  | (x, rx, r), (w, vClaim) => Sumcheck.partialSum (affineInnerPoly x w rx r) Fin.elim0 = vClaim

private noncomputable def innerShiftedPolyFn :
    (SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F)) →
    (((Fin s → Bool) → F) × F) → MvPolynomial (Fin (s + 1)) F
  | (x, rx, r), (w, vClaim) => affineInnerShiftedPoly x w rx r vClaim

/-- **Spartan inner ZK-blinded sumcheck** (`d = 2`, `s + 1` variables, public zero-sum target `0`)
for `(x, rx, r)` with secret witness `(w, vClaim)` shifted by `vClaim`. -/
noncomputable def spartanInnerZKSumcheck
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) :
    Reduction OracleSpec.empty OracleSpec.empty (zkSumcheckSpec F Commit (s + 1))
      (SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F)) (((Fin s → Bool) → F) × F)
      (ZKSumcheckEnd F Commit
        (SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F)) (s + 1))
      (((Fin s → Bool) → F) × F) :=
  zkSumcheckReduction Com randSampler 2 (fun _ => 0) innerShiftedPolyFn

/-- The verifier of `spartanInnerZKSumcheck` is `zkSumcheckVerifier` with public target `0`. -/
theorem spartanInnerZKSumcheck_verifier
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) :
    (spartanInnerZKSumcheck (k := k) Com randSampler).verifier =
      zkSumcheckVerifier F Commit
        (SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F)) 2 (s + 1) (fun _ => 0) := by
  rfl

/-- Exact `0`-error completeness of `spartanInnerZKSumcheck` on `spartanInnerRelIn` whenever
`2 ≠ 0`. -/
theorem spartanInnerZKSumcheck_complete
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) (h2 : (2 : F) ≠ 0)
    (hMaskValid : ∀ a : MaskCoins F (s + 1) 2, Com.ValidPoly (maskPoly a)) :
    (spartanInnerZKSumcheck (k := k) Com randSampler).Complete World.plain
      spartanInnerRelIn
      (zkSumcheckRelOut Com 2
        (fun (x, rx, r) (w, vClaim) => affineInnerShiftedPoly x w rx r vClaim)) 0 := by
  have h := zkSumcheck_complete Com randSampler 2
    (fun _ : SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F) => (0 : F))
    innerShiftedPolyFn
    (fun ⟨x, rx, r⟩ ⟨w, vClaim⟩ _ i => degreeOf_affineInnerShiftedPoly_le x w rx r vClaim i)
    hMaskValid
  rintro ⟨x, rx, r⟩ ⟨w, vClaim⟩ hrel
  have h0 := h (x, rx, r) (w, vClaim)
    ((partialSum_affineInnerShiftedPoly_eq_zero_iff h2 x w rx r vClaim).mpr hrel)
  exact (le_of_eq (by congr 1)).trans h0

/-- Exact `PerfectHVZK` of `spartanInnerZKSumcheck` on `spartanInnerRelIn` whenever `2 ≠ 0` and
`Com` is `PerfectHiding` (hiding both `w` and `vClaim`). -/
theorem spartanInnerZKSumcheck_perfectHVZK
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) (h2 : (2 : F) ≠ 0)
    (hHide : Com.PerfectHiding randSampler)
    (hMaskValid : ∀ a : MaskCoins F (s + 1) 2, Com.ValidPoly (maskPoly a)) :
    (spartanInnerZKSumcheck (k := k) Com randSampler).PerfectHVZK
      spartanInnerRelIn
      (zkSumcheckSim Com randSampler 2 (fun _ => 0)) := fun ⟨x, rx, r⟩ ⟨w, vClaim⟩ hrel =>
  zkSumcheck_perfectHVZK Com randSampler 2
    (fun _ : SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F) => (0 : F))
    innerShiftedPolyFn h2 hHide
    (fun ⟨x, rx, r⟩ ⟨w, vClaim⟩ _ i => degreeOf_affineInnerShiftedPoly_le x w rx r vClaim i)
    hMaskValid (x, rx, r) (w, vClaim)
    ((partialSum_affineInnerShiftedPoly_eq_zero_iff h2 x w rx r vClaim).mpr hrel)

/-- Statistical `δ`-HVZK of `spartanInnerZKSumcheck` on `spartanInnerRelIn` under
`Com.StatHiding randSampler δ`. -/
theorem spartanInnerZKSumcheck_hvzk_of_statHiding
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) {δ : ℝ≥0∞} (h2 : (2 : F) ≠ 0)
    (hHide : Com.StatHiding randSampler δ)
    (hMaskValid : ∀ a : MaskCoins F (s + 1) 2, Com.ValidPoly (maskPoly a)) :
    (spartanInnerZKSumcheck (k := k) Com randSampler).HVZK
      spartanInnerRelIn
      (zkSumcheckSim Com randSampler 2 (fun _ => 0)) δ := fun ⟨x, rx, r⟩ ⟨w, vClaim⟩ hrel =>
  zkSumcheck_hvzk_of_statHiding Com randSampler 2
    (fun _ : SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F) => (0 : F))
    innerShiftedPolyFn h2 hHide
    (fun ⟨x, rx, r⟩ ⟨w, vClaim⟩ _ i => degreeOf_affineInnerShiftedPoly_le x w rx r vClaim i)
    hMaskValid (x, rx, r) (w, vClaim)
    ((partialSum_affineInnerShiftedPoly_eq_zero_iff h2 x w rx r vClaim).mpr hrel)

/-- **Round-by-round soundness of `spartanInnerZKSumcheck`** on the exact same verifier
`(spartanInnerZKSumcheck Com randSampler).verifier` and shifted polynomial
`affineInnerShiftedPoly x w rx r vClaim`: for any fixed `(w, vClaim)` under `2 ≠ 0` and
`Com.CommitmentBinding`, any `(x, rx, r)` violating `spartanInnerRelIn (x, rx, r) (w, vClaim)` is
rejected except with error `(2 * (s + 1) + 1) / |F|`. -/
theorem spartanInnerZKSumcheck_rbrSound
    (Com : PolyCommitScheme (MvPolynomial (Fin (s + 1)) F) Rand (Fin (s + 1) → F) F Commit Proof)
    (randSampler : ProbComp Rand) (h2 : (2 : F) ≠ 0) (hBind : Com.CommitmentBinding)
    (w : (Fin s → Bool) → F) (vClaim : F) :
    (spartanInnerZKSumcheck (k := k) Com randSampler).verifier.RbrSound
      {p | spartanInnerRelIn p (w, vClaim)}
      {y | zkSumcheckRelOut Com 2
        (fun (x, rx, r) _ => affineInnerShiftedPoly x w rx r vClaim) y ()}
      (zkSumcheckRbrError F Commit 2 (s + 1)) := by
  rw [spartanInnerZKSumcheck_verifier]
  have h := zkSumcheck_rbrSound Com hBind 2
    (fun _ : SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F) => (0 : F))
    (fun (x, rx, r) => affineInnerShiftedPoly x w rx r vClaim)
    (fun (x, rx, r) i => degreeOf_affineInnerShiftedPoly_le x w rx r vClaim i)
  have hlang :
      {p : SparseAffineInstance F s k × (Fin (s + 1) → F) × (Fin 3 → F) |
        Sumcheck.partialSum (affineInnerShiftedPoly p.1 w p.2.1 p.2.2 vClaim) Fin.elim0 = 0} =
      {p | spartanInnerRelIn p (w, vClaim)} := by
    ext ⟨x, rx, r⟩
    exact partialSum_affineInnerShiftedPoly_eq_zero_iff h2 x w rx r vClaim
  rwa [hlang] at h

end SpartanZKSpecializations

end Cslib.Crypto.Protocols.Spartan
