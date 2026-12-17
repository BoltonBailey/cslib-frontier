/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Protocols.PolynomialCommitment.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange

/-!
# Kate–Zaverucha–Goldberg (KZG) Polynomial Commitments

Algebraic formalization of the Kate–Zaverucha–Goldberg (KZG) pairing-based polynomial commitment
scheme [KateZaveruchaGoldberg2010] over `Cslib.Crypto.PairingGroupFamily`, integrating directly
with `Cslib.Crypto.Protocols.PolyCommitScheme`:

1. **Structured reference string & commitments (`KZGSRS`, `KZGSRS.setup`, `kzgCommit`,
   `kzgCommitG1`):** powers `[τ ^ i]₀` (`i ≤ d`) and `[τ]₁` (plus `[τ ^ i]₁` for batch verification)
   over a `PairingGroupFamily` `P` at group parameters `desc : P.G₀.Desc`, with `F := ZMod q`
   (`q = P.G₀.order desc`). Proves `Add`/`SMul` homomorphism and exact evaluation in the exponent
   `kzgCommit (KZGSRS.setup P desc d τ) f = f.eval τ • P.G₀.generator desc` whenever
   `f.natDegree ≤ d`.
2. **Single-point opening & completeness (`kzgQuotient`, `kzgOpenSingle`, `kzgVerifySingle`,
   `kzgScheme`):** computes the Euclidean quotient `(f - C (f.eval z)) / (X - C z)`, commits to it,
   and checks `e(C - y • g₀, g₁) = e(π, [τ]₁ - z • g₁)`. Proves `kzgVerifySingle_openSingle`,
   opening homomorphism (`kzgOpenSingle_add_proof`, `kzgOpenSingle_smul_proof`), and
   `kzgScheme.EvalComplete` / `kzgScheme.OpenValueCorrect`.
3. **Algebraic evaluation-binding extraction (`kzgExtractTrapdoor`,
   `extractTrapdoor_of_equivocation`, `succProbability_kzgScheme_evalBindingGame_le`):** given
   commitment `C`, point `z`, and two accepting openings `(y₁, π₁)`, `(y₂, π₂)` with `y₁ ≠ y₂` under
   `KZGSRS.setup P desc d τ`, bilinear non-degeneracy forces `τ ≠ z` and explicitly extracts
   `(y₂ - y₁)⁻¹ • (π₁ - π₂) = (τ - z)⁻¹ • g₀` (a `1`-SDH / shifted inverse trapdoor witness),
   yielding a concrete single-instance `PolyCommitScheme.evalBindingGame` advantage bound.
4. **Batch / multi-point opening (`kzgMultiQuotient`, `kzgOpenMulti`, `kzgVerifyMulti`):** uses
   Mathlib's vanishing polynomial `Lagrange.nodal S id` and Lagrange interpolant
   `Lagrange.interpolate S id y`, proving exact batch completeness (`kzgVerifyMulti_openMulti`),
   singleton correspondence (`kzgVerifyMulti_singleton`), and the algebraic multi-point
   equivocation relation (`kzgVerifyMulti_equivocation_relation`).

## Scope

This module formalizes only the standalone algebraic KZG construction
([KateZaveruchaGoldberg2010]): exact completeness, homomorphism, algebraic single-point `1`-SDH
equivocation extraction (`succProbability_kzgScheme_evalBindingGame_le`), and the multi-point
verification relation. It makes no computational `t`-SDH / `t`-polyDH hardness reduction claims,
PPT efficiency claims on bit-string encodings, zero-knowledge / hiding claims, or trapdoor-free
batch-equivocation extraction claims.

## References

* [A. Kate, G. M. Zaverucha, I. Goldberg, *Constant-Size Commitments to Polynomials and Their
  Applications*][KateZaveruchaGoldberg2010].
-/

public section

namespace Cslib.Crypto.Protocols.KZG

open Polynomial
open scoped BigOperators

section Core

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}

/-- Structured reference string for degree-`d` KZG commitments over `P` at group parameters `desc`,
storing `[τ ^ i]₀` (`i ≤ d`), `[τ]₁`, and `[τ ^ i]₁` (`i ≤ d`). -/
structure KZGSRS (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ) where
  /-- Powers of `τ` in the first source group `G₀`: `(τ ^ i) • g₀` for `i ≤ d`. -/
  g0Pow : Fin (d + 1) → P.G₀.Carrier desc
  /-- Secret trapdoor point `[τ]₁` in the second source group `G₁`. -/
  g1Tau : P.G₁.Carrier desc
  /-- Powers of `τ` in the second source group `G₁`: `(τ ^ i) • g₁` for `i ≤ d`. -/
  g1Pow : Fin (d + 1) → P.G₁.Carrier desc

/-- Honest trusted-setup SRS generated from trapdoor `τ : ZMod (P.G₀.order desc)`. -/
@[expose] def KZGSRS.setup (P : PairingGroupFamily) (desc : P.G₀.Desc) (d : ℕ)
    (τ : ZMod (P.G₀.order desc)) : KZGSRS P desc d where
  g0Pow i := (τ ^ i.val) • P.G₀.generator desc
  g1Tau := τ • P.G₁.generator desc
  g1Pow i := (τ ^ i.val) • P.G₁.generator desc

/-- KZG commitment to polynomial `f` in `G₀` under `srs`: `∑ i ≤ d, f.coeff i • g0Pow i`. -/
@[expose] def kzgCommit (srs : KZGSRS P desc d)
    (f : Polynomial (ZMod (P.G₀.order desc))) : P.G₀.Carrier desc :=
  ∑ i : Fin (d + 1), f.coeff i.val • srs.g0Pow i

/-- Auxiliary commitment to polynomial `f` in `G₁` under `srs`: `∑ i ≤ d, f.coeff i • g1Pow i`,
used by batch multi-point verification for the vanishing polynomial `Z_S`. -/
@[expose] def kzgCommitG1 (srs : KZGSRS P desc d)
    (f : Polynomial (ZMod (P.G₀.order desc))) : P.G₁.Carrier desc :=
  ∑ i : Fin (d + 1), f.coeff i.val • srs.g1Pow i

theorem kzgCommit_zero (srs : KZGSRS P desc d) : kzgCommit srs 0 = 0 := by
  simp [kzgCommit]

theorem kzgCommit_add (srs : KZGSRS P desc d)
    (f g : Polynomial (ZMod (P.G₀.order desc))) :
    kzgCommit srs (f + g) = kzgCommit srs f + kzgCommit srs g := by
  simp only [kzgCommit, coeff_add, add_smul, Finset.sum_add_distrib]

theorem kzgCommit_sub (srs : KZGSRS P desc d)
    (f g : Polynomial (ZMod (P.G₀.order desc))) :
    kzgCommit srs (f - g) = kzgCommit srs f - kzgCommit srs g := by
  simp only [kzgCommit, coeff_sub, sub_smul, Finset.sum_sub_distrib]

theorem kzgCommit_smul (srs : KZGSRS P desc d) (c : ZMod (P.G₀.order desc))
    (f : Polynomial (ZMod (P.G₀.order desc))) :
    kzgCommit srs (c • f) = c • kzgCommit srs f := by
  simp only [kzgCommit, smul_eq_C_mul, coeff_C_mul, ← smul_smul, Finset.smul_sum]

theorem kzgCommit_sum_smul {ι : Type*} (s : Finset ι) (srs : KZGSRS P desc d)
    (r : ι → ZMod (P.G₀.order desc)) (p : ι → Polynomial (ZMod (P.G₀.order desc))) :
    kzgCommit srs (∑ i ∈ s, r i • p i) = ∑ i ∈ s, r i • kzgCommit srs (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kzgCommit_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, kzgCommit_add, kzgCommit_smul, ih, Finset.sum_insert ha]

theorem kzgCommit_C (srs : KZGSRS P desc d) (c : ZMod (P.G₀.order desc)) :
    kzgCommit srs (C c) = c • srs.g0Pow 0 := by
  simp only [kzgCommit]
  rw [Finset.sum_eq_single_of_mem (0 : Fin (d + 1)) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    have hival : i.val ≠ 0 := Fin.val_ne_of_ne hi
    simp [coeff_C, hival]

private theorem sum_coeff_smul_eq_eval {M : Type*} [AddCommGroup M]
    {q : ℕ} [Module (ZMod q) M] (g : M) (f : Polynomial (ZMod q)) {d : ℕ}
    (hf : f.natDegree ≤ d) (τ : ZMod q) :
    (∑ i : Fin (d + 1), f.coeff i.val • (τ ^ i.val) • g) = f.eval τ • g := by
  have hlt : f.natDegree < d + 1 := Nat.lt_succ_of_le hf
  have hsum :
      (∑ i : Fin (d + 1), f.coeff i.val • (τ ^ i.val) • g) =
        (∑ i : Fin (d + 1), f.coeff i.val * τ ^ i.val) • g := by
    simp only [smul_smul, ← Finset.sum_smul]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun i => f.coeff i * τ ^ i),
    ← Polynomial.eval_eq_sum_range' hlt]

theorem kzgCommit_setup {τ : ZMod (P.G₀.order desc)}
    {f : Polynomial (ZMod (P.G₀.order desc))} (hf : f.natDegree ≤ d) :
    kzgCommit (KZGSRS.setup P desc d τ) f = f.eval τ • P.G₀.generator desc :=
  sum_coeff_smul_eq_eval (P.G₀.generator desc) f hf τ

theorem kzgCommitG1_setup {τ : ZMod (P.G₀.order desc)}
    {f : Polynomial (ZMod (P.G₀.order desc))} (hf : f.natDegree ≤ d) :
    kzgCommitG1 (KZGSRS.setup P desc d τ) f = f.eval τ • P.G₁.generator desc :=
  sum_coeff_smul_eq_eval (P.G₁.generator desc) f hf τ

private theorem pair_smul_generator_one {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (α : ZMod (P.G₀.order desc)) :
    P.pair desc (α • P.G₀.generator desc) (P.G₁.generator desc) = α • P.GT.generator desc := by
  conv_lhs => rhs; rw [← one_smul (ZMod (P.G₀.order desc)) (P.G₁.generator desc)]
  rw [P.pair_smul_generator_smul_generator, mul_one]

private theorem pairing_sub_generator_eq {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (comm : P.G₀.Carrier desc) (v₁ v₂ t : ZMod (P.G₀.order desc))
    (π₁ π₂ : P.G₀.Carrier desc)
    (hv₁ : P.pair desc (comm - v₁ • P.G₀.generator desc) (P.G₁.generator desc) =
      P.pair desc π₁ (t • P.G₁.generator desc))
    (hv₂ : P.pair desc (comm - v₂ • P.G₀.generator desc) (P.G₁.generator desc) =
      P.pair desc π₂ (t • P.G₁.generator desc)) :
    t • (π₁ - π₂) = (v₂ - v₁) • P.G₀.generator desc := by
  obtain ⟨α, hα⟩ := P.G₀.smul_generator_surjective desc (π₁ - π₂)
  dsimp only at hα
  have hsub := congrArg₂ (· - ·) hv₁ hv₂
  rw [← LinearMap.sub_apply, ← (P.pair desc).map_sub, ← LinearMap.sub_apply,
    ← (P.pair desc).map_sub] at hsub
  have hel : (comm - v₁ • P.G₀.generator desc) - (comm - v₂ • P.G₀.generator desc) =
      (v₂ - v₁) • P.G₀.generator desc := by
    rw [sub_smul]
    abel
  rw [hel, pair_smul_generator_one, ← hα, P.pair_smul_generator_smul_generator] at hsub
  have heq := P.GT.toFamily.smul_generator_injective desc hsub
  rw [← hα, smul_smul, mul_comm, ← heq]

private theorem pairing_extract_inverse_eq {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (comm : P.G₀.Carrier desc) (v₁ v₂ t : ZMod (P.G₀.order desc))
    (π₁ π₂ : P.G₀.Carrier desc) (hne : v₁ ≠ v₂)
    (hv₁ : P.pair desc (comm - v₁ • P.G₀.generator desc) (P.G₁.generator desc) =
      P.pair desc π₁ (t • P.G₁.generator desc))
    (hv₂ : P.pair desc (comm - v₂ • P.G₀.generator desc) (P.G₁.generator desc) =
      P.pair desc π₂ (t • P.G₁.generator desc)) :
    t ≠ 0 ∧ (v₂ - v₁)⁻¹ • (π₁ - π₂) = t⁻¹ • P.G₀.generator desc ∧
      P.pair desc ((v₂ - v₁)⁻¹ • (π₁ - π₂)) (t • P.G₁.generator desc) = P.GT.generator desc := by
  have hrel := pairing_sub_generator_eq comm v₁ v₂ t π₁ π₂ hv₁ hv₂
  have hdv : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have ht : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hrel
    exact hdv (P.G₀.smul_generator_injective desc (by simpa using hrel.symm))
  have hw : (v₂ - v₁)⁻¹ • (π₁ - π₂) = t⁻¹ • P.G₀.generator desc := by
    calc (v₂ - v₁)⁻¹ • (π₁ - π₂)
        = ((v₂ - v₁)⁻¹ * t⁻¹) • (t • (π₁ - π₂)) := by
            rw [smul_smul, mul_assoc, inv_mul_cancel₀ ht, mul_one]
      _ = ((v₂ - v₁)⁻¹ * t⁻¹) • ((v₂ - v₁) • P.G₀.generator desc) := by rw [hrel]
      _ = t⁻¹ • P.G₀.generator desc := by
            rw [smul_smul, mul_right_comm, inv_mul_cancel₀ hdv, one_mul]
  have hpair :
      P.pair desc ((v₂ - v₁)⁻¹ • (π₁ - π₂)) (t • P.G₁.generator desc) = P.GT.generator desc := by
    rw [hw, P.pair_smul_generator_smul_generator, inv_mul_cancel₀ ht, one_smul]
  exact ⟨ht, hw, hpair⟩

end Core

section SinglePoint

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}

/-- Witness quotient polynomial `(f - C (f.eval z)) / (X - C z)` for KZG opening at `z`. -/
@[expose] noncomputable def kzgQuotient {F : Type*} [Field F]
    (f : Polynomial F) (z : F) : Polynomial F :=
  (f - C (f.eval z)) / (X - C z)

theorem kzgQuotient_mul_X_sub_C {F : Type*} [Field F] (f : Polynomial F) (z : F) :
    kzgQuotient f z * (X - C z) = f - C (f.eval z) := by
  rw [kzgQuotient, mul_comm]
  exact EuclideanDomain.mul_div_cancel' (Polynomial.X_sub_C_ne_zero z)
    Polynomial.X_sub_C_dvd_sub_C_eval

theorem kzgQuotient_natDegree_le {F : Type*} [Field F]
    {f : Polynomial F} {z : F} {d : ℕ} (hf : f.natDegree ≤ d) :
    (kzgQuotient f z).natDegree ≤ d := by
  by_cases hq : kzgQuotient f z = 0
  · simp [hq]
  · have hmul : (kzgQuotient f z * (X - C z)).natDegree =
        (kzgQuotient f z).natDegree + (X - C z).natDegree :=
      natDegree_mul hq (Polynomial.X_sub_C_ne_zero z)
    rw [kzgQuotient_mul_X_sub_C, natDegree_X_sub_C] at hmul
    have hsub : (f - C (f.eval z)).natDegree ≤ d :=
      (natDegree_sub_le f (C (f.eval z))).trans (by simp [hf])
    omega

theorem kzgQuotient_add {F : Type*} [Field F] (f g : Polynomial F) (z : F) :
    kzgQuotient (f + g) z = kzgQuotient f z + kzgQuotient g z := by
  have hne : X - C z ≠ 0 := Polynomial.X_sub_C_ne_zero z
  apply mul_right_cancel₀ hne
  calc kzgQuotient (f + g) z * (X - C z)
      = (f + g) - C ((f + g).eval z) := kzgQuotient_mul_X_sub_C (f + g) z
    _ = (f - C (f.eval z)) + (g - C (g.eval z)) := by
        simp only [eval_add, map_add]
        ring
    _ = kzgQuotient f z * (X - C z) + kzgQuotient g z * (X - C z) := by
        rw [kzgQuotient_mul_X_sub_C, kzgQuotient_mul_X_sub_C]
    _ = (kzgQuotient f z + kzgQuotient g z) * (X - C z) := by ring

theorem kzgQuotient_smul {F : Type*} [Field F] (c : F) (f : Polynomial F) (z : F) :
    kzgQuotient (c • f) z = c • kzgQuotient f z := by
  have hne : X - C z ≠ 0 := Polynomial.X_sub_C_ne_zero z
  apply mul_right_cancel₀ hne
  calc kzgQuotient (c • f) z * (X - C z)
      = c • f - C ((c • f).eval z) := kzgQuotient_mul_X_sub_C (c • f) z
    _ = C c * (f - C (f.eval z)) := by
        simp only [smul_eq_C_mul, eval_mul, eval_C, map_mul, mul_sub]
    _ = C c * (kzgQuotient f z * (X - C z)) := by rw [kzgQuotient_mul_X_sub_C]
    _ = (c • kzgQuotient f z) * (X - C z) := by
        simp only [smul_eq_C_mul]
        ring

/-- Open `f` at point `z` under `srs`, returning `f.eval z` and
`kzgCommit srs (kzgQuotient f z)`. -/
@[expose] noncomputable def kzgOpenSingle (srs : KZGSRS P desc d)
    (f : Polynomial (ZMod (P.G₀.order desc))) (z : ZMod (P.G₀.order desc)) :
    PolyCommitScheme.Opening (ZMod (P.G₀.order desc)) (P.G₀.Carrier desc) where
  value := f.eval z
  proof := kzgCommit srs (kzgQuotient f z)

theorem kzgOpenSingle_add_proof (srs : KZGSRS P desc d)
    (f g : Polynomial (ZMod (P.G₀.order desc))) (z : ZMod (P.G₀.order desc)) :
    (kzgOpenSingle srs (f + g) z).proof =
      (kzgOpenSingle srs f z).proof + (kzgOpenSingle srs g z).proof := by
  simp only [kzgOpenSingle, kzgQuotient_add, kzgCommit_add]

theorem kzgOpenSingle_smul_proof (srs : KZGSRS P desc d) (c : ZMod (P.G₀.order desc))
    (f : Polynomial (ZMod (P.G₀.order desc))) (z : ZMod (P.G₀.order desc)) :
    (kzgOpenSingle srs (c • f) z).proof = c • (kzgOpenSingle srs f z).proof := by
  simp only [kzgOpenSingle, kzgQuotient_smul, kzgCommit_smul]

theorem kzgOpenSingle_sum_smul_proof {ι : Type*} (s : Finset ι) (srs : KZGSRS P desc d)
    (r : ι → ZMod (P.G₀.order desc)) (p : ι → Polynomial (ZMod (P.G₀.order desc)))
    (z : ZMod (P.G₀.order desc)) :
    (kzgOpenSingle srs (∑ i ∈ s, r i • p i) z).proof =
      ∑ i ∈ s, r i • (kzgOpenSingle srs (p i) z).proof := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [kzgOpenSingle, kzgQuotient, kzgCommit_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, kzgOpenSingle_add_proof, kzgOpenSingle_smul_proof, ih,
      Finset.sum_insert ha]

/-- Single-point KZG pairing verification:
`e(C - y • g₀, g₁) = e(π, [τ]₁ - z • g₁)`. -/
@[expose] def kzgVerifySingle (srs : KZGSRS P desc d) (comm : P.G₀.Carrier desc)
    (z y : ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) : Bool :=
  decide (P.pair desc (comm - y • P.G₀.generator desc) (P.G₁.generator desc) =
    P.pair desc π (srs.g1Tau - z • P.G₁.generator desc))

theorem kzgVerifySingle_eq_true_iff (srs : KZGSRS P desc d) (comm : P.G₀.Carrier desc)
    (z y : ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) :
    kzgVerifySingle srs comm z y π = true ↔
      P.pair desc (comm - y • P.G₀.generator desc) (P.G₁.generator desc) =
        P.pair desc π (srs.g1Tau - z • P.G₁.generator desc) := by
  simp [kzgVerifySingle]

/-- Exact completeness for single-point KZG openings (`f.natDegree ≤ d`) under `KZGSRS.setup`. -/
theorem kzgVerifySingle_openSingle (τ : ZMod (P.G₀.order desc))
    {f : Polynomial (ZMod (P.G₀.order desc))} (hf : f.natDegree ≤ d)
    (z : ZMod (P.G₀.order desc)) :
    let srs := KZGSRS.setup P desc d τ
    kzgVerifySingle srs (kzgCommit srs f) z (f.eval z)
      (kzgOpenSingle srs f z).proof = true := by
  rw [kzgVerifySingle_eq_true_iff]
  simp only [kzgOpenSingle]
  rw [kzgCommit_setup hf, kzgCommit_setup (kzgQuotient_natDegree_le hf)]
  have hg0 : (f.eval τ • P.G₀.generator desc) - f.eval z • P.G₀.generator desc =
      (f.eval τ - f.eval z) • P.G₀.generator desc := (sub_smul _ _ _).symm
  have hg1 : (KZGSRS.setup P desc d τ).g1Tau - z • P.G₁.generator desc =
      (τ - z) • P.G₁.generator desc := by
    simp only [KZGSRS.setup, ← sub_smul]
  rw [hg0, hg1, pair_smul_generator_one, P.pair_smul_generator_smul_generator]
  have heval : (kzgQuotient f z).eval τ * (τ - z) = f.eval τ - f.eval z := by
    have hmul := congrArg (fun p => Polynomial.eval τ p) (kzgQuotient_mul_X_sub_C f z)
    simpa only [eval_mul, eval_sub, eval_X, eval_C] using hmul
  rw [heval]

/-- Extract `(y₂ - y₁)⁻¹ • (π₁ - π₂)` from two equivocating single-point openings `(y₁, π₁)` and
`(y₂, π₂)` of the same commitment `comm` at point `z`. -/
@[expose] def kzgExtractTrapdoor {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (y₁ : ZMod (P.G₀.order desc)) (π₁ : P.G₀.Carrier desc)
    (y₂ : ZMod (P.G₀.order desc)) (π₂ : P.G₀.Carrier desc) : P.G₀.Carrier desc :=
  (y₂ - y₁)⁻¹ • (π₁ - π₂)

/-- Algebraic evaluation-binding extraction (`1`-SDH / shifted trapdoor witness): if two distinct
claimed values `y₁ ≠ y₂` verify for the same commitment `comm` at the same point `z` under
`KZGSRS.setup P desc d τ`, then bilinear non-degeneracy forces `τ ≠ z` and
`kzgExtractTrapdoor y₁ π₁ y₂ π₂ = (τ - z)⁻¹ • P.G₀.generator desc`, satisfying
`P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc`. -/
theorem extractTrapdoor_of_equivocation (τ : ZMod (P.G₀.order desc))
    (comm : P.G₀.Carrier desc) (z y₁ : ZMod (P.G₀.order desc)) (π₁ : P.G₀.Carrier desc)
    (y₂ : ZMod (P.G₀.order desc)) (π₂ : P.G₀.Carrier desc)
    (hne : y₁ ≠ y₂)
    (hv₁ : kzgVerifySingle (KZGSRS.setup P desc d τ) comm z y₁ π₁ = true)
    (hv₂ : kzgVerifySingle (KZGSRS.setup P desc d τ) comm z y₂ π₂ = true) :
    let srs := KZGSRS.setup P desc d τ
    let w := kzgExtractTrapdoor y₁ π₁ y₂ π₂
    τ ≠ z ∧ w = (τ - z)⁻¹ • P.G₀.generator desc ∧
      P.pair desc w (srs.g1Tau - z • P.G₁.generator desc) = P.GT.generator desc := by
  rw [kzgVerifySingle_eq_true_iff] at hv₁ hv₂
  have h1 : (KZGSRS.setup P desc d τ).g1Tau - z • P.G₁.generator desc =
      (τ - z) • P.G₁.generator desc := by
    simp only [KZGSRS.setup, ← sub_smul]
  rw [h1] at hv₁ hv₂
  obtain ⟨ht, hw, hpair⟩ := pairing_extract_inverse_eq comm y₁ y₂ (τ - z) π₁ π₂ hne hv₁ hv₂
  exact ⟨sub_ne_zero.mp ht, hw, by simpa only [kzgExtractTrapdoor, h1] using hpair⟩

/-- KZG as a `Cslib.Crypto.Protocols.PolyCommitScheme` over degree-`≤ d` polynomials. -/
@[expose] noncomputable def kzgScheme (srs : KZGSRS P desc d) :
    PolyCommitScheme (Polynomial (ZMod (P.G₀.order desc))) Unit
      (ZMod (P.G₀.order desc)) (ZMod (P.G₀.order desc))
      (P.G₀.Carrier desc) (P.G₀.Carrier desc) where
  eval f z := f.eval z
  ValidPoly f := f.natDegree ≤ d
  commit f _ := kzgCommit srs f
  openEval f _ z := kzgOpenSingle srs f z
  verifyEval comm z y π := kzgVerifySingle srs comm z y π

theorem kzgScheme_evalComplete (τ : ZMod (P.G₀.order desc)) :
    (kzgScheme (KZGSRS.setup P desc d τ) :
      PolyCommitScheme _ _ _ _ _ _).EvalComplete := by
  intro f _ z hf
  exact ⟨rfl, kzgVerifySingle_openSingle τ hf z⟩

theorem kzgScheme_openValueCorrect (srs : KZGSRS P desc d) :
    (kzgScheme srs).OpenValueCorrect := by
  intro _ _ _ _
  rfl

/-- Concrete single-instance KZG evaluation-binding advantage bound: for any trapdoor distribution
`τDist` over `ZMod (P.G₀.order desc)` and any adversary given only the public SRS
`KZGSRS.setup P desc d τ`, the probability of outputting an evaluation equivocation for `kzgScheme`
is at most the probability that `kzgExtractTrapdoor` recovers a shifted `1`-SDH witness
`(z, (τ - z)⁻¹ • g₀)` with `τ ≠ z`. This is an algebraic concrete game inequality (not an
asymptotic computational security theorem; see `CslibFrontier.Crypto.Computational.KZG.Security`
and `CslibFrontier.Crypto.Protocols.KZG.Concrete` for certified uniform strict-PPT reductions). -/
theorem succProbability_kzgScheme_evalBindingGame_le
    (τDist : PMF (ZMod (P.G₀.order desc)))
    (adversary : KZGSRS P desc d →
      ProbComp (PolyCommitScheme.EvalEquivocation
        (ZMod (P.G₀.order desc)) (ZMod (P.G₀.order desc))
        (P.G₀.Carrier desc) (P.G₀.Carrier desc))) :
    (PolyCommitScheme.evalBindingGame τDist (KZGSRS.setup P desc d)
        (fun srs => kzgScheme srs) adversary).succProbability ≤
      (PolyCommitScheme.witnessGame τDist (KZGSRS.setup P desc d)
        (fun τ (w : ZMod (P.G₀.order desc) × P.G₀.Carrier desc) =>
          decide (τ ≠ w.fst ∧ w.snd = (τ - w.fst)⁻¹ • P.G₀.generator desc))
        (fun srs =>
          (fun eqv => (eqv.point, kzgExtractTrapdoor eqv.value₁ eqv.proof₁
            eqv.value₂ eqv.proof₂)) <$> adversary srs)).succProbability := by
  refine PolyCommitScheme.succProbability_evalBindingGame_le τDist (KZGSRS.setup P desc d)
    (fun srs => kzgScheme srs) _ _ (fun τ _ eqv heqv => ?_) adversary
  obtain ⟨hτ, hw, _⟩ := extractTrapdoor_of_equivocation τ eqv.commitment eqv.point
    eqv.value₁ eqv.proof₁ eqv.value₂ eqv.proof₂ heqv.1 heqv.2.1 heqv.2.2
  exact decide_eq_true ⟨hτ, hw⟩

end SinglePoint

section MultiPoint

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}

/-- Batch quotient polynomial `(f - Lagrange.interpolate S id (fun z => f.eval z)) /
Lagrange.nodal S id` for multi-point opening of `f` on `S`. -/
@[expose] noncomputable def kzgMultiQuotient {F : Type*} [Field F] [DecidableEq F]
    (f : Polynomial F) (S : Finset F) : Polynomial F :=
  (f - _root_.Lagrange.interpolate S id (fun z => f.eval z)) / _root_.Lagrange.nodal S id

private theorem natDegree_interpolate_le {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (y : F → F) {d : ℕ} (hS : S.card ≤ d) :
    (_root_.Lagrange.interpolate S id y).natDegree ≤ d := by
  by_cases h0 : _root_.Lagrange.interpolate S id y = 0
  · simp [h0]
  · have hlt := _root_.Lagrange.degree_interpolate_lt y
      (Function.injective_id.injOn (s := (S : Set F)))
    rw [Polynomial.degree_eq_natDegree h0] at hlt
    exact Nat.le_trans (Nat.le_of_lt (WithBot.coe_lt_coe.mp hlt)) hS

private theorem nodal_dvd_sub_interpolate {F : Type*} [Field F] [DecidableEq F]
    (f : Polynomial F) (S : Finset F) :
    _root_.Lagrange.nodal S id ∣ f - _root_.Lagrange.interpolate S id (fun z => f.eval z) := by
  rw [_root_.Lagrange.nodal_dvd_iff_eval_eq_zero
    (fun _ _ _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij))]
  intro z hz
  rw [eval_sub, _root_.Lagrange.eval_interpolate_at_node _ Function.injective_id.injOn hz,
    id_eq, sub_self]

/-- The multi-point KZG quotient satisfies `kzgMultiQuotient f S * nodal S = f - I_S`. -/
theorem kzgMultiQuotient_mul_nodal {F : Type*} [Field F] [DecidableEq F]
    (f : Polynomial F) (S : Finset F) :
    kzgMultiQuotient f S * _root_.Lagrange.nodal S id =
      f - _root_.Lagrange.interpolate S id (fun z => f.eval z) := by
  rw [kzgMultiQuotient, mul_comm]
  exact EuclideanDomain.mul_div_cancel' _root_.Lagrange.nodal_ne_zero
    (nodal_dvd_sub_interpolate f S)

/-- Multi-point KZG quotient on the empty set is the polynomial itself. -/
theorem kzgMultiQuotient_empty {F : Type*} [Field F] [DecidableEq F] (f : Polynomial F) :
    kzgMultiQuotient f (∅ : Finset F) = f := by
  simpa [_root_.Lagrange.nodal, _root_.Lagrange.interpolate] using kzgMultiQuotient_mul_nodal f ∅

/-- Dividing out one fresh point `z ∉ S` via `kzgQuotient` before taking the multi-point quotient
on `S` equals `kzgMultiQuotient f (insert z S)`. -/
theorem kzgMultiQuotient_kzgQuotient {F : Type*} [Field F] [DecidableEq F]
    (f : Polynomial F) {z : F} {S : Finset F} (hz : z ∉ S) :
    kzgMultiQuotient (kzgQuotient f z) S = kzgMultiQuotient f (insert z S) := by
  let Q₁ := kzgQuotient f z
  let Q₂ := kzgMultiQuotient Q₁ S
  let R := C (f.eval z) + _root_.Lagrange.interpolate S id (fun w => Q₁.eval w) * (X - C z)
  have hnodal : _root_.Lagrange.nodal (insert z S) id =
      _root_.Lagrange.nodal S id * (X - C z) := by
    simp [_root_.Lagrange.nodal, hz, mul_comm]
  have hmul : Q₂ * _root_.Lagrange.nodal (insert z S) id = f - R := by
    rw [hnodal, ← mul_assoc, kzgMultiQuotient_mul_nodal, sub_mul, kzgQuotient_mul_X_sub_C]
    dsimp [R]
    ring
  have hdeg : R.degree < (insert z S).card := by
    rw [Finset.card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one]
    have hC : (C (f.eval z)).degree < (S.card : WithBot ℕ) + 1 :=
      degree_C_le.trans_lt (by exact_mod_cast Nat.succ_pos S.card)
    have hI : (_root_.Lagrange.interpolate S id (fun w => Q₁.eval w) * (X - C z)).degree <
        (S.card : WithBot ℕ) + 1 := by
      refine (degree_mul_le _ _).trans_lt ?_
      rw [degree_X_sub_C]
      exact WithBot.add_lt_add_right (by simp)
        (_root_.Lagrange.degree_interpolate_lt (fun w => Q₁.eval w) Function.injective_id.injOn)
    exact (degree_add_le _ _).trans_lt (max_lt hC hI)
  have heval : ∀ w ∈ insert z S, R.eval w = f.eval w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · simp [R]
    · have hq := congrArg (Polynomial.eval w) (kzgQuotient_mul_X_sub_C f z)
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hq
      have hi := _root_.Lagrange.eval_interpolate_at_node (fun t => Q₁.eval t)
        Function.injective_id.injOn hwS
      simp only [R, eval_add, eval_C, eval_mul, eval_sub, eval_X, id_eq] at hi ⊢
      rw [hi, hq]
      ring
  have hR : R = _root_.Lagrange.interpolate (insert z S) id (fun w => f.eval w) := by
    rw [_root_.Lagrange.eq_interpolate (s := insert z S) (v := id)
      Function.injective_id.injOn hdeg]
    exact _root_.Lagrange.interpolate_eq_of_values_eq_on _ _ fun w hw => heval w hw
  refine mul_right_cancel₀ (_root_.Lagrange.nodal_ne_zero (s := insert z S) (v := id)) ?_
  rw [hmul, hR, kzgMultiQuotient_mul_nodal]

private theorem eq_interpolate_of_natDegree_lt_card {F : Type*} [Field F] [DecidableEq F]
    {f : Polynomial F} {S : Finset F} (h : f.natDegree < S.card) :
    f = _root_.Lagrange.interpolate S id (fun z => f.eval z) := by
  refine _root_.Lagrange.eq_interpolate Function.injective_id.injOn ?_
  by_cases hf0 : f = 0
  · simp [hf0]
  · rw [Polynomial.degree_eq_natDegree hf0]
    exact_mod_cast h

private theorem kzgMultiQuotient_natDegree_le {F : Type*} [Field F] [DecidableEq F]
    {f : Polynomial F} {S : Finset F} {d : ℕ} (hf : f.natDegree ≤ d) :
    (kzgMultiQuotient f S).natDegree ≤ d := by
  by_cases hS : S.card ≤ d
  · by_cases hq : kzgMultiQuotient f S = 0
    · simp [hq]
    · have hmul : (kzgMultiQuotient f S * _root_.Lagrange.nodal S id).natDegree =
          (kzgMultiQuotient f S).natDegree + (_root_.Lagrange.nodal S id).natDegree :=
        natDegree_mul hq _root_.Lagrange.nodal_ne_zero
      rw [kzgMultiQuotient_mul_nodal, _root_.Lagrange.natDegree_nodal] at hmul
      have hsub : (f - _root_.Lagrange.interpolate S id (fun z => f.eval z)).natDegree ≤ d :=
        (natDegree_sub_le f _).trans (max_le hf (natDegree_interpolate_le S _ hS))
      omega
  · have heq := eq_interpolate_of_natDegree_lt_card (lt_of_le_of_lt hf (Nat.lt_of_not_ge hS))
    simp [kzgMultiQuotient, ← heq]

/-- Batch multi-point KZG opening proof `kzgCommit srs (kzgMultiQuotient f S)` for subset `S`. -/
@[expose] noncomputable def kzgOpenMulti (srs : KZGSRS P desc d)
    (f : Polynomial (ZMod (P.G₀.order desc))) (S : Finset (ZMod (P.G₀.order desc))) :
    P.G₀.Carrier desc :=
  kzgCommit srs (kzgMultiQuotient f S)

/-- Batch multi-point KZG pairing verification:
`e(C - commit(I_S), g₁) = e(π, commitG1(Z_S))`. -/
@[expose] noncomputable def kzgVerifyMulti (srs : KZGSRS P desc d) (comm : P.G₀.Carrier desc)
    (S : Finset (ZMod (P.G₀.order desc)))
    (y : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) : Bool :=
  @decide
    (P.pair desc (comm - kzgCommit srs (_root_.Lagrange.interpolate S id y))
        (P.G₁.generator desc) =
      P.pair desc π (kzgCommitG1 srs (_root_.Lagrange.nodal S id)))
    (Classical.propDecidable _)

theorem kzgVerifyMulti_eq_true_iff (srs : KZGSRS P desc d) (comm : P.G₀.Carrier desc)
    (S : Finset (ZMod (P.G₀.order desc)))
    (y : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) :
    kzgVerifyMulti srs comm S y π = true ↔
      P.pair desc (comm - kzgCommit srs (_root_.Lagrange.interpolate S id y))
          (P.G₁.generator desc) =
        P.pair desc π (kzgCommitG1 srs (_root_.Lagrange.nodal S id)) := by
  simp [kzgVerifyMulti]

/-- Exact completeness for batch multi-point KZG openings (`f.natDegree ≤ d`) under
`KZGSRS.setup`. -/
theorem kzgVerifyMulti_openMulti (τ : ZMod (P.G₀.order desc))
    {f : Polynomial (ZMod (P.G₀.order desc))} {S : Finset (ZMod (P.G₀.order desc))}
    (hf : f.natDegree ≤ d) :
    let srs := KZGSRS.setup P desc d τ
    kzgVerifyMulti srs (kzgCommit srs f) S (fun z => f.eval z) (kzgOpenMulti srs f S) = true := by
  rw [kzgVerifyMulti_eq_true_iff]
  simp only [kzgOpenMulti]
  by_cases hS : S.card ≤ d
  · have hIdeg := natDegree_interpolate_le S (fun z => f.eval z) hS
    have hZdeg : (_root_.Lagrange.nodal S id).natDegree ≤ d := by
      rw [_root_.Lagrange.natDegree_nodal]
      exact hS
    have hQdeg := kzgMultiQuotient_natDegree_le (S := S) hf
    rw [kzgCommit_setup hf, kzgCommit_setup hIdeg, kzgCommit_setup hQdeg, kzgCommitG1_setup hZdeg]
    rw [← sub_smul, pair_smul_generator_one, P.pair_smul_generator_smul_generator]
    have heval : (kzgMultiQuotient f S).eval τ * (_root_.Lagrange.nodal S id).eval τ =
        f.eval τ - (_root_.Lagrange.interpolate S id (fun z => f.eval z)).eval τ := by
      have hmul := congrArg (fun p => Polynomial.eval τ p) (kzgMultiQuotient_mul_nodal f S)
      simpa only [eval_mul, eval_sub] using hmul
    rw [heval]
  · have heq := eq_interpolate_of_natDegree_lt_card (lt_of_le_of_lt hf (Nat.lt_of_not_ge hS))
    simp [kzgMultiQuotient, ← heq, kzgCommit_zero]

/-- On a singleton set `{z}` under `KZGSRS.setup` (`1 ≤ d`), `kzgVerifyMulti` agrees identically
with `kzgVerifySingle`. -/
theorem kzgVerifyMulti_singleton (τ : ZMod (P.G₀.order desc)) (hd : 1 ≤ d)
    (comm : P.G₀.Carrier desc) (z : ZMod (P.G₀.order desc))
    (y : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc)) (π : P.G₀.Carrier desc) :
    let srs := KZGSRS.setup P desc d τ
    kzgVerifyMulti srs comm {z} y π = kzgVerifySingle srs comm z (y z) π := by
  have hZ : _root_.Lagrange.nodal ({z} : Finset (ZMod (P.G₀.order desc))) id = X - C z := by
    simp [_root_.Lagrange.nodal]
  have hZdeg :
      (_root_.Lagrange.nodal ({z} : Finset (ZMod (P.G₀.order desc))) id).natDegree ≤ d := by
    rw [_root_.Lagrange.natDegree_nodal, Finset.card_singleton]
    exact hd
  rw [Bool.eq_iff_iff, kzgVerifyMulti_eq_true_iff, kzgVerifySingle_eq_true_iff]
  rw [_root_.Lagrange.interpolate_singleton, kzgCommit_C, kzgCommitG1_setup hZdeg, hZ]
  simp only [KZGSRS.setup, Fin.val_zero, pow_zero, one_smul, eval_sub, eval_X, eval_C, sub_smul]

/-- Algebraic multi-point equivocation relation on subset `S` (`S.card ≤ d`): if two claimed
evaluation maps `y₁, y₂` verify with proofs `π₁, π₂` for the same commitment `comm` under
`KZGSRS.setup P desc d τ`, then
`(Lagrange.nodal S id).eval τ • (π₁ - π₂) =
  ((Lagrange.interpolate S id y₂ - Lagrange.interpolate S id y₁).eval τ) • P.G₀.generator desc`.
In particular, if `(Lagrange.interpolate S id y₁).eval τ ≠ (Lagrange.interpolate S id y₂).eval τ`,
this forces `(Lagrange.nodal S id).eval τ ≠ 0`. Unlike single-point
`extractTrapdoor_of_equivocation`, for `#S ≥ 2` the right-hand scalar depends on the secret `τ`, so
this relation is an algebraic exponent identity rather than trapdoor-free extraction. -/
theorem kzgVerifyMulti_equivocation_relation (τ : ZMod (P.G₀.order desc))
    (comm : P.G₀.Carrier desc) (S : Finset (ZMod (P.G₀.order desc))) (hS : S.card ≤ d)
    (y₁ y₂ : ZMod (P.G₀.order desc) → ZMod (P.G₀.order desc)) (π₁ π₂ : P.G₀.Carrier desc)
    (hv₁ : kzgVerifyMulti (KZGSRS.setup P desc d τ) comm S y₁ π₁ = true)
    (hv₂ : kzgVerifyMulti (KZGSRS.setup P desc d τ) comm S y₂ π₂ = true) :
    (_root_.Lagrange.nodal S id).eval τ • (π₁ - π₂) =
      ((_root_.Lagrange.interpolate S id y₂ - _root_.Lagrange.interpolate S id y₁).eval τ) •
        P.G₀.generator desc := by
  rw [kzgVerifyMulti_eq_true_iff] at hv₁ hv₂
  have hI₁ := natDegree_interpolate_le S y₁ hS
  have hI₂ := natDegree_interpolate_le S y₂ hS
  have hZdeg : (_root_.Lagrange.nodal S id).natDegree ≤ d := by
    rw [_root_.Lagrange.natDegree_nodal]
    exact hS
  rw [kzgCommit_setup hI₁, kzgCommitG1_setup hZdeg] at hv₁
  rw [kzgCommit_setup hI₂, kzgCommitG1_setup hZdeg] at hv₂
  simpa only [eval_sub] using pairing_sub_generator_eq comm
    ((_root_.Lagrange.interpolate S id y₁).eval τ)
    ((_root_.Lagrange.interpolate S id y₂).eval τ)
    ((_root_.Lagrange.nodal S id).eval τ) π₁ π₂ hv₁ hv₂

end MultiPoint

end Cslib.Crypto.Protocols.KZG
