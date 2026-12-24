/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PolynomialIOP.Subgroup
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

import CslibFrontier.Crypto.Protocols.Plonk.PermutationArgument
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.NatDegree

/-!
# PLONK Univariate Polynomial IOP

Standalone algebraic and information-theoretic formalization of the PLONK 3-wire arithmetization
and multiplicative-subgroup univariate Polynomial IOP (motivated by
[GabizonWilliamsonCiobotaru2019]), built on the shared multiplicative-subgroup domain and
grand-product conservation layer `CslibFrontier.Crypto.Protocols.PolynomialIOP.Subgroup`:

1. **Arithmetization (`PlonkCircuit`, `PlonkWitness`, `PlonkGateSat`, `PlonkCopySat`, `PlonkSat`)**:
   `n`-gate circuits with selector vectors `(qL, qR, qO, qM, qC)` and a copy-constraint permutation
   `σ : Equiv.Perm (Fin 3 × Fin n)` on the `3 * n` wire positions.
2. **Coset tags and first-node basis (`lagrangeZero`, `tag`)**: first Lagrange basis polynomial
   `L₀` on `PolynomialIOP.subgroupNodes n ω` and coset tags `tag k ω (r, i) = k r * ω ^ i`.
3. **Bivariate permutation polynomial and grand product (`permPolyL`, `permPolyR`,
   `plonk_copySat_iff_permPoly_eq`, `plonkGrandProd`)**: equivalence between wire copy satisfaction
   and bivariate polynomial equality `permPolyL = permPolyR` over any integral domain under
   injective coset tags, together with the honest grand-product interpolant `plonkGrandProd`.
4. **Univariate PIOP completeness and soundness (`plonkPIOPVerify`, `plonkPIOP_complete`,
   `toOuterMeasure_permPoly_collision_le`, `toOuterMeasure_plonkAgg_dvd_le`,
   `toOuterMeasure_plonkQuot_eval_eq_le`, `plonkPIOP_sound_le`)**: zero-error completeness under
   nonzero grand-product denominators (requiring no tag-injectivity assumption) and Schwartz-Zippel
   soundness bound `(3 * n + 4 * D + 2) / |F|` for any degree bound `D` with `n ≤ D` (`(7 * n + 2) /
   |F|` at `D = n`) and any adaptive prover strategies `Z_strat β γ` (`natDegree ≤ D`) and
   `t_strat β γ α` (`natDegree + n ≤ 4 * D`) against fixed degree-`≤ D` witness polynomials
   `(a, b, c)` failing `PlonkSat`.

## Scope

This module is a standalone algebraic and information-theoretic Polynomial IOP building block; no
primary-source section, page, or theorem locators or `register_result` entry are claimed. Key
model boundaries:

* `plonkPIOP_complete` assumes nonzero grand-product denominators at `(β, γ)`; `plonkPIOP_sound_le`
  requires no denominator guard.
* `plonkPIOP_sound_le` quantifies over an arbitrary degree bound `D` (`n ≤ D`), fixed degree-`≤ D`
  witness polynomials `(a, b, c)`, and adaptive round strategies `Z_strat β γ` (`natDegree ≤ D`) and
  `t_strat β γ α` (`natDegree + n ≤ 4 * D`) under uniform challenges `GrandProdChallenges F`
  (`β, γ, α, ζ`), recovering `(7 * n + 2) / |F|` at `D = n` and `(3 * n + 4 * tSrs + 2) / |F|` at
  the SRS degree bound `D = tSrs`.
* Polynomial commitment compilation (see `CslibFrontier.Crypto.Protocols.Plonk.KZG`), Fiat–Shamir
  compilation, zero-knowledge blinding, and public-input separation are out of scope for this
  module.

## Main definitions

* `Cslib.Crypto.Protocols.Plonk.PlonkCircuit`, `Cslib.Crypto.Protocols.Plonk.PlonkWitness`,
  `Cslib.Crypto.Protocols.Plonk.wireVal`, `Cslib.Crypto.Protocols.Plonk.PlonkGateSat`,
  `Cslib.Crypto.Protocols.Plonk.PlonkCopySat`, `Cslib.Crypto.Protocols.Plonk.PlonkSat`:
  3-wire PLONK circuit arithmetization and satisfiability predicates.
* `Cslib.Crypto.Protocols.Plonk.lagrangeZero`, `Cslib.Crypto.Protocols.Plonk.tag`: first-node
  Lagrange basis polynomial `L₀` and coset wire tags.
* `Cslib.Crypto.Protocols.Plonk.permPolyL`, `Cslib.Crypto.Protocols.Plonk.permPolyR`,
  `Cslib.Crypto.Protocols.Plonk.plonkGrandProd`: bivariate permutation polynomials and honest
  grand-product interpolant.
* `Cslib.Crypto.Protocols.Plonk.permSigPoly`, `Cslib.Crypto.Protocols.Plonk.plonkGatePoly`,
  `Cslib.Crypto.Protocols.Plonk.plonkPermStepPoly`, `Cslib.Crypto.Protocols.Plonk.plonkAggPoly`,
  `Cslib.Crypto.Protocols.Plonk.plonkQuotPoly`, `Cslib.Crypto.Protocols.Plonk.plonkPIOPVerify`:
  univariate PIOP polynomials and verifier check.

## Main results

* `Cslib.Crypto.Protocols.Plonk.plonk_copySat_iff_permPoly_eq`: copy satisfaction iff
  `permPolyL = permPolyR` under injective coset tags over any integral domain.
* `Cslib.Crypto.Protocols.Plonk.plonkPIOP_complete`: completeness of the univariate PLONK PIOP.
* `Cslib.Crypto.Protocols.Plonk.toOuterMeasure_permPoly_collision_le`,
  `Cslib.Crypto.Protocols.Plonk.toOuterMeasure_plonkAgg_dvd_le`,
  `Cslib.Crypto.Protocols.Plonk.toOuterMeasure_plonkQuot_eval_eq_le`,
  `Cslib.Crypto.Protocols.Plonk.plonkPIOP_sound_le`: round-by-round and composed
  `(3 * n + 4 * D + 2) / |F|` univariate PIOP soundness bounds (`(7 * n + 2) / |F|` at `D = n`).

## References

Background reference motivating the PLONK univariate PIOP (primary-source PDF was not inspected
locally for theorem or section locators):

* [A. Gabizon, Z. J. Williamson, and O. Ciobotaru, *PLONK: Permutations over Lagrange-bases for
  Oecumenical Noninteractive arguments of Knowledge*][GabizonWilliamsonCiobotaru2019], IACR
  Cryptology ePrint Archive, Paper 2019/953.
-/

public section

namespace Cslib.Crypto.Protocols.Plonk

open Polynomial Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.PolynomialIOP
open scoped BigOperators ENNReal

section Arithmetization

/-- A PLONK arithmetic circuit with `n` gates over a ring `F`: selector vectors
`(qL, qR, qO, qM, qC)` and copy-constraint wiring permutation `σ` on `3 * n` wire positions. -/
structure PlonkCircuit (F : Type*) (n : ℕ) where
  /-- Left-wire selector on `Fin n`. -/
  qL : Fin n → F
  /-- Right-wire selector on `Fin n`. -/
  qR : Fin n → F
  /-- Output-wire selector on `Fin n`. -/
  qO : Fin n → F
  /-- Multiplication selector on `Fin n`. -/
  qM : Fin n → F
  /-- Constant selector on `Fin n`. -/
  qC : Fin n → F
  /-- Copy-constraint wiring permutation on `Fin 3 × Fin n`. -/
  σ : Equiv.Perm (Fin 3 × Fin n)

/-- A witness assignment for a PLONK circuit with `n` gates: left (`a`), right (`b`), and output
(`c`) wire vectors. -/
structure PlonkWitness (F : Type*) (n : ℕ) where
  /-- Left wire values. -/
  a : Fin n → F
  /-- Right wire values. -/
  b : Fin n → F
  /-- Output wire values. -/
  c : Fin n → F

/-- Flattened wire assignment `Fin 3 × Fin n → F` mapping `(0, i) ↦ a i`, `(1, i) ↦ b i`, and
`(2, i) ↦ c i`. -/
@[expose] def wireVal {F : Type*} {n : ℕ} (w : PlonkWitness F n) : Fin 3 × Fin n → F
  | (0, i) => w.a i
  | (1, i) => w.b i
  | (2, i) => w.c i

@[simp]
theorem wireVal_zero {F : Type*} {n : ℕ} (w : PlonkWitness F n) (i : Fin n) :
    wireVal w (0, i) = w.a i := rfl

@[simp]
theorem wireVal_one {F : Type*} {n : ℕ} (w : PlonkWitness F n) (i : Fin n) :
    wireVal w (1, i) = w.b i := rfl

@[simp]
theorem wireVal_two {F : Type*} {n : ℕ} (w : PlonkWitness F n) (i : Fin n) :
    wireVal w (2, i) = w.c i := rfl

/-- PLONK arithmetic gate satisfaction at every row `i : Fin n`. -/
@[expose] def PlonkGateSat {F : Type*} [CommRing F] {n : ℕ}
    (C : PlonkCircuit F n) (w : PlonkWitness F n) : Prop :=
  ∀ i : Fin n,
    C.qL i * w.a i + C.qR i * w.b i + C.qM i * w.a i * w.b i + C.qO i * w.c i + C.qC i = 0

instance {F : Type*} [CommRing F] [DecidableEq F] {n : ℕ}
    (C : PlonkCircuit F n) (w : PlonkWitness F n) : Decidable (PlonkGateSat C w) :=
  inferInstanceAs (Decidable (∀ i : Fin n,
    C.qL i * w.a i + C.qR i * w.b i + C.qM i * w.a i * w.b i + C.qO i * w.c i + C.qC i = 0))

/-- PLONK copy-constraint satisfaction: wire values are invariant along `C.σ`. -/
@[expose] def PlonkCopySat {F : Type*} {n : ℕ}
    (C : PlonkCircuit F n) (w : PlonkWitness F n) : Prop :=
  ∀ p : Fin 3 × Fin n, wireVal w (C.σ p) = wireVal w p

instance {F : Type*} [DecidableEq F] {n : ℕ}
    (C : PlonkCircuit F n) (w : PlonkWitness F n) : Decidable (PlonkCopySat C w) :=
  inferInstanceAs (Decidable (∀ p : Fin 3 × Fin n, wireVal w (C.σ p) = wireVal w p))

/-- Full PLONK circuit satisfaction: both gate constraints and copy constraints hold. -/
@[expose] def PlonkSat {F : Type*} [CommRing F] {n : ℕ}
    (C : PlonkCircuit F n) (w : PlonkWitness F n) : Prop :=
  PlonkGateSat C w ∧ PlonkCopySat C w

instance {F : Type*} [CommRing F] [DecidableEq F] {n : ℕ}
    (C : PlonkCircuit F n) (w : PlonkWitness F n) : Decidable (PlonkSat C w) :=
  inferInstanceAs (Decidable (PlonkGateSat C w ∧ PlonkCopySat C w))

end Arithmetization

section Domain

/-- The first Lagrange basis polynomial `L₀(X)` on `subgroupNodes n ω`: `L₀(1) = 1` and
`L₀(ω ^ i) = 0` for `i ≠ 0`. -/
noncomputable def lagrangeZero {F : Type*} [Field F] {n : ℕ} [NeZero n] (ω : F) : F[X] :=
  Lagrange.basis (Finset.univ : Finset (Fin n)) (subgroupNodes n ω) 0

@[simp]
theorem eval_lagrangeZero_zero {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {ω : F} (hω : IsPrimitiveRoot ω n) :
    (lagrangeZero (n := n) ω).eval (subgroupNodes n ω (0 : Fin n)) = 1 :=
  Lagrange.eval_basis_self (subgroupNodes_injective hω).injOn (Finset.mem_univ _)

theorem eval_lagrangeZero_ne {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (ω : F) {i : Fin n} (hi : i ≠ 0) :
    (lagrangeZero (n := n) ω).eval (subgroupNodes n ω i) = 0 :=
  Lagrange.eval_basis_of_ne (v := subgroupNodes n ω) hi.symm (Finset.mem_univ i)

private theorem natDegree_lagrangeZero_le {F : Type*} [Field F] {n : ℕ} [NeZero n] (ω : F) :
    (lagrangeZero (n := n) ω).natDegree ≤ n - 1 :=
  natDegree_subgroupBasis_le ω 0

/-- Coset wire position tag `tag k ω (r, i) = k r * ω ^ i.val`. -/
@[expose] def tag {F : Type*} [CommRing F] {n : ℕ} (k : Fin 3 → F) (ω : F)
    (p : Fin 3 × Fin n) : F :=
  k p.1 * ω ^ p.2.val

end Domain

section PermutationArgument

/-- Left-hand bivariate permutation polynomial `∏_p (val p + tag p * β + γ)` in
`MvPolynomial (Fin 2) F` (with `X 0 = β`, `X 1 = γ`), instantiating `permArgPolyL` at `m = 3`. -/
noncomputable def permPolyL {F : Type*} [CommRing F] {n : ℕ}
    (tagFn : Fin 3 × Fin n → F) (val : Fin 3 × Fin n → F) : MvPolynomial (Fin 2) F :=
  permArgPolyL tagFn val

/-- Right-hand bivariate permutation polynomial `∏_p (val p + tag (σ p) * β + γ)` in
`MvPolynomial (Fin 2) F` (with `X 0 = β`, `X 1 = γ`), instantiating `permArgPolyR` at `m = 3`. -/
noncomputable def permPolyR {F : Type*} [CommRing F] {n : ℕ}
    (tagFn : Fin 3 × Fin n → F) (σ : Equiv.Perm (Fin 3 × Fin n)) (val : Fin 3 × Fin n → F) :
    MvPolynomial (Fin 2) F :=
  permArgPolyR tagFn σ val

/-- **Permutation polynomial identity**: provided `tag k ω` is injective on `Fin 3 × Fin n`,
copy satisfaction `PlonkCopySat C w` holds iff `permPolyL = permPolyR` as bivariate polynomials
in `(β, γ)`. -/
theorem plonk_copySat_iff_permPoly_eq {F : Type*} [CommRing F] [IsDomain F] {n : ℕ}
    (C : PlonkCircuit F n) (w : PlonkWitness F n) (k : Fin 3 → F) (ω : F)
    (hinj : Function.Injective (tag (n := n) k ω)) :
    PlonkCopySat C w ↔ permPolyL (tag k ω) (wireVal w) = permPolyR (tag k ω) C.σ (wireVal w) :=
  permArg_copySat_iff_prod_eq k ω C.σ (wireVal w)
    ((disjointCosetShifts_iff_injective (n := n) k ω).mpr hinj)

private def stepNum {F : Type*} [CommRing F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (a b c : F[X]) (β γ : F) (i : Fin n) : F :=
  (a.eval (subgroupNodes n ω i) + β * tag k ω (0, i) + γ) *
    (b.eval (subgroupNodes n ω i) + β * tag k ω (1, i) + γ) *
    (c.eval (subgroupNodes n ω i) + β * tag k ω (2, i) + γ)

private def stepDen {F : Type*} [CommRing F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n))
    (a b c : F[X]) (β γ : F) (i : Fin n) : F :=
  (a.eval (subgroupNodes n ω i) + β * tag k ω (σ (0, i)) + γ) *
    (b.eval (subgroupNodes n ω i) + β * tag k ω (σ (1, i)) + γ) *
    (c.eval (subgroupNodes n ω i) + β * tag k ω (σ (2, i)) + γ)

private theorem prod_stepNum_eq {F : Type*} [CommRing F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (a b c : F[X]) (β γ : F) :
    (∏ i : Fin n, stepNum k ω a b c β γ i) =
      ∏ p : Fin 3 × Fin n,
        let w : PlonkWitness F n :=
          ⟨fun i => a.eval (subgroupNodes n ω i), fun i => b.eval (subgroupNodes n ω i),
            fun i => c.eval (subgroupNodes n ω i)⟩
        (wireVal w p + β * tag k ω p + γ) := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_three]
  simp only [stepNum, Fin.isValue, wireVal_zero, wireVal_one, wireVal_two]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

private theorem prod_stepDen_eq {F : Type*} [CommRing F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n))
    (a b c : F[X]) (β γ : F) :
    (∏ i : Fin n, stepDen k ω σ a b c β γ i) =
      ∏ p : Fin 3 × Fin n,
        let w : PlonkWitness F n :=
          ⟨fun i => a.eval (subgroupNodes n ω i), fun i => b.eval (subgroupNodes n ω i),
            fun i => c.eval (subgroupNodes n ω i)⟩
        (wireVal w p + β * tag k ω (σ p) + γ) := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_three]
  simp only [stepDen, Fin.isValue, wireVal_zero, wireVal_one, wireVal_two]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

private theorem eval_permPoly_eq_of_prod_step_eq {F : Type*} [CommRing F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n))
    (a b c : F[X]) (β γ : F)
    (hprod : (∏ i : Fin n, stepNum k ω a b c β γ i) =
      ∏ i : Fin n, stepDen k ω σ a b c β γ i) :
    let w : PlonkWitness F n :=
      ⟨fun i => a.eval (subgroupNodes n ω i), fun i => b.eval (subgroupNodes n ω i),
        fun i => c.eval (subgroupNodes n ω i)⟩
    MvPolynomial.eval ![β, γ] (permPolyL (tag k ω) (wireVal w)) =
      MvPolynomial.eval ![β, γ] (permPolyR (tag k ω) σ (wireVal w)) := by
  intro w
  rw [prod_stepNum_eq, prod_stepDen_eq] at hprod
  simp only [permPolyL, permPolyR, permArgPolyL, permArgPolyR, map_prod, map_add, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  convert hprod using 2 with q _ <;> ring

/-- The honest grand-product polynomial `Z(X)` interpolating `cyclicGrandProdVec` over `H`. -/
noncomputable def plonkGrandProd {F : Type*} [Field F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n))
    (w : PlonkWitness F n) (β γ : F) : F[X] :=
  let a := subgroupInterp n ω w.a
  let b := subgroupInterp n ω w.b
  let c := subgroupInterp n ω w.c
  subgroupInterp n ω (cyclicGrandProdVec (stepNum k ω a b c β γ) (stepDen k ω σ a b c β γ))

theorem natDegree_plonkGrandProd_le {F : Type*} [Field F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n))
    (w : PlonkWitness F n) (β γ : F) :
    (plonkGrandProd k ω σ w β γ).natDegree ≤ n - 1 :=
  natDegree_subgroupInterp_le ω _

end PermutationArgument

section PIOP

private noncomputable def permIdPoly {F : Type*} [CommRing F] (k : Fin 3 → F) (r : Fin 3) : F[X] :=
  C (k r) * X

private theorem eval_permIdPoly {F : Type*} [CommRing F] (k : Fin 3 → F) (r : Fin 3) (ζ : F) :
    (permIdPoly k r).eval ζ = k r * ζ := by
  simp [permIdPoly]

private theorem natDegree_permIdPoly_le {F : Type*} [CommRing F] (k : Fin 3 → F) (r : Fin 3) :
    (permIdPoly k r).natDegree ≤ 1 := by
  unfold permIdPoly
  nat_degree

/-- Permutation tag interpolation polynomial `S_σ r` for column `r : Fin 3`. -/
noncomputable def permSigPoly {F : Type*} [Field F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n)) (r : Fin 3) : F[X] :=
  subgroupInterp n ω fun i => tag k ω (σ (r, i))

@[simp]
theorem eval_permSigPoly_subgroupNodes {F : Type*} [Field F] {n : ℕ}
    (k : Fin 3 → F) {ω : F} (hω : IsPrimitiveRoot ω n)
    (σ : Equiv.Perm (Fin 3 × Fin n)) (r : Fin 3) (i : Fin n) :
    (permSigPoly k ω σ r).eval (subgroupNodes n ω i) = tag k ω (σ (r, i)) :=
  eval_subgroupInterp hω _ i

theorem natDegree_permSigPoly_le {F : Type*} [Field F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n)) (r : Fin 3) :
    (permSigPoly k ω σ r).natDegree ≤ n - 1 :=
  natDegree_subgroupInterp_le ω _

private noncomputable def permNumPoly {F : Type*} [CommRing F] (k : Fin 3 → F)
    (a b c : F[X]) (β γ : F) : F[X] :=
  (a + C β * permIdPoly k 0 + C γ) *
    (b + C β * permIdPoly k 1 + C γ) *
    (c + C β * permIdPoly k 2 + C γ)

private noncomputable def permDenPoly {F : Type*} [Field F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n))
    (a b c : F[X]) (β γ : F) : F[X] :=
  (a + C β * permSigPoly k ω σ 0 + C γ) *
    (b + C β * permSigPoly k ω σ 1 + C γ) *
    (c + C β * permSigPoly k ω σ 2 + C γ)

private theorem eval_permNumPoly_subgroupNodes {F : Type*} [CommRing F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (a b c : F[X]) (β γ : F) (i : Fin n) :
    (permNumPoly k a b c β γ).eval (subgroupNodes n ω i) = stepNum k ω a b c β γ i := by
  simp [permNumPoly, permIdPoly, stepNum, subgroupNodes, tag]

private theorem eval_permDenPoly_subgroupNodes {F : Type*} [Field F] {n : ℕ}
    (k : Fin 3 → F) {ω : F} (hω : IsPrimitiveRoot ω n) (σ : Equiv.Perm (Fin 3 × Fin n))
    (a b c : F[X]) (β γ : F) (i : Fin n) :
    (permDenPoly k ω σ a b c β γ).eval (subgroupNodes n ω i) = stepDen k ω σ a b c β γ i := by
  simp [permDenPoly, stepDen, eval_permSigPoly_subgroupNodes k hω]

/-- Gate constraint polynomial `qL * a + qR * b + qM * a * b + qO * c + qC`. -/
noncomputable def plonkGatePoly {F : Type*} [Field F] {n : ℕ}
    (C : PlonkCircuit F n) (ω : F) (a b c : F[X]) : F[X] :=
  subgroupInterp n ω C.qL * a + subgroupInterp n ω C.qR * b +
    subgroupInterp n ω C.qM * a * b + subgroupInterp n ω C.qO * c + subgroupInterp n ω C.qC

private theorem eval_plonkGatePoly_subgroupNodes {F : Type*} [Field F] {n : ℕ}
    (C : PlonkCircuit F n) {ω : F} (hω : IsPrimitiveRoot ω n)
    (a b c : F[X]) (i : Fin n) :
    (plonkGatePoly C ω a b c).eval (subgroupNodes n ω i) =
      C.qL i * a.eval (subgroupNodes n ω i) + C.qR i * b.eval (subgroupNodes n ω i) +
        C.qM i * a.eval (subgroupNodes n ω i) * b.eval (subgroupNodes n ω i) +
        C.qO i * c.eval (subgroupNodes n ω i) + C.qC i := by
  simp [plonkGatePoly, eval_subgroupInterp hω]

/-- Permutation recurrence polynomial `Z(X) * permNumPoly - Z(ω * X) * permDenPoly`. -/
noncomputable def plonkPermStepPoly {F : Type*} [Field F] {n : ℕ}
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n))
    (a b c Z : F[X]) (β γ : F) : F[X] :=
  Z * permNumPoly k a b c β γ -
    Z.comp (C ω * X) * permDenPoly k ω σ a b c β γ

private theorem eval_plonkPermStepPoly_subgroupNodes {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (k : Fin 3 → F) {ω : F} (hω : IsPrimitiveRoot ω n)
    (σ : Equiv.Perm (Fin 3 × Fin n)) (a b c Z : F[X]) (β γ : F) (i : Fin n) :
    (plonkPermStepPoly k ω σ a b c Z β γ).eval (subgroupNodes n ω i) =
      Z.eval (subgroupNodes n ω i) * stepNum k ω a b c β γ i -
        Z.eval (subgroupNodes n ω (i + 1)) * stepDen k ω σ a b c β γ i := by
  simp only [plonkPermStepPoly, eval_sub, eval_mul, eval_comp, eval_C, eval_X,
    eval_permNumPoly_subgroupNodes, eval_permDenPoly_subgroupNodes k hω, subgroupNodes_mul_ω hω]

/-- Combined PLONK subgroup check polynomial:
`plonkGatePoly + α * plonkPermStepPoly + α ^ 2 * L₀ * (Z - 1)`. -/
noncomputable def plonkAggPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F) (a b c Z : F[X])
    (β γ α : F) : F[X] :=
  plonkGatePoly C ω a b c +
    Polynomial.C α * plonkPermStepPoly k ω C.σ a b c Z β γ +
    Polynomial.C (α ^ 2) * (lagrangeZero (n := n) ω * (Z - 1))

/-- Pointwise evaluation formula for `plonkAggPoly` in terms of the 14 scalar evaluations at
`ζ` and `ω * ζ`. -/
theorem eval_plonkAggPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F) (a b c Z : F[X])
    (β γ α ζ : F) :
    (plonkAggPoly C k ω a b c Z β γ α).eval ζ =
      ((subgroupInterp n ω C.qL).eval ζ * a.eval ζ +
          (subgroupInterp n ω C.qR).eval ζ * b.eval ζ +
          (subgroupInterp n ω C.qM).eval ζ * a.eval ζ * b.eval ζ +
          (subgroupInterp n ω C.qO).eval ζ * c.eval ζ + (subgroupInterp n ω C.qC).eval ζ) +
        α * (Z.eval ζ *
            ((a.eval ζ + β * (k 0 * ζ) + γ) * (b.eval ζ + β * (k 1 * ζ) + γ) *
              (c.eval ζ + β * (k 2 * ζ) + γ)) -
          Z.eval (ω * ζ) *
            ((a.eval ζ + β * (permSigPoly k ω C.σ 0).eval ζ + γ) *
              (b.eval ζ + β * (permSigPoly k ω C.σ 1).eval ζ + γ) *
              (c.eval ζ + β * (permSigPoly k ω C.σ 2).eval ζ + γ))) +
        α ^ 2 * ((lagrangeZero (n := n) ω).eval ζ * (Z.eval ζ - 1)) := by
  simp only [plonkAggPoly, plonkGatePoly, plonkPermStepPoly, permNumPoly, permDenPoly,
    eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_comp, eval_one, eval_permIdPoly]

/-- Quotient polynomial `t(X) = plonkAggPoly /ₘ (X ^ n - 1)`. -/
noncomputable def plonkQuotPoly {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F) (a b c Z : F[X])
    (β γ α : F) : F[X] :=
  plonkAggPoly C k ω a b c Z β γ α /ₘ (X ^ n - 1)

private theorem natDegree_plonkGatePoly_le {F : Type*} [Field F] {n : ℕ}
    (C : PlonkCircuit F n) (ω : F) {a b c : F[X]}
    (ha : a.natDegree ≤ n - 1) (hb : b.natDegree ≤ n - 1) (hc : c.natDegree ≤ n - 1) :
    (plonkGatePoly C ω a b c).natDegree ≤ 3 * (n - 1) := by
  have hL := natDegree_subgroupInterp_le ω C.qL
  have hR := natDegree_subgroupInterp_le ω C.qR
  have hM := natDegree_subgroupInterp_le ω C.qM
  have hO := natDegree_subgroupInterp_le ω C.qO
  have hC := natDegree_subgroupInterp_le ω C.qC
  unfold plonkGatePoly
  nat_degree

private theorem natDegree_plonkPermStepPoly_le {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (k : Fin 3 → F) (ω : F) (σ : Equiv.Perm (Fin 3 × Fin n)) {a b c Z : F[X]}
    (ha : a.natDegree ≤ n - 1) (hb : b.natDegree ≤ n - 1) (hc : c.natDegree ≤ n - 1)
    (hZ : Z.natDegree ≤ n - 1) (β γ : F) :
    (plonkPermStepPoly k ω σ a b c Z β γ).natDegree ≤ 4 * n - 1 := by
  have hn : 0 < n := NeZero.pos n
  have hid0 := natDegree_permIdPoly_le k 0
  have hid1 := natDegree_permIdPoly_le k 1
  have hid2 := natDegree_permIdPoly_le k 2
  have hsig0 := natDegree_permSigPoly_le k ω σ 0
  have hsig1 := natDegree_permSigPoly_le k ω σ 1
  have hsig2 := natDegree_permSigPoly_le k ω σ 2
  have hZshift : (Z.comp (C ω * X)).natDegree ≤ n - 1 := by
    refine natDegree_comp_le.trans ?_
    have hlin : (C ω * X).natDegree ≤ 1 := by nat_degree
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hZ)
  unfold plonkPermStepPoly permNumPoly permDenPoly
  nat_degree

private theorem natDegree_plonkAggPoly_le {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F)
    {a b c Z : F[X]} (ha : a.natDegree ≤ n - 1) (hb : b.natDegree ≤ n - 1)
    (hc : c.natDegree ≤ n - 1) (hZ : Z.natDegree ≤ n - 1) (β γ α : F) :
    (plonkAggPoly C k ω a b c Z β γ α).natDegree ≤ 4 * n - 1 := by
  have hn : 0 < n := NeZero.pos n
  have hg := natDegree_plonkGatePoly_le C ω ha hb hc
  have hp := natDegree_plonkPermStepPoly_le k ω C.σ ha hb hc hZ β γ
  have hL0 := natDegree_lagrangeZero_le (n := n) ω
  unfold plonkAggPoly
  nat_degree

private theorem natDegree_plonkAggPoly_le_of_le {F : Type*} [Field F] {n D : ℕ} [NeZero n]
    (hD : n ≤ D) (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F)
    {a b c Z : F[X]} (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D)
    (hc : c.natDegree ≤ D) (hZ : Z.natDegree ≤ D) (β γ α : F) :
    (plonkAggPoly C k ω a b c Z β γ α).natDegree ≤ 4 * D := by
  have hn : 0 < n := NeZero.pos n
  have hsub (f : Fin n → F) : (subgroupInterp n ω f).natDegree ≤ D :=
    (natDegree_subgroupInterp_le ω f).trans (by omega)
  have hsig (r : Fin 3) : (permSigPoly k ω C.σ r).natDegree ≤ D :=
    (natDegree_permSigPoly_le k ω C.σ r).trans (by omega)
  have hid (r : Fin 3) : (permIdPoly k r).natDegree ≤ D :=
    (natDegree_permIdPoly_le k r).trans (by omega)
  have hL0 : (lagrangeZero (n := n) ω).natDegree ≤ D :=
    (natDegree_lagrangeZero_le (n := n) ω).trans (by omega)
  have hZshift : (Z.comp (Polynomial.C ω * X)).natDegree ≤ D := by
    refine natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C ω * X).natDegree ≤ 1 := by nat_degree
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa only [mul_one] using hZ)
  nat_degree [plonkAggPoly, plonkGatePoly, plonkPermStepPoly, permNumPoly, permDenPoly]

private theorem natDegree_plonkQuotPoly_le {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F)
    {a b c Z : F[X]} (ha : a.natDegree ≤ n - 1) (hb : b.natDegree ≤ n - 1)
    (hc : c.natDegree ≤ n - 1) (hZ : Z.natDegree ≤ n - 1) (β γ α : F) :
    (plonkQuotPoly C k ω a b c Z β γ α).natDegree ≤ 3 * n - 1 := by
  unfold plonkQuotPoly
  have hm : (X ^ n - (1 : F[X])).Monic := by
    rw [← C_1]
    exact monic_X_pow_sub_C 1 (NeZero.ne n)
  rw [natDegree_divByMonic _ hm]
  have hdeg_xn : (X ^ n - (1 : F[X])).natDegree = n := by
    simpa using natDegree_X_pow_sub_C (n := n) (1 : F)
  have hagg := natDegree_plonkAggPoly_le C k ω ha hb hc hZ β γ α
  rw [hdeg_xn]
  omega

/-- **PLONK Univariate PIOP Completeness**: if `PlonkGateSat C w`, `PlonkCopySat C w`, and all
denominator factors `wireVal w p + β * tag k ω (C.σ p) + γ` are nonzero, then for the interpolated
witness polynomials `(a, b, c)` and grand product `Z = plonkGrandProd`:
1. `X ^ n - 1` divides `plonkAggPoly`;
2. `plonkQuotPoly * (X ^ n - 1) = plonkAggPoly`;
3. `plonkQuotPoly` has degree at most `3 * n - 1`. -/
theorem plonkPIOP_complete {F : Type*} [Field F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) {ω : F} (hω : IsPrimitiveRoot ω n)
    (w : PlonkWitness F n) (hgate : PlonkGateSat C w) (hcopy : PlonkCopySat C w)
    (β γ α : F) (hden : ∀ p : Fin 3 × Fin n, wireVal w p + β * tag k ω (C.σ p) + γ ≠ 0) :
    let a := subgroupInterp n ω w.a
    let b := subgroupInterp n ω w.b
    let c := subgroupInterp n ω w.c
    let Z := plonkGrandProd k ω C.σ w β γ
    (X ^ n - 1) ∣ plonkAggPoly C k ω a b c Z β γ α ∧
      plonkQuotPoly C k ω a b c Z β γ α * (X ^ n - 1) =
        plonkAggPoly C k ω a b c Z β γ α ∧
      (plonkQuotPoly C k ω a b c Z β γ α).natDegree ≤ 3 * n - 1 := by
  intro a b c Z
  have ha_ev : ∀ i, a.eval (subgroupNodes n ω i) = w.a i := eval_subgroupInterp hω w.a
  have hb_ev : ∀ i, b.eval (subgroupNodes n ω i) = w.b i := eval_subgroupInterp hω w.b
  have hc_ev : ∀ i, c.eval (subgroupNodes n ω i) = w.c i := eval_subgroupInterp hω w.c
  have hden_row : ∀ i : Fin n, stepDen k ω C.σ a b c β γ i ≠ 0 := fun i => by
    simp only [stepDen, ha_ev, hb_ev, hc_ev]
    exact mul_ne_zero (mul_ne_zero (by simpa using hden (0, i)) (by simpa using hden (1, i)))
      (by simpa using hden (2, i))
  have hprod_eq :
      (∏ i : Fin n, stepNum k ω a b c β γ i) = ∏ i : Fin n, stepDen k ω C.σ a b c β γ i := by
    rw [prod_stepNum_eq, prod_stepDen_eq]
    have hw_eq : (⟨fun i => a.eval (subgroupNodes n ω i), fun i => b.eval (subgroupNodes n ω i),
        fun i => c.eval (subgroupNodes n ω i)⟩ : PlonkWitness F n) = w := by
      cases w; simp [ha_ev, hb_ev, hc_ev]
    simp only [hw_eq]
    refine (Fintype.prod_equiv C.σ _ _ fun _ => rfl).symm.trans ?_
    exact Finset.prod_congr rfl fun p _ => by rw [hcopy p]
  have hZ_ev : ∀ i : Fin n, Z.eval (subgroupNodes n ω i) =
      cyclicGrandProdVec (stepNum k ω a b c β γ) (stepDen k ω C.σ a b c β γ) i :=
    fun i => eval_subgroupInterp hω _ i
  have hdvd : (X ^ n - 1) ∣ plonkAggPoly C k ω a b c Z β γ α := by
    rw [X_pow_sub_one_dvd_iff hω]
    intro i
    simp only [plonkAggPoly, eval_add, eval_mul, eval_C, eval_sub, eval_one,
      eval_plonkGatePoly_subgroupNodes C hω, eval_plonkPermStepPoly_subgroupNodes k hω,
      ha_ev, hb_ev, hc_ev]
    have hp0 : Z.eval (subgroupNodes n ω i) * stepNum k ω a b c β γ i -
        Z.eval (subgroupNodes n ω (i + 1)) * stepDen k ω C.σ a b c β γ i = 0 := by
      rw [hZ_ev i, hZ_ev (i + 1)]
      exact sub_eq_zero.mpr (cyclicGrandProdVec_step _ _ hden_row hprod_eq i).symm
    have hb0 : (lagrangeZero (n := n) ω).eval (subgroupNodes n ω i) *
        (Z.eval (subgroupNodes n ω i) - 1) = 0 := by
      by_cases hi0 : i = 0
      · subst hi0; rw [eval_lagrangeZero_zero hω, hZ_ev 0, cyclicGrandProdVec_zero]; ring
      · rw [eval_lagrangeZero_ne ω hi0, zero_mul]
    rw [hgate i, hp0, hb0]; ring
  have hquot_mul : plonkQuotPoly C k ω a b c Z β γ α * (X ^ n - 1) =
      plonkAggPoly C k ω a b c Z β γ α := by
    have hm : (X ^ n - (1 : F[X])).Monic := by
      rw [← C_1]
      exact monic_X_pow_sub_C 1 (NeZero.ne n)
    have hdiv := modByMonic_add_div (plonkAggPoly C k ω a b c Z β γ α) (X ^ n - 1)
    rwa [(modByMonic_eq_zero_iff_dvd hm).mpr hdvd, zero_add, mul_comm] at hdiv
  refine ⟨hdvd, hquot_mul, natDegree_plonkQuotPoly_le C k ω (natDegree_subgroupInterp_le ω _)
    (natDegree_subgroupInterp_le ω _) (natDegree_subgroupInterp_le ω _)
    (natDegree_subgroupInterp_le ω _) β γ α⟩

/-- Univariate PIOP verifier check at challenges `ch = (β, γ, α, ζ)`: checks
`plonkAggPoly.eval ζ = t.eval ζ * (ζ ^ n - 1)`. -/
noncomputable def plonkPIOPVerify {F : Type*} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F)
    (a b c Z t : F[X]) (ch : GrandProdChallenges F) : Bool :=
  decide ((plonkAggPoly C k ω a b c Z ch.β ch.γ ch.α).eval ch.ζ =
    t.eval ch.ζ * (ch.ζ ^ n - 1))

theorem plonkPIOPVerify_eq_true_iff {F : Type*} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F)
    (a b c Z t : F[X]) (ch : GrandProdChallenges F) :
    plonkPIOPVerify C k ω a b c Z t ch = true ↔
      (plonkAggPoly C k ω a b c Z ch.β ch.γ ch.α).eval ch.ζ =
        t.eval ch.ζ * (ch.ζ ^ n - 1) := by
  simp [plonkPIOPVerify]

/-- **Permutation-challenge soundness**: if `¬ PlonkCopySat C w` under injective coset tags
`tag k ω`, then `permPolyL` and `permPolyR` agree at uniform `(β, γ) : F × F` with probability
at most `(3 * n) / |F|`. -/
theorem toOuterMeasure_permPoly_collision_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F)
    (hinj : Function.Injective (tag (n := n) k ω)) (w : PlonkWitness F n)
    (hncopy : ¬ PlonkCopySat C w) :
    (PMF.uniformOfFintype (F × F)).toOuterMeasure
        {bg : F × F |
          MvPolynomial.eval ![bg.1, bg.2] (permPolyL (tag k ω) (wireVal w)) =
            MvPolynomial.eval ![bg.1, bg.2] (permPolyR (tag k ω) C.σ (wireVal w))} ≤
      ((3 * n : ℕ) : ℝ≥0∞) / Fintype.card F :=
  toOuterMeasure_permArgPoly_collision_le k ω C.σ (wireVal w)
    ((disjointCosetShifts_iff_injective (n := n) k ω).mpr hinj) hncopy

/-- **Aggregation-challenge soundness**: if at least one of the three subgroup constraint
polynomials (`plonkGatePoly`, `plonkPermStepPoly`, `lagrangeZero * (Z - 1)`) is not divisible by
`X ^ n - 1`, then `X ^ n - 1 ∣ plonkAggPoly` holds with probability at most `2 / |F|` over
uniform `α : F`. -/
theorem toOuterMeasure_plonkAgg_dvd_le {F : Type*} [Field F] [Fintype F] {n : ℕ} [NeZero n]
    (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F) (a b c Z : F[X]) (β γ : F)
    (hbad : ¬ ((X ^ n - 1) ∣ plonkGatePoly C ω a b c ∧
      (X ^ n - 1) ∣ plonkPermStepPoly k ω C.σ a b c Z β γ ∧
      (X ^ n - 1) ∣ lagrangeZero (n := n) ω * (Z - 1))) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {α : F | (X ^ n - 1) ∣ plonkAggPoly C k ω a b c Z β γ α} ≤
      (2 : ℝ≥0∞) / Fintype.card F := by
  let ps : Fin 3 → F[X] := ![plonkGatePoly C ω a b c,
    plonkPermStepPoly k ω C.σ a b c Z β γ, lagrangeZero (n := n) ω * (Z - 1)]
  have hex : ∃ i : Fin 3, ¬ ((X ^ n - 1) ∣ ps i) := by
    by_contra hall
    push Not at hall
    exact hbad ⟨hall 0, hall 1, hall 2⟩
  have hsum : ∀ α : F,
      plonkAggPoly C k ω a b c Z β γ α = ∑ i : Fin 3, Polynomial.C (α ^ i.val) * ps i := fun α => by
    simp [plonkAggPoly, ps, Fin.sum_univ_three]
  simpa only [hsum, Nat.cast_ofNat] using
    PMF.toOuterMeasure_uniformOfFintype_dvd_sum_pow_le (g := X ^ n - 1) ps hex

/-- **Evaluation-challenge soundness**: if `¬ ((X ^ n - 1) ∣ plonkAggPoly)` with witness and
grand-product degrees `≤ D` (`n ≤ D`) and quotient degree satisfying `t.natDegree + n ≤ 4 * D`,
then `plonkPIOPVerify` passes at uniform `ζ : F` with probability at most `(4 * D) / |F|`
(`(4 * n) / |F|` at `D = n`). -/
theorem toOuterMeasure_plonkQuot_eval_eq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n D : ℕ} [NeZero n] (hD : n ≤ D) (C : PlonkCircuit F n) (k : Fin 3 → F) (ω : F)
    {a b c Z t : F[X]} (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D)
    (hc : c.natDegree ≤ D) (hZ : Z.natDegree ≤ D) (ht : t.natDegree + n ≤ 4 * D)
    (β γ α : F) (hndvd : ¬ ((X ^ n - 1) ∣ plonkAggPoly C k ω a b c Z β γ α)) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {ζ : F | plonkPIOPVerify C k ω a b c Z t ⟨β, γ, α, ζ⟩ = true} ≤
      ((4 * D : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hne : plonkAggPoly C k ω a b c Z β γ α ≠ t * (X ^ n - 1) := fun heq =>
    hndvd ⟨t, by rw [heq, mul_comm]⟩
  have hagg : (plonkAggPoly C k ω a b c Z β γ α).natDegree ≤ 4 * D :=
    natDegree_plonkAggPoly_le_of_le hD C k ω ha hb hc hZ β γ α
  have htmul : (t * (X ^ n - 1)).natDegree ≤ 4 * D := by
    have hxn : (X ^ n - (1 : F[X])).natDegree ≤ n := by
      have h : (X ^ n - (1 : F[X])).natDegree = n := by
        simpa only [C_1] using natDegree_X_pow_sub_C (n := n) (1 : F)
      omega
    nat_degree
  refine PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq hne hagg htmul fun ζ hζ => ?_
  simpa [plonkPIOPVerify] using hζ

/-- **PLONK Univariate PIOP Soundness**: for any degree bound `D` with `n ≤ D`, any fixed witness
polynomials `a, b, c` of degree `≤ D` whose evaluations on `H` fail `PlonkSat C w`, and any
adaptive prover strategies `Z_strat β γ` (`natDegree ≤ D`) and `t_strat β γ α`
(`natDegree + n ≤ 4 * D`), `plonkPIOPVerify` accepts over uniform `ch : GrandProdChallenges F`
with probability at most `(3 * n + 4 * D + 2) / |F|` (`(7 * n + 2) / |F|` at `D = n`). -/
theorem plonkPIOP_sound_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n D : ℕ} [NeZero n]
    (hD : n ≤ D) (C : PlonkCircuit F n) (k : Fin 3 → F) {ω : F} (hω : IsPrimitiveRoot ω n)
    (hinj : Function.Injective (tag (n := n) k ω)) (a b c : F[X])
    (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) (hc : c.natDegree ≤ D)
    (Z_strat : F → F → F[X]) (hZ : ∀ β γ, (Z_strat β γ).natDegree ≤ D)
    (t_strat : F → F → F → F[X]) (ht : ∀ β γ α, (t_strat β γ α).natDegree + n ≤ 4 * D)
    (hunsat : ¬ PlonkSat C
      ⟨fun i => a.eval (subgroupNodes n ω i), fun i => b.eval (subgroupNodes n ω i),
        fun i => c.eval (subgroupNodes n ω i)⟩) :
    (PMF.uniformOfFintype (GrandProdChallenges F)).toOuterMeasure
        {ch : GrandProdChallenges F |
          plonkPIOPVerify C k ω a b c (Z_strat ch.β ch.γ) (t_strat ch.β ch.γ ch.α) ch = true} ≤
      ((3 * n + 4 * D + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  let w : PlonkWitness F n :=
    ⟨fun i => a.eval (subgroupNodes n ω i), fun i => b.eval (subgroupNodes n ω i),
      fun i => c.eval (subgroupNodes n ω i)⟩
  let BadBG : F × F → Prop := fun bg =>
    ¬ PlonkCopySat C w ∧
      MvPolynomial.eval ![bg.1, bg.2] (permPolyL (tag k ω) (wireVal w)) =
        MvPolynomial.eval ![bg.1, bg.2] (permPolyR (tag k ω) C.σ (wireVal w))
  have hBadBG : (PMF.uniformOfFintype (F × F)).toOuterMeasure {bg | BadBG bg} ≤
      ((3 * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
    by_cases hcopy : PlonkCopySat C w
    · have hemp : {bg : F × F | BadBG bg} = ∅ := by
        ext bg
        simp [BadBG, hcopy]
      rw [hemp]
      simp
    · exact (MeasureTheory.measure_mono
        (show {bg : F × F | BadBG bg} ⊆ _ from fun _ h => h.2)).trans
        (toOuterMeasure_permPoly_collision_le C k ω hinj w hcopy)
  refine (PMF.toOuterMeasure_uniformOfFintype_cond_le (GrandProdChallenges.equivProd F)
    (fun bg => ¬ BadBG bg) _ (p_top := ((3 * n : ℕ) : ℝ≥0∞) / Fintype.card F)
    (p_bot := ((4 * D + 2 : ℕ) : ℝ≥0∞) / Fintype.card F)
    (by simpa only [not_not] using hBadBG) ?_).trans ?_
  · intro ⟨β, γ⟩ hgoodBG
    let Z := Z_strat β γ
    have hnot_all : ¬ ((X ^ n - 1) ∣ plonkGatePoly C ω a b c ∧
        (X ^ n - 1) ∣ plonkPermStepPoly k ω C.σ a b c Z β γ ∧
        (X ^ n - 1) ∣ lagrangeZero (n := n) ω * (Z - 1)) := by
      rintro ⟨hg, hp, hbdy⟩
      rw [X_pow_sub_one_dvd_iff hω] at hg hp hbdy
      refine hunsat ⟨fun i => by simpa [w, eval_plonkGatePoly_subgroupNodes C hω] using hg i, ?_⟩
      by_contra hncopy
      have hstep_z : ∀ i : Fin n, Z.eval (subgroupNodes n ω (i + 1)) * stepDen k ω C.σ a b c β γ i =
          Z.eval (subgroupNodes n ω i) * stepNum k ω a b c β γ i := fun i => by
        have hi := hp i
        simp only [eval_plonkPermStepPoly_subgroupNodes k hω] at hi
        exact (sub_eq_zero.mp hi).symm
      have hz0 : Z.eval (subgroupNodes n ω (0 : Fin n)) = 1 := by
        simpa [eval_lagrangeZero_zero (n := n) hω, sub_eq_zero] using hbdy 0
      exact hgoodBG ⟨hncopy, eval_permPoly_eq_of_prod_step_eq k ω C.σ a b c β γ
        (prod_eq_of_cyclicGrandProd_step (fun i => Z.eval (subgroupNodes n ω i))
          (stepNum k ω a b c β γ) (stepDen k ω C.σ a b c β γ) hz0 hstep_z)⟩
    refine (PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl (F × F))
      (fun α => ¬ ((X ^ n - 1) ∣ plonkAggPoly C k ω a b c Z β γ α)) _
      (p_top := (2 : ℝ≥0∞) / Fintype.card F) (p_bot := ((4 * D : ℕ) : ℝ≥0∞) / Fintype.card F)
      (by simpa only [not_not] using toOuterMeasure_plonkAgg_dvd_le C k ω a b c Z β γ hnot_all)
      fun α hndvd => toOuterMeasure_plonkQuot_eval_eq_le hD C k ω ha hb hc (hZ β γ)
        (ht β γ α) β γ α hndvd).trans ?_
    rw [← ENNReal.add_div, ← Nat.cast_ofNat (n := 2), ← Nat.cast_add, add_comm 2]
  · rw [← ENNReal.add_div, ← Nat.cast_add, show 3 * n + (4 * D + 2) = 3 * n + 4 * D + 2 by omega]

end PIOP

end Cslib.Crypto.Protocols.Plonk
