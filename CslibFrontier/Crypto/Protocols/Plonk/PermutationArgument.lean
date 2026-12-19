/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import Mathlib.Algebra.MvPolynomial.Basic
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.PolynomialIOP.Subgroup
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.LinearCombination

/-!
# General `m`-Column PLONK Grand-Product Permutation Argument

Standalone algebraic and information-theoretic formalization of the general `m`-column PLONK
grand-product permutation argument (motivated by [GabizonWilliamsonCiobotaru2019]) over an arbitrary
multiplicative subgroup `H = {1, ω, …, ω ^ (n - 1)}` with `m` pairwise-disjoint coset shifts
`k : Fin m → F`, providing the shared `m`-column core instantiated at `m = 3` by
`CslibFrontier.Crypto.Protocols.Plonk.PIOP`:

1. **Coset shifts, tags, and bivariate permutation polynomials (`cosetTag`, `DisjointCosetShifts`,
   `PermArgCopySat`, `permArgPolyL`, `permArgPolyR`, `permArg_copySat_iff_prod_eq`)**:
   proves that over any integral domain `F` with pairwise-disjoint coset shifts
   `∀ i j a b, k i * ω ^ a = k j * ω ^ b → i = j ∧ a = b`, copy-constraint satisfaction across all
   `m * n` wire positions is equivalent to equality of the degree-`(m * n)` bivariate polynomials
   `∏ p, (w p + cosetTag k ω p * β + γ)` and `∏ p, (w p + cosetTag k ω (σ p) * β + γ)`.
2. **Grand-product accumulator recurrence, completeness, and `Game.advantage` soundness
   (`permArgStepNum`, `permArgStepDen`, `PermArgStepRecurrence`, `PermArgAccCheck`,
   `permArgGrandProd`, `permArg_complete`, `permArg_complete_advantage_le`,
   `permArg_sound_advantage_le`)**:
   proves exact recurrence satisfaction for the honest accumulator `permArgGrandProd` whenever
   denominators are nonzero, unconditional product conservation via
   `PolynomialIOP.prod_eq_of_cyclicGrandProd_step`, completeness error at most `(m * n) / |F|`
   against `PMF.pure true` (from zero-denominator probability), and adaptive soundness bound
   `(m * n) / |F|` in canonical `Game.advantage` (`ℝ≥0`) against arbitrary adaptive accumulator
   strategies `ZStrat : F → F → (Fin n → F)`.
3. **Checked soundness-failure witnesses**:
   * **Colliding coset shifts (`permArg_forged_collidingShifts_advantage_eq_one`)**: whenever
     `k i₁ = k i₂` for `i₁ ≠ i₂`, swapping `(i₁, 0)` and `(i₂, 0)` on a witness failing
     `PermArgCopySat` makes the constant accumulator `Z ≡ 1` pass `PermArgAccCheck` for every
     `(β, γ) : F × F`, achieving exact `Game.advantage = 1`.
   * **Dropped boundary check `Z 0 = 1` (`permArgStepOnlyGame`,
     `permArg_forged_zeroAcc_advantage_eq_one`)**: when only `PermArgStepRecurrence` is verified,
     the identically zero accumulator `Z ≡ 0` passes for every invalid witness and every `(β, γ)`,
     achieving exact `Game.advantage = 1`.

## Scope

* This module formalizes the standalone `m`-column grand-product permutation argument over
  `(Fin m × Fin n)` at the subgroup evaluation level (independent of gate constraints, KZG
  commitments, Fiat–Shamir compilation, and zero-knowledge blinding).
* `[NeZero n]` excludes the degenerate `n = 0` domain on which `PermArgCopySat` holds vacuously.

## Main definitions

* `Cslib.Crypto.Protocols.Plonk.cosetTag`,
  `Cslib.Crypto.Protocols.Plonk.DisjointCosetShifts`,
  `Cslib.Crypto.Protocols.Plonk.PermArgCopySat`: `m`-column coset tags, disjointness condition,
  and copy-constraint satisfaction.
* `Cslib.Crypto.Protocols.Plonk.permArgPolyL`, `Cslib.Crypto.Protocols.Plonk.permArgPolyR`:
  `m`-column bivariate permutation polynomials in `(β, γ)`.
* `Cslib.Crypto.Protocols.Plonk.permArgStepNum`, `Cslib.Crypto.Protocols.Plonk.permArgStepDen`,
  `Cslib.Crypto.Protocols.Plonk.PermArgStepRecurrence`,
  `Cslib.Crypto.Protocols.Plonk.PermArgAccCheck`,
  `Cslib.Crypto.Protocols.Plonk.cyclicGrandProdVec`,
  `Cslib.Crypto.Protocols.Plonk.permArgGrandProd`: step factors, recurrence, boundary-checked
  verifier predicate, shared cyclic grand-product vector, and honest grand-product accumulator.
* `Cslib.Crypto.Protocols.Plonk.permArgGame`, `Cslib.Crypto.Protocols.Plonk.permArgStepOnlyGame`:
  full and boundary-dropped permutation argument `Game`s.

## Main results

* `Cslib.Crypto.Protocols.Plonk.permArg_copySat_iff_prod_eq`: copy satisfaction iff bivariate
  polynomial product identity across all `m` columns.
* `Cslib.Crypto.Protocols.Plonk.prod_permArgStepNum_eq`,
  `Cslib.Crypto.Protocols.Plonk.prod_permArgStepDen_eq`: row-product factorizations matching
  evaluated `permArgPolyL` / `permArgPolyR`.
* `Cslib.Crypto.Protocols.Plonk.toOuterMeasure_permArgPoly_collision_le`: bivariate
  Schwartz–Zippel `(m * n) / |F|` collision bound for invalid copy assignments.
* `Cslib.Crypto.Protocols.Plonk.cyclicGrandProdVec_zero`,
  `Cslib.Crypto.Protocols.Plonk.cyclicGrandProdVec_step`,
  `Cslib.Crypto.Protocols.Plonk.permArg_complete`,
  `Cslib.Crypto.Protocols.Plonk.permArg_complete_advantage_le`: accumulator completeness and
  `Game.advantage` completeness bound against `PMF.pure true`.
* `Cslib.Crypto.Protocols.Plonk.permArg_sound_advantage_le`: adaptive `(m * n) / |F|` soundness
  bound in canonical `Game.advantage`.
* `Cslib.Crypto.Protocols.Plonk.permArg_forged_collidingShifts_advantage_eq_one`,
  `Cslib.Crypto.Protocols.Plonk.permArg_forged_zeroAcc_advantage_eq_one`: exact `Game.advantage = 1`
  soundness-failure witnesses for colliding coset shifts and dropped `Z 0 = 1` boundary checks.

## References

Background reference motivating the PLONK permutation argument (primary-source PDF was not
inspected locally for section, theorem, or page locators):

* [A. Gabizon, Z. J. Williamson, and O. Ciobotaru, *PLONK: Permutations over Lagrange-bases for
  Oecumenical Noninteractive arguments of Knowledge*][GabizonWilliamsonCiobotaru2019], IACR
  Cryptology ePrint Archive, Paper 2019/953.
-/

public section

namespace Cslib.Crypto.Protocols.Plonk

open Polynomial Finset Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.PolynomialIOP
open scoped BigOperators ENNReal NNReal

section PolynomialIdentity

variable {F : Type*}

/-- General `m`-column coset wire tag `cosetTag k ω (j, i) = k j * ω ^ i.val`. -/
@[expose] def cosetTag [CommRing F] {m n : ℕ} (k : Fin m → F) (ω : F) (p : Fin m × Fin n) : F :=
  k p.1 * ω ^ p.2.val

/-- Pairwise-disjoint coset shifts across `m` columns on the size-`n` subgroup generated by `ω`:
`k i * ω ^ a = k j * ω ^ b` implies `i = j` and `a = b`. -/
@[expose] def DisjointCosetShifts [CommRing F] {m n : ℕ} (k : Fin m → F) (ω : F) : Prop :=
  ∀ (i j : Fin m) (a b : Fin n), k i * ω ^ a.val = k j * ω ^ b.val → i = j ∧ a = b

/-- `DisjointCosetShifts k ω` is equivalent to injectivity of `cosetTag k ω`. -/
theorem disjointCosetShifts_iff_injective [CommRing F] {m n : ℕ} (k : Fin m → F) (ω : F) :
    DisjointCosetShifts (n := n) k ω ↔ Function.Injective (cosetTag (m := m) (n := n) k ω) := by
  constructor
  · intro h ⟨i, a⟩ ⟨j, b⟩ heq
    obtain ⟨rfl, rfl⟩ := h i j a b heq
    rfl
  · intro hinj i j a b heq
    have hp := hinj (show cosetTag k ω (i, a) = cosetTag k ω (j, b) from heq)
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- Copy-constraint satisfaction for an `m`-column wire assignment `w : Fin m × Fin n → F` under
permutation `σ : Equiv.Perm (Fin m × Fin n)`. -/
@[expose] def PermArgCopySat {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (w : Fin m × Fin n → F) : Prop :=
  ∀ p : Fin m × Fin n, w (σ p) = w p

/-- Left-hand `m`-column bivariate permutation polynomial `∏_p (w p + tagFn p * β + γ)` in
`MvPolynomial (Fin 2) F` (with `X 0 = β`, `X 1 = γ`). -/
@[expose] noncomputable def permArgPolyL [CommRing F] {m n : ℕ}
    (tagFn w : Fin m × Fin n → F) : MvPolynomial (Fin 2) F :=
  ∏ p : Fin m × Fin n,
    (MvPolynomial.C (w p) + MvPolynomial.C (tagFn p) * MvPolynomial.X 0 + MvPolynomial.X 1)

/-- Right-hand `m`-column bivariate permutation polynomial `∏_p (w p + tagFn (σ p) * β + γ)` in
`MvPolynomial (Fin 2) F` (with `X 0 = β`, `X 1 = γ`). -/
@[expose] noncomputable def permArgPolyR [CommRing F] {m n : ℕ}
    (tagFn : Fin m × Fin n → F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F) :
    MvPolynomial (Fin 2) F :=
  ∏ p : Fin m × Fin n,
    (MvPolynomial.C (w p) + MvPolynomial.C (tagFn (σ p)) * MvPolynomial.X 0 + MvPolynomial.X 1)

private theorem totalDegree_permArgPolyL_sub_permArgPolyR_le [CommRing F] {m n : ℕ}
    (tagFn : Fin m × Fin n → F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F) :
    (permArgPolyL tagFn w - permArgPolyR tagFn σ w).totalDegree ≤ m * n := by
  unfold permArgPolyL permArgPolyR
  total_degree
  all_goals simp [Fintype.card_prod]

private theorem permArgPolyL_eq_permArgPolyR_of_copySat [CommRing F] {m n : ℕ}
    (tagFn : Fin m × Fin n → F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (hcopy : PermArgCopySat σ w) :
    permArgPolyL tagFn w = permArgPolyR tagFn σ w := by
  unfold permArgPolyL permArgPolyR
  refine (Fintype.prod_equiv σ _ _ fun _ => rfl).symm.trans ?_
  exact Finset.prod_congr rfl fun p _ => by rw [hcopy p]

/-- **General `m`-column PLONK permutation polynomial identity** (motivated by
[GabizonWilliamsonCiobotaru2019]): over any integral domain `F` with pairwise-disjoint coset shifts
`DisjointCosetShifts k ω`, copy-constraint satisfaction `PermArgCopySat σ w` holds if and only if
`permArgPolyL (cosetTag k ω) w = permArgPolyR (cosetTag k ω) σ w`. -/
theorem permArg_copySat_iff_prod_eq [CommRing F] [IsDomain F] {m n : ℕ}
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (hdisj : DisjointCosetShifts (n := n) k ω) :
    PermArgCopySat σ w ↔ permArgPolyL (cosetTag k ω) w = permArgPolyR (cosetTag k ω) σ w := by
  have hinj := (disjointCosetShifts_iff_injective (n := n) k ω).mp hdisj
  constructor
  · exact permArgPolyL_eq_permArgPolyR_of_copySat (cosetTag k ω) σ w
  · intro hpoly p₀
    let q₀ := σ p₀
    let φ : MvPolynomial (Fin 2) F →+* F[X] :=
      MvPolynomial.eval₂Hom Polynomial.C
        ![X, -(Polynomial.C (w q₀) + Polynomial.C (cosetTag k ω q₀) * X)]
    have hL : φ (permArgPolyL (cosetTag k ω) w) = 0 := by
      simp only [permArgPolyL, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [φ])
    have hR : φ (permArgPolyR (cosetTag k ω) σ w) = 0 := hpoly ▸ hL
    simp only [permArgPolyR, map_prod] at hR
    obtain ⟨p, _, hp⟩ := Finset.prod_eq_zero_iff.mp hR
    have hp' :
        Polynomial.C (w p - w q₀) +
          Polynomial.C (cosetTag k ω (σ p) - cosetTag k ω q₀) * X = 0 := by
      have hp0 :
          Polynomial.C (w p) + Polynomial.C (cosetTag k ω (σ p)) * X +
            -(Polynomial.C (w q₀) + Polynomial.C (cosetTag k ω q₀) * X) = 0 := by
        simpa [φ] using hp
      simpa only [map_sub] using (by linear_combination hp0 :
        (Polynomial.C (w p) - Polynomial.C (w q₀)) +
          (Polynomial.C (cosetTag k ω (σ p)) - Polynomial.C (cosetTag k ω q₀)) * X = 0)
    have htag : cosetTag k ω (σ p) = cosetTag k ω q₀ := by
      simpa [coeff_C, sub_eq_zero] using congrArg (fun f : F[X] => f.coeff 1) hp'
    have hval : w p = w q₀ := by
      simpa [coeff_C, sub_eq_zero] using congrArg (fun f : F[X] => f.coeff 0) hp'
    rw [σ.injective (hinj htag)] at hval
    exact hval.symm

end PolynomialIdentity

section AccumulatorAndSoundness

variable {F : Type*}

/-- Per-row numerator factor `∏_j (w(j, i) + β * k_j * ω^i + γ)` of the `m`-column grand product.
-/
@[expose] def permArgStepNum [CommRing F] {m n : ℕ}
    (k : Fin m → F) (ω : F) (w : Fin m × Fin n → F) (β γ : F) (i : Fin n) : F :=
  ∏ j : Fin m, (w (j, i) + β * cosetTag k ω (j, i) + γ)

/-- Per-row denominator factor `∏_j (w(j, i) + β * tag(σ(j, i)) + γ)` of the `m`-column grand
product. -/
@[expose] def permArgStepDen [CommRing F] {m n : ℕ}
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (β γ : F) (i : Fin n) : F :=
  ∏ j : Fin m, (w (j, i) + β * cosetTag k ω (σ (j, i)) + γ)

/-- Product of row numerators `permArgStepNum` across `Fin n` equals `permArgPolyL` evaluated
at `(β, γ)`. -/
theorem prod_permArgStepNum_eq [CommRing F] {m n : ℕ}
    (k : Fin m → F) (ω : F) (w : Fin m × Fin n → F) (β γ : F) :
    (∏ i : Fin n, permArgStepNum k ω w β γ i) =
      MvPolynomial.eval ![β, γ] (permArgPolyL (cosetTag k ω) w) := by
  unfold permArgStepNum permArgPolyL
  rw [map_prod, Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Product of row denominators `permArgStepDen` across `Fin n` equals `permArgPolyR` evaluated
at `(β, γ)`. -/
theorem prod_permArgStepDen_eq [CommRing F] {m n : ℕ}
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (β γ : F) :
    (∏ i : Fin n, permArgStepDen k ω σ w β γ i) =
      MvPolynomial.eval ![β, γ] (permArgPolyR (cosetTag k ω) σ w) := by
  unfold permArgStepDen permArgPolyR
  rw [map_prod, Fintype.prod_prod_type, Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Cyclic grand-product step recurrence across `Fin n`:
`Z (i + 1) * permArgStepDen ... i = Z i * permArgStepNum ... i` for every `i : Fin n`. -/
@[expose] def PermArgStepRecurrence [CommRing F] {m n : ℕ} [NeZero n]
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (β γ : F) (Z : Fin n → F) : Prop :=
  ∀ i : Fin n, Z (i + 1) * permArgStepDen k ω σ w β γ i = Z i * permArgStepNum k ω w β γ i

instance [CommRing F] [DecidableEq F] {m n : ℕ} [NeZero n]
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (β γ : F) (Z : Fin n → F) : Decidable (PermArgStepRecurrence k ω σ w β γ Z) :=
  inferInstanceAs (Decidable (∀ i : Fin n,
    Z (i + 1) * permArgStepDen k ω σ w β γ i = Z i * permArgStepNum k ω w β γ i))

/-- Full `m`-column grand-product accumulator check: boundary condition `Z 0 = 1` together with the
cyclic step recurrence `PermArgStepRecurrence`. -/
@[expose] def PermArgAccCheck [CommRing F] {m n : ℕ} [NeZero n]
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (β γ : F) (Z : Fin n → F) : Prop :=
  Z 0 = 1 ∧ PermArgStepRecurrence k ω σ w β γ Z

instance [CommRing F] [DecidableEq F] {m n : ℕ} [NeZero n]
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (β γ : F) (Z : Fin n → F) : Decidable (PermArgAccCheck k ω σ w β γ Z) :=
  inferInstanceAs (Decidable (Z 0 = 1 ∧ PermArgStepRecurrence k ω σ w β γ Z))

/-- Shared cyclic grand-product accumulator vector `Z : Fin n → F` for arbitrary per-step
numerator and denominator vectors `num den : Fin n → F`, with `Z 0 = 1` and
`Z i = ∏_{t < i} num t * (den t)⁻¹`. -/
def cyclicGrandProdVec [Field F] {n : ℕ} (num den : Fin n → F) (i : Fin n) : F :=
  ∏ t ∈ Finset.range i.val, if h : t < n then num ⟨t, h⟩ * (den ⟨t, h⟩)⁻¹ else 1

/-- Initial boundary value `cyclicGrandProdVec num den 0 = 1`. -/
@[simp, scoped grind =]
theorem cyclicGrandProdVec_zero [Field F] {n : ℕ} [NeZero n] (num den : Fin n → F) :
    cyclicGrandProdVec num den 0 = 1 := by
  simp [cyclicGrandProdVec]

/-- Cyclic step recurrence for `cyclicGrandProdVec`: whenever all denominators are nonzero and
`∏ i, num i = ∏ i, den i`, `Z (i + 1) * den i = Z i * num i` for every `i : Fin n`. -/
theorem cyclicGrandProdVec_step [Field F] {n : ℕ} [NeZero n] (num den : Fin n → F)
    (hden : ∀ i : Fin n, den i ≠ 0) (heq : (∏ i : Fin n, num i) = ∏ i : Fin n, den i)
    (i : Fin n) :
    cyclicGrandProdVec num den (i + 1) * den i = cyclicGrandProdVec num den i * num i := by
  have hn : 0 < n := NeZero.pos n
  have hstep : ∏ t ∈ Finset.range (i.val + 1),
      (if h : t < n then num ⟨t, h⟩ * (den ⟨t, h⟩)⁻¹ else 1) =
      cyclicGrandProdVec num den i * (num i * (den i)⁻¹) := by
    simp [Finset.prod_range_succ, i.isLt, cyclicGrandProdVec]
  by_cases hlt : i.val + 1 < n
  · have hsucc : (i + 1 : Fin n).val = i.val + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hlt]
    rw [cyclicGrandProdVec, hsucc, hstep, mul_assoc, mul_assoc, inv_mul_cancel₀ (hden i), mul_one]
  · have hEqN : i.val + 1 = n := by omega
    have hsucc : i + 1 = 0 := Fin.ext (by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hEqN, Nat.mod_self, Fin.val_zero])
    have hfull : (∏ t : Fin n, num t * (den t)⁻¹) =
        cyclicGrandProdVec num den i * (num i * (den i)⁻¹) := by
      rw [← hstep, hEqN, ← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun t _ => by simp [t.isLt]
    have hprod_one : (∏ t : Fin n, num t * (den t)⁻¹) = 1 := by
      rw [Finset.prod_mul_distrib, heq, Finset.prod_inv_distrib]
      exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun t _ => hden t)
    rw [hsucc, cyclicGrandProdVec_zero, one_mul,
      show den i = (cyclicGrandProdVec num den i * (num i * (den i)⁻¹)) * den i by
        rw [← hfull, hprod_one, one_mul],
      mul_assoc, mul_assoc, inv_mul_cancel₀ (hden i), mul_one]

/-- Honest `m`-column grand-product accumulator `Z : Fin n → F` with `Z 0 = 1` and
`Z i = ∏_{t < i} num t / den t`. -/
def permArgGrandProd [Field F] {m n : ℕ}
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (β γ : F) : Fin n → F :=
  cyclicGrandProdVec (permArgStepNum k ω w β γ) (permArgStepDen k ω σ w β γ)

/-- Initial boundary value `permArgGrandProd ... 0 = 1`. -/
@[simp, scoped grind =]
theorem permArgGrandProd_zero [Field F] {m n : ℕ} [NeZero n]
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (β γ : F) :
    permArgGrandProd k ω σ w β γ 0 = 1 :=
  cyclicGrandProdVec_zero _ _

/-- **Completeness of the `m`-column grand-product accumulator**: if `PermArgCopySat σ w` holds and
all `m * n` denominator factors are nonzero at `(β, γ)`, then `permArgGrandProd k ω σ w β γ`
satisfies `PermArgAccCheck k ω σ w β γ`. -/
theorem permArg_complete [Field F] {m n : ℕ} [NeZero n]
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (hcopy : PermArgCopySat σ w) (β γ : F)
    (hden : ∀ p : Fin m × Fin n, w p + β * cosetTag k ω (σ p) + γ ≠ 0) :
    PermArgAccCheck k ω σ w β γ (permArgGrandProd k ω σ w β γ) := by
  have hden_row : ∀ i : Fin n, permArgStepDen k ω σ w β γ i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun j _ => hden (j, i)
  have hprod_eq :
      (∏ i : Fin n, permArgStepNum k ω w β γ i) =
        ∏ i : Fin n, permArgStepDen k ω σ w β γ i := by
    rw [prod_permArgStepNum_eq, prod_permArgStepDen_eq,
      permArgPolyL_eq_permArgPolyR_of_copySat (cosetTag k ω) σ w hcopy]
  exact ⟨permArgGrandProd_zero k ω σ w β γ,
    cyclicGrandProdVec_step _ _ hden_row hprod_eq⟩

/-- **Unconditional product conservation from `PermArgAccCheck`**: any accumulator `Z : Fin n → F`
satisfying `PermArgAccCheck k ω σ w β γ Z` forces equality of the evaluated bivariate permutation
polynomials `permArgPolyL` and `permArgPolyR` at `(β, γ)`, with no nonzero-denominator hypothesis.
-/
theorem permArg_eval_prod_eq_of_accCheck [CommRing F] {m n : ℕ} [NeZero n]
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (β γ : F) {Z : Fin n → F} (hacc : PermArgAccCheck k ω σ w β γ Z) :
    MvPolynomial.eval ![β, γ] (permArgPolyL (cosetTag k ω) w) =
      MvPolynomial.eval ![β, γ] (permArgPolyR (cosetTag k ω) σ w) := by
  rw [← prod_permArgStepNum_eq, ← prod_permArgStepDen_eq]
  exact prod_eq_of_cyclicGrandProd_step Z (permArgStepNum k ω w β γ)
    (permArgStepDen k ω σ w β γ) hacc.1 hacc.2

/-- Full `m`-column PLONK permutation argument `Game`: samples uniform challenges
`(β, γ) ← PMF.uniformOfFintype (F × F)`, runs the adaptive prover strategy `ZStrat β γ : Fin n → F`,
and checks `PermArgAccCheck k ω σ w β γ (ZStrat β γ)`. -/
noncomputable def permArgGame [CommRing F] [Fintype F] [DecidableEq F] {m n : ℕ}
    [NeZero n] (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (ZStrat : F → F → (Fin n → F)) : Game :=
  (PMF.uniformOfFintype (F × F)).map fun bg =>
    decide (PermArgAccCheck k ω σ w bg.1 bg.2 (ZStrat bg.1 bg.2))

private theorem permArg_denBad_measure_le [Field F] [Fintype F] {m n : ℕ}
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F) :
    (PMF.uniformOfFintype (F × F)).toOuterMeasure
        {bg : F × F | ¬ ∀ p : Fin m × Fin n, w p + bg.1 * cosetTag k ω (σ p) + bg.2 ≠ 0} ≤
      ((m * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  let φ : F × (Fin m × Fin n) → F × F := fun ⟨β, p⟩ => (β, -(w p + β * cosetTag k ω (σ p)))
  have hsub : (Finset.univ.filter fun bg : F × F =>
      ¬ ∀ p : Fin m × Fin n, w p + bg.1 * cosetTag k ω (σ p) + bg.2 ≠ 0) ⊆
      Finset.univ.image φ := by
    intro ⟨β, γ⟩ hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hmem
    rcases hmem with ⟨p, hp⟩
    refine Finset.mem_image.mpr ⟨(β, p), Finset.mem_univ _, ?_⟩
    simp only [φ, Prod.mk.injEq, true_and]
    linear_combination -hp
  have hcard : (Finset.univ.filter fun bg : F × F =>
      ¬ ∀ p : Fin m × Fin n, w p + bg.1 * cosetTag k ω (σ p) + bg.2 ≠ 0).card ≤
      Fintype.card F * (m * n) := by
    refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
    simp [Fintype.card_prod, Fintype.card_fin]
  refine PMF.toOuterMeasure_uniformOfFintype_le_div Fintype.card_pos ?_
  rw [Fintype.card_prod]
  calc Fintype.card F *
        (Finset.univ.filter fun bg : F × F =>
          bg ∈ {bg : F × F |
            ¬ ∀ p : Fin m × Fin n, w p + bg.1 * cosetTag k ω (σ p) + bg.2 ≠ 0}).card
      ≤ Fintype.card F * (Fintype.card F * (m * n)) :=
        Nat.mul_le_mul_left _ (by simpa [Set.mem_ofPred_eq] using hcard)
    _ = (m * n) * (Fintype.card F * Fintype.card F) := by ring

/-- **Completeness of `permArgGame`** in canonical `Game.advantage`: when `PermArgCopySat σ w`
holds, the honest accumulator strategy `permArgGrandProd k ω σ w` fails only if uniform `(β, γ)`
hits one of the `m * n` denominator hyperplanes, giving advantage at most `(m * n) / |F|` against
`PMF.pure true`. -/
theorem permArg_complete_advantage_le [Field F] [Fintype F] [DecidableEq F] {m n : ℕ} [NeZero n]
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (hcopy : PermArgCopySat σ w) :
    Game.advantage (permArgGame k ω σ w (permArgGrandProd k ω σ w)) (PMF.pure true) ≤
      ((m * n : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) := by
  classical
  have hcard_ne : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Game.advantage_pure_true, Game.failProbability_le_iff_apply_false_le, permArgGame,
    PMF.map_decide_apply_false, ENNReal.coe_div hcard_ne, ENNReal.coe_natCast, ENNReal.coe_natCast]
  refine (MeasureTheory.measure_mono (t := {bg : F × F |
      ¬ ∀ p : Fin m × Fin n, w p + bg.1 * cosetTag k ω (σ p) + bg.2 ≠ 0})
    fun ⟨β, γ⟩ hbad hden => hbad (permArg_complete k ω σ w hcopy β γ hden)).trans
    (permArg_denBad_measure_le k ω σ w)

/-- **General `m`-column permutation-challenge soundness**: if `DisjointCosetShifts k ω` holds
and `¬ PermArgCopySat σ w`, then `permArgPolyL` and `permArgPolyR` agree at uniform
`(β, γ) : F × F` with probability at most `(m * n) / |F|`. -/
theorem toOuterMeasure_permArgPoly_collision_le [Field F] [Fintype F] {m n : ℕ}
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (hdisj : DisjointCosetShifts (n := n) k ω) (hncopy : ¬ PermArgCopySat σ w) :
    (PMF.uniformOfFintype (F × F)).toOuterMeasure
        {bg : F × F |
          MvPolynomial.eval ![bg.1, bg.2] (permArgPolyL (cosetTag k ω) w) =
            MvPolynomial.eval ![bg.1, bg.2] (permArgPolyR (cosetTag k ω) σ w)} ≤
      ((m * n : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  let Pdiff : MvPolynomial (Fin 2) F :=
    permArgPolyL (cosetTag k ω) w - permArgPolyR (cosetTag k ω) σ w
  have hne : Pdiff ≠ 0 :=
    sub_ne_zero.mpr ((permArg_copySat_iff_prod_eq k ω σ w hdisj).not.mp hncopy)
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hne
    (totalDegree_permArgPolyL_sub_permArgPolyR_le (cosetTag k ω) σ w)
  let e2 : (F × F) ≃ (Fin 2 → F) :=
    ⟨fun bg => ![bg.1, bg.2], fun f => (f 0, f 1), fun ⟨_, _⟩ => rfl, fun f => by
      ext i
      match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl⟩
  have hcard : (Finset.univ.filter fun bg : F × F =>
      MvPolynomial.eval ![bg.1, bg.2] (permArgPolyL (cosetTag k ω) w) =
        MvPolynomial.eval ![bg.1, bg.2] (permArgPolyR (cosetTag k ω) σ w)).card ≤
      (Finset.univ.filter fun f : Fin 2 → F => MvPolynomial.eval f Pdiff = 0).card :=
    Finset.card_le_card_of_injOn e2
      (fun _ hbg => by
        simpa [Pdiff, e2, sub_eq_zero] using (Finset.mem_filter.mp hbg).2)
      (fun _ _ _ _ h => e2.injective h)
  refine PMF.toOuterMeasure_uniformOfFintype_le_div Fintype.card_pos ?_
  calc Fintype.card F * _
      ≤ (Finset.univ.filter fun f : Fin 2 → F => MvPolynomial.eval f Pdiff = 0).card *
          Fintype.card F := by
        rw [mul_comm]
        exact Nat.mul_le_mul_right _ hcard
    _ ≤ (m * n) * Fintype.card F ^ 2 := hsz
    _ = (m * n) * Fintype.card (F × F) := by rw [Fintype.card_prod, sq]

/-- **Adaptive soundness of the `m`-column PLONK permutation argument** in `Game.advantage`
(`ℝ≥0`, motivated by [GabizonWilliamsonCiobotaru2019]): if the coset shifts are pairwise disjoint
(`DisjointCosetShifts k ω`) and copy satisfaction fails (`¬ PermArgCopySat σ w`), then every
adaptive accumulator strategy `ZStrat : F → F → (Fin n → F)` succeeds with
`Game.advantage (permArgGame k ω σ w ZStrat) (PMF.pure false) ≤ (m * n) / |F|`. -/
theorem permArg_sound_advantage_le [Field F] [Fintype F] [DecidableEq F] {m n : ℕ} [NeZero n]
    (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (hdisj : DisjointCosetShifts (n := n) k ω) (hncopy : ¬ PermArgCopySat σ w)
    (ZStrat : F → F → (Fin n → F)) :
    Game.advantage (permArgGame k ω σ w ZStrat) (PMF.pure false) ≤
      ((m * n : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) := by
  have hcard_ne : (Fintype.card F : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Game.advantage_pure_false, permArgGame, Game.succProbability_map_le_iff_toOuterMeasure_le,
    ENNReal.coe_div hcard_ne, ENNReal.coe_natCast, ENNReal.coe_natCast]
  have hsub :
      {bg : F × F |
        decide (PermArgAccCheck k ω σ w bg.1 bg.2 (ZStrat bg.1 bg.2)) = true} ⊆
      {bg : F × F |
        MvPolynomial.eval ![bg.1, bg.2] (permArgPolyL (cosetTag k ω) w) =
          MvPolynomial.eval ![bg.1, bg.2] (permArgPolyR (cosetTag k ω) σ w)} := by
    intro ⟨β, γ⟩ hbg
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hbg ⊢
    exact permArg_eval_prod_eq_of_accCheck k ω σ w β γ hbg
  exact (MeasureTheory.measure_mono hsub).trans
    (toOuterMeasure_permArgPoly_collision_le k ω σ w hdisj hncopy)

end AccumulatorAndSoundness

section SoundnessFailureWitnesses

variable {F : Type*}

/-- **Soundness-failure witness 1 (colliding coset shifts)**: when two distinct columns `i₁ ≠ i₂`
share a coset shift (`k i₁ = k i₂`), swapping `(i₁, 0)` with `(i₂, 0)` on the invalid wire
assignment `w p := if p = (i₁, 0) then 1 else 0` violates `PermArgCopySat`, yet `cosetTag` is
invariant under `σ`, so the constant accumulator `Z ≡ 1` passes `PermArgAccCheck` for every
`(β, γ) : F × F`, breaking soundness with exact `Game.advantage = 1`. -/
theorem permArg_forged_collidingShifts_advantage_eq_one [CommRing F] [Nontrivial F] [Fintype F]
    [DecidableEq F] {m n : ℕ} [NeZero n] (k : Fin m → F) (ω : F)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (hcoll : k i₁ = k i₂) :
    let σ : Equiv.Perm (Fin m × Fin n) := Equiv.swap (i₁, 0) (i₂, 0)
    let w : Fin m × Fin n → F := fun p => if p = (i₁, 0) then 1 else 0
    ¬ PermArgCopySat σ w ∧
      Game.advantage (permArgGame k ω σ w (fun _ _ _ => 1)) (PMF.pure false) = 1 := by
  intro σ w
  have hncopy : ¬ PermArgCopySat σ w := by
    intro hcopy
    have h0 := hcopy (i₁, 0)
    simp only [σ, w, Equiv.swap_apply_left, Prod.mk.injEq, hne.symm, false_and, ↓reduceIte] at h0
    exact zero_ne_one h0
  have htag_eq : ∀ p : Fin m × Fin n, cosetTag k ω (σ p) = cosetTag k ω p := fun p => by
    by_cases hp1 : p = (i₁, 0)
    · subst hp1
      simp [σ, cosetTag, hcoll]
    · by_cases hp2 : p = (i₂, 0)
      · subst hp2
        simp [σ, cosetTag, hcoll]
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hp1 hp2]
  have hacc : ∀ β γ : F, PermArgAccCheck k ω σ w β γ (fun _ => 1) := fun β γ => by
    refine ⟨rfl, fun i => ?_⟩
    simp only [permArgStepDen, permArgStepNum, one_mul, htag_eq]
  refine ⟨hncopy, ?_⟩
  rw [Game.advantage_pure_false, Game.succProbability_eq_one_iff, permArgGame]
  have hpred : (fun bg : F × F =>
      decide (PermArgAccCheck k ω σ w bg.1 bg.2 (fun _ => 1))) = Function.const (F × F) true := by
    funext ⟨β, γ⟩
    exact decide_eq_true (hacc β γ)
  rw [hpred, PMF.map_const]

/-- Weakened permutation-argument `Game` that checks only the cyclic step recurrence
`PermArgStepRecurrence` and omits the initial boundary condition `Z 0 = 1`. -/
noncomputable def permArgStepOnlyGame [CommRing F] [Fintype F] [DecidableEq F] {m n : ℕ}
    [NeZero n] (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F)
    (ZStrat : F → F → (Fin n → F)) : Game :=
  (PMF.uniformOfFintype (F × F)).map fun bg =>
    decide (PermArgStepRecurrence k ω σ w bg.1 bg.2 (ZStrat bg.1 bg.2))

/-- **Soundness-failure witness 2 (dropped boundary check `Z 0 = 1`)**: when the boundary check
`Z 0 = 1` is omitted, choosing the identically zero accumulator `Z ≡ 0` satisfies
`PermArgStepRecurrence` for EVERY witness `w`, permutation `σ`, and challenge pair `(β, γ)` (even
when `DisjointCosetShifts k ω` holds and `¬ PermArgCopySat σ w`), giving exact
`Game.advantage = 1`. -/
theorem permArg_forged_zeroAcc_advantage_eq_one [CommRing F] [Fintype F] [DecidableEq F] {m n : ℕ}
    [NeZero n] (k : Fin m → F) (ω : F) (σ : Equiv.Perm (Fin m × Fin n)) (w : Fin m × Fin n → F) :
    Game.advantage (permArgStepOnlyGame k ω σ w (fun _ _ _ => 0)) (PMF.pure false) = 1 := by
  rw [Game.advantage_pure_false, Game.succProbability_eq_one_iff, permArgStepOnlyGame]
  have hpred : (fun bg : F × F =>
      decide (PermArgStepRecurrence k ω σ w bg.1 bg.2 (fun _ => 0))) =
      Function.const (F × F) true := by
    funext ⟨β, γ⟩
    exact decide_eq_true (fun i => by simp)
  rw [hpred, PMF.map_const]

end SoundnessFailureWitnesses

end Cslib.Crypto.Protocols.Plonk
