/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Plookup
public import CslibFrontier.Crypto.Protocols.PolynomialIOP.Subgroup
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.Div

/-!
# Plookup Multiplicative-Subgroup Polynomial IOP

Standalone algebraic and information-theoretic multiplicative-subgroup Polynomial IOP layer on top
of `CslibFrontier.Crypto.Protocols.Plookup` (following the subgroup grand-product technique of
[GabizonWilliamson2020]):

Over a field `F` with a primitive `(d + 2)`-th root of unity `ω` generating the subgroup
`{ω ^ k | k : Fin (d + 2)}` (whose vanishing polynomial `Lagrange.nodal` equals `X ^ (d + 2) - 1`,
`nodal_plookupSubgroup`), a witness `f : Fin (d + 1) → F`, lookup table `t : Fin (d + 2) → F`, and
merged sorted vector `s : Fin ((d + 1) + d + 2) → F` split into two overlapping halves `(h₁, h₂)`
are encoded by degree-`≤ d + 1` Lagrange interpolants on `plookupNodes d ω`, together with the
grand-product accumulator `plookupGrandProd`:

1. **Completeness (`plookupIOP_complete`)**: whenever `∀ i, f i ∈ Set.range t`, there exists a
   merged vector `s` whose interpolants satisfy all four Plookup subgroup identities
   (`PlookupSubgroupCheck`) and exact quotient divisibility `plookupQuotPoly * (X^(d+2) - 1) =
   plookupAggPoly` for all `(β, γ, v)` with nonzero denominators.
2. **Unconditional grand-product soundness (`plookupIOP_evalEq_of_subgroupCheck`, via
   `Cslib.Crypto.Protocols.PolynomialIOP.prod_eq_of_grandProd_step`)**: over any commutative monoid,
   any boundary-1 step recurrence forces `∏ num = ∏ den`; hence any five polynomials
   `(fPoly, tPoly, h₁Poly, h₂Poly, zPoly)` satisfying `PlookupSubgroupCheck` force
   `plookupEvalLHS fVal tVal β γ = plookupEvalRHS (plookupGlueS h₁Val h₂Val) β γ` on the subgroup
   evaluation vectors with no nonzero-denominator hypothesis.
3. **Challenge-soundness bounds**:
   * Aggregation soundness (`toOuterMeasure_plookupAgg_dvd_le`): if `PlookupSubgroupCheck` fails,
     then `X ^ (d + 2) - 1 ∣ plookupAggPoly` holds with probability at most `3 / |F|` over uniform
     `v : F`.
   * Quotient-check soundness (`toOuterMeasure_plookupQuot_eval_eq_le`): if
     `¬ (X ^ (d + 2) - 1 ∣ plookupAggPoly)` with witness degrees `≤ D` (`d + 1 ≤ D`) and quotient
     degree `≤ 3 * D - d - 1`, the evaluation check at uniform `ζ : F` passes with probability at
     most `(3 * D + 1) / |F|` (`(3 * d + 4) / |F|` at the honest degree `D = d + 1`).
4. **Composed soundness (`plookupIOP_sound_le`)**: for fixed
   `(fPoly, tPoly, h₁Poly, h₂Poly)` of degree `≤ D` with some `fPoly(ω ^ i)` outside the table
   values `tPoly(ω ^ k)`, and all adaptive strategies `zStrat β γ` and `qStrat β γ v`, the quotient
   identity at `ζ` holds over uniform challenges `(β, γ, v, ζ)`
   (`Cslib.Crypto.Protocols.PolynomialIOP.GrandProdChallenges`) with probability at most
   `(4 * d + 3 * D + 8) / |F|` (`(7 * d + 11) / |F|` at `D = d + 1`), combining
   `toOuterMeasure_plookupEval_eq_le` with items 2 and 3.

## Scope

This module is a standalone algebraic and information-theoretic Polynomial IOP building block; no
primary-source section or page locators or `register_result` entry are claimed. Key model
boundaries:

* `plookupIOP_complete` takes fixed witness length `n = d + 1` matching subgroup size `d + 2` (with
  `Fin.snoc f 0` padding on the last subgroup node) and assumes nonzero denominators for honest
  grand-product construction; `plookupIOP_evalEq_of_subgroupCheck` requires no denominator guard.
* `toOuterMeasure_plookupAgg_dvd_le` and `toOuterMeasure_plookupQuot_eval_eq_le` are non-adaptive
  in the prover polynomials (fixed before sampling `v` or `ζ`); `plookupIOP_sound_le` composes
  them for a prover that fixes `(fPoly, tPoly, h₁Poly, h₂Poly)` before `(β, γ)`, chooses the
  grand-product polynomial after `(β, γ)` and the quotient after `v`.
* The soundness bounds take a degree bound `D ≥ d + 1` on the prover polynomials instead of the
  honest degree `d + 1`, since a polynomial commitment bounds degrees only by its setup size.
* Polynomial commitment compilation (KZG), uniform PPT efficiency, and zero-knowledge blinding are
  out of scope for this module.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.plookupNodes`: subgroup evaluation nodes `k ↦ ω ^ k`.
* `Cslib.Crypto.Protocols.Plookup.plookupSplitH₁`,
  `Cslib.Crypto.Protocols.Plookup.plookupSplitH₂`,
  `Cslib.Crypto.Protocols.Plookup.plookupGlueS`: overlapping half-splitting and gluing of merged
  vectors.
* `Cslib.Crypto.Protocols.Plookup.plookupDen`,
  `Cslib.Crypto.Protocols.Plookup.plookupGrandProd`: per-step grand-product denominator and
  accumulator.
* `Cslib.Crypto.Protocols.Plookup.plookupInterp`,
  `Cslib.Crypto.Protocols.Plookup.plookupAggPoly`,
  `Cslib.Crypto.Protocols.Plookup.plookupQuotPoly`,
  `Cslib.Crypto.Protocols.Plookup.PlookupSubgroupCheck`: subgroup Lagrange interpolants,
  random-power aggregation, quotient polynomial, and the four-identity subgroup check.

## Main results

* `Cslib.Crypto.Protocols.Plookup.nodal_plookupSubgroup`: the subgroup vanishing polynomial
  `Lagrange.nodal` equals `X ^ (d + 2) - 1`.
* `Cslib.Crypto.Protocols.Plookup.plookupGrandProd_zero`,
  `Cslib.Crypto.Protocols.Plookup.plookupGrandProd_step`,
  `Cslib.Crypto.Protocols.Plookup.plookupGrandProd_last`: boundary and recurrence specification
  for `plookupGrandProd`.
* `Cslib.Crypto.Protocols.Plookup.natDegree_plookupInterp_le`,
  `Cslib.Crypto.Protocols.Plookup.natDegree_plookupAggPoly_le`,
  `Cslib.Crypto.Protocols.Plookup.natDegree_plookupQuotPoly_le`: degree bounds `≤ d + 1`,
  `≤ 3 * D + 1` (for witness degrees `≤ D`, `d + 1 ≤ D`), and `≤ 2 * d + 2`.
* `Cslib.Crypto.Protocols.Plookup.plookupSubgroupCheck_iff`: characterization of
  `PlookupSubgroupCheck` via the four subgroup evaluation equations.
* `Cslib.Crypto.Protocols.Plookup.plookupIOP_complete`: completeness of the subgroup Polynomial IOP.
* `Cslib.Crypto.Protocols.Plookup.plookupIOP_evalEq_of_subgroupCheck`: unconditional soundness of
  the subgroup check.
* `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_plookupAgg_dvd_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_plookupQuot_eval_eq_le`: aggregation (`3 / |F|`)
  and quotient-evaluation (`(3 * D + 1) / |F|`) soundness bounds.
* `Cslib.Crypto.Protocols.Plookup.plookupIOP_sound_le`: composed `(4 * d + 3 * D + 8) / |F|`
  soundness of the subgroup Polynomial IOP against adaptive prover strategies.

## References

Background references motivating the multiplicative-subgroup Plookup IOP (primary-source text was
not inspected for theorem/section locators):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

section SubgroupIOP

variable {F : Type*} [Field F]

/-- The `d + 2` evaluation nodes `k ↦ ω ^ k` of the multiplicative subgroup generated by `ω`. -/
def plookupNodes (d : ℕ) (ω : F) : Fin (d + 2) → F :=
  PolynomialIOP.subgroupNodes (d + 2) ω

@[simp]
theorem plookupNodes_apply (d : ℕ) (ω : F) (k : Fin (d + 2)) :
    plookupNodes d ω k = ω ^ k.val := by rfl

/-- For a primitive `(d + 2)`-th root of unity `ω`, the `d + 2` subgroup nodes are distinct. -/
theorem plookupNodes_injective {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) :
    Function.Injective (plookupNodes d ω) :=
  PolynomialIOP.subgroupNodes_injective hω

private theorem monic_X_pow_sub_one (d : ℕ) : (X ^ (d + 2) - (1 : F[X])).Monic := by
  rw [← C_1]
  exact monic_X_pow_sub_C 1 (by omega)

private theorem natDegree_X_pow_sub_one (d : ℕ) : (X ^ (d + 2) - (1 : F[X])).natDegree = d + 2 := by
  rw [← C_1]
  exact natDegree_X_pow_sub_C (a := (1 : F))

/-- The vanishing polynomial `Lagrange.nodal Finset.univ (plookupNodes d ω)` of the subgroup
`{ω ^ k | k : Fin (d + 2)}` equals `X ^ (d + 2) - 1`. -/
theorem nodal_plookupSubgroup {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) :
    Lagrange.nodal Finset.univ (plookupNodes d ω) = X ^ (d + 2) - 1 :=
  PolynomialIOP.nodal_subgroupNodes hω

/-- First overlapping half `h₁ : Fin (d + 2) → F` of a merged vector
`s : Fin ((d + 1) + d + 2) → F`, containing indices `0 .. d + 1`. -/
@[expose] def plookupSplitH₁ {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) : Fin (d + 2) → F :=
  fun k => s ⟨k.val, by omega⟩

/-- Second overlapping half `h₂ : Fin (d + 2) → F` of a merged vector
`s : Fin ((d + 1) + d + 2) → F`, containing indices `d + 1 .. 2 * d + 2`. -/
@[expose] def plookupSplitH₂ {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) : Fin (d + 2) → F :=
  fun k => s ⟨d + 1 + k.val, by omega⟩

omit [Field F] in
private theorem plookupSplitH₁_last_eq_H₂_zero {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) :
    plookupSplitH₁ s (Fin.last (d + 1)) = plookupSplitH₂ s 0 := by
  simp [plookupSplitH₁, plookupSplitH₂]

/-- Glue two vectors `h₁, h₂ : Fin (d + 2) → F` (overlapping at `h₁ (Fin.last (d + 1)) = h₂ 0`)
into a merged vector `Fin ((d + 1) + d + 2) → F`. -/
@[expose] def plookupGlueS {d : ℕ} (h₁ h₂ : Fin (d + 2) → F) : Fin ((d + 1) + d + 2) → F :=
  fun k => if _ : k.val ≤ d + 1 then h₁ ⟨k.val, by omega⟩ else h₂ ⟨k.val - (d + 1), by omega⟩

private def plookupNum {d : ℕ} (f : Fin (d + 1) → F) (t : Fin (d + 2) → F) (β γ : F)
    (k : Fin (d + 1)) : F :=
  (1 + β) * (γ + f k) * (γ * (1 + β) + t k.castSucc + β * t k.succ)

/-- Per-step Plookup grand-product denominator at index `k : Fin (d + 1)`. -/
@[expose] def plookupDen {d : ℕ} (h₁ h₂ : Fin (d + 2) → F) (β γ : F) (k : Fin (d + 1)) : F :=
  (γ * (1 + β) + h₁ k.castSucc + β * h₁ k.succ) *
    (γ * (1 + β) + h₂ k.castSucc + β * h₂ k.succ)

private theorem prod_plookupNum_eq_evalLHS {d : ℕ} (f : Fin (d + 1) → F) (t : Fin (d + 2) → F)
    (β γ : F) :
    ∏ k : Fin (d + 1), plookupNum f t β γ k = plookupEvalLHS f t β γ := by
  unfold plookupNum plookupEvalLHS
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

private theorem prod_plookupDen_eq_evalRHS_glue {d : ℕ} {h₁ h₂ : Fin (d + 2) → F}
    (hoverlap : h₁ (Fin.last (d + 1)) = h₂ 0) (β γ : F) :
    ∏ k : Fin (d + 1), plookupDen h₁ h₂ β γ k = plookupEvalRHS (plookupGlueS h₁ h₂) β γ := by
  unfold plookupDen plookupEvalRHS
  rw [Finset.prod_mul_distrib]
  have heq : (d + 1) + (d + 1) = (d + 1) + d + 1 := by omega
  conv_rhs => rw [← Equiv.prod_comp (finCongr heq), Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : plookupGlueS h₁ h₂ (finCongr heq (Fin.castAdd (d + 1) k)).castSucc = h₁ k.castSucc :=
      by simp [plookupGlueS, show k.val ≤ d + 1 by omega]; rfl
    have h2 : plookupGlueS h₁ h₂ (finCongr heq (Fin.castAdd (d + 1) k)).succ = h₁ k.succ :=
      by simp [plookupGlueS, show k.val + 1 ≤ d + 1 by omega]; rfl
    rw [h1, h2]
  · refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : plookupGlueS h₁ h₂ (finCongr heq (Fin.natAdd (d + 1) k)).castSucc = h₂ k.castSucc :=
      by
        unfold plookupGlueS
        simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        split_ifs with hle
        · have hk0 : k.val = 0 := by omega
          have hf1 : (⟨d + 1 + k.val, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
            Fin.ext (by simp [hk0])
          have hf2 : k.castSucc = (0 : Fin (d + 2)) := Fin.ext (by simp [hk0])
          rw [hf1, hf2, hoverlap]
        · congr 1
          exact Fin.ext (by simp)
    have h2 : plookupGlueS h₁ h₂ (finCongr heq (Fin.natAdd (d + 1) k)).succ = h₂ k.succ := by
      unfold plookupGlueS
      simp only [Fin.val_succ, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      split_ifs with hle
      · omega
      · congr 1
        exact Fin.ext (by simp; omega)
    rw [h1, h2]

private theorem prod_plookupDen_split_eq_evalRHS {d : ℕ} (s : Fin ((d + 1) + d + 2) → F)
    (β γ : F) :
    ∏ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k =
      plookupEvalRHS s β γ := by
  rw [prod_plookupDen_eq_evalRHS_glue (plookupSplitH₁_last_eq_H₂_zero s) β γ]
  congr 1
  funext k
  unfold plookupGlueS plookupSplitH₁ plookupSplitH₂
  split_ifs with hk
  · rfl
  · congr 1
    exact Fin.ext (by simp only []; omega)

/-- The Plookup grand-product accumulator `Z : Fin (d + 2) → F`: `Z 0 = 1` and
`Z (k + 1) = Z k * num k / plookupDen k`. -/
def plookupGrandProd {d : ℕ} (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F) (β γ : F)
    (m : Fin (d + 2)) : F :=
  (∏ k : Fin (d + 1), if k.val < m.val then plookupNum f t β γ k else 1) /
    (∏ k : Fin (d + 1), if k.val < m.val then plookupDen h₁ h₂ β γ k else 1)

/-- Initial boundary condition `plookupGrandProd ... 0 = 1`. -/
theorem plookupGrandProd_zero {d : ℕ} (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F)
    (β γ : F) : plookupGrandProd f t h₁ h₂ β γ 0 = 1 := by
  simp [plookupGrandProd]

private theorem prod_prefix_succ {d : ℕ} (g : Fin (d + 1) → F) (k : Fin (d + 1)) :
    (∏ i : Fin (d + 1), if i.val < k.succ.val then g i else 1) =
      (∏ i : Fin (d + 1), if i.val < k.castSucc.val then g i else 1) * g k := by
  have hsplit : (Finset.univ.filter fun i : Fin (d + 1) => i.val < k.succ.val) =
      insert k (Finset.univ.filter fun i : Fin (d + 1) => i.val < k.castSucc.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [← Finset.prod_filter, ← Finset.prod_filter, hsplit, Finset.prod_insert (by simp), mul_comm]

/-- Step recurrence for `plookupGrandProd` whenever every step denominator is nonzero. -/
theorem plookupGrandProd_step {d : ℕ} (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F)
    (β γ : F) (hden : ∀ i : Fin (d + 1), plookupDen h₁ h₂ β γ i ≠ 0) (k : Fin (d + 1)) :
    plookupGrandProd f t h₁ h₂ β γ k.castSucc *
        ((1 + β) * (γ + f k) * (γ * (1 + β) + t k.castSucc + β * t k.succ)) =
      plookupGrandProd f t h₁ h₂ β γ k.succ * plookupDen h₁ h₂ β γ k := by
  change plookupGrandProd f t h₁ h₂ β γ k.castSucc * plookupNum f t β γ k = _
  unfold plookupGrandProd
  rw [prod_prefix_succ (plookupNum f t β γ) k, prod_prefix_succ (plookupDen h₁ h₂ β γ) k]
  have hd1 :
      (∏ i : Fin (d + 1), if i.val < k.castSucc.val then plookupDen h₁ h₂ β γ i else 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs; exacts [hden i, one_ne_zero]
  field_simp [hd1, hden k]

/-- Terminal boundary condition `plookupGrandProd ... (Fin.last (d + 1)) = 1` whenever the Plookup
evaluation identity holds and all denominators are nonzero. -/
theorem plookupGrandProd_last {d : ℕ} (f : Fin (d + 1) → F) (t : Fin (d + 2) → F)
    (s : Fin ((d + 1) + d + 2) → F) (β γ : F)
    (heq : plookupEvalLHS f t β γ = plookupEvalRHS s β γ)
    (hden : ∀ i : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ i ≠ 0) :
    plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ (Fin.last (d + 1)) = 1 := by
  unfold plookupGrandProd
  have hlt : ∀ k : Fin (d + 1), k.val < (Fin.last (d + 1) : Fin (d + 2)).val := fun k => k.isLt
  simp only [hlt, ↓reduceIte, prod_plookupNum_eq_evalLHS, prod_plookupDen_split_eq_evalRHS]
  have hne : plookupEvalRHS s β γ ≠ 0 := by
    rw [← prod_plookupDen_split_eq_evalRHS]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hden i
  rw [heq, div_self hne]

/-- Lagrange interpolant of `vals : Fin (d + 2) → F` on `plookupNodes d ω`. -/
noncomputable def plookupInterp (d : ℕ) (ω : F) (vals : Fin (d + 2) → F) : F[X] :=
  PolynomialIOP.subgroupInterp (d + 2) ω vals

/-- `plookupInterp d ω vals` agrees with `vals` on every subgroup point `ω ^ k`. -/
theorem eval_plookupInterp {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    (vals : Fin (d + 2) → F) (k : Fin (d + 2)) :
    (plookupInterp d ω vals).eval (ω ^ k.val) = vals k :=
  PolynomialIOP.eval_subgroupInterp hω vals k

/-- Unconditional degree bound `(plookupInterp d ω vals).natDegree ≤ d + 1`. -/
theorem natDegree_plookupInterp_le {d : ℕ} {ω : F} (vals : Fin (d + 2) → F) :
    (plookupInterp d ω vals).natDegree ≤ d + 1 :=
  PolynomialIOP.natDegree_subgroupInterp_le ω vals

/-- Subgroup identity (1): `L_0(X) * (Z(X) - 1)` (enforcing `Z(ω^0) = 1`). -/
private noncomputable def plookupIdentity₁ (d : ℕ) (ω : F) (zPoly : F[X]) : F[X] :=
  Lagrange.basis Finset.univ (plookupNodes d ω) 0 * (zPoly - 1)

/-- Subgroup identity (2): `(X - ω^{d+1})` times the grand-product transition discrepancy
(enforcing `Z(ω^k) * num_k = Z(ω^{k+1}) * den_k` for all `k : Fin (d + 1)`). -/
private noncomputable def plookupIdentity₂ (d : ℕ) (ω β γ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) : F[X] :=
  let shiftX : F[X] := C ω * X
  (X - C (ω ^ (d + 1))) *
    (zPoly * C (1 + β) * (C γ + fPoly) *
        (C (γ * (1 + β)) + tPoly + C β * tPoly.comp shiftX) -
      zPoly.comp shiftX *
        (C (γ * (1 + β)) + h₁Poly + C β * h₁Poly.comp shiftX) *
        (C (γ * (1 + β)) + h₂Poly + C β * h₂Poly.comp shiftX))

/-- Subgroup identity (3): `L_{last}(X) * (h₁(X) - h₂(ω X))` (enforcing `h₁(ω^{d+1}) = h₂(1)`). -/
private noncomputable def plookupIdentity₃ (d : ℕ) (ω : F) (h₁Poly h₂Poly : F[X]) : F[X] :=
  Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) *
    (h₁Poly - h₂Poly.comp (C ω * X))

/-- Subgroup identity (4): `L_{last}(X) * (Z(X) - 1)` (enforcing `Z(ω^{d+1}) = 1`). -/
private noncomputable def plookupIdentity₄ (d : ℕ) (ω : F) (zPoly : F[X]) : F[X] :=
  Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (zPoly - 1)

/-- Combined Plookup subgroup polynomial aggregated with powers of challenge `v : F`. -/
noncomputable def plookupAggPoly (d : ℕ) (ω β γ v : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) : F[X] :=
  plookupIdentity₁ d ω zPoly +
    C v * plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly +
    C (v ^ 2) * plookupIdentity₃ d ω h₁Poly h₂Poly +
    C (v ^ 3) * plookupIdentity₄ d ω zPoly

/-- Pointwise evaluation formula for `plookupAggPoly`. -/
theorem eval_plookupAggPoly (d : ℕ) (ω β γ v ζ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) :
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
      (Lagrange.basis Finset.univ (plookupNodes d ω) 0).eval ζ * (zPoly.eval ζ - 1) +
        v * ((ζ - ω ^ (d + 1)) *
          (zPoly.eval ζ * (1 + β) * (γ + fPoly.eval ζ) *
              (γ * (1 + β) + tPoly.eval ζ + β * tPoly.eval (ω * ζ)) -
            zPoly.eval (ω * ζ) *
              (γ * (1 + β) + h₁Poly.eval ζ + β * h₁Poly.eval (ω * ζ)) *
              (γ * (1 + β) + h₂Poly.eval ζ + β * h₂Poly.eval (ω * ζ)))) +
        v ^ 2 * ((Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1))).eval ζ *
          (h₁Poly.eval ζ - h₂Poly.eval (ω * ζ))) +
        v ^ 3 * ((Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1))).eval ζ *
          (zPoly.eval ζ - 1)) := by
  simp only [plookupAggPoly, plookupIdentity₁, plookupIdentity₂, plookupIdentity₃,
    plookupIdentity₄, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_comp]

/-- Quotient polynomial `plookupAggPoly /ₘ (X ^ (d + 2) - 1)` for the subgroup IOP. -/
noncomputable def plookupQuotPoly (d : ℕ) (ω β γ v : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) : F[X] :=
  plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly /ₘ (X ^ (d + 2) - 1)

/-- The Plookup polynomial IOP subgroup check: all four Plookup identities are divisible by the
subgroup vanishing polynomial `X ^ (d + 2) - 1`. -/
def PlookupSubgroupCheck (d : ℕ) (ω β γ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) : Prop :=
  (X ^ (d + 2) - 1 ∣ plookupIdentity₁ d ω zPoly) ∧
    (X ^ (d + 2) - 1 ∣ plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) ∧
    (X ^ (d + 2) - 1 ∣ plookupIdentity₃ d ω h₁Poly h₂Poly) ∧
    (X ^ (d + 2) - 1 ∣ plookupIdentity₄ d ω zPoly)

/-- Construct `PlookupSubgroupCheck` directly from divisibility of the four subgroup identity
polynomials by `X ^ (d + 2) - 1`. -/
theorem plookupSubgroupCheck_of_dvd {d : ℕ} {ω β γ : F}
    {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (h1 : X ^ (d + 2) - 1 ∣ Lagrange.basis Finset.univ (plookupNodes d ω) 0 * (zPoly - 1))
    (h2 : X ^ (d + 2) - 1 ∣ (X - C (ω ^ (d + 1))) *
      (zPoly * C (1 + β) * (C γ + fPoly) *
          (C (γ * (1 + β)) + tPoly + C β * tPoly.comp (C ω * X)) -
        zPoly.comp (C ω * X) *
          (C (γ * (1 + β)) + h₁Poly + C β * h₁Poly.comp (C ω * X)) *
          (C (γ * (1 + β)) + h₂Poly + C β * h₂Poly.comp (C ω * X))))
    (h3 : X ^ (d + 2) - 1 ∣ Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) *
      (h₁Poly - h₂Poly.comp (C ω * X)))
    (h4 : X ^ (d + 2) - 1 ∣ Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) *
      (zPoly - 1)) :
    PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly :=
  ⟨h1, h2, h3, h4⟩

private theorem dvd_X_pow_sub_one_iff_eval_zero {d : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω (d + 2)) (P : F[X]) :
    (X ^ (d + 2) - 1 ∣ P) ↔ ∀ k : Fin (d + 2), P.eval (ω ^ k.val) = 0 :=
  PolynomialIOP.X_pow_sub_one_dvd_iff hω P

private theorem dvd_basis_mul_iff {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    (i : Fin (d + 2)) (P : F[X]) :
    (X ^ (d + 2) - 1 ∣ Lagrange.basis Finset.univ (plookupNodes d ω) i * P) ↔
      P.eval (ω ^ i.val) = 0 := by
  rw [dvd_X_pow_sub_one_iff_eval_zero hω]
  constructor
  · intro h
    have hi := h i
    rw [eval_mul, ← plookupNodes_apply d ω i,
      Lagrange.eval_basis_self (plookupNodes_injective hω).injOn (Finset.mem_univ i),
      one_mul, plookupNodes_apply] at hi
    exact hi
  · intro h k
    rw [eval_mul]
    by_cases hk : k = i
    · subst hk
      rw [h, mul_zero]
    · rw [← plookupNodes_apply d ω k,
        Lagrange.eval_basis_of_ne (v := plookupNodes d ω) (Ne.symm hk) (Finset.mem_univ k),
        zero_mul]

private theorem natDegree_comp_C_mul_X_le (ω : F) (p : F[X]) :
    (p.comp (C ω * X)).natDegree ≤ p.natDegree := by
  refine natDegree_comp_le.trans ?_
  have hdeg : (C ω * X).natDegree ≤ 1 := by nat_degree
  exact (Nat.mul_le_mul_left _ hdeg).trans (by simp)

/-- Degree bound for the aggregated subgroup polynomial when each witness polynomial has degree at
most `D` with `d + 1 ≤ D`: `(plookupAggPoly ...).natDegree ≤ 3 * D + 1`. -/
theorem natDegree_plookupAggPoly_le {d D : ℕ} {ω : F} (β γ v : F) (hD : d + 1 ≤ D)
    {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hf : fPoly.natDegree ≤ D) (ht : tPoly.natDegree ≤ D)
    (hh₁ : h₁Poly.natDegree ≤ D) (hh₂ : h₂Poly.natDegree ≤ D)
    (hz : zPoly.natDegree ≤ D) :
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ 3 * D + 1 := by
  have hbasis : ∀ j : Fin (d + 2),
      (Lagrange.basis Finset.univ (plookupNodes d ω) j).natDegree ≤ D := fun j =>
    (PolynomialIOP.natDegree_subgroupBasis_le ω j).trans hD
  have h0 := hbasis 0
  have hL := hbasis (Fin.last (d + 1))
  have ht' : (tPoly.comp (C ω * X)).natDegree ≤ D :=
    (natDegree_comp_C_mul_X_le ω tPoly).trans ht
  have hh₁' : (h₁Poly.comp (C ω * X)).natDegree ≤ D :=
    (natDegree_comp_C_mul_X_le ω h₁Poly).trans hh₁
  have hh₂' : (h₂Poly.comp (C ω * X)).natDegree ≤ D :=
    (natDegree_comp_C_mul_X_le ω h₂Poly).trans hh₂
  have hz' : (zPoly.comp (C ω * X)).natDegree ≤ D :=
    (natDegree_comp_C_mul_X_le ω zPoly).trans hz
  unfold plookupAggPoly plookupIdentity₁ plookupIdentity₂ plookupIdentity₃ plookupIdentity₄
  nat_degree

/-- Unconditional degree bound for the subgroup quotient polynomial:
`(plookupQuotPoly ...).natDegree ≤ 2 * d + 2` whenever each witness polynomial has degree at most
`d + 1`. -/
theorem natDegree_plookupQuotPoly_le {d : ℕ} {ω : F} (β γ v : F)
    {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hf : fPoly.natDegree ≤ d + 1) (ht : tPoly.natDegree ≤ d + 1)
    (hh₁ : h₁Poly.natDegree ≤ d + 1) (hh₂ : h₂Poly.natDegree ≤ d + 1)
    (hz : zPoly.natDegree ≤ d + 1) :
    (plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ 2 * d + 2 := by
  unfold plookupQuotPoly
  rw [natDegree_divByMonic _ (monic_X_pow_sub_one d), natDegree_X_pow_sub_one]
  have hagg := natDegree_plookupAggPoly_le (ω := ω) β γ v le_rfl hf ht hh₁ hh₂ hz
  omega

/-- Exact divisibility identity for `plookupQuotPoly` whenever `PlookupSubgroupCheck` holds. -/
theorem plookupQuotPoly_mul_vanishing {d : ℕ} {ω β γ v : F}
    {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly * (X ^ (d + 2) - 1) =
      plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly := by
  rcases hchk with ⟨h1, h2, h3, h4⟩
  have hdvd : X ^ (d + 2) - 1 ∣ plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly :=
    dvd_add (dvd_add (dvd_add h1 (dvd_mul_of_dvd_right h2 _))
      (dvd_mul_of_dvd_right h3 _)) (dvd_mul_of_dvd_right h4 _)
  have hmod : plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly %ₘ (X ^ (d + 2) - 1) = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one d)).mpr hdvd
  have hdiv := modByMonic_add_div
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly) (X ^ (d + 2) - 1)
  rw [hmod, zero_add, mul_comm] at hdiv
  exact hdiv

/-- Equivalence characterizing `PlookupSubgroupCheck` on a primitive `(d + 2)`-th root of unity
`ω` by the four subgroup evaluation equations: `z(1) = 1`, the step recurrence at every `ω ^ k`
(`k : Fin (d + 1)`), the overlap `h₁(ω^{d+1}) = h₂(1)`, and `z(ω^{d+1}) = 1`. -/
theorem plookupSubgroupCheck_iff {d : ℕ} {ω β γ : F} (hω : IsPrimitiveRoot ω (d + 2))
    {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]} :
    PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly ↔
      zPoly.eval 1 = 1 ∧
      (∀ k : Fin (d + 1),
        zPoly.eval (ω ^ k.castSucc.val) * (1 + β) * (γ + fPoly.eval (ω ^ k.castSucc.val)) *
            (γ * (1 + β) + tPoly.eval (ω ^ k.castSucc.val) + β * tPoly.eval (ω ^ k.succ.val)) =
          zPoly.eval (ω ^ k.succ.val) *
            (γ * (1 + β) + h₁Poly.eval (ω ^ k.castSucc.val) +
              β * h₁Poly.eval (ω ^ k.succ.val)) *
            (γ * (1 + β) + h₂Poly.eval (ω ^ k.castSucc.val) +
              β * h₂Poly.eval (ω ^ k.succ.val))) ∧
      h₁Poly.eval (ω ^ (d + 1)) = h₂Poly.eval 1 ∧
      zPoly.eval (ω ^ (d + 1)) = 1 := by
  have hwrap : ω * ω ^ (Fin.last (d + 1) : Fin (d + 2)).val = 1 := by
    simpa [← pow_succ'] using hω.pow_eq_one
  have h1 : (X ^ (d + 2) - 1 ∣ plookupIdentity₁ d ω zPoly) ↔ zPoly.eval 1 = 1 := by
    rw [plookupIdentity₁, dvd_basis_mul_iff hω 0, eval_sub, eval_one, sub_eq_zero]
    simp
  have h3 : (X ^ (d + 2) - 1 ∣ plookupIdentity₃ d ω h₁Poly h₂Poly) ↔
      h₁Poly.eval (ω ^ (d + 1)) = h₂Poly.eval 1 := by
    rw [plookupIdentity₃, dvd_basis_mul_iff hω (Fin.last (d + 1)), eval_sub, eval_comp, eval_mul,
      eval_C, eval_X, sub_eq_zero, hwrap, Fin.val_last]
  have h4 : (X ^ (d + 2) - 1 ∣ plookupIdentity₄ d ω zPoly) ↔ zPoly.eval (ω ^ (d + 1)) = 1 := by
    rw [plookupIdentity₄, dvd_basis_mul_iff hω (Fin.last (d + 1)), eval_sub, eval_one, sub_eq_zero,
      Fin.val_last]
  have h2 : (X ^ (d + 2) - 1 ∣ plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) ↔
      ∀ k : Fin (d + 1),
        zPoly.eval (ω ^ k.castSucc.val) * (1 + β) * (γ + fPoly.eval (ω ^ k.castSucc.val)) *
            (γ * (1 + β) + tPoly.eval (ω ^ k.castSucc.val) + β * tPoly.eval (ω ^ k.succ.val)) =
          zPoly.eval (ω ^ k.succ.val) *
            (γ * (1 + β) + h₁Poly.eval (ω ^ k.castSucc.val) +
              β * h₁Poly.eval (ω ^ k.succ.val)) *
            (γ * (1 + β) + h₂Poly.eval (ω ^ k.castSucc.val) +
              β * h₂Poly.eval (ω ^ k.succ.val)) := by
    rw [dvd_X_pow_sub_one_iff_eval_zero hω]
    constructor
    · intro hall k
      have hk := hall k.castSucc
      unfold plookupIdentity₂ at hk
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_comp] at hk
      have hne : ω ^ k.castSucc.val - ω ^ (d + 1) ≠ 0 := fun h0 => by
        have hi := hω.pow_inj k.castSucc.isLt (by omega : d + 1 < d + 2) (sub_eq_zero.mp h0)
        exact Nat.ne_of_lt k.isLt (by simpa [Fin.val_castSucc] using hi)
      have hshift : ω * ω ^ k.castSucc.val = ω ^ k.succ.val := by
        rw [← pow_succ', Fin.val_castSucc, Fin.val_succ]
      rw [hshift] at hk
      exact sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_left hne)
    · intro hstep k
      unfold plookupIdentity₂
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_comp]
      by_cases hlast : k = Fin.last (d + 1)
      · subst hlast; simp
      · have hklt : k.val < d + 1 := by
          have := k.isLt; have : k.val ≠ d + 1 := fun h => hlast (Fin.ext h); omega
        let k' : Fin (d + 1) := ⟨k.val, hklt⟩
        have hk_eq : k = k'.castSucc := Fin.ext rfl
        have hshift : ω * ω ^ k'.castSucc.val = ω ^ k'.succ.val := by
          rw [← pow_succ', Fin.val_castSucc, Fin.val_succ]
        rw [hk_eq, hshift, sub_eq_zero.mpr (hstep k'), mul_zero]
  unfold PlookupSubgroupCheck
  exact and_congr h1 (and_congr h2 (and_congr h3 h4))

/-- Completeness of the subgroup Polynomial IOP for an explicit merged vector `s` satisfying
`plookupLHS f t = plookupRHS s`. -/
theorem plookupIOP_complete_of_polyIdentity {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    {f : Fin (d + 1) → F} {t : Fin (d + 2) → F} {s : Fin ((d + 1) + d + 2) → F}
    (hs : plookupLHS f t = plookupRHS s) (β γ v : F)
    (hden : ∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) :
    let fPoly := plookupInterp d ω (Fin.snoc f 0)
    let tPoly := plookupInterp d ω t
    let h₁Poly := plookupInterp d ω (plookupSplitH₁ s)
    let h₂Poly := plookupInterp d ω (plookupSplitH₂ s)
    let zPoly := plookupInterp d ω
      (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
    PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly ∧
      plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly * (X ^ (d + 2) - 1) =
        plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly := by
  intro fPoly tPoly h₁Poly h₂Poly zPoly
  have hevalEq : plookupEvalLHS f t β γ = plookupEvalRHS s β γ := by
    rw [← eval₂_plookupLHS, ← eval₂_plookupRHS, hs]
  have hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly := by
    rw [plookupSubgroupCheck_iff hω]
    refine ⟨?_, fun k => ?_, ?_, ?_⟩
    · simpa [zPoly] using
        (eval_plookupInterp hω _ (0 : Fin (d + 2))).trans (plookupGrandProd_zero f t _ _ β γ)
    · simp only [fPoly, tPoly, h₁Poly, h₂Poly, zPoly, eval_plookupInterp hω, Fin.snoc_castSucc]
      have hstep := plookupGrandProd_step f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ hden k
      unfold plookupDen at hstep
      linear_combination hstep
    · have h1 := eval_plookupInterp hω (plookupSplitH₁ s) (Fin.last (d + 1))
      have h2 := eval_plookupInterp hω (plookupSplitH₂ s) 0
      simpa [h₁Poly, h₂Poly, plookupSplitH₁_last_eq_H₂_zero s] using h1.trans h2.symm
    · have hl := eval_plookupInterp hω
        (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ) (Fin.last (d + 1))
      simpa [zPoly] using hl.trans (plookupGrandProd_last f t s β γ hevalEq hden)
  exact ⟨hchk, plookupQuotPoly_mul_vanishing hchk⟩

/-- **Plookup subgroup Polynomial IOP completeness**: whenever every entry of
`f : Fin (d + 1) → F` lies in `Set.range t` (for `t : Fin (d + 2) → F`) and `ω` is a primitive
`(d + 2)`-th root of unity, there exists a merged sorted vector `s : Fin ((d + 1) + d + 2) → F`
whose Lagrange-interpolated polynomials and grand-product accumulator `Z` satisfy all four Plookup
subgroup identities and exact quotient divisibility for all `(β, γ, v)` with nonzero
denominators. -/
theorem plookupIOP_complete {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    {f : Fin (d + 1) → F} {t : Fin (d + 2) → F} (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) :
    ∃ s : Fin ((d + 1) + d + 2) → F,
      ∀ (β γ v : F),
        (∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) →
        let fPoly := plookupInterp d ω (Fin.snoc f 0)
        let tPoly := plookupInterp d ω t
        let h₁Poly := plookupInterp d ω (plookupSplitH₁ s)
        let h₂Poly := plookupInterp d ω (plookupSplitH₂ s)
        let zPoly := plookupInterp d ω
          (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
        PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly ∧
          plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly * (X ^ (d + 2) - 1) =
            plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly := by
  obtain ⟨s, hs⟩ := exists_plookup_polyIdentity_of_subset hf
  exact ⟨s, plookupIOP_complete_of_polyIdentity hω hs⟩

/-- **Unconditional subgroup IOP grand-product soundness**: if any five polynomials
`(fPoly, tPoly, h₁Poly, h₂Poly, zPoly)` satisfy `PlookupSubgroupCheck d ω β γ`, then the
induced subgroup evaluation vectors satisfy
`plookupEvalLHS fVal tVal β γ = plookupEvalRHS (plookupGlueS h₁Val h₂Val) β γ` without needing any
nonzero-denominator assumption. -/
theorem plookupIOP_evalEq_of_subgroupCheck {d : ℕ} {ω β γ : F}
    (hω : IsPrimitiveRoot ω (d + 2)) {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    let fVal : Fin (d + 1) → F := fun k => fPoly.eval (ω ^ k.val)
    let tVal : Fin (d + 2) → F := fun k => tPoly.eval (ω ^ k.val)
    let h₁Val : Fin (d + 2) → F := fun k => h₁Poly.eval (ω ^ k.val)
    let h₂Val : Fin (d + 2) → F := fun k => h₂Poly.eval (ω ^ k.val)
    plookupEvalLHS fVal tVal β γ = plookupEvalRHS (plookupGlueS h₁Val h₂Val) β γ := by
  intro fVal tVal h₁Val h₂Val
  rcases (plookupSubgroupCheck_iff hω).mp hchk with ⟨h1, h2, h3, h4⟩
  have hoverlap : h₁Val (Fin.last (d + 1)) = h₂Val 0 := by simpa [h₁Val, h₂Val] using h3
  have hz0 : zPoly.eval (ω ^ (0 : Fin (d + 2)).val) = 1 := by simpa using h1
  have hzL : zPoly.eval (ω ^ (Fin.last (d + 1) : Fin (d + 2)).val) = 1 := by simpa using h4
  have hstep : ∀ k : Fin (d + 1),
      zPoly.eval (ω ^ k.castSucc.val) * plookupNum fVal tVal β γ k =
        zPoly.eval (ω ^ k.succ.val) * plookupDen h₁Val h₂Val β γ k := fun k => by
    unfold plookupNum plookupDen
    dsimp only [fVal, tVal, h₁Val, h₂Val]
    have hk := h2 k
    simp only [Fin.val_castSucc] at hk ⊢
    linear_combination hk
  rw [← prod_plookupNum_eq_evalLHS, ← prod_plookupDen_eq_evalRHS_glue hoverlap]
  exact PolynomialIOP.prod_eq_of_grandProd_step
    (z := fun m : Fin (d + 2) => zPoly.eval (ω ^ m.val)) hz0 hzL hstep

/-- **Subgroup aggregation soundness**: if `PlookupSubgroupCheck` fails (at least one of the four
identities is not divisible by `X ^ (d + 2) - 1`), then the random-power linear combination
`plookupAggPoly` is divisible by `X ^ (d + 2) - 1` with probability at most `3 / |F|` over uniform
`v : F` (for any `ω : F`, with no primitive-root assumption). -/
theorem toOuterMeasure_plookupAgg_dvd_le [Fintype F] {d : ℕ} {ω β γ : F}
    {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hbad : ¬ PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {v : F | X ^ (d + 2) - 1 ∣
          plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly} ≤
      (3 : ℝ≥0∞) / Fintype.card F := by
  let p : Fin 4 → F[X] :=
    ![plookupIdentity₁ d ω zPoly,
      plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly,
      plookupIdentity₃ d ω h₁Poly h₂Poly,
      plookupIdentity₄ d ω zPoly]
  have hbad' : ∃ i : Fin 4, ¬ (X ^ (d + 2) - 1 ∣ p i) := by
    by_contra h
    push Not at h
    exact hbad ⟨h 0, h 1, h 2, h 3⟩
  have hset : {v : F | X ^ (d + 2) - 1 ∣
        plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly} =
      {v : F | X ^ (d + 2) - 1 ∣ ∑ i : Fin 4, C (v ^ i.val) * p i} := by
    ext v
    have heq : ∑ i : Fin 4, C (v ^ i.val) * p i =
        plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly := by
      simp [Fin.sum_univ_four, p, plookupAggPoly]
    simp only [Set.mem_ofPred_eq, heq]
  rw [hset]
  simpa only [Nat.cast_ofNat] using
    PMF.toOuterMeasure_uniformOfFintype_dvd_sum_pow_le (g := X ^ (d + 2) - 1) p hbad'

/-- **Subgroup quotient-check soundness at a random point `ζ : F`**: if `X ^ (d + 2) - 1` does not
divide `plookupAggPoly`, then for any witness polynomials of degree at most `D` (`d + 1 ≤ D`) and
any claimed quotient `qPoly` with `qPoly.natDegree + (d + 2) ≤ 3 * D + 1`, the evaluation check
`plookupAggPoly(ζ) = qPoly(ζ) * (ζ ^ (d + 2) - 1)` holds on uniform `ζ : F` with probability at
most `(3 * D + 1) / |F|` (`(3 * d + 4) / |F|` at the honest degree `D = d + 1`). -/
theorem toOuterMeasure_plookupQuot_eval_eq_le [Fintype F] {d D : ℕ}
    {ω β γ v : F} {fPoly tPoly h₁Poly h₂Poly zPoly qPoly : F[X]}
    (hndvd : ¬ (X ^ (d + 2) - 1 ∣ plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly))
    (hD : d + 1 ≤ D) (hf : fPoly.natDegree ≤ D) (ht : tPoly.natDegree ≤ D)
    (hh₁ : h₁Poly.natDegree ≤ D) (hh₂ : h₂Poly.natDegree ≤ D)
    (hz : zPoly.natDegree ≤ D) (hq : qPoly.natDegree + (d + 2) ≤ 3 * D + 1) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {ζ : F | (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
          qPoly.eval ζ * (ζ ^ (d + 2) - 1)} ≤
      ((3 * D + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hne : plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly ≠
      qPoly * (X ^ (d + 2) - 1) := fun h => hndvd ⟨qPoly, by rw [h, mul_comm]⟩
  have hdegL : (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ 3 * D + 1 :=
    natDegree_plookupAggPoly_le β γ v hD hf ht hh₁ hh₂ hz
  have hdegR : (qPoly * (X ^ (d + 2) - 1)).natDegree ≤ 3 * D + 1 := by
    have hvan : (X ^ (d + 2) - (1 : F[X])).natDegree = d + 2 := natDegree_X_pow_sub_one d
    exact natDegree_mul_le.trans (by omega)
  exact PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
    (p := plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly)
    (q := qPoly * (X ^ (d + 2) - 1)) (d := 3 * D + 1) hne hdegL hdegR
    (S := {ζ : F | (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
      qPoly.eval ζ * (ζ ^ (d + 2) - 1)})
    fun ζ hζ => by simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using hζ

/-- **Plookup subgroup polynomial IOP soundness**: fix witness, table and merged-half polynomials
`(fPoly, tPoly, h₁Poly, h₂Poly)` of degree at most `D` (`d + 1 ≤ D`) such that some subgroup
evaluation `fPoly(ω ^ i)`, `i : Fin (d + 1)`, is not among the table values `tPoly(ω ^ k)`,
`k : Fin (d + 2)`. Then for all adaptive prover strategies `zStrat β γ` (degree at most `D`) and
`qStrat β γ v` (`natDegree + (d + 2) ≤ 3 * D + 1`), the quotient identity
`plookupAggPoly(ζ) = qStrat(ζ) * (ζ ^ (d + 2) - 1)` holds over uniform challenges
`ch : PolynomialIOP.GrandProdChallenges F` (with aggregation challenge `v = ch.α`) with probability
at most `(4 * d + 3 * D + 8) / |F|` (`(7 * d + 11) / |F|` at the honest degree `D = d + 1`):
`(4 * d + 4) / |F|` from `toOuterMeasure_plookupEval_eq_le`, `3 / |F|` from
`toOuterMeasure_plookupAgg_dvd_le` and `(3 * D + 1) / |F|` from
`toOuterMeasure_plookupQuot_eval_eq_le`. -/
theorem plookupIOP_sound_le [Fintype F] {d D : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    (hD : d + 1 ≤ D) {fPoly tPoly h₁Poly h₂Poly : F[X]}
    (hf : fPoly.natDegree ≤ D) (ht : tPoly.natDegree ≤ D)
    (hh₁ : h₁Poly.natDegree ≤ D) (hh₂ : h₂Poly.natDegree ≤ D)
    (zStrat : F → F → F[X]) (hz : ∀ β γ, (zStrat β γ).natDegree ≤ D)
    (qStrat : F → F → F → F[X])
    (hq : ∀ β γ v, (qStrat β γ v).natDegree + (d + 2) ≤ 3 * D + 1)
    (hbad : ∃ i : Fin (d + 1),
      fPoly.eval (ω ^ i.val) ∉ Set.range fun k : Fin (d + 2) => tPoly.eval (ω ^ k.val)) :
    (PMF.uniformOfFintype (PolynomialIOP.GrandProdChallenges F)).toOuterMeasure
        {ch | (plookupAggPoly d ω ch.β ch.γ ch.α fPoly tPoly h₁Poly h₂Poly
            (zStrat ch.β ch.γ)).eval ch.ζ =
          (qStrat ch.β ch.γ ch.α).eval ch.ζ * (ch.ζ ^ (d + 2) - 1)} ≤
      ((4 * d + 3 * D + 8 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  let fVal : Fin (d + 1) → F := fun k => fPoly.eval (ω ^ k.val)
  let tVal : Fin (d + 2) → F := fun k => tPoly.eval (ω ^ k.val)
  let s : Fin ((d + 1) + d + 2) → F :=
    plookupGlueS (fun k => h₁Poly.eval (ω ^ k.val)) fun k => h₂Poly.eval (ω ^ k.val)
  refine (PMF.toOuterMeasure_uniformOfFintype_cond_le
    (PolynomialIOP.GrandProdChallenges.equivProd F)
    (fun p => plookupEvalLHS fVal tVal p.1 p.2 ≠ plookupEvalRHS s p.1 p.2) _
    (p_top := ((2 * (d + 1 + d + 1) : ℕ) : ℝ≥0∞) / Fintype.card F)
    (p_bot := ((3 * D + 4 : ℕ) : ℝ≥0∞) / Fintype.card F)
    (by simpa only [not_not] using toOuterMeasure_plookupEval_eq_le hbad s) ?_).trans ?_
  · rintro ⟨β, γ⟩ hne
    have hchk : ¬ PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly (zStrat β γ) :=
      fun h => hne (plookupIOP_evalEq_of_subgroupCheck hω h)
    refine (PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl (F × F))
      (fun v => ¬ (X ^ (d + 2) - 1 ∣
        plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly (zStrat β γ))) _
      (p_top := (3 : ℝ≥0∞) / Fintype.card F)
      (p_bot := ((3 * D + 1 : ℕ) : ℝ≥0∞) / Fintype.card F)
      (by simpa only [not_not] using toOuterMeasure_plookupAgg_dvd_le hchk)
      fun v hndvd => toOuterMeasure_plookupQuot_eval_eq_le hndvd hD hf ht hh₁ hh₂ (hz β γ)
        (hq β γ v)).trans ?_
    rw [← ENNReal.add_div, ← Nat.cast_ofNat (n := 3), ← Nat.cast_add, add_comm 3]
  · rw [← ENNReal.add_div, ← Nat.cast_add,
      show 2 * (d + 1 + d + 1) + (3 * D + 4) = 4 * d + 3 * D + 8 by omega]

end SubgroupIOP

end Cslib.Crypto.Protocols.Plookup
