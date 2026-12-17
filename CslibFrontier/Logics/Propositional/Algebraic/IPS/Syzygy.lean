/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Noetherian.Defs
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# IPS syzygy cosets, zero-certificate ideals, geometric IPS, and greedy `VNP` certificates

This module formalizes the algebraic-geometric certificate characterizations and the
`VNP`-certificate construction of Grochow and Pitassi [GrochowPitassi2018], reusing the canonical
`Cslib.Logic.PL.IPS` circuit certificates (`CslibFrontier.Logics.Propositional.Algebraic.IPS`), the
linear-in-axioms `IPS_LIN` predicates
(`CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus`),
`Cslib.BitString.indicatorPoly`, and `Cslib.Circuits.Arithmetic.{VP, VNP}`.

1. **Multiplier-tuple characterization of Hilbert-like `IPS` (`IPS_LIN`)** [GrochowPitassi2018]:
   `linearLift` and `linearCoeff` give a bijection between polynomials satisfying
   `IsLinearInAxioms` and multiplier tuples `G : Fin m → MvPolynomial V R`
   (`linearCoeff_linearLift`, `linearLift_linearCoeff`, `isLinearInAxioms_iff_exists_linearLift`),
   identifying `IsLinearProof F C q` with
   `IsLinearInAxioms C.poly ∧ NS.IsProof F (linearCoeff C.poly) q` (`isLinearProof_iff_ns`),
   together with explicit `ComputedWithin` node-size transfers
   (`computedWithin_linearCoeff` of factor `5`, `computedWithin_linearLift` of size
   `m * (s + 3) + 1`).
2. **Syzygy module and coset theorem** [GrochowPitassi2018]:
   `syzygySubmodule F` is the `MvPolynomial V R`-submodule of homogeneous solutions
   `∑ i, F.get i * G i = 0`. Given any base certificate `NS.IsProof F G₀ q`, every solution differs
   from `G₀` by a syzygy (`ns_isProof_iff_sub_mem_syzygySubmodule`,
   `setOf_ns_isProof_eq_coset`, `isLinearProof_iff_sub_mem_syzygySubmodule`). When `R` is
   Noetherian and `V` is finite, `syzygySubmodule F` is finitely generated (`syzygySubmodule_fg`).
   This yields the coset circuit-size characterization `refutableInLinearSize_iff_exists_syzygy`
   and coordinate-wise lower-bound transfer `not_refutableInLinearSize_of_forall_syzygy_coord`.
3. **General `IPS` zero-certificate ideal and coset theorem** [GrochowPitassi2018]:
   `zeroCertificateIdeal F` is the ideal of polynomials with `substZero P = 0` and
   `substAxioms F P = 0`. It equals `placeholderIdeal V R F.length ⊓ axiomRelationIdeal F`
   (`zeroCertificateIdeal_eq_inf`), characterizes all `IPS` proofs as a coset
   (`isProof_iff_sub_mem_zeroCertificateIdeal`, `isProof_iff_mem_ideals`), is finitely generated
   when `R` is Noetherian and `V` is finite (`zeroCertificateIdeal_fg`), respects the `1 - P`
   involution (`one_sub_refutationPoly_iff`), and yields the coset size equivalence
   `refutableInSize_iff_exists_zeroCertificate`.
4. **Geometric `IPS` certificates and elimination-ideal cosets** [GrochowPitassi2018]:
   an `x`-free polynomial `P : MvPolynomial (Fin F.length) R` with `eval 0 P = 1` and
   `aeval F.get P = 0` (`IsGeometricRefutationPoly`) certifies unsatisfiability over nontrivial
   commutative rings (`IsGeometricRefutationPoly.not_exists_common_zero`), is closed under
   multiplication (`IsGeometricRefutationPoly.mul`), and embeds into general `IPS` via
   `1 - rename Sum.inr P` at additive cost `4` (`RefutableInSize.of_geometricallyRefutableInSize`).
   The polynomial-relation ideal `geometricSyzygyIdeal F` and zero-certificate ideal
   `geometricZeroCertificateIdeal F` equal the contractions along `rename Sum.inr` of
   `axiomRelationIdeal F` and `zeroCertificateIdeal F`, are finitely generated over any Noetherian
   ring `R` (without requiring `Finite V`), and give the geometric coset equivalence
   `geometricallyRefutableInSize_iff_exists_geometricZeroCertificate`.
5. **Grochow–Pitassi greedy Boolean-cube `VNP` certificate and `VP ≠ VNP` implication**
   [GrochowPitassi2018]:
   the Boolean-cube partition of unity `∑ e : V → Bool, indicatorPoly e = 1`
   (`sum_indicatorPoly_eq_one`), clause-complement divisibility equivalence
   (`toBoolPoly_dvd_indicatorPoly_iff`) for duplicate-free clauses (`c.Nodup`, matching the
   source's set-of-literals encoding where each variable occurs at most once in a falsified
   clause), general and greedy clause-partition `IPS_LIN` refutations of unsatisfiable
   duplicate-free CNFs over any commutative ring `R` **without** Boolean axioms `boolAxioms V R`
   (`ns_isProof_partitionMultiplier`, `ns_isProof_greedyMultiplier`,
   `substAxioms_greedyCertificatePoly_eq_one`), explicit polynomial degree and `ComputedWithin`
   node-size bounds on the formal Boolean-cube summand `greedySummandPoly`, membership of
   polynomial-size duplicate-free CNF certificate families in `Cslib.Circuits.Arithmetic.VNP R`
   (`CNF.greedyCertificateFamily_mem_VNP`), and the resulting implication that superpolynomial
   `IPS_LIN` (or `IPS`) lower bounds on any polynomial-size family of unsatisfiable duplicate-free
   CNFs imply `VNP R ≠ VP R` (`CNF.exists_poly_refutableInLinearSize_of_VNP_subset_VP`,
   `CNF.VNP_ne_VP_of_superpoly_ips_linear_lb`).

**Scope note:** `Cslib.Circuits.Arithmetic.VP` and `VNP` allow arbitrary constants from the ground
ring `R` (non-uniform circuits over `arithSignature R`), so the `VNP` membership and `VP ≠ VNP`
implications formalize the standard `VNP_R` / `VP_R` statement of [GrochowPitassi2018] rather than
the constant-free `VNP^0_R` / `VP^0_R` variant.

## Main definitions

* `Cslib.Logic.PL.IPS.linearLift`, `Cslib.Logic.PL.IPS.linearCoeff`: correspondence between
  multiplier tuples `Fin m → MvPolynomial V R` and `IsLinearInAxioms` polynomials.
* `Cslib.Logic.PL.IPS.syzygySubmodule`: the `MvPolynomial V R`-submodule of syzygies of `F`.
* `Cslib.Logic.PL.IPS.placeholderIdeal`, `Cslib.Logic.PL.IPS.axiomRelationIdeal`,
  `Cslib.Logic.PL.IPS.zeroCertificateIdeal`: ideals governing general `IPS` certificates.
* `Cslib.Logic.PL.IPS.IsGeometricRefutationPoly`,
  `Cslib.Logic.PL.IPS.GeometricallyRefutableInSize`,
  `Cslib.Logic.PL.IPS.geometricSyzygyIdeal`,
  `Cslib.Logic.PL.IPS.geometricZeroCertificateIdeal`: geometric `IPS` certificates and
  elimination ideals.
* `Cslib.Logic.PL.IPS.clauseComplementPoly`, `Cslib.Logic.PL.IPS.partitionMultiplier`,
  `Cslib.Logic.PL.IPS.greedyIndicator`, `Cslib.Logic.PL.IPS.greedyMultiplier`,
  `Cslib.Logic.PL.IPS.greedyCertificatePoly`, `Cslib.Logic.PL.IPS.greedySummandPoly`,
  `Cslib.Logic.PL.CNF.greedyCertificateFamily`: Grochow–Pitassi Boolean-cube `VNP` certificate
  construction.

## Main results

* `Cslib.Logic.PL.IPS.linearCoeff_linearLift`, `Cslib.Logic.PL.IPS.linearLift_linearCoeff`,
  `Cslib.Logic.PL.IPS.isLinearProof_iff_ns`, `Cslib.Logic.PL.IPS.computedWithin_linearCoeff`,
  `Cslib.Logic.PL.IPS.computedWithin_linearLift`.
* `Cslib.Logic.PL.IPS.ns_isProof_iff_sub_mem_syzygySubmodule`,
  `Cslib.Logic.PL.IPS.setOf_ns_isProof_eq_coset`,
  `Cslib.Logic.PL.IPS.syzygySubmodule_fg`,
  `Cslib.Logic.PL.IPS.refutableInLinearSize_iff_exists_syzygy`,
  `Cslib.Logic.PL.IPS.not_refutableInLinearSize_of_forall_syzygy_coord`.
* `Cslib.Logic.PL.IPS.zeroCertificateIdeal_eq_inf`,
  `Cslib.Logic.PL.IPS.isProof_iff_mem_ideals`,
  `Cslib.Logic.PL.IPS.isProof_iff_sub_mem_zeroCertificateIdeal`,
  `Cslib.Logic.PL.IPS.zeroCertificateIdeal_fg`,
  `Cslib.Logic.PL.IPS.refutableInSize_iff_exists_zeroCertificate`.
* `Cslib.Logic.PL.IPS.IsGeometricRefutationPoly.not_exists_common_zero`,
  `Cslib.Logic.PL.IPS.RefutableInSize.of_geometricallyRefutableInSize`,
  `Cslib.Logic.PL.IPS.comap_rename_inr_axiomRelationIdeal`,
  `Cslib.Logic.PL.IPS.comap_rename_inr_zeroCertificateIdeal`,
  `Cslib.Logic.PL.IPS.geometricZeroCertificateIdeal_fg`,
  `Cslib.Logic.PL.IPS.geometricallyRefutableInSize_iff_exists_geometricZeroCertificate`.
* `Cslib.Logic.PL.IPS.sum_indicatorPoly_eq_one`,
  `Cslib.Logic.PL.IPS.toBoolPoly_dvd_indicatorPoly_iff`,
  `Cslib.Logic.PL.IPS.ns_isProof_partitionMultiplier`,
  `Cslib.Logic.PL.IPS.ns_isProof_greedyMultiplier`,
  `Cslib.Logic.PL.IPS.substAxioms_greedyCertificatePoly_eq_one`,
  `Cslib.Logic.PL.IPS.sum_eval_greedySummandPoly`,
  `Cslib.Logic.PL.CNF.greedyCertificateFamily_mem_VNP`,
  `Cslib.Logic.PL.CNF.exists_poly_refutableInLinearSize_of_VNP_subset_VP`,
  `Cslib.Logic.PL.CNF.VNP_ne_VP_of_superpoly_ips_linear_lb`.

## References

* [J. A. Grochow, T. Pitassi, *Circuit Complexity, Proof Complexity, and Polynomial Identity
  Testing: The Ideal Proof System*][GrochowPitassi2018]
-/

public section

universe u

namespace Cslib.Logic.PL

open MvPolynomial Cslib.BitString Cslib.Circuits Cslib.Circuits.Arithmetic
  Cslib.Logic.PL.Algebraic

namespace IPS

/-! ### 1. Multiplier-tuple characterization of Hilbert-like `IPS` (`IPS_LIN`) -/

section LinearTuple

variable {V : Type*} {R : Type u} [CommSemiring R]

/-- Lift a multiplier tuple `G : Fin m → MvPolynomial V R` to the Hilbert-like (`IPS_LIN`)
polynomial `∑ i, G i (x) * yᵢ` in `MvPolynomial (V ⊕ Fin m) R` [GrochowPitassi2018]. -/
@[expose] noncomputable def linearLift {m : ℕ} (G : Fin m → MvPolynomial V R) :
    MvPolynomial (V ⊕ Fin m) R :=
  ∑ i : Fin m, rename Sum.inl (G i) * X (Sum.inr i)

/-- Extract the `i`-th axiom multiplier `P(x, 0, …, 1, …, 0)` by setting placeholder `i` to `1` and
all other placeholders to `0` [GrochowPitassi2018]. -/
@[expose] noncomputable def linearCoeff {m : ℕ} (P : MvPolynomial (V ⊕ Fin m) R) (i : Fin m) :
    MvPolynomial V R :=
  aeval (Sum.elim X (Pi.single i 1)) P

/-- Every `linearLift G` is linear in the axiom placeholders. -/
theorem isLinearInAxioms_linearLift {m : ℕ} (G : Fin m → MvPolynomial V R) :
    IsLinearInAxioms (linearLift G) := by
  unfold linearLift
  refine Finset.sum_induction _ _ (fun _ _ hp hq => hp.add hq) isLinearInAxioms_zero ?_
  intro i _
  exact (isLinearInAxioms_X_inr i).rename_inl_mul (G i)

/-- Extracting the `i`-th multiplier of `linearLift G` recovers `G i`. -/
@[simp] theorem linearCoeff_linearLift {m : ℕ} (G : Fin m → MvPolynomial V R) (i : Fin m) :
    linearCoeff (linearLift G) i = G i := by
  simp only [linearCoeff, linearLift, map_sum, map_mul, aeval_rename, Function.comp_def,
    Sum.elim_inl, aeval_X_left_apply, aeval_X, Sum.elim_inr, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- `linearLift` is injective on multiplier tuples. -/
theorem linearLift_injective {m : ℕ} :
    Function.Injective (linearLift (V := V) (R := R) (m := m)) :=
  fun G₁ G₂ h => funext fun i => by
    rw [← linearCoeff_linearLift G₁ i, h, linearCoeff_linearLift]

private theorem exists_unique_inr_of_sum_eq_one {m : ℕ} {d : (V ⊕ Fin m) →₀ ℕ}
    (hsum : (∑ i : Fin m, d (Sum.inr i)) = 1) :
    ∃ i₀ : Fin m, d (Sum.inr i₀) = 1 ∧ ∀ j : Fin m, j ≠ i₀ → d (Sum.inr j) = 0 := by
  have hex : ∃ i₀ : Fin m, d (Sum.inr i₀) ≠ 0 := by
    by_contra! hall
    have hz : (∑ i : Fin m, d (Sum.inr i)) = 0 := Finset.sum_eq_zero fun i _ => hall i
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hle : d (Sum.inr i₀) ≤ ∑ i : Fin m, d (Sum.inr i) :=
    Finset.single_le_sum (f := fun i : Fin m => d (Sum.inr i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  have heq1 : d (Sum.inr i₀) = 1 := by omega
  refine ⟨i₀, heq1, fun j hj => ?_⟩
  have hpair : d (Sum.inr i₀) + d (Sum.inr j) ≤ ∑ i : Fin m, d (Sum.inr i) := by
    have hsub : ({i₀, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hle' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : Fin m => d (Sum.inr i)) hsub
      fun _ _ _ => Nat.zero_le _
    rwa [Finset.sum_pair hj.symm] at hle'
  omega

/-- Every polynomial linear in the axiom placeholders equals `linearLift (linearCoeff P)`
[GrochowPitassi2018]. -/
theorem linearLift_linearCoeff {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R} (hP : IsLinearInAxioms P) :
    linearLift (linearCoeff P) = P := by
  classical
  conv_rhs => rw [P.as_sum]
  rw [linearLift]
  have hsum_comm :
      (∑ i : Fin m, rename Sum.inl (linearCoeff P i) * X (Sum.inr i)) =
        ∑ d ∈ P.support, ∑ i : Fin m,
          rename Sum.inl (aeval (Sum.elim X (Pi.single i 1)) (monomial d (P.coeff d))) *
            X (Sum.inr i) := by
    calc (∑ i : Fin m, rename Sum.inl (linearCoeff P i) * X (Sum.inr i))
        = ∑ i : Fin m, ∑ d ∈ P.support,
            rename Sum.inl (aeval (Sum.elim X (Pi.single i 1)) (monomial d (P.coeff d))) *
              X (Sum.inr i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [P.as_sum]
          simp only [linearCoeff, map_sum, Finset.sum_mul]
      _ = _ := Finset.sum_comm
  rw [hsum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨i₀, hi₀, hother⟩ := exists_unique_inr_of_sum_eq_one (hP d hd)
  let dx : V →₀ ℕ := d.comapDomain Sum.inl Sum.inl_injective.injOn
  have hd_eq : d = dx.mapDomain Sum.inl + Finsupp.single (Sum.inr i₀) 1 := by
    ext u
    cases u with
    | inl v =>
      simp only [add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, dx,
        Finsupp.comapDomain_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero]
    | inr j =>
      have hmap0 : dx.mapDomain Sum.inl (Sum.inr j) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨v, hv⟩
        cases hv
      rw [add_apply, hmap0, zero_add, Finsupp.single_apply]
      split_ifs with hji
      · cases hji
        exact hi₀
      · exact hother j (fun h => hji (congrArg Sum.inr h))
  have hmon : monomial d (P.coeff d) =
      rename Sum.inl (monomial dx (P.coeff d)) * X (Sum.inr i₀) := by
    rw [rename_monomial, X, MvPolynomial.monomial_mul_monomial, mul_one, ← hd_eq]
  rw [hmon]
  refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
  · intro j _ hj
    simp only [map_mul, aeval_rename, Function.comp_def, Sum.elim_inl, aeval_X_left_apply,
      aeval_X, Sum.elim_inr, Pi.single_eq_of_ne hj.symm, mul_zero, map_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem
  · simp only [map_mul, aeval_rename, Function.comp_def, Sum.elim_inl, aeval_X_left_apply,
      aeval_X, Sum.elim_inr, Pi.single_eq_same, mul_one]

/-- A polynomial is linear in the axiom placeholders iff it is `linearLift G` for some multiplier
tuple `G`. -/
theorem isLinearInAxioms_iff_exists_linearLift {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R} :
    IsLinearInAxioms P ↔ ∃ G : Fin m → MvPolynomial V R, linearLift G = P :=
  ⟨fun hP => ⟨linearCoeff P, linearLift_linearCoeff hP⟩,
    fun ⟨G, hG⟩ => hG ▸ isLinearInAxioms_linearLift G⟩

/-- Setting all placeholders to `0` annihilates `linearLift G`. -/
@[simp] theorem substZero_linearLift {m : ℕ} (G : Fin m → MvPolynomial V R) :
    substZero (linearLift G) = 0 :=
  (isLinearInAxioms_linearLift G).substZero_eq_zero

/-- Substituting the axiom polynomials `F` into `linearLift G` yields the Nullstellensatz
combination `∑ i, F.get i * G i`. -/
@[simp] theorem substAxioms_linearLift (F : List (MvPolynomial V R))
    (G : Fin F.length → MvPolynomial V R) :
    substAxioms F (linearLift G) = ∑ i : Fin F.length, F.get i * G i := by
  simp only [substAxioms, linearLift, map_sum, map_mul, aeval_rename, Function.comp_def,
    Sum.elim_inl, aeval_X_left_apply, aeval_X, Sum.elim_inr]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **Multiplier-tuple characterization of Hilbert-like `IPS` (`IPS_LIN`)** [GrochowPitassi2018]:
a certificate `C` is a linear `IPS` proof of `q` from `F` iff `C.poly` is linear in the axiom
placeholders and its extracted multiplier tuple `linearCoeff C.poly` is a Nullstellensatz proof
`NS.IsProof F (linearCoeff C.poly) q`. -/
theorem isLinearProof_iff_ns {F : List (MvPolynomial V R)} {C : Certificate V R F.length}
    {q : MvPolynomial V R} :
    IsLinearProof F C q ↔ IsLinearInAxioms C.poly ∧ NS.IsProof F (linearCoeff C.poly) q := by
  constructor
  · rintro ⟨⟨_, hsub⟩, hlin⟩
    refine ⟨hlin, ?_⟩
    rw [NS.IsProof, ← substAxioms_linearLift, linearLift_linearCoeff hlin]
    exact hsub
  · rintro ⟨hlin, hns⟩
    refine ⟨⟨hlin.substZero_eq_zero, ?_⟩, hlin⟩
    rw [← linearLift_linearCoeff hlin, substAxioms_linearLift]
    exact hns

/-- Extracting any single multiplier `linearCoeff P i` from a circuit of size `s` is a projection
(hence an affine projection) and therefore costs at most `5 * s` nodes [GrochowPitassi2018]. -/
theorem computedWithin_linearCoeff {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R} {s : ℕ}
    (hP : ComputedWithin P s) (i : Fin m) :
    ComputedWithin (linearCoeff P i) (5 * s) := by
  refine hP.of_isAffineProjection (IsProjection.isAffineProjection
    ⟨Sum.elim Sum.inl (fun j => Sum.inr ((Pi.single i (1 : R) : Fin m → R) j)), ?_⟩)
  change aeval _ P = aeval (Sum.elim X (Pi.single i 1)) P
  congr 1
  congr 1
  funext u
  cases u with
  | inl v => rfl
  | inr j =>
    simp only [Sum.elim_inr, Pi.single_apply]
    split_ifs <;> simp

/-- Lifting `m` multipliers each computed within `s` nodes produces a circuit for `linearLift G`
within `m * (s + 3) + 1` nodes [GrochowPitassi2018]. -/
theorem computedWithin_linearLift {m : ℕ} {G : Fin m → MvPolynomial V R} {s : ℕ}
    (hG : ∀ i, ComputedWithin (G i) s) :
    ComputedWithin (linearLift G) (m * (s + 3) + 1) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ComputedWithin (rename (Sum.inl : V → V ⊕ Fin m) (G i) * X (Sum.inr i)) (s + 2) :=
    fun i _ => ((hG i).rename Sum.inl).mul (computedWithin_X (Sum.inr i))
  exact (ComputedWithin.sum Finset.univ hterm).mono
    (le_of_eq (by simp only [Finset.card_univ, Fintype.card_fin]))

/-- Appending extra unused axioms to `F` preserves `RefutableInLinearSize` without increasing the
circuit size budget. -/
theorem RefutableInLinearSize.append_right {F G : List (MvPolynomial V R)} {s : ℕ}
    (h : RefutableInLinearSize F s) : RefutableInLinearSize (F ++ G) s := by
  obtain ⟨cert, ⟨⟨_, hsub⟩, hlin⟩, hsize⟩ := h
  let emb : Fin F.length → Fin (F ++ G).length :=
    fun i => ⟨i.val, by simp only [List.length_append]; omega⟩
  let mapVar : V ⊕ Fin F.length → V ⊕ Fin (F ++ G).length := Sum.map id emb
  let cert' : Certificate V R (F ++ G).length :=
    ⟨cert.inputCount, mapVar ∘ cert.wireVar, cert.circuit⟩
  have hpoly : cert'.poly = rename mapVar cert.poly := by
    simp only [Certificate.poly, cert', rename_rename]
  have hlin' : IsLinearInAxioms cert'.poly := by
    rw [hpoly, ← linearLift_linearCoeff hlin, linearLift, map_sum]
    refine Finset.sum_induction _ _ (fun _ _ hp hq => hp.add hq) isLinearInAxioms_zero ?_
    intro i _
    rw [map_mul, rename_rename, rename_X]
    exact (isLinearInAxioms_X_inr (emb i)).rename_inl_mul (linearCoeff cert.poly i)
  refine ⟨cert', ⟨⟨hlin'.substZero_eq_zero, ?_⟩, hlin'⟩, hsize⟩
  rw [hpoly, substAxioms, aeval_rename]
  have hcomp : Sum.elim X (F ++ G).get ∘ mapVar = Sum.elim X F.get := by
    funext u
    cases u with
    | inl v => rfl
    | inr i =>
      simp only [Function.comp_apply, mapVar, Sum.map_inr, Sum.elim_inr, emb]
      exact List.getElem_append_left i.isLt
  rw [hcomp]
  exact hsub

end LinearTuple

/-! ### 2. Syzygy module and coset theorem -/

section SyzygyModule

variable {V : Type*} {R : Type u} [CommRing R]

private noncomputable def evalAxiomsLinearMap (F : List (MvPolynomial V R)) :
    (Fin F.length → MvPolynomial V R) →ₗ[MvPolynomial V R] MvPolynomial V R where
  toFun G := ∑ i : Fin F.length, F.get i * G i
  map_add' G₁ G₂ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' p G := by
    sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- The **`MvPolynomial V R`-submodule of syzygies** of `F`: all multiplier tuples
`G : Fin F.length → MvPolynomial V R` satisfying the homogeneous linear equation
`∑ i, F.get i * G i = 0` [GrochowPitassi2018]. -/
noncomputable def syzygySubmodule (F : List (MvPolynomial V R)) :
    Submodule (MvPolynomial V R) (Fin F.length → MvPolynomial V R) :=
  LinearMap.ker (evalAxiomsLinearMap F)

/-- Membership in `syzygySubmodule F` is the homogeneous identity `∑ i, F.get i * G i = 0`. -/
@[simp] theorem mem_syzygySubmodule_iff {F : List (MvPolynomial V R)}
    {G : Fin F.length → MvPolynomial V R} :
    G ∈ syzygySubmodule F ↔ (∑ i : Fin F.length, F.get i * G i) = 0 :=
  Iff.rfl

/-- **Syzygy coset characterization of Nullstellensatz / Hilbert-like multipliers**
[GrochowPitassi2018]: given a base proof `NS.IsProof F G₀ q`, a tuple `G` proves `q` from `F` iff
`G - G₀ ∈ syzygySubmodule F`. -/
theorem ns_isProof_iff_sub_mem_syzygySubmodule {F : List (MvPolynomial V R)}
    {G₀ G : Fin F.length → MvPolynomial V R} {q : MvPolynomial V R}
    (h₀ : NS.IsProof F G₀ q) :
    NS.IsProof F G q ↔ G - G₀ ∈ syzygySubmodule F := by
  rw [NS.IsProof] at h₀ ⊢
  simp only [mem_syzygySubmodule_iff, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h₀,
    sub_eq_zero]

/-- Set-level affine coset form of `ns_isProof_iff_sub_mem_syzygySubmodule`. -/
theorem setOf_ns_isProof_eq_coset {F : List (MvPolynomial V R)}
    {G₀ : Fin F.length → MvPolynomial V R} {q : MvPolynomial V R} (h₀ : NS.IsProof F G₀ q) :
    {G | NS.IsProof F G q} =
      (fun S => G₀ + S) '' (syzygySubmodule F : Set (Fin F.length → MvPolynomial V R)) := by
  ext G
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe,
    ns_isProof_iff_sub_mem_syzygySubmodule h₀]
  constructor
  · intro hG
    exact ⟨G - G₀, hG, add_sub_cancel G₀ G⟩
  · rintro ⟨S, hS, rfl⟩
    simpa only [add_sub_cancel_left] using hS

/-- Certificate-level syzygy coset characterization of `IsLinearProof`. -/
theorem isLinearProof_iff_sub_mem_syzygySubmodule {F : List (MvPolynomial V R)}
    {G₀ : Fin F.length → MvPolynomial V R} {C : Certificate V R F.length} {q : MvPolynomial V R}
    (h₀ : NS.IsProof F G₀ q) :
    IsLinearProof F C q ↔
      IsLinearInAxioms C.poly ∧ linearCoeff C.poly - G₀ ∈ syzygySubmodule F := by
  rw [isLinearProof_iff_ns, ns_isProof_iff_sub_mem_syzygySubmodule h₀]

/-- **Finite generation of the syzygy module** [GrochowPitassi2018]: over any Noetherian
commutative ring `R` and finite variable type `V`, `MvPolynomial V R` is Noetherian by Hilbert's
Basis Theorem, so `syzygySubmodule F` is finitely generated. -/
theorem syzygySubmodule_fg [IsNoetherianRing R] [Finite V] (F : List (MvPolynomial V R)) :
    (syzygySubmodule F).FG :=
  IsNoetherian.noetherian (syzygySubmodule F)

/-- **Coset circuit-size characterization of `IPS_LIN`**: given any base refutation multiplier
`G₀` (`NS.IsProof F G₀ 1`), `F` has an `IPS_LIN` refutation of node size at most `s` iff some
element `G₀ + S` of the syzygy coset has `linearLift (G₀ + S)` computed within `s` nodes. -/
theorem refutableInLinearSize_iff_exists_syzygy {F : List (MvPolynomial V R)}
    {G₀ : Fin F.length → MvPolynomial V R} (h₀ : NS.IsProof F G₀ 1) (s : ℕ) :
    RefutableInLinearSize F s ↔
      ∃ S ∈ syzygySubmodule F, ComputedWithin (linearLift (G₀ + S)) s := by
  constructor
  · rintro ⟨C, hC, hCs⟩
    obtain ⟨hlin, hsub⟩ := (isLinearProof_iff_sub_mem_syzygySubmodule h₀).1 hC
    refine ⟨linearCoeff C.poly - G₀, hsub, ?_⟩
    rw [add_sub_cancel, linearLift_linearCoeff hlin]
    exact (exists_certificate_iff_computedWithin C.poly s).1 ⟨C, rfl, hCs⟩
  · rintro ⟨S, hS, hcw⟩
    obtain ⟨C, hCpoly, hCs⟩ := (exists_certificate_iff_computedWithin _ s).2 hcw
    refine ⟨C, (isLinearProof_iff_sub_mem_syzygySubmodule h₀).2 ?_, hCs⟩
    rw [hCpoly]
    have hcoeff : linearCoeff (linearLift (G₀ + S)) - G₀ = S := by
      funext i
      rw [Pi.sub_apply, linearCoeff_linearLift, Pi.add_apply, add_sub_cancel_left]
    rw [hcoeff]
    exact ⟨isLinearInAxioms_linearLift _, hS⟩

/-- **Coordinate-wise syzygy-coset lower-bound transfer**: if every element `G₀ + S` of the syzygy
coset has at least one multiplier coordinate requiring more than `5 * s` arithmetic circuit nodes,
then `F` has no `IPS_LIN` refutation of size at most `s`. -/
theorem not_refutableInLinearSize_of_forall_syzygy_coord {F : List (MvPolynomial V R)}
    {G₀ : Fin F.length → MvPolynomial V R} (h₀ : NS.IsProof F G₀ 1) {s : ℕ}
    (hlb : ∀ S ∈ syzygySubmodule F, ∃ i : Fin F.length, ¬ ComputedWithin ((G₀ + S) i) (5 * s)) :
    ¬ RefutableInLinearSize F s := by
  intro href
  obtain ⟨S, hS, hcw⟩ := (refutableInLinearSize_iff_exists_syzygy h₀ s).1 href
  obtain ⟨i, hi⟩ := hlb S hS
  have hci : ComputedWithin ((G₀ + S) i) (5 * s) := by
    simpa only [linearCoeff_linearLift] using computedWithin_linearCoeff hcw i
  exact hi hci

end SyzygyModule

/-! ### 3. General `IPS` zero-certificate ideal and coset theorem -/

section ZeroCertificateIdeal

variable {V : Type*} {R : Type u} [CommRing R]

/-- The ideal `⟨y₀, …, y_{m-1}⟩ ⊆ R[x, y]` generated by the axiom placeholders. -/
noncomputable def placeholderIdeal (V : Type*) (R : Type u) [CommRing R] (m : ℕ) :
    Ideal (MvPolynomial (V ⊕ Fin m) R) :=
  Ideal.span (Set.range fun i : Fin m => (X (Sum.inr i) : MvPolynomial (V ⊕ Fin m) R))

/-- The ideal `⟨y₀ - F₀(x), …, y_{m-1} - F_{m-1}(x)⟩ ⊆ R[x, y]` of axiom relations. -/
noncomputable def axiomRelationIdeal (F : List (MvPolynomial V R)) :
    Ideal (MvPolynomial (V ⊕ Fin F.length) R) :=
  Ideal.span (Set.range fun i : Fin F.length => X (Sum.inr i) - rename Sum.inl (F.get i))

/-- The **ideal of general `IPS` zero-certificates** of `F`: polynomials `P(x, y)` satisfying both
`P(x, 0) = 0` and `P(x, F(x)) = 0` [GrochowPitassi2018]. -/
noncomputable def zeroCertificateIdeal (F : List (MvPolynomial V R)) :
    Ideal (MvPolynomial (V ⊕ Fin F.length) R) :=
  RingHom.ker
      (aeval (Sum.elim X (0 : Fin F.length → MvPolynomial V R)) :
        MvPolynomial (V ⊕ Fin F.length) R →ₐ[R] MvPolynomial V R).toRingHom ⊓
    RingHom.ker
      (aeval (Sum.elim X F.get) :
        MvPolynomial (V ⊕ Fin F.length) R →ₐ[R] MvPolynomial V R).toRingHom

/-- Membership in `zeroCertificateIdeal F` is `substZero P = 0 ∧ substAxioms F P = 0`. -/
@[simp] theorem mem_zeroCertificateIdeal_iff {F : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin F.length) R} :
    P ∈ zeroCertificateIdeal F ↔ substZero P = 0 ∧ substAxioms F P = 0 :=
  Iff.rfl

private theorem sub_rename_aeval_mem {m : ℕ} (g : Fin m → MvPolynomial V R)
    (P : MvPolynomial (V ⊕ Fin m) R) :
    P - rename Sum.inl (aeval (Sum.elim X g) P) ∈
      Ideal.span (Set.range fun i : Fin m => X (Sum.inr i) - rename Sum.inl (g i)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, algebraMap_eq, rename_C, sub_self, Submodule.zero_mem]
  | add p q ihp ihq =>
    have heq :
        p + q - rename Sum.inl (aeval (Sum.elim X g) (p + q)) =
          (p - rename Sum.inl (aeval (Sum.elim X g) p)) +
            (q - rename Sum.inl (aeval (Sum.elim X g) q)) := by
      simp only [map_add]
      ring
    rw [heq]
    exact Submodule.add_mem _ ihp ihq
  | mul_X p u ih =>
    cases u with
    | inl v =>
      have heq :
          p * X (Sum.inl v) - rename Sum.inl (aeval (Sum.elim X g) (p * X (Sum.inl v))) =
            (p - rename Sum.inl (aeval (Sum.elim X g) p)) * X (Sum.inl v) := by
        simp only [map_mul, aeval_X, Sum.elim_inl, rename_X]
        ring
      rw [heq]
      exact Ideal.mul_mem_right _ _ ih
    | inr i =>
      have heq :
          p * X (Sum.inr i) - rename Sum.inl (aeval (Sum.elim X g) (p * X (Sum.inr i))) =
            (p - rename Sum.inl (aeval (Sum.elim X g) p)) * X (Sum.inr i) +
              rename Sum.inl (aeval (Sum.elim X g) p) * (X (Sum.inr i) - rename Sum.inl (g i)) := by
        simp only [map_mul, aeval_X, Sum.elim_inr]
        ring
      rw [heq]
      exact Submodule.add_mem _ (Ideal.mul_mem_right _ _ ih)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

private theorem mem_relationIdeal_iff {m : ℕ} (g : Fin m → MvPolynomial V R)
    {P : MvPolynomial (V ⊕ Fin m) R} :
    P ∈ Ideal.span (Set.range fun i : Fin m => X (Sum.inr i) - rename Sum.inl (g i)) ↔
      aeval (Sum.elim X g) P = 0 := by
  constructor
  · intro hP
    have hle : Ideal.span (Set.range fun i : Fin m => X (Sum.inr i) - rename Sum.inl (g i)) ≤
        RingHom.ker
          (aeval (Sum.elim X g) :
            MvPolynomial (V ⊕ Fin m) R →ₐ[R] MvPolynomial V R).toRingHom := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        map_sub, aeval_X, Sum.elim_inr, aeval_rename, Function.comp_def, Sum.elim_inl,
        aeval_X_left_apply, sub_self]
    exact hle hP
  · intro h0
    have hmem := sub_rename_aeval_mem g P
    rwa [h0, map_zero, sub_zero] at hmem

/-- `P` belongs to `placeholderIdeal V R m` iff `substZero P = 0`. -/
theorem mem_placeholderIdeal_iff {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R} :
    P ∈ placeholderIdeal V R m ↔ substZero P = 0 := by
  have heq : placeholderIdeal V R m =
      Ideal.span (Set.range fun i : Fin m =>
        X (Sum.inr i) - rename Sum.inl ((0 : Fin m → MvPolynomial V R) i)) := by
    simp only [placeholderIdeal, Pi.zero_apply, map_zero, sub_zero]
  rw [heq]
  exact mem_relationIdeal_iff (0 : Fin m → MvPolynomial V R)

/-- `P` belongs to `axiomRelationIdeal F` iff `substAxioms F P = 0`. -/
theorem mem_axiomRelationIdeal_iff {F : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin F.length) R} :
    P ∈ axiomRelationIdeal F ↔ substAxioms F P = 0 :=
  mem_relationIdeal_iff F.get

/-- **Ideal-intersection characterization of zero-certificates** [GrochowPitassi2018]:
`zeroCertificateIdeal F = ⟨y₀, …, y_{m-1}⟩ ∩ ⟨y₀ - F₀(x), …, y_{m-1} - F_{m-1}(x)⟩`. -/
theorem zeroCertificateIdeal_eq_inf (F : List (MvPolynomial V R)) :
    zeroCertificateIdeal F = placeholderIdeal V R F.length ⊓ axiomRelationIdeal F := by
  ext P
  simp only [mem_zeroCertificateIdeal_iff, Ideal.mem_inf, mem_placeholderIdeal_iff,
    mem_axiomRelationIdeal_iff]

/-- **Coset-intersection characterization of general `IPS` proofs** [GrochowPitassi2018]:
`IsProof F C q` iff `C.poly ∈ ⟨y⟩` and `C.poly - q(x) ∈ ⟨y - F(x)⟩` (for `q = 1`,
`C.poly ∈ ⟨y⟩ ∩ (1 + ⟨y - F(x)⟩)`). -/
theorem isProof_iff_mem_ideals {F : List (MvPolynomial V R)} {C : Certificate V R F.length}
    {q : MvPolynomial V R} :
    IsProof F C q ↔
      C.poly ∈ placeholderIdeal V R F.length ∧
        C.poly - rename Sum.inl q ∈ axiomRelationIdeal F := by
  simp only [IsProof, mem_placeholderIdeal_iff, mem_axiomRelationIdeal_iff, substAxioms, map_sub,
    aeval_rename, Function.comp_def, Sum.elim_inl, aeval_X_left_apply, sub_eq_zero]

/-- **Affine coset characterization of general `IPS` proofs** [GrochowPitassi2018]: given any base
proof polynomial `P₀` of `q`, `IsProof F C q` iff `C.poly - P₀ ∈ zeroCertificateIdeal F`. -/
theorem isProof_iff_sub_mem_zeroCertificateIdeal {F : List (MvPolynomial V R)}
    {P₀ : MvPolynomial (V ⊕ Fin F.length) R} {q : MvPolynomial V R}
    (h₀ : substZero P₀ = 0 ∧ substAxioms F P₀ = q) (C : Certificate V R F.length) :
    IsProof F C q ↔ C.poly - P₀ ∈ zeroCertificateIdeal F := by
  simp only [IsProof, mem_zeroCertificateIdeal_iff, substZero, substAxioms, map_sub, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans h₀.1.symm, h2.trans h₀.2.symm⟩,
    fun ⟨h1, h2⟩ => ⟨h1.trans h₀.1, h2.trans h₀.2⟩⟩

/-- **Finite generation of `zeroCertificateIdeal F`** [GrochowPitassi2018]: over any Noetherian
commutative ring `R` and finite variable type `V`, `zeroCertificateIdeal F` is finitely
generated. -/
theorem zeroCertificateIdeal_fg [IsNoetherianRing R] [Finite V] (F : List (MvPolynomial V R)) :
    (zeroCertificateIdeal F).FG := by
  cases nonempty_fintype V
  exact IsNoetherian.noetherian (zeroCertificateIdeal F)

/-- Compatibility between `syzygySubmodule` and `zeroCertificateIdeal`: `linearLift G` is a
zero-certificate iff `G` is a syzygy of `F`. -/
theorem linearLift_mem_zeroCertificateIdeal_iff {F : List (MvPolynomial V R)}
    {G : Fin F.length → MvPolynomial V R} :
    linearLift G ∈ zeroCertificateIdeal F ↔ G ∈ syzygySubmodule F := by
  simp only [mem_zeroCertificateIdeal_iff, substZero_linearLift, true_and, substAxioms_linearLift,
    mem_syzygySubmodule_iff]

/-- The `P ↦ 1 - P` involution between `IPS` refutation polynomials (`⟨y⟩ ∩ (1 + ⟨y - F(x)⟩)`) and
`(1 + ⟨y⟩) ∩ ⟨y - F(x)⟩` [GrochowPitassi2018]. -/
theorem one_sub_refutationPoly_iff {F : List (MvPolynomial V R)}
    {P : MvPolynomial (V ⊕ Fin F.length) R} :
    (substZero P = 0 ∧ substAxioms F P = 1) ↔
      (substZero (1 - P) = 1 ∧ substAxioms F (1 - P) = 0) := by
  simp only [substZero, substAxioms, map_sub, map_one, sub_eq_zero]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by rw [h0, sub_zero], h1.symm⟩
  · rintro ⟨h0, h1⟩
    rw [sub_eq_self] at h0
    exact ⟨h0, h1.symm⟩

/-- **Coset circuit-size characterization of general `IPS`**: given any base refutation polynomial
`P₀`, `F` is `IPS`-refutable within `s` nodes iff some `P₀ + Z` with `Z ∈ zeroCertificateIdeal F`
is computed within `s` nodes. -/
theorem refutableInSize_iff_exists_zeroCertificate {F : List (MvPolynomial V R)}
    {P₀ : MvPolynomial (V ⊕ Fin F.length) R}
    (h₀ : substZero P₀ = 0 ∧ substAxioms F P₀ = 1) (s : ℕ) :
    RefutableInSize F s ↔ ∃ Z ∈ zeroCertificateIdeal F, ComputedWithin (P₀ + Z) s := by
  constructor
  · rintro ⟨C, hC, hCs⟩
    refine ⟨C.poly - P₀, (isProof_iff_sub_mem_zeroCertificateIdeal h₀ C).1 hC, ?_⟩
    rw [add_sub_cancel]
    exact (exists_certificate_iff_computedWithin C.poly s).1 ⟨C, rfl, hCs⟩
  · rintro ⟨Z, hZ, hcw⟩
    obtain ⟨C, hCpoly, hCs⟩ := (exists_certificate_iff_computedWithin _ s).2 hcw
    refine ⟨C, (isProof_iff_sub_mem_zeroCertificateIdeal h₀ C).2 ?_, hCs⟩
    rwa [hCpoly, add_sub_cancel_left]

end ZeroCertificateIdeal

/-! ### 4. Geometric `IPS` certificates and elimination-ideal cosets -/

section GeometricIPS

variable {V : Type*} {R : Type u} [CommRing R]

/-- A **geometric `IPS` refutation polynomial** for `F` [GrochowPitassi2018]: an `x`-free
polynomial `P(y₀, …, y_{m-1}) ∈ R[y]` satisfying `P(0) = 1` and `P(F(x)) = 0` identically in
`R[x]`. -/
@[expose] def IsGeometricRefutationPoly (F : List (MvPolynomial V R))
    (P : MvPolynomial (Fin F.length) R) : Prop :=
  MvPolynomial.eval 0 P = 1 ∧ MvPolynomial.aeval F.get P = 0

/-- `F` has a geometric `IPS` refutation computed by an arithmetic circuit on `Fin F.length` inputs
within `s` nodes [GrochowPitassi2018]. -/
@[expose] def GeometricallyRefutableInSize (F : List (MvPolynomial V R)) (s : ℕ) : Prop :=
  ∃ P : MvPolynomial (Fin F.length) R, IsGeometricRefutationPoly F P ∧ ComputedWithin P s

private theorem eval_aeval_get (F : List (MvPolynomial V R)) (x : V → R)
    (P : MvPolynomial (Fin F.length) R) :
    MvPolynomial.eval x (MvPolynomial.aeval F.get P) =
      MvPolynomial.eval (fun i : Fin F.length => MvPolynomial.eval x (F.get i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

/-- **Soundness of geometric `IPS`** [GrochowPitassi2018]: over any nontrivial commutative ring, a
geometric refutation polynomial rules out common zeros of `F`. -/
theorem IsGeometricRefutationPoly.not_exists_common_zero [Nontrivial R]
    {F : List (MvPolynomial V R)} {P : MvPolynomial (Fin F.length) R}
    (h : IsGeometricRefutationPoly F P) :
    ¬ ∃ x : V → R, ∀ f ∈ F, MvPolynomial.eval x f = 0 := by
  rintro ⟨x, hx⟩
  have hev := congrArg (MvPolynomial.eval x) h.2
  rw [map_zero, eval_aeval_get] at hev
  have hzero : (fun i : Fin F.length => MvPolynomial.eval x (F.get i)) = 0 :=
    funext fun i => hx _ (List.get_mem F i)
  rw [hzero, h.1] at hev
  exact one_ne_zero hev

/-- Geometric `IPS` refutation polynomials are closed under multiplication [GrochowPitassi2018]. -/
theorem IsGeometricRefutationPoly.mul {F : List (MvPolynomial V R)}
    {P Q : MvPolynomial (Fin F.length) R}
    (hP : IsGeometricRefutationPoly F P) (hQ : IsGeometricRefutationPoly F Q) :
    IsGeometricRefutationPoly F (P * Q) :=
  ⟨by rw [map_mul, hP.1, hQ.1, mul_one], by rw [map_mul, hP.2, zero_mul]⟩

private theorem substZero_rename_inr {m : ℕ} (P : MvPolynomial (Fin m) R) :
    substZero (rename (Sum.inr : Fin m → V ⊕ Fin m) P) = C (MvPolynomial.eval 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [substZero]
  | add p q ihp ihq =>
    simp only [substZero, map_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | mul_X p i ih =>
    simp only [substZero, map_mul, rename_X, aeval_X, Sum.elim_inr, Pi.zero_apply, mul_zero,
      eval_X, map_zero]

private theorem substAxioms_rename_inr (F : List (MvPolynomial V R))
    (P : MvPolynomial (Fin F.length) R) :
    substAxioms F (rename Sum.inr P) = MvPolynomial.aeval F.get P := by
  simp only [substAxioms, aeval_rename, Function.comp_def, Sum.elim_inr]

/-- `P(y)` is a geometric `IPS` refutation polynomial iff `1 - P(y)` is an `x`-free general `IPS`
refutation polynomial [GrochowPitassi2018]. -/
theorem isGeometricRefutationPoly_iff_one_sub_rename_inr {F : List (MvPolynomial V R)}
    {P : MvPolynomial (Fin F.length) R} :
    IsGeometricRefutationPoly F P ↔
      substZero (1 - rename (Sum.inr : Fin F.length → V ⊕ Fin F.length) P) = 0 ∧
        substAxioms F (1 - rename (Sum.inr : Fin F.length → V ⊕ Fin F.length) P) = 1 := by
  simp only [IsGeometricRefutationPoly, substZero, substAxioms, map_sub, map_one]
  change (MvPolynomial.eval 0 P = 1 ∧ MvPolynomial.aeval F.get P = 0) ↔
    (1 - substZero (rename (Sum.inr : Fin F.length → V ⊕ Fin F.length) P) = 0 ∧
      1 - substAxioms F (rename (Sum.inr : Fin F.length → V ⊕ Fin F.length) P) = 1)
  rw [substZero_rename_inr, substAxioms_rename_inr, sub_eq_zero, ← C_1]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1], by rw [h2, sub_zero]⟩
  · rintro ⟨h1, h2⟩
    rw [sub_eq_self] at h2
    exact ⟨C_injective _ _ h1.symm, h2⟩

private theorem computedWithin_one_sub {σ : Type*} {P : MvPolynomial σ R} {s : ℕ}
    (hP : ComputedWithin P s) : ComputedWithin (1 - P) (s + 4) := by
  have h : (1 - P : MvPolynomial σ R) = C (1 : R) + C (-1 : R) * P := by
    simp only [map_one, map_neg, neg_mul, one_mul, sub_eq_add_neg]
  rw [h]
  exact ((computedWithin_C (1 : R)).add ((computedWithin_C (-1 : R)).mul hP)).mono (by omega)

/-- **Embedding of geometric `IPS` into general `IPS`** [GrochowPitassi2018]: every geometric
refutation of node size at most `s` compiles into a general `IPS` refutation `1 - rename Sum.inr P`
of node size at most `s + 4`. -/
theorem RefutableInSize.of_geometricallyRefutableInSize {F : List (MvPolynomial V R)} {s : ℕ}
    (h : GeometricallyRefutableInSize F s) : RefutableInSize F (s + 4) := by
  obtain ⟨P, hP, hcw⟩ := h
  have hcw' :
      ComputedWithin (1 - rename (Sum.inr : Fin F.length → V ⊕ Fin F.length) P) (s + 4) :=
    computedWithin_one_sub (hcw.rename Sum.inr)
  obtain ⟨cert, hCpoly, hCs⟩ := (exists_certificate_iff_computedWithin _ (s + 4)).2 hcw'
  refine ⟨cert, ?_, hCs⟩
  rw [IsRefutation, IsProof, hCpoly]
  exact isGeometricRefutationPoly_iff_one_sub_rename_inr.1 hP

/-- The **polynomial-relation (elimination) ideal** of `F`: all `Q ∈ R[y]` satisfying `Q(F(x)) = 0`
identically in `R[x]`, formalizing the elimination ideal `⟨y - F(x)⟩ ∩ R[y]` [GrochowPitassi2018]
(omitting the `Q(0) = 0` condition imposed in `geometricZeroCertificateIdeal`). -/
noncomputable def geometricSyzygyIdeal (F : List (MvPolynomial V R)) :
    Ideal (MvPolynomial (Fin F.length) R) :=
  RingHom.ker
    (MvPolynomial.aeval F.get :
      MvPolynomial (Fin F.length) R →ₐ[R] MvPolynomial V R).toRingHom

/-- The **ideal of geometric `IPS` zero-certificates** of `F`: all `Q ∈ R[y]` satisfying
`Q(0) = 0` and `Q(F(x)) = 0` [GrochowPitassi2018]. -/
noncomputable def geometricZeroCertificateIdeal (F : List (MvPolynomial V R)) :
    Ideal (MvPolynomial (Fin F.length) R) :=
  RingHom.ker (MvPolynomial.eval (0 : Fin F.length → R)) ⊓ geometricSyzygyIdeal F

/-- Membership in `geometricSyzygyIdeal F` is `aeval F.get Q = 0`. -/
@[simp] theorem mem_geometricSyzygyIdeal_iff {F : List (MvPolynomial V R)}
    {Q : MvPolynomial (Fin F.length) R} :
    Q ∈ geometricSyzygyIdeal F ↔ MvPolynomial.aeval F.get Q = 0 :=
  Iff.rfl

/-- Membership in `geometricZeroCertificateIdeal F` is `eval 0 Q = 0 ∧ aeval F.get Q = 0`. -/
@[simp] theorem mem_geometricZeroCertificateIdeal_iff {F : List (MvPolynomial V R)}
    {Q : MvPolynomial (Fin F.length) R} :
    Q ∈ geometricZeroCertificateIdeal F ↔
      MvPolynomial.eval 0 Q = 0 ∧ MvPolynomial.aeval F.get Q = 0 :=
  Iff.rfl

/-- **Elimination-ideal characterization** [GrochowPitassi2018]:
`geometricSyzygyIdeal F = ⟨y - F(x)⟩ ∩ R[y]`. -/
theorem comap_rename_inr_axiomRelationIdeal (F : List (MvPolynomial V R)) :
    Ideal.comap (rename (Sum.inr : Fin F.length → V ⊕ Fin F.length)).toRingHom
        (axiomRelationIdeal F) =
      geometricSyzygyIdeal F := by
  ext Q
  simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    mem_axiomRelationIdeal_iff, substAxioms_rename_inr, mem_geometricSyzygyIdeal_iff]

/-- **Contraction of algebraic zero-certificates** [GrochowPitassi2018]:
`geometricZeroCertificateIdeal F = zeroCertificateIdeal F ∩ R[y]`. -/
theorem comap_rename_inr_zeroCertificateIdeal (F : List (MvPolynomial V R)) :
    Ideal.comap (rename (Sum.inr : Fin F.length → V ⊕ Fin F.length)).toRingHom
        (zeroCertificateIdeal F) =
      geometricZeroCertificateIdeal F := by
  ext Q
  simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    mem_zeroCertificateIdeal_iff, substZero_rename_inr, substAxioms_rename_inr,
    mem_geometricZeroCertificateIdeal_iff, C_eq_zero]

/-- Every element of `geometricSyzygyIdeal F` vanishes on the image of the polynomial map
`x ↦ (F₀(x), …, F_{m-1}(x))` [GrochowPitassi2018]. -/
theorem eval_eq_zero_of_mem_geometricSyzygyIdeal {F : List (MvPolynomial V R)}
    {Q : MvPolynomial (Fin F.length) R} (hQ : Q ∈ geometricSyzygyIdeal F) (x : V → R) :
    MvPolynomial.eval (fun i : Fin F.length => MvPolynomial.eval x (F.get i)) Q = 0 := by
  rw [mem_geometricSyzygyIdeal_iff] at hQ
  have hev := congrArg (MvPolynomial.eval x) hQ
  rwa [map_zero, eval_aeval_get] at hev

/-- **Finite generation of `geometricZeroCertificateIdeal F`** [GrochowPitassi2018]: over any
Noetherian commutative ring `R`, `R[y₀, …, y_{m-1}]` is Noetherian (even when `V` is infinite), so
`geometricZeroCertificateIdeal F` is finitely generated. -/
theorem geometricZeroCertificateIdeal_fg [IsNoetherianRing R] (F : List (MvPolynomial V R)) :
    (geometricZeroCertificateIdeal F).FG :=
  IsNoetherian.noetherian (geometricZeroCertificateIdeal F)

/-- **Affine coset characterization of geometric `IPS` refutation polynomials**
[GrochowPitassi2018]. -/
theorem isGeometricRefutationPoly_iff_sub_mem_geometricZeroCertificateIdeal
    {F : List (MvPolynomial V R)} {P₀ P : MvPolynomial (Fin F.length) R}
    (h₀ : IsGeometricRefutationPoly F P₀) :
    IsGeometricRefutationPoly F P ↔ P - P₀ ∈ geometricZeroCertificateIdeal F := by
  simp only [IsGeometricRefutationPoly, mem_geometricZeroCertificateIdeal_iff, map_sub,
    sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.trans h₀.1.symm, h2.trans h₀.2.symm⟩,
    fun ⟨h1, h2⟩ => ⟨h1.trans h₀.1, h2.trans h₀.2⟩⟩

/-- **Coset circuit-size characterization of geometric `IPS`**. -/
theorem geometricallyRefutableInSize_iff_exists_geometricZeroCertificate
    {F : List (MvPolynomial V R)} {P₀ : MvPolynomial (Fin F.length) R}
    (h₀ : IsGeometricRefutationPoly F P₀) (s : ℕ) :
    GeometricallyRefutableInSize F s ↔
      ∃ Z ∈ geometricZeroCertificateIdeal F, ComputedWithin (P₀ + Z) s := by
  constructor
  · rintro ⟨P, hP, hcw⟩
    refine ⟨P - P₀,
      (isGeometricRefutationPoly_iff_sub_mem_geometricZeroCertificateIdeal h₀).1 hP, ?_⟩
    rwa [add_sub_cancel]
  · rintro ⟨Z, hZ, hcw⟩
    refine ⟨P₀ + Z,
      (isGeometricRefutationPoly_iff_sub_mem_geometricZeroCertificateIdeal h₀).2 ?_, hcw⟩
    rwa [add_sub_cancel_left]

end GeometricIPS

/-! ### 5. Greedy Boolean-cube `VNP` certificate identity -/

section GreedyVNP

variable {V : Type*} {R : Type u} [CommRing R]

/-- **Boolean-cube partition of unity** [GrochowPitassi2018]: over any commutative ring `R` and
finite variable type `V`, `∑ e : V → Bool, indicatorPoly e = 1` as a formal identity in
`MvPolynomial V R` (without Boolean axioms `xᵥ² - xᵥ`). -/
theorem sum_indicatorPoly_eq_one [Fintype V] [DecidableEq V] :
    (∑ e : V → Bool, (indicatorPoly e : MvPolynomial V R)) = 1 := by
  let f : V → Bool → MvPolynomial V R := fun v b => if b then X v else 1 - X v
  have h1 : ∀ v : V, (∑ b : Bool, f v b) = 1 := by
    intro v
    simp only [f, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring
  calc (∑ e : V → Bool, (indicatorPoly e : MvPolynomial V R))
      = ∑ e : V → Bool, ∏ v : V, f v (e v) := rfl
    _ = ∏ v : V, ∑ b : Bool, f v b := (Fintype.prod_sum f).symm
    _ = ∏ _v : V, (1 : MvPolynomial V R) := Finset.prod_congr rfl fun v _ => h1 v
    _ = 1 := Finset.prod_const_one

/-- Product of `b(e v, X v)` over all variables `v` not occurring in clause `c`
[GrochowPitassi2018]. -/
@[expose] noncomputable def clauseComplementPoly [Fintype V] [DecidableEq V] (c : Clause V)
    (e : V → Bool) : MvPolynomial V R :=
  ∏ v ∈ Finset.univ \ (c.map Prod.fst).toFinset, if e v then X v else 1 - X v

private theorem clause_toBoolPoly_eq_prod_of_eval_false [DecidableEq V] {c : Clause V}
    (hc : c.Nodup) {e : V → Bool} (he : c.eval e = false) :
    c.toBoolPoly R =
      ∏ v ∈ (c.map Prod.fst).toFinset, if e v then X v else 1 - X v := by
  induction c with
  | nil => simp
  | cons l c ih =>
    obtain ⟨v, b⟩ := l
    rw [List.nodup_cons] at hc
    obtain ⟨hl_notMem, hc_nodup⟩ := hc
    simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff, Literal.eval,
      beq_eq_false_iff_ne] at he
    obtain ⟨hvb, hc_false⟩ := he
    have hv_notMem : v ∉ (c.map Prod.fst).toFinset := by
      intro hv
      rw [List.mem_toFinset, List.mem_map] at hv
      obtain ⟨⟨v', b'⟩, hmem, hv'⟩ := hv
      dsimp only at hv'
      cases hv'
      have hvb' : e v ≠ b' := by
        have h := List.any_eq_false.1 hc_false (v, b') hmem
        intro heq
        exact h (by simp [Literal.eval, heq])
      have hbb' : b' = b := by cases e v <;> cases b <;> cases b' <;> simp_all
      cases hbb'
      exact hl_notMem hmem
    have hlit : 1 - Literal.truthPoly R (v, b) = if e v then X v else 1 - X v := by
      cases hev : e v <;> cases b <;> simp_all [Literal.truthPoly]
    rw [Clause.toBoolPoly_cons, List.map_cons, List.toFinset_cons, Finset.prod_insert hv_notMem,
      hlit, ih hc_nodup hc_false]

/-- For a duplicate-free clause `c` falsified by `e`, `c.toBoolPoly R * clauseComplementPoly c e`
recovers the full Boolean-cube indicator polynomial `indicatorPoly e` [GrochowPitassi2018]. -/
theorem toBoolPoly_mul_clauseComplementPoly [Fintype V] [DecidableEq V] {c : Clause V}
    (hc : c.Nodup) {e : V → Bool} (he : c.eval e = false) :
    c.toBoolPoly R * clauseComplementPoly c e = indicatorPoly e := by
  rw [clause_toBoolPoly_eq_prod_of_eval_false hc he, clauseComplementPoly,
    ← Finset.compl_eq_univ_sdiff, Finset.prod_mul_prod_compl]
  rfl

/-- **Clause-indicator divisibility equivalence** [GrochowPitassi2018]: over any nontrivial
commutative ring `R`, a duplicate-free clause polynomial `c.toBoolPoly R` divides `indicatorPoly e`
in `MvPolynomial V R` iff `e` falsifies `c`. -/
theorem toBoolPoly_dvd_indicatorPoly_iff [Nontrivial R] [Fintype V] {c : Clause V}
    (hc : c.Nodup) (e : V → Bool) :
    c.toBoolPoly R ∣ (indicatorPoly e : MvPolynomial V R) ↔ c.eval e = false := by
  classical
  constructor
  · rintro ⟨q, hq⟩
    have hev := congrArg (MvPolynomial.eval (bitPoint e)) hq
    simp only [eval_indicatorPoly, ↓reduceIte, map_mul, Clause.eval_toBoolPoly] at hev
    cases hce : c.eval e
    · rfl
    · simp only [hce, ↓reduceIte, zero_mul] at hev
      exact absurd hev one_ne_zero
  · intro he
    exact ⟨clauseComplementPoly c e, (toBoolPoly_mul_clauseComplementPoly hc he).symm⟩

/-- Multiplier tuple induced by any partition `part : (V → Bool) → Fin φ.length` of the Boolean
cube across the clauses of `φ` [GrochowPitassi2018]. -/
@[expose] noncomputable def partitionMultiplier [Fintype V] [DecidableEq V] (φ : CNF V)
    (part : (V → Bool) → Fin φ.length) (i : Fin (φ.toBoolPolys R).length) : MvPolynomial V R :=
  let idx : Fin φ.length := i.cast (List.length_map _)
  ∑ e ∈ Finset.univ.filter (fun e => part e = idx), clauseComplementPoly (φ.get idx) e

/-- **Boolean-cube partition rewrite identity** [GrochowPitassi2018]: if every clause of `φ` is
duplicate-free and `part e` selects a clause falsified by `e`, then `partitionMultiplier φ part` is
a Nullstellensatz refutation of `φ.toBoolPolys R` over any commutative ring `R` **without**
`boolAxioms V R`. -/
theorem ns_isProof_partitionMultiplier [Fintype V] [DecidableEq V] {φ : CNF V}
    (hnodup : ∀ c ∈ φ, c.Nodup) {part : (V → Bool) → Fin φ.length}
    (hpart : ∀ e : V → Bool, (φ.get (part e)).eval e = false) :
    NS.IsProof (φ.toBoolPolys R) (partitionMultiplier φ part) 1 := by
  rw [NS.IsProof]
  have hcast := Fin.sum_congr' (fun j : Fin φ.length =>
    (φ.get j).toBoolPoly R *
      ∑ e ∈ Finset.univ.filter (fun e => part e = j), clauseComplementPoly (φ.get j) e)
    (List.length_map (Clause.toBoolPoly R))
  have hlhs :
      (∑ i : Fin (φ.toBoolPolys R).length,
          (φ.toBoolPolys R).get i * partitionMultiplier φ part i) =
        ∑ j : Fin φ.length,
          (φ.get j).toBoolPoly R *
            ∑ e ∈ Finset.univ.filter (fun e => part e = j), clauseComplementPoly (φ.get j) e := by
    rw [← hcast]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact List.getElem_map (f := Clause.toBoolPoly R)
  rw [hlhs]
  calc (∑ j : Fin φ.length, (φ.get j).toBoolPoly R *
          ∑ e ∈ Finset.univ.filter (fun e => part e = j), clauseComplementPoly (φ.get j) e)
      = ∑ j : Fin φ.length, ∑ e ∈ Finset.univ.filter (fun e => part e = j),
          (φ.get j).toBoolPoly R * clauseComplementPoly (φ.get j) e :=
        Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    _ = ∑ j : Fin φ.length, ∑ e ∈ Finset.univ.filter (fun e => part e = j),
          (indicatorPoly e : MvPolynomial V R) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he => ?_
        have hpe : part e = j := (Finset.mem_filter.1 he).2
        subst hpe
        exact toBoolPoly_mul_clauseComplementPoly (hnodup _ (List.get_mem φ (part e))) (hpart e)
    _ = ∑ e : V → Bool, (indicatorPoly e : MvPolynomial V R) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = 1 := sum_indicatorPoly_eq_one

/-- The algebraic indicator `Cᵢ(e) * ∏_{j < i} (1 - Cⱼ(e))` of the greedy clause partition: `1`
when `i` is the first clause of `φ` falsified by `e`, and `0` otherwise [GrochowPitassi2018]. -/
@[expose] noncomputable def greedyIndicator (R : Type u) [CommRing R] (φ : CNF V)
    (e : V → Bool) (i : Fin φ.length) : R :=
  MvPolynomial.eval (bitPoint e) ((φ.get i).toBoolPoly R) *
    ∏ j ∈ Finset.univ.filter (· < i),
      (1 - MvPolynomial.eval (bitPoint e) ((φ.get j).toBoolPoly R))

/-- `greedyIndicator` evaluates to `1` exactly at the first clause falsified by `e` and `0`
elsewhere. -/
theorem greedyIndicator_eq_ite (φ : CNF V) (e : V → Bool) (i : Fin φ.length) :
    greedyIndicator R φ e i =
      if (φ.get i).eval e = false ∧ ∀ j : Fin φ.length, j < i → (φ.get j).eval e = true then 1
      else 0 := by
  unfold greedyIndicator
  rw [Clause.eval_toBoolPoly]
  cases hci : (φ.get i).eval e with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, true_and]
    split_ifs with hprev
    · refine Finset.prod_eq_one fun j hj => ?_
      rw [Clause.eval_toBoolPoly, hprev j (Finset.mem_filter.1 hj).2]
      simp
    · have hex : ∃ j : Fin φ.length, j < i ∧ (φ.get j).eval e = false := by
        by_contra! hall
        exact hprev fun j hj => Bool.eq_true_of_not_eq_false (hall j hj)
      obtain ⟨j, hji, hjf⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ j, hji⟩) ?_
      rw [Clause.eval_toBoolPoly, hjf]
      simp

/-- The greedy clause-partition multiplier tuple for `φ` [GrochowPitassi2018]. -/
@[expose] noncomputable def greedyMultiplier [Fintype V] [DecidableEq V] (φ : CNF V)
    (i : Fin (φ.toBoolPolys R).length) : MvPolynomial V R :=
  let idx : Fin φ.length := i.cast (List.length_map _)
  ∑ e : V → Bool, C (greedyIndicator R φ e idx) * clauseComplementPoly (φ.get idx) e

/-- The Hilbert-like (`IPS_LIN`) greedy Boolean-cube certificate polynomial for `φ`
[GrochowPitassi2018]. -/
@[expose] noncomputable def greedyCertificatePoly [Fintype V] [DecidableEq V] (φ : CNF V) :
    MvPolynomial (V ⊕ Fin (φ.toBoolPolys R).length) R :=
  linearLift (greedyMultiplier φ)

/-- `greedyCertificatePoly φ` is linear in the axiom placeholders. -/
theorem isLinearInAxioms_greedyCertificatePoly [Fintype V] [DecidableEq V] (φ : CNF V) :
    IsLinearInAxioms (greedyCertificatePoly (R := R) φ) :=
  isLinearInAxioms_linearLift (greedyMultiplier φ)

/-- **Greedy Nullstellensatz / Hilbert-like refutation without Boolean axioms**
[GrochowPitassi2018]: over any commutative ring `R`, for every unsatisfiable duplicate-free CNF `φ`
on a finite variable type `V`, `greedyMultiplier φ` refutes `φ.toBoolPolys R` directly without
adjoining `boolAxioms V R`. -/
theorem ns_isProof_greedyMultiplier [Fintype V] [DecidableEq V] {φ : CNF V}
    (hnodup : ∀ c ∈ φ, c.Nodup) (hunsat : ¬ φ.Satisfiable) :
    NS.IsProof (φ.toBoolPolys R) (greedyMultiplier φ) 1 := by
  classical
  have hex : ∀ e : V → Bool, ∃ k : ℕ, ∃ hk : k < φ.length, (φ.get ⟨k, hk⟩).eval e = false := by
    intro e
    have hnf : φ.eval e = false := Bool.eq_false_iff.2 fun ht => hunsat ⟨e, ht⟩
    rw [CNF.eval, List.all_eq_false] at hnf
    obtain ⟨c, hc, hce⟩ := hnf
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    exact ⟨i.val, i.isLt, Bool.eq_false_iff.2 hce⟩
  let part : (V → Bool) → Fin φ.length := fun e =>
    ⟨Nat.find (hex e), (Nat.find_spec (hex e)).1⟩
  have hpart : ∀ e : V → Bool, (φ.get (part e)).eval e = false :=
    fun e => (Nat.find_spec (hex e)).2
  have hmin : ∀ (e : V → Bool) (j : Fin φ.length), j < part e → (φ.get j).eval e = true := by
    intro e j hj
    exact Bool.eq_true_of_not_eq_false fun hf => Nat.find_min (hex e) hj ⟨j.isLt, hf⟩
  have heq : greedyMultiplier (R := R) φ = partitionMultiplier φ part := by
    funext i
    let idx : Fin φ.length := i.cast (List.length_map _)
    simp only [greedyMultiplier, partitionMultiplier, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [greedyIndicator_eq_ite]
    have hiff :
        ((φ.get idx).eval e = false ∧ ∀ j : Fin φ.length, j < idx → (φ.get j).eval e = true) ↔
          part e = idx := by
      constructor
      · rintro ⟨hidx, hprev⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd (hprev (part e) hlt) (by rw [hpart e]; decide)
        · exact absurd (hmin e idx hgt) (by rw [hidx]; decide)
      · intro hpe
        rw [← hpe]
        exact ⟨hpart e, hmin e⟩
    split_ifs with h1 h2 h3
    · rw [map_one, one_mul]
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h3) h1
    · rw [map_zero, zero_mul]
  rw [heq]
  exact ns_isProof_partitionMultiplier hnodup hpart

/-- Substituting `φ.toBoolPolys R` into `greedyCertificatePoly φ` yields `1` without Boolean axioms,
over every commutative ring `R`. -/
theorem substAxioms_greedyCertificatePoly_eq_one [Fintype V] [DecidableEq V] {φ : CNF V}
    (hnodup : ∀ c ∈ φ, c.Nodup) (hunsat : ¬ φ.Satisfiable) :
    substAxioms (φ.toBoolPolys R) (greedyCertificatePoly φ) = 1 := by
  rw [greedyCertificatePoly, substAxioms_linearLift]
  exact ns_isProof_greedyMultiplier hnodup hunsat

/-- Formal bit-matching polynomial `eᵥ · xᵥ + (1 - eᵥ) · (1 - xᵥ)` in variables
`(V ⊕ Fin m) ⊕ V` [GrochowPitassi2018]. -/
private noncomputable def bitMatchPoly {m : ℕ} (v : V) :
    MvPolynomial ((V ⊕ Fin m) ⊕ V) R :=
  X (Sum.inr v) * X (Sum.inl (Sum.inl v)) +
    (1 - X (Sum.inr v)) * (1 - X (Sum.inl (Sum.inl v)))

/-- The polynomial-size, polynomial-degree formal summand `G(x, y, e)` whose sum over `e : V → Bool`
equals `greedyCertificatePoly φ` [GrochowPitassi2018]. -/
noncomputable def greedySummandPoly [Fintype V] [DecidableEq V] (φ : CNF V) :
    MvPolynomial ((V ⊕ Fin (φ.toBoolPolys R).length) ⊕ V) R :=
  ∑ i : Fin φ.length,
    (X (Sum.inl (Sum.inr (i.cast (show (φ.toBoolPolys R).length = φ.length from
          List.length_map _).symm))) :
        MvPolynomial ((V ⊕ Fin (φ.toBoolPolys R).length) ⊕ V) R) *
      (rename Sum.inr ((φ.get i).toBoolPoly R) *
        (∏ j ∈ Finset.univ.filter (· < i),
          (1 - rename Sum.inr ((φ.get j).toBoolPoly R))) *
        (∏ v ∈ Finset.univ \ ((φ.get i).map Prod.fst).toFinset,
          bitMatchPoly (m := (φ.toBoolPolys R).length) v))

private theorem aeval_rename_inr_bitPoint {m : ℕ} (e : V → Bool) (p : MvPolynomial V R) :
    aeval (Sum.elim X (fun v : V => (C (bitVal R (e v)) : MvPolynomial (V ⊕ Fin m) R)))
        (rename Sum.inr p) =
      C (MvPolynomial.eval (bitPoint e) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | mul_X p v ih => simp only [map_mul, rename_X, aeval_X, Sum.elim_inr, eval_X, bitPoint, ih]

private theorem aeval_bitMatchPoly {m : ℕ} (e : V → Bool) (v : V) :
    aeval (Sum.elim X (fun u : V => (C (bitVal R (e u)) : MvPolynomial (V ⊕ Fin m) R)))
        (bitMatchPoly (R := R) (m := m) v) =
      rename Sum.inl (if e v then X v else 1 - X v) := by
  cases hev : e v <;> simp [bitMatchPoly, hev, bitVal]

/-- Summing `greedySummandPoly φ` over all Boolean assignments `e : V → Bool` reproduces
`greedyCertificatePoly φ` identically [GrochowPitassi2018]. -/
theorem sum_eval_greedySummandPoly [Fintype V] [DecidableEq V] (φ : CNF V) :
    (∑ e : V → Bool,
        aeval (Sum.elim X (fun v : V => (C (bitVal R (e v)) :
          MvPolynomial (V ⊕ Fin (φ.toBoolPolys R).length) R)))
          (greedySummandPoly φ)) =
      greedyCertificatePoly φ := by
  let m : ℕ := (φ.toBoolPolys R).length
  let σe (e : V → Bool) : (V ⊕ Fin m) ⊕ V → MvPolynomial (V ⊕ Fin m) R :=
    Sum.elim X (fun v => C (bitVal R (e v)))
  have hm_eq : m = φ.length := List.length_map (Clause.toBoolPoly R)
  calc (∑ e : V → Bool, aeval (σe e) (greedySummandPoly φ))
      = ∑ i : Fin φ.length, ∑ e : V → Bool,
          (X (Sum.inr (i.cast hm_eq.symm)) : MvPolynomial (V ⊕ Fin m) R) *
            (C (greedyIndicator R φ e i) * rename Sum.inl (clauseComplementPoly (φ.get i) e)) := by
        simp only [greedySummandPoly, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
        have hcomp_eq :
            aeval (σe e) (∏ v ∈ Finset.univ \ ((φ.get i).map Prod.fst).toFinset,
                bitMatchPoly (R := R) (m := m) v) =
              rename Sum.inl (clauseComplementPoly (φ.get i) e) := by
          rw [map_prod, clauseComplementPoly, map_prod]
          exact Finset.prod_congr rfl fun v _ => aeval_bitMatchPoly e v
        have hpref_eq :
            aeval (σe e) (∏ j ∈ Finset.univ.filter (· < i),
                (1 - rename Sum.inr ((φ.get j).toBoolPoly R))) =
              C (∏ j ∈ Finset.univ.filter (· < i),
                (1 - MvPolynomial.eval (bitPoint e) ((φ.get j).toBoolPoly R))) := by
          rw [map_prod, map_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_sub, map_one, aeval_rename_inr_bitPoint, map_sub, map_one]
        rw [map_mul, map_mul, map_mul, aeval_X, aeval_rename_inr_bitPoint, hpref_eq, hcomp_eq,
          greedyIndicator, map_mul, mul_assoc]
        rfl
    _ = ∑ i : Fin φ.length,
          rename Sum.inl (∑ e : V → Bool,
              C (greedyIndicator R φ e i) * clauseComplementPoly (φ.get i) e) *
            (X (Sum.inr (i.cast hm_eq.symm)) : MvPolynomial (V ⊕ Fin m) R) := by
        sum_ring [map_sum, map_mul, rename_C]
    _ = greedyCertificatePoly φ := by
        unfold greedyCertificatePoly linearLift
        refine (Fin.sum_congr' (fun j : Fin φ.length =>
          rename Sum.inl (∑ e : V → Bool,
              C (greedyIndicator R φ e j) * clauseComplementPoly (φ.get j) e) *
            (X (Sum.inr (j.cast hm_eq.symm)) : MvPolynomial (V ⊕ Fin m) R)) hm_eq).symm.trans ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcast_id : (i.cast hm_eq).cast hm_eq.symm = i := Fin.ext rfl
        rw [hcast_id]
        rfl

/-- Explicit polynomial total-degree bound on `greedySummandPoly φ` [GrochowPitassi2018]. -/
theorem totalDegree_greedySummandPoly_le [Fintype V] [DecidableEq V] {φ : CNF V} {w : ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ w) :
    (greedySummandPoly (R := R) φ).totalDegree ≤ 1 + φ.length * w + 2 * Fintype.card V := by
  total_degree [greedySummandPoly, bitMatchPoly]
  rename_i i _
  have hci : ((φ.get i).toBoolPoly R).totalDegree ≤ w :=
    (Clause.totalDegree_toBoolPoly_le _).trans (hw _ (List.get_mem φ i))
  have hpref : ∑ j with j < i, ((φ.get j).toBoolPoly R).totalDegree ≤ (φ.length - 1) * w := by
    have hcard : (Finset.univ.filter (· < i)).card ≤ φ.length - 1 := by
      have hss : Finset.univ.filter (· < i) ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.2 ⟨ne_of_lt (Finset.mem_filter.1 hj).2, Finset.mem_univ j⟩
      exact (Finset.card_le_card hss).trans (by simp)
    exact (Finset.sum_le_card_nsmul _ _ w fun j _ =>
      (Clause.totalDegree_toBoolPoly_le _).trans (hw _ (List.get_mem φ j))).trans
        (Nat.mul_le_mul_right w hcard)
  have hcomp := Finset.card_le_univ (Finset.univ \ ((φ.get i).map Prod.fst).toFinset)
  have hmw : w + (φ.length - 1) * w = φ.length * w := by
    have hlen : 1 ≤ φ.length := Nat.succ_le_of_lt i.pos
    calc w + (φ.length - 1) * w = (1 + (φ.length - 1)) * w := by ring
      _ = φ.length * w := by rw [Nat.add_sub_of_le hlen]
  omega

private theorem computedWithin_clause_toBoolPoly (c : Clause V) :
    ComputedWithin (c.toBoolPoly R) (6 * c.length + 1) := by
  induction c with
  | nil => simpa using computedWithin_C (σ := V) (1 : R)
  | cons l c ih =>
    rw [Clause.toBoolPoly_cons, List.length_cons]
    have hlit : ComputedWithin (1 - l.truthPoly R) 5 := by
      obtain ⟨v, b⟩ := l
      cases b with
      | true =>
        simpa only [Literal.truthPoly, ↓reduceIte] using computedWithin_one_sub (computedWithin_X v)
      | false =>
        have h : (1 - Literal.truthPoly R (v, false) : MvPolynomial V R) = X v := by
          simp only [Literal.truthPoly, Bool.false_eq_true, ↓reduceIte, sub_sub_cancel]
        rw [h]
        exact (computedWithin_X v).mono (by omega)
    exact (hlit.mul ih).mono (by omega)

private theorem computedWithin_bitMatchPoly {m : ℕ} (v : V) :
    ComputedWithin (bitMatchPoly (R := R) (m := m) v) 15 := by
  have h1 : ComputedWithin
      (X (Sum.inr v) * X (Sum.inl (Sum.inl v)) : MvPolynomial ((V ⊕ Fin m) ⊕ V) R) 3 :=
    (computedWithin_X _).mul (computedWithin_X _)
  have h2 : ComputedWithin
      ((1 - X (Sum.inr v)) * (1 - X (Sum.inl (Sum.inl v))) :
        MvPolynomial ((V ⊕ Fin m) ⊕ V) R) 11 :=
    (computedWithin_one_sub (computedWithin_X _)).mul
      (computedWithin_one_sub (computedWithin_X _))
  exact (h1.add h2).mono (by omega)

/-- Explicit polynomial arithmetic circuit-size bound on `greedySummandPoly φ`
[GrochowPitassi2018]. -/
theorem computedWithin_greedySummandPoly [Fintype V] [DecidableEq V] {φ : CNF V} {w : ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ w) :
    ComputedWithin (greedySummandPoly (R := R) φ)
      (φ.length * (6 * w + φ.length * (6 * w + 6) + 16 * Fintype.card V + 8) + 1) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin φ.length)),
      ComputedWithin
        (X (Sum.inl (Sum.inr (i.cast (List.length_map _).symm))) *
          (rename Sum.inr ((φ.get i).toBoolPoly R) *
            (∏ j ∈ Finset.univ.filter (· < i),
              (1 - rename Sum.inr ((φ.get j).toBoolPoly R))) *
            (∏ v ∈ Finset.univ \ ((φ.get i).map Prod.fst).toFinset,
              bitMatchPoly (m := (φ.toBoolPolys R).length) v)))
        (6 * w + φ.length * (6 * w + 6) + 16 * Fintype.card V + 7) := by
    intro i _
    have hci : ComputedWithin
        (rename (Sum.inr : V → (V ⊕ Fin (φ.toBoolPolys R).length) ⊕ V)
          ((φ.get i).toBoolPoly R)) (6 * w + 1) :=
      ((computedWithin_clause_toBoolPoly (φ.get i)).mono
        (by have := hw _ (List.get_mem φ i); omega)).rename Sum.inr
    have hpref : ComputedWithin
        (∏ j ∈ Finset.univ.filter (· < i),
          (1 - rename (Sum.inr : V → (V ⊕ Fin (φ.toBoolPolys R).length) ⊕ V)
            ((φ.get j).toBoolPoly R)))
        (φ.length * (6 * w + 6) + 1) := by
      have hf : ∀ j ∈ Finset.univ.filter (· < i),
          ComputedWithin
            (1 - rename (Sum.inr : V → (V ⊕ Fin (φ.toBoolPolys R).length) ⊕ V)
              ((φ.get j).toBoolPoly R)) (6 * w + 5) := fun j _ =>
        computedWithin_one_sub (((computedWithin_clause_toBoolPoly (φ.get j)).mono
          (by have := hw _ (List.get_mem φ j); omega)).rename Sum.inr)
      refine (ComputedWithin.prod _ hf).mono ?_
      have hc : (Finset.univ.filter (· < i)).card ≤ φ.length :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) 1
    have hcomp : ComputedWithin
        (∏ v ∈ Finset.univ \ ((φ.get i).map Prod.fst).toFinset,
          bitMatchPoly (R := R) (m := (φ.toBoolPolys R).length) v)
        (16 * Fintype.card V + 1) := by
      refine (ComputedWithin.prod _ fun v _ => computedWithin_bitMatchPoly v).mono ?_
      have hc : (Finset.univ \ ((φ.get i).map Prod.fst).toFinset).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      rw [mul_comm 16]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right 16 hc) 1
    exact ((computedWithin_X _).mul ((hci.mul hpref).mul hcomp)).mono (by omega)
  exact (ComputedWithin.sum Finset.univ hterm).mono
    (le_of_eq (by simp only [Finset.card_univ, Fintype.card_fin]))

end GreedyVNP

end IPS

/-! ### 6. Grochow–Pitassi `VNP` certificate family and `VP ≠ VNP` implication -/

section CNFVNP

variable (R : Type u) [CommRing R]

/-- The family of greedy Hilbert-like `IPS` certificate polynomials `greedyCertificatePoly (φ n)`,
reindexed along `finSumFinEquiv` into `PolynomialFamily R` [GrochowPitassi2018]. -/
@[expose] noncomputable def CNF.greedyCertificateFamily {v : ℕ → ℕ} (φ : ∀ n, CNF (Fin (v n))) :
    PolynomialFamily R where
  vars n := v n + ((φ n).toBoolPolys R).length
  poly n := rename finSumFinEquiv (IPS.greedyCertificatePoly (R := R) (φ n))

private def summandVarEquiv (n m : ℕ) : (Fin n ⊕ Fin m) ⊕ Fin n ≃ Fin ((n + m) + n) :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin n))).trans finSumFinEquiv

private theorem projection_booleanAssignment_summand {n m : ℕ} (e : Fin n → Bool)
    (Q : MvPolynomial ((Fin n ⊕ Fin m) ⊕ Fin n) R) :
    projection (booleanAssignment e) (rename (summandVarEquiv n m) Q) =
      rename finSumFinEquiv
        (aeval (Sum.elim X (fun v : Fin n => (C (bitVal R (e v)) :
          MvPolynomial (Fin n ⊕ Fin m) R))) Q) := by
  let lhs : MvPolynomial ((Fin n ⊕ Fin m) ⊕ Fin n) R →ₐ[R] MvPolynomial (Fin (n + m)) R :=
    (aeval (fun i => Sum.elim X C (booleanAssignment e i))).comp (rename (summandVarEquiv n m))
  let rhs : MvPolynomial ((Fin n ⊕ Fin m) ⊕ Fin n) R →ₐ[R] MvPolynomial (Fin (n + m)) R :=
    (rename finSumFinEquiv).comp
      (aeval (Sum.elim X (fun v : Fin n => (C (bitVal R (e v)) :
        MvPolynomial (Fin n ⊕ Fin m) R))))
  have heq : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro u
    rcases u with (v | i) | v
    · simp [lhs, rhs, summandVarEquiv, booleanAssignment, finSumFinEquiv]
    · simp [lhs, rhs, summandVarEquiv, booleanAssignment, finSumFinEquiv]
    · cases hev : e v <;>
        simp [lhs, rhs, summandVarEquiv, booleanAssignment, finSumFinEquiv, hev, bitVal]
  exact congrArg (fun f => f Q) heq

/-- **Grochow–Pitassi `VNP` certificate membership** [GrochowPitassi2018]: over any commutative
ring `R` (allowing ring constants, i.e., `VNP R`), for every family of duplicate-free CNFs `φ n`
with polynomially bounded variable and clause counts, the greedy Hilbert-like `IPS` certificate
family `CNF.greedyCertificateFamily R φ` belongs to `VNP R`. -/
theorem CNF.greedyCertificateFamily_mem_VNP {v : ℕ → ℕ} (φ : ∀ n, CNF (Fin (v n)))
    (hv : PolynomiallyBounded v) (hm : PolynomiallyBounded fun n => (φ n).length)
    (hnodup : ∀ n, ∀ c ∈ φ n, c.Nodup) :
    CNF.greedyCertificateFamily R φ ∈ VNP R := by
  let g : ∀ n, MvPolynomial (Fin ((v n + ((φ n).toBoolPolys R).length) + v n)) R := fun n =>
    rename (summandVarEquiv (v n) ((φ n).toBoolPolys R).length)
      (IPS.greedySummandPoly (R := R) (φ n))
  have hw : ∀ n, ∀ c ∈ φ n, c.length ≤ 2 * v n := by
    intro n c hc
    have hnd := hnodup n c hc
    rw [← List.toFinset_card_of_nodup hnd]
    exact (Finset.card_le_univ _).trans_eq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm])
  have hm' : PolynomiallyBounded fun n => ((φ n).toBoolPolys R).length := by
    simpa only [CNF.toBoolPolys, List.length_map] using hm
  have hg_vp :
      (⟨fun n => (v n + ((φ n).toBoolPolys R).length) + v n, g⟩ : PolynomialFamily R) ∈ VP R := by
    rw [mem_VP_iff]
    refine ⟨⟨(hv.add hm').add hv, ?_⟩, ?_, ?_, ?_⟩
    · refine ((PolynomiallyBounded.const 1).add
          ((hm.mul ((PolynomiallyBounded.const 2).mul hv)).add
            ((PolynomiallyBounded.const 2).mul hv))).mono_of_le fun n => ?_
      dsimp only
      total_degree [IPS.totalDegree_greedySummandPoly_le (R := R) (hw n)]
    · exact fun n =>
        (φ n).length * (6 * (2 * v n) + (φ n).length * (6 * (2 * v n) + 6) + 16 * v n + 8) + 1
    · fun_prop
    · intro n
      have hcw := (IPS.computedWithin_greedySummandPoly (R := R) (hw n)).rename
        (summandVarEquiv (v n) ((φ n).toBoolPolys R).length)
      simpa only [Fintype.card_fin] using hcw
  refine ⟨v, g, hg_vp, fun n => ?_⟩
  change rename finSumFinEquiv (IPS.greedyCertificatePoly (R := R) (φ n)) =
    ∑ e : Fin (v n) → Bool, projection (booleanAssignment e) (g n)
  have hsum :
      (∑ e : Fin (v n) → Bool, projection (booleanAssignment e) (g n)) =
        rename finSumFinEquiv
          (∑ e : Fin (v n) → Bool,
            aeval (Sum.elim X (fun i : Fin (v n) => (C (bitVal R (e i)) :
              MvPolynomial (Fin (v n) ⊕ Fin ((φ n).toBoolPolys R).length) R)))
              (IPS.greedySummandPoly (R := R) (φ n))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun e _ => projection_booleanAssignment_summand R e _
  exact (hsum.trans (congrArg _ (IPS.sum_eval_greedySummandPoly (φ n)))).symm

/-- **Polynomial-size `IPS_LIN` refutations under `VNP R ⊆ VP R`** [GrochowPitassi2018]: over any
commutative ring `R`, if `VNP R ⊆ VP R`, then every polynomial-size family of unsatisfiable
duplicate-free CNFs admits polynomially bounded `IPS_LIN` refutations (even without
`boolAxioms`). -/
theorem CNF.exists_poly_refutableInLinearSize_of_VNP_subset_VP {v : ℕ → ℕ}
    (φ : ∀ n, CNF (Fin (v n))) (hv : PolynomiallyBounded v)
    (hm : PolynomiallyBounded fun n => (φ n).length)
    (hnodup : ∀ n, ∀ c ∈ φ n, c.Nodup) (hunsat : ∀ n, ¬ (φ n).Satisfiable)
    (hcoll : VNP R ⊆ VP R) :
    ∃ b : ℕ → ℕ, PolynomiallyBounded b ∧
      ∀ n, IPS.RefutableInLinearSize ((φ n).toBoolPolys R) (b n) := by
  have hvp : CNF.greedyCertificateFamily R φ ∈ VP R :=
    hcoll (CNF.greedyCertificateFamily_mem_VNP R φ hv hm hnodup)
  obtain ⟨_, b, hb, hcw⟩ := mem_VP_iff.1 hvp
  refine ⟨b, hb, fun n => ?_⟩
  have hcw_poly : ComputedWithin (IPS.greedyCertificatePoly (R := R) (φ n)) (b n) := by
    have hren := (hcw n).rename finSumFinEquiv.symm
    simpa only [CNF.greedyCertificateFamily, rename_rename, Equiv.symm_comp_self, rename_id,
      AlgHom.id_apply] using hren
  obtain ⟨cert, hCpoly, hCs⟩ := (IPS.exists_certificate_iff_computedWithin _ (b n)).2 hcw_poly
  refine ⟨cert, ⟨⟨?_, ?_⟩, ?_⟩, hCs⟩
  · rw [hCpoly]
    exact (IPS.isLinearInAxioms_greedyCertificatePoly (φ n)).substZero_eq_zero
  · rw [hCpoly]
    exact IPS.substAxioms_greedyCertificatePoly_eq_one (hnodup n) (hunsat n)
  · rw [hCpoly]
    exact IPS.isLinearInAxioms_greedyCertificatePoly (φ n)

/-- **Superpolynomial `IPS_LIN` lower bounds imply `VNP R ≠ VP R`** [GrochowPitassi2018]: over any
commutative ring `R` (with ring constants), a superpolynomial lower bound on Hilbert-like `IPS`
(`IPS_LIN`) refutations of any polynomial-size family of unsatisfiable duplicate-free CNFs implies
`VNP R ≠ VP R`. -/
theorem CNF.VNP_ne_VP_of_superpoly_ips_linear_lb {v : ℕ → ℕ}
    (φ : ∀ n, CNF (Fin (v n))) (hv : PolynomiallyBounded v)
    (hm : PolynomiallyBounded fun n => (φ n).length)
    (hnodup : ∀ n, ∀ c ∈ φ n, c.Nodup) (hunsat : ∀ n, ¬ (φ n).Satisfiable)
    (hlb : ¬ ∃ b : ℕ → ℕ, PolynomiallyBounded b ∧
      ∀ n, IPS.RefutableInLinearSize ((φ n).toBoolPolys R) (b n)) :
    VNP R ≠ VP R :=
  fun hEq =>
    hlb (CNF.exists_poly_refutableInLinearSize_of_VNP_subset_VP R φ hv hm hnodup hunsat hEq.subset)

end CNFVNP

end Cslib.Logic.PL
