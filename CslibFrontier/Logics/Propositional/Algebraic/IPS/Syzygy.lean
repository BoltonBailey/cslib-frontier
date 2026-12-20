/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VNP
public import CslibFrontier.Logics.Propositional.Algebraic.IPS.PolynomialCalculus
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Noetherian.Defs
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.RingTheory.Polynomial.Basic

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

/-- Every `linearLift G` is linear in the axiom placeholders. -/
theorem isLinearInAxioms_linearLift {m : ℕ} (G : Fin m → MvPolynomial V R) :
    IsLinearInAxioms (linearLift G) :=
  Finset.sum_induction _ _ (fun _ _ hp hq => hp.add hq) isLinearInAxioms_zero
    fun i _ => (isLinearInAxioms_X_inr i).rename_inl_mul (G i)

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
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ i : Fin m, d (Sum.inr i) ≠ 0)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
  exact ⟨i₀, by omega, fun j hj =>
    (Finset.sum_eq_zero_iff.1 (by omega : ∑ k ∈ Finset.univ.erase i₀, d (Sum.inr k) = 0))
      j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)⟩

/-- Every polynomial linear in the axiom placeholders equals `linearLift (linearCoeff P)`
[GrochowPitassi2018]. -/
theorem linearLift_linearCoeff {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R} (hP : IsLinearInAxioms P) :
    linearLift (linearCoeff P) = P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [linearLift, linearCoeff, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨i₀, hi₀, hother⟩ := exists_unique_inr_of_sum_eq_one (hP d hd)
  let dx : V →₀ ℕ := d.comapDomain Sum.inl Sum.inl_injective.injOn
  have hd_eq : d = dx.mapDomain Sum.inl + Finsupp.single (Sum.inr i₀) 1 := by
    ext u
    cases u with
    | inl v => simp [dx, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    | inr j =>
      have h0 : dx.mapDomain Sum.inl (Sum.inr j) = 0 :=
        Finsupp.mapDomain_of_notMem_range dx (Sum.inr j) (by rintro ⟨_, ⟨⟩⟩)
      rw [add_apply, h0, zero_add, Finsupp.single_apply]
      by_cases h : j = i₀ <;> simp [h, hi₀, hother]
  rw [show monomial d (P.coeff d) = rename Sum.inl (monomial dx (P.coeff d)) * X (Sum.inr i₀) by
    rw [rename_monomial, X, monomial_mul_monomial, mul_one, ← hd_eq]]
  simp only [map_mul, aeval_rename, Function.comp_def, Sum.elim_inl, aeval_X_left_apply, aeval_X,
    Sum.elim_inr, Pi.single_apply, mul_ite, mul_one, mul_zero, apply_ite (rename Sum.inl),
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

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
    IsLinearProof F C q ↔ IsLinearInAxioms C.poly ∧ NS.IsProof F (linearCoeff C.poly) q :=
  ⟨fun ⟨⟨_, hsub⟩, hlin⟩ =>
      ⟨hlin, by rwa [NS.IsProof, ← substAxioms_linearLift, linearLift_linearCoeff hlin]⟩,
    fun ⟨hlin, hns⟩ =>
      ⟨⟨hlin.substZero_eq_zero, by rwa [← linearLift_linearCoeff hlin, substAxioms_linearLift]⟩,
        hlin⟩⟩

/-- Lifting `m` multipliers each computed within `s` nodes produces a circuit for `linearLift G`
within `m * (s + 3) + 1` nodes [GrochowPitassi2018]. -/
theorem computedWithin_linearLift {m : ℕ} {G : Fin m → MvPolynomial V R} {s : ℕ}
    (hG : ∀ i, ComputedWithin (G i) s) :
    ComputedWithin (linearLift G) (m * (s + 3) + 1) :=
  (ComputedWithin.sum Finset.univ fun i _ =>
    ((hG i).rename Sum.inl).mul (computedWithin_X (Sum.inr i))).mono
    (le_of_eq (by simp only [Finset.card_univ, Fintype.card_fin]))

/-- Appending extra unused axioms to `F` preserves `RefutableInLinearSize` without increasing the
circuit size budget. -/
theorem RefutableInLinearSize.append_right {F G : List (MvPolynomial V R)} {s : ℕ}
    (h : RefutableInLinearSize F s) : RefutableInLinearSize (F ++ G) s := by
  obtain ⟨cert, ⟨⟨_, hsub⟩, hlin⟩, hsize⟩ := h
  let emb : Fin F.length → Fin (F ++ G).length := Fin.castLE (by simp)
  let cert' : Certificate V R (F ++ G).length :=
    ⟨cert.inputCount, Sum.map id emb ∘ cert.wireVar, cert.circuit⟩
  have hpoly : cert'.poly = rename (Sum.map id emb) cert.poly := by
    simp only [Certificate.poly, cert', rename_rename]
  have hlin' : IsLinearInAxioms cert'.poly := by
    rw [hpoly, ← linearLift_linearCoeff hlin, linearLift, map_sum]
    exact Finset.sum_induction _ _ (fun _ _ hp hq => hp.add hq) isLinearInAxioms_zero fun i _ => by
      rw [map_mul, rename_rename, rename_X]
      exact (isLinearInAxioms_X_inr (emb i)).rename_inl_mul _
  refine ⟨cert', ⟨⟨hlin'.substZero_eq_zero, ?_⟩, hlin'⟩, hsize⟩
  rw [hpoly, substAxioms, aeval_rename,
    show Sum.elim X (F ++ G).get ∘ Sum.map id emb = Sum.elim X F.get from
      funext fun | .inl _ => rfl | .inr i => List.getElem_append_left i.isLt]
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
  exact ⟨fun hG => ⟨G - G₀, hG, add_sub_cancel G₀ G⟩, fun ⟨_, hS, h⟩ => h ▸ by simpa using hS⟩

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
  refine ⟨fun ⟨C, hC, hCs⟩ => ?_, fun ⟨S, hS, hcw⟩ => ?_⟩
  · obtain ⟨hlin, hsub⟩ := (isLinearProof_iff_sub_mem_syzygySubmodule h₀).1 hC
    refine ⟨linearCoeff C.poly - G₀, hsub, ?_⟩
    rw [add_sub_cancel, linearLift_linearCoeff hlin]
    exact (exists_certificate_iff_computedWithin C.poly s).1 ⟨C, rfl, hCs⟩
  · obtain ⟨C, hCpoly, hCs⟩ := (exists_certificate_iff_computedWithin _ s).2 hcw
    refine ⟨C, (isLinearProof_iff_sub_mem_syzygySubmodule h₀).2 ?_, hCs⟩
    rw [hCpoly, show linearCoeff (linearLift (G₀ + S)) - G₀ = S from funext fun i => by simp]
    exact ⟨isLinearInAxioms_linearLift _, hS⟩

/-- **Coordinate-wise syzygy-coset lower-bound transfer**: if every element `G₀ + S` of the syzygy
coset has at least one multiplier coordinate requiring more than `5 * s` arithmetic circuit nodes,
then `F` has no `IPS_LIN` refutation of size at most `s`. -/
theorem not_refutableInLinearSize_of_forall_syzygy_coord {F : List (MvPolynomial V R)}
    {G₀ : Fin F.length → MvPolynomial V R} (h₀ : NS.IsProof F G₀ 1) {s : ℕ}
    (hlb : ∀ S ∈ syzygySubmodule F, ∃ i : Fin F.length, ¬ ComputedWithin ((G₀ + S) i) (5 * s)) :
    ¬ RefutableInLinearSize F s := fun href =>
  let ⟨S, hS, hcw⟩ := (refutableInLinearSize_iff_exists_syzygy h₀ s).1 href
  let ⟨i, hi⟩ := hlb S hS
  hi (by simpa only [linearCoeff_linearLift] using computedWithin_linearCoeff hcw i)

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

private theorem mem_relationIdeal_iff {m : ℕ} (g : Fin m → MvPolynomial V R)
    {P : MvPolynomial (V ⊕ Fin m) R} :
    P ∈ Ideal.span (Set.range fun i : Fin m => X (Sum.inr i) - rename Sum.inl (g i)) ↔
      aeval (Sum.elim X g) P = 0 := by
  set I := Ideal.span (Set.range fun i : Fin m => X (Sum.inr i) - rename Sum.inl (g i))
  refine ⟨fun hP => ?_, fun h0 => ?_⟩
  · refine (Ideal.span_le (I := RingHom.ker
        (aeval (Sum.elim X g) : MvPolynomial (V ⊕ Fin m) R →ₐ[R] MvPolynomial V R).toRingHom)).2
        ?_ hP
    rintro _ ⟨i, rfl⟩
    simp [aeval_rename, Function.comp_def, aeval_X_left_apply]
  · have heq : Ideal.Quotient.mk I =
        (Ideal.Quotient.mk I).comp ((rename Sum.inl).comp (aeval (Sum.elim X g))).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [algebraMap_eq]
      · rintro (v | i)
        · simp
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            AlgHom.comp_apply, aeval_X, Sum.elim_inr]
          exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
    simpa [h0, Ideal.Quotient.eq_zero_iff_mem] using DFunLike.congr_fun heq P

/-- `P` belongs to `placeholderIdeal V R m` iff `substZero P = 0`. -/
theorem mem_placeholderIdeal_iff {m : ℕ} {P : MvPolynomial (V ⊕ Fin m) R} :
    P ∈ placeholderIdeal V R m ↔ substZero P = 0 := by
  simpa only [placeholderIdeal, substZero, Pi.zero_apply, map_zero, sub_zero] using
    mem_relationIdeal_iff (0 : Fin m → MvPolynomial V R) (P := P)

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
  simp only [IsProof, mem_zeroCertificateIdeal_iff, substZero, substAxioms, map_sub, sub_eq_zero,
    show aeval (Sum.elim X (0 : Fin F.length → MvPolynomial V R)) P₀ = 0 from h₀.1,
    show aeval (Sum.elim X F.get) P₀ = q from h₀.2]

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
  simp only [substZero, substAxioms, map_sub, map_one, sub_eq_self, sub_eq_zero,
    eq_comm (a := (1 : MvPolynomial V R))]

/-- **Coset circuit-size characterization of general `IPS`**: given any base refutation polynomial
`P₀`, `F` is `IPS`-refutable within `s` nodes iff some `P₀ + Z` with `Z ∈ zeroCertificateIdeal F`
is computed within `s` nodes. -/
theorem refutableInSize_iff_exists_zeroCertificate {F : List (MvPolynomial V R)}
    {P₀ : MvPolynomial (V ⊕ Fin F.length) R}
    (h₀ : substZero P₀ = 0 ∧ substAxioms F P₀ = 1) (s : ℕ) :
    RefutableInSize F s ↔ ∃ Z ∈ zeroCertificateIdeal F, ComputedWithin (P₀ + Z) s := by
  refine ⟨fun ⟨C, hC, hCs⟩ => ?_, fun ⟨Z, hZ, hcw⟩ => ?_⟩
  · refine ⟨C.poly - P₀, (isProof_iff_sub_mem_zeroCertificateIdeal h₀ C).1 hC, ?_⟩
    rw [add_sub_cancel]
    exact (exists_certificate_iff_computedWithin C.poly s).1 ⟨C, rfl, hCs⟩
  · obtain ⟨C, hCpoly, hCs⟩ := (exists_certificate_iff_computedWithin _ s).2 hcw
    exact ⟨C, (isProof_iff_sub_mem_zeroCertificateIdeal h₀ C).2
        (by rwa [hCpoly, add_sub_cancel_left]),
      hCs⟩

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

/-- **Soundness of geometric `IPS`** [GrochowPitassi2018]: over any nontrivial commutative ring, a
geometric refutation polynomial rules out common zeros of `F`. -/
theorem IsGeometricRefutationPoly.not_exists_common_zero [Nontrivial R]
    {F : List (MvPolynomial V R)} {P : MvPolynomial (Fin F.length) R}
    (h : IsGeometricRefutationPoly F P) :
    ¬ ∃ x : V → R, ∀ f ∈ F, MvPolynomial.eval x f = 0 := by
  rintro ⟨x, hx⟩
  have hev := congrArg (MvPolynomial.eval x) h.2
  rw [map_zero, ← aeval_eq_eval, comp_aeval_apply] at hev
  rw [show (fun i => aeval x (F.get i)) = 0 from funext fun i => hx _ (List.get_mem F i),
    aeval_eq_eval, h.1] at hev
  exact one_ne_zero hev

/-- Geometric `IPS` refutation polynomials are closed under multiplication [GrochowPitassi2018]. -/
theorem IsGeometricRefutationPoly.mul {F : List (MvPolynomial V R)}
    {P Q : MvPolynomial (Fin F.length) R}
    (hP : IsGeometricRefutationPoly F P) (hQ : IsGeometricRefutationPoly F Q) :
    IsGeometricRefutationPoly F (P * Q) :=
  ⟨by rw [map_mul, hP.1, hQ.1, mul_one], by rw [map_mul, hP.2, zero_mul]⟩

private theorem substZero_rename_inr {m : ℕ} (P : MvPolynomial (Fin m) R) :
    substZero (rename (Sum.inr : Fin m → V ⊕ Fin m) P) = C (MvPolynomial.eval 0 P) := by
  rw [substZero, aeval_rename, ← aeval_eq_eval, ← algebraMap_eq,
    ← Algebra.ofId_apply (R := R) (A := MvPolynomial V R), comp_aeval_apply]
  congr 2
  funext _
  simp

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
  simp only [IsGeometricRefutationPoly, substZero, substAxioms, map_sub, map_one,
    show aeval (Sum.elim X (0 : Fin F.length → MvPolynomial V R)) (rename Sum.inr P) =
        C (MvPolynomial.eval 0 P) from substZero_rename_inr P,
    aeval_rename, Function.comp_def, Sum.elim_inr, sub_eq_zero, sub_eq_self]
  rw [← C_1, C_inj, eq_comm (a := (1 : R))]

private theorem computedWithin_one_sub {σ : Type*} {P : MvPolynomial σ R} {s : ℕ}
    (hP : ComputedWithin P s) : ComputedWithin (1 - P) (s + 4) := by
  rw [show (1 - P : MvPolynomial σ R) = C 1 + C (-1) * P by simp [sub_eq_add_neg]]
  exact ((computedWithin_C (1 : R)).add ((computedWithin_C (-1 : R)).mul hP)).mono (by omega)

/-- **Embedding of geometric `IPS` into general `IPS`** [GrochowPitassi2018]: every geometric
refutation of node size at most `s` compiles into a general `IPS` refutation `1 - rename Sum.inr P`
of node size at most `s + 4`. -/
theorem RefutableInSize.of_geometricallyRefutableInSize {F : List (MvPolynomial V R)} {s : ℕ}
    (h : GeometricallyRefutableInSize F s) : RefutableInSize F (s + 4) := by
  obtain ⟨P, hP, hcw⟩ := h
  obtain ⟨cert, hCpoly, hCs⟩ :=
    (exists_certificate_iff_computedWithin _ (s + 4)).2
      (computedWithin_one_sub (hcw.rename Sum.inr))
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
  have hev := congrArg (MvPolynomial.eval x) (mem_geometricSyzygyIdeal_iff.1 hQ)
  rw [map_zero, ← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval] at hev
  exact hev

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
    sub_eq_zero, h₀.1, h₀.2]

/-- **Coset circuit-size characterization of geometric `IPS`**. -/
theorem geometricallyRefutableInSize_iff_exists_geometricZeroCertificate
    {F : List (MvPolynomial V R)} {P₀ : MvPolynomial (Fin F.length) R}
    (h₀ : IsGeometricRefutationPoly F P₀) (s : ℕ) :
    GeometricallyRefutableInSize F s ↔
      ∃ Z ∈ geometricZeroCertificateIdeal F, ComputedWithin (P₀ + Z) s :=
  ⟨fun ⟨P, hP, hcw⟩ => ⟨P - P₀,
      (isGeometricRefutationPoly_iff_sub_mem_geometricZeroCertificateIdeal h₀).1 hP,
      by rwa [add_sub_cancel]⟩,
    fun ⟨Z, hZ, hcw⟩ => ⟨P₀ + Z,
      (isGeometricRefutationPoly_iff_sub_mem_geometricZeroCertificateIdeal h₀).2
        (by rwa [add_sub_cancel_left]), hcw⟩⟩

end GeometricIPS

/-! ### 5. Greedy Boolean-cube `VNP` certificate identity -/

section GreedyVNP

variable {V : Type*} {R : Type u} [CommRing R]

/-- **Boolean-cube partition of unity** [GrochowPitassi2018]: over any commutative ring `R` and
finite variable type `V`, `∑ e : V → Bool, indicatorPoly e = 1` as a formal identity in
`MvPolynomial V R` (without Boolean axioms `xᵥ² - xᵥ`). -/
theorem sum_indicatorPoly_eq_one [Fintype V] [DecidableEq V] :
    (∑ e : V → Bool, (indicatorPoly e : MvPolynomial V R)) = 1 := by
  rw [show (∑ e : V → Bool, (indicatorPoly e : MvPolynomial V R)) =
      ∏ v : V, ∑ b : Bool, (if b then X v else 1 - X v : MvPolynomial V R) from
    (Fintype.prod_sum fun (v : V) (b : Bool) =>
      (if b then X v else 1 - X v : MvPolynomial V R)).symm]
  exact Finset.prod_eq_one fun v _ => by simp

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
    obtain ⟨hl_notMem, hc_nodup⟩ := List.nodup_cons.1 hc
    simp only [Clause.eval, List.any_cons, Bool.or_eq_false_iff, Literal.eval,
      beq_eq_false_iff_ne] at he
    obtain ⟨hvb, hc_false⟩ := he
    have hv_notMem : v ∉ (c.map Prod.fst).toFinset := fun hv => by
      obtain ⟨⟨v', b'⟩, hmem, hv'⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
      cases hv'
      have hvb' : e v' ≠ b' := fun heq =>
        List.any_eq_false.1 hc_false _ hmem (by simp [Literal.eval, heq])
      have hbb' : b' = b := by cases e v' <;> cases b <;> cases b' <;> simp_all
      exact hl_notMem (hbb' ▸ hmem)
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
  refine ⟨fun ⟨q, hq⟩ => ?_, fun he =>
    ⟨clauseComplementPoly c e, (toBoolPoly_mul_clauseComplementPoly hc he).symm⟩⟩
  have hev := congrArg (MvPolynomial.eval (bitPoint e)) hq
  cases hce : c.eval e
  · rfl
  · simp [eval_indicatorPoly, Clause.eval_toBoolPoly, hce] at hev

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
  calc (∑ i : Fin (φ.toBoolPolys R).length,
          (φ.toBoolPolys R).get i * partitionMultiplier φ part i)
      = ∑ j : Fin φ.length, ∑ e ∈ Finset.univ.filter (fun e => part e = j),
          (φ.get j).toBoolPoly R * clauseComplementPoly (φ.get j) e := by
        rw [← Fin.sum_congr' _ (List.length_map (Clause.toBoolPoly R))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (φ.toBoolPolys R).get i = (φ.get (i.cast (List.length_map _))).toBoolPoly R from
          List.getElem_map (f := Clause.toBoolPoly R), partitionMultiplier, Finset.mul_sum]
    _ = ∑ j : Fin φ.length, ∑ e ∈ Finset.univ.filter (fun e => part e = j),
          (indicatorPoly e : MvPolynomial V R) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he =>
          (Finset.mem_filter.1 he).2 ▸
            toBoolPoly_mul_clauseComplementPoly (hnodup _ (List.get_mem φ (part e))) (hpart e)
    _ = 1 := (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).trans
        sum_indicatorPoly_eq_one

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
    · push Not at hprev
      obtain ⟨j, hji, hjf⟩ := hprev
      refine Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ j, hji⟩) ?_
      rw [Clause.eval_toBoolPoly, Bool.eq_false_iff.2 hjf]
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
  have hex (e : V → Bool) : ∃ k, ∃ hk : k < φ.length, (φ.get ⟨k, hk⟩).eval e = false := by
    obtain ⟨c, hc, hce⟩ := List.all_eq_false.1 (Bool.eq_false_iff.2 fun ht => hunsat ⟨e, ht⟩)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hc
    exact ⟨i.val, i.isLt, Bool.eq_false_iff.2 hce⟩
  let part (e : V → Bool) : Fin φ.length := ⟨Nat.find (hex e), (Nat.find_spec (hex e)).1⟩
  have hpart (e : V → Bool) : (φ.get (part e)).eval e = false := (Nat.find_spec (hex e)).2
  have hmin (e : V → Bool) (j : Fin φ.length) (hj : j < part e) : (φ.get j).eval e = true :=
    Bool.eq_true_of_not_eq_false fun hf => Nat.find_min (hex e) hj ⟨j.isLt, hf⟩
  suffices greedyMultiplier (R := R) φ = partitionMultiplier φ part from
    this ▸ ns_isProof_partitionMultiplier hnodup hpart
  funext i
  let idx : Fin φ.length := i.cast (List.length_map _)
  simp only [greedyMultiplier, partitionMultiplier, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [greedyIndicator_eq_ite]
  have hiff :
      ((φ.get idx).eval e = false ∧ ∀ j : Fin φ.length, j < idx → (φ.get j).eval e = true) ↔
        part e = idx :=
    ⟨fun ⟨hidx, hprev⟩ => le_antisymm
        (le_of_not_gt fun hgt => Bool.false_ne_true (hidx.symm.trans (hmin e idx hgt)))
        (le_of_not_gt fun hlt => Bool.false_ne_true ((hpart e).symm.trans (hprev (part e) hlt))),
      fun hpe => hpe ▸ ⟨hpart e, hmin e⟩⟩
  dsimp only [idx] at hiff
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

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
  rw [aeval_rename, ← aeval_eq_eval, ← algebraMap_eq,
    ← Algebra.ofId_apply (R := R) (A := MvPolynomial (V ⊕ Fin m) R), comp_aeval_apply]
  rfl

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
  have hm_eq : (φ.toBoolPolys R).length = φ.length := List.length_map (Clause.toBoolPoly R)
  calc _ = ∑ i : Fin φ.length, ∑ e : V → Bool,
        (X (Sum.inr (i.cast hm_eq.symm)) : MvPolynomial (V ⊕ Fin (φ.toBoolPolys R).length) R) *
          (C (greedyIndicator R φ e i) * rename Sum.inl (clauseComplementPoly (φ.get i) e)) := by
        simp only [greedySummandPoly, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
        simp only [map_mul, map_prod, map_sub, map_one, aeval_X, Sum.elim_inl,
          aeval_rename_inr_bitPoint, aeval_bitMatchPoly, greedyIndicator, clauseComplementPoly,
          mul_assoc]
    _ = ∑ i : Fin φ.length,
          rename Sum.inl (∑ e : V → Bool,
              C (greedyIndicator R φ e i) * clauseComplementPoly (φ.get i) e) *
            X (Sum.inr (i.cast hm_eq.symm)) := by
        sum_ring [map_sum, map_mul, rename_C]
    _ = greedyCertificatePoly φ := by
        unfold greedyCertificatePoly linearLift
        rw [← Fin.sum_congr' _ hm_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (i.cast hm_eq).cast hm_eq.symm = i from Fin.ext rfl]
        rfl

/-- Explicit polynomial total-degree bound on `greedySummandPoly φ` [GrochowPitassi2018]. -/
theorem totalDegree_greedySummandPoly_le [Fintype V] [DecidableEq V] {φ : CNF V} {w : ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ w) :
    (greedySummandPoly (R := R) φ).totalDegree ≤ 1 + φ.length * w + 2 * Fintype.card V := by
  total_degree [greedySummandPoly, bitMatchPoly]
  rename_i i _
  have hci : ((φ.get i).toBoolPoly R).totalDegree ≤ w :=
    (Clause.totalDegree_toBoolPoly_le _).trans (hw _ (List.get_mem φ i))
  have hcard : (Finset.univ.filter (· < i)).card ≤ φ.length - 1 :=
    (Finset.card_le_card fun j hj => Finset.mem_erase.2
      ⟨ne_of_lt (Finset.mem_filter.1 hj).2, Finset.mem_univ j⟩).trans (by simp)
  have hpref : ∑ j with j < i, ((φ.get j).toBoolPoly R).totalDegree ≤ (φ.length - 1) * w :=
    (Finset.sum_le_card_nsmul _ _ w fun j _ =>
      (Clause.totalDegree_toBoolPoly_le _).trans (hw _ (List.get_mem φ j))).trans
        (Nat.mul_le_mul_right w hcard)
  have hcomp := Finset.card_le_univ (Finset.univ \ ((φ.get i).map Prod.fst).toFinset)
  have := Nat.sub_add_cancel (Nat.succ_le_of_lt i.pos)
  nlinarith

private theorem computedWithin_clause_toBoolPoly (c : Clause V) :
    ComputedWithin (c.toBoolPoly R) (6 * c.length + 1) := by
  induction c with
  | nil => simpa using computedWithin_C (σ := V) (1 : R)
  | cons l c ih =>
    rw [Clause.toBoolPoly_cons, List.length_cons]
    have hlit : ComputedWithin (1 - l.truthPoly R) 5 := by
      obtain ⟨v, b⟩ := l
      cases b with
      | true => simpa [Literal.truthPoly] using computedWithin_one_sub (computedWithin_X (K := R) v)
      | false =>
        simpa [Literal.truthPoly] using (computedWithin_X (K := R) v).mono (by omega : 1 ≤ 5)
    exact (hlit.mul ih).mono (by omega)

private theorem computedWithin_bitMatchPoly {m : ℕ} (v : V) :
    ComputedWithin (bitMatchPoly (R := R) (m := m) v) 15 :=
  (((computedWithin_X _).mul (computedWithin_X _)).add
    ((computedWithin_one_sub (computedWithin_X _)).mul
      (computedWithin_one_sub (computedWithin_X _)))).mono (by omega)

/-- Explicit polynomial arithmetic circuit-size bound on `greedySummandPoly φ`
[GrochowPitassi2018]. -/
theorem computedWithin_greedySummandPoly [Fintype V] [DecidableEq V] {φ : CNF V} {w : ℕ}
    (hw : ∀ c ∈ φ, c.length ≤ w) :
    ComputedWithin (greedySummandPoly (R := R) φ)
      (φ.length * (6 * w + φ.length * (6 * w + 6) + 16 * Fintype.card V + 8) + 1) := by
  refine (ComputedWithin.sum (s := 6 * w + φ.length * (6 * w + 6) + 16 * Fintype.card V + 7)
      Finset.univ fun i _ => ?_).mono
    (le_of_eq (by simp only [Finset.card_univ, Fintype.card_fin]))
  have hclause (j : Fin φ.length) :
      ComputedWithin (rename (Sum.inr : V → (V ⊕ Fin (φ.toBoolPolys R).length) ⊕ V)
        ((φ.get j).toBoolPoly R)) (6 * w + 1) :=
    ((computedWithin_clause_toBoolPoly (φ.get j)).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (hw _ (List.get_mem φ j))) 1)).rename Sum.inr
  have hpref : ComputedWithin (∏ j ∈ Finset.univ.filter (· < i),
        (1 - rename (Sum.inr : V → (V ⊕ Fin (φ.toBoolPolys R).length) ⊕ V)
          ((φ.get j).toBoolPoly R))) (φ.length * (6 * w + 6) + 1) :=
    (ComputedWithin.prod _ fun j _ => computedWithin_one_sub (hclause j)).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_right _
        ((Finset.card_filter_le _ _).trans (by simp))) 1)
  have hcomp : ComputedWithin (∏ v ∈ Finset.univ \ ((φ.get i).map Prod.fst).toFinset,
        bitMatchPoly (R := R) (m := (φ.toBoolPolys R).length) v) (16 * Fintype.card V + 1) :=
    (ComputedWithin.prod _ fun v _ => computedWithin_bitMatchPoly v).mono <| by
      rw [mul_comm 16]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right 16 (Finset.card_le_univ _)) 1
  exact ((computedWithin_X _).mul (((hclause i).mul hpref).mul hcomp)).mono (by omega)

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
  have heq : (aeval (fun i => Sum.elim X C (booleanAssignment e i))).comp
        (rename (summandVarEquiv n m)) =
      (rename finSumFinEquiv).comp (aeval (Sum.elim X (fun v : Fin n =>
        (C (bitVal R (e v)) : MvPolynomial (Fin n ⊕ Fin m) R)))) := by
    apply MvPolynomial.algHom_ext
    rintro ((v | i) | v)
    · simp [summandVarEquiv, booleanAssignment, finSumFinEquiv]
    · simp [summandVarEquiv, booleanAssignment, finSumFinEquiv]
    · cases hev : e v <;>
        simp [summandVarEquiv, booleanAssignment, finSumFinEquiv, hev, bitVal]
  exact DFunLike.congr_fun heq Q

/-- **Grochow–Pitassi `VNP` certificate membership** [GrochowPitassi2018]: over any commutative
ring `R` (allowing ring constants, i.e., `VNP R`), for every family of duplicate-free CNFs `φ n`
with polynomially bounded variable and clause counts, the greedy Hilbert-like `IPS` certificate
family `CNF.greedyCertificateFamily R φ` belongs to `VNP R`. -/
theorem CNF.greedyCertificateFamily_mem_VNP {v : ℕ → ℕ} (φ : ∀ n, CNF (Fin (v n)))
    (hv : PolynomiallyBounded v) (hm : PolynomiallyBounded fun n => (φ n).length)
    (hnodup : ∀ n, ∀ c ∈ φ n, c.Nodup) :
    CNF.greedyCertificateFamily R φ ∈ VNP R := by
  let g (n : ℕ) : MvPolynomial (Fin ((v n + ((φ n).toBoolPolys R).length) + v n)) R :=
    rename (summandVarEquiv (v n) ((φ n).toBoolPolys R).length)
      (IPS.greedySummandPoly (R := R) (φ n))
  have hw (n : ℕ) (c : Clause (Fin (v n))) (hc : c ∈ φ n) : c.length ≤ 2 * v n := by
    rw [← List.toFinset_card_of_nodup (hnodup n c hc)]
    exact (Finset.card_le_univ _).trans_eq (by simp [mul_comm])
  have hm' : PolynomiallyBounded fun n => ((φ n).toBoolPolys R).length := by
    simpa only [CNF.toBoolPolys, List.length_map] using hm
  have hg_vp :
      (⟨fun n => (v n + ((φ n).toBoolPolys R).length) + v n, g⟩ : PolynomialFamily R) ∈ VP R := by
    rw [mem_VP_iff]
    refine ⟨⟨by fun_prop,
      PolynomiallyBounded.mono_of_le
        (g := fun n => 1 + (φ n).length * (2 * v n) + 2 * v n) (by fun_prop) fun n => ?_⟩,
      fun n => (φ n).length * (6 * (2 * v n) + (φ n).length * (6 * (2 * v n) + 6) +
        16 * v n + 8) + 1,
      by fun_prop, fun n => by
        simpa only [Fintype.card_fin] using (IPS.computedWithin_greedySummandPoly (R := R)
          (hw n)).rename (summandVarEquiv (v n) ((φ n).toBoolPolys R).length)⟩
    dsimp only
    total_degree [IPS.totalDegree_greedySummandPoly_le (R := R) (hw n)]
  refine ⟨v, g, hg_vp, fun n => ?_⟩
  change rename finSumFinEquiv (IPS.greedyCertificatePoly (R := R) (φ n)) =
    ∑ e : Fin (v n) → Bool, projection (booleanAssignment e) (g n)
  rw [← IPS.sum_eval_greedySummandPoly (φ n), map_sum]
  exact Finset.sum_congr rfl fun e _ => (projection_booleanAssignment_summand R e _).symm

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
  obtain ⟨_, b, hb, hcw⟩ :=
    mem_VP_iff.1 (hcoll (CNF.greedyCertificateFamily_mem_VNP R φ hv hm hnodup))
  refine ⟨b, hb, fun n => ?_⟩
  have hcw_poly : ComputedWithin (IPS.greedyCertificatePoly (R := R) (φ n)) (b n) := by
    simpa only [CNF.greedyCertificateFamily, rename_rename, Equiv.symm_comp_self, rename_id,
      AlgHom.id_apply] using (hcw n).rename finSumFinEquiv.symm
  obtain ⟨cert, hCpoly, hCs⟩ := (IPS.exists_certificate_iff_computedWithin _ (b n)).2 hcw_poly
  exact ⟨cert, ⟨⟨hCpoly ▸ (IPS.isLinearInAxioms_greedyCertificatePoly (φ n)).substZero_eq_zero,
    hCpoly ▸ IPS.substAxioms_greedyCertificatePoly_eq_one (hnodup n) (hunsat n)⟩,
    hCpoly ▸ IPS.isLinearInAxioms_greedyCertificatePoly (φ n)⟩, hCs⟩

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
