/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Lasker
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Noether Normalization Rank, Polynomial Prime Chains, Lasker–Noether Uniqueness, & Krull Sharpness

Strictly zero-`Real` and zero-`Complex` commutative-algebra extensions and sharpness counterexamples
over arbitrary fields (including finite fields such as `ZMod 2`) and Noetherian commutative rings,
built directly on Mathlib's `Mathlib.RingTheory.NoetherNormalization`, `Ideal.GoingUp`,
`IntegralClosure.GoingDown`, `Ideal.Colon`, `Ideal.IsPrimary`, `Lasker`, and `Filtration`:

1. **Exact-rank Noether Normalization (`noether_normalization_mvPolynomial`):**
   strengthening `exists_integral_inj_algHom_of_quotient`
   (`Mathlib.RingTheory.NoetherNormalization`) with simultaneous integrality and module-finiteness
   over `φ.range`, `AlgebraicIndependent` coordinate images, exact rank characterization
   `r = n ↔ I = ⊥`, and (for prime `I`) `r = 0 ↔ I.IsMaximal`.
2. **Lying-Over non-injective sharpness & exact finite polynomial prime chains:**
   concrete sharpness counterexample `lying_over_zmod6_zmod2_counterexample` showing injectivity
   cannot be dropped from Lying-Over (`ZMod 6 →+* ZMod 2`), finite `List (Ideal R)` strict prime
   chains (`IsStrictPrimeChain`), exact maximum chain length `n + 1` in `MvPolynomial (Fin n) K`
   (`mvPolynomial_strictPrimeChain_exact`), uniqueness of the Noether normalization rank `r` as the
   exact maximum strict prime-chain length in `MvPolynomial (Fin n) K ⧸ I`, and existence of a
   length-`n + 1` strict prime chain in `MvPolynomial (Fin n) K` passing through any prime ideal `P`
   (`mvPolynomial_normalization_rank_unique_and_chain_through`).
3. **Lasker–Noether primary decomposition uniqueness & embedded non-uniqueness:**
   over Mathlib's `Submodule.IsMinimalPrimaryDecomposition` and `Submodule.colon`, explicit
   elementary localization-contraction ideal `isolatedPrimaryComp I P = {r | ∃ s ∉ P, s * r ∈ I}`
   (`mem_isolatedPrimaryComp_iff`), First Uniqueness combining colon-radical, Noetherian
   exact-colon, and component-count invariance (`noether_first_uniqueness`), Second Uniqueness
   identifying every isolated primary component with `isolatedPrimaryComp I P`
   (`noether_second_uniqueness`), and all-field embedded-component non-uniqueness on
   `(X_0 ^ 2, X_0 * X_1)` (`embedded_primary_component_nonunique`).
4. **Uniform Krull intersection & `ZMod 6` sharpness counterexample:**
   uniform and pointwise characterization `x ∈ (⨅ m : ℕ, I ^ m) ↔ ∃ a ∈ I, (1 - a) * x = 0`
   (`krull_intersection_mem_iInf_pow_iff`) and the concrete non-domain counterexample
   `Ideal.span {(2 : ZMod 6)}` with `⨅ m, I ^ m = I ≠ ⊥`
   (`krull_intersection_zmod6_counterexample`).

## References

* E. Lasker, *Zur Theorie der Moduln und Ideale*, *Math. Ann.* 60 (1905), 20–116
* E. Noether, *Idealtheorie in Ringbereichen*, *Math. Ann.* 83 (1921), 24–66
* E. Noether, *Der Endlichkeitssatz der Invarianten endlicher linearer Gruppen der
  Charakteristik p*, *Nachr. Ges. Wiss. Göttingen* (1926), 28–35
* W. Krull, *Dimensionstheorie in Stellenringen*, *J. Reine Angew. Math.* 179 (1938), 204–226
* I. S. Cohen, A. Seidenberg, *Prime ideals and integral dependence*, *Bull. Amer. Math. Soc.* 52
  (1946), 252–261
* D. Rees, *Two classical theorems of ideal theory*, *Proc. Cambridge Philos. Soc.* 52 (1956),
  155–157
* M. Nagata, *Local Rings*, Interscience, 1962
* M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.NoetherLaskerKrull

universe u v

/-! ### 1. Exact-Rank Noether Normalization over `Mathlib.RingTheory.NoetherNormalization` -/

section NoetherNormPrivate

private theorem isMaximal_bot_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : (⊥ : Ideal A).IsMaximal ↔ (⊥ : Ideal B).IsMaximal :=
  ⟨fun h => by
    have : (⊥ : Ideal A).IsMaximal := h
    simpa only [Ideal.map_bot] using Ideal.map_isMaximal_of_equiv e (p := (⊥ : Ideal A)),
   fun h => by
    have : (⊥ : Ideal B).IsMaximal := h
    simpa only [Ideal.map_bot] using Ideal.map_isMaximal_of_equiv e.symm (p := (⊥ : Ideal B))⟩

private theorem mvPolynomial_isMaximal_bot_iff {K : Type u} [Field K] (r : ℕ) :
    (⊥ : Ideal (MvPolynomial (Fin r) K)).IsMaximal ↔ r = 0 := by
  constructor
  · intro hmax
    by_contra hr
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    let I0 : Ideal (MvPolynomial (Fin (m + 1)) K) := Ideal.span {MvPolynomial.X 0}
    have hbot_lt : (⊥ : Ideal (MvPolynomial (Fin (m + 1)) K)) < I0 := by
      rw [bot_lt_iff_ne_bot]
      intro h0
      have hX : (MvPolynomial.X (R := K) (0 : Fin (m + 1))) ∈ (⊥ : Ideal _) :=
        h0 ▸ Ideal.subset_span rfl
      exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp hX)
    have hI0_ne : I0 ≠ ⊤ := by
      intro htop
      have h1 : (1 : MvPolynomial (Fin (m + 1)) K) ∈ I0 := htop ▸ Submodule.mem_top
      have hev0 : MvPolynomial.eval (fun _ : Fin (m + 1) => (0 : K)) 1 = 0 := by
        have hle : I0 ≤ RingHom.ker (MvPolynomial.eval (fun _ : Fin (m + 1) => (0 : K))) := by
          rw [Ideal.span_le]
          rintro p hp
          simp only [Set.mem_singleton_iff] at hp
          subst hp
          simp
        exact hle h1
      simp at hev0
    exact hbot_lt.ne (hmax.eq_of_le hI0_ne hbot_lt.le)
  · rintro rfl
    exact (isMaximal_bot_iff_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv).mpr
      Ideal.bot_isMaximal

private theorem isMaximal_iff_bot_isMaximal_quotient {R : Type u} [CommRing R] (I : Ideal R) :
    I.IsMaximal ↔ (⊥ : Ideal (R ⧸ I)).IsMaximal := by
  rw [Ideal.isMaximal_iff, Ideal.isMaximal_iff]
  constructor
  · rintro ⟨h1, hmax⟩
    refine ⟨fun h => h1 ((Ideal.Quotient.eq_zero_iff_mem).mp (Ideal.mem_bot.mp h)),
      fun J x hJ hx hxJ => ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hrI : r ∉ I := fun hr => hx (Ideal.mem_bot.mpr ((Ideal.Quotient.eq_zero_iff_mem).mpr hr))
    have hI_le : I ≤ J.comap (Ideal.Quotient.mk I) := fun a ha => by
      change Ideal.Quotient.mk I a ∈ J
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr ha]
      exact J.zero_mem
    have h1_mem := hmax (J.comap (Ideal.Quotient.mk I)) r hI_le hrI hxJ
    exact h1_mem
  · rintro ⟨h1, hmax⟩
    refine ⟨fun h => h1 (Ideal.mem_bot.mpr ((Ideal.Quotient.eq_zero_iff_mem).mpr h)),
      fun J x hIJ hx hxJ => ?_⟩
    have hx_ne : Ideal.Quotient.mk I x ∉ (⊥ : Ideal (R ⧸ I)) := fun h =>
      hx ((Ideal.Quotient.eq_zero_iff_mem).mp (Ideal.mem_bot.mp h))
    have h1_mem : (1 : R ⧸ I) ∈ J.map (Ideal.Quotient.mk I) :=
      hmax (J.map (Ideal.Quotient.mk I)) (Ideal.Quotient.mk I x) bot_le hx_ne
        (Ideal.mem_map_of_mem _ hxJ)
    have h1_com : (1 : R) ∈ (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) := h1_mem
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hIJ] at h1_com
    exact h1_com

private theorem algebra_isIntegral_range_of_hom {K A B : Type u} [Field K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {φ : A →ₐ[K] B} (hφ : φ.toRingHom.IsIntegral) :
    Algebra.IsIntegral φ.range B := by
  constructor
  intro b
  obtain ⟨p, hp_monic, hp_eval⟩ := hφ b
  refine ⟨p.map φ.rangeRestrict.toRingHom, hp_monic.map φ.rangeRestrict.toRingHom, ?_⟩
  rwa [Polynomial.eval₂_map]

private theorem module_finite_range_of_isIntegral_quot {K : Type u} [Field K] {n r : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I))
    (hInt : Algebra.IsIntegral φ.range (MvPolynomial (Fin n) K ⧸ I)) :
    Module.Finite φ.range (MvPolynomial (Fin n) K ⧸ I) := by
  have : Algebra.FiniteType K (MvPolynomial (Fin n) K ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have hft_R : Algebra.FiniteType φ.range (MvPolynomial (Fin n) K ⧸ I) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K φ.range (MvPolynomial (Fin n) K ⧸ I)
  have hft_hom : (algebraMap φ.range (MvPolynomial (Fin n) K ⧸ I)).FiniteType :=
    RingHom.finiteType_algebraMap.mpr hft_R
  have hint_hom : (algebraMap φ.range (MvPolynomial (Fin n) K ⧸ I)).IsIntegral :=
    hInt.isIntegral
  exact RingHom.finite_algebraMap.mp (hint_hom.to_finite hft_hom)

/-- Given `f ∈ J` (`f ≠ 0`) in `MvPolynomial (Fin (m + 1)) K` after applying
`NoetherNormalization.varChange f`, the natural map `MvPolynomial (Fin m) K →ₐ[K] ... ⧸ J` via
`Fin.succ` is integral (reusing `NoetherNormalization.varChange_leadingCoeff_isUnit`). -/
private theorem isIntegral_rename_succ_quot_of_varChange {K : Type u} [Field K] {m : ℕ}
    {f : MvPolynomial (Fin (m + 1)) K} (hf : f ≠ 0)
    (J : Ideal (MvPolynomial (Fin (m + 1)) K)) (hfJ : NoetherNormalization.varChange f f ∈ J) :
    ((Ideal.Quotient.mkₐ K J).comp
      (MvPolynomial.rename (R := K) Fin.succ)).toRingHom.IsIntegral := by
  let u := NoetherNormalization.varChange_leadingCoeff_isUnit f hf
  let p : Polynomial (MvPolynomial (Fin m) K) :=
    u.unit⁻¹.val • MvPolynomial.finSuccEquiv K m (NoetherNormalization.varChange f f)
  have hp_monic : p.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul u
  let eF : MvPolynomial (Fin (m + 1)) K →+* Polynomial (MvPolynomial (Fin m) K) :=
    (MvPolynomial.finSuccEquiv K m : MvPolynomial (Fin (m + 1)) K →+* _)
  let J' : Ideal (Polynomial (MvPolynomial (Fin m) K)) := J.map eF
  have hp_mem : p ∈ J' :=
    Submodule.smul_of_tower_mem _ u.unit⁻¹.val (Ideal.mem_map_of_mem eF hfJ)
  let hom1 : MvPolynomial (Fin m) K →ₐ[MvPolynomial (Fin m) K]
      Polynomial (MvPolynomial (Fin m) K) ⧸ J' :=
    (Ideal.Quotient.mkₐ _ J').comp (Algebra.ofId _ _)
  have h1_int : hom1.toRingHom.IsIntegral := hp_monic.quotient_isIntegral hp_mem
  let e0 : (MvPolynomial (Fin (m + 1)) K ⧸ J) ≃ₐ[K]
      (Polynomial (MvPolynomial (Fin m) K) ⧸ J') :=
    Ideal.quotientEquivAlg J J' (MvPolynomial.finSuccEquiv K m) rfl
  let e1 := e0.symm
  have hcomp_eq : e1.toAlgHom.comp (hom1.restrictScalars K) =
      (Ideal.Quotient.mkₐ K J).comp (MvPolynomial.rename (R := K) Fin.succ) := by
    apply MvPolynomial.algHom_ext
    intro j
    apply e0.injective
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom, e1,
      AlgEquiv.apply_symm_apply, hom1, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.rename_X, e0]
    change Ideal.Quotient.mk J' (Polynomial.C (MvPolynomial.X j)) =
      Ideal.quotientEquivAlg J J' (MvPolynomial.finSuccEquiv K m) rfl
        (Ideal.Quotient.mk J (MvPolynomial.X (Fin.succ j)))
    rw [Ideal.quotientEquivAlg_mk, MvPolynomial.finSuccEquiv_X_succ]
  intro y
  obtain ⟨q, hq_monic, hq_eval⟩ := h1_int (e0 y)
  refine ⟨q, hq_monic, ?_⟩
  let e1r : (Polynomial (MvPolynomial (Fin m) K) ⧸ J') →+* (MvPolynomial (Fin (m + 1)) K ⧸ J) :=
    e1.toRingHom
  have hrh : e1r.comp hom1.toRingHom =
      ((Ideal.Quotient.mkₐ K J).comp (MvPolynomial.rename (R := K) Fin.succ)).toRingHom :=
    RingHom.ext fun a => AlgHom.congr_fun hcomp_eq a
  rw [← hrh, ← e0.symm_apply_apply y]
  change Polynomial.eval₂ (e1r.comp hom1.toRingHom) (e1r (e0 y)) q = 0
  rw [← Polynomial.hom_eval₂, hq_eval, map_zero]

end NoetherNormPrivate

/-- **Exact-rank Noether Normalization (strengthening `Mathlib.RingTheory.NoetherNormalization`):**
for every field `K` (finite or infinite, including `ZMod 2`), every `n : ℕ`, and every proper
ideal `I : Ideal (MvPolynomial (Fin n) K)` (`I ≠ ⊤`), there exist `r ≤ n` and an injective
`K`-algebra map `φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)` such that the
quotient is both integral and module-finite over `φ.range`, with algebraically independent
coordinate images, `r = n ↔ I = ⊥`, and (when `I` is prime) `r = 0 ↔ I.IsMaximal`. -/
theorem noether_normalization_mvPolynomial {K : Type u} [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) (hI : I ≠ ⊤) :
    ∃ (r : ℕ) (φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)),
      r ≤ n ∧
        Function.Injective φ ∧
        Algebra.IsIntegral φ.range (MvPolynomial (Fin n) K ⧸ I) ∧
        Module.Finite φ.range (MvPolynomial (Fin n) K ⧸ I) ∧
        AlgebraicIndependent K (fun i : Fin r => φ (MvPolynomial.X i)) ∧
        (r = n ↔ I = ⊥) ∧
        (I.IsPrime → (r = 0 ↔ I.IsMaximal)) := by
  have hex_strict : ∃ (r : ℕ) (φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)),
      r ≤ n ∧ Function.Injective φ ∧ φ.toRingHom.IsIntegral ∧ (r = n ↔ I = ⊥) := by
    by_cases hIbot : I = ⊥
    · subst hIbot
      have hbij : Function.Bijective (Ideal.Quotient.mkₐ K (⊥ : Ideal (MvPolynomial (Fin n) K))) :=
        (Ideal.Quotient.mk_bijective_iff_eq_bot ⊥).mpr rfl
      exact ⟨n, Ideal.Quotient.mkₐ K ⊥, le_rfl, hbij.1,
        RingHom.isIntegral_of_surjective _ hbij.2, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · cases n with
      | zero =>
        exfalso
        have hmax : (⊥ : Ideal (MvPolynomial (Fin 0) K)).IsMaximal :=
          (mvPolynomial_isMaximal_bot_iff 0).mpr rfl
        exact hIbot (hmax.eq_of_le hI bot_le).symm
      | succ m =>
        obtain ⟨f, hfI, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hIbot
        let σ := NoetherNormalization.varChange f
        let J : Ideal (MvPolynomial (Fin (m + 1)) K) := I.map σ.toRingHom
        have hfJ : σ f ∈ J := Ideal.mem_map_of_mem σ.toRingHom hfI
        let ι : MvPolynomial (Fin m) K →ₐ[K] (MvPolynomial (Fin (m + 1)) K ⧸ J) :=
          (Ideal.Quotient.mkₐ K J).comp (MvPolynomial.rename (R := K) Fin.succ)
        have hι_int : ι.toRingHom.IsIntegral :=
          isIntegral_rename_succ_quot_of_varChange hf_ne J hfJ
        let eQuot : (MvPolynomial (Fin (m + 1)) K ⧸ J) ≃ₐ[K]
            (MvPolynomial (Fin (m + 1)) K ⧸ I) :=
          Ideal.quotientEquivAlg J I σ.symm (by
            change I = (I.map σ.toRingHom).map σ.symm.toRingHom
            rw [Ideal.map_map]
            have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id _ :=
              RingEquiv.symm_toRingHom_comp_toRingHom σ.toRingEquiv
            rw [hcomp, Ideal.map_id])
        let hom2 : MvPolynomial (Fin m) K →ₐ[K] (MvPolynomial (Fin (m + 1)) K ⧸ I) :=
          eQuot.toAlgHom.comp ι
        have hhom2_int : hom2.toRingHom.IsIntegral :=
          hι_int.trans _ _ (RingHom.isIntegral_of_surjective _ eQuot.surjective)
        have : Nontrivial (MvPolynomial (Fin (m + 1)) K ⧸ I) :=
          Ideal.Quotient.nontrivial_iff.mpr hI
        obtain ⟨r, hr_le, g, hg_inj, hg_int⟩ :=
          exists_integral_inj_algHom_of_quotient (RingHom.ker hom2.toRingHom)
            (RingHom.ker_ne_top hom2.toRingHom)
        let ψ := Ideal.kerLiftAlg hom2
        refine ⟨r, ψ.comp g, by omega, (Ideal.kerLiftAlg_injective hom2).comp hg_inj,
          hg_int.trans g.toRingHom ψ.toRingHom hhom2_int.kerLift,
          ⟨fun h => by omega, fun h => absurd h hIbot⟩⟩
  obtain ⟨r, φ, hr_le, hφ_inj, hφ_int_hom, hreq⟩ := hex_strict
  have hφ_int : Algebra.IsIntegral φ.range (MvPolynomial (Fin n) K ⧸ I) :=
    algebra_isIntegral_range_of_hom hφ_int_hom
  have hφ_fin : Module.Finite φ.range (MvPolynomial (Fin n) K ⧸ I) :=
    module_finite_range_of_isIntegral_quot I φ hφ_int
  have halgInd : AlgebraicIndependent K (fun i : Fin r => φ (MvPolynomial.X i)) := by
    rw [AlgebraicIndependent]
    have haeval : MvPolynomial.aeval (fun i : Fin r => φ (MvPolynomial.X i)) = φ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    rw [haeval]
    exact hφ_inj
  refine ⟨r, φ, hr_le, hφ_inj, hφ_int, hφ_fin, halgInd, hreq, fun hprime => ?_⟩
  have : I.IsPrime := hprime
  have : IsDomain (MvPolynomial (Fin n) K ⧸ I) := Ideal.Quotient.isDomain I
  let eR : MvPolynomial (Fin r) K ≃ₐ[K] φ.range := AlgEquiv.ofInjective φ hφ_inj
  have hbot_under : (⊥ : Ideal (MvPolynomial (Fin n) K ⧸ I)).under φ.range = ⊥ := by
    ext x
    simp only [Ideal.mem_under, Ideal.mem_bot]
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  have hmax_range : (⊥ : Ideal φ.range).IsMaximal ↔
      (⊥ : Ideal (MvPolynomial (Fin r) K)).IsMaximal :=
    (isMaximal_bot_iff_of_ringEquiv eR.toRingEquiv).symm
  rw [isMaximal_iff_bot_isMaximal_quotient, ← mvPolynomial_isMaximal_bot_iff (K := K) r,
    ← hmax_range, ← hbot_under]
  exact ⟨fun h => Ideal.isMaximal_of_isIntegral_of_isMaximal_under (⊥ : Ideal _) h,
    fun h => @Ideal.isMaximal_under_of_isIntegral_of_isMaximal φ.range _ _ _ _ hφ_int _ h⟩

/-! ### 2. Lying-Over Non-Injective Sharpness & Exact Polynomial Prime Chains -/

/-- A list `ps` of ideals of a commutative ring `R` is a strict prime-ideal chain if it is
nonempty, every ideal in `ps` is prime, and `ps[i] < ps[j]` whenever `i < j` (its chain length is
`ps.length - 1`). -/
@[expose] def IsStrictPrimeChain (R : Type u) [CommRing R] (ps : List (Ideal R)) : Prop :=
  ps ≠ [] ∧
    (∀ P ∈ ps, P.IsPrime) ∧
    ∀ i j : Fin ps.length, i < j → ps[i.val] < ps[j.val]

/-- **Lying-Over non-injective sharpness counterexample:** injectivity cannot be dropped from
Cohen–Seidenberg Lying-Over: for the surjective (hence integral) ring homomorphism
`ZMod 6 →+* ZMod 2`, the prime ideal `ker (ZMod 6 →+* ZMod 3)` has no prime ideal of `ZMod 2`
lying over it. -/
theorem lying_over_zmod6_zmod2_counterexample :
    ∃ P₃ : Ideal (ZMod 6), P₃.IsPrime ∧
      ¬ ∃ Q : Ideal (ZMod 2), Q.IsPrime ∧
        Q.comap (ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2)) = P₃ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let φ₃ : ZMod 6 →+* ZMod 3 := ZMod.castHom (⟨2, rfl⟩ : 3 ∣ 6) (ZMod 3)
  refine ⟨RingHom.ker φ₃, RingHom.ker_isPrime φ₃, ?_⟩
  rintro ⟨Q, _, hQ⟩
  have h2_mem : (2 : ZMod 6) ∈ Q.comap (ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2)) := by
    change ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2) 2 ∈ Q
    have h20 : ZMod.castHom (⟨3, rfl⟩ : 2 ∣ 6) (ZMod 2) 2 = 0 := by decide
    rw [h20]
    exact Q.zero_mem
  rw [hQ] at h2_mem
  have h2_ne : ZMod.castHom (⟨2, rfl⟩ : 3 ∣ 6) (ZMod 3) 2 ≠ 0 := by
    rw [map_ofNat]
    intro h0
    exact Nat.succ_ne_zero 1 (congrArg ZMod.val h0)
  exact h2_ne h2_mem

section PrimeChainPrivate

private theorem lift_prime_step_going_up {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] {P₁ P₂ : Ideal R} {Q₁ : Ideal S}
    (hP₂ : P₂.IsPrime) (hQ₁ : Q₁.IsPrime) (hle : P₁ ≤ P₂)
    (hQ₁_over : Q₁.comap (algebraMap R S) = P₁) :
    ∃ Q₂ : Ideal S, Q₂.IsPrime ∧ Q₁ ≤ Q₂ ∧ Q₂.comap (algebraMap R S) = P₂ ∧
      (P₁ < P₂ → Q₁ < Q₂) := by
  have : P₂.IsPrime := hP₂
  have : Q₁.IsPrime := hQ₁
  have hunder_le : Ideal.under R Q₁ ≤ P₂ := by
    rw [Ideal.under_def, hQ₁_over]
    exact hle
  obtain ⟨Q₂, hQ_le, hQ₂_prime, hQ₂_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime P₂ Q₁ hunder_le
  refine ⟨Q₂, hQ₂_prime, hQ_le, hQ₂_over, fun hlt => lt_of_le_of_ne hQ_le ?_⟩
  rintro rfl
  exact hlt.ne (hQ₁_over.symm.trans hQ₂_over)

private theorem isStrictPrimeChain_going_up {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (hInj : Function.Injective (algebraMap R S))
    (ps : List (Ideal R)) (hchain : IsStrictPrimeChain R ps) :
    ∃ (qs : List (Ideal S)) (hlen : qs.length = ps.length),
      IsStrictPrimeChain S qs ∧
        ∀ i : Fin ps.length,
          (qs[i.val]'(hlen.symm ▸ i.isLt)).comap (algebraMap R S) = ps[i.val] := by
  have hlift_from : ∀ (l : List (Ideal R)) (hl_ne : l ≠ []) (Q₀ : Ideal S),
      IsStrictPrimeChain R l → Q₀.IsPrime →
      Q₀.comap (algebraMap R S) = l[0]'(List.length_pos_of_ne_nil hl_ne) →
      ∃ (qs : List (Ideal S)) (hlen : qs.length = l.length),
        IsStrictPrimeChain S qs ∧
          qs[0]'(by rw [hlen]; exact List.length_pos_of_ne_nil hl_ne) = Q₀ ∧
          ∀ i : Fin l.length,
            (qs[i.val]'(hlen.symm ▸ i.isLt)).comap (algebraMap R S) = l[i.val] := by
    intro l
    induction l with
    | nil => intro hne; exact absurd rfl hne
    | cons a tl ihtl =>
      intro _ Q₀ hl hQ₀ hQ₀_over
      cases tl with
      | nil =>
        refine ⟨[Q₀], rfl, ⟨by simp, fun X hX => ?_, fun i j hij => ?_⟩, rfl, fun i => ?_⟩
        · simp only [List.mem_singleton] at hX; rw [hX]; exact hQ₀
        · have hi := i.isLt; simp only [List.length_singleton] at hi
          have hj := j.isLt; simp only [List.length_singleton] at hj
          have hlt : i.val < j.val := hij
          omega
        · have hi := i.isLt; simp only [List.length_singleton] at hi
          have hi0 : i.val = 0 := by omega
          simpa [hi0] using hQ₀_over
      | cons b tl' =>
        have htl_chain : IsStrictPrimeChain R (b :: tl') := by
          refine ⟨by simp, fun X hX => hl.right.left X (by simp [hX]), fun i j hij => ?_⟩
          have hi := i.isLt; have hj := j.isLt; have hlt' : i.val < j.val := hij
          have hlt := hl.right.right ⟨i.val + 1, by simp at hi ⊢; omega⟩
            ⟨j.val + 1, by simp at hj ⊢; omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          simpa using hlt
        have hb : b.IsPrime := hl.right.left b (by simp)
        have hab : a < b := by
          have hlt := hl.right.right ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
          simpa using hlt
        obtain ⟨Q₁, hQ₁_prime, _, hQ₁_over, hQ₀_lt⟩ :=
          lift_prime_step_going_up (R := R) (S := S) hb hQ₀ hab.le (by simpa using hQ₀_over)
        have hQ01 : Q₀ < Q₁ := hQ₀_lt hab
        obtain ⟨qs', hlen', hqs'_chain, hqs'_head, hqs'_over⟩ :=
          ihtl (by simp) Q₁ htl_chain hQ₁_prime (by simpa using hQ₁_over)
        refine ⟨Q₀ :: qs', by simp [hlen'], ?_, rfl, ?_⟩
        · refine ⟨by simp, fun X hX => ?_, fun i j hij => ?_⟩
          · rcases List.mem_cons.mp hX with rfl | hX'
            · exact hQ₀
            · exact hqs'_chain.right.left X hX'
          · have hi_lt := i.isLt; have hj_lt := j.isLt; have hij' : i.val < j.val := hij
            simp only [List.length_cons] at hi_lt hj_lt
            rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
            · have hjpos : 0 < j.val := by omega
              obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos)
              simp only [hi0, List.getElem_cons_zero, hj', List.getElem_cons_succ]
              rcases Nat.eq_zero_or_pos j' with hj'0 | hj'pos
              · simpa [hj'0] using hQ01.trans_eq hqs'_head.symm
              · have hlt' := hqs'_chain.right.right ⟨0, by rw [hlen']; simp⟩
                  ⟨j', by omega⟩ (Fin.mk_lt_mk.mpr hj'pos)
                rw [hqs'_head] at hlt'
                exact hQ01.trans hlt'
            · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
              obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val ≠ 0)
              simp only [hi', hj', List.getElem_cons_succ]
              exact hqs'_chain.right.right ⟨i', by omega⟩ ⟨j', by omega⟩
                (Fin.mk_lt_mk.mpr (by omega))
        · intro i
          have hi_lt : i.val < (b :: tl').length + 1 := by simpa using i.isLt
          rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
          · simpa [hi0] using hQ₀_over
          · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
            simpa [hi'] using hqs'_over ⟨i', by omega⟩
  have hP0_prime : (ps[0]'(List.length_pos_of_ne_nil hchain.left)).IsPrime :=
    hchain.right.left _ (List.getElem_mem _)
  have : (ps[0]'(List.length_pos_of_ne_nil hchain.left)).IsPrime := hP0_prime
  have hker : Ideal.under R (⊥ : Ideal S) ≤ ps[0]'(List.length_pos_of_ne_nil hchain.left) := by
    rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot,
      (RingHom.injective_iff_ker_eq_bot _).mp hInj]
    exact bot_le
  obtain ⟨Q₀, _, hQ₀_prime, hQ₀_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral
      (ps[0]'(List.length_pos_of_ne_nil hchain.left)) ⊥ hker
  obtain ⟨qs, hlen, hqs_chain, _, hqs_over⟩ :=
    hlift_from ps hchain.left Q₀ hchain hQ₀_prime hQ₀_over
  exact ⟨qs, hlen, hqs_chain, hqs_over⟩

private theorem isStrictPrimeChain_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) {ps : List (Ideal R)} (hps : IsStrictPrimeChain R ps) :
    IsStrictPrimeChain S (ps.map (Ideal.map e.toRingHom)) := by
  refine ⟨by simpa using hps.left, fun Q hQ => ?_, fun i j hij => ?_⟩
  · rw [List.mem_map] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    have : P.IsPrime := hps.right.left P hP
    exact Ideal.map_isPrime_of_equiv e
  · simp only [List.getElem_map]
    have hlt := hps.right.right ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩
      (Fin.mk_lt_mk.mpr hij)
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
    have h1 := congrArg (Ideal.map e.symm.toRingHom) heq
    simp only [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id] at h1
    exact h1

private theorem isStrictPrimeChain_comap_integral {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] {qs : List (Ideal S)} (hqs : IsStrictPrimeChain S qs) :
    IsStrictPrimeChain R (qs.map (Ideal.comap (algebraMap R S))) := by
  refine ⟨by simpa using hqs.left, fun P hP => ?_, fun i j hij => ?_⟩
  · rw [List.mem_map] at hP
    obtain ⟨Q, hQ, rfl⟩ := hP
    have : Q.IsPrime := hqs.right.left Q hQ
    exact Ideal.IsPrime.comap (algebraMap R S)
  · simp only [List.getElem_map]
    have hlt := hqs.right.right ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩
      (Fin.mk_lt_mk.mpr hij)
    have : (qs[i.val]'(by simpa using i.isLt)).IsPrime := hqs.right.left _ (List.getElem_mem _)
    exact Ideal.IsIntegral.under_lt_under (R := R) hlt

private theorem isStrictPrimeChain_cons_bot {R : Type u} [CommRing R] [IsDomain R]
    {ps : List (Ideal R)} (hps : IsStrictPrimeChain R ps)
    (hpos : ∀ P ∈ ps, (⊥ : Ideal R) < P) :
    IsStrictPrimeChain R (⊥ :: ps) := by
  refine ⟨by simp, fun P hP => ?_, fun i j hij => ?_⟩
  · rcases List.mem_cons.mp hP with rfl | hP'
    · exact Ideal.isPrime_bot
    · exact hps.right.left P hP'
  · have hi_lt := i.isLt; have hj_lt := j.isLt; have hij' : i.val < j.val := hij
    simp only [List.length_cons] at hi_lt hj_lt
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val ≠ 0)
      simp only [hi0, hj', List.getElem_cons_zero, List.getElem_cons_succ]
      exact hpos _ (List.getElem_mem _)
    · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val ≠ 0)
      simp only [hi', hj', List.getElem_cons_succ]
      exact hps.right.right ⟨i', by omega⟩ ⟨j', by omega⟩ (Fin.mk_lt_mk.mpr (by omega))

private theorem isStrictPrimeChain_tail {R : Type u} [CommRing R] {P : Ideal R}
    {ps : List (Ideal R)} (hps : IsStrictPrimeChain R (P :: ps)) (hne : ps ≠ []) :
    IsStrictPrimeChain R ps := by
  refine ⟨hne, fun Q hQ => hps.right.left Q (List.mem_cons_of_mem P hQ), fun i j hij => ?_⟩
  have hij' : i.val < j.val := hij
  have hlt := hps.right.right ⟨i.val + 1, by simp⟩ ⟨j.val + 1, by simp⟩
    (Fin.mk_lt_mk.mpr (by omega))
  simpa using hlt

private theorem isStrictPrimeChain_mvPolynomial_length_le {K : Type u} [Field K] :
    ∀ (n : ℕ) (ps : List (Ideal (MvPolynomial (Fin n) K))),
      IsStrictPrimeChain (MvPolynomial (Fin n) K) ps → ps.length ≤ n + 1
  | 0, ps, hps => by
    have hall : ∀ P ∈ ps, P = ⊥ := fun P hP => by
      have : (⊥ : Ideal (MvPolynomial (Fin 0) K)).IsMaximal :=
        (mvPolynomial_isMaximal_bot_iff 0).mpr rfl
      exact (Ideal.IsMaximal.eq_of_le inferInstance (hps.right.left P hP).ne_top bot_le).symm
    by_contra hgt
    have hlt := hps.right.right ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have h0 := hall _ (List.getElem_mem (by omega : 0 < ps.length))
    have h1 := hall _ (List.getElem_mem (by omega : 1 < ps.length))
    rw [h0, h1] at hlt
    exact lt_irrefl _ hlt
  | m + 1, ps, hps => by
    cases ps with
    | nil => simp
    | cons P₀ rest =>
      cases rest with
      | nil => simp
      | cons P₁ tail =>
        have hP₀_lt : P₀ < P₁ := by
          have h := hps.right.right ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
          simpa using h
        have hP₁_ne_bot : P₁ ≠ ⊥ := fun h => by
          rw [h] at hP₀_lt
          exact not_lt_bot hP₀_lt
        have hP₁_ne_top : P₁ ≠ ⊤ := (hps.right.left P₁ (by simp)).ne_top
        obtain ⟨r, φ, hr_le, hφ_inj, hφ_int, _, _, hreq, _⟩ :=
          noether_normalization_mvPolynomial (K := K) (m + 1) P₁ hP₁_ne_top
        have hr_lt : r < m + 1 := lt_of_le_of_ne hr_le fun h => hP₁_ne_bot (hreq.mp h)
        have htail_chain : IsStrictPrimeChain (MvPolynomial (Fin (m + 1)) K) (P₁ :: tail) :=
          isStrictPrimeChain_tail hps (by simp)
        let mk := Ideal.Quotient.mk P₁
        have hq_chain : IsStrictPrimeChain (MvPolynomial (Fin (m + 1)) K ⧸ P₁)
            ((P₁ :: tail).map (Ideal.map mk)) := by
          refine ⟨by simp, fun Q hQ => ?_, fun i j hij => ?_⟩
          · rw [List.mem_map] at hQ
            obtain ⟨P, hP, rfl⟩ := hQ
            have hP_prime : P.IsPrime := htail_chain.right.left P hP
            have hle : RingHom.ker mk ≤ P := by
              rw [Ideal.mk_ker]
              obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hP
              rcases Nat.eq_zero_or_pos k with hk0 | hkpos
              · simp only [hk0, List.getElem_cons_zero] at hk_eq; rw [← hk_eq]
              · have hlt := htail_chain.right.right ⟨0, by simp⟩ ⟨k, hk_lt⟩
                  (Fin.mk_lt_mk.mpr hkpos)
                simpa [hk_eq] using hlt.le
            have hle' : Ideal.comap mk ⊥ ≤ P := by
              rwa [← RingHom.ker_eq_comap_bot]
            exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hle'
          · simp only [List.getElem_map]
            have hlt := htail_chain.right.right ⟨i.val, by simpa using i.isLt⟩
              ⟨j.val, by simpa using j.isLt⟩ (Fin.mk_lt_mk.mpr hij)
            have hle_i : P₁ ≤ (P₁ :: tail)[i.val]'(by simpa using i.isLt) := by
              rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
              · simp [hi0]
              · exact (htail_chain.right.right ⟨0, by simp⟩ ⟨i.val, by simpa using i.isLt⟩
                  (Fin.mk_lt_mk.mpr hipos)).le
            have hle_j : P₁ ≤ (P₁ :: tail)[j.val]'(by simpa using j.isLt) := hle_i.trans hlt.le
            refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq => hlt.ne ?_
            have hcom := congrArg (Ideal.comap mk) heq
            rw [Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective,
              Ideal.comap_map_of_surjective mk Ideal.Quotient.mk_surjective,
              ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
              sup_eq_left.mpr hle_i, sup_eq_left.mpr hle_j] at hcom
            exact hcom
        have hcom_range := isStrictPrimeChain_comap_integral (R := φ.range) hq_chain
        let eR : MvPolynomial (Fin r) K ≃ₐ[K] φ.range := AlgEquiv.ofInjective φ hφ_inj
        have hcom_r := isStrictPrimeChain_map_ringEquiv eR.symm.toRingEquiv hcom_range
        have hle_r := isStrictPrimeChain_mvPolynomial_length_le r _ hcom_r
        simp only [List.length_map, List.length_cons] at hle_r ⊢
        omega

private theorem monomial_eq_X_mul_sub {R : Type u} [CommRing R] {σ : Type*}
    (α : σ →₀ ℕ) (a : R) (i : σ) (hα : 0 < α i) :
    MvPolynomial.monomial α a =
      MvPolynomial.X i * MvPolynomial.monomial (α - Finsupp.single i 1) a := by
  let instDec := Classical.decEq σ
  change MvPolynomial.monomial α a =
    MvPolynomial.monomial (Finsupp.single i 1) 1 *
      MvPolynomial.monomial (α - Finsupp.single i 1) a
  rw [MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun β => MvPolynomial.monomial β a) (Finsupp.ext fun j => ?_)
  simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h; omega
  · simp

private theorem coordinate_chain_isStrictPrimeChain {K : Type u} [Field K] (n : ℕ) :
    IsStrictPrimeChain (MvPolynomial (Fin n) K)
      (List.ofFn fun k : Fin (n + 1) =>
        Ideal.span {MvPolynomial.X i | (i : Fin n) (_ : i.val < k.val)}) := by
  let P (k : Fin (n + 1)) : Ideal (MvPolynomial (Fin n) K) :=
    Ideal.span {MvPolynomial.X i | (i : Fin n) (_ : i.val < k.val)}
  let π (k : Fin (n + 1)) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    MvPolynomial.aeval fun i : Fin n => if i.val < k.val then 0 else MvPolynomial.X i
  have hP_eq_ker : ∀ k : Fin (n + 1), P k = RingHom.ker (π k).toRingHom := fun k => by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro f ⟨i, hi, rfl⟩
      change π k (MvPolynomial.X i) = 0
      simp [π, hi]
    · intro f hf
      have hf0 : π k f = 0 := hf
      suffices hsub : f - π k f ∈ P k by
        simpa [hf0] using hsub
      clear hf hf0
      induction f using MvPolynomial.induction_on' with
      | monomial α a =>
        by_cases hex : ∃ i : Fin n, i.val < k.val ∧ 0 < α i
        · obtain ⟨i, hi, hαi⟩ := hex
          have hπ0 : π k (MvPolynomial.monomial α a) = 0 := by
            rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              map_prod]
            have hfac0 : π k (MvPolynomial.X i ^ α i) = 0 := by
              rw [map_pow]
              simp only [π, MvPolynomial.aeval_X, hi, ↓reduceIte]
              exact zero_pow (Nat.ne_of_gt hαi)
            rw [Finset.prod_eq_zero (Finset.mem_univ i) hfac0, mul_zero]
          rw [hπ0, sub_zero, monomial_eq_X_mul_sub α a i hαi]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
        · push Not at hex
          have hπ_id : π k (MvPolynomial.monomial α a) = MvPolynomial.monomial α a := by
            rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              map_prod]
            have hC : π k (MvPolynomial.C a) = MvPolynomial.C a := by simp [π]
            rw [hC]
            congr 1
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [map_pow]
            by_cases hi : i.val < k.val
            · have h0 : α i = 0 := Nat.eq_zero_of_le_zero (hex i hi)
              simp [h0]
            · simp [π, hi]
          rw [hπ_id, sub_self]
          exact (P k).zero_mem
      | add p q hp hq =>
        rw [map_add, show p + q - (π k p + π k q) = (p - π k p) + (q - π k q) by ring]
        exact (P k).add_mem hp hq
  refine ⟨by simp, fun Q hQ => ?_, fun i j hij => ?_⟩
  · rw [List.mem_ofFn] at hQ
    obtain ⟨k, rfl⟩ := hQ
    change (P k).IsPrime
    rw [hP_eq_ker k]
    exact RingHom.ker_isPrime (π k).toRingHom
  · simp only [List.getElem_ofFn]
    have hij' : i.val < j.val := hij
    change P ⟨i.val, by simpa using i.isLt⟩ < P ⟨j.val, by simpa using j.isLt⟩
    have hle : P ⟨i.val, by simpa using i.isLt⟩ ≤ P ⟨j.val, by simpa using j.isLt⟩ := by
      refine Ideal.span_mono ?_
      rintro f ⟨idx, hidx, rfl⟩
      exact ⟨idx, lt_trans hidx hij', rfl⟩
    refine lt_of_le_of_ne hle fun heq => ?_
    have hi_lt_n : i.val < n := by
      have hj_le : j.val < n + 1 := by simpa using j.isLt
      omega
    let idx : Fin n := ⟨i.val, hi_lt_n⟩
    have hmem_j : MvPolynomial.X idx ∈ P ⟨j.val, by simpa using j.isLt⟩ :=
      Ideal.subset_span ⟨idx, hij', rfl⟩
    rw [← heq, hP_eq_ker] at hmem_j
    change π ⟨i.val, by simpa using i.isLt⟩ (MvPolynomial.X idx) = 0 at hmem_j
    simp only [π, MvPolynomial.aeval_X, idx, lt_irrefl, ↓reduceIte] at hmem_j
    exact MvPolynomial.X_ne_zero idx hmem_j

private theorem lift_going_down_chain_aux {R S : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    (hInj : Function.Injective (algebraMap R S)) :
    ∀ (k : ℕ) (ps : List (Ideal R)) (hlen : ps.length = k) (hps : IsStrictPrimeChain R ps)
      (Q : Ideal S), Q.IsPrime →
      Q.comap (algebraMap R S) = ps[ps.length - 1]'(by
        have := List.length_pos_of_ne_nil hps.left; omega) →
      ∃ (qs : List (Ideal S)) (hlenq : qs.length = ps.length),
        IsStrictPrimeChain S qs ∧
          qs[qs.length - 1]'(by
            have := List.length_pos_of_ne_nil hps.left; omega) = Q
  | 0, ps, hlen, hps, _, _, _ => absurd (List.eq_nil_of_length_eq_zero hlen) hps.left
  | 1, ps, hlen, _, Q, hQ, _ => by
    refine ⟨[Q], by simp [hlen], ⟨by simp, fun X hX => ?_, fun i j hij => ?_⟩, by simp⟩
    · simp only [List.mem_singleton] at hX; rw [hX]; exact hQ
    · have hi := i.isLt; simp only [List.length_singleton] at hi
      have hj := j.isLt; simp only [List.length_singleton] at hj
      have hij' : i.val < j.val := hij
      omega
  | k' + 2, ps, hlen, hps, Q, hQ, hQ_over => by
    let init : List (Ideal R) := ps.dropLast
    have hinit_len : init.length = k' + 1 := by simp [init, hlen]
    have hinit_ne : init ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hinit_get : ∀ (t : ℕ) (ht : t < init.length),
        init[t] = ps[t]'(by omega) := fun t ht => List.getElem_dropLast ht
    have hinit_chain : IsStrictPrimeChain R init := by
      refine ⟨hinit_ne, fun X hX => ?_, fun i j hij => ?_⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hX
        rw [hinit_get t ht]
        exact hps.right.left _ (List.getElem_mem _)
      · rw [hinit_get i.val i.isLt, hinit_get j.val j.isLt]
        have hi := i.isLt; have hj := j.isLt; have hij' : i.val < j.val := hij
        exact hps.right.right ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          (Fin.mk_lt_mk.mpr hij')
    let P' : Ideal R := init[init.length - 1]'(by omega)
    let P : Ideal R := ps[ps.length - 1]'(by omega)
    have hP'_eq : P' = ps[k']'(by omega) := by
      simp only [P', hinit_len, Nat.add_sub_cancel]
      exact hinit_get k' (by omega)
    have hP_eq : P = ps[k' + 1]'(by omega) := by simp [P, hlen]
    have hP'_prime : P'.IsPrime := hinit_chain.right.left P' (List.getElem_mem _)
    have hP_prime : P.IsPrime := hps.right.left P (List.getElem_mem _)
    have hP_lt : P' < P := by
      rw [hP'_eq, hP_eq]
      exact hps.right.right ⟨k', by omega⟩ ⟨k' + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k'))
    have : P'.IsPrime := hP'_prime
    have : P.IsPrime := hP_prime
    have : Q.IsPrime := hQ
    have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hInj
    have : Q.LiesOver P := ⟨hQ_over.symm⟩
    obtain ⟨Q', hQ'_lt, hQ'_prime, hQ'_over⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt (p := P') Q hP_lt
    obtain ⟨qs_init, hqs_len, hqs_chain, hqs_last⟩ :=
      lift_going_down_chain_aux hInj (k' + 1) init hinit_len hinit_chain Q' hQ'_prime
        hQ'_over.over.symm
    refine ⟨qs_init ++ [Q], by simp [hqs_len, hinit_len, hlen], ?_, by simp⟩
    refine ⟨by simp, fun X hX => ?_, fun i j hij => ?_⟩
    · rw [List.mem_append] at hX
      rcases hX with hX' | hX'
      · exact hqs_chain.right.left X hX'
      · simp only [List.mem_singleton] at hX'; rw [hX']; exact hQ
    · have hi_lt := i.isLt; have hj_lt := j.isLt; have hij' : i.val < j.val := hij
      by_cases hj : j.val < qs_init.length
      · have hi : i.val < qs_init.length := lt_trans hij' hj
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        exact hqs_chain.right.right ⟨i.val, hi⟩ ⟨j.val, hj⟩ (Fin.mk_lt_mk.mpr hij')
      · have hj_eq : j.val = qs_init.length := by
          simp only [List.length_append, List.length_singleton] at hj_lt; omega
        have hi : i.val < qs_init.length := by omega
        rw [List.getElem_append_left hi]
        have hget_j : (qs_init ++ [Q])[j.val]'(j.isLt) = Q := by simp [hj_eq]
        rw [hget_j]
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hieq | hilt
        · have : qs_init[i.val] = Q' := by
            have hlen_pos : 0 < qs_init.length := by omega
            simpa [hieq] using hqs_last
          rw [this]
          exact hQ'_lt
        · have hlt' := hqs_chain.right.right ⟨i.val, hi⟩
            ⟨qs_init.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr hilt)
          rw [hqs_last] at hlt'
          exact hlt'.trans hQ'_lt

private theorem lift_going_down_chain {R S : Type u} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    (hInj : Function.Injective (algebraMap R S))
    (ps : List (Ideal R)) (hps : IsStrictPrimeChain R ps) (Q : Ideal S) (hQ : Q.IsPrime)
    (hQ_over : Q.comap (algebraMap R S) = ps[ps.length - 1]'(by
      have := List.length_pos_of_ne_nil hps.left; omega)) :
    ∃ (qs : List (Ideal S)) (hlen : qs.length = ps.length),
      IsStrictPrimeChain S qs ∧
        qs[qs.length - 1]'(by
          have := List.length_pos_of_ne_nil hps.left; omega) = Q :=
  lift_going_down_chain_aux hInj ps.length ps rfl hps Q hQ hQ_over

private theorem lift_going_up_chain {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] :
    ∀ (ps : List (Ideal R)) (hps : IsStrictPrimeChain R ps) (Q : Ideal S),
      Q.IsPrime →
      Q.comap (algebraMap R S) = ps[0]'(List.length_pos_of_ne_nil hps.left) →
      ∃ (qs : List (Ideal S)) (hlen : qs.length = ps.length),
        IsStrictPrimeChain S qs ∧
          qs[0]'(by have := List.length_pos_of_ne_nil hps.left; omega) = Q
  | [], hps, _, _, _ => absurd rfl hps.left
  | [P], _, Q, hQ, _ =>
    ⟨[Q], rfl, ⟨by simp, fun X hX => by simp only [List.mem_singleton] at hX; rw [hX]; exact hQ,
      fun i j hij => by
        have hi := i.isLt; simp only [List.length_singleton] at hi
        have hj := j.isLt; simp only [List.length_singleton] at hj
        have hij' : i.val < j.val := hij
        omega⟩, rfl⟩
  | P :: P' :: rest, hps, Q, hQ, hQ_over => by
    have hP : P.IsPrime := hps.right.left P (by simp)
    have hP' : P'.IsPrime := hps.right.left P' (by simp)
    have hlt : P < P' := by
      have h := hps.right.right ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      simpa using h
    obtain ⟨Q', hQ'_prime, _, hQ'_over, hQ_lt⟩ :=
      lift_prime_step_going_up (R := R) (S := S) hP' hQ hlt.le (by simpa using hQ_over)
    have htail_chain := isStrictPrimeChain_tail hps (by simp)
    obtain ⟨qs_tail, hlen_tail, hqs_chain, hqs_head⟩ :=
      lift_going_up_chain (P' :: rest) htail_chain Q' hQ'_prime (by simpa using hQ'_over)
    refine ⟨Q :: qs_tail, by simp [hlen_tail], ?_, rfl⟩
    refine ⟨by simp, fun X hX => ?_, fun i j hij => ?_⟩
    · rcases List.mem_cons.mp hX with rfl | hX'
      · exact hQ
      · exact hqs_chain.right.left X hX'
    · have hi_lt := i.isLt; have hj_lt := j.isLt; have hij' : i.val < j.val := hij
      simp only [List.length_cons] at hi_lt hj_lt
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val ≠ 0)
        simp only [hi0, hj', List.getElem_cons_zero, List.getElem_cons_succ]
        rcases Nat.eq_zero_or_pos j' with hj'0 | hj'pos
        · simpa [hj'0, hqs_head] using hQ_lt hlt
        · have hlt' := hqs_chain.right.right ⟨0, by rw [hlen_tail]; simp⟩ ⟨j', by omega⟩
            (Fin.mk_lt_mk.mpr hj'pos)
          rw [hqs_head] at hlt'
          exact (hQ_lt hlt).trans hlt'
      · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hipos)
        obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j.val ≠ 0)
        simp only [hi', hj', List.getElem_cons_succ]
        exact hqs_chain.right.right ⟨i', by omega⟩ ⟨j', by omega⟩ (Fin.mk_lt_mk.mpr (by omega))

private theorem mvPolynomial_catenary_aux {K : Type u} [Field K] :
    ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) K)), P.IsPrime →
      ∃ ps : List (Ideal (MvPolynomial (Fin n) K)),
        IsStrictPrimeChain (MvPolynomial (Fin n) K) ps ∧ ps.length = n + 1 ∧ P ∈ ps
  | 0, P, hP => by
    have hbot : P = ⊥ := by
      have : (⊥ : Ideal (MvPolynomial (Fin 0) K)).IsMaximal :=
        (mvPolynomial_isMaximal_bot_iff 0).mpr rfl
      exact (Ideal.IsMaximal.eq_of_le inferInstance hP.ne_top bot_le).symm
    refine ⟨[⊥], ⟨by simp, fun X hX => by
        simp only [List.mem_singleton] at hX; rw [hX]; exact Ideal.isPrime_bot,
      fun i j hij => by
        have hi := i.isLt; simp only [List.length_singleton] at hi
        have hj := j.isLt; simp only [List.length_singleton] at hj
        have hij' : i.val < j.val := hij
        omega⟩, rfl, by simp [hbot]⟩
  | m + 1, P, hP => by
    by_cases hbot : P = ⊥
    · subst hbot
      refine ⟨_, coordinate_chain_isStrictPrimeChain (K := K) (m + 1), by simp, ?_⟩
      rw [List.mem_ofFn]
      refine ⟨0, ?_⟩
      ext f
      simp
    · obtain ⟨g, hgP, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have : UniqueFactorizationMonoid (MvPolynomial (Fin (m + 1)) K) :=
        MvPolynomial.uniqueFactorizationMonoid (Fin (m + 1))
      have hg_not_unit : ¬ IsUnit g := fun hu => hP.ne_top (Ideal.eq_top_of_isUnit_mem P hgP hu)
      obtain ⟨factors, hfac_prime, hfac_assoc⟩ :=
        UniqueFactorizationMonoid.exists_prime_factors g hg_ne
      obtain ⟨u, hu⟩ := hfac_assoc
      have hprod_mem : factors.prod ∈ P := by
        have : factors.prod = g * (u⁻¹ : (MvPolynomial (Fin (m + 1)) K)ˣ) := by
          rw [← hu, mul_assoc, Units.mul_inv, mul_one]
        rw [this]
        exact P.mul_mem_right _ hgP
      have hmem_prime : ∃ f ∈ factors, f ∈ P := by
        clear hu hgP hg_ne hg_not_unit g u
        induction factors using Multiset.induction_on with
        | empty =>
          simp only [Multiset.prod_zero] at hprod_mem
          exact absurd (Ideal.eq_top_of_isUnit_mem P hprod_mem isUnit_one) hP.ne_top
        | cons a s ih =>
          rw [Multiset.prod_cons] at hprod_mem
          rcases hP.mem_or_mem hprod_mem with ha | hs
          · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
          · obtain ⟨f, hf, hfP⟩ := ih (fun x hx => hfac_prime x (Multiset.mem_cons_of_mem hx)) hs
            exact ⟨f, Multiset.mem_cons_of_mem hf, hfP⟩
      obtain ⟨f, hf_fac, hfP⟩ := hmem_prime
      have hf_prime : Prime f := hfac_prime f hf_fac
      set σ := NoetherNormalization.varChange f
      let f' : MvPolynomial (Fin (m + 1)) K := σ f
      have hf'_prime : Prime f' := (MulEquiv.prime_iff σ.toRingEquiv.toMulEquiv).mpr hf_prime
      let F' : Ideal (MvPolynomial (Fin (m + 1)) K) := Ideal.span {f'}
      have hF'_prime : F'.IsPrime := (Ideal.span_singleton_prime hf'_prime.ne_zero).mpr hf'_prime
      let P' : Ideal (MvPolynomial (Fin (m + 1)) K) := P.map σ.toRingHom
      have : P.IsPrime := hP
      have hP'_prime : P'.IsPrime := Ideal.map_isPrime_of_equiv σ.toRingEquiv
      have hF'_le_P' : F' ≤ P' := by
        rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.mem_map_of_mem σ.toRingHom hfP
      let u := NoetherNormalization.varChange_leadingCoeff_isUnit f hf_prime.ne_zero
      let p : Polynomial (MvPolynomial (Fin m) K) :=
        u.unit⁻¹.val • MvPolynomial.finSuccEquiv K m f'
      have hp_monic : p.Monic := Polynomial.monic_of_isUnit_leadingCoeff_inv_smul u
      have hp_deg : 1 ≤ p.natDegree := by
        by_contra hlt
        have h0 : p.natDegree = 0 := by omega
        have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp_monic h0
        have h1_mem : (1 : Polynomial (MvPolynomial (Fin m) K)) ∈
            F'.map (MvPolynomial.finSuccEquiv K m).toRingHom :=
          hp1 ▸ Submodule.smul_of_tower_mem _ u.unit⁻¹.val
            (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
        have h1_F' : (1 : MvPolynomial (Fin (m + 1)) K) ∈ F' := by
          obtain ⟨a, haF', ha1⟩ := (Ideal.mem_map_iff_of_surjective _
            (MvPolynomial.finSuccEquiv K m).surjective).mp h1_mem
          have ha_eq : a = 1 :=
            (MvPolynomial.finSuccEquiv K m).injective (ha1.trans (map_one _).symm)
          exact ha_eq ▸ haF'
        exact hF'_prime.ne_top ((Ideal.eq_top_iff_one F').mpr h1_F')
      let A := MvPolynomial (Fin m) K
      let D := MvPolynomial (Fin (m + 1)) K ⧸ F'
      let ι : A →ₐ[K] D :=
        (Ideal.Quotient.mkₐ K F').comp (MvPolynomial.rename (R := K) Fin.succ)
      have : F'.IsPrime := hF'_prime
      have : IsDomain D := Ideal.Quotient.isDomain F'
      have hι_inj : Function.Injective ι := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        by_contra ha_ne
        have hmem : MvPolynomial.rename Fin.succ a ∈ F' :=
          (Ideal.Quotient.eq_zero_iff_mem).mp ha
        rw [Ideal.mem_span_singleton] at hmem
        obtain ⟨q, hq⟩ := hmem
        have hfl_a : MvPolynomial.finSuccEquiv K m (MvPolynomial.rename Fin.succ a) =
            Polynomial.C a := by
          have hcomp : (MvPolynomial.finSuccEquiv K m).toAlgHom.comp
              (MvPolynomial.rename (R := K) Fin.succ) = Polynomial.CAlgHom := by
            apply MvPolynomial.algHom_ext
            intro j
            simp [MvPolynomial.finSuccEquiv_X_succ]
          exact AlgHom.congr_fun hcomp a
        have hdvd_poly : p ∣ Polynomial.C a := by
          refine ⟨u.unit.val • MvPolynomial.finSuccEquiv K m q, ?_⟩
          have hq' := congrArg (MvPolynomial.finSuccEquiv K m) hq
          rw [hfl_a, map_mul] at hq'
          dsimp only [p]
          rw [smul_mul_smul_comm, Units.inv_mul, one_smul]
          exact hq'
        have hle_deg := Polynomial.natDegree_le_of_dvd hdvd_poly (Polynomial.C_ne_zero.mpr ha_ne)
        rw [Polynomial.natDegree_C] at hle_deg
        omega
      let instAlg : Algebra A D := ι.toRingHom.toAlgebra
      have hι_int_hom : ι.toRingHom.IsIntegral :=
        isIntegral_rename_succ_quot_of_varChange hf_prime.ne_zero F' (Ideal.subset_span rfl)
      have : Algebra.IsIntegral A D := ⟨hι_int_hom⟩
      have : UniqueFactorizationMonoid A := MvPolynomial.uniqueFactorizationMonoid (Fin m)
      have : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
      let Pbar : Ideal D := P'.map (Ideal.Quotient.mk F')
      have hPbar_prime : Pbar.IsPrime := by
        have hle' : Ideal.comap (Ideal.Quotient.mk F') ⊥ ≤ P' := by
          rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
          exact hF'_le_P'
        exact Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hle'
      let P₀ : Ideal A := Pbar.comap (algebraMap A D)
      have : Pbar.IsPrime := hPbar_prime
      have hP₀_prime : P₀.IsPrime := Ideal.IsPrime.comap (algebraMap A D)
      obtain ⟨qsA, hqsA_chain, hqsA_len, hP₀_mem⟩ := mvPolynomial_catenary_aux m P₀ hP₀_prime
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hP₀_mem
      let loA : List (Ideal A) := qsA.take (idx + 1)
      let hiA : List (Ideal A) := qsA.drop idx
      have hloA_len : loA.length = idx + 1 := by simp [loA]; omega
      have hhiA_len : hiA.length = m + 1 - idx := by simp [hiA, hqsA_len]
      have hloA_chain : IsStrictPrimeChain A loA := by
        refine ⟨List.ne_nil_of_length_pos (by omega), fun X hX => ?_, fun i j hij => ?_⟩
        · exact hqsA_chain.right.left X (List.mem_of_mem_take hX)
        · simp only [loA, List.getElem_take]
          have hi := i.isLt; have hj := j.isLt; have hij' : i.val < j.val := hij
          exact hqsA_chain.right.right ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            (Fin.mk_lt_mk.mpr hij')
      have hhiA_chain : IsStrictPrimeChain A hiA := by
        refine ⟨List.ne_nil_of_length_pos (by omega), fun X hX => ?_, fun i j hij => ?_⟩
        · exact hqsA_chain.right.left X (List.mem_of_mem_drop hX)
        · simp only [hiA, List.getElem_drop]
          have hi := i.isLt; have hj := j.isLt; have hij' : i.val < j.val := hij
          exact hqsA_chain.right.right ⟨idx + i.val, by omega⟩ ⟨idx + j.val, by omega⟩
            (Fin.mk_lt_mk.mpr (by omega))
      have hloA_last : Pbar.comap (algebraMap A D) = loA[loA.length - 1]'(by omega) := by
        simp only [loA, hloA_len, Nat.add_sub_cancel, List.getElem_take]
        exact hidx_eq.symm
      have hhiA_head : Pbar.comap (algebraMap A D) = hiA[0]'(by omega) := by
        simp only [hiA, List.getElem_drop, add_zero]
        exact hidx_eq.symm
      obtain ⟨loD, hloD_len, hloD_chain, hloD_last⟩ :=
        lift_going_down_chain (R := A) (S := D) hι_inj loA hloA_chain Pbar hPbar_prime hloA_last
      obtain ⟨hiD, hhiD_len, hhiD_chain, hhiD_head⟩ :=
        lift_going_up_chain (R := A) (S := D) hiA hhiA_chain Pbar hPbar_prime hhiA_head
      let csD : List (Ideal D) := loD ++ hiD.tail
      have hcsD_len : csD.length = m + 1 := by
        simp only [csD, List.length_append, List.length_tail, hloD_len, hhiD_len, hloA_len,
          hhiA_len]
        omega
      have hPbar_in_csD : Pbar ∈ csD := by
        refine List.mem_append_left _ ?_
        rw [← hloD_last]
        exact List.getElem_mem _
      have hcsD_chain : IsStrictPrimeChain D csD := by
        refine ⟨List.ne_nil_of_length_pos (by omega), fun X hX => ?_, fun i j hij => ?_⟩
        · rw [List.mem_append] at hX
          rcases hX with hX' | hX'
          · exact hloD_chain.right.left X hX'
          · exact hhiD_chain.right.left X (List.mem_of_mem_tail hX')
        · have hi_lt := i.isLt; have hj_lt := j.isLt; have hij' : i.val < j.val := hij
          by_cases hj : j.val < loD.length
          · have hi : i.val < loD.length := lt_trans hij' hj
            rw [List.getElem_append_left hi, List.getElem_append_left hj]
            exact hloD_chain.right.right ⟨i.val, hi⟩ ⟨j.val, hj⟩ (Fin.mk_lt_mk.mpr hij')
          · by_cases hi : i.val < loD.length
            · rw [List.getElem_append_left hi, List.getElem_append_right (Nat.not_lt.mp hj),
                List.getElem_tail]
              have hj_tail : j.val - loD.length + 1 < hiD.length := by
                simp only [csD, List.length_append, List.length_tail] at hj_lt; omega
              have hPbar_lt_j : Pbar < hiD[j.val - loD.length + 1]'hj_tail := by
                have hlt := hhiD_chain.right.right ⟨0, by omega⟩
                  ⟨j.val - loD.length + 1, hj_tail⟩ (Fin.mk_lt_mk.mpr (by omega))
                rwa [hhiD_head] at hlt
              rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with hieq | hilt
              · have hget_i : loD[i.val] = Pbar := by simpa [hieq] using hloD_last
                rw [hget_i]
                exact hPbar_lt_j
              · have hlt := hloD_chain.right.right ⟨i.val, hi⟩ ⟨loD.length - 1, by omega⟩
                  (Fin.mk_lt_mk.mpr hilt)
                rw [hloD_last] at hlt
                exact hlt.trans hPbar_lt_j
            · rw [List.getElem_append_right (Nat.not_lt.mp hi),
                List.getElem_append_right (Nat.not_lt.mp hj), List.getElem_tail, List.getElem_tail]
              have hi_tail : i.val - loD.length + 1 < hiD.length := by
                simp only [csD, List.length_append, List.length_tail] at hi_lt; omega
              have hj_tail : j.val - loD.length + 1 < hiD.length := by
                simp only [csD, List.length_append, List.length_tail] at hj_lt; omega
              exact hhiD_chain.right.right ⟨i.val - loD.length + 1, hi_tail⟩
                ⟨j.val - loD.length + 1, hj_tail⟩ (Fin.mk_lt_mk.mpr (by omega))
      let csUp : List (Ideal (MvPolynomial (Fin (m + 1)) K)) :=
        csD.map (Ideal.comap (Ideal.Quotient.mk F'))
      have hcsUp_chain : IsStrictPrimeChain (MvPolynomial (Fin (m + 1)) K) csUp := by
        refine ⟨by simp [csUp, hcsD_chain.left], fun X hX => ?_, fun i j hij => ?_⟩
        · rw [List.mem_map] at hX
          obtain ⟨Q, hQ, rfl⟩ := hX
          have : Q.IsPrime := hcsD_chain.right.left Q hQ
          exact Ideal.IsPrime.comap (Ideal.Quotient.mk F')
        · simp only [csUp, List.getElem_map]
          have hlt := hcsD_chain.right.right ⟨i.val, by simpa [csUp] using i.isLt⟩
            ⟨j.val, by simpa [csUp] using j.isLt⟩ (Fin.mk_lt_mk.mpr hij)
          refine lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq => hlt.ne ?_
          have hmap := congrArg (Ideal.map (Ideal.Quotient.mk F')) heq
          rwa [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
            Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
      have hcsUp_pos : ∀ Q ∈ csUp, (⊥ : Ideal (MvPolynomial (Fin (m + 1)) K)) < Q := by
        intro Q hQ
        rw [List.mem_map] at hQ
        obtain ⟨Qbar, _, rfl⟩ := hQ
        rw [bot_lt_iff_ne_bot]
        intro h0
        have hf'_mem : f' ∈ Qbar.comap (Ideal.Quotient.mk F') := by
          change Ideal.Quotient.mk F' f' ∈ Qbar
          have : Ideal.Quotient.mk F' f' = 0 :=
            (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
          rw [this]
          exact Qbar.zero_mem
        rw [h0] at hf'_mem
        exact hf'_prime.ne_zero (Ideal.mem_bot.mp hf'_mem)
      have hP'_in_csUp : P' ∈ csUp := by
        have hcom : Pbar.comap (Ideal.Quotient.mk F') = P' := by
          dsimp only [Pbar]
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hF'_le_P']
        rw [← hcom]
        exact List.mem_map_of_mem hPbar_in_csD
      let full' : List (Ideal (MvPolynomial (Fin (m + 1)) K)) := ⊥ :: csUp
      have hfull'_chain := isStrictPrimeChain_cons_bot hcsUp_chain hcsUp_pos
      refine ⟨full'.map (Ideal.map σ.symm.toRingHom),
        isStrictPrimeChain_map_ringEquiv σ.symm.toRingEquiv hfull'_chain, ?_, ?_⟩
      · simp [full', csUp, hcsD_len]
      · have hP_eq : P = P'.map σ.symm.toRingHom := by
          dsimp only [P']
          rw [Ideal.map_map]
          have hcomp : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id _ :=
            RingEquiv.symm_toRingHom_comp_toRingHom σ.toRingEquiv
          rw [hcomp, Ideal.map_id]
        rw [hP_eq]
        exact List.mem_map_of_mem (List.mem_cons_of_mem ⊥ hP'_in_csUp)

end PrimeChainPrivate

/-- **Exact polynomial prime-chain length `n` over every field `K`:** the coordinate prime chain
`(0) < (X_0) < (X_0, X_1) < ⋯ < (X_0, …, X_{n-1})` is a strict chain of `n + 1` prime ideals (chain
length `n`), and every strict prime chain in `MvPolynomial (Fin n) K` has at most `n + 1` ideals
(so no strict chain of `n + 2` prime ideals exists). -/
theorem mvPolynomial_strictPrimeChain_exact {K : Type u} [Field K] (n : ℕ) :
    IsStrictPrimeChain (MvPolynomial (Fin n) K)
        (List.ofFn fun k : Fin (n + 1) =>
          Ideal.span {MvPolynomial.X i | (i : Fin n) (_ : i.val < k.val)}) ∧
      ∀ ps : List (Ideal (MvPolynomial (Fin n) K)),
        IsStrictPrimeChain (MvPolynomial (Fin n) K) ps → ps.length ≤ n + 1 :=
  ⟨coordinate_chain_isStrictPrimeChain n, isStrictPrimeChain_mvPolynomial_length_le n⟩

/-- **Uniqueness of Noether normalization rank and length-`n + 1` prime chain through `P`:**
for every field `K`, every proper ideal `I ≠ ⊤` of `MvPolynomial (Fin n) K`, and any injective
integral normalization `φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)`, `r + 1`
is the exact maximum length of a strict prime chain in `MvPolynomial (Fin n) K ⧸ I`; and for every
prime ideal `P` of `MvPolynomial (Fin n) K`, there exists a strict prime chain of exact length
`n + 1` containing `P` (witnessing `height(P) + coheight(P) = n`). -/
theorem mvPolynomial_normalization_rank_unique_and_chain_through {K : Type u} [Field K] (n : ℕ) :
    (∀ (I : Ideal (MvPolynomial (Fin n) K)) (r : ℕ)
        (φ : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin n) K ⧸ I)),
      I ≠ ⊤ → Function.Injective φ →
      Algebra.IsIntegral φ.range (MvPolynomial (Fin n) K ⧸ I) →
        (∃ qs : List (Ideal (MvPolynomial (Fin n) K ⧸ I)),
          IsStrictPrimeChain (MvPolynomial (Fin n) K ⧸ I) qs ∧ qs.length = r + 1) ∧
          ∀ qs : List (Ideal (MvPolynomial (Fin n) K ⧸ I)),
            IsStrictPrimeChain (MvPolynomial (Fin n) K ⧸ I) qs → qs.length ≤ r + 1) ∧
      ∀ P : Ideal (MvPolynomial (Fin n) K), P.IsPrime →
        ∃ ps : List (Ideal (MvPolynomial (Fin n) K)),
          IsStrictPrimeChain (MvPolynomial (Fin n) K) ps ∧ ps.length = n + 1 ∧ P ∈ ps := by
  refine ⟨fun I r φ _ hφ_inj hφ_int => ?_, mvPolynomial_catenary_aux n⟩
  let eR : MvPolynomial (Fin r) K ≃ₐ[K] φ.range := AlgEquiv.ofInjective φ hφ_inj
  constructor
  · have hcoord := coordinate_chain_isStrictPrimeChain (K := K) r
    have hrange_chain := isStrictPrimeChain_map_ringEquiv eR.toRingEquiv hcoord
    obtain ⟨qs, hlen, hqs_chain, _⟩ :=
      isStrictPrimeChain_going_up (R := φ.range) (S := MvPolynomial (Fin n) K ⧸ I)
        Subtype.val_injective _ hrange_chain
    exact ⟨qs, hqs_chain, by simpa using hlen⟩
  · intro qs hqs
    have hcom := isStrictPrimeChain_comap_integral (R := φ.range) hqs
    have hback := isStrictPrimeChain_map_ringEquiv eR.symm.toRingEquiv hcom
    have hle := isStrictPrimeChain_mvPolynomial_length_le r _ hback
    simpa using hle

/-! ### 3. Lasker–Noether Isolated Primary Components, Uniqueness Extensions, & Embedded Example -/

/-- Explicit localization-contraction ideal `{r : R | ∃ s ∉ P, s * r ∈ I}` computing the unique
isolated `P`-primary component of `I` at a minimal associated prime `P`. -/
noncomputable def isolatedPrimaryComp {R : Type u} [CommRing R] (I P : Ideal R) [P.IsPrime] :
    Ideal R where
  carrier := {r : R | ∃ s : R, s ∉ P ∧ s * r ∈ I}
  add_mem' := fun {r₁ r₂} ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩ =>
    ⟨s₁ * s₂, Ideal.IsPrime.mul_notMem ‹P.IsPrime› hs₁ hs₂, by
      change s₁ * s₂ * (r₁ + r₂) ∈ I
      have heq : s₁ * s₂ * (r₁ + r₂) = s₂ * (s₁ * r₁) + s₁ * (s₂ * r₂) := by ring
      rw [heq]
      exact I.add_mem (I.mul_mem_left s₂ h₁) (I.mul_mem_left s₁ h₂)⟩
  zero_mem' := ⟨1, Ideal.IsPrime.one_notMem ‹P.IsPrime›, by
    rw [mul_zero]
    exact I.zero_mem⟩
  smul_mem' := fun c r ⟨s, hs, hr⟩ =>
    ⟨s, hs, by
      change s * (c • r) ∈ I
      rw [smul_eq_mul, ← mul_assoc, mul_comm s c, mul_assoc]
      exact I.mul_mem_left c hr⟩

/-- Membership in `isolatedPrimaryComp I P`: `r ∈ isolatedPrimaryComp I P ↔ ∃ s ∉ P, s * r ∈ I`. -/
@[simp] theorem mem_isolatedPrimaryComp_iff {R : Type u} [CommRing R] {I P : Ideal R} [P.IsPrime]
    {r : R} :
    r ∈ isolatedPrimaryComp I P ↔ ∃ s : R, s ∉ P ∧ s * r ∈ I :=
  Iff.rfl

/-- **Noether's First Uniqueness Theorem (over Mathlib's `Submodule.IsMinimalPrimaryDecomposition`
and `Submodule.colon`):** for any minimal primary decomposition `t : Finset (Ideal R)` of `I`,
`Ideal.radical '' t` equals `{P | P.IsPrime ∧ ∃ x : R, (I.colon {x}).radical = P}` (and when `R` is
Noetherian, also `{P | P.IsPrime ∧ ∃ x : R, I.colon {x} = P}`), and any two minimal primary
decompositions have the exact same radical set and exact same cardinality. -/
theorem noether_first_uniqueness {R : Type u} [CommRing R] {I : Ideal R} {t : Finset (Ideal R)}
    (ht : I.IsMinimalPrimaryDecomposition t) :
    Ideal.radical '' (t : Set (Ideal R)) =
        {P : Ideal R | P.IsPrime ∧ ∃ x : R, (I.colon {x}).radical = P} ∧
      (IsNoetherianRing R →
        Ideal.radical '' (t : Set (Ideal R)) =
          {P : Ideal R | P.IsPrime ∧ ∃ x : R, I.colon {x} = P}) ∧
      ∀ t' : Finset (Ideal R), I.IsMinimalPrimaryDecomposition t' →
        Ideal.radical '' (t : Set (Ideal R)) = Ideal.radical '' (t' : Set (Ideal R)) ∧
          t.card = t'.card := by
  have himg : Ideal.radical '' (t : Set (Ideal R)) = I.associatedPrimes := by
    simpa only [Submodule.colon_univ] using ht.image_radical_eq_associated_primes
  have hrad : Ideal.radical '' (t : Set (Ideal R)) =
      {P : Ideal R | P.IsPrime ∧ ∃ x : R, (I.colon {x}).radical = P} := by
    rw [himg]
    ext P
    simp only [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_def,
      Set.mem_ofPred_eq, eq_comm]
  refine ⟨hrad, fun hNoeth => ?_, fun t' ht' => ?_⟩
  · have : IsNoetherianRing R := hNoeth
    rw [himg]
    ext P
    simp only [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff,
      Set.mem_ofPred_eq, eq_comm]
  · have himg' : Ideal.radical '' (t' : Set (Ideal R)) = I.associatedPrimes := by
      simpa only [Submodule.colon_univ] using ht'.image_radical_eq_associated_primes
    have heq : Ideal.radical '' (t : Set (Ideal R)) = Ideal.radical '' (t' : Set (Ideal R)) :=
      himg.trans himg'.symm
    refine ⟨heq, ?_⟩
    classical
    have hinj : Set.InjOn Ideal.radical (t : Set (Ideal R)) := by
      simpa only [Submodule.colon_univ] using ht.injOn
    have hinj' : Set.InjOn Ideal.radical (t' : Set (Ideal R)) := by
      simpa only [Submodule.colon_univ] using ht'.injOn
    have hfin_eq : t.image Ideal.radical = t'.image Ideal.radical := by
      rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image]
      exact heq
    rw [← Finset.card_image_of_injOn hinj, ← Finset.card_image_of_injOn hinj', hfin_eq]

/-- **Noether's Second Uniqueness Theorem (explicit elementary isolated component over Mathlib's
`Submodule.IsMinimalPrimaryDecomposition`):** for any minimal primary decomposition `t` of `I` and
any minimal prime `P` over `I`, there is a `P`-primary component `Q ∈ t` and every `Q ∈ t` with
`Q.radical = P` equals `isolatedPrimaryComp I P = {r | ∃ s ∉ P, s * r ∈ I}`. -/
theorem noether_second_uniqueness {R : Type u} [CommRing R] {I P : Ideal R} [P.IsPrime]
    (hIP : I ≤ P) (hMin : ∀ P' : Ideal R, P'.IsPrime → I ≤ P' → P' ≤ P → P' = P)
    {t : Finset (Ideal R)} (ht : I.IsMinimalPrimaryDecomposition t) :
    (∃ Q ∈ t, Q.radical = P ∧ Q = isolatedPrimaryComp I P) ∧
      ∀ Q ∈ t, Q.radical = P → Q = isolatedPrimaryComp I P := by
  classical
  have huniq : ∀ Q ∈ t, Q.radical = P → Q = isolatedPrimaryComp I P := by
    intro Q hQt hQrad
    apply le_antisymm
    · intro r hr
      rw [mem_isolatedPrimaryComp_iff]
      have hex_t : ∀ J ∈ t.erase Q, ∃ s : R, s ∉ P ∧ s ∈ J := fun J hJ => by
        have hJ_ne : J ≠ Q := (Finset.mem_erase.mp hJ).left
        have hJt : J ∈ t := (Finset.mem_erase.mp hJ).right
        have hnot_le : ¬ J.radical ≤ P := fun hle => by
          have hJ_prime : J.radical.IsPrime := Ideal.isPrime_radical (ht.primary hJt)
          have hI_le_J : I ≤ J.radical :=
            ht.inf_eq.symm.trans_le ((Finset.inf_le hJt).trans Ideal.le_radical)
          have hrad_ne : J.radical ≠ Q.radical := by
            simpa only [Function.onFun, Submodule.colon_univ] using ht.distinct hJt hQt hJ_ne
          exact hrad_ne ((hMin _ hJ_prime hI_le_J hle).trans hQrad.symm)
        obtain ⟨x, hx_rad, hx_not⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
        obtain ⟨m, hm⟩ := hx_rad
        exact ⟨x ^ m, fun hpow => hx_not ((‹P.IsPrime›).mem_of_pow_mem m hpow), hm⟩
      let s_fn : Ideal R → R := fun J =>
        if hJ : J ∈ t.erase Q then Classical.choose (hex_t J hJ) else 1
      have hs_not : ∀ J ∈ t.erase Q, s_fn J ∉ P := fun J hJ => by
        dsimp only [s_fn]
        rw [dite_eq_left hJ]
        exact (Classical.choose_spec (hex_t J hJ)).left
      have hs_mem : ∀ J ∈ t.erase Q, s_fn J ∈ J := fun J hJ => by
        dsimp only [s_fn]
        rw [dite_eq_left hJ]
        exact (Classical.choose_spec (hex_t J hJ)).right
      let s : R := ∏ J ∈ t.erase Q, s_fn J
      refine ⟨s, ?_, ?_⟩
      · intro hsP
        obtain ⟨J, hJ, hJs⟩ := (‹P.IsPrime›).prod_mem_iff.mp hsP
        exact hs_not J hJ hJs
      · rw [← ht.inf_eq, Submodule.mem_finsetInf]
        intro J hJt
        by_cases hJQ : J = Q
        · rw [hJQ]
          exact Ideal.mul_mem_left Q s hr
        · have hJ_er : J ∈ t.erase Q := Finset.mem_erase.mpr ⟨hJQ, hJt⟩
          obtain ⟨u, hu⟩ := Finset.dvd_prod_of_mem s_fn hJ_er
          change s * r ∈ J
          dsimp only [s]
          rw [hu, mul_assoc]
          exact Ideal.mul_mem_right _ J (hs_mem J hJ_er)
    · intro r hr
      rw [mem_isolatedPrimaryComp_iff] at hr
      obtain ⟨s, hs_not, hsr⟩ := hr
      have hsr_Q : r * s ∈ Q := by
        rw [mul_comm]
        rw [← ht.inf_eq, Submodule.mem_finsetInf] at hsr
        exact hsr Q hQt
      rcases (Ideal.isPrimary_iff.mp (ht.primary hQt)).right hsr_Q with hr_Q | hs_rad
      · exact hr_Q
      · exact absurd (hQrad ▸ hs_rad) hs_not
  have hP_min : P ∈ I.minimalPrimes := ⟨⟨‹P.IsPrime›, hIP⟩, fun P' ⟨hP'p, hIP'⟩ hle =>
    (hMin P' hP'p hIP' hle).ge⟩
  obtain ⟨Q, hQt, hQrad⟩ := Ideal.IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical
    ht hP_min
  exact ⟨⟨Q, hQt, hQrad, huniq Q hQt hQrad⟩, huniq⟩

/-- **Embedded-component non-uniqueness over every field `K`:** in `MvPolynomial (Fin 2) K`
(including `char K = 2`), `I = (X_0 ^ 2, X_0 * X_1)` has two distinct minimal primary
decompositions `{Q₀, Q₁}` and `{Q₀, Q₂}` (with `Q₀ = (X_0)`, `Q₁ = (X_0 ^ 2, X_1)`,
`Q₂ = (X_0 ^ 2, X_0 + X_1)`) sharing the associated primes `{Q₀, (X_0, X_1)}` (`Q₀ < (X_0, X_1)`)
and the isolated component `Q₀`, while having distinct embedded components `Q₁ ≠ Q₂`. -/
theorem embedded_primary_component_nonunique (K : Type u) [Field K] :
    let X₀ : MvPolynomial (Fin 2) K := MvPolynomial.X 0
    let X₁ : MvPolynomial (Fin 2) K := MvPolynomial.X 1
    let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀ ^ 2, X₀ * X₁}
    let Q₀ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀}
    let Q₁ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀ ^ 2, X₁}
    let Q₂ : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀ ^ 2, X₀ + X₁}
    let M : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {X₀, X₁}
    I = Q₀ ⊓ Q₁ ∧
      I = Q₀ ⊓ Q₂ ∧
      Q₁ ≠ Q₂ ∧
      I.IsMinimalPrimaryDecomposition ({Q₀, Q₁} : Finset _) ∧
      I.IsMinimalPrimaryDecomposition ({Q₀, Q₂} : Finset _) ∧
      Q₀.radical = Q₀ ∧
      Q₁.radical = M ∧
      Q₂.radical = M ∧
      Q₀ < M := by
  classical
  intro X₀ X₁ I Q₀ Q₁ Q₂ M
  -- Evaluation maps: `ev0 : X₀ ↦ 0, X₁ ↦ 0`; `evX1 : X₀ ↦ 0, X₁ ↦ Polynomial.X`;
  -- `evDiag : X₀ ↦ Polynomial.X, X₁ ↦ -Polynomial.X`.
  let ev0 : MvPolynomial (Fin 2) K →ₐ[K] K := MvPolynomial.aeval ![0, 0]
  let evX1 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := MvPolynomial.aeval ![0, Polynomial.X]
  let evDiag : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval ![Polynomial.X, -Polynomial.X]
  have hQ0_eq_ker : Q₀ = RingHom.ker evX1.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem]
      change evX1 X₀ = 0
      simp [evX1, X₀]
    · intro f hf
      have hf0 : evX1 f = 0 := hf
      have hsub : f - MvPolynomial.aeval ![0, X₁] f ∈ Q₀ := by
        clear hf hf0
        induction f using MvPolynomial.induction_on' with
        | monomial α a =>
          by_cases h0 : α 0 = 0
          · have hfix : MvPolynomial.aeval (![0, X₁] : Fin 2 → MvPolynomial (Fin 2) K)
                (MvPolynomial.monomial α a) = MvPolynomial.monomial α a := by
              rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                map_prod, Fin.prod_univ_two]
              simp [h0, X₁]
            rw [hfix, sub_self]
            exact Q₀.zero_mem
          · have hzero : MvPolynomial.aeval (![0, X₁] : Fin 2 → MvPolynomial (Fin 2) K)
                (MvPolynomial.monomial α a) = 0 := by
              rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                map_prod, Fin.prod_univ_two]
              simp [zero_pow h0]
            rw [hzero, sub_zero, monomial_eq_X_mul_sub α a 0 (Nat.pos_of_ne_zero h0)]
            exact Q₀.mul_mem_right _ (Ideal.subset_span rfl)
        | add p q hp hq =>
          rw [map_add, show p + q - (MvPolynomial.aeval ![0, X₁] p +
            MvPolynomial.aeval ![0, X₁] q) = (p - MvPolynomial.aeval ![0, X₁] p) +
            (q - MvPolynomial.aeval ![0, X₁] q) by ring]
          exact Q₀.add_mem hp hq
      have hmap : MvPolynomial.aeval (![0, X₁] : Fin 2 → MvPolynomial (Fin 2) K) f =
          Polynomial.aeval X₁ (evX1 f) := by
        have hcomp : (Polynomial.aeval X₁).comp evX1 =
            MvPolynomial.aeval (![0, X₁] : Fin 2 → MvPolynomial (Fin 2) K) := by
          apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [evX1, X₁]
        exact (AlgHom.congr_fun hcomp f).symm
      rw [hmap, hf0, map_zero, sub_zero] at hsub
      exact hsub
  have hQ0_prime : Q₀.IsPrime := by
    rw [hQ0_eq_ker]
    exact RingHom.ker_isPrime evX1.toRingHom
  have hQ0_rad : Q₀.radical = Q₀ := hQ0_prime.radical
  have hQ0_prim : Q₀.IsPrimary := hQ0_prime.isPrimary
  have hM_eq_ker : M = RingHom.ker ev0.toRingHom := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro f (rfl | rfl) <;> simp [ev0, X₀, X₁]
    · intro f hf
      have hf0 : ev0 f = 0 := hf
      have hsub : f - MvPolynomial.C (ev0 f) ∈ M := by
        clear hf hf0
        induction f using MvPolynomial.induction_on' with
        | monomial α a =>
          by_cases h0 : α 0 = 0 ∧ α 1 = 0
          · have hα0 : α = 0 := by ext i; fin_cases i <;> simp [h0.left, h0.right]
            subst hα0
            simp [ev0]
          · have hzero : ev0 (MvPolynomial.monomial α a) = 0 := by
              rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
                map_prod, Fin.prod_univ_two]
              by_cases ha0 : α 0 = 0
              · have ha1 : α 1 ≠ 0 := fun h1 => h0 ⟨ha0, h1⟩
                simp [ev0, zero_pow ha1]
              · simp [ev0, zero_pow ha0]
            rw [hzero, map_zero, sub_zero]
            by_cases ha0 : α 0 = 0
            · have ha1 : α 1 ≠ 0 := fun h1 => h0 ⟨ha0, h1⟩
              rw [monomial_eq_X_mul_sub α a 1 (Nat.pos_of_ne_zero ha1)]
              exact M.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
            · rw [monomial_eq_X_mul_sub α a 0 (Nat.pos_of_ne_zero ha0)]
              exact M.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _))
        | add p q hp hq =>
          rw [map_add, map_add, show p + q - (MvPolynomial.C (ev0 p) + MvPolynomial.C (ev0 q)) =
            (p - MvPolynomial.C (ev0 p)) + (q - MvPolynomial.C (ev0 q)) by ring]
          exact M.add_mem hp hq
      simpa [hf0] using hsub
  have hM_max : M.IsMaximal := by
    rw [hM_eq_ker]
    exact RingHom.ker_isMaximal_of_surjective ev0.toRingHom
      fun c => ⟨MvPolynomial.C c, by simp [ev0]⟩
  have hQ0_lt_M : Q₀ < M := by
    refine lt_of_le_of_ne (Ideal.span_mono (by simp)) fun heq => ?_
    have hX1 : X₁ ∈ Q₀ := heq ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    rw [hQ0_eq_ker] at hX1
    change evX1 X₁ = 0 at hX1
    simp only [evX1, X₁, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hX1
    exact Polynomial.X_ne_zero hX1
  have hQ1_le_M : Q₁ ≤ M := by
    rw [Ideal.span_le]
    rintro f (rfl | rfl)
    · rw [pow_two]; exact M.mul_mem_left X₀ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hQ2_le_M : Q₂ ≤ M := by
    rw [Ideal.span_le]
    rintro f (rfl | rfl)
    · rw [pow_two]; exact M.mul_mem_left X₀ (Ideal.subset_span (Set.mem_insert _ _))
    · exact M.add_mem (Ideal.subset_span (Set.mem_insert _ _))
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hQ1_rad : Q₁.radical = M := by
    apply le_antisymm
    · exact hM_max.isPrime.radical_le_iff.mpr hQ1_le_M
    · rw [Ideal.span_le]
      rintro f (rfl | rfl)
      · exact ⟨2, Ideal.subset_span (Set.mem_insert _ _)⟩
      · exact ⟨1, by simpa using Ideal.subset_span (Set.mem_insert_of_mem _ rfl)⟩
  have hQ2_rad : Q₂.radical = M := by
    apply le_antisymm
    · exact hM_max.isPrime.radical_le_iff.mpr hQ2_le_M
    · rw [Ideal.span_le]
      rintro f (rfl | rfl)
      · exact ⟨2, Ideal.subset_span (Set.mem_insert _ _)⟩
      · refine ⟨2, ?_⟩
        have hsq : X₁ ^ 2 = (X₀ + X₁) * (X₁ - X₀) + X₀ ^ 2 := by ring
        rw [hsq]
        exact Q₂.add_mem (Q₂.mul_mem_right _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
          (Ideal.subset_span (Set.mem_insert _ _))
  have hQ1_prim : Q₁.IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (hQ1_rad ▸ hM_max)
  have hQ2_prim : Q₂.IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (hQ2_rad ▸ hM_max)
  have hI_eq_Q01 : I = Q₀ ⊓ Q₁ := by
    apply le_antisymm
    · refine le_inf ?_ ?_
      · rw [Ideal.span_le]
        rintro f (rfl | rfl)
        · rw [pow_two]; exact Q₀.mul_mem_left X₀ (Ideal.subset_span rfl)
        · exact Q₀.mul_mem_right X₁ (Ideal.subset_span rfl)
      · rw [Ideal.span_le]
        rintro f (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · exact Q₁.mul_mem_left X₀ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · intro f ⟨hf0, hf1⟩
      have hf1' : f ∈ Ideal.span {X₀ ^ 2, X₁} := hf1
      rw [Ideal.mem_span_pair] at hf1'
      obtain ⟨a, b, rfl⟩ := hf1'
      have h0 : evX1 (a * X₀ ^ 2 + b * X₁) = 0 := by rw [hQ0_eq_ker] at hf0; exact hf0
      simp only [map_add, map_mul, map_pow, evX1, X₀, X₁, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h0
      have hb0 : evX1 b = 0 := (mul_eq_zero.mp h0).resolve_right Polynomial.X_ne_zero
      have hb_mem : b ∈ Q₀ := hQ0_eq_ker.symm ▸ hb0
      rw [Ideal.mem_span_singleton] at hb_mem
      obtain ⟨b', rfl⟩ := hb_mem
      have heq : a * X₀ ^ 2 + X₀ * b' * X₁ = a * X₀ ^ 2 + b' * (X₀ * X₁) := by ring
      rw [heq]
      exact Ideal.mem_span_pair.mpr ⟨a, b', rfl⟩
  have hI_eq_Q02 : I = Q₀ ⊓ Q₂ := by
    apply le_antisymm
    · refine le_inf ?_ ?_
      · exact hI_eq_Q01.le.trans inf_le_left
      · rw [Ideal.span_le]
        rintro f (rfl | rfl)
        · exact Ideal.subset_span (Set.mem_insert _ _)
        · have heq : X₀ * X₁ = X₀ * (X₀ + X₁) - X₀ ^ 2 := by ring
          rw [heq]
          exact Q₂.sub_mem (Q₂.mul_mem_left X₀ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
            (Ideal.subset_span (Set.mem_insert _ _))
    · intro f ⟨hf0, hf2⟩
      have hf2' : f ∈ Ideal.span {X₀ ^ 2, X₀ + X₁} := hf2
      rw [Ideal.mem_span_pair] at hf2'
      obtain ⟨a, b, rfl⟩ := hf2'
      have h0 : evX1 (a * X₀ ^ 2 + b * (X₀ + X₁)) = 0 := by rw [hQ0_eq_ker] at hf0; exact hf0
      simp only [map_add, map_mul, map_pow, evX1, X₀, X₁, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h0
      have hb0 : evX1 b = 0 := (mul_eq_zero.mp h0).resolve_right Polynomial.X_ne_zero
      have hb_mem : b ∈ Q₀ := hQ0_eq_ker.symm ▸ hb0
      rw [Ideal.mem_span_singleton] at hb_mem
      obtain ⟨b', rfl⟩ := hb_mem
      have heq : a * X₀ ^ 2 + X₀ * b' * (X₀ + X₁) = (a + b') * X₀ ^ 2 + b' * (X₀ * X₁) := by ring
      rw [heq]
      exact Ideal.mem_span_pair.mpr ⟨a + b', b', rfl⟩
  have hQ2_diag : ∀ f ∈ Q₂, (Polynomial.X : Polynomial K) ^ 2 ∣ evDiag f := fun f hf => by
    rw [Ideal.mem_span_pair] at hf
    obtain ⟨a, b, rfl⟩ := hf
    simp only [map_add, map_mul, map_pow, evDiag, X₀, X₁, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_neg_cancel, mul_zero, add_zero]
    exact dvd_mul_left _ _
  have hX1_not_Q2 : X₁ ∉ Q₂ := fun hmem => by
    have hdvd := hQ2_diag X₁ hmem
    have hev : evDiag X₁ = -(Polynomial.X : Polynomial K) := by simp [evDiag, X₁]
    rw [hev] at hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd (neg_ne_zero.mpr Polynomial.X_ne_zero)
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at hle
    omega
  have hX0_not_Q2 : X₀ ∉ Q₂ := fun hmem => by
    have hdvd := hQ2_diag X₀ hmem
    have hev : evDiag X₀ = (Polynomial.X : Polynomial K) := by simp [evDiag, X₀]
    rw [hev] at hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at hle
    omega
  have hX0_not_Q1 : X₀ ∉ Q₁ := fun hmem => by
    rw [Ideal.mem_span_pair] at hmem
    obtain ⟨a, b, hab⟩ := hmem
    let evX0 : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := MvPolynomial.aeval ![Polynomial.X, 0]
    have h := congrArg evX0 hab
    simp only [map_add, map_mul, map_pow, evX0, X₀, X₁, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero] at h
    have hdvd : (Polynomial.X : Polynomial K) ^ 2 ∣ Polynomial.X := ⟨evX0 a, by rw [mul_comm, h]⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at hle
    omega
  have hQ1_ne_Q2 : Q₁ ≠ Q₂ := fun heq =>
    hX1_not_Q2 (heq ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have hmin_pair : ∀ (Q : Ideal (MvPolynomial (Fin 2) K)),
      I = Q₀ ⊓ Q → Q.IsPrimary → Q.radical = M → X₀ ∉ Q → ¬ (Q ≤ Q₀) →
      I.IsMinimalPrimaryDecomposition ({Q₀, Q} : Finset _) :=
      fun Q hIeq hQprim hQrad hX0not hnotQle => by
    have hQ0_ne_Q : Q₀ ≠ Q := fun heq => hX0not (heq ▸ Ideal.subset_span rfl)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Finset.inf_insert, Finset.inf_singleton, id_eq, hIeq]
    · intro J hJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | rfl
      · exact hQ0_prim
      · exact hQprim
    · intro J₁ hJ₁ J₂ hJ₂ hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hJ₁ hJ₂
      simp only [Function.onFun, Submodule.colon_univ]
      rcases hJ₁ with rfl | rfl <;> rcases hJ₂ with rfl | rfl
      · exact absurd rfl hne
      · rw [hQ0_rad, hQrad]; exact hQ0_lt_M.ne
      · rw [hQ0_rad, hQrad]; exact hQ0_lt_M.ne'
      · exact absurd rfl hne
    · intro J hJ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
      rcases hJ with rfl | hJQ
      · have her : ({Q₀, Q} : Finset _).erase Q₀ = {Q} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hx0, h⟩ => h.resolve_left hx0, fun h => ⟨h ▸ hQ0_ne_Q.symm, Or.inr h⟩⟩
        rw [her, Finset.inf_singleton, id_eq]
        exact hnotQle
      · rw [hJQ]
        have her : ({Q₀, Q} : Finset _).erase Q = {Q₀} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hxQ, h⟩ => h.resolve_right hxQ, fun h => ⟨h ▸ hQ0_ne_Q, Or.inl h⟩⟩
        rw [her, Finset.inf_singleton, id_eq]
        exact fun hle => hX0not (hle (Ideal.subset_span rfl))
  have hnotQ1 : ¬ Q₁ ≤ Q₀ := fun hle => by
    have hX1 : X₁ ∈ Q₀ := hle (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [hQ0_eq_ker] at hX1
    change evX1 X₁ = 0 at hX1
    simp only [evX1, X₁, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hX1
    exact Polynomial.X_ne_zero hX1
  have hnotQ2 : ¬ Q₂ ≤ Q₀ := fun hle => by
    have hX01 : X₀ + X₁ ∈ Q₀ := hle (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    rw [hQ0_eq_ker] at hX01
    change evX1 (X₀ + X₁) = 0 at hX01
    simp only [map_add, evX1, X₀, X₁, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add] at hX01
    exact Polynomial.X_ne_zero hX01
  exact ⟨hI_eq_Q01, hI_eq_Q02, hQ1_ne_Q2,
    hmin_pair Q₁ hI_eq_Q01 hQ1_prim hQ1_rad hX0_not_Q1 hnotQ1,
    hmin_pair Q₂ hI_eq_Q02 hQ2_prim hQ2_rad hX0_not_Q2 hnotQ2,
    hQ0_rad, hQ1_rad, hQ2_rad, hQ0_lt_M⟩

/-! ### 4. Uniform Krull Intersection Theorem and `ZMod 6` Sharpness Counterexample -/

/-- **Krull's Intersection Theorem (uniform and pointwise `iff`, W. Krull 1938):** for every
Noetherian commutative ring `R` (including trivial rings) and every ideal `I : Ideal R` (including
`I = ⊥` and `I = ⊤`, with `I ^ 0 = ⊤`), there exists a uniform `a ∈ I` with
`∀ x, x ∈ (⨅ m : ℕ, I ^ m) ↔ (1 - a) * x = 0`, and hence for every `x : R`,
`x ∈ (⨅ m : ℕ, I ^ m) ↔ ∃ a ∈ I, (1 - a) * x = 0`. -/
theorem krull_intersection_mem_iInf_pow_iff {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) :
    (∃ a ∈ I, ∀ x : R, x ∈ (⨅ m : ℕ, I ^ m) ↔ (1 - a) * x = 0) ∧
      ∀ x : R, x ∈ (⨅ m : ℕ, I ^ m) ↔ ∃ a ∈ I, (1 - a) * x = 0 := by
  let J : Ideal R := ⨅ m : ℕ, I ^ m
  have hJ_le_IJ : J ≤ I • J := by
    obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (M := R) J
    have hc1 := hc (c + 1) (Nat.le_succ c)
    simp only [smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left, pow_one] at hc1
    have hinf1 : I ^ (c + 1) ⊓ J = J := inf_eq_right.mpr (iInf_le (fun m => I ^ m) (c + 1))
    have hinf0 : I ^ c ⊓ J = J := inf_eq_right.mpr (iInf_le (fun m => I ^ m) c)
    rw [hinf1, hinf0] at hc1
    exact le_of_eq hc1
  obtain ⟨a, haI, ha_fix⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I J
    (IsNoetherian.noetherian J) hJ_le_IJ
  have hrev : ∀ (b : R) (hb : b ∈ I) (x : R), (1 - b) * x = 0 → x ∈ J := fun b hb x hbx => by
    have hbx' : b * x = x := by
      have : x - b * x = 0 := by simpa [sub_mul] using hbx
      exact (sub_eq_zero.mp this).symm
    rw [Submodule.mem_iInf]
    intro m
    induction m with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ', ← hbx']
      exact Ideal.mul_mem_mul hb ih
  have hunif : ∀ x : R, x ∈ J ↔ (1 - a) * x = 0 := fun x =>
    ⟨fun hx => by
      have hax : a * x = x := ha_fix x hx
      rw [sub_mul, one_mul, hax, sub_self],
     hrev a haI x⟩
  exact ⟨⟨a, haI, hunif⟩, fun x => ⟨fun hx => ⟨a, haI, (hunif x).mp hx⟩,
    fun ⟨b, hb, hbx⟩ => hrev b hb x hbx⟩⟩

/-- **Non-domain sharpness counterexample for Krull's intersection theorem:** in the finite
(hence Noetherian) commutative ring `ZMod 6`, `I := Ideal.span {2}` is a proper nonzero ideal with
`I ^ 0 = ⊤`, `I ^ m = I` for every `m ≥ 1`, and `(⨅ m : ℕ, I ^ m) = I ≠ ⊥` (witnessed by the
uniform element `4 ∈ I` satisfying `(1 - 4) * x = 0 ↔ x ∈ I`). -/
theorem krull_intersection_zmod6_counterexample :
    let I : Ideal (ZMod 6) := Ideal.span {(2 : ZMod 6)}
    I ≠ ⊤ ∧
      I ≠ ⊥ ∧
      (∀ m : ℕ, 1 ≤ m → I ^ m = I) ∧
      (⨅ m : ℕ, I ^ m) = I ∧
      (4 : ZMod 6) ∈ I ∧
      ∀ x : ZMod 6, x ∈ I ↔ (1 - (4 : ZMod 6)) * x = 0 := by
  intro I
  have hmem_iff : ∀ x : ZMod 6, x ∈ I ↔ (1 - (4 : ZMod 6)) * x = 0 := fun x => by
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      have h0 : (1 - (4 : ZMod 6)) * 2 = 0 := by decide
      rw [← mul_assoc, h0, zero_mul]
    · intro hx
      fin_cases x
      · exact ⟨0, rfl⟩
      · exfalso; revert hx; decide
      · exact ⟨1, rfl⟩
      · exfalso; revert hx; decide
      · exact ⟨2, rfl⟩
      · exfalso; revert hx; decide
  have hne_top : I ≠ ⊤ := fun htop => by
    have h1 : (1 : ZMod 6) ∈ I := htop ▸ Submodule.mem_top
    have h := (hmem_iff 1).mp h1
    revert h; decide
  have hne_bot : I ≠ ⊥ := fun hbot => by
    have h2 : (2 : ZMod 6) ∈ (⊥ : Ideal (ZMod 6)) := hbot ▸ Ideal.subset_span rfl
    have h : (2 : ZMod 6) = 0 := Ideal.mem_bot.mp h2
    revert h; decide
  have h4 : (4 : ZMod 6) ∈ I := (hmem_iff 4).mpr (by decide)
  have hsq : I * I = I := by
    apply le_antisymm Ideal.mul_le_left
    rw [Ideal.span_singleton_le_iff_mem]
    have h2eq : (2 : ZMod 6) = 2 * 4 := by decide
    rw [h2eq]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) h4
  have hpow : ∀ m : ℕ, 1 ≤ m → I ^ m = I := fun m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    induction k with
    | zero => exact pow_one I
    | succ k' ih => rw [pow_succ, ih (by omega), hsq]
  have hiInf : (⨅ m : ℕ, I ^ m) = I := by
    apply le_antisymm (iInf_le (fun m => I ^ m) 1 |>.trans_eq (pow_one I))
    rw [le_iInf_iff]
    intro m
    cases m with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact le_top
    | succ k => rw [hpow (k + 1) (Nat.succ_pos k)]
  exact ⟨hne_top, hne_bot, hpow, hiInf, h4, hmem_iff⟩

end Cslib.RingTheory.NoetherLaskerKrull

