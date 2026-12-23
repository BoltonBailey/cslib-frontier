/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Nakayama

/-!
# Vasconcelos Inverses, Local Minimal Generators, Krull Intersection, & Artinian Structure

Strictly zero-`Real`, zero-`Complex`, and zero-`CategoryTheory` (`assert_not_exists Real`,
`assert_not_exists Complex`, `assert_not_exists CategoryTheory.Category`) commutative-algebra
extensions and concrete decompositions over Mathlib's canonical local-ring, torsion-quotient,
`I`-adic filtration, module-length, and Artinian-ring APIs:

1. **Vasconcelos's surjective-endomorphism theorem with explicit polynomial inverse
   (`vasconcelos_surjective_endomorphism_bijective`):** over every commutative ring `R`, every
   surjective `R`-linear endomorphism `f : M →ₗ[R] M` of a finitely generated `R`-module `M` is
   bijective and admits a two-sided `R`-linear inverse `Polynomial.aeval f q` (`q : Polynomial R`).
2. **Local-ring minimal generating cardinality & residue-span lifting
   (`nakayama_local_min_gen_eq_finrank`):** over Mathlib's `[IsLocalRing R]` with maximal ideal
   `𝔪 := IsLocalRing.maximalIdeal R` and Mathlib's canonical `(R ⧸ 𝔪)`-module structure on
   `M ⧸ (𝔪 • ⊤)`, a finite tuple `v : Fin k → M` spans `M` over `R` iff `mk ∘ v` spans
   `M ⧸ (𝔪 • ⊤)` over `R ⧸ 𝔪`, and `d = Module.finrank (R ⧸ 𝔪) (M ⧸ (𝔪 • ⊤))` is the exact
   minimum cardinality of an `R`-generating tuple.
3. **Uniform module Krull intersection (`krull_module_intersection_eq`):** over any Noetherian
   commutative ring `R`, ideal `I`, and finitely generated `R`-module `M`,
   `⨅ n, I ^ n • ⊤ = {m | ∃ a ∈ I, (1 - a) • m = 0}`, witnessed by a single uniform element
   `a ∈ I` satisfying `∀ m : M, m ∈ ⨅ n, I ^ n • ⊤ ↔ (1 - a) • m = 0`.
4. **General non-reduced Artinian local-CRT structure (`artinian_structure_crt_local_decomp`) and
   all-characteristic witnesses (`artinian_structure_zmod72_and_poly_examples`):** canonical
   decomposition `R ≃+* ∀ i : Fin s, R ⧸ (𝔪 i ^ k)` of any `[IsArtinianRing R]` (including
   non-reduced and subsingleton rings) into `[IsArtinianRing]` and `[IsLocalRing]` factors indexed
   by the distinct maximal ideals of `R`, together with concrete non-local, non-reduced Artinian
   decompositions for `ZMod 72 ≃+* ZMod 8 × ZMod 9` and
   `K[X] ⧸ (X ^ 2 * (X - 1) ^ 3) ≃ₐ[K] (K[X] ⧸ (X ^ 2)) × (K[X] ⧸ ((X - 1) ^ 3))` over every
   field `K`.

## Relationship to Mathlib and Sibling Modules

Every statement and proof builds directly on Mathlib's canonical predicates (`IsLocalRing`,
`IsArtinianRing`, `Ring.jacobson`, `nilradical`, `Module.length`, and the built-in
`Module (R ⧸ I) (M ⧸ (I • ⊤))` instance from `Mathlib.Algebra.Module.Torsion.Basic`):

* `vasconcelos_surjective_endomorphism_bijective` strengthens
  `OrzechProperty.bijective_of_surjective_endomorphism` (`Mathlib.RingTheory.OrzechProperty`) by
  exhibiting an explicit two-sided polynomial inverse `Polynomial.aeval f q`, proved directly from
  Mathlib's Cayley–Hamilton theorem for finitely generated modules
  `LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero`
  (`Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap`) applied to `LinearMap.id` over `Polynomial R`.
* Mathlib's `IsLocalRing.spanFinrank_eq_finrank_quotient`
  (`Mathlib.Algebra.Module.SpanRankOperations`) equates `(⊤ : Submodule R M).spanFinrank` with
  `Module.finrank (R ⧸ 𝔪) (M ⧸ (𝔪 • ⊤))` via `TensorProduct` base change; here
  `nakayama_local_min_gen_eq_finrank` gives the `TensorProduct`-free `Fin k`-tuple residue-span
  lift equivalence (`span R (range v) = ⊤ ↔ span (R ⧸ 𝔪) (range (mk ∘ v)) = ⊤`) alongside explicit
  `Fin d` upper and lower generating-tuple bounds directly from `Mathlib.RingTheory.Nakayama`.
* `krull_module_intersection_eq` strengthens Mathlib's pointwise
  `Ideal.mem_iInf_smul_pow_eq_bot_iff` (`Mathlib.RingTheory.Filtration`) with a single uniform
  element `a ∈ I` annihilating `⨅ n, I ^ n • ⊤` via `1 - a`, generalizing the ring-level (`M := R`)
  theorem `Cslib.RingTheory.NoetherLaskerKrull.krull_intersection_mem_iInf_pow_iff` in
  `CslibFrontier.Foundations.RingTheory.NoetherNormalizationCohenSeidenbergAndLaskerNoether`.
* `artinian_structure_crt_local_decomp` extends Mathlib's reduced `IsArtinianRing.equivPi` and
  nilradical-quotient `IsArtinianRing.quotNilradicalPowEquivPi`
  (`Mathlib.RingTheory.Artinian.Module`) via `IsArtinianRing.isNilpotent_jacobson` /
  `IsArtinianRing.isNilpotent_nilradical` (`Mathlib.RingTheory.Artinian.Ring`) and
  `Ideal.quotientInfRingEquivPiQuotient` to an unconditional isomorphism
  `R ≃+* ∀ i : Fin s, R ⧸ (𝔪 i ^ k)` with certified `IsArtinianRing` and `IsLocalRing` factors.

## Main results

* `Cslib.RingTheory.VasconcelosKrullAndArtinian.vasconcelos_surjective_endomorphism_bijective`
* `Cslib.RingTheory.VasconcelosKrullAndArtinian.nakayama_local_min_gen_eq_finrank`
* `Cslib.RingTheory.VasconcelosKrullAndArtinian.krull_module_intersection_eq`
* `Cslib.RingTheory.VasconcelosKrullAndArtinian.artinian_structure_crt_local_decomp`
* `Cslib.RingTheory.VasconcelosKrullAndArtinian.artinian_structure_zmod72_and_poly_examples`

## References

* W. Krull, *Primidealketten in allgemeinen Ringbereichen*, Sitzungsber. Heidelb. Akad. Wiss.
  Math.-Natur. Kl. (1928), 7. Abh., 3–14, and *Dimensionstheorie in Stellenringen*, J. Reine
  Angew. Math. 179 (1938), 204–226.
* T. Nakayama, *A remark on finitely generated modules*, Nagoya Math. J. 3 (1951), 139–140.
* D. Rees, *Two classical theorems of ideal theory*, Proc. Cambridge Philos. Soc. 52 (1956),
  no. 1, 155–157.
* W. V. Vasconcelos, *On finitely generated flat modules*, Trans. Amer. Math. Soc. 138 (1969),
  505–512 (Prop. 1.2, p. 506).
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison–Wesley
  (1969), Props. 2.4, 2.6, 2.8, Thm. 8.7, and Cor. 10.18.
* H. Matsumura, *Commutative Ring Theory*, Cambridge Univ. Press (1989), Thms. 2.1, 2.3, and 8.4.
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists CategoryTheory.Category

namespace Cslib.RingTheory.VasconcelosKrullAndArtinian

universe u v

/-! ### 1. Vasconcelos's surjective-endomorphism theorem and local minimal generators -/

/-- **W. V. Vasconcelos's Surjective Endomorphism Theorem (1969, Prop. 1.2):** over every
commutative ring `R`, every surjective `R`-linear endomorphism `f : M →ₗ[R] M` of a finitely
generated `R`-module `M` is bijective, with an explicit two-sided `R`-linear inverse of the form
`Polynomial.aeval f q` (`q : Polynomial R`). -/
theorem vasconcelos_surjective_endomorphism_bijective {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {f : M →ₗ[R] M}
    (hf : Function.Surjective f) :
    Function.Bijective f ∧
      ∃ q : Polynomial R,
        f.comp (Polynomial.aeval f q) = LinearMap.id ∧
          (Polynomial.aeval f q).comp f = LinearMap.id := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · have : Subsingleton M := Module.subsingleton R M
    refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _, hf⟩, 0, ?_, ?_⟩ <;>
      · ext m
        exact Subsingleton.elim _ _
  · let : Module (Polynomial R) M := Module.compHom M (Polynomial.aeval f).toRingHom
    have hsmul : ∀ (p : Polynomial R) (m : M), p • m = Polynomial.aeval f p m := fun _ _ => rfl
    have : IsScalarTower R (Polynomial R) M := IsScalarTower.of_algebraMap_smul fun r m => by
      rw [hsmul, Polynomial.algebraMap_eq, Polynomial.aeval_C, Module.algebraMap_end_apply]
    have : Module.Finite (Polynomial R) M := Module.Finite.of_restrictScalars_finite R _ M
    let J : Ideal (Polynomial R) := Ideal.span ({Polynomial.X} : Set (Polynomial R))
    have hrange : LinearMap.range (LinearMap.id : Module.End (Polynomial R) M) ≤
        J • (⊤ : Submodule (Polynomial R) M) := by
      rintro m -
      obtain ⟨m', hm'⟩ := hf m
      have hx : (Polynomial.X : Polynomial R) • m' = m := by rw [hsmul, Polynomial.aeval_X, hm']
      rw [← hx]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton Polynomial.X))
        (Submodule.mem_top (R := Polynomial R) (x := m'))
    obtain ⟨p, hmon, _, hcoeff, haev⟩ :=
      LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
        (Polynomial R) (LinearMap.id : Module.End (Polynomial R) M) J hrange
    let a : Polynomial R := -(∑ k ∈ Finset.range p.natDegree, p.coeff k)
    have haJ : a ∈ J := by
      refine J.neg_mem (J.sum_mem fun k hk => ?_)
      have hklt : k < p.natDegree := Finset.mem_range.mp hk
      exact Ideal.pow_le_self (Nat.sub_ne_zero_of_lt hklt) (hcoeff k)
    have hann : ∀ m : M, (1 - a) • m = 0 := by
      intro m
      have heval :
          Polynomial.aeval (LinearMap.id : Module.End (Polynomial R) M) p m = p.eval 1 • m := by
        have hid : (LinearMap.id : Module.End (Polynomial R) M) = 1 := rfl
        rw [hid, Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range,
          Finset.sum_smul, LinearMap.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [one_pow, mul_one, LinearMap.smul_apply, one_apply_eq_self]
      have hpe : p.eval 1 = 1 - a := by
        rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, sub_neg_eq_add,
          add_comm, one_pow, mul_one]
        have hsum : ∑ k ∈ Finset.range p.natDegree, p.coeff k * (1 : Polynomial R) ^ k =
            ∑ k ∈ Finset.range p.natDegree, p.coeff k :=
          Finset.sum_congr rfl fun k _ => by rw [one_pow, mul_one]
        rw [hsum, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
      rw [← hpe, ← heval, haev, LinearMap.zero_apply]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp haJ
    have hfg : f.comp (Polynomial.aeval f q) = LinearMap.id := by
      ext m
      have h0 := hann m
      rw [hq, hsmul, map_sub, map_one, map_mul, Polynomial.aeval_X, LinearMap.sub_apply,
        one_apply_eq_self, mul_apply_eq_comp, sub_eq_zero] at h0
      exact h0.symm
    have hgf : (Polynomial.aeval f q).comp f = LinearMap.id := by
      ext m
      have h0 := hann m
      rw [hq, mul_comm, hsmul, map_sub, map_one, map_mul, Polynomial.aeval_X,
        LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp, sub_eq_zero] at h0
      exact h0.symm
    refine ⟨⟨?_, hf⟩, q, hfg, hgf⟩
    intro x y hxy
    have hx := congrArg (fun L : M →ₗ[R] M => L x) hgf
    have hy := congrArg (fun L : M →ₗ[R] M => L y) hgf
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]

/-- **Nakayama Minimal Generating Cardinality over Local Rings:** for a commutative local ring `R`
with maximal ideal `𝔪 := IsLocalRing.maximalIdeal R` and a finitely generated `R`-module `M`, a
finite tuple `v : Fin k → M` spans `M` over `R` iff `mk ∘ v` spans `M ⧸ (𝔪 • ⊤)` over `R ⧸ 𝔪`
(under Mathlib's canonical `Module (R ⧸ 𝔪) (M ⧸ (𝔪 • ⊤))` instance); hence
`d = Module.finrank (R ⧸ 𝔪) (M ⧸ (𝔪 • ⊤))` is the exact minimum size of an `R`-generating tuple. -/
theorem nakayama_local_min_gen_eq_finrank (R : Type u) (M : Type v) [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
    let d : ℕ := Module.finrank (R ⧸ 𝔪) (M ⧸ (𝔪 • (⊤ : Submodule R M)))
    (∀ {k : ℕ} (v : Fin k → M),
      Submodule.span R (Set.range v) = ⊤ ↔
        Submodule.span (R ⧸ 𝔪)
          (Set.range (Submodule.Quotient.mk (p := 𝔪 • (⊤ : Submodule R M)) ∘ v)) = ⊤) ∧
      (∃ v : Fin d → M, Submodule.span R (Set.range v) = ⊤) ∧
      ∀ k : ℕ, (∃ v : Fin k → M, Submodule.span R (Set.range v) = ⊤) → d ≤ k := by
  let 𝔪 : Ideal R := IsLocalRing.maximalIdeal R
  let K : Submodule R M := 𝔪 • (⊤ : Submodule R M)
  have hspan : ∀ {k : ℕ} (v : Fin k → M),
      Submodule.span R (Set.range v) = ⊤ ↔
        Submodule.span (R ⧸ 𝔪)
          (Set.range (Submodule.Quotient.mk (p := K) ∘ v)) = ⊤ := by
    intro k v
    have hmap : (Submodule.span R (Set.range v)).map K.mkQ =
        (Submodule.span (R ⧸ 𝔪)
          (Set.range (Submodule.Quotient.mk (p := K) ∘ v))).restrictScalars R := by
      rw [Submodule.restrictScalars_span R (R ⧸ 𝔪) Ideal.Quotient.mk_surjective,
        Submodule.map_span, Set.range_comp]
      rfl
    constructor
    · intro hv
      rw [eq_top_iff]
      intro q _
      obtain ⟨m, rfl⟩ := K.mkQ_surjective q
      have hq : K.mkQ m ∈ (Submodule.span R (Set.range v)).map K.mkQ := by
        rw [hv]
        exact ⟨m, trivial, rfl⟩
      rw [hmap] at hq
      exact hq
    · intro hq
      rw [← top_le_iff]
      refine Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
        (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge ?_
      intro m _
      have hm1 : K.mkQ m ∈ (Submodule.span R (Set.range v)).map K.mkQ := by
        rw [hmap]
        change K.mkQ m ∈ Submodule.span (R ⧸ 𝔪) _
        rw [hq]
        trivial
      obtain ⟨w, hw, hwm⟩ := hm1
      have hdiff : m - w ∈ K := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact hwm.symm
      have heq : m = w + (m - w) := by abel
      rw [heq]
      exact Submodule.add_mem_sup hw hdiff
  have : Module.Finite (R ⧸ 𝔪) (M ⧸ K) := by
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
    refine Module.Finite.of_fg_top ?_
    rw [← (hspan g).mp hg]
    exact Submodule.fg_span (Set.finite_range _)
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  refine ⟨hspan, ?_, ?_⟩
  · let b := Module.finBasis (R ⧸ 𝔪) (M ⧸ K)
    have hlift : ∀ i : Fin (Module.finrank (R ⧸ 𝔪) (M ⧸ K)),
        ∃ m : M, Submodule.Quotient.mk (p := K) m = b i :=
      fun i => Submodule.Quotient.mk_surjective _ (b i)
    choose v hv using hlift
    refine ⟨v, (hspan v).mpr ?_⟩
    have hcomp : Submodule.Quotient.mk (p := K) ∘ v = b := funext hv
    rw [hcomp]
    exact b.span_eq
  · rintro k ⟨v, hv⟩
    have hvq := (hspan v).mp hv
    let L : (Fin k → R ⧸ 𝔪) →ₗ[R ⧸ 𝔪] (M ⧸ K) :=
      Fintype.linearCombination (R ⧸ 𝔪) (Submodule.Quotient.mk (p := K) ∘ v)
    have hLsurj : Function.Surjective L := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hvq]
    calc
      Module.finrank (R ⧸ 𝔪) (M ⧸ K)
          ≤ Module.finrank (R ⧸ 𝔪) (Fin k → R ⧸ 𝔪) :=
        LinearMap.finrank_le_finrank_of_surjective hLsurj
      _ = k := by simp only [Module.finrank_fin_fun]

/-! ### 2. W. Krull's (1928/1938) uniform module intersection theorem -/

/-- **W. Krull's Uniform Module Intersection Identity (1928/1938; Rees 1956):** for every Noetherian
commutative ring `R`, ideal `I : Ideal R`, and finitely generated `R`-module `M`,
`⨅ n : ℕ, I ^ n • ⊤ = {m : M | ∃ a ∈ I, (1 - a) • m = 0}`, with a single uniform element `a ∈ I`
satisfying `∀ m : M, m ∈ ⨅ n : ℕ, I ^ n • ⊤ ↔ (1 - a) • m = 0`. -/
theorem krull_module_intersection_eq {R : Type u} {M : Type v} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (I : Ideal R) :
    (((⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)) : Submodule R M) : Set M) =
        {m : M | ∃ a : R, a ∈ I ∧ (1 - a) • m = 0} ∧
      ∃ a : R, a ∈ I ∧ ∀ m : M,
        m ∈ (⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)) ↔ (1 - a) • m = 0 := by
  let E : Submodule R M := ⨅ n : ℕ, I ^ n • (⊤ : Submodule R M)
  have hpt : ∀ m : M, m ∈ E ↔ ∃ b : R, b ∈ I ∧ (1 - b) • m = 0 := fun m => by
    rw [I.mem_iInf_smul_pow_eq_bot_iff m]
    exact ⟨fun ⟨⟨b, hb⟩, hbm⟩ => ⟨b, hb, by rw [sub_smul, one_smul, hbm, sub_self]⟩,
      fun ⟨b, hb, hbm⟩ => ⟨⟨b, hb⟩, by
        rw [sub_smul, one_smul, sub_eq_zero] at hbm
        exact hbm.symm⟩⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I E
  have hE_le : E ≤ I • E := by
    have h := hk (k + 1) (Nat.le_succ k)
    rw [inf_eq_right.mpr (iInf_le (fun n => I ^ n • (⊤ : Submodule R M)) (k + 1)),
      inf_eq_right.mpr (iInf_le (fun n => I ^ n • (⊤ : Submodule R M)) k),
      Nat.add_sub_cancel_left, pow_one] at h
    exact le_of_eq h
  obtain ⟨a, ha, ha_fix⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I E
    (IsNoetherian.noetherian E) hE_le
  exact ⟨Set.ext hpt, a, ha, fun m =>
    ⟨fun hm => by rw [sub_smul, one_smul, ha_fix m hm, sub_self],
      fun hm => (hpt m).mpr ⟨a, ha, hm⟩⟩⟩

/-! ### 3. Commutative Artinian local-CRT structure and all-characteristic decompositions -/

/-- **Commutative Artinian Structure Theorem (Canonical CRT Local-Ring Decomposition):**
every commutative Artinian ring `R` decomposes canonically via `r ↦ (r mod 𝔪 i ^ k)_i` into a
finite product `∀ i : Fin s, R ⧸ (𝔪 i ^ k)` of commutative Artinian local rings indexed by the `s`
distinct maximal ideals of `R` (`s = 0 ↔ Subsingleton R`), with `Ring.jacobson R ^ k = ⊥` and
`nilradical R ^ k = ⊥` for some `k ≥ 1`. -/
theorem artinian_structure_crt_local_decomp (R : Type u) [CommRing R] [IsArtinianRing R] :
    ∃ (s k : ℕ) (𝔪 : Fin s → Ideal R) (e : R ≃+* (∀ i : Fin s, R ⧸ (𝔪 i ^ k))),
      1 ≤ k ∧
        Function.Injective 𝔪 ∧
        Set.range 𝔪 = {M : Ideal R | M.IsMaximal} ∧
        (s = 0 ↔ Subsingleton R) ∧
        Ring.jacobson R ^ k = ⊥ ∧
        nilradical R ^ k = ⊥ ∧
        (∀ i : Fin s, IsArtinianRing (R ⧸ (𝔪 i ^ k)) ∧ IsLocalRing (R ⧸ (𝔪 i ^ k))) ∧
        ∀ r : R, ∀ i : Fin s, e r i = Ideal.Quotient.mk (𝔪 i ^ k) r := by
  let : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  let s : ℕ := Fintype.card (MaximalSpectrum R)
  let σ : Fin s ≃ MaximalSpectrum R := (Fintype.equivFin (MaximalSpectrum R)).symm
  let 𝔪 : Fin s → Ideal R := fun i => (σ i).asIdeal
  obtain ⟨k₀, hk₀⟩ := IsArtinianRing.isNilpotent_jacobson R
  let k : ℕ := k₀ + 1
  have hk1 : 1 ≤ k := Nat.succ_pos k₀
  have hJk : Ring.jacobson R ^ k = ⊥ := by
    rw [pow_succ, hk₀, zero_mul, Ideal.zero_eq_bot]
  have hNilEq : nilradical R = Ring.jacobson R := by
    rw [nilradical, Ideal.zero_eq_bot, ← IsArtinianRing.jacobson_eq_radical, Ideal.jacobson_bot]
  have hNk : nilradical R ^ k = ⊥ := by rw [hNilEq, hJk]
  have h𝔪_inj : Function.Injective 𝔪 := fun i j hij =>
    σ.injective (MaximalSpectrum.ext hij)
  have h𝔪_max : ∀ i : Fin s, (𝔪 i).IsMaximal := fun i => (σ i).isMaximal
  have hrange : Set.range 𝔪 = {M : Ideal R | M.IsMaximal} := by
    ext M
    exact ⟨fun ⟨i, hi⟩ => hi ▸ h𝔪_max i,
      fun hM => ⟨σ.symm ⟨M, hM⟩, congrArg MaximalSpectrum.asIdeal (σ.apply_symm_apply ⟨M, hM⟩)⟩⟩
  have hs0 : s = 0 ↔ Subsingleton R := by
    rw [Fintype.card_eq_zero_iff]
    constructor
    · intro hempty
      by_contra hns
      have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hns
      obtain ⟨M, hM⟩ := Ideal.exists_maximal R
      exact hempty.false ⟨M, hM⟩
    · intro hsub
      exact ⟨fun M => M.isMaximal.ne_top (Subsingleton.elim M.asIdeal ⊤)⟩
  let e : R ≃+* (∀ i : Fin s, R ⧸ (𝔪 i ^ k)) :=
    (RingEquiv.quotientBot R).symm.trans <|
      (Ideal.quotEquivOfEq hNk.symm).trans <|
        (IsArtinianRing.quotNilradicalPowEquivPi R k).toRingEquiv.trans
          (RingEquiv.piCongrLeft' (fun I : MaximalSpectrum R => R ⧸ I.asIdeal ^ k) σ.symm)
  refine ⟨s, k, 𝔪, e, hk1, h𝔪_inj, hrange, hs0, hJk, hNk, ?_, fun _ _ => rfl⟩
  intro i
  refine ⟨Ideal.Quotient.mk_surjective.isArtinianRing, ?_⟩
  have hpow_le : 𝔪 i ^ k ≤ 𝔪 i := Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp hk1)
  refine IsLocalRing.of_unique_max_ideal ⟨(𝔪 i).map (Ideal.Quotient.mk (𝔪 i ^ k)), ?_, ?_⟩
  · dsimp only
    have hcomap : ((𝔪 i).map (Ideal.Quotient.mk (𝔪 i ^ k))).comap
        (Ideal.Quotient.mk (𝔪 i ^ k)) = 𝔪 i := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      have hker : Ideal.comap (Ideal.Quotient.mk (𝔪 i ^ k)) ⊥ = 𝔪 i ^ k := by
        ext r
        simp only [Ideal.mem_comap, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
      rw [hker, sup_eq_left.mpr hpow_le]
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => (h𝔪_max i).ne_top ((Ideal.eq_top_iff_one _).mpr
      (by rw [← hcomap]; exact h1)), ?_⟩
    intro J q hle hq hqJ
    have hJcomap : 𝔪 i ≤ J.comap (Ideal.Quotient.mk (𝔪 i ^ k)) :=
      hcomap.symm.le.trans (Ideal.comap_mono hle)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hr : r ∉ 𝔪 i := fun hrm => hq (Ideal.mem_map_of_mem _ hrm)
    have htop : J.comap (Ideal.Quotient.mk (𝔪 i ^ k)) = ⊤ := by
      by_contra hJne
      have heq := (h𝔪_max i).eq_of_le hJne hJcomap
      exact hr (heq ▸ hqJ)
    have h1 : (1 : R) ∈ J.comap (Ideal.Quotient.mk (𝔪 i ^ k)) := by rw [htop]; trivial
    simpa only [Ideal.mem_comap, map_one] using h1
  · intro Q hQ
    have hPmax : (Q.comap (Ideal.Quotient.mk (𝔪 i ^ k))).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hle : 𝔪 i ^ k ≤ Q.comap (Ideal.Quotient.mk (𝔪 i ^ k)) := by
      intro r hr
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      exact Q.zero_mem
    have hmi_le : 𝔪 i ≤ Q.comap (Ideal.Quotient.mk (𝔪 i ^ k)) :=
      hPmax.isPrime.le_of_pow_le hle
    have heq : 𝔪 i = Q.comap (Ideal.Quotient.mk (𝔪 i ^ k)) :=
      (h𝔪_max i).eq_of_le hPmax.ne_top hmi_le
    have hmap : Q = (Q.comap (Ideal.Quotient.mk (𝔪 i ^ k))).map
        (Ideal.Quotient.mk (𝔪 i ^ k)) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q).symm
    rw [hmap, ← heq]

/-! #### Principal-nilpotent local ring and product helpers for concrete examples -/

private lemma local_principal_nilpotent_structure {R : Type u} [CommRing R]
    (π : R) (e : ℕ) (he : 1 ≤ e) (hzero : π ^ e = 0) (hne : π ^ (e - 1) ≠ 0)
    (hdich : ∀ x : R, IsUnit x ∨ ∃ y : R, x = π * y) :
    IsArtinianRing R ∧ IsLocalRing R ∧ Module.length R R = e ∧
      Ring.jacobson R = Ideal.span ({π} : Set R) := by
  have : Nontrivial R := ⟨⟨π ^ (e - 1), 0, hne⟩⟩
  have hfactor : ∀ (n : ℕ) (x : R), x ≠ 0 →
      (∃ y : R, x = π ^ n * y) → ∃ (j : ℕ) (u : R), j < e ∧ IsUnit u ∧ x = u * π ^ j := by
    intro n
    have hdesc : ∀ (d : ℕ) (j : ℕ) (x : R), j + d = e → x ≠ 0 →
        (∃ y : R, x = π ^ j * y) → ∃ (m : ℕ) (u : R), m < e ∧ IsUnit u ∧ x = u * π ^ m := by
      intro d
      induction d with
      | zero =>
        rintro j x hj hx ⟨y, rfl⟩
        have hje : j = e := by omega
        rw [hje, hzero, zero_mul] at hx
        exact False.elim (hx rfl)
      | succ d ih =>
        rintro j x hj hx ⟨y, rfl⟩
        rcases hdich y with hyu | ⟨z, rfl⟩
        · exact ⟨j, y, by omega, hyu, (mul_comm y (π ^ j)).symm⟩
        · exact ih (j + 1) (π ^ j * (π * z)) (by omega) hx
            ⟨z, by rw [pow_succ, mul_assoc]⟩
    intro x hx hxy
    exact hdesc (e - n) n x (by
      by_cases hne' : n ≤ e
      · omega
      · obtain ⟨y, rfl⟩ := hxy
        have hsplit : n = e + (n - e) := by omega
        rw [hsplit, pow_add, hzero, zero_mul, zero_mul] at hx
        exact False.elim (hx rfl)) hx hxy
  have hIdeal_eq : ∀ I : Ideal R, ∃ j : ℕ, j ≤ e ∧ I = Ideal.span ({π ^ j} : Set R) := by
    intro I
    by_cases hbot : I = ⊥
    · exact ⟨e, le_rfl, by rw [hbot, hzero, Ideal.span_singleton_zero]⟩
    · have hneI : Set.Nonempty {j : ℕ | j < e ∧ π ^ j ∈ I} := by
        have hex : ∃ x ∈ I, x ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hbot (eq_bot_iff.mpr fun x hx => (Submodule.mem_bot R).mpr (hall x hx))
        obtain ⟨x, hxI, hx0⟩ := hex
        obtain ⟨j, u, hje, hu, hxu⟩ := hfactor 0 x hx0 ⟨x, by rw [pow_zero, one_mul]⟩
        obtain ⟨u', rfl⟩ := hu
        have hpi : π ^ j ∈ I := by
          have h1 : (u'⁻¹ : Rˣ) * x ∈ I := I.mul_mem_left _ hxI
          rw [hxu] at h1
          simpa only [Units.inv_mul_cancel_left] using h1
        exact ⟨j, hje, hpi⟩
      let j₀ := WellFounded.min Nat.lt_wfRel.wf _ hneI
      have hj₀ := WellFounded.min_mem Nat.lt_wfRel.wf _ hneI
      refine ⟨j₀, hj₀.left.le, le_antisymm ?_
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hj₀.right))⟩
      intro x hxI
      by_cases hx0 : x = 0
      · rw [hx0]; exact Submodule.zero_mem _
      · obtain ⟨m, u, hme, hu, hxu⟩ := hfactor 0 x hx0 ⟨x, by rw [pow_zero, one_mul]⟩
        obtain ⟨u', rfl⟩ := hu
        have hpm : π ^ m ∈ I := by
          have h1 : (u'⁻¹ : Rˣ) * x ∈ I := I.mul_mem_left _ hxI
          rw [hxu] at h1
          simpa only [Units.inv_mul_cancel_left] using h1
        have hjm : j₀ ≤ m :=
          not_lt.mp (WellFounded.not_lt_min Nat.lt_wfRel.wf {j : ℕ | j < e ∧ π ^ j ∈ I}
            ⟨hme, hpm⟩)
        rw [Ideal.mem_span_singleton, hxu, show m = j₀ + (m - j₀) by omega, pow_add]
        exact ⟨(u' : R) * π ^ (m - j₀), by ring⟩
  have hpow_lt : ∀ j : ℕ, j < e →
      Ideal.span ({π ^ (j + 1)} : Set R) < Ideal.span ({π ^ j} : Set R) := by
    intro j hj
    refine lt_of_le_of_ne (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_span_singleton.mpr ⟨π, by rw [pow_succ]⟩))) fun heq => ?_
    have hmem : π ^ j ∈ Ideal.span ({π ^ (j + 1)} : Set R) := by
      rw [heq]; exact Ideal.subset_span rfl
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    apply hne
    have hsplit : e - 1 = j + (e - 1 - j) := by omega
    have hsum : (j + 1) + (e - 1 - j) = e := by omega
    calc
      π ^ (e - 1) = π ^ j * π ^ (e - 1 - j) := by rw [← pow_add, ← hsplit]
      _ = (π ^ (j + 1) * r) * π ^ (e - 1 - j) := by rw [hr]
      _ = (π ^ (j + 1) * π ^ (e - 1 - j)) * r := by ring
      _ = π ^ e * r := by rw [← pow_add, hsum]
      _ = 0 := by rw [hzero, zero_mul]
  have hpow_inj : ∀ j₁ j₂ : ℕ, j₁ ≤ e → j₂ ≤ e →
      Ideal.span ({π ^ j₁} : Set R) = Ideal.span ({π ^ j₂} : Set R) → j₁ = j₂ := by
    have hlt_all : ∀ a b : ℕ, a < b → b ≤ e →
        Ideal.span ({π ^ b} : Set R) < Ideal.span ({π ^ a} : Set R) := by
      intro a b hab hbe
      induction b with
      | zero => omega
      | succ b ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
        · exact hpow_lt a (by omega)
        · exact (hpow_lt b (by omega)).trans (ih hlt (by omega))
    intro j₁ j₂ h1 h2 heq
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact False.elim ((hlt_all j₁ j₂ hlt h2).ne heq.symm)
    · rfl
    · exact False.elim ((hlt_all j₂ j₁ hgt h1).ne heq)
  let cs : CompositionSeries (Submodule R R) :=
    { length := e
      toFun := fun i : Fin (e + 1) => Ideal.span ({π ^ (e - i.val)} : Set R)
      step := fun i => by
        change Ideal.span ({π ^ (e - i.val)} : Set R) ⋖
          Ideal.span ({π ^ (e - (i.val + 1))} : Set R)
        have hsub : e - i.val = (e - (i.val + 1)) + 1 := by omega
        rw [hsub, covBy_iff_lt_and_eq_or_eq]
        refine ⟨hpow_lt (e - (i.val + 1)) (by omega), ?_⟩
        intro W hW1 hW2
        obtain ⟨j, hje, rfl⟩ := hIdeal_eq W
        have hj_le : j ≤ e - (i.val + 1) + 1 := by
          by_contra hgt
          have hle_j : Ideal.span ({π ^ j} : Set R) ≤
              Ideal.span ({π ^ (e - (i.val + 1) + 1)} : Set R) :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
              (Ideal.mem_span_singleton.mpr ⟨π ^ (j - (e - (i.val + 1) + 1)), by
                rw [← pow_add]; congr 1; omega⟩))
          have heq := le_antisymm hle_j hW1
          have := hpow_inj j (e - (i.val + 1) + 1) hje (by omega) heq
          omega
        have hj_ge : e - (i.val + 1) ≤ j := by
          by_contra hlt
          have hle_j : Ideal.span ({π ^ (e - (i.val + 1))} : Set R) ≤
              Ideal.span ({π ^ j} : Set R) :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
              (Ideal.mem_span_singleton.mpr ⟨π ^ ((e - (i.val + 1)) - j), by
                rw [← pow_add]; congr 1; omega⟩))
          have heq := le_antisymm hW2 hle_j
          have := hpow_inj j (e - (i.val + 1)) hje (by omega) heq
          omega
        rcases eq_or_lt_of_le hj_le with rfl | hlt
        · exact Or.inl rfl
        · right
          have hj_eq : j = e - (i.val + 1) := by omega
          rw [hj_eq] }
  have hhead : cs.head = ⊥ := by
    change Ideal.span ({π ^ (e - 0)} : Set R) = ⊥
    rw [Nat.sub_zero, hzero, Ideal.span_singleton_zero]
  have hlast : cs.last = ⊤ := by
    change Ideal.span ({π ^ (e - e)} : Set R) = ⊤
    rw [Nat.sub_self, pow_zero, Ideal.span_singleton_one]
  have hFL : IsFiniteLength R R := isFiniteLength_of_exists_compositionSeries ⟨cs, hhead, hlast⟩
  have hArt : IsArtinianRing R := (isFiniteLength_iff_isNoetherian_isArtinian.mp hFL).right
  have hLen : Module.length R R = e := (Module.length_compositionSeries cs hhead hlast).symm
  have hLoc : IsLocalRing R := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => ?_
    rcases hdich x with hu | ⟨y, rfl⟩
    · exact Or.inl hu
    · right
      have hpow0 : (π * y) ^ e = 0 := by rw [mul_pow, hzero, zero_mul]
      refine isUnit_iff_exists_inv.mpr ⟨∑ j ∈ Finset.range e, (π * y) ^ j, ?_⟩
      have hgeom := geom_sum_mul_neg (π * y) e
      rw [mul_comm, hgeom, hpow0, sub_zero]
  have : IsLocalRing R := hLoc
  have hJac : Ring.jacobson R = Ideal.span ({π} : Set R) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Ideal.mem_span_singleton]
    constructor
    · intro hnu
      rcases hdich x with hu | ⟨y, rfl⟩
      · exact False.elim (hnu hu)
      · exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩ hu
      have hpow_unit : IsUnit ((π * y) ^ e) := hu.pow e
      rw [mul_pow, hzero, zero_mul] at hpow_unit
      exact not_isUnit_zero hpow_unit
  exact ⟨hArt, hLoc, hLen, hJac⟩

private lemma poly_linear_pow_quotient_structure {K : Type u} [Field K] (a : K) (e : ℕ)
    (he : 1 ≤ e) :
    let p : Polynomial K := (Polynomial.X - Polynomial.C a) ^ e
    let Q := Polynomial K ⧸ Ideal.span ({p} : Set (Polynomial K))
    IsArtinianRing Q ∧ IsLocalRing Q ∧ Module.length Q Q = e ∧
      Ring.jacobson Q =
        Ideal.span ({Ideal.Quotient.mk _ (Polynomial.X - Polynomial.C a)} : Set Q) := by
  intro p Q
  let π : Q := Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial K)))
    (Polynomial.X - Polynomial.C a)
  have hzero : π ^ e = 0 := by
    change Ideal.Quotient.mk _ ((Polynomial.X - Polynomial.C a) ^ e) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hne : π ^ (e - 1) ≠ 0 := by
    change Ideal.Quotient.mk _ ((Polynomial.X - Polynomial.C a) ^ (e - 1)) ≠ 0
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    rintro ⟨q, hq⟩
    have hne0 : (Polynomial.X - Polynomial.C a) ^ (e - 1) ≠ 0 :=
      (Polynomial.monic_X_sub_C a |>.pow (e - 1)).ne_zero
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hne0 hq
    have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a |>.pow e).ne_zero hq0,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
      mul_one, mul_one] at hdeg
    omega
  have hdich : ∀ x : Q, IsUnit x ∨ ∃ y : Q, x = π * y := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hdiv : (Polynomial.X - Polynomial.C a) ∣ (f - Polynomial.C (f.eval a)) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
        sub_self]
    obtain ⟨g, hg⟩ := hdiv
    have hf : f = Polynomial.C (f.eval a) + (Polynomial.X - Polynomial.C a) * g := by
      rw [← hg]; ring
    by_cases h0 : f.eval a = 0
    · right
      refine ⟨Ideal.Quotient.mk _ g, ?_⟩
      rw [hf, h0, map_zero, zero_add, map_mul]
    · left
      let c : K := f.eval a
      let t : Q := Ideal.Quotient.mk _ (Polynomial.C c⁻¹ * ((Polynomial.X - Polynomial.C a) * g))
      have hte : t ^ e = 0 := by
        have h1 : t = π * Ideal.Quotient.mk _ (Polynomial.C c⁻¹ * g) := by
          simp only [t, π, ← map_mul]
          congr 1; ring
        rw [h1, mul_pow, hzero, zero_mul]
      have hprod : (1 + t) * (∑ j ∈ Finset.range e, (-t) ^ j) = 1 := by
        have hgeom := geom_sum_mul_neg (-t) e
        have hsub : 1 - (-t) = 1 + t := by ring
        rw [hsub, mul_comm] at hgeom
        have hneg : (-t) ^ e = 0 := by
          rw [neg_eq_neg_one_mul t, mul_pow, hte, mul_zero]
        rw [hgeom, hneg, sub_zero]
      have hmk : Ideal.Quotient.mk (Ideal.span ({p} : Set (Polynomial K))) f =
          Ideal.Quotient.mk _ (Polynomial.C c) * (1 + t) := by
        rw [hf, map_add, mul_add, mul_one]
        congr 1
        simp only [t, ← map_mul]
        congr 1
        rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ h0, map_one, one_mul]
      rw [hmk]
      refine IsUnit.mul ?_ (isUnit_iff_exists_inv.mpr ⟨∑ j ∈ Finset.range e, (-t) ^ j, hprod⟩)
      refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ (Polynomial.C c⁻¹), ?_⟩
      rw [← map_mul, ← Polynomial.C_mul, mul_inv_cancel₀ h0, map_one, map_one]
  exact local_principal_nilpotent_structure π e he hzero hne hdich

private lemma length_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  let o : Submodule R R ≃o Submodule S S :=
    { toFun := Ideal.map e.toRingHom
      invFun := Ideal.comap e.toRingHom
      left_inv := fun I => Ideal.comap_map_of_bijective e.toRingHom e.bijective
      right_inv := Ideal.map_comap_of_surjective e.toRingHom e.surjective
      map_rel_iff' := fun {I J} =>
        ⟨fun h => by
          rw [← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := I),
            ← Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)]
          exact Ideal.comap_mono h,
         fun h => Ideal.map_mono h⟩ }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso o

private lemma length_prod_ring {A B : Type u} [CommRing A] [CommRing B] :
    Module.length (A × B) (A × B) = Module.length A A + Module.length B B := by
  let algA : Algebra (A × B) A := RingHom.toAlgebra (RingHom.fst A B)
  let algB : Algebra (A × B) B := RingHom.toAlgebra (RingHom.snd A B)
  let : IsScalarTower (A × B) A A := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower (A × B) B B := IsScalarTower.of_algebraMap_eq' rfl
  let f : A →ₗ[A × B] A × B :=
    { toFun := fun a => (a, 0)
      map_add' := fun a₁ a₂ => by simp only [Prod.mk_add_mk, add_zero]
      map_smul' := fun p a => by
        change (p.fst * a, 0) = (p.fst * a, p.snd * 0)
        simp only [mul_zero] }
  let g : A × B →ₗ[A × B] B :=
    { toFun := fun p => p.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hex : Function.Exact f g := by
    intro p
    change p.snd = 0 ↔ ∃ a : A, (a, (0 : B)) = p
    exact ⟨fun hp => ⟨p.fst, Prod.ext rfl hp.symm⟩, fun ⟨_, ha⟩ => congrArg Prod.snd ha.symm⟩
  rw [Module.length_eq_add_of_exact f g (fun _ _ h => congrArg Prod.fst h) Prod.snd_surjective hex,
    Module.length_eq_of_surjective (S := A × B) (R := A) (M := A) Prod.fst_surjective,
    Module.length_eq_of_surjective (S := A × B) (R := B) (M := B) Prod.snd_surjective]

private lemma not_isLocalRing_of_ringEquiv_prod {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Nontrivial A] [Nontrivial B] (e : R ≃+* A × B) : ¬ IsLocalRing R := by
  intro hloc
  have : IsLocalRing (A × B) := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hsum : ((1 : A), (0 : B)) + ((0 : A), (1 : B)) = 1 := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, add_zero, zero_add, Prod.fst_one, Prod.snd_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hu1 | hu2
  · exact not_isUnit_zero (Prod.isUnit_iff.mp hu1).right
  · exact not_isUnit_zero (Prod.isUnit_iff.mp hu2).left

private lemma mem_jacobson_prod_iff {A B : Type u} [CommRing A] [CommRing B] (x : A × B) :
    x ∈ Ring.jacobson (A × B) ↔ x.fst ∈ Ring.jacobson A ∧ x.snd ∈ Ring.jacobson B := by
  simp only [Ring.mem_jacobson_iff, Prod.forall, Prod.isUnit_iff, Prod.fst_add, Prod.snd_add,
    Prod.fst_one, Prod.snd_one, Prod.fst_mul, Prod.snd_mul]
  exact ⟨fun h => ⟨fun a => (h a 0).left, fun b => (h 0 b).right⟩,
    fun h a b => ⟨h.left a, h.right b⟩⟩

private lemma mem_jacobson_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (x : R) : x ∈ Ring.jacobson R ↔ e x ∈ Ring.jacobson S := by
  simp only [Ring.mem_jacobson_iff]
  constructor
  · intro h y
    have h1 := (h (e.symm y)).map e.toRingHom
    rw [map_add, map_one, map_mul] at h1
    change IsUnit (e x * e (e.symm y) + 1) at h1
    rwa [RingEquiv.apply_symm_apply] at h1
  · intro h y
    have h1 := (h (e y)).map e.symm.toRingHom
    rw [map_add, map_one, map_mul] at h1
    change IsUnit (e.symm (e x) * e.symm (e y) + 1) at h1
    rwa [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h1

/-- **Concrete Non-Reduced Artinian Decompositions (`ZMod 72` and `K[X] ⧸ (X ^ 2 * (X - 1) ^ 3)`):**
`ZMod 72 ≃+* ZMod 8 × ZMod 9` is Artinian and non-local, with Artinian local factors of lengths
`3 + 2 = 5`, `Ring.jacobson (ZMod 72) = span {6}`, `J ^ 2 ≠ ⊥`, and `J ^ 3 = ⊥`; and over every
field `K` (including `ZMod 2` and `ZMod 3`),
`K[X] ⧸ (X ^ 2 * (X - 1) ^ 3) ≃ₐ[K] (K[X] ⧸ (X ^ 2)) × (K[X] ⧸ ((X - 1) ^ 3))` is Artinian and
non-local, with Artinian local factors of lengths `2 + 3 = 5`, `J ^ 2 ≠ ⊥`, and `J ^ 3 = ⊥`. -/
theorem artinian_structure_zmod72_and_poly_examples (K : Type u) [Field K] :
    (Nonempty (ZMod 72 ≃+* ZMod 8 × ZMod 9) ∧
      IsArtinianRing (ZMod 72) ∧ ¬ IsLocalRing (ZMod 72) ∧
      IsArtinianRing (ZMod 8) ∧ IsLocalRing (ZMod 8) ∧
      IsArtinianRing (ZMod 9) ∧ IsLocalRing (ZMod 9) ∧
      Module.length (ZMod 8) (ZMod 8) = 3 ∧
      Module.length (ZMod 9) (ZMod 9) = 2 ∧
      Module.length (ZMod 72) (ZMod 72) = 5 ∧
      Ring.jacobson (ZMod 72) = Ideal.span {(6 : ZMod 72)} ∧
      Ring.jacobson (ZMod 72) ^ 2 ≠ ⊥ ∧
      Ring.jacobson (ZMod 72) ^ 3 = ⊥) ∧
      (let p₀ : Polynomial K := Polynomial.X ^ 2
       let p₁ : Polynomial K := (Polynomial.X - 1) ^ 3
       let Q := Polynomial K ⧸ Ideal.span ({p₀ * p₁} : Set (Polynomial K))
       let Q₀ := Polynomial K ⧸ Ideal.span ({p₀} : Set (Polynomial K))
       let Q₁ := Polynomial K ⧸ Ideal.span ({p₁} : Set (Polynomial K))
       Nonempty (Q ≃ₐ[K] Q₀ × Q₁) ∧
         IsArtinianRing Q ∧ ¬ IsLocalRing Q ∧
         IsArtinianRing Q₀ ∧ IsLocalRing Q₀ ∧
         IsArtinianRing Q₁ ∧ IsLocalRing Q₁ ∧
         Module.length Q₀ Q₀ = 2 ∧
         Module.length Q₁ Q₁ = 3 ∧
         Module.length Q Q = 5 ∧
         Ring.jacobson Q ^ 2 ≠ ⊥ ∧
         Ring.jacobson Q ^ 3 = ⊥) := by
  constructor
  · obtain ⟨hArt8, hLoc8, hLen8, hJac8⟩ := local_principal_nilpotent_structure (2 : ZMod 8) 3
      (by omega) (by decide) (by decide) (fun x => by
        fin_cases x
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨1, rfl⟩)
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨3, rfl⟩)
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨5, rfl⟩)
        · exact Or.inr ⟨3, rfl⟩
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨7, rfl⟩))
    obtain ⟨hArt9, hLoc9, hLen9, hJac9⟩ := local_principal_nilpotent_structure (3 : ZMod 9) 2
      (by omega) (by decide) (by decide) (fun x => by
        fin_cases x
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨1, rfl⟩)
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨5, rfl⟩)
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨7, rfl⟩)
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨2, rfl⟩)
        · exact Or.inr ⟨2, rfl⟩
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨4, rfl⟩)
        · exact Or.inl (isUnit_iff_exists_inv.mpr ⟨8, rfl⟩))
    have : IsArtinianRing (ZMod 8) := hArt8
    have : IsArtinianRing (ZMod 9) := hArt9
    have : IsLocalRing (ZMod 8) := hLoc8
    have : IsLocalRing (ZMod 9) := hLoc9
    let e72 : ZMod 72 ≃+* ZMod 8 × ZMod 9 := ZMod.chineseRemainder (by decide : Nat.Coprime 8 9)
    have hArt72 : IsArtinianRing (ZMod 72) := e72.symm.isArtinianRing
    have hNotLoc72 : ¬ IsLocalRing (ZMod 72) := not_isLocalRing_of_ringEquiv_prod e72
    have hLen72 : Module.length (ZMod 72) (ZMod 72) = 5 := by
      rw [length_of_ringEquiv e72, length_prod_ring, hLen8, hLen9]
      rfl
    have hJ72 : Ring.jacobson (ZMod 72) = Ideal.span ({(6 : ZMod 72)} : Set (ZMod 72)) := by
      ext x
      rw [mem_jacobson_ringEquiv e72, mem_jacobson_prod_iff, hJac8, hJac9,
        Ideal.mem_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        refine ⟨e72.symm (3 * a, 2 * b), ?_⟩
        apply e72.injective
        rw [map_mul, RingEquiv.apply_symm_apply]
        have h6 : e72 (6 : ZMod 72) = (6, 6) := by
          change (e72 ((6 : ℕ) : ZMod 72)) = (6, 6)
          rw [map_natCast]
          rfl
        rw [h6]
        refine Prod.ext ?_ ?_
        · change (e72 x).fst = (6 : ZMod 8) * (3 * a)
          rw [ha]
          have h18 : (6 : ZMod 8) * 3 = 2 := by decide
          rw [← mul_assoc, h18]
        · change (e72 x).snd = (6 : ZMod 9) * (2 * b)
          rw [hb]
          have h12 : (6 : ZMod 9) * 2 = 3 := by decide
          rw [← mul_assoc, h12]
      · rintro ⟨r, rfl⟩
        have h6 : e72 (6 : ZMod 72) = (6, 6) := by
          change (e72 ((6 : ℕ) : ZMod 72)) = (6, 6)
          rw [map_natCast]
          rfl
        rw [map_mul, h6]
        refine ⟨⟨3 * (e72 r).fst, ?_⟩, ⟨2 * (e72 r).snd, ?_⟩⟩
        · change (6 : ZMod 8) * (e72 r).fst = 2 * (3 * (e72 r).fst)
          have h23 : (2 : ZMod 8) * 3 = 6 := by decide
          rw [← mul_assoc, h23]
        · change (6 : ZMod 9) * (e72 r).snd = 3 * (2 * (e72 r).snd)
          have h32 : (3 : ZMod 9) * 2 = 6 := by decide
          rw [← mul_assoc, h32]
    have hJ2ne : Ring.jacobson (ZMod 72) ^ 2 ≠ ⊥ := by
      rw [hJ72, Ideal.span_singleton_pow]
      intro hbot
      have hmem : ((6 : ZMod 72) ^ 2) ∈ (⊥ : Ideal (ZMod 72)) := by
        rw [← hbot]; exact Ideal.subset_span rfl
      have h0 : (6 : ZMod 72) ^ 2 = 0 := (Submodule.mem_bot (ZMod 72)).mp hmem
      exact absurd h0 (by decide)
    have hJ3 : Ring.jacobson (ZMod 72) ^ 3 = ⊥ := by
      rw [hJ72, Ideal.span_singleton_pow, show (6 : ZMod 72) ^ 3 = 0 by decide,
        Ideal.span_singleton_zero]
    exact ⟨⟨e72⟩, hArt72, hNotLoc72, hArt8, hLoc8, hArt9, hLoc9, hLen8, hLen9, hLen72,
      hJ72, hJ2ne, hJ3⟩
  · dsimp only
    let p₀ : Polynomial K := Polynomial.X ^ 2
    let p₁ : Polynomial K := (Polynomial.X - 1) ^ 3
    let I₀ : Ideal (Polynomial K) := Ideal.span ({p₀} : Set (Polynomial K))
    let I₁ : Ideal (Polynomial K) := Ideal.span ({p₁} : Set (Polynomial K))
    let Q := Polynomial K ⧸ Ideal.span ({p₀ * p₁} : Set (Polynomial K))
    let Q₀ := Polynomial K ⧸ I₀
    let Q₁ := Polynomial K ⧸ I₁
    have hbez : (-(Polynomial.X - 1) ^ 3 : Polynomial K) * (1 + 3 * Polynomial.X) +
        Polynomial.X ^ 2 * (6 - 8 * Polynomial.X + 3 * Polynomial.X ^ 2) = 1 := by ring
    have hcop : IsCoprime I₀ I₁ := by
      rw [Ideal.isCoprime_iff_exists]
      refine ⟨Polynomial.X ^ 2 * (6 - 8 * Polynomial.X + 3 * Polynomial.X ^ 2),
        Ideal.mem_span_singleton.mpr ⟨6 - 8 * Polynomial.X + 3 * Polynomial.X ^ 2, rfl⟩,
        (-(Polynomial.X - 1) ^ 3) * (1 + 3 * Polynomial.X),
        Ideal.mem_span_singleton.mpr ⟨-(1 + 3 * Polynomial.X), by ring⟩, ?_⟩
      rw [add_comm]
      exact hbez
    have hmul : Ideal.span ({p₀ * p₁} : Set (Polynomial K)) = I₀ * I₁ :=
      (Ideal.span_singleton_mul_span_singleton p₀ p₁).symm
    let eR : Q ≃+* Q₀ × Q₁ :=
      (Ideal.quotEquivOfEq hmul).trans (Ideal.quotientMulEquivQuotientProd I₀ I₁ hcop)
    let eA : Q ≃ₐ[K] Q₀ × Q₁ :=
      AlgEquiv.ofCommutes eR (by
        intro c
        change eR (Ideal.Quotient.mk _ (Polynomial.C c)) =
          (Ideal.Quotient.mk I₀ (Polynomial.C c), Ideal.Quotient.mk I₁ (Polynomial.C c))
        exact Prod.ext rfl rfl)
    obtain ⟨hArt0, hLoc0, hLen0, hJac0⟩ :
        IsArtinianRing Q₀ ∧ IsLocalRing Q₀ ∧ Module.length Q₀ Q₀ = 2 ∧
          Ring.jacobson Q₀ = Ideal.span ({Ideal.Quotient.mk I₀ Polynomial.X} : Set Q₀) := by
      have h := poly_linear_pow_quotient_structure (0 : K) 2 (by omega)
      have hsub0 : Polynomial.X - Polynomial.C (0 : K) = Polynomial.X := by rw [map_zero, sub_zero]
      dsimp only at h
      rwa [hsub0] at h
    obtain ⟨hArt1, hLoc1, hLen1, hJac1⟩ :
        IsArtinianRing Q₁ ∧ IsLocalRing Q₁ ∧ Module.length Q₁ Q₁ = 3 ∧
          Ring.jacobson Q₁ =
            Ideal.span ({Ideal.Quotient.mk I₁ (Polynomial.X - 1)} : Set Q₁) := by
      have h := poly_linear_pow_quotient_structure (1 : K) 3 (by omega)
      have hsub1 : Polynomial.X - Polynomial.C (1 : K) = Polynomial.X - 1 := by rw [map_one]
      dsimp only at h
      rwa [hsub1] at h
    have : IsArtinianRing Q₀ := hArt0
    have : IsArtinianRing Q₁ := hArt1
    have : IsLocalRing Q₀ := hLoc0
    have : IsLocalRing Q₁ := hLoc1
    have hQart : IsArtinianRing Q := eR.symm.isArtinianRing
    have hQnotLoc : ¬ IsLocalRing Q := not_isLocalRing_of_ringEquiv_prod eR
    have hLenQ : Module.length Q Q = 5 := by
      rw [length_of_ringEquiv eR, length_prod_ring, hLen0, hLen1]
      rfl
    have hmk_eR : ∀ f : Polynomial K,
        eR (Ideal.Quotient.mk _ f) = (Ideal.Quotient.mk I₀ f, Ideal.Quotient.mk I₁ f) := fun _ =>
      Prod.ext rfl rfl
    have hJ2ne : Ring.jacobson Q ^ 2 ≠ ⊥ := by
      let z : Q := Ideal.Quotient.mk _ (Polynomial.X * (Polynomial.X - 1))
      have hzJ : z ∈ Ring.jacobson Q := by
        rw [mem_jacobson_ringEquiv eR, mem_jacobson_prod_iff, hmk_eR, hJac0, hJac1]
        refine ⟨?_, ?_⟩
        · rw [Ideal.mem_span_singleton]
          exact ⟨Ideal.Quotient.mk I₀ (Polynomial.X - 1), by rw [← map_mul]⟩
        · rw [Ideal.mem_span_singleton]
          exact ⟨Ideal.Quotient.mk I₁ Polynomial.X, by rw [← map_mul, mul_comm]⟩
      intro hbot
      have hz2 : z ^ 2 = 0 := (Submodule.mem_bot Q).mp (hbot ▸ Ideal.pow_mem_pow hzJ 2)
      have hsnd : (eR (z ^ 2)).snd = 0 := by rw [hz2, map_zero]; rfl
      rw [map_pow, hmk_eR] at hsnd
      change Ideal.Quotient.mk I₁ ((Polynomial.X * (Polynomial.X - 1)) ^ 2) = 0 at hsnd
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hsnd
      obtain ⟨q, hq⟩ := hsnd
      have hX1 : (Polynomial.X - 1 : Polynomial K) ≠ 0 := (Polynomial.monic_X_sub_C 1).ne_zero
      have hcancel : (Polynomial.X - 1 : Polynomial K) ∣ Polynomial.X ^ 2 := by
        refine ⟨q, mul_left_cancel₀ (pow_ne_zero 2 hX1) ?_⟩
        calc
          (Polynomial.X - 1) ^ 2 * Polynomial.X ^ 2
              = (Polynomial.X * (Polynomial.X - 1)) ^ 2 := by ring
          _ = (Polynomial.X - 1) ^ 3 * q := hq
          _ = (Polynomial.X - 1) ^ 2 * ((Polynomial.X - 1) * q) := by ring
      have heval1 : (Polynomial.X ^ 2 : Polynomial K).eval 1 = 0 :=
        Polynomial.dvd_iff_isRoot.mp (by simpa only [map_one] using hcancel)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow] at heval1
      exact one_ne_zero heval1
    have hJ3 : Ring.jacobson Q ^ 3 = ⊥ := by
      have hle : Ring.jacobson Q ^ 3 ≤ ⊥ := by
        have hstep : ∀ x₁ x₂ x₃ : Q,
            x₁ ∈ Ring.jacobson Q → x₂ ∈ Ring.jacobson Q → x₃ ∈ Ring.jacobson Q →
            x₁ * x₂ * x₃ = 0 := by
          intro x₁ x₂ x₃ h1 h2 h3
          apply eR.injective
          rw [map_zero, map_mul, map_mul]
          have hf1 := (mem_jacobson_prod_iff (eR x₁)).mp ((mem_jacobson_ringEquiv eR x₁).mp h1)
          have hf2 := (mem_jacobson_prod_iff (eR x₂)).mp ((mem_jacobson_ringEquiv eR x₂).mp h2)
          have hf3 := (mem_jacobson_prod_iff (eR x₃)).mp ((mem_jacobson_ringEquiv eR x₃).mp h3)
          rw [hJac0, hJac1] at hf1 hf2 hf3
          obtain ⟨a₁, ha₁⟩ := Ideal.mem_span_singleton.mp hf1.left
          obtain ⟨a₂, ha₂⟩ := Ideal.mem_span_singleton.mp hf2.left
          obtain ⟨b₁, hb₁⟩ := Ideal.mem_span_singleton.mp hf1.right
          obtain ⟨b₂, hb₂⟩ := Ideal.mem_span_singleton.mp hf2.right
          obtain ⟨b₃, hb₃⟩ := Ideal.mem_span_singleton.mp hf3.right
          have hX0 : (Ideal.Quotient.mk I₀ (Polynomial.X : Polynomial K)) ^ 2 = 0 := by
            rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span rfl
          have hX10 : (Ideal.Quotient.mk I₁ (Polynomial.X - 1 : Polynomial K)) ^ 3 = 0 := by
            rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span rfl
          refine Prod.ext ?_ ?_
          · change (eR x₁).fst * (eR x₂).fst * (eR x₃).fst = 0
            rw [ha₁, ha₂]
            calc
              (Ideal.Quotient.mk I₀ Polynomial.X * a₁) *
                  (Ideal.Quotient.mk I₀ Polynomial.X * a₂) * (eR x₃).fst
                  = (Ideal.Quotient.mk I₀ Polynomial.X) ^ 2 * (a₁ * a₂ * (eR x₃).fst) := by ring
              _ = 0 := by rw [hX0, zero_mul]
          · change (eR x₁).snd * (eR x₂).snd * (eR x₃).snd = 0
            rw [hb₁, hb₂, hb₃]
            calc
              (Ideal.Quotient.mk I₁ (Polynomial.X - 1) * b₁) *
                  (Ideal.Quotient.mk I₁ (Polynomial.X - 1) * b₂) *
                  (Ideal.Quotient.mk I₁ (Polynomial.X - 1) * b₃)
                  = (Ideal.Quotient.mk I₁ (Polynomial.X - 1)) ^ 3 * (b₁ * b₂ * b₃) := by ring
              _ = 0 := by rw [hX10, zero_mul]
        rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Ideal.mul_le]
        intro y hy x₃ hx₃
        rw [sq] at hy
        have h2 : Ring.jacobson Q * Ring.jacobson Q ≤
            Ideal.span
              {z : Q | ∃ x₁ ∈ Ring.jacobson Q, ∃ x₂ ∈ Ring.jacobson Q, z = x₁ * x₂} := by
          rw [Ideal.mul_le]
          intro a ha b hb
          exact Ideal.subset_span ⟨a, ha, b, hb, rfl⟩
        have hy' := h2 hy
        have hlin : Ideal.span
            {z : Q | ∃ x₁ ∈ Ring.jacobson Q, ∃ x₂ ∈ Ring.jacobson Q, z = x₁ * x₂} ≤
            ({ carrier := {z : Q | z * x₃ = 0}
               add_mem' := fun {a b} ha hb => by
                 change a * x₃ = 0 at ha
                 change b * x₃ = 0 at hb
                 change (a + b) * x₃ = 0
                 rw [add_mul, ha, hb, add_zero]
               zero_mem' := by change (0 : Q) * x₃ = 0; rw [zero_mul]
               smul_mem' := fun r {a} ha => by
                 change a * x₃ = 0 at ha
                 change (r * a) * x₃ = 0
                 rw [mul_assoc, ha, mul_zero] } : Ideal Q) := by
          rw [Ideal.span_le]
          rintro _ ⟨x₁, h1, x₂, h2, rfl⟩
          exact hstep x₁ x₂ x₃ h1 h2 hx₃
        exact (Submodule.mem_bot Q).mpr (hlin hy')
      exact le_antisymm hle bot_le
    exact ⟨⟨eA⟩, hQart, hQnotLoc, hArt0, hLoc0, hArt1, hLoc1, hLen0, hLen1, hLenQ, hJ2ne, hJ3⟩

end Cslib.RingTheory.VasconcelosKrullAndArtinian
