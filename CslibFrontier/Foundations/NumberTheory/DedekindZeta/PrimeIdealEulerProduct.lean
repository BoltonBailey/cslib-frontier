/-
Copyright (c) 2026 The FLT Project, Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.PrimeIdealFactorization
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# General Euler Product for Multiplicative Ideal Functions

Establishes the analytic Euler product over height-one prime ideals `P : HeightOneSpectrum R` for
any norm-summable completely multiplicative function `g : Ideal R →*₀ F` on ideals of a Dedekind
domain `R` with countably many height-one prime ideals (such as the ring of integers of a number
field) and values in a complete normed field `F`.

Adapted from:
* `LeanPool/lean-pool` (`https://github.com/LeanPool/lean-pool`, commit
  `68aa6ee63d20ad76bcc15f595adfc72949991f06`, Apache 2.0,
  `LeanPool.Odlyzko.DedekindZeta.PrimeIdealEulerProduct`), and
* `AxiomMath/DedekindZetaZeroFree` (`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0,
  `DedekindZetaZeroFree.Arithmetic.Ideals.MultiplicativeWeightEncoding` and
  `DedekindZetaZeroFree.LFunctions.Dedekind.MultiplicativeIdealEulerProduct`).

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.idealEulerProduct_hasProd`: for a Dedekind domain `R`
  with countable height-one spectrum and a complete normed field `F`, any norm-summable
  `g : Ideal R →*₀ F` satisfies
  `HasProd (fun P : IsDedekindDomain.HeightOneSpectrum R ↦ (1 - g P.asIdeal)⁻¹) (∑' I, g I)`.
-/

public section

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

open Ideal IsDedekindDomain UniqueFactorizationMonoid

instance instCountableIdeal (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] : Countable (Ideal R) := by
  let (n : ℕ) : Fintype {I : Ideal R // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  exact Countable.of_equiv ((n : ℕ) × {I : Ideal R // absNorm I = n})
    (Equiv.sigmaFiberEquiv (absNorm : Ideal R → ℕ))

instance instCountableHeightOneSpectrum (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] : Countable (HeightOneSpectrum R) :=
  HeightOneSpectrum.asIdeal_injective.countable

section Encoding

private noncomputable def primeValueHom {M : Type*} [CommMonoidWithZero M] (a : ℕ → M) :
    ℕ →*₀ M where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p e ↦ a p ^ e
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [hm, hn, mul_ne_zero hm hn, ↓reduceIte]
    rw [Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (f := m.factorization) (g := n.factorization)
      (h := fun p e ↦ a p ^ e) (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

private lemma primeValueHom_apply_of_prime {M : Type*} [CommMonoidWithZero M] (a : ℕ → M)
    {p : ℕ} (hp : p.Prime) : primeValueHom a p = a p := by
  rw [primeValueHom]
  simp [hp.ne_zero, hp.factorization]

private lemma primeValueHom_multiset_prod_of_prime {M : Type*} [CommMonoidWithZero M]
    (a : ℕ → M) {m : Multiset ℕ} (hm : ∀ p ∈ m, p.Prime) :
    primeValueHom a m.prod = (m.map a).prod := by
  rw [map_multiset_prod,
    Multiset.map_congr rfl fun p hp ↦ primeValueHom_apply_of_prime a (hm p hp)]

private noncomputable def primeIdealCode (R : Type*) [CommRing R]
    [Countable (HeightOneSpectrum R)] (P : HeightOneSpectrum R) : ℕ :=
  letI := Encodable.ofCountable (HeightOneSpectrum R)
  Nat.nth Nat.Prime (Encodable.encode P)

private lemma prime_primeIdealCode (R : Type*) [CommRing R]
    [Countable (HeightOneSpectrum R)] (P : HeightOneSpectrum R) :
    Nat.Prime (primeIdealCode R P) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

private lemma primeIdealCode_injective (R : Type*) [CommRing R]
    [Countable (HeightOneSpectrum R)] : Function.Injective (primeIdealCode R) := by
  let := Encodable.ofCountable (HeightOneSpectrum R)
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp
    Encodable.encode_injective

private noncomputable def primeIdealCodeEmbedding (R : Type*) [CommRing R]
    [Countable (HeightOneSpectrum R)] : HeightOneSpectrum R ↪ Nat.Primes where
  toFun P := ⟨primeIdealCode R P, prime_primeIdealCode R P⟩
  inj' _ _ h := primeIdealCode_injective R (Subtype.ext_iff.mp h)

private noncomputable def idealPrimeCode (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Countable (HeightOneSpectrum R)] (I : {I : Ideal R // I ≠ ⊥}) : ℕ :=
  ((idealPrimeFactors I).map (primeIdealCode R)).prod

private lemma prime_mem_idealPrimeCode_factors (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Countable (HeightOneSpectrum R)] (I : {I : Ideal R // I ≠ ⊥}) :
    ∀ p ∈ (idealPrimeFactors I).map (primeIdealCode R), p.Prime := by
  intro p hp
  obtain ⟨P, -, rfl⟩ := Multiset.mem_map.mp hp
  exact prime_primeIdealCode R P

private lemma idealPrimeCode_injective (R : Type*) [CommRing R] [IsDedekindDomain R]
    [Countable (HeightOneSpectrum R)] : Function.Injective (idealPrimeCode R) := by
  intro I J h
  apply (nonzeroIdealEquivPrimeFactors R).injective
  rw [nonzeroIdealEquivPrimeFactors_apply, nonzeroIdealEquivPrimeFactors_apply]
  apply Multiset.map_injective (primeIdealCode_injective R)
  rw [← normalizedFactors_prod_of_prime (fun p hp ↦
      Nat.prime_iff.mp (prime_mem_idealPrimeCode_factors R I p hp)),
    ← normalizedFactors_prod_of_prime (fun p hp ↦
      Nat.prime_iff.mp (prime_mem_idealPrimeCode_factors R J p hp))]
  exact congrArg normalizedFactors h

private noncomputable def primeIdealAtCode (R : Type*) [CommRing R]
    [Countable (HeightOneSpectrum R)] : ℕ → Option (HeightOneSpectrum R) :=
  Function.extend (primeIdealCode R) some (fun _ ↦ none)

private lemma primeIdealAtCode_eq_some_iff (R : Type*) [CommRing R]
    [Countable (HeightOneSpectrum R)] {p : ℕ} {P : HeightOneSpectrum R} :
    primeIdealAtCode R p = some P ↔ primeIdealCode R P = p := by
  classical
  constructor
  · intro h
    by_cases hp : ∃ Q, primeIdealCode R Q = p
    · obtain ⟨Q, rfl⟩ := hp
      rw [primeIdealAtCode, (primeIdealCode_injective R).extend_apply] at h
      exact Option.some.inj h ▸ rfl
    · rw [primeIdealAtCode, Function.extend_apply' some (fun _ ↦ none) p hp] at h
      cases h
  · rintro rfl
    rw [primeIdealAtCode, (primeIdealCode_injective R).extend_apply]

private lemma exists_idealPrimeCode_eq_of_primeFactors {R : Type*} [CommRing R]
    [IsDedekindDomain R] [Countable (HeightOneSpectrum R)] {n : ℕ} (hn : n ≠ 0)
    (hcodes : ∀ p ∈ (n.primeFactorsList : Multiset ℕ), ∃ P : HeightOneSpectrum R,
      primeIdealCode R P = p) :
    ∃ I : {I : Ideal R // I ≠ ⊥}, idealPrimeCode R I = n := by
  classical
  have hl : ∀ l : Multiset ℕ, (∀ p ∈ l, ∃ P : HeightOneSpectrum R, primeIdealCode R P = p) →
      ∃ m : Multiset (HeightOneSpectrum R), m.map (primeIdealCode R) = l := by
    intro l
    induction l using Multiset.induction_on with
    | empty => intro _; exact ⟨0, rfl⟩
    | cons a l ih =>
      intro h
      obtain ⟨P, hP⟩ := h a (Multiset.mem_cons_self a l)
      obtain ⟨m, hm⟩ := ih fun p hp ↦ h p (Multiset.mem_cons_of_mem hp)
      exact ⟨P ::ₘ m, by simp [hP, hm]⟩
  obtain ⟨m, hm⟩ := hl (n.primeFactorsList : Multiset ℕ) hcodes
  refine ⟨idealOfPrimeFactors m, ?_⟩
  rw [idealPrimeCode, idealPrimeFactors_idealOfPrimeFactors, hm,
    Multiset.prod_coe, Nat.prod_primeFactorsList hn]

private lemma multiplicativeIdealEncoding {R F : Type*} [CommRing R] [IsDedekindDomain R]
    [Countable (HeightOneSpectrum R)] [CommMonoidWithZero F] (g : Ideal R →*₀ F) :
    ∃ f : ℕ →*₀ F,
      (∀ n : ℕ, f n = Function.extend (idealPrimeCode R)
        (fun I : {I : Ideal R // I ≠ ⊥} ↦ g (I : Ideal R)) 0 n) ∧
      (∀ p : Nat.Primes, f p = (primeIdealAtCode R p).elim 0 (fun P ↦ g P.asIdeal)) := by
  classical
  let a : ℕ → F := fun n ↦ (primeIdealAtCode R n).elim 0 (fun P ↦ g P.asIdeal)
  have h_in_range : ∀ I : {I : Ideal R // I ≠ ⊥},
      primeValueHom a (idealPrimeCode R I) = g (I : Ideal R) := by
    intro I
    have hcoe : ((idealPrimeFactors I).map HeightOneSpectrum.asIdeal).prod = (I : Ideal R) := by
      rw [← idealOfPrimeFactors_coe]
      exact congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors I)
    have hmap : ((idealPrimeFactors I).map (primeIdealCode R)).map a =
        (idealPrimeFactors I).map (fun P ↦ g P.asIdeal) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun P _ ↦ ?_
      simp [a, (primeIdealAtCode_eq_some_iff R).2 rfl]
    rw [idealPrimeCode,
      primeValueHom_multiset_prod_of_prime a (prime_mem_idealPrimeCode_factors R I),
      hmap, ← hcoe, map_multiset_prod g, Multiset.map_map]
    rfl
  refine ⟨primeValueHom a, fun n ↦ ?_, fun p ↦ primeValueHom_apply_of_prime a p.prop⟩
  by_cases hmem : n ∈ Set.range (idealPrimeCode R)
  · obtain ⟨I, rfl⟩ := hmem
    rw [(idealPrimeCode_injective R).extend_apply _ (0 : ℕ → F) I]
    exact h_in_range I
  · rw [Function.extend_apply' (f := idealPrimeCode R) _ (0 : ℕ → F) n hmem]
    simp only [Pi.zero_apply]
    by_contra hne
    have hn0 : n ≠ 0 := by rintro rfl; exact hne (map_zero _)
    obtain ⟨I, hI⟩ := exists_idealPrimeCode_eq_of_primeFactors (R := R) hn0 fun p hp ↦ by
      have hpsupp : p ∈ n.factorization.support := by
        simpa [Multiset.mem_coe, Nat.mem_primeFactorsList', Nat.mem_primeFactors] using hp
      have hprod : n.factorization.prod (fun q e ↦ a q ^ e) ≠ 0 := by
        simpa [primeValueHom, hn0] using hne
      cases h : primeIdealAtCode R p with
      | none =>
        exfalso
        apply hprod
        refine Finset.prod_eq_zero hpsupp ?_
        simp [a, h, zero_pow (Finsupp.mem_support_iff.mp hpsupp)]
      | some P => exact ⟨P, (primeIdealAtCode_eq_some_iff R).1 h⟩
    exact hmem ⟨I, hI⟩

end Encoding

/-- **General Ideal Euler Product**: for any Dedekind domain `R` with countably many height-one
prime ideals and any norm-summable completely multiplicative function `g : Ideal R →*₀ F` into a
complete normed field `F`, the product over height-one prime ideals `(1 - g P.asIdeal)⁻¹`
converges to `∑' I : Ideal R, g I`. -/
theorem idealEulerProduct_hasProd {R F : Type*} [CommRing R] [IsDedekindDomain R]
    [Countable (HeightOneSpectrum R)] [NormedField F] [CompleteSpace F]
    (g : Ideal R →*₀ F) (hg : Summable (fun I : Ideal R ↦ ‖g I‖)) :
    HasProd (fun P : HeightOneSpectrum R ↦ (1 - g P.asIdeal)⁻¹) (∑' I : Ideal R, g I) := by
  obtain ⟨f, hf₁, hf₂⟩ := multiplicativeIdealEncoding g
  have hnorm_ext : (fun n ↦ ‖f n‖) = Function.extend (idealPrimeCode R)
      (fun I : {I : Ideal R // I ≠ ⊥} ↦ ‖g (I : Ideal R)‖) 0 := by
    funext n
    rw [hf₁ n]
    by_cases hn : n ∈ Set.range (idealPrimeCode R)
    · obtain ⟨I, rfl⟩ := hn
      rw [(idealPrimeCode_injective R).extend_apply _ (0 : ℕ → F) I,
        (idealPrimeCode_injective R).extend_apply _ (0 : ℕ → ℝ) I]
    · simp only [Function.extend_apply' (f := idealPrimeCode R) _ (0 : ℕ → F) n hn,
        Function.extend_apply' (f := idealPrimeCode R) _ (0 : ℕ → ℝ) n hn, Pi.zero_apply, norm_zero]
  have hsumm_f : Summable (fun n ↦ ‖f n‖) := by
    rw [hnorm_ext]
    exact (summable_extend_zero (idealPrimeCode_injective R)).2
      (hg.comp_injective Subtype.val_injective)
  have hhasSum_nz : HasSum (fun I : {I : Ideal R // I ≠ ⊥} ↦ g (I : Ideal R))
      (∑' I : Ideal R, g I) :=
    (Subtype.val_injective.hasSum_iff fun I hI ↦ by
      have h0 : I = ⊥ := by_contra fun hne ↦ hI ⟨⟨I, hne⟩, rfl⟩
      rw [h0, Ideal.zero_eq_bot.symm, map_zero]).2 hg.of_norm.hasSum
  have hhasSum_f : HasSum f (∑' I : Ideal R, g I) := by
    rw [show (f : ℕ → F) = Function.extend (idealPrimeCode R)
        (fun I : {I : Ideal R // I ≠ ⊥} ↦ g (I : Ideal R)) 0 from funext hf₁]
    exact (hasSum_extend_zero (idealPrimeCode_injective R)).2 hhasSum_nz
  have hEuler : HasProd (fun p : Nat.Primes ↦ (1 - f p)⁻¹) (∑' I : Ideal R, g I) :=
    hhasSum_f.tsum_eq ▸ EulerProduct.eulerProduct_completely_multiplicative_hasProd hsumm_f
  have hout : ∀ p : Nat.Primes, p ∉ Set.range (primeIdealCodeEmbedding R) → (1 - f p)⁻¹ = 1 := by
    intro p hp
    have hnone : primeIdealAtCode R p = none := by
      cases h : primeIdealAtCode R p with
      | none => rfl
      | some P => exact absurd ⟨P, Subtype.ext ((primeIdealAtCode_eq_some_iff R).1 h)⟩ hp
    simp [hf₂ p, hnone]
  refine (((primeIdealCodeEmbedding R).injective.hasProd_iff hout).2 hEuler).congr_fun fun P ↦ ?_
  have hval : (primeIdealCodeEmbedding R P : ℕ) = primeIdealCode R P := rfl
  simp [hf₂, hval, (primeIdealAtCode_eq_some_iff R).2 rfl]

private example :
    HasProd (fun P : HeightOneSpectrum ℤ ↦ (1 - ((Ideal.absNorm P.asIdeal : ℝ) ^ 2)⁻¹)⁻¹)
      (∑' I : Ideal ℤ, ((Ideal.absNorm I : ℝ) ^ 2)⁻¹) := by
  let g : Ideal ℤ →*₀ ℝ :=
    { toFun := fun I ↦ ((Ideal.absNorm I : ℝ) ^ 2)⁻¹
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun I J ↦ by simp [map_mul, mul_pow]; ring }
  have hsum : Summable (fun I : Ideal ℤ ↦ ‖g I‖) := by
    have hnat : Summable (fun n : ℕ ↦ ‖((n : ℝ) ^ 2)⁻¹‖) := by
      have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by simp
      refine h.congr fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    let e : {I : Ideal ℤ // I ≠ ⊥} ≃ {n : ℕ // n ≠ 0} :=
      { toFun := fun I ↦ ⟨Ideal.absNorm I.val, fun h ↦ I.property (Ideal.absNorm_eq_zero_iff.mp h)⟩
        invFun := fun n ↦ ⟨Ideal.span {(n.val : ℤ)}, fun h ↦
          n.property (by simpa [Ideal.span_singleton_eq_bot] using h)⟩
        left_inv := fun I ↦ Subtype.ext <| by
          obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I.val
          dsimp only
          have hI : I.val = Ideal.span {a} := ha
          rw [hI, Ideal.absNorm_span_singleton, Algebra.norm_self, MonoidHom.id_apply]
          exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs a).symm
        right_inv := fun n ↦ Subtype.ext <| by
          simp [Ideal.absNorm_span_singleton, Algebra.norm_self] }
    have hnz : Summable (fun I : {I : Ideal ℤ // I ≠ ⊥} ↦ ‖g I.val‖) :=
      ((hnat.comp_injective (Subtype.val_injective :
        Function.Injective (fun n : {n : ℕ // n ≠ 0} ↦ (n : ℕ)))).comp_injective
        e.injective).congr fun _ ↦ rfl
    exact ((Subtype.val_injective.hasSum_iff fun I hI ↦ by
      have hbot : I = ⊥ := by_contra fun hne ↦ hI ⟨⟨I, hne⟩, rfl⟩
      simp [g, hbot]).mp hnz.hasSum).summable
  exact idealEulerProduct_hasProd g hsum

end Cslib.ForMathlib.NumberTheory.DedekindZeta
