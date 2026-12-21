/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.NumberField.Units.Regulator
import CslibFrontier.Foundations.AlgebraicGeometry.WeilHeightAndMahlerMeasure
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Foundations.NumberTheory.RegulatorLowerBound.ArakelovDiscriminant
import CslibFrontier.Foundations.NumberTheory.RegulatorLowerBound.DobrowolskiVoutier
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Relrank
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic

/-!
# Regulator Lower Bounds in Terms of the Discriminant

This file formalizes the lower bounds of Akhtari–Vaaler (2022) and Silverman (1984) on the
regulator `NumberField.Units.regulator K` of a number field `K` in terms of its degree
`d = [K : ℚ]`, unit rank `r = Units.rank K`, maximum strict-subfield unit rank `ρ(K)`, and
absolute discriminant `|discr K|`:

* `maxSubfieldUnitRank`: Akhtari–Vaaler eq. `(1.2)`,
  `ρ(K) = max { Units.rank k' : k' ⊆ K, k' ≠ ⊤ }`.
* `rank_lt_of_not_isCMField`: `Units.rank k' < Units.rank K` for every strict subfield `k' ⊊ K`
  when `K` is not a CM-field.
* `quadratic_totallyReal_regulator_ge`: for a totally real quadratic field,
  `(1 / 2) * log (|discr K| / 4) ≤ Reg(K)`.
* `akhtariVaaler_regulator_lower_bound`: Akhtari–Vaaler Theorem 1.1 (eq. `(1.6)`), for `d ≥ 3`
  non-CM fields with `d^(-d) * |discr K| > 1`:
  `((2r)! / (r!)^3) * (log log d / (2 log d))^(3 ρ) *`
  `(log (d^(-d) * |discr K|) / (4 d))^(r - ρ) ≤ Reg(K)`.
* `silverman_regulator_lower_bound`: Silverman's inequality (Akhtari–Vaaler eqs. `(1.3)–(1.4)`),
  for every number field of degree `d ≥ 2` with `γ_d * |discr K| > 1` where `γ_d = d^(-d^log₂(8d))`:
  `2^(-4 d^2) * (log (γ_d * |discr K|))^(r - ρ(K)) < Reg(K)`.

## References

* [AkhtariVaaler2022] Shabnam Akhtari and Jeffrey D. Vaaler, _Lower Bounds for Regulators of
  Number Fields in Terms of Their Discriminants_, 2022, `arXiv:2112.15268v2`.
* [Silverman1984] Joseph H. Silverman, _An inequality relating the regulator and the discriminant
  of a number field_, J. Number Theory 19 (1984), 437–442.
* [Voutier1996] Paul M. Voutier, _An effective lower bound for the height of algebraic numbers_,
  Acta Arith. 74 (1996), 81–95.
-/

namespace Cslib.ForMathlib.NumberTheory.RegulatorLowerBound

open NumberField
open scoped NumberField

section SubfieldRanks

/-- Akhtari–Vaaler eq. `(1.2)`: the maximum unit rank `ρ(K)` of a strict subfield `k' ⊊ K`.
For `K ≃ ℚ` the set of strict subfields is empty, so `sSup ∅ = 0`. -/
@[expose] public noncomputable def maxSubfieldUnitRank
    (K : Type*) [Field K] [NumberField K] : ℕ :=
  sSup {r : ℕ | ∃ k' : Subfield K, k' ≠ ⊤ ∧ r = Units.rank k'}

private lemma rank_add_one_le_finrank (K : Type*) [Field K] [NumberField K] :
    Units.rank K + 1 ≤ Module.finrank ℚ K := by
  have hcard : Fintype.card (InfinitePlace K) ≤ Module.finrank ℚ K := by
    calc
      Fintype.card (InfinitePlace K) = ∑ _ : InfinitePlace K, 1 := by simp
      _ ≤ ∑ v : InfinitePlace K, v.mult := Finset.sum_le_sum fun v _ => v.mult_pos
      _ = Module.finrank ℚ K := InfinitePlace.sum_mult_eq
  rw [Units.rank]
  have hpos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
  omega

/-- Every subfield `k' ⊆ K` has unit rank at most `Units.rank K`. -/
public theorem rank_le_of_subfield (K : Type*) [Field K] [NumberField K] (k' : Subfield K) :
    Units.rank k' ≤ Units.rank K := by
  have hcard : Fintype.card (InfinitePlace k') ≤ Fintype.card (InfinitePlace K) :=
    Fintype.card_le_of_surjective _ InfinitePlace.comap_surjective
  rw [Units.rank, Units.rank]
  omega

/-- `maxSubfieldUnitRank K` never exceeds `Units.rank K`. -/
public theorem maxSubfieldUnitRank_le_rank (K : Type*) [Field K] [NumberField K] :
    maxSubfieldUnitRank K ≤ Units.rank K := by
  rw [maxSubfieldUnitRank]
  refine csSup_le' ?_
  rintro r ⟨k', _, rfl⟩
  exact rank_le_of_subfield K k'

private lemma two_le_finrank_of_ne_top {K : Type*} [Field K] [NumberField K]
    {k' : Subfield K} (hk' : k' ≠ ⊤) : 2 ≤ Module.finrank k' K := by
  by_contra! hlt
  have hpos : 0 < Module.finrank k' K := Module.finrank_pos
  have h1 : k'.relfinrank ⊤ = 1 := by
    rw [Subfield.relfinrank_top_right]
    omega
  exact hk' (eq_top_iff.mpr (Subfield.relfinrank_eq_one_iff.mp h1))

private lemma maximalRealSubfield_ne_top_of_isTotallyComplex (K : Type*) [Field K]
    [NumberField K] [IsTotallyComplex K] : maximalRealSubfield K ≠ ⊤ := by
  intro htop
  have htr : IsTotallyReal K := maximalRealSubfield_eq_top_iff_isTotallyReal.mp htop
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact InfinitePlace.not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex w) (htr.isReal w)

private lemma isCMField_of_finrank_le_rank_le {K : Type*} [Field K] [NumberField K]
    {k' : Subfield K} (hk' : k' ≠ ⊤) (hrank : Units.rank K ≤ Units.rank k') :
    IsCMField K := by
  have hcard : Fintype.card (InfinitePlace K) ≤ Fintype.card (InfinitePlace k') := by
    rw [Units.rank, Units.rank] at hrank
    have hk_pos : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    have hk'_pos : 0 < Fintype.card (InfinitePlace k') := Fintype.card_pos
    omega
  have hsurj : Function.Surjective (fun w : InfinitePlace K => w.comap (algebraMap k' K)) :=
    InfinitePlace.comap_surjective
  have hinj : Function.Injective (fun w : InfinitePlace K => w.comap (algebraMap k' K)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, le_antisymm hcard
      (Fintype.card_le_of_surjective _ hsurj)⟩ |>.1
  have hplaces : ∀ v : InfinitePlace k',
      (InfinitePlace.ramifiedPlacesOver K v).ncard = 1 ∧
      (InfinitePlace.unramifiedPlacesOver K v).ncard = 0 ∧
      Module.finrank k' K = 2 := by
    intro v
    obtain ⟨w₀, hw₀⟩ := hsurj v
    have hset : InfinitePlace.placesOver K v = {w₀} := by
      ext w
      simp only [InfinitePlace.placesOver, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hw => hinj ((@InfinitePlace.LiesOver.comap_eq k' K _ _ _ w v hw).trans
        hw₀.symm), fun hw => hw ▸ { under_eq := congrArg Subtype.val hw₀ }⟩
    have hsum1 : (InfinitePlace.ramifiedPlacesOver K v).ncard +
        (InfinitePlace.unramifiedPlacesOver K v).ncard = 1 := by
      rw [← Set.ncard_union_eq (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver K v),
        InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver, hset, Set.ncard_singleton]
    have hsum2 := InfinitePlace.unramifiedPlacesOver_ncard_add_eq_finrank K v
    have hdeg := two_le_finrank_of_ne_top hk'
    omega
  have hreal_k' : IsTotallyReal k' := ⟨fun v => by
    have hram : (InfinitePlace.ramifiedPlacesOver K v).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by rw [(hplaces v).1]; omega)
    obtain ⟨w, hw⟩ := hram
    have hcom : w.comap (algebraMap k' K) = v :=
      @InfinitePlace.LiesOver.comap_eq k' K _ _ _ w v hw.1
    exact hcom ▸ (InfinitePlace.not_isUnramified_iff.mp hw.2).2⟩
  have hcomp_K : IsTotallyComplex K := ⟨fun w => by
    let v := w.comap (algebraMap k' K)
    have hunram : InfinitePlace.unramifiedPlacesOver K v = ∅ := by
      by_contra hne
      have hne0 := Set.ncard_ne_zero_of_mem (Set.ne_empty_iff_nonempty.mp hne).choose_spec
        (Set.toFinite _)
      exact hne0 (hplaces v).2.1
    have hmem : w ∈ InfinitePlace.placesOver K v := ⟨rfl⟩
    rw [← InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver, hunram, Set.union_empty]
      at hmem
    exact (InfinitePlace.not_isUnramified_iff.mp hmem.2).1⟩
  have hle : k' ≤ maximalRealSubfield K := IsTotallyReal.le_maximalRealSubfield k'
  let : Algebra k' (maximalRealSubfield K) := RingHom.toAlgebra (Subfield.inclusion hle)
  have htower : IsScalarTower k' (maximalRealSubfield K) K := IsScalarTower.of_algebraMap_eq' rfl
  have hmul := Module.finrank_mul_finrank k' (maximalRealSubfield K) K
  have htop_ne : maximalRealSubfield K ≠ ⊤ := maximalRealSubfield_ne_top_of_isTotallyComplex K
  have h2_max : 2 ≤ Module.finrank (maximalRealSubfield K) K := two_le_finrank_of_ne_top htop_ne
  obtain ⟨w0⟩ := (inferInstance : Nonempty (InfinitePlace k'))
  have hk'K : Module.finrank k' K = 2 := (hplaces w0).2.2
  have h1_pos : 0 < Module.finrank k' (maximalRealSubfield K) := Module.finrank_pos
  have hquad : Algebra.IsQuadraticExtension (maximalRealSubfield K) K := ⟨by nlinarith⟩
  exact ⟨⟩

/-- If `K` is not a CM-field, every strict subfield `k' ⊊ K` has strictly smaller unit rank. -/
public theorem rank_lt_of_not_isCMField (K : Type*) [Field K] [NumberField K]
    (hncm : ¬ IsCMField K) (k' : Subfield K) (hk' : k' ≠ ⊤) :
    Units.rank k' < Units.rank K := by
  by_contra! hle
  exact hncm (isCMField_of_finrank_le_rank_le hk' hle)

/-- For a non-CM number field of degree `≥ 2`, `maxSubfieldUnitRank K < Units.rank K`. -/
public theorem maxSubfieldUnitRank_lt_rank (K : Type*) [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K) (hncm : ¬ IsCMField K) :
    maxSubfieldUnitRank K < Units.rank K := by
  let S : Set ℕ := {r : ℕ | ∃ k' : Subfield K, k' ≠ ⊤ ∧ r = Units.rank k'}
  let k0 : Subfield K := (⊥ : IntermediateField ℚ K).toSubfield
  have hbot : k0 ≠ ⊤ := fun h => by
    have htop : (⊥ : IntermediateField ℚ K) = ⊤ := IntermediateField.toSubfield_injective h
    have h1 : Module.finrank ℚ K = 1 := IntermediateField.bot_eq_top_iff_finrank_eq_one.mp htop
    omega
  have hS_ne : S.Nonempty := ⟨Units.rank k0, k0, hbot, rfl⟩
  have hS_bdd : BddAbove S :=
    ⟨Units.rank K, by rintro r ⟨k', _, rfl⟩; exact rank_le_of_subfield K k'⟩
  obtain ⟨k', hk', heq⟩ := Nat.sSup_mem hS_ne hS_bdd
  change maxSubfieldUnitRank K = Units.rank k' at heq
  rw [heq]
  exact rank_lt_of_not_isCMField K hncm k' hk'

/-- For any CM-field, `maxSubfieldUnitRank K = Units.rank K`. -/
public theorem maxSubfieldUnitRank_eq_of_isCMField (K : Type*) [Field K] [NumberField K]
    [IsCMField K] : maxSubfieldUnitRank K = Units.rank K := by
  refine le_antisymm (maxSubfieldUnitRank_le_rank K) ?_
  have hne : maximalRealSubfield K ≠ ⊤ := maximalRealSubfield_ne_top_of_isTotallyComplex K
  have hbdd : BddAbove {r : ℕ | ∃ k' : Subfield K, k' ≠ ⊤ ∧ r = Units.rank k'} :=
    ⟨Units.rank K, by rintro r ⟨k', _, rfl⟩; exact rank_le_of_subfield K k'⟩
  calc
    Units.rank K = Units.rank (maximalRealSubfield K) :=
      (IsCMField.units_rank_eq_units_rank K).symm
    _ ≤ maxSubfieldUnitRank K := le_csSup hbdd ⟨maximalRealSubfield K, hne, rfl⟩

end SubfieldRanks

section QuadraticAndTowerHelpers

private lemma two_le_natDegree_minpoly_of_unit {K : Type*} [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) (hnt : ∀ n : ℕ, 0 < n → (u : K) ^ n ≠ 1) :
    2 ≤ (minpoly ℚ (u : K)).natDegree ∧
      (minpoly ℚ (u : K)).natDegree ≤ Module.finrank ℚ K := by
  have hint_u : IsIntegral ℚ (u : K) := IsIntegral.of_finite ℚ (u : K)
  have hdeg_pos : 1 ≤ (minpoly ℚ (u : K)).natDegree := minpoly.natDegree_pos hint_u
  have hdeg_le : (minpoly ℚ (u : K)).natDegree ≤ Module.finrank ℚ K := by
    have h1 := IntermediateField.adjoin.finrank hint_u
    have h2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({(u : K)} : Set K)) ≤
        Module.finrank ℚ K :=
      Submodule.finrank_le (IntermediateField.adjoin ℚ ({(u : K)} : Set K)).toSubmodule
    omega
  refine ⟨?_, hdeg_le⟩
  by_contra! hlt
  have hdeg1 : (minpoly ℚ (u : K)).natDegree = 1 := by omega
  have hmem : (u : K) ∈ (⊥ : IntermediateField ℚ K) := by
    have hbot : IntermediateField.adjoin ℚ ({(u : K)} : Set K) = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp
        ((IntermediateField.adjoin.finrank hint_u).trans hdeg1)
    exact hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ (u : K)
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  have hint_q : IsIntegral ℤ q := by
    have hu_int : IsIntegral ℤ (algebraMap (𝓞 K) K (u : 𝓞 K)) := by
      simpa only [← RingOfIntegers.coe_eq_algebraMap] using RingOfIntegers.isIntegral_coe (u : 𝓞 K)
    have hq_int : IsIntegral ℤ (algebraMap ℚ K q) := by simpa [hq] using hu_int
    exact isIntegral_algebraMap_iff.mp hq_int
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h0 : (u : K) = 0 := by rw [← hq, hq0, map_zero]
    exact u.ne_zero (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simp at h0))
  have hint_qinv : IsIntegral ℤ q⁻¹ := by
    have hinv_eq : algebraMap ℚ K q⁻¹ = algebraMap (𝓞 K) K ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := by
      rw [map_inv₀, hq]
      exact inv_eq_of_mul_eq_one_right
        (by rw [← (algebraMap (𝓞 K) K).map_mul,
          show (u : 𝓞 K) * ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = 1 from Units.mul_inv u, map_one])
    have huinv_int : IsIntegral ℤ (algebraMap ℚ K q⁻¹) := by
      rw [hinv_eq]
      simpa only [← RingOfIntegers.coe_eq_algebraMap] using
        RingOfIntegers.isIntegral_coe ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
    exact isIntegral_algebraMap_iff.mp huinv_int
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_qinv
  simp only [eq_intCast] at ha hb
  have hab : a * b = 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, ha, hb, mul_inv_cancel₀ hq_ne, Int.cast_one]
  have ha_sq : a ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hq_sq : q ^ 2 = 1 := by
    rw [← ha]
    exact_mod_cast ha_sq
  have hu_sq : (u : K) ^ 2 = 1 := by rw [← hq, ← map_pow, hq_sq, map_one]
  exact hnt 2 (by decide) hu_sq

private lemma liftUnitIntermediateField {K : Type*} [Field K] [NumberField K]
    (F : IntermediateField ℚ K) (u : (𝓞 K)ˣ) (hu : (u : K) ∈ F) :
    ∃ v : (𝓞 F)ˣ, algebraMap F K (v : F) = (u : K) := by
  let xF : F := ⟨(u : K), hu⟩
  have hx_int : IsIntegral ℤ xF :=
    isIntegral_algebraMap_iff.mp (RingOfIntegers.isIntegral_coe ((u : (𝓞 K)ˣ) : 𝓞 K))
  have hxinv_eq : algebraMap F K xF⁻¹ = ((((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) := by simp [xF]
  have hxinv_int : IsIntegral ℤ xF⁻¹ :=
    (isIntegral_algebraMap_iff (A := F) (B := K)).mp <| by
      rw [hxinv_eq]
      simpa only [← RingOfIntegers.coe_eq_algebraMap] using
        RingOfIntegers.isIntegral_coe (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K))
  have hxF_ne : xF ≠ 0 := by
    intro h0
    have : ((u : (𝓞 K)ˣ) : K) = 0 := congrArg Subtype.val h0
    exact u.ne_zero (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simp at this))
  exact ⟨⟨⟨xF, hx_int⟩, ⟨xF⁻¹, hxinv_int⟩, Subtype.ext (mul_inv_cancel₀ hxF_ne),
    Subtype.ext (inv_mul_cancel₀ hxF_ne)⟩, rfl⟩

open Classical in
private lemma sum_log_eq_zero_of_sum_logEmbedding_eq_zero {F : Type*} [Field F] [NumberField F]
    {m : ℕ} (v : Fin m → (𝓞 F)ˣ) (c : Fin m → ℝ)
    (hc : ∑ j, c j • Units.logEmbedding F (Additive.ofMul (v j)) = 0)
    (w' : InfinitePlace F) : ∑ j, c j * Real.log (w' (v j : F)) = 0 := by
  have hmult_pos : ∀ p : InfinitePlace F, (p.mult : ℝ) ≠ 0 :=
    fun p => Nat.cast_ne_zero.mpr p.mult_pos.ne'
  have hother : ∀ p : InfinitePlace F, p ≠ Units.dirichletUnitTheorem.w₀ →
      ∑ j, c j * Real.log (p (v j : F)) = 0 := by
    intro p hp
    have hcomp := congrFun hc ⟨p, hp⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Units.dirichletUnitTheorem.logEmbedding_component] at hcomp
    have hfact : (p.mult : ℝ) * ∑ j, c j * Real.log (p (v j : F)) = 0 := by
      simpa [Finset.mul_sum, mul_assoc, mul_left_comm] using hcomp
    exact (mul_eq_zero.mp hfact).resolve_left (hmult_pos p)
  by_cases hw' : w' = Units.dirichletUnitTheorem.w₀
  · subst hw'
    have htot :
        ∑ p : InfinitePlace F, (p.mult : ℝ) * ∑ j, c j * Real.log (p (v j : F)) = 0 := by
      calc
        ∑ p : InfinitePlace F, (p.mult : ℝ) * ∑ j, c j * Real.log (p (v j : F)) =
            ∑ j, c j * ∑ p : InfinitePlace F, (p.mult : ℝ) * Real.log (p (v j : F)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by simp [Units.sum_mult_mul_log]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Units.dirichletUnitTheorem.w₀)]
      at htot
    have hrest : ∑ p ∈ Finset.univ.erase (Units.dirichletUnitTheorem.w₀ : InfinitePlace F),
        (p.mult : ℝ) * ∑ j, c j * Real.log (p (v j : F)) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rw [hother p (Finset.mem_erase.mp hp).1, mul_zero]
    rw [hrest, add_zero] at htot
    exact (mul_eq_zero.mp htot).resolve_left (hmult_pos _)
  · exact hother w' hw'

private lemma adjoin_units_eq_top_of_gt_rho {K : Type*} [Field K] [NumberField K]
    {u : Fin (Units.rank K) → (𝓞 K)ˣ}
    (hind : LinearIndependent ℝ (fun i => Units.logEmbedding K (Additive.ofMul (u i))))
    {i : Fin (Units.rank K)} (hi : maxSubfieldUnitRank K ≤ i.val) :
    IntermediateField.adjoin ℚ
        (Set.range (fun j : Fin (i.val + 1) =>
          ((u ⟨j.val, by omega⟩ : (𝓞 K)ˣ) : K))) = ⊤ := by
  classical
  let β : Fin (i.val + 1) → (𝓞 K)ˣ := fun j => u ⟨j.val, by omega⟩
  let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range fun j => (β j : K))
  by_contra hne_top
  have hk'_ne : F.toSubfield ≠ ⊤ := fun h => hne_top (IntermediateField.toSubfield_injective h)
  have hrank_lt : Units.rank F < i.val + 1 := by
    have hbdd : BddAbove {r : ℕ | ∃ k' : Subfield K, k' ≠ ⊤ ∧ r = Units.rank k'} :=
      ⟨Units.rank K, by rintro r ⟨k', _, rfl⟩; exact rank_le_of_subfield K k'⟩
    have hle : Units.rank F.toSubfield ≤ maxSubfieldUnitRank K :=
      le_csSup hbdd ⟨F.toSubfield, hk'_ne, rfl⟩
    have hrank_eq : Units.rank F = Units.rank F.toSubfield := rfl
    omega
  have hunit_F : ∀ j : Fin (i.val + 1), ∃ v : (𝓞 F)ˣ, algebraMap F K (v : F) = (β j : K) :=
    fun j => liftUnitIntermediateField F (β j) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)
  choose v hv using hunit_F
  have hfin_lt : Module.finrank ℝ (Units.dirichletUnitTheorem.logSpace F) <
      Fintype.card (Fin (i.val + 1)) := by
    rw [Units.finrank_eq_rank, Fintype.card_fin]
    exact hrank_lt
  have hdep : ¬ LinearIndependent ℝ
      (fun j => Units.logEmbedding F (Additive.ofMul (v j))) :=
    fun h => absurd h.fintype_card_le_finrank hfin_lt.not_ge
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨c, hc_sum, j0, hj0⟩ := hdep
  have hall_F := sum_log_eq_zero_of_sum_logEmbedding_eq_zero v c hc_sum
  have hK_zero : ∑ j : Fin (i.val + 1),
      c j • Units.logEmbedding K (Additive.ofMul (β j)) = 0 := by
    ext w
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Units.dirichletUnitTheorem.logEmbedding_component]
    have hlog_eq : ∑ j, c j * (↑w.val.mult * Real.log (w.val ((β j : (𝓞 K)ˣ) : K))) =
        (w.val.mult : ℝ) *
          ∑ j, c j * Real.log ((w.val.comap (algebraMap F K)) (v j : F)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change c j * (↑w.val.mult * Real.log (w.val ((β j : (𝓞 K)ˣ) : K))) =
        ↑w.val.mult * (c j * Real.log (w.val (algebraMap F K (v j : F))))
      rw [hv j]
      ring
    rw [hlog_eq, hall_F (w.val.comap (algebraMap F K)), mul_zero]
  let f_inj : Fin (i.val + 1) → Fin (Units.rank K) := fun j => ⟨j.val, by omega⟩
  have hf_inj : Function.Injective f_inj := fun a b hab =>
    Fin.ext (by simpa [f_inj] using congrArg Fin.val hab)
  have hind_sub : LinearIndependent ℝ (fun j => Units.logEmbedding K (Additive.ofMul (β j))) :=
    hind.comp f_inj hf_inj
  exact hj0 ((Fintype.linearIndependent_iff.mp hind_sub) c hK_zero j0)

private lemma rank_eq_one_of_finrank_two_totallyReal {K : Type*} [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) [IsTotallyReal K] : Units.rank K = 1 := by
  have hfin := IsTotallyReal.finrank K
  have hnc := IsTotallyReal.nrComplexPlaces_eq_zero K
  rw [Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

/-- Akhtari–Vaaler quadratic bound: every totally real quadratic field satisfies
`(1 / 2) * log (|discr K| / 4) ≤ Reg(K)`. -/
public theorem quadratic_totallyReal_regulator_ge (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) [IsTotallyReal K] :
    (1 / 2 : ℝ) * Real.log (|(NumberField.discr K : ℝ)| / 4) ≤ Units.regulator K := by
  have hrank : Units.rank K = 1 := rank_eq_one_of_finrank_two_totallyReal hd
  obtain ⟨u, _, hnt, _, hprod⟩ := exists_units_prod_finrank_mul_absLogHeight₁_le K
  let i0 : Fin (Units.rank K) := ⟨0, by omega⟩
  have heq_prod :
      ∏ i : Fin (Units.rank K), (Module.finrank ℚ K : ℝ) * absLogHeight₁ (u i : K) =
        (2 : ℝ) * absLogHeight₁ (u i0 : K) := by
    let e : Fin 1 ≃ Fin (Units.rank K) := (Fin.castOrderIso hrank.symm).toEquiv
    rw [← e.prod_comp, Fin.prod_univ_one]
    have he0 : e 0 = i0 := Fin.ext rfl
    rw [he0, hd]
    simp
  have hle_reg : (2 : ℝ) * absLogHeight₁ (u i0 : K) ≤ Units.regulator K := by
    have hconst : ((2 : ℝ) ^ Units.rank K * ((Units.rank K).factorial : ℝ) ^ 3 /
        ((2 * Units.rank K).factorial : ℝ)) = 1 := by
      rw [hrank]; norm_num
    rw [heq_prod, hconst, one_mul] at hprod
    exact hprod
  have hdeg := two_le_natDegree_minpoly_of_unit (u i0) (hnt i0)
  have hdeg2 : (minpoly ℚ (u i0 : K)).natDegree = 2 := by omega
  have hdiscr := absLogHeight₁_ge_discr_div (u i0 : K) hdeg.1
  let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({(u i0 : K)} : Set K)
  have hF_top : F = ⊤ := by
    refine IntermediateField.toSubalgebra_injective
      (Subalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq ?_))
    have hint : IsIntegral ℚ (u i0 : K) := IsIntegral.of_finite ℚ (u i0 : K)
    change Module.finrank ℚ F = Module.finrank ℚ K
    rw [IntermediateField.adjoin.finrank hint, hdeg2, hd]
  have hdiscr_eq : NumberField.discr F = NumberField.discr K := by
    have e : ↥F ≃ₐ[ℚ] K := (IntermediateField.equivOfEq hF_top).trans IntermediateField.topEquiv
    exact NumberField.discr_eq_discr_of_algEquiv F e
  change Real.log (|(NumberField.discr F : ℝ)| /
      ((minpoly ℚ (u i0 : K)).natDegree : ℝ) ^ (minpoly ℚ (u i0 : K)).natDegree) /
      (2 * ((minpoly ℚ (u i0 : K)).natDegree : ℝ) *
        (((minpoly ℚ (u i0 : K)).natDegree : ℝ) - 1)) ≤ absLogHeight₁ (u i0 : K) at hdiscr
  rw [hdiscr_eq, hdeg2] at hdiscr
  norm_num at hdiscr
  linarith

end QuadraticAndTowerHelpers

section AkhtariVaaler

private lemma log_log_ge_one_div_twelve {d : ℕ} (hd : 3 ≤ d) :
    (1 / 12 : ℝ) < Real.log (Real.log (d : ℝ)) := by
  have hexp_neg : 1 - (1 / 11 : ℝ) ≤ Real.exp (-(1 / 11 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 11 : ℝ))]
  have hexp11 : Real.exp (1 / 11 : ℝ) ≤ 11 / 10 := by
    have hinv : 10 / 11 ≤ (Real.exp (1 / 11 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith
    have hle := inv_anti₀ (by norm_num : (0 : ℝ) < 10 / 11) hinv
    simpa using hle
  have hexp1_lt : Real.exp (1 : ℝ) < 272 / 100 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_lt3 : Real.exp (12 / 11 : ℝ) < 3 := by
    have hsplit : Real.exp (12 / 11 : ℝ) = Real.exp 1 * Real.exp (1 / 11 : ℝ) := by
      rw [← Real.exp_add]
      norm_num
    rw [hsplit]
    have hexp1_pos : 0 < Real.exp (1 : ℝ) := Real.exp_pos 1
    have hexp11_pos : 0 < Real.exp (1 / 11 : ℝ) := Real.exp_pos _
    nlinarith
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hlog_gt : (12 / 11 : ℝ) < Real.log (d : ℝ) :=
    (Real.lt_log_iff_exp_lt hd_pos).mpr (lt_of_lt_of_le hexp_lt3 hd_real)
  have hlog12 : (1 / 12 : ℝ) ≤ Real.log (12 / 11 : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 12 / 11)
    linarith
  exact lt_of_le_of_lt hlog12 (Real.log_lt_log (by norm_num) hlog_gt)

private lemma akhtariVaaler_low_unit {K : Type*} [Field K] [NumberField K]
    (hd : 3 ≤ Module.finrank ℚ K) {u : (𝓞 K)ˣ}
    (hnt : ∀ n : ℕ, 0 < n → (u : K) ^ n ≠ 1) :
    (Real.log (Real.log (Module.finrank ℚ K : ℝ)) /
        (2 * Real.log (Module.finrank ℚ K : ℝ))) ^ 3 ≤
      (1 / 2 : ℝ) * ((Module.finrank ℚ K : ℝ) * absLogHeight₁ (u : K)) := by
  have hdeg := two_le_natDegree_minpoly_of_unit u hnt
  have hne0 : ((u : (𝓞 K)ˣ) : K) ≠ 0 := fun h0 =>
    u.ne_zero (FaithfulSMul.algebraMap_injective (𝓞 K) K (by simp at h0))
  have hvout := absLogHeight₁_ge_voutier (K := K) (IsIntegral.of_finite ℚ (u : K)) hne0
    hnt (d := Module.finrank ℚ K) (max_le (by omega) hdeg.2)
  have h8 : (Real.log (Real.log (Module.finrank ℚ K : ℝ)) /
        (2 * Real.log (Module.finrank ℚ K : ℝ))) ^ 3 =
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) *
        (Real.log (Real.log (Module.finrank ℚ K : ℝ)) /
          Real.log (Module.finrank ℚ K : ℝ)) ^ 3) := by
    ring
  rw [h8]
  exact mul_le_mul_of_nonneg_left hvout (by positivity)

private lemma prod_low_unit_ge {K : Type*} [Field K] [NumberField K]
    (hd : 3 ≤ Module.finrank ℚ K) {r : ℕ} (s : Finset (Fin r)) (u : Fin r → (𝓞 K)ˣ)
    (hnt : ∀ i, ∀ n : ℕ, 0 < n → (u i : K) ^ n ≠ 1) :
    (Real.log (Real.log (Module.finrank ℚ K : ℝ)) /
        (2 * Real.log (Module.finrank ℚ K : ℝ))) ^ (3 * s.card) ≤
      ∏ i ∈ s, ((1 / 2 : ℝ) * ((Module.finrank ℚ K : ℝ) * absLogHeight₁ (u i : K))) := by
  have hlog_pos : 0 < Real.log (Real.log (Module.finrank ℚ K : ℝ)) :=
    lt_trans (by norm_num) (log_log_ge_one_div_twelve hd)
  have hlogd_pos : 0 < Real.log (Module.finrank ℚ K : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Module.finrank ℚ K))
  have hlow_nn : 0 ≤ (Real.log (Real.log (Module.finrank ℚ K : ℝ)) /
      (2 * Real.log (Module.finrank ℚ K : ℝ))) ^ 3 :=
    pow_nonneg (div_nonneg hlog_pos.le (by linarith)) 3
  rw [pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hlow_nn) fun i _ => akhtariVaaler_low_unit hd (hnt i)

private lemma half_prod_units_le {K : Type*} [Field K] [NumberField K]
    {u : Fin (Units.rank K) → (𝓞 K)ˣ}
    (hprod : (∏ i, (Module.finrank ℚ K : ℝ) * absLogHeight₁ (u i : K)) ≤
      ((2 : ℝ) ^ Units.rank K * ((Units.rank K).factorial : ℝ) ^ 3 /
        ((2 * Units.rank K).factorial : ℝ)) * Units.regulator K) :
    ((2 * Units.rank K).factorial : ℝ) / ((Units.rank K).factorial : ℝ) ^ 3 *
        ∏ i : Fin (Units.rank K),
          ((1 / 2 : ℝ) * ((Module.finrank ℚ K : ℝ) * absLogHeight₁ (u i : K))) ≤
      Units.regulator K := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hmul := mul_le_mul_of_nonneg_left hprod
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Units.rank K)
  have hcoeff_pos : (0 : ℝ) <
      ((2 * Units.rank K).factorial : ℝ) / ((Units.rank K).factorial : ℝ) ^ 3 := by positivity
  refine (mul_le_mul_of_nonneg_left hmul hcoeff_pos.le).trans_eq ?_
  have h1 : ((Units.rank K).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * Units.rank K).factorial : ℝ) ≠ 0 := by positivity
  have hpow2 : (2 : ℝ) ^ Units.rank K ≠ 0 := by positivity
  rw [one_div, inv_pow]
  field_simp

private lemma akhtariVaaler_high_unit {K : Type*} [Field K] [NumberField K]
    {u : Fin (Units.rank K) → (𝓞 K)ˣ}
    (hind : LinearIndependent ℝ (fun i => Units.logEmbedding K (Additive.ofMul (u i))))
    (hmono : Monotone (fun i => absLogHeight₁ (u i : K)))
    {i : Fin (Units.rank K)} (hi : maxSubfieldUnitRank K ≤ i.val) :
    Real.log (((Module.finrank ℚ K : ℝ) ^ (-(Module.finrank ℚ K : ℤ))) *
        |(NumberField.discr K : ℝ)|) / (4 * (Module.finrank ℚ K : ℝ)) ≤
      (1 / 2 : ℝ) * ((Module.finrank ℚ K : ℝ) * absLogHeight₁ (u i : K)) := by
  set d : ℕ := Module.finrank ℚ K
  have hgen := adjoin_units_eq_top_of_gt_rho hind hi
  obtain ⟨N, hN, hNprod, hdiscr_le⟩ := log_abs_discr_tower_le
    (fun j : Fin (i.val + 1) => ((u ⟨j.val, by omega⟩ : (𝓞 K)ˣ) : K)) hgen
  have hsum_le : ∑ j : Fin (i.val + 1),
      (↑(N j) - 1 : ℝ) * absLogHeight₁ (u ⟨j.val, by omega⟩ : K) ≤
      (d : ℝ) * absLogHeight₁ (u i : K) := by
    have h1 : ∑ j : Fin (i.val + 1),
          (↑(N j) - 1 : ℝ) * absLogHeight₁ (u ⟨j.val, by omega⟩ : K) ≤
        ∑ j : Fin (i.val + 1), (↑(N j) - 1 : ℝ) * absLogHeight₁ (u i : K) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ?_
      · exact hmono (Fin.mk_le_mk.mpr (by omega))
      · cast_linarith [hN j]
    rw [← Finset.sum_mul] at h1
    have hsumN : ∑ j : Fin (i.val + 1), (↑(N j) - 1 : ℝ) ≤ d := by
      have hnat : ∑ j : Fin (i.val + 1), (N j - 1) ≤ d :=
        (Nat.sum_sub_one_le_prod_sub_one Finset.univ fun j _ => hN j).trans
          ((Nat.sub_le _ 1).trans_eq hNprod)
      have hcastR : ((∑ j : Fin (i.val + 1), (N j - 1) : ℕ) : ℝ) ≤ d := by exact_mod_cast hnat
      simpa [Nat.cast_sub (hN _)] using hcastR
    exact h1.trans (mul_le_mul_of_nonneg_right hsumN
      (Cslib.ForMathlib.AlgebraicGeometry.WeilHeightAndMahlerMeasure.absLogHeight₁_nonneg _))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  have hlog_eq : Real.log (((d : ℝ) ^ (-(d : ℤ))) * |(NumberField.discr K : ℝ)|) =
      Real.log |(NumberField.discr K : ℝ)| - d * Real.log (d : ℝ) := by
    have hd_abs_pos : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
    rw [Real.log_mul (zpow_ne_zero _ hd_pos.ne') hd_abs_pos.ne', zpow_neg, zpow_natCast,
      Real.log_inv, Real.log_pow]
    ring
  have hlin : Real.log (((d : ℝ) ^ (-(d : ℤ))) * |(NumberField.discr K : ℝ)|) ≤
      2 * (d : ℝ) * ((d : ℝ) * absLogHeight₁ (u i : K)) := by
    rw [hlog_eq]
    have hd_nn : (0 : ℝ) ≤ d := hd_pos.le
    nlinarith
  rw [div_le_iff₀ (mul_pos (by norm_num) hd_pos)]
  linarith

/-- **Akhtari–Vaaler Theorem 1.1 (`(1.6)`)**: lower bound on the regulator of a non-CM number
field of degree `d ≥ 3` with `d^(-d) * |discr K| > 1`. -/
public theorem akhtariVaaler_regulator_lower_bound (K : Type*) [Field K] [NumberField K]
    (hd : 3 ≤ Module.finrank ℚ K) (hncm : ¬ IsCMField K)
    (hD : 1 < ((Module.finrank ℚ K : ℝ) ^ (-(Module.finrank ℚ K : ℤ))) *
      |(NumberField.discr K : ℝ)|) :
    ((2 * Units.rank K).factorial : ℝ) / ((Units.rank K).factorial : ℝ) ^ 3 *
        (Real.log (Real.log (Module.finrank ℚ K : ℝ)) /
          (2 * Real.log (Module.finrank ℚ K : ℝ))) ^ (3 * maxSubfieldUnitRank K) *
        (Real.log (((Module.finrank ℚ K : ℝ) ^ (-(Module.finrank ℚ K : ℤ))) *
          |(NumberField.discr K : ℝ)|) / (4 * (Module.finrank ℚ K : ℝ))) ^
          (Units.rank K - maxSubfieldUnitRank K) ≤
      Units.regulator K := by
  set d : ℕ := Module.finrank ℚ K
  set r : ℕ := Units.rank K
  set ρ : ℕ := maxSubfieldUnitRank K
  have hρ_lt : ρ < r := maxSubfieldUnitRank_lt_rank K (by omega) hncm
  obtain ⟨u, hind, hnt, hmono, hprod⟩ := exists_units_prod_finrank_mul_absLogHeight₁_le K
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hhigh_nn : 0 ≤ Real.log (((d : ℝ) ^ (-(d : ℤ))) * |(NumberField.discr K : ℝ)|) /
      (4 * (d : ℝ)) :=
    div_nonneg (Real.log_pos hD).le (mul_nonneg (by norm_num) hd_pos.le)
  let s : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => (i : ℕ) < ρ)
  have hs_card : s.card = ρ := by
    rw [show s = Finset.univ.filter (fun i : Fin r => (i : ℕ) < ρ) from rfl,
      Fin.card_filter_val_lt, min_eq_right hρ_lt.le]
  have hsc_card : sᶜ.card = r - ρ := by rw [Finset.card_compl, Fintype.card_fin, hs_card]
  have hs_prod : (Real.log (Real.log (d : ℝ)) / (2 * Real.log (d : ℝ))) ^ (3 * ρ) ≤
      ∏ i ∈ s, ((1 / 2 : ℝ) * ((d : ℝ) * absLogHeight₁ (u i : K))) :=
    hs_card ▸ prod_low_unit_ge hd s u hnt
  have hsc_prod : (Real.log (((d : ℝ) ^ (-(d : ℤ))) * |(NumberField.discr K : ℝ)|) /
        (4 * (d : ℝ))) ^ (r - ρ) ≤
      ∏ i ∈ sᶜ, ((1 / 2 : ℝ) * ((d : ℝ) * absLogHeight₁ (u i : K))) := by
    rw [← hsc_card, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hhigh_nn) fun i hi =>
      akhtariVaaler_high_unit hind hmono <| by
        by_contra! hlt
        exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
  have hcomb : (Real.log (Real.log (d : ℝ)) / (2 * Real.log (d : ℝ))) ^ (3 * ρ) *
      (Real.log (((d : ℝ) ^ (-(d : ℤ))) * |(NumberField.discr K : ℝ)|) /
        (4 * (d : ℝ))) ^ (r - ρ) ≤
      ∏ i : Fin r, ((1 / 2 : ℝ) * ((d : ℝ) * absLogHeight₁ (u i : K))) := by
    calc
      _ ≤ (∏ i ∈ s, ((1 / 2 : ℝ) * ((d : ℝ) * absLogHeight₁ (u i : K)))) *
            (∏ i ∈ sᶜ, ((1 / 2 : ℝ) * ((d : ℝ) * absLogHeight₁ (u i : K)))) :=
          mul_le_mul hs_prod hsc_prod (pow_nonneg hhigh_nn _)
            (Finset.prod_nonneg fun _ _ => mul_nonneg (by norm_num) (mul_nonneg hd_pos.le
              (Cslib.ForMathlib.AlgebraicGeometry.WeilHeightAndMahlerMeasure.absLogHeight₁_nonneg
                _)))
      _ = ∏ i : Fin r, ((1 / 2 : ℝ) * ((d : ℝ) * absLogHeight₁ (u i : K))) :=
          Finset.prod_mul_prod_compl s _
  have hcoeff_pos : (0 : ℝ) < ((2 * r).factorial : ℝ) / (r.factorial : ℝ) ^ 3 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hcoeff_pos.le
  rw [mul_assoc]
  exact hmul.trans (half_prod_units_le hprod)

end AkhtariVaaler

section Silverman

private lemma av_coeff_ge_inv_pow {r d : ℕ} (hr : r ≤ d - 1) (hd : 1 ≤ d) :
    1 / (d : ℝ) ^ (d - 1) ≤ ((2 * r).factorial : ℝ) / (r.factorial : ℝ) ^ 3 := by
  have hch := Nat.choose_mul_factorial_mul_factorial (by omega : r ≤ 2 * r)
  rw [show 2 * r - r = r by omega] at hch
  have hch_pos : 1 ≤ (2 * r).choose r := Nat.choose_pos (by omega)
  have hfac_le : (r.factorial : ℝ) ≤ (d : ℝ) ^ (d - 1) := by
    exact_mod_cast (r.factorial_le_pow.trans (Nat.pow_le_pow_left (by omega : r ≤ d) r)).trans
      (Nat.pow_le_pow_right hd hr)
  have hfac_sq : (r.factorial : ℝ) ^ 2 ≤ ((2 * r).factorial : ℝ) := by
    exact_mod_cast (show r.factorial ^ 2 ≤ (2 * r).factorial by nlinarith)
  have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  calc
    1 / (d : ℝ) ^ (d - 1) ≤ (r.factorial : ℝ) ^ 2 / (r.factorial : ℝ) ^ 3 :=
      (one_div_le_one_div_of_le hrf_pos hfac_le).trans_eq (by field_simp)
    _ ≤ ((2 * r).factorial : ℝ) / (r.factorial : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hfac_sq (by positivity)

private lemma pow_le_voutier_mul_inv_four {d : ℕ} (r ρ : ℕ) {b : ℝ}
    (hb_pos : 0 < b) (hb1 : b ≤ 1) (hb4 : b ≤ 1 / (4 * (d : ℝ)))
    (hbv : b ≤ Real.log (Real.log (d : ℝ)) / (2 * Real.log (d : ℝ)))
    (hexp : 3 * ρ + (r - ρ) ≤ 3 * (d - 1)) :
    b ^ (3 * (d - 1)) ≤
      (Real.log (Real.log (d : ℝ)) / (2 * Real.log (d : ℝ))) ^ (3 * ρ) *
        (1 / (4 * (d : ℝ))) ^ (r - ρ) := by
  calc
    b ^ (3 * (d - 1)) ≤ b ^ (3 * ρ + (r - ρ)) := pow_le_pow_of_le_one hb_pos.le hb1 hexp
    _ = b ^ (3 * ρ) * b ^ (r - ρ) := pow_add _ _ _
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hb_pos.le hbv _)
        (pow_le_pow_left₀ hb_pos.le hb4 _) (pow_nonneg hb_pos.le _)
        (pow_nonneg (hb_pos.le.trans hbv) _)

private lemma silverman_const_lt_av_const {d r ρ : ℕ} (hd : 3 ≤ d) (hr : r ≤ d - 1)
    (hρ : ρ ≤ r) :
    (2 : ℝ) ^ (-(4 * (d : ℤ) ^ 2)) <
      ((2 * r).factorial : ℝ) / (r.factorial : ℝ) ^ 3 *
        (Real.log (Real.log (d : ℝ)) / (2 * Real.log (d : ℝ))) ^ (3 * ρ) *
        (1 / (4 * (d : ℝ))) ^ (r - ρ) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlog_ge := log_log_ge_one_div_twelve hd
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hlogd_le : Real.log (d : ℝ) ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos hd_pos
  have hstep : (1 / (24 * ((d : ℝ) - 1)) : ℝ) <
      Real.log (Real.log (d : ℝ)) / (2 * Real.log (d : ℝ)) := by
    refine lt_of_le_of_lt ?_ (div_lt_div_of_pos_right hlog_ge (by positivity))
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have h2z : (2 : ℝ) ^ (-(4 * (d : ℤ) ^ 2)) = 1 / ((2 : ℝ) ^ (4 * d ^ 2)) := by
    rw [zpow_neg, one_div]
    norm_cast
  rw [h2z]
  rcases le_or_gt d 4 with hd4 | hd5
  · have hcoeff1 : (1 : ℝ) ≤ ((2 * r).factorial : ℝ) / (r.factorial : ℝ) ^ 3 := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;>
        norm_num [Nat.factorial]
    have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hb_pos : (0 : ℝ) < 1 / (24 * ((d : ℝ) - 1)) := one_div_pos.mpr (by linarith)
    have hb_ge := pow_le_voutier_mul_inv_four r ρ hb_pos
      (div_le_one_of_le₀ (by linarith) (by linarith))
      (one_div_le_one_div_of_le (by linarith) (by linarith)) hstep.le (by omega)
    calc
      1 / ((2 : ℝ) ^ (4 * d ^ 2)) < (1 / (24 * ((d : ℝ) - 1))) ^ (3 * (d - 1)) := by
        rcases (by omega : d = 3 ∨ d = 4) with rfl | rfl <;> norm_num
      _ ≤ 1 * ((Real.log (Real.log (d : ℝ)) / (2 * Real.log (d : ℝ))) ^ (3 * ρ) *
            (1 / (4 * (d : ℝ))) ^ (r - ρ)) := by simpa using hb_ge
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff1
          (mul_nonneg (pow_nonneg (lt_trans hb_pos hstep).le _) (pow_nonneg (by positivity) _))
  · have hd_real : (5 : ℝ) ≤ d := by exact_mod_cast hd5
    have hb_pos : (0 : ℝ) < 1 / (32 * (d : ℝ)) := by positivity
    have hb_ge := pow_le_voutier_mul_inv_four r ρ hb_pos
      (div_le_one_of_le₀ (by linarith) (by positivity))
      (one_div_le_one_div_of_le (by positivity) (by linarith))
      ((one_div_le_one_div_of_le (by linarith) (by linarith)).trans_lt hstep).le (by omega)
    have hcoeff := av_coeff_ge_inv_pow hr (by omega : 1 ≤ d)
    have hsq : d ^ 2 < 2 ^ d := Nat.le_induction (by norm_num) (fun n hn ih => by
      have hn5 : 5 ≤ n := hn
      have h2n : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      exact h2n.trans_lt ((Nat.mul_lt_mul_of_pos_left ih zero_lt_two).trans_eq (by ring))) d hd5
    have hden_lt : (32 : ℕ) ^ (3 * (d - 1)) * d ^ (4 * (d - 1)) < 2 ^ (4 * d ^ 2) := by
      calc
        (32 : ℕ) ^ (3 * (d - 1)) * d ^ (4 * (d - 1)) =
            2 ^ (15 * (d - 1)) * (d ^ 2) ^ (2 * (d - 1)) := by
          rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul, ← pow_mul]
          congr 2
          · ring
          · omega
        _ < 2 ^ (15 * (d - 1)) * (2 ^ d) ^ (2 * (d - 1)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hsq (by omega)) (by positivity)
        _ = 2 ^ (15 * (d - 1) + d * (2 * (d - 1))) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (4 * d ^ 2) := Nat.pow_le_pow_right (by omega) (by
            zify [show 1 ≤ d by omega]
            nlinarith [show (5 : ℤ) ≤ d by omega])
    have hpow4 : (d : ℝ) ^ (4 * (d - 1)) = (d : ℝ) ^ (d - 1) * (d : ℝ) ^ (3 * (d - 1)) := by
      rw [← pow_add, show (d - 1) + 3 * (d - 1) = 4 * (d - 1) by omega]
    calc
      1 / (2 : ℝ) ^ (4 * d ^ 2) <
          1 / ((32 : ℝ) ^ (3 * (d - 1)) * (d : ℝ) ^ (4 * (d - 1))) :=
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hden_lt)
      _ = (1 / (d : ℝ) ^ (d - 1)) * (1 / (32 * (d : ℝ))) ^ (3 * (d - 1)) := by
        rw [one_div_pow, mul_pow, hpow4]
        ring
      _ ≤ ((2 * r).factorial : ℝ) / (r.factorial : ℝ) ^ 3 *
            ((Real.log (Real.log (d : ℝ)) / (2 * Real.log (d : ℝ))) ^ (3 * ρ) *
              (1 / (4 * (d : ℝ))) ^ (r - ρ)) :=
        mul_le_mul hcoeff hb_ge (by positivity) (by positivity)
      _ = _ := by ring

private lemma regulator_eq_one_of_rank_zero {K : Type*} [Field K] [NumberField K]
    (hr : Units.rank K = 0) : Units.regulator K = 1 := by
  classical
  have : IsEmpty {w : InfinitePlace K // w ≠ Units.dirichletUnitTheorem.w₀} :=
    Fintype.card_eq_zero_iff.mp
      ((Fintype.card_congr (Units.equivFinRank K)).symm.trans (by rw [Fintype.card_fin, hr]))
  rw [Units.regulator_eq_det', Matrix.det_isEmpty, abs_one]

/-- **Silverman's inequality (Akhtari–Vaaler eqs. `(1.3)–(1.4)`)**: for every number field `K`
of degree `d ≥ 2` with `γ_d * |discr K| > 1` (`γ_d = d^(-d^log₂(8d))`),
`2^(-4 d^2) * (log (γ_d * |discr K|))^(r - ρ(K)) < Reg(K)`. -/
public theorem silverman_regulator_lower_bound (K : Type*) [Field K] [NumberField K]
    (hd : 2 ≤ Module.finrank ℚ K)
    (hD : 1 < (Module.finrank ℚ K : ℝ) ^
        (-((Module.finrank ℚ K : ℝ) ^ Real.logb 2 (8 * (Module.finrank ℚ K : ℝ)))) *
      |(NumberField.discr K : ℝ)|) :
    (2 : ℝ) ^ (-(4 * (Module.finrank ℚ K : ℤ) ^ 2)) *
        (Real.log ((Module.finrank ℚ K : ℝ) ^
            (-((Module.finrank ℚ K : ℝ) ^ Real.logb 2 (8 * (Module.finrank ℚ K : ℝ)))) *
          |(NumberField.discr K : ℝ)|)) ^ (Units.rank K - maxSubfieldUnitRank K) <
      Units.regulator K := by
  set d : ℕ := Module.finrank ℚ K
  set r : ℕ := Units.rank K
  set ρ : ℕ := maxSubfieldUnitRank K
  set γ : ℝ := (d : ℝ) ^ (-((d : ℝ) ^ Real.logb 2 (8 * (d : ℝ))))
  have hr_le : r ≤ d - 1 := Nat.le_sub_of_add_le (rank_add_one_le_finrank K)
  by_cases hcm : IsCMField K
  · rw [show r - ρ = 0 by rw [show ρ = r from maxSubfieldUnitRank_eq_of_isCMField K, Nat.sub_self],
      pow_zero, mul_one]
    rcases eq_or_lt_of_le hd with hd2 | hd3
    · have hrank0 : r = 0 := by
        have := IsTotallyComplex.finrank K
        have := IsTotallyComplex.nrRealPlaces_eq_zero K
        rw [show r = Units.rank K from rfl, Units.rank,
          InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
        omega
      rw [regulator_eq_one_of_rank_zero hrank0, ← hd2]
      norm_num
    · obtain ⟨u, _, hnt, _, hprod⟩ := exists_units_prod_finrank_mul_absLogHeight₁_le K
      have hp := prod_low_unit_ge hd3 (Finset.univ : Finset (Fin r)) u hnt
      rw [Finset.card_fin] at hp
      have hlow_prod := (mul_le_mul_of_nonneg_left hp (by positivity)).trans
        (half_prod_units_le hprod)
      have hconst := silverman_const_lt_av_const hd3 hr_le (le_refl r)
      rw [Nat.sub_self, pow_zero, mul_one] at hconst
      exact hconst.trans_le hlow_prod
  · rcases eq_or_lt_of_le hd with hd2 | hd3
    · have hρ_lt := maxSubfieldUnitRank_lt_rank K hd hcm
      have hcard := InfinitePlace.card_add_two_mul_card_eq_rank K
      have hrank_def : r = InfinitePlace.nrRealPlaces K + InfinitePlace.nrComplexPlaces K - 1 := by
        rw [show r = Units.rank K from rfl, Units.rank,
          InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
      have hreal : IsTotallyReal K := NumberField.nrComplexPlaces_eq_zero_iff.mp (by omega)
      have hrank1 : r = 1 := rank_eq_one_of_finrank_two_totallyReal hd2.symm
      have hpow1 : r - ρ = 1 := by omega
      have hlogb4 : Real.logb 2 (8 * (2 : ℝ)) = 4 := by
        rw [show (8 * (2 : ℝ)) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow]
        norm_num
      have hγ_le : γ ≤ 1 / 4 := by
        dsimp only [γ]
        rw [← hd2]
        norm_num [hlogb4]
      have hmul_le : γ * |(NumberField.discr K : ℝ)| ≤ |(NumberField.discr K : ℝ)| / 4 :=
        (mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _)).trans_eq (by ring)
      rw [hpow1, pow_one, ← hd2]
      calc
        (2 : ℝ) ^ (-(4 * (2 : ℤ) ^ 2)) * Real.log (γ * |(NumberField.discr K : ℝ)|) <
            (1 / 2 : ℝ) * Real.log (γ * |(NumberField.discr K : ℝ)|) :=
          mul_lt_mul_of_pos_right (by norm_num) (Real.log_pos hD)
        _ ≤ (1 / 2 : ℝ) * Real.log (|(NumberField.discr K : ℝ)| / 4) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (lt_trans zero_lt_one hD) hmul_le)
            (by positivity)
        _ ≤ Units.regulator K := quadratic_totallyReal_regulator_ge K hd2.symm
    · set C : ℝ := ((2 * r).factorial : ℝ) / (r.factorial : ℝ) ^ 3 *
        (Real.log (Real.log (d : ℝ)) / (2 * Real.log (d : ℝ))) ^ (3 * ρ) *
        (1 / (4 * (d : ℝ))) ^ (r - ρ)
      set D_av : ℝ := (d : ℝ) ^ (-(d : ℤ)) * |(NumberField.discr K : ℝ)|
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      have hlogb_ge : (1 : ℝ) ≤ Real.logb 2 (8 * (d : ℝ)) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
        exact_mod_cast (by omega : 2 ≤ 8 * d)
      have hγ_le : γ ≤ (d : ℝ) ^ (-(d : ℤ)) := by
        dsimp only [γ]
        rw [← Real.rpow_intCast]
        push_cast
        exact Real.rpow_le_rpow_of_exponent_le hd1
          (neg_le_neg (by simpa using Real.rpow_le_rpow_of_exponent_le hd1 hlogb_ge))
      have hD_le : γ * |(NumberField.discr K : ℝ)| ≤ D_av :=
        mul_le_mul_of_nonneg_right hγ_le (abs_nonneg _)
      have hav : C * (Real.log D_av) ^ (r - ρ) ≤ Units.regulator K := by
        refine (akhtariVaaler_regulator_lower_bound K hd3 hcm
          (lt_of_lt_of_le hD hD_le)).trans_eq' ?_
        simp only [div_eq_mul_inv, mul_pow, C, D_av]
        ring
      have hconst : (2 : ℝ) ^ (-(4 * (d : ℤ) ^ 2)) < C :=
        silverman_const_lt_av_const hd3 hr_le (maxSubfieldUnitRank_lt_rank K hd hcm).le
      have hlog_pos : 0 < Real.log (γ * |(NumberField.discr K : ℝ)|) := Real.log_pos hD
      have hpow_mono : (Real.log (γ * |(NumberField.discr K : ℝ)|)) ^ (r - ρ) ≤
          (Real.log D_av) ^ (r - ρ) :=
        pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (lt_trans zero_lt_one hD) hD_le) _
      calc
        (2 : ℝ) ^ (-(4 * (d : ℤ) ^ 2)) * (Real.log (γ * |(NumberField.discr K : ℝ)|)) ^ (r - ρ)
          < C * (Real.log (γ * |(NumberField.discr K : ℝ)|)) ^ (r - ρ) :=
            mul_lt_mul_of_pos_right hconst (pow_pos hlog_pos _)
        _ ≤ C * (Real.log D_av) ^ (r - ρ) :=
            mul_le_mul_of_nonneg_left hpow_mono (lt_trans (by positivity) hconst).le
        _ ≤ Units.regulator K := hav

private lemma not_isSquare_discr_two :
    ¬ IsSquare (QuadraticAlgebra.discr ((2 : ℤ) : ℚ) ((0 : ℤ) : ℚ)) := by
  rw [QuadraticAlgebra.discr_def]
  norm_num
  suffices ¬ IsSquare ((8 : ℕ) : ℚ) by simpa
  rw [Rat.isSquare_natCast_iff]
  rintro ⟨k, hk⟩
  rcases le_or_gt k 2 with hk2 | hk3 <;> nlinarith

private example :
    have : Fact (¬ IsSquare (QuadraticAlgebra.discr ((2 : ℤ) : ℚ) ((0 : ℤ) : ℚ))) :=
      ⟨not_isSquare_discr_two⟩
    (1 / 2 : ℝ) * Real.log 2 ≤
      Units.regulator (QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) ((0 : ℤ) : ℚ)) := by
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr ((2 : ℤ) : ℚ) ((0 : ℤ) : ℚ))) :=
    ⟨not_isSquare_discr_two⟩
  let K := QuadraticAlgebra ℚ ((2 : ℤ) : ℚ) ((0 : ℤ) : ℚ)
  have : NumberField K := {}
  have : IsTotallyReal K := ⟨fun v => by
    rw [← InfinitePlace.mk_embedding v, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    ext x
    simp only [ComplexEmbedding.conjugate_coe_eq]
    have hω : (v.embedding QuadraticAlgebra.omega) ^ 2 = 2 := by
      have hsq : (QuadraticAlgebra.omega : K) ^ 2 = 2 := by
        simpa [Algebra.smul_def] using
          QuadraticAlgebra.omega_pow_two_eq_add (R := ℚ) (a := (2 : ℚ)) (b := 0)
      rw [← map_pow, hsq, map_ofNat]
    have him : (v.embedding QuadraticAlgebra.omega).im = 0 := by
      have h1 := congrArg Complex.im hω
      have h2 := congrArg Complex.re hω
      simp only [sq, Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at h1 h2
      rcases mul_eq_zero.mp (by linarith : (v.embedding QuadraticAlgebra.omega).re *
          (v.embedding QuadraticAlgebra.omega).im = 0) with hr | hi
      · nlinarith [sq_nonneg (v.embedding QuadraticAlgebra.omega).im]
      · exact hi
    have hconj : starRingEnd ℂ (v.embedding QuadraticAlgebra.omega) =
        v.embedding QuadraticAlgebra.omega := Complex.conj_eq_iff_im.mpr him
    rw [← QuadraticAlgebra.re_smul_add_im_smul (R := ℚ) x]
    simp [Algebra.smul_def, hconj]⟩
  have hfd : Int.IsFundamentalDiscr (QuadraticAlgebra.discr (2 : ℤ) 0) := by
    rw [QuadraticAlgebra.discr_def, show (0 : ℤ) ^ 2 + 4 * 2 = 4 * 2 by ring]
    exact Int.isFundamentalDiscr_four_mul.mpr
      ⟨Int.squarefree_natCast.mpr Nat.prime_two.squarefree, by decide⟩
  let e : 𝓞 K ≃+* QuadraticAlgebra ℤ 2 0 :=
    (QuadraticAlgebra.Int.algEquivIntegralClosure hfd).symm.toRingEquiv
  have hD : |(NumberField.discr K : ℝ)| = 8 := by
    rw [NumberField.QuadraticField.discr_eq_quadraticAlgebra_discr e, QuadraticAlgebra.discr_def]
    norm_num
  have := quadratic_totallyReal_regulator_ge K (QuadraticAlgebra.finrank_eq_two _ _)
  rw [hD] at this
  norm_num at this
  exact this

end Silverman

end Cslib.ForMathlib.NumberTheory.RegulatorLowerBound
