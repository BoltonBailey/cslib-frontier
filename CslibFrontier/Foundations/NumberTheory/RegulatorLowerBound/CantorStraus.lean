/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Height.NumberField

import CslibFrontier.Foundations.AlgebraicGeometry.WeilHeightAndMahlerMeasure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard

/-!
# Cantor–Straus Determinant Inequality and Degree Collapse

Helper module for `DobrowolskiVoutier.lean` proving Voutier's formulation of the
Dobrowolski / Cantor–Straus auxiliary matrix inequality (`cantorStraus_ineq`) and
the degree-collapse step (`degree_collapse_of_adjoin_ne`).

The determinant argument follows [CantorStraus1982], §2 (pp. 98–99): a confluent Vandermonde
matrix built from the conjugates `α_i` and their `p`-th powers has a nonzero determinant that is
divisible by `∏ p ^ (K m)` and is bounded above by Hadamard's inequality. The parameter
bookkeeping and the degree-collapse reduction follow [Voutier1996], Lemmas 5–8 and §3
(pp. 88–91).
-/

namespace Cslib.ForMathlib.NumberTheory.RegulatorLowerBound

open scoped BigOperators Polynomial
open _root_.Cslib.ForMathlib.AlgebraicGeometry

section DegreeCollapseAndDistinctRoots

private lemma absMulHeight₁_root {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    {α : K} (hα_int : IsIntegral ℚ α) {z : L} (hz : Polynomial.aeval z (minpoly ℚ α) = 0) :
    NumberField.absMulHeight₁ z = NumberField.absMulHeight₁ α := by
  have hz_int : IsIntegral ℚ z := ⟨minpoly ℚ α, minpoly.monic hα_int, hz⟩
  have hmp : minpoly ℚ z = minpoly ℚ α :=
    ((minpoly.eq_iff_aeval_minpoly_eq_zero hα_int).mpr hz).symm
  let pbZ := IntermediateField.adjoin.powerBasis hz_int
  let pbA := IntermediateField.adjoin.powerBasis hα_int
  have hmin_gen : minpoly ℚ pbZ.gen = minpoly ℚ pbA.gen := by
    change minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ z) =
      minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ α)
    rw [IntermediateField.minpoly_gen ℚ z, IntermediateField.minpoly_gen ℚ α, hmp]
  let e : IntermediateField.adjoin ℚ ({z} : Set L) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ ({α} : Set K) := pbZ.equivOfMinpoly pbA hmin_gen
  let φ : IntermediateField.adjoin ℚ ({z} : Set L) →+* K :=
    (algebraMap (IntermediateField.adjoin ℚ ({α} : Set K)) K).comp e.toAlgHom.toRingHom
  have hz_map : z = (algebraMap (IntermediateField.adjoin ℚ ({z} : Set L)) L) pbZ.gen := rfl
  have hα_map : α = φ pbZ.gen := by
    change α = (algebraMap (IntermediateField.adjoin ℚ ({α} : Set K)) K) (e pbZ.gen)
    rw [PowerBasis.equivOfMinpoly_gen]
    rfl
  rw [hz_map, WeilHeightAndMahlerMeasure.absMulHeight₁_map
    (algebraMap (IntermediateField.adjoin ℚ ({z} : Set L)) L) pbZ.gen,
    hα_map, WeilHeightAndMahlerMeasure.absMulHeight₁_map
    φ pbZ.gen]

private lemma absMulHeight₁_eq_one_of_pow_eq {K : Type*} [Field K] [CharZero K]
    {α : K} (hα_int : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) {k : ℕ} (hk : 0 < k)
    (hpow : NumberField.absMulHeight₁ α ^ k = 1) : False := by
  have h1 : 1 ≤ NumberField.absMulHeight₁ α :=
    WeilHeightAndMahlerMeasure.one_le_absMulHeight₁ α
  have h_eq : NumberField.absMulHeight₁ α = 1 :=
    (pow_eq_one_iff_of_nonneg (by linarith) hk.ne').mp hpow
  rcases (WeilHeightAndMahlerMeasure.absMulHeight₁_eq_one_iff
    hα_int).mp h_eq with rfl | ⟨n, hn, hαn⟩
  · exact hα0 rfl
  · exact hnt n hn hαn

private lemma root_pow_prime_ne_root {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    {α : K} (hα_int : IsIntegral ℚ α) (hα0 : α ≠ 0) (hnt : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {p : ℕ} (hp : 2 ≤ p) {z₁ z₂ : L}
    (hz₁ : Polynomial.aeval z₁ (minpoly ℚ α) = 0)
    (hz₂ : Polynomial.aeval z₂ (minpoly ℚ α) = 0) :
    z₁ ^ p ≠ z₂ := by
  intro heq
  have hp_eq : NumberField.absMulHeight₁ (z₁ ^ p) = NumberField.absMulHeight₁ z₁ ^ p :=
    WeilHeightAndMahlerMeasure.absMulHeight₁_pow z₁ p
  rw [heq, absMulHeight₁_root hα_int hz₂, absMulHeight₁_root hα_int hz₁] at hp_eq
  have hpos : 0 < NumberField.absMulHeight₁ α :=
    WeilHeightAndMahlerMeasure.absMulHeight₁_pos α
  have hmul : NumberField.absMulHeight₁ α * NumberField.absMulHeight₁ α ^ (p - 1) =
      NumberField.absMulHeight₁ α * 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), hp_eq.symm, mul_one]
  exact absMulHeight₁_eq_one_of_pow_eq hα_int hα0 hnt (by omega)
    (mul_left_cancel₀ hpos.ne' hmul)

private lemma root_pow_distinct_primes_ne {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] {α : K} (hα_int : IsIntegral ℚ α) (hα0 : α ≠ 0)
    (hnt : ∀ n : ℕ, 0 < n → α ^ n ≠ 1) {p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) {z₁ z₂ : L}
    (hz₁ : Polynomial.aeval z₁ (minpoly ℚ α) = 0)
    (hz₂ : Polynomial.aeval z₂ (minpoly ℚ α) = 0) :
    z₁ ^ p₁ ≠ z₂ ^ p₂ := by
  intro heq
  have hp1 : NumberField.absMulHeight₁ (z₁ ^ p₁) = NumberField.absMulHeight₁ α ^ p₁ := by
    rw [WeilHeightAndMahlerMeasure.absMulHeight₁_pow,
      absMulHeight₁_root hα_int hz₁]
  have hp2 : NumberField.absMulHeight₁ (z₂ ^ p₂) = NumberField.absMulHeight₁ α ^ p₂ := by
    rw [WeilHeightAndMahlerMeasure.absMulHeight₁_pow,
      absMulHeight₁_root hα_int hz₂]
  have hpos : 0 < NumberField.absMulHeight₁ α :=
    WeilHeightAndMahlerMeasure.absMulHeight₁_pos α
  have hpow_eq : NumberField.absMulHeight₁ α ^ p₁ = NumberField.absMulHeight₁ α ^ p₂ := by
    rw [← hp1, ← hp2, heq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : NumberField.absMulHeight₁ α ^ p₁ * NumberField.absMulHeight₁ α ^ (p₂ - p₁) =
        NumberField.absMulHeight₁ α ^ p₁ * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le, hpow_eq, mul_one]
    exact absMulHeight₁_eq_one_of_pow_eq hα_int hα0 hnt (by omega)
      (mul_left_cancel₀ (pow_ne_zero p₁ hpos.ne') hmul)
  · have hmul : NumberField.absMulHeight₁ α ^ p₂ * NumberField.absMulHeight₁ α ^ (p₁ - p₂) =
        NumberField.absMulHeight₁ α ^ p₂ * 1 := by
      rw [← pow_add, Nat.add_sub_of_le hgt.le, ← hpow_eq, mul_one]
    exact absMulHeight₁_eq_one_of_pow_eq hα_int hα0 hnt (by omega)
      (mul_left_cancel₀ (pow_ne_zero p₂ hpos.ne') hmul)

private lemma root_pow_inj_of_adjoin_eq {K L : Type*} [Field K] [CharZero K]
    [Field L] [CharZero L] {α : K} (hα_int : IsIntegral ℚ α) {p : ℕ}
    (hF : IntermediateField.adjoin ℚ ({α ^ p} : Set K) =
      IntermediateField.adjoin ℚ ({α} : Set K)) {z₁ z₂ : L}
    (hz₁ : Polynomial.aeval z₁ (minpoly ℚ α) = 0)
    (hz₂ : Polynomial.aeval z₂ (minpoly ℚ α) = 0)
    (heq : z₁ ^ p = z₂ ^ p) : z₁ = z₂ := by
  have hmem : α ∈ IntermediateField.adjoin ℚ ({α ^ p} : Set K) :=
    hF ▸ IntermediateField.mem_adjoin_simple_self ℚ α
  have hmem_alg : α ∈ Algebra.adjoin ℚ ({α ^ p} : Set K) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (hα_int.pow p).isAlgebraic]
    exact hmem
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem_alg
  obtain ⟨q, hq⟩ := hmem_alg
  have hdvd : minpoly ℚ α ∣ q.comp (Polynomial.X ^ p) - Polynomial.X := by
    refine minpoly.dvd ℚ α ?_
    simp only [map_sub, Polynomial.aeval_comp, Polynomial.aeval_X_pow, Polynomial.aeval_X]
    change (Polynomial.aeval (α ^ p)).toRingHom q - α = 0
    rw [hq, sub_self]
  have heval1 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz₁
  have heval2 := Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz₂
  simp only [map_sub, Polynomial.aeval_comp, Polynomial.aeval_X_pow, Polynomial.aeval_X,
    sub_eq_zero] at heval1 heval2
  rw [← heval1, ← heval2, heq]

private lemma roots_prod_pow_eq {g : ℂ[X]} {p : ℕ} {a : ℂ}
    (hdvd : g ∣ Polynomial.X ^ p - Polynomial.C a) : g.roots.prod ^ p = a ^ g.natDegree := by
  have hroots : g.roots.map (· ^ p) = Multiset.replicate g.roots.card a := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun y hy => ?_⟩
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    have hdvd_r :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdvd (Polynomial.isRoot_of_mem_roots hr)
    exact sub_eq_zero.mp (by simpa using hdvd_r)
  have hmp := ((powMonoidHom p : ℂ →* ℂ).map_multiset_prod g.roots).symm
  change (g.roots.map (· ^ p)).prod = g.roots.prod ^ p at hmp
  rw [← hmp, hroots, Multiset.prod_replicate, ← (IsAlgClosed.splits g).natDegree_eq_card_roots]

/-- **Degree collapse** ([Voutier1996], §3, pp. 90–91): if `ℚ(α ^ p) ≠ ℚ(α)` for some
`p > 0`, then the constant coefficient `c` of the minimal polynomial of `α` over `ℚ(α ^ p)` is,
up to a root of unity, `α ^ s` with `s = [ℚ(α) : ℚ(α ^ p)] ≥ 2`. Hence `c` is again a nonzero
non-torsion algebraic number over `ℚ` of strictly smaller degree whose degree-normalized height
`deg(c) * h(c)` is at most `deg(α) * h(α)`. -/
public lemma degree_collapse_of_adjoin_ne {K : Type*} [Field K] [CharZero K]
    {α : K} (hα_int : IsIntegral ℚ α) (hnt : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {p : ℕ} (hp : 0 < p)
    (hF_ne : IntermediateField.adjoin ℚ ({α ^ p} : Set K) ≠
      IntermediateField.adjoin ℚ ({α} : Set K)) :
    ∃ c : K, c ≠ 0 ∧ IsIntegral ℚ c ∧ (∀ n : ℕ, 0 < n → c ^ n ≠ 1) ∧
      0 < (minpoly ℚ c).natDegree ∧ (minpoly ℚ c).natDegree < (minpoly ℚ α).natDegree ∧
      ((minpoly ℚ c).natDegree : ℝ) * NumberField.absLogHeight₁ c ≤
        ((minpoly ℚ α).natDegree : ℝ) * NumberField.absLogHeight₁ α := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hF_ne (by rw [zero_pow hp.ne'])
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({α} : Set K)
  let F : IntermediateField ℚ K := IntermediateField.adjoin ℚ ({α ^ p} : Set K)
  have hFE : F ≤ E := IntermediateField.adjoin_le_iff.mpr fun x hx => by
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ α) p
  let E' : IntermediateField F K := IntermediateField.adjoin F {α}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hα_int
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional (hα_int.pow p)
  have : FiniteDimensional F E' := IntermediateField.adjoin.finiteDimensional hα_int.tower_top
  have hm_eq : Module.finrank ℚ E = (minpoly ℚ α).natDegree :=
    IntermediateField.adjoin.finrank hα_int
  let s : ℕ := (minpoly F α).natDegree
  have htower : Module.finrank ℚ F * s = (minpoly ℚ α).natDegree := by
    have hE'_res : E'.restrictScalars ℚ = E := by
      rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_eq_right.mpr hFE]
    calc Module.finrank ℚ F * s
        = Module.finrank ℚ F * Module.finrank F E' := by
            rw [IntermediateField.adjoin.finrank hα_int.tower_top]
      _ = Module.finrank ℚ (E'.restrictScalars ℚ) := Module.finrank_mul_finrank ℚ F E'
      _ = (minpoly ℚ α).natDegree := by rw [hE'_res, hm_eq]
  have hs_pos : 0 < s := minpoly.natDegree_pos hα_int.tower_top
  have hs2 : 2 ≤ s := by
    by_contra hlt
    rw [show s = 1 by omega, mul_one, ← hm_eq] at htower
    exact hF_ne (IntermediateField.eq_of_le_of_finrank_eq hFE htower)
  let cF : F := (-1) ^ s * (minpoly F α).coeff 0
  let c : K := (cF : K)
  have hc_int : IsIntegral ℚ c := (Algebra.IsIntegral.isIntegral cF).map F.val
  have hFc : IntermediateField.adjoin ℚ ({c} : Set K) ≤ F :=
    IntermediateField.adjoin_le_iff.mpr fun _ hx => Set.mem_singleton_iff.mp hx ▸ cF.prop
  have hdc_le_F : (minpoly ℚ c).natDegree ≤ Module.finrank ℚ F :=
    Nat.le_of_dvd Module.finrank_pos
      (IntermediateField.adjoin.finrank hc_int ▸ IntermediateField.finrank_dvd_of_le_right hFc)
  let τ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let τF : F →ₐ[ℚ] ℂ := τ.comp (IntermediateField.inclusion hFE)
  let αE : E := ⟨α, IntermediateField.mem_adjoin_simple_self ℚ α⟩
  let g : ℂ[X] := (minpoly F α).map τF.toRingHom
  have hg_deg : g.natDegree = s := by rw [Polynomial.natDegree_map]
  have hg_dvd : g ∣ Polynomial.X ^ p - Polynomial.C (τ αE ^ p) := by
    let αpF : F := ⟨α ^ p, IntermediateField.mem_adjoin_simple_self ℚ (α ^ p)⟩
    have hdvd_F : minpoly F α ∣ Polynomial.X ^ p - Polynomial.C αpF :=
      minpoly.dvd F α (by simp [αpF])
    have hinc : (IntermediateField.inclusion hFE) αpF = αE ^ p := Subtype.ext rfl
    simpa [g, τF, hinc, map_pow, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X] using Polynomial.map_dvd τF.toRingHom hdvd_F
  have hτ_coeff : τF cF = g.roots.prod := by
    have hcz := (IsAlgClosed.splits g).coeff_zero_eq_prod_roots_of_monic
      ((minpoly.monic hα_int.tower_top).map _)
    rw [hg_deg, Polynomial.coeff_map] at hcz
    calc τF cF = (-1) ^ s * τF.toRingHom ((minpoly F α).coeff 0) := by
          simp [cF, map_mul, map_pow]
      _ = ((-1) * (-1)) ^ s * g.roots.prod := by rw [hcz, ← mul_assoc, ← mul_pow]
      _ = g.roots.prod := by simp
  have hc_pow : c ^ p = (α ^ s) ^ p := by
    have hτ_pow : (τF cF) ^ p = (τ αE ^ s) ^ p := by
      rw [hτ_coeff, roots_prod_pow_eq hg_dvd, hg_deg, ← pow_mul, ← pow_mul, mul_comm]
    have hτ_eq : τ ((IntermediateField.inclusion hFE cF) ^ p) = τ ((αE ^ s) ^ p) := by
      simpa [τF, map_pow] using hτ_pow
    simpa [c, αE] using congrArg Subtype.val (τ.toRingHom.injective hτ_eq)
  let η : K := c / α ^ s
  have hαs_ne : α ^ s ≠ 0 := pow_ne_zero s hα0
  have hη_pow : η ^ p = 1 := by rw [div_pow, hc_pow, div_self (pow_ne_zero p hαs_ne)]
  have hc_eq : c = η * α ^ s := (div_mul_cancel₀ c hαs_ne).symm
  have hc0 : c ≠ 0 := hc_eq ▸ mul_ne_zero (fun h0 => by simp [h0, hp.ne'] at hη_pow) hαs_ne
  have hc_nt : ∀ n : ℕ, 0 < n → c ^ n ≠ 1 := fun n hn hc1 =>
    hnt (s * (n * p)) (Nat.mul_pos hs_pos (Nat.mul_pos hn hp)) (by
      rw [show s * (n * p) = s * p * n by ring, pow_mul, pow_mul, ← hc_pow, ← pow_mul,
        mul_comm p n, pow_mul, hc1, one_pow])
  have hlogH : NumberField.absLogHeight₁ c = (s : ℝ) * NumberField.absLogHeight₁ α := by
    simp only [NumberField.absLogHeight₁, hc_eq,
      WeilHeightAndMahlerMeasure.absMulHeight₁_rootOfUnity_mul hp hη_pow,
      WeilHeightAndMahlerMeasure.absMulHeight₁_pow, Real.log_pow]
  have hdc_pos : 0 < (minpoly ℚ c).natDegree := minpoly.natDegree_pos hc_int
  refine ⟨c, hc0, hc_int, hc_nt, hdc_pos, by nlinarith, ?_⟩
  rw [hlogH, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by nlinarith :
    (minpoly ℚ c).natDegree * s ≤ (minpoly ℚ α).natDegree))
    (WeilHeightAndMahlerMeasure.absLogHeight₁_nonneg α)

end DegreeCollapseAndDistinctRoots

section CantorStraus

private lemma prime_dvd_expand_sub_pow (P : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    ∃ R : ℤ[X], Polynomial.expand ℤ p P - P ^ p = Polynomial.C (p : ℤ) * R := by
  have : Fact p.Prime := ⟨hp⟩
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hfrob : frobenius (ZMod p) p = RingHom.id (ZMod p) :=
    RingHom.ext fun x => ZMod.pow_card x
  have hmap : (Polynomial.expand ℤ p P - P ^ p).map f = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_expand, Polynomial.map_pow,
      ← Polynomial.map_frobenius_expand p (P.map f), hfrob, Polynomial.map_id, sub_self]
  have hdvd : ∀ k : ℕ, (p : ℤ) ∣ (Polynomial.expand ℤ p P - P ^ p).coeff k := fun k => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f ((Polynomial.expand ℤ p P - P ^ p).coeff k) = 0
    rw [← Polynomial.coeff_map, hmap, Polynomial.coeff_zero]
  refine ⟨∑ k ∈ (Polynomial.expand ℤ p P - P ^ p).support,
      Polynomial.monomial k (((Polynomial.expand ℤ p P - P ^ p).coeff k) / p), ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ (Polynomial.expand ℤ p P - P ^ p).support
  · rw [Finset.sum_eq_single k (fun b _ hb => by simp [Polynomial.coeff_monomial, hb])
      (fun h => absurd hk h), Polynomial.coeff_monomial_same]
    exact (Int.mul_ediv_cancel' (hdvd k)).symm
  · rw [Finset.sum_eq_zero fun b hb => by
      have hb_ne : b ≠ k := fun h => hk (h ▸ hb)
      simp [Polynomial.coeff_monomial, hb_ne]]
    have h0 : (Polynomial.expand ℤ p P - P ^ p).coeff k = 0 :=
      not_not.mp (mt Polynomial.mem_support_iff.mpr hk)
    rw [h0, mul_zero]

private lemma prime_dvd_eval_pow {L : Type*} [Field L] {P : ℤ[X]}
    {z : NumberField.RingOfIntegers L} (hz : Polynomial.aeval (z : L) P = 0)
    {p : ℕ} (hp : p.Prime) :
    (p : NumberField.RingOfIntegers L) ∣
      (P.map (Int.castRingHom (NumberField.RingOfIntegers L))).eval (z ^ p) := by
  obtain ⟨R, hR⟩ := prime_dvd_expand_sub_pow P hp
  let φ : ℤ →+* NumberField.RingOfIntegers L := Int.castRingHom _
  have hmap := congrArg (Polynomial.map φ) hR
  rw [Polynomial.map_sub, Polynomial.map_expand, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C] at hmap
  have heval := congrArg (Polynomial.eval z) hmap
  simp only [Polynomial.eval_sub, Polynomial.expand_eval, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_C] at heval
  have hz_int : (P.map φ).eval z = 0 := by
    apply Subtype.ext
    change algebraMap (NumberField.RingOfIntegers L) L ((P.map φ).eval z) = 0
    rw [Polynomial.eval_map, Polynomial.hom_eval₂]
    have hcomp : (algebraMap (NumberField.RingOfIntegers L) L).comp φ = algebraMap ℤ L :=
      RingHom.ext_int _ _
    rwa [hcomp, ← Polynomial.aeval_def]
  rw [hz_int, zero_pow hp.ne_zero, sub_zero] at heval
  exact ⟨(R.map φ).eval z, by simpa [φ] using heval⟩

private lemma confluent_vandermonde_det_ne_zero {L : Type*} [Field L]
    {m Kmul : ℕ} {z : Fin m → L} (hz : Function.Injective z) (hK : 1 ≤ Kmul) :
    (Matrix.of fun (row col : Fin m × Fin Kmul) =>
      (Polynomial.hasseDeriv row.2
        (Polynomial.X ^ ((finProdFinEquiv col : ℕ)) : L[X])).eval (z row.1)).det ≠ 0 := by
  let e₁ : Fin m × Fin Kmul ≃ Fin (m * Kmul) := finProdFinEquiv
  let A : Matrix (Fin m × Fin Kmul) (Fin m × Fin Kmul) L :=
    Matrix.of fun row col =>
      (Polynomial.hasseDeriv row.2 (Polynomial.X ^ (e₁ col : ℕ) : L[X])).eval (z row.1)
  change A.det ≠ 0
  by_contra hdet0
  obtain ⟨v, hv_nz, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  let H : L[X] := ∑ col : Fin m × Fin Kmul, Polynomial.C (v col) * Polynomial.X ^ (e₁ col : ℕ)
  have hH_coeff : ∀ col : Fin m × Fin Kmul, H.coeff (e₁ col : ℕ) = v col := fun col => by
    simp only [H, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single col (fun c' _ hne =>
      ite_eq_right_iff.mpr fun h => absurd (e₁.injective (Fin.ext h.symm)) hne) (by simp)]
    simp
  have hH_ne : H ≠ 0 := fun h0 => hv_nz (funext fun col => by simpa [h0] using (hH_coeff col).symm)
  have hH_deg : H.natDegree < m * Kmul := by
    by_cases hm0 : m = 0
    · subst hm0
      exact absurd hH_ne (by simp [H])
    have hpos : 0 < m * Kmul := Nat.mul_pos (Nat.pos_of_ne_zero hm0) hK
    have hle : H.natDegree ≤ m * Kmul - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun c _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le _).trans (by omega))
    omega
  have hdiv_all : ∀ i : Fin m, (Polynomial.X - Polynomial.C (z i)) ^ Kmul ∣ H := fun i => by
    have htaylor : Polynomial.X ^ Kmul ∣ Polynomial.taylor (z i) H := by
      rw [Polynomial.X_pow_dvd_iff]
      intro t ht
      rw [Polynomial.taylor_coeff]
      have hrow := congrFun hv_mul (i, ⟨t, ht⟩)
      simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Pi.zero_apply] at hrow
      have hlin : (Polynomial.hasseDeriv t H).eval (z i) =
          ∑ col : Fin m × Fin Kmul,
            (Polynomial.hasseDeriv t (Polynomial.X ^ (e₁ col : ℕ) : L[X])).eval (z i) * v col := by
        simp only [H, map_sum, Polynomial.eval_finsetSum, ← Polynomial.smul_eq_C_mul,
          LinearMap.map_smul_of_tower, Polynomial.eval_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun col _ => mul_comm _ _
      rwa [hlin]
    have hmap_dvd := map_dvd (Polynomial.taylorEquiv (z i)).symm.toRingHom htaylor
    have hX_eq : (Polynomial.taylorEquiv (z i)).symm Polynomial.X =
        Polynomial.X - Polynomial.C (z i) :=
      (Polynomial.taylorEquiv (z i)).symm_apply_eq.mpr (Polynomial.taylor_X_sub_C (z i)).symm
    change (Polynomial.taylorEquiv (z i)).symm (Polynomial.X ^ Kmul) ∣
      (Polynomial.taylorEquiv (z i)).symm (Polynomial.taylorEquiv (z i) H) at hmap_dvd
    rw [map_pow, hX_eq, AlgEquiv.symm_apply_apply] at hmap_dvd
    exact hmap_dvd
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin m)) fun i₁ i₂ =>
      IsCoprime ((Polynomial.X - Polynomial.C (z i₁)) ^ Kmul)
        ((Polynomial.X - Polynomial.C (z i₂)) ^ Kmul) := fun i₁ _ i₂ _ hne =>
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hz.ne hne)).isUnit).pow
  have hprod_dvd : (∏ i : Fin m, (Polynomial.X - Polynomial.C (z i)) ^ Kmul) ∣ H :=
    Finset.prod_dvd_of_coprime hcop fun i _ => hdiv_all i
  have hprod_deg :
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (z i)) ^ Kmul).natDegree = m * Kmul := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C (z i)).pow Kmul]
    simp
  have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hH_ne
  omega

private lemma hasseDeriv_X_pow_eval_norm_le {c t N : ℕ} (hc : c < N) (w : ℂ) :
    ‖((Nat.choose c t : ℤ) : ℂ) * w ^ (c - t)‖ ≤
      ((N : ℝ) ^ t / (Nat.factorial t : ℝ)) * (max 1 ‖w‖) ^ N := by
  have hchoose : (Nat.choose c t : ℝ) ≤ (N : ℝ) ^ t / (Nat.factorial t : ℝ) := by
    have hdesc : (Nat.choose c t * Nat.factorial t : ℝ) ≤ (N : ℝ) ^ t := by
      have hnat : Nat.choose c t * Nat.factorial t ≤ c ^ t := by
        rw [mul_comm (Nat.choose c t), ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow c t
      exact_mod_cast hnat.trans (Nat.pow_le_pow_left hc.le t)
    rwa [le_div_iff₀ (by positivity)]
  have hw : ‖w ^ (c - t)‖ ≤ (max 1 ‖w‖) ^ N := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  calc ‖((Nat.choose c t : ℤ) : ℂ) * w ^ (c - t)‖
      = (Nat.choose c t : ℝ) * ‖w ^ (c - t)‖ := by
        rw [norm_mul, Int.cast_natCast, Complex.norm_natCast]
    _ ≤ ((N : ℝ) ^ t / (Nat.factorial t : ℝ)) * (max 1 ‖w‖) ^ N :=
        mul_le_mul hchoose hw (norm_nonneg _) (by positivity)

private lemma splittingField_roots_family {K : Type*} [Field K] [CharZero K]
    {α : K} (hα_int : IsIntegral ℚ α) {P₀ : ℤ[X]}
    (hP₀_mon : P₀.Monic) (hP₀_rat : P₀.map (Int.castRingHom ℚ) = minpoly ℚ α) :
    let L := (minpoly ℚ α).SplittingField
    let m := (minpoly ℚ α).natDegree
    ∃ (z : Fin m → L), Function.Injective z ∧
      (∀ i, Polynomial.aeval (z i) (minpoly ℚ α) = 0) ∧
      (∀ i, IsIntegral ℤ (z i)) ∧
      (P₀.map (Int.castRingHom L) = ∏ i : Fin m, (Polynomial.X - Polynomial.C (z i))) ∧
      (∀ τ : L →ₐ[ℚ] ℂ,
        ∏ i : Fin m, max 1 ‖τ (z i)‖ = (P₀.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  classical
  intro L m
  have hsep : (minpoly ℚ α).Separable := (minpoly.irreducible hα_int).separable
  have hPL_eq : P₀.map (Int.castRingHom L) = (minpoly ℚ α).map (algebraMap ℚ L) := by
    have h1 : P₀.map ((algebraMap ℚ L).comp (Int.castRingHom ℚ)) =
        (minpoly ℚ α).map (algebraMap ℚ L) := by
      rw [← Polynomial.map_map]
      exact congrArg (Polynomial.map (algebraMap ℚ L)) hP₀_rat
    rw [← h1]
    congr 1
  have hPL_splits : (P₀.map (Int.castRingHom L)).Splits :=
    hPL_eq ▸ Polynomial.SplittingField.splits (minpoly ℚ α)
  have hnodup : (P₀.map (Int.castRingHom L)).roots.Nodup :=
    Polynomial.nodup_roots (hPL_eq ▸ hsep.map)
  have hcard : (P₀.map (Int.castRingHom L)).roots.toFinset.card = m := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hPL_splits.natDegree_eq_card_roots, hPL_eq,
      Polynomial.natDegree_map]
  let eqv := (P₀.map (Int.castRingHom L)).roots.toFinset.equivFinOfCardEq hcard
  let z : Fin m → L := fun i => (eqv.symm i).val
  have hz_root : ∀ i, Polynomial.aeval (z i) (minpoly ℚ α) = 0 := fun i => by
    have his : (P₀.map (Int.castRingHom L)).IsRoot (z i) :=
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (eqv.symm i).property)
    rw [Polynomial.IsRoot.def, hPL_eq, Polynomial.eval_map_algebraMap] at his
    exact his
  have hz_int : ∀ i, IsIntegral ℤ (z i) := fun i => by
    refine ⟨P₀, hP₀_mon, ?_⟩
    have his : (P₀.map (Int.castRingHom L)).IsRoot (z i) :=
      Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp (eqv.symm i).property)
    simpa [Polynomial.aeval_def, Polynomial.eval_map,
      RingHom.ext_int (Int.castRingHom L) (algebraMap ℤ L)] using his
  have hprod : P₀.map (Int.castRingHom L) = ∏ i : Fin m, (Polynomial.X - Polynomial.C (z i)) := by
    rw [hPL_splits.eq_prod_roots_of_monic (hP₀_mon.map _)]
    have hms : (P₀.map (Int.castRingHom L)).roots = Finset.univ.val.map z := by
      have hz_inj : Function.Injective z := fun _ _ h => eqv.symm.injective (Subtype.ext h)
      have hs_eq : (P₀.map (Int.castRingHom L)).roots.toFinset = Finset.univ.map ⟨z, hz_inj⟩ := by
        ext x
        simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
        exact ⟨fun hx => ⟨eqv ⟨x, hx⟩, by simp [z]⟩,
          fun ⟨i, hi⟩ => hi ▸ (eqv.symm i).property⟩
      rw [← Multiset.dedup_eq_self.mpr hnodup, ← Multiset.toFinset_val, hs_eq, Finset.map_val]
      rfl
    rw [hms, Multiset.map_map]
    simp [Finset.prod_eq_multiset_prod]
  have hmah : ∀ τ : L →ₐ[ℚ] ℂ,
      ∏ i : Fin m, max 1 ‖τ (z i)‖ = (P₀.map (Int.castRingHom ℂ)).mahlerMeasure := fun τ => by
    have hPC_eq : P₀.map (Int.castRingHom ℂ) =
        ∏ i : Fin m, (Polynomial.X - Polynomial.C (τ (z i))) := by
      have h1 : P₀.map (Int.castRingHom ℂ) = (P₀.map (Int.castRingHom L)).map τ.toRingHom := by
        rw [Polynomial.map_map]
        exact congrArg (fun f => P₀.map f) (RingHom.ext_int _ _)
      rw [h1, hprod, Polynomial.map_prod]
      simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hroots : (P₀.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map fun i => τ (z i) := by
      have hrw : (∏ i : Fin m, (Polynomial.X - Polynomial.C (τ (z i)))) =
          ((Finset.univ.val.map fun i => τ (z i)).map
            fun x => Polynomial.X - Polynomial.C x).prod := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
        rfl
      rw [hPC_eq, hrw, Polynomial.roots_multiset_prod_X_sub_C]
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      (hP₀_mon.map _).leadingCoeff, norm_one, one_mul, hroots, Multiset.map_map]
    simp [Finset.prod_eq_multiset_prod]
  exact ⟨z, fun _ _ h => eqv.symm.injective (Subtype.ext h), hz_root, hz_int, hprod, hmah⟩

private abbrev CSRows (m Kmul r : ℕ) := (Fin m × Fin Kmul) ⊕ (Fin r × Fin m)

private def csRowEquiv (m Kmul r : ℕ) : CSRows m Kmul r ≃ Fin (m * Kmul + r * m) :=
  (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv

private noncomputable def csBasisPoly (P₀ : ℤ[X]) (m Kmul _N : ℕ) (c : Fin _N) : ℤ[X] :=
  if (c : ℕ) < m * Kmul then Polynomial.X ^ (c : ℕ)
  else Polynomial.X ^ ((c : ℕ) - m * Kmul) * P₀ ^ Kmul

private lemma csBasisPoly_monic_natDegree {P₀ : ℤ[X]} (hmon : P₀.Monic) {m : ℕ}
    (hdeg : P₀.natDegree = m) (Kmul N : ℕ) (c : Fin N) :
    (csBasisPoly P₀ m Kmul N c).Monic ∧ (csBasisPoly P₀ m Kmul N c).natDegree = c := by
  unfold csBasisPoly
  split_ifs with hlt
  · exact ⟨Polynomial.monic_X_pow _, Polynomial.natDegree_X_pow _⟩
  · have hPm : (P₀ ^ Kmul).Monic := hmon.pow Kmul
    have hXm : (Polynomial.X ^ ((c : ℕ) - m * Kmul) : ℤ[X]).Monic := Polynomial.monic_X_pow _
    refine ⟨hXm.mul hPm, ?_⟩
    rw [hXm.natDegree_mul' hPm.ne_zero, Polynomial.natDegree_X_pow, hmon.natDegree_pow, hdeg,
      mul_comm Kmul m]
    omega

private lemma det_csBasisCoeff {R : Type*} [CommRing R] [Nontrivial R] {P₀ : ℤ[X]}
    (hmon : P₀.Monic) {m : ℕ} (hdeg : P₀.natDegree = m) (Kmul N : ℕ) :
    (Matrix.of fun i j : Fin N => ((csBasisPoly P₀ m Kmul N j).coeff (i : ℕ) : R)).det = 1 := by
  have hmn := csBasisPoly_monic_natDegree hmon hdeg Kmul N
  have hU_eq : (Matrix.of fun i j : Fin N => ((csBasisPoly P₀ m Kmul N j).coeff (i : ℕ) : R)) =
      Matrix.of fun i j : Fin N =>
        ((csBasisPoly P₀ m Kmul N j).map (Int.castRingHom R)).coeff (i : ℕ) := by
    ext i j
    simp [Polynomial.coeff_map]
  rw [hU_eq]
  exact Matrix.det_matrixOfPolynomials _ (fun j => ((hmn j).1.natDegree_map _).trans (hmn j).2)
    fun j => (hmn j).1.map _

private def csMatrix {L : Type*} [CommRing L] {m Kmul r : ℕ}
    (zInt : Fin m → L) (p : Fin r → ℕ) :
    Matrix (CSRows m Kmul r) (Fin (m * Kmul + r * m)) L :=
  Matrix.of fun row c => match row with
    | Sum.inl (i, t) => ((Nat.choose (c : ℕ) (t : ℕ) : ℤ) : L) * zInt i ^ ((c : ℕ) - (t : ℕ))
    | Sum.inr (j, i) => (zInt i ^ p j) ^ (c : ℕ)

private lemma csMatrix_mul_basis_eq {L : Type*} [Field L] {m Kmul r : ℕ}
    {P₀ : ℤ[X]} (hmon : P₀.Monic) (hdeg : P₀.natDegree = m)
    {z : Fin m → L} (hz_root : ∀ i, Polynomial.aeval (z i) P₀ = 0)
    (zInt : Fin m → NumberField.RingOfIntegers L) (hz_coe : ∀ i, (zInt i : L) = z i)
    (p : Fin r → ℕ) :
    let e := csRowEquiv m Kmul r
    let V := csMatrix zInt p
    let A : Matrix (Fin m × Fin Kmul) (Fin m × Fin Kmul) (NumberField.RingOfIntegers L) :=
      Matrix.of fun row col =>
        ((Nat.choose (finProdFinEquiv col : ℕ) (row.2 : ℕ) : ℤ) : NumberField.RingOfIntegers L) *
          zInt row.1 ^ ((finProdFinEquiv col : ℕ) - (row.2 : ℕ))
    let D : Matrix (Fin r × Fin m) (Fin r × Fin m) (NumberField.RingOfIntegers L) :=
      Matrix.of fun row col =>
        (P₀.map (Int.castRingHom (NumberField.RingOfIntegers L))).eval (zInt row.2 ^ p row.1) ^
          Kmul * (zInt row.2 ^ p row.1) ^ (finProdFinEquiv col : ℕ)
    (V.submatrix id e).det = A.det * D.det := by
  intro e V A D
  let N := m * Kmul + r * m
  let U : Matrix (Fin N) (Fin N) (NumberField.RingOfIntegers L) :=
    Matrix.of fun i j => ((csBasisPoly P₀ m Kmul N j).coeff (i : ℕ) : NumberField.RingOfIntegers L)
  have hU_det : U.det = 1 := det_csBasisCoeff hmon hdeg Kmul N
  have hW_eq : (V * U).submatrix id e = Matrix.fromBlocks A 0
      ((V * U).submatrix Sum.inr (fun s => e (Sum.inl s))) D := by
    have hpoly_sum : ∀ j : Fin N,
        (csBasisPoly P₀ m Kmul N j).map (Int.castRingHom (NumberField.RingOfIntegers L)) =
          ∑ k : Fin N, Polynomial.monomial (k : ℕ) (U k j) := fun j => by
      have hmn := csBasisPoly_monic_natDegree hmon hdeg Kmul N j
      have hdeg_lt : ((csBasisPoly P₀ m Kmul N j).map
          (Int.castRingHom (NumberField.RingOfIntegers L))).natDegree < N :=
        Polynomial.natDegree_map_le.trans_lt (by rw [hmn.2]; exact j.isLt)
      rw [Polynomial.as_sum_range' _ N hdeg_lt, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ => by simp [U, Polynomial.coeff_map]
    have hVU_inl : ∀ i t j, (V * U) (Sum.inl (i, t)) j =
        (Polynomial.hasseDeriv (t : ℕ) ((csBasisPoly P₀ m Kmul N j).map
          (Int.castRingHom (NumberField.RingOfIntegers L)))).eval (zInt i) := fun i t j => by
      rw [Matrix.mul_apply, hpoly_sum j, map_sum, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ => by
        simp [V, csMatrix, Polynomial.hasseDeriv_monomial]
        ring
    have hVU_inr : ∀ jj ii j, (V * U) (Sum.inr (jj, ii)) j =
        ((csBasisPoly P₀ m Kmul N j).map
          (Int.castRingHom (NumberField.RingOfIntegers L))).eval (zInt ii ^ p jj) :=
        fun jj ii j => by
      rw [Matrix.mul_apply, hpoly_sum j, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun k _ => by
        simp [V, csMatrix, mul_comm (U k j)]
    ext row col
    rcases row with ⟨i, t⟩ | ⟨jj, ii⟩ <;> rcases col with col' | col''
    · have hlt : (e (Sum.inl col') : ℕ) < m * Kmul := by
        simp only [e, csRowEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          finSumFinEquiv_apply_left, Fin.val_castAdd]
        exact (finProdFinEquiv col').isLt
      have hG : csBasisPoly P₀ m Kmul N (e (Sum.inl col')) =
          Polynomial.X ^ (finProdFinEquiv col' : ℕ) := by
        rw [csBasisPoly, ite_eq_left_iff.mpr fun h => absurd hlt h]
        simp only [e, csRowEquiv, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          finSumFinEquiv_apply_left, Fin.val_castAdd]
      simp [Matrix.submatrix_apply, hVU_inl, hG, ← Polynomial.monomial_one_right_eq_X_pow,
        Polynomial.hasseDeriv_monomial, A]
    · have he_eq : (e (Sum.inr col'') : ℕ) = m * Kmul + (finProdFinEquiv col'' : ℕ) := by
        simp [e, csRowEquiv, finSumFinEquiv_apply_right]
      have hG : csBasisPoly P₀ m Kmul N (e (Sum.inr col'')) =
          Polynomial.X ^ (finProdFinEquiv col'' : ℕ) * P₀ ^ Kmul := by
        simp [csBasisPoly, he_eq]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        hVU_inl, hG]
      let alg := algebraMap (NumberField.RingOfIntegers L) L
      have hdvd_L : (Polynomial.X - Polynomial.C (z i)) ^ Kmul ∣
          (Polynomial.X ^ (finProdFinEquiv col'' : ℕ) * (P₀.map (Int.castRingHom L)) ^ Kmul) :=
        dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map]
          simpa [Polynomial.aeval_def] using hz_root i) Kmul) _
      have htaylor : (Polynomial.taylor (z i) (Polynomial.X ^ (finProdFinEquiv col'' : ℕ) *
            (P₀.map (Int.castRingHom L)) ^ Kmul)).coeff (t : ℕ) = 0 := by
        have hmap := map_dvd (Polynomial.taylorEquiv (z i)).toRingHom hdvd_L
        rw [map_pow] at hmap
        change (Polynomial.taylor (z i) (Polynomial.X - Polynomial.C (z i))) ^ Kmul ∣
          Polynomial.taylor (z i) _ at hmap
        rw [Polynomial.taylor_X_sub_C] at hmap
        exact (Polynomial.X_pow_dvd_iff.mp hmap) (t : ℕ) t.isLt
      rw [Polynomial.taylor_coeff] at htaylor
      change alg ((Polynomial.hasseDeriv (t : ℕ) _).eval (zInt i)) = 0
      have hhom : alg.comp (Int.castRingHom (NumberField.RingOfIntegers L)) = Int.castRingHom L :=
        RingHom.ext_int _ _
      rwa [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map,
        ← Polynomial.hasseDeriv_map, Polynomial.map_map, hhom, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_pow,
        show alg (zInt i) = z i from hz_coe i]
    · rfl
    · have he_eq : (e (Sum.inr col'') : ℕ) = m * Kmul + (finProdFinEquiv col'' : ℕ) := by
        simp [e, csRowEquiv, finSumFinEquiv_apply_right]
      have hG : csBasisPoly P₀ m Kmul N (e (Sum.inr col'')) =
          Polynomial.X ^ (finProdFinEquiv col'' : ℕ) * P₀ ^ Kmul := by
        simp [csBasisPoly, he_eq]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂, hVU_inr, hG,
        Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, D, Matrix.of_apply, mul_comm]
  have hsub_eq : (V * U).submatrix id e = V.submatrix id e * U.submatrix e e :=
    (Matrix.submatrix_mul_equiv V U id e e).symm
  have hU_sub : (U.submatrix e e).det = 1 :=
    (Matrix.det_reindex_self e.symm U).trans hU_det
  rw [show (V.submatrix id e).det = ((V * U).submatrix id e).det by
    rw [hsub_eq, Matrix.det_mul, hU_sub, mul_one], hW_eq, Matrix.det_fromBlocks_zero₁₂]

private lemma algebraMap_eval_map_eq_aeval {K L : Type*} [Field K] [CharZero K] [Field L]
    [NumberField L] {α : K} {P₀ : ℤ[X]} (hP₀_rat : P₀.map (Int.castRingHom ℚ) = minpoly ℚ α)
    (w : NumberField.RingOfIntegers L) :
    algebraMap (NumberField.RingOfIntegers L) L
      ((P₀.map (Int.castRingHom (NumberField.RingOfIntegers L))).eval w) =
      Polynomial.aeval (w : L) (minpoly ℚ α) := by
  have h2 : (P₀.map (Int.castRingHom (NumberField.RingOfIntegers L))).map
      (algebraMap (NumberField.RingOfIntegers L) L) = (minpoly ℚ α).map (algebraMap ℚ L) := by
    rw [Polynomial.map_map, show (algebraMap (NumberField.RingOfIntegers L) L).comp
      (Int.castRingHom _) = (algebraMap ℚ L).comp (Int.castRingHom ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map, hP₀_rat]
  rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map, h2,
    Polynomial.eval_map_algebraMap]

private lemma csMatrix_det_dvd_and_ne_zero {K : Type*} [Field K] [CharZero K]
    {α : K} (hα_int : IsIntegral ℚ α) (hα0 : α ≠ 0) (hnt : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {P₀ : ℤ[X]} (hmon : P₀.Monic) (hP₀_rat : P₀.map (Int.castRingHom ℚ) = minpoly ℚ α)
    (hdeg : P₀.natDegree = (minpoly ℚ α).natDegree)
    {L : Type*} [Field L] [NumberField L] {z : Fin (minpoly ℚ α).natDegree → L}
    (hz_inj : Function.Injective z)
    (hz_root : ∀ i, Polynomial.aeval (z i) (minpoly ℚ α) = 0)
    (zInt : Fin (minpoly ℚ α).natDegree → NumberField.RingOfIntegers L)
    (hz_coe : ∀ i, (zInt i : L) = z i)
    {r Kmul : ℕ} (hK : 1 ≤ Kmul) {p : Fin r → ℕ}
    (hp_inj : Function.Injective p) (hp_prime : ∀ j, (p j).Prime)
    (hp_adjoin : ∀ j, IntermediateField.adjoin ℚ ({α ^ p j} : Set K) =
      IntermediateField.adjoin ℚ ({α} : Set K)) :
    let m := (minpoly ℚ α).natDegree
    let V := csMatrix (Kmul := Kmul) zInt p
    let V_sq := V.submatrix id (csRowEquiv m Kmul r)
    ((∏ j : Fin r, (p j : NumberField.RingOfIntegers L) ^ (Kmul * m)) ∣ V_sq.det) ∧
      V_sq.det ≠ 0 := by
  intro m V V_sq
  have hz_P₀ : ∀ i, Polynomial.aeval (z i) P₀ = 0 := fun i => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hmap : P₀.map (algebraMap ℤ L) = (minpoly ℚ α).map (algebraMap ℚ L) := by
      rw [← hP₀_rat, Polynomial.map_map]
      exact congrArg (fun f => P₀.map f) (RingHom.ext_int _ _)
    rw [hmap, Polynomial.eval_map_algebraMap]
    exact hz_root i
  have hdecomp := csMatrix_mul_basis_eq (Kmul := Kmul) hmon hdeg hz_P₀ zInt hz_coe p
  let A : Matrix (Fin m × Fin Kmul) (Fin m × Fin Kmul) (NumberField.RingOfIntegers L) :=
    Matrix.of fun row col =>
      ((Nat.choose (finProdFinEquiv col : ℕ) (row.2 : ℕ) : ℤ) : NumberField.RingOfIntegers L) *
        zInt row.1 ^ ((finProdFinEquiv col : ℕ) - (row.2 : ℕ))
  let D : Matrix (Fin r × Fin m) (Fin r × Fin m) (NumberField.RingOfIntegers L) :=
    Matrix.of fun row col =>
      (P₀.map (Int.castRingHom (NumberField.RingOfIntegers L))).eval (zInt row.2 ^ p row.1) ^
        Kmul * (zInt row.2 ^ p row.1) ^ (finProdFinEquiv col : ℕ)
  have hdecomp' : V_sq.det = A.det * D.det := hdecomp
  have hA_ne : A.det ≠ 0 := fun h0 => by
    have h0L : algebraMap (NumberField.RingOfIntegers L) L A.det = 0 := by rw [h0, map_zero]
    rw [RingHom.map_det] at h0L
    have hAL : (algebraMap (NumberField.RingOfIntegers L) L).mapMatrix A = Matrix.of fun row col =>
        (Polynomial.hasseDeriv (row.2 : ℕ)
          (Polynomial.X ^ (finProdFinEquiv col : ℕ) : L[X])).eval (z row.1) := by
      ext row col
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, A, Matrix.of_apply, map_mul,
        map_pow, ← Polynomial.monomial_one_right_eq_X_pow,
        Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, one_mul, mul_comm]
      rw [show algebraMap (NumberField.RingOfIntegers L) L (zInt row.1) = z row.1 from hz_coe row.1,
        map_intCast, Int.cast_natCast]
    exact confluent_vandermonde_det_ne_zero hz_inj hK (hAL ▸ h0L)
  let vD : Fin r × Fin m → NumberField.RingOfIntegers L := fun row =>
    (P₀.map (Int.castRingHom (NumberField.RingOfIntegers L))).eval (zInt row.2 ^ p row.1) ^ Kmul
  let D₀ : Matrix (Fin r × Fin m) (Fin r × Fin m) (NumberField.RingOfIntegers L) :=
    Matrix.of fun row col => (zInt row.2 ^ p row.1) ^ (finProdFinEquiv col : ℕ)
  have hD_det : D.det = (∏ row : Fin r × Fin m, vD row) * D₀.det :=
    Matrix.det_mul_column vD D₀
  have hdvd_prod : (∏ j : Fin r, (p j : NumberField.RingOfIntegers L) ^ (Kmul * m)) ∣
      ∏ row : Fin r × Fin m, vD row := by
    have h1 : (∏ row : Fin r × Fin m, (p row.1 : NumberField.RingOfIntegers L) ^ Kmul) ∣
        ∏ row : Fin r × Fin m, vD row :=
      Finset.prod_dvd_prod_of_dvd _ _ fun row _ =>
        pow_dvd_pow_of_dvd (prime_dvd_eval_pow (z := zInt row.2)
          (by rw [hz_coe]; exact hz_P₀ row.2) (hp_prime row.1)) Kmul
    have h2 : (∏ row : Fin r × Fin m, (p row.1 : NumberField.RingOfIntegers L) ^ Kmul) =
        ∏ j : Fin r, (p j : NumberField.RingOfIntegers L) ^ (Kmul * m) := by
      rw [Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    exact h2 ▸ h1
  have hvD_ne : ∀ row : Fin r × Fin m, (vD row : L) ≠ 0 := fun row => by
    change algebraMap (NumberField.RingOfIntegers L) L (_ ^ Kmul) ≠ 0
    rw [map_pow, algebraMap_eval_map_eq_aeval hP₀_rat]
    refine pow_ne_zero _ fun h0 => root_pow_prime_ne_root hα_int hα0 hnt (hp_prime row.1).two_le
      (hz_root row.2) (by simpa [hz_coe] using h0) rfl
  have hD₀_ne : (D₀.det : L) ≠ 0 := by
    have hre : (algebraMap (NumberField.RingOfIntegers L) L).mapMatrix D₀ =
        (Matrix.vandermonde fun k : Fin (r * m) =>
          z (finProdFinEquiv.symm k).2 ^ p (finProdFinEquiv.symm k).1).reindex
            finProdFinEquiv.symm finProdFinEquiv.symm := by
      ext row col
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, D₀, Matrix.of_apply, map_pow,
        Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vandermonde, Equiv.symm_symm,
        Equiv.symm_apply_apply]
      rw [show algebraMap (NumberField.RingOfIntegers L) L (zInt row.2) = z row.2 from hz_coe row.2]
    have hmap : algebraMap (NumberField.RingOfIntegers L) L D₀.det =
        (Matrix.vandermonde fun k : Fin (r * m) =>
          z (finProdFinEquiv.symm k).2 ^ p (finProdFinEquiv.symm k).1).det := by
      rw [RingHom.map_det, hre, Matrix.det_reindex_self]
    change algebraMap (NumberField.RingOfIntegers L) L D₀.det ≠ 0
    rw [hmap, Matrix.det_vandermonde_ne_zero_iff]
    intro k₁ k₂ heq
    by_contra hne
    by_cases hj : (finProdFinEquiv.symm k₁).1 = (finProdFinEquiv.symm k₂).1
    · exact hne (finProdFinEquiv.symm.injective (Prod.ext hj (hz_inj
        (root_pow_inj_of_adjoin_eq hα_int (hp_adjoin (finProdFinEquiv.symm k₂).1)
          (hz_root _) (hz_root _) (by dsimp only at heq; rw [hj] at heq; exact heq)))))
    · exact root_pow_distinct_primes_ne hα_int hα0 hnt (fun h => hj (hp_inj h))
        (hz_root _) (hz_root _) heq
  have hD_ne : D.det ≠ 0 := fun h0 => by
    have h0L := congrArg (algebraMap (NumberField.RingOfIntegers L) L) h0
    rw [map_zero, hD_det, map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at h0L
    exact h0L.elim (fun ⟨row, _, hrow⟩ => hvD_ne row hrow) hD₀_ne
  exact ⟨hdecomp' ▸ dvd_mul_of_dvd_right (hD_det ▸ dvd_mul_of_dvd_left hdvd_prod _) _,
    hdecomp' ▸ mul_ne_zero hA_ne hD_ne⟩

private lemma csMatrix_galois_norm_le {K L : Type*} [Field K] [CharZero K] [Field L]
    [NumberField L] [IsGalois ℚ L] {α : K}
    {P₀ : ℤ[X]} (hP₀_rat : P₀.map (Int.castRingHom ℚ) = minpoly ℚ α)
    {z : Fin (minpoly ℚ α).natDegree → L}
    (hz_inj : Function.Injective z) (hz_root : ∀ i, Polynomial.aeval (z i) (minpoly ℚ α) = 0)
    (hprod : P₀.map (Int.castRingHom L) =
      ∏ i : Fin (minpoly ℚ α).natDegree, (Polynomial.X - Polynomial.C (z i)))
    (zInt : Fin (minpoly ℚ α).natDegree → NumberField.RingOfIntegers L)
    (hz_coe : ∀ i, (zInt i : L) = z i)
    {r Kmul : ℕ} {p : Fin r → ℕ}
    (hdvd : (∏ j : Fin r, (p j : NumberField.RingOfIntegers L) ^ (Kmul * (minpoly ℚ α).natDegree)) ∣
      ((csMatrix (Kmul := Kmul) zInt p).submatrix id
        (csRowEquiv (minpoly ℚ α).natDegree Kmul r)).det)
    (hne : ((csMatrix (Kmul := Kmul) zInt p).submatrix id
        (csRowEquiv (minpoly ℚ α).natDegree Kmul r)).det ≠ 0)
    (τ : L →ₐ[ℚ] ℂ) :
    (∏ j : Fin r, (p j : ℝ) ^ (Kmul * (minpoly ℚ α).natDegree)) ≤
      ‖τ ((((csMatrix (Kmul := Kmul) zInt p).submatrix id
        (csRowEquiv (minpoly ℚ α).natDegree Kmul r)).det : NumberField.RingOfIntegers L) : L)‖ := by
  let m := (minpoly ℚ α).natDegree
  let V_sq := (csMatrix (Kmul := Kmul) zInt p).submatrix id (csRowEquiv m Kmul r)
  let P_prod : ℕ := ∏ j : Fin r, (p j) ^ (Kmul * m)
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_ne : (Q : L) ≠ 0 := fun h0 => hne (Subtype.ext (by
    change algebraMap (NumberField.RingOfIntegers L) L V_sq.det = 0
    rw [hQ, map_mul, show algebraMap (NumberField.RingOfIntegers L) L Q = (Q : L) from rfl, h0,
      mul_zero]))
  have hσ_sign : ∀ σ : L ≃ₐ[ℚ] L,
      ∃ ε : ℤ, ε ^ 2 = 1 ∧ σ (V_sq.det : L) = (ε : L) * (V_sq.det : L) := fun σ => by
    have hmap_root : ∀ i : Fin m, ∃ i' : Fin m, σ (z i) = z i' := fun i => by
      have h1 : (P₀.map (Int.castRingHom L)).eval (z i) = 0 := by
        have hPL : P₀.map (Int.castRingHom L) = (minpoly ℚ α).map (algebraMap ℚ L) := by
          rw [← hP₀_rat, Polynomial.map_map]
          exact congrArg (fun f => P₀.map f) (RingHom.ext_int _ _)
        rw [hPL, Polynomial.eval_map_algebraMap]
        exact hz_root i
      have heval : (P₀.map (Int.castRingHom L)).eval (σ (z i)) = 0 := by
        have hmap : P₀.map (Int.castRingHom L) = (P₀.map (Int.castRingHom L)).map σ.toRingHom := by
          rw [Polynomial.map_map]
          exact congrArg (fun f => P₀.map f) (RingHom.ext_int _ _)
        have hhe := Polynomial.hom_eval₂ (P₀.map (Int.castRingHom L)) (RingHom.id L)
          σ.toRingHom (z i)
        simp only [RingHom.comp_id, Polynomial.eval₂_id] at hhe
        conv_lhs => rw [hmap]
        rw [Polynomial.eval_map]
        change (P₀.map (Int.castRingHom L)).eval₂ σ.toRingHom (σ.toRingHom (z i)) = 0
        rw [← hhe, h1, map_zero]
      rw [hprod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
      obtain ⟨i', _, hi'⟩ := heval
      exact ⟨i', sub_eq_zero.mp (by simpa using hi')⟩
    choose f hf using hmap_root
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp
      fun i₁ i₂ h => hz_inj (σ.injective (by rw [hf i₁, hf i₂, h])))
    let rowPerm : Equiv.Perm (CSRows m Kmul r) :=
      Equiv.sumCongr (Equiv.prodCongr π (Equiv.refl _)) (Equiv.prodCongr (Equiv.refl _) π)
    have hV_map : σ.toRingHom.mapMatrix (V_sq.map (algebraMap (NumberField.RingOfIntegers L) L)) =
        (V_sq.map (algebraMap (NumberField.RingOfIntegers L) L)).submatrix rowPerm id := by
      ext row col
      rcases row with ⟨i, t⟩ | ⟨j, i⟩ <;>
        simp [V_sq, csMatrix, rowPerm, π, hf, hz_coe, map_mul, map_pow]
    have hdet_σ : σ (V_sq.det : L) = (Equiv.Perm.sign rowPerm : L) * (V_sq.det : L) := by
      have h1 : σ (V_sq.det : L) =
          (σ.toRingHom.mapMatrix (V_sq.map (algebraMap (NumberField.RingOfIntegers L) L))).det := by
        change σ.toRingHom (algebraMap (NumberField.RingOfIntegers L) L V_sq.det) = _
        rw [RingHom.map_det, RingHom.map_det]
        rfl
      rw [h1, hV_map, Matrix.det_permute rowPerm _,
        show (V_sq.map (algebraMap (NumberField.RingOfIntegers L) L)).det =
          (algebraMap (NumberField.RingOfIntegers L) L) V_sq.det from
            (RingHom.map_det _ V_sq).symm]
    exact ⟨(Equiv.Perm.sign rowPerm : ℤ),
      congrArg Units.val (Int.units_sq (Equiv.Perm.sign rowPerm)), hdet_σ⟩
  have hnorm_det : |(Algebra.norm ℚ (V_sq.det : L) : ℝ)| =
      ‖τ (V_sq.det : L)‖ ^ Module.finrank ℚ L := by
    have hτ := congrArg (fun x : L => ‖τ x‖) (Algebra.norm_eq_prod_automorphisms ℚ (V_sq.det : L))
    have hτ_lhs : ‖τ (algebraMap ℚ L (Algebra.norm ℚ (V_sq.det : L)))‖ =
        |(Algebra.norm ℚ (V_sq.det : L) : ℝ)| := by
      rw [AlgHom.commutes, show algebraMap ℚ ℂ (Algebra.norm ℚ (V_sq.det : L)) =
        (((Algebra.norm ℚ (V_sq.det : L) : ℚ) : ℝ) : ℂ) from (Complex.ofReal_ratCast _).symm,
        Complex.norm_real, Real.norm_eq_abs]
    have heach : ∀ σ : L ≃ₐ[ℚ] L, ‖τ (σ (V_sq.det : L))‖ = ‖τ (V_sq.det : L)‖ := fun σ => by
      obtain ⟨ε, hε, hσ⟩ := hσ_sign σ
      rcases sq_eq_one_iff.mp hε with rfl | rfl <;> simp [hσ]
    rw [map_prod, norm_prod, Finset.prod_congr rfl fun σ _ => heach σ, Finset.prod_const,
      Finset.card_univ, Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank ℚ L)] at hτ
    linarith [hτ_lhs, hτ]
  have hP_norm : (P_prod : ℝ) ^ Module.finrank ℚ L ≤
      |(Algebra.norm ℚ (V_sq.det : L) : ℝ)| := by
    have hP_eq : (∏ j : Fin r, (p j : NumberField.RingOfIntegers L) ^ (Kmul * m)) =
        (P_prod : NumberField.RingOfIntegers L) := by simp [P_prod]
    have hV_L : (V_sq.det : L) = algebraMap ℚ L (P_prod : ℚ) * (Q : L) := by
      rw [hP_eq] at hQ
      change algebraMap (NumberField.RingOfIntegers L) L V_sq.det = _
      rw [hQ, map_mul]
      simp [P_prod]
    have hQ_int_ne : Algebra.norm ℤ Q ≠ 0 := fun h0 => hQ_ne ((Algebra.norm_eq_zero_iff (S := L)).mp
      (by rw [← Algebra.coe_norm_int, h0, Int.cast_zero]))
    have h1_le : (1 : ℝ) ≤ |(Algebra.norm ℚ (Q : L) : ℝ)| := by
      rw [← Algebra.coe_norm_int]
      exact_mod_cast Int.one_le_abs hQ_int_ne
    rw [hV_L, map_mul, Algebra.norm_algebraMap]
    push_cast [abs_mul]
    rw [abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) _) h1_le
  simpa [P_prod] using le_of_pow_le_pow_left₀ Module.finrank_pos.ne' (norm_nonneg _)
    (hP_norm.trans_eq hnorm_det)

private lemma prod_sum_norm_sq_le {ι : Type*} [Fintype ι] {N : ℕ} (f : ι → Fin N → ℂ)
    (B : ι → ℝ) (hB : ∀ i c, ‖f i c‖ ≤ B i) :
    ∏ i, ∑ c, ‖f i c‖ ^ 2 ≤ ∏ i, ((N : ℝ) * B i ^ 2) := by
  refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) fun i _ => ?_
  calc ∑ c, ‖f i c‖ ^ 2 ≤ ∑ _c : Fin N, B i ^ 2 :=
        Finset.sum_le_sum fun c _ => pow_le_pow_left₀ (norm_nonneg _) (hB i c) 2
    _ = (N : ℝ) * B i ^ 2 := by simp

private lemma prod_hasse_row_bound {m Kmul N : ℕ} (hK : 1 ≤ Kmul) (M : Fin m → ℝ) {H : ℝ}
    (hM : ∏ i, (M i ^ N) ^ 2 = H ^ (2 * m * N)) :
    ∏ row : Fin m × Fin Kmul,
        ((N : ℝ) * (((N : ℝ) ^ (row.2 : ℕ) / (Nat.factorial row.2 : ℝ)) * M row.1 ^ N) ^ 2) =
      (N : ℝ) ^ (m * Kmul ^ 2) * (∏ t ∈ Finset.range Kmul, (Nat.factorial t : ℝ)) ^ (-2 * (m : ℤ)) *
        H ^ (2 * m * N * Kmul) := by
  rw [Fintype.prod_prod_type]
  dsimp only
  simp_rw [mul_pow, div_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hNp : ∏ t : Fin Kmul, ((N : ℝ) ^ (t : ℕ)) ^ 2 = (N : ℝ) ^ (Kmul * (Kmul - 1)) := by
    simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [Fin.sum_univ_eq_sum_range (fun t => t * 2), ← Finset.sum_mul, Finset.sum_range_id,
      Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self Kmul)]
  have hfac : (∏ t : Fin Kmul, ((Nat.factorial t : ℝ) ^ 2)⁻¹) =
      (∏ t ∈ Finset.range Kmul, (Nat.factorial t : ℝ)) ^ (-2 : ℤ) := by
    rw [Finset.prod_inv_distrib, Finset.prod_pow,
      Fin.prod_univ_eq_prod_range (fun t => (Nat.factorial t : ℝ)),
      ← zpow_ofNat _ 2, ← zpow_neg]
  have hN_all : ((N : ℝ) ^ Kmul * (∏ t : Fin Kmul, ((N : ℝ) ^ (t : ℕ)) ^ 2 /
      (Nat.factorial t : ℝ) ^ 2)) ^ m = (N : ℝ) ^ (m * Kmul ^ 2) *
        (∏ t ∈ Finset.range Kmul, (Nat.factorial t : ℝ)) ^ (-2 * (m : ℤ)) := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib]
    rw [hNp, hfac, mul_pow, mul_pow, ← pow_mul, ← pow_mul, zpow_mul, ← mul_assoc, ← pow_add,
      show Kmul * m + Kmul * (Kmul - 1) * m = m * Kmul ^ 2 by zify [hK]; ring, zpow_natCast]
  rw [← mul_assoc, ← mul_pow, hN_all, Finset.prod_pow, hM, ← pow_mul]

private lemma log_ineq_of_prod_pow_le {m Kmul r N : ℕ} {p : Fin r → ℕ} {H : ℝ}
    (hp_pos : ∀ j, 0 < p j) (hm1 : 1 ≤ m) (hK : 1 ≤ Kmul)
    (hN_eq : (N : ℝ) = m * ((Kmul : ℝ) + r)) (hH : 0 < H)
    (hsq_le : (∏ j : Fin r, (p j : ℝ) ^ (2 * Kmul * m)) ≤
      (N : ℝ) ^ (m * (Kmul ^ 2 + r)) *
        (∏ t ∈ Finset.range Kmul, (Nat.factorial t : ℝ)) ^ (-2 * (m : ℤ)) *
        H ^ (2 * m * N * (Kmul + ∑ j : Fin r, p j))) :
    (Kmul : ℝ) * ∑ j : Fin r, Real.log (p j : ℝ) +
      ∑ t ∈ Finset.range Kmul, Real.log (Nat.factorial t : ℝ) -
      (1 / 2 : ℝ) * ((Kmul : ℝ) ^ 2 + r) * Real.log (m * ((Kmul : ℝ) + r)) ≤
      (m : ℝ) * ((Kmul : ℝ) + r) * ((Kmul : ℝ) + ∑ j : Fin r, (p j : ℝ)) * Real.log H := by
  have hN_pos : (0 : ℝ) < N := by
    rw [hN_eq]
    have : (1 : ℝ) ≤ Kmul := by exact_mod_cast hK
    exact mul_pos (by exact_mod_cast hm1) (by positivity)
  have hlog :=
    Real.log_le_log (Finset.prod_pos fun j _ => pow_pos (by exact_mod_cast hp_pos j) _) hsq_le
  rw [Real.log_prod fun j _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp_pos j).ne'),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_zpow, Real.log_pow,
    Real.log_prod fun t _ => Nat.cast_ne_zero.mpr (Nat.factorial_pos t).ne'] at hlog
  simp_rw [Real.log_pow] at hlog
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h_scaled : (2 * m : ℝ) * ((Kmul : ℝ) * ∑ j : Fin r, Real.log (p j : ℝ) +
      ∑ t ∈ Finset.range Kmul, Real.log (Nat.factorial t : ℝ) -
      (1 / 2 : ℝ) * ((Kmul : ℝ) ^ 2 + r) * Real.log (m * ((Kmul : ℝ) + r))) ≤
      (2 * m : ℝ) * ((m : ℝ) * ((Kmul : ℝ) + r) * ((Kmul : ℝ) + ∑ j : Fin r, (p j : ℝ)) *
        Real.log H) := by
    rw [← hN_eq]
    push_cast at hlog
    rw [← Finset.mul_sum] at hlog
    linarith
  exact le_of_mul_le_mul_left h_scaled (by positivity)

private lemma csMatrix_hadamard_ineq {K L : Type*} [Field K] [CharZero K] [Field L]
    [NumberField L] {α : K} {z : Fin (minpoly ℚ α).natDegree → L}
    (zInt : Fin (minpoly ℚ α).natDegree → NumberField.RingOfIntegers L)
    (hz_coe : ∀ i, (zInt i : L) = z i) (τ : L →ₐ[ℚ] ℂ)
    (hM : ∏ i : Fin (minpoly ℚ α).natDegree, max 1 ‖τ (z i)‖ =
      NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree)
    {r Kmul : ℕ} (hK : 1 ≤ Kmul) (hm1 : 1 ≤ (minpoly ℚ α).natDegree)
    {p : Fin r → ℕ} (hp_pos : ∀ j, 0 < p j)
    (hnorm : (∏ j : Fin r, (p j : ℝ) ^ (Kmul * (minpoly ℚ α).natDegree)) ≤
      ‖τ ((((csMatrix (Kmul := Kmul) zInt p).submatrix id
        (csRowEquiv (minpoly ℚ α).natDegree Kmul r)).det : NumberField.RingOfIntegers L) : L)‖) :
    (Kmul : ℝ) * ∑ j : Fin r, Real.log (p j : ℝ) +
      ∑ t ∈ Finset.range Kmul, Real.log (Nat.factorial t : ℝ) -
      (1 / 2 : ℝ) * ((Kmul : ℝ) ^ 2 + r) *
        Real.log ((minpoly ℚ α).natDegree * ((Kmul : ℝ) + r)) ≤
      ((minpoly ℚ α).natDegree : ℝ) * ((Kmul : ℝ) + r) * ((Kmul : ℝ) + ∑ j : Fin r, (p j : ℝ)) *
        NumberField.absLogHeight₁ α := by
  let m := (minpoly ℚ α).natDegree
  let N := m * Kmul + r * m
  let e := csRowEquiv m Kmul r
  let V := csMatrix (Kmul := Kmul) zInt p
  let V_fin : Matrix (Fin N) (Fin N) ℂ :=
    (V.submatrix e.symm id).map (τ.toRingHom.comp (algebraMap (NumberField.RingOfIntegers L) L))
  have hdet_eq : ‖V_fin.det‖ =
      ‖τ ((((V.submatrix id e).det : NumberField.RingOfIntegers L) : L))‖ := by
    have hre : V.submatrix e.symm id = (V.submatrix id e).reindex e e := by
      ext i j
      simp
    have h1 : (V.submatrix id e).det = (V.submatrix e.symm id).det := by
      rw [hre, Matrix.det_reindex_self]
    have h2 : V_fin.det = τ ((algebraMap (NumberField.RingOfIntegers L) L)
        (V.submatrix e.symm id).det) := by
      change ((τ.toRingHom.comp (algebraMap (NumberField.RingOfIntegers L) L)).mapMatrix
        (V.submatrix e.symm id)).det = _
      rw [← RingHom.map_det]
      rfl
    rw [h2, ← h1]
  have hN_pos : 0 < N := Nat.add_pos_left (Nat.mul_pos hm1 hK) _
  have hM_eq : ∏ i : Fin m, max 1 ‖τ (z i)‖ = NumberField.absMulHeight₁ α ^ m := hM
  have hM_pos : 0 < NumberField.absMulHeight₁ α :=
    WeilHeightAndMahlerMeasure.absMulHeight₁_pos α
  have hM_prod : ∏ i : Fin m, ((max 1 ‖τ (z i)‖) ^ N) ^ 2 =
      NumberField.absMulHeight₁ α ^ (2 * m * N) := by
    simp_rw [← pow_mul, Finset.prod_pow, hM_eq, ← pow_mul]
    congr 1
    ring
  have hblk1 : ∏ row : Fin m × Fin Kmul, ∑ c : Fin N, ‖V_fin (e (Sum.inl row)) c‖ ^ 2 ≤
      (N : ℝ) ^ (m * Kmul ^ 2) * (∏ t ∈ Finset.range Kmul, (Nat.factorial t : ℝ)) ^ (-2 * (m : ℤ)) *
        NumberField.absMulHeight₁ α ^ (2 * m * N * Kmul) := by
    refine (prod_sum_norm_sq_le (fun row => V_fin (e (Sum.inl row))) (fun row =>
      ((N : ℝ) ^ (row.2 : ℕ) / (Nat.factorial row.2 : ℝ)) * (max 1 ‖τ (z row.1)‖) ^ N)
      fun ⟨i, t⟩ c => ?_).trans_eq ?_
    · have hv : V_fin (e (Sum.inl (i, t))) c =
          ((Nat.choose (c : ℕ) (t : ℕ) : ℤ) : ℂ) * τ (z i) ^ ((c : ℕ) - (t : ℕ)) := by
        simp [V_fin, V, csMatrix, hz_coe, map_mul, map_pow]
      rw [hv]
      exact hasseDeriv_X_pow_eval_norm_le c.isLt (τ (z i))
    exact prod_hasse_row_bound hK (fun i => max 1 ‖τ (z i)‖) hM_prod
  have hblk2 : ∏ row : Fin r × Fin m, ∑ c : Fin N, ‖V_fin (e (Sum.inr row)) c‖ ^ 2 ≤
      (N : ℝ) ^ (r * m) * NumberField.absMulHeight₁ α ^ (2 * m * N * ∑ j : Fin r, p j) := by
    refine (prod_sum_norm_sq_le (fun row => V_fin (e (Sum.inr row)))
      (fun row => (max 1 ‖τ (z row.2)‖) ^ (p row.1 * N)) fun ⟨j, i⟩ c => ?_).trans_eq ?_
    · have hv : V_fin (e (Sum.inr (j, i))) c = (τ (z i) ^ p j) ^ (c : ℕ) := by
        simp [V_fin, V, csMatrix, hz_coe, map_pow]
      rw [hv, norm_pow, norm_pow, ← pow_mul]
      exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (Nat.mul_le_mul_left _ c.isLt.le))
    rw [Fintype.prod_prod_type]
    dsimp only
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, Finset.prod_pow, hM_eq, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [mul_comm r m]
    congr 1
    rw [Finset.sum_congr rfl fun j _ =>
      show m * (p j * N * 2) = 2 * m * N * p j from by ring, ← Finset.mul_sum]
  have hsq_le : (∏ j : Fin r, (p j : ℝ) ^ (2 * Kmul * m)) ≤
      (N : ℝ) ^ (m * (Kmul ^ 2 + r)) *
        (∏ t ∈ Finset.range Kmul, (Nat.factorial t : ℝ)) ^ (-2 * (m : ℤ)) *
        NumberField.absMulHeight₁ α ^ (2 * m * N * (Kmul + ∑ j : Fin r, p j)) := by
    have hnorm_sq : (∏ j : Fin r, (p j : ℝ) ^ (2 * Kmul * m)) ≤ ‖V_fin.det‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) (hdet_eq ▸ hnorm) 2
      rw [← Finset.prod_pow] at h1
      exact (Finset.prod_congr rfl fun j _ => by
        rw [← pow_mul, show Kmul * m * 2 = 2 * Kmul * m by ring]).trans_le h1
    have hprod_split : ∏ r_idx : Fin N, ∑ c : Fin N, ‖V_fin r_idx c‖ ^ 2 =
        (∏ row : Fin m × Fin Kmul, ∑ c : Fin N, ‖V_fin (e (Sum.inl row)) c‖ ^ 2) *
          (∏ row : Fin r × Fin m, ∑ c : Fin N, ‖V_fin (e (Sum.inr row)) c‖ ^ 2) := by
      rw [← Fintype.prod_equiv e (fun row => ∑ c : Fin N, ‖V_fin (e row) c‖ ^ 2) _ fun _ => rfl,
        Fintype.prod_sum_type]
    have hcomb : ((N : ℝ) ^ (m * Kmul ^ 2) *
          (∏ t ∈ Finset.range Kmul, (Nat.factorial t : ℝ)) ^ (-2 * (m : ℤ)) *
          NumberField.absMulHeight₁ α ^ (2 * m * N * Kmul)) *
        ((N : ℝ) ^ (r * m) * NumberField.absMulHeight₁ α ^ (2 * m * N * ∑ j : Fin r, p j)) =
        (N : ℝ) ^ (m * (Kmul ^ 2 + r)) *
          (∏ t ∈ Finset.range Kmul, (Nat.factorial t : ℝ)) ^ (-2 * (m : ℤ)) *
          NumberField.absMulHeight₁ α ^ (2 * m * N * (Kmul + ∑ j : Fin r, p j)) := by
      ring
    exact hnorm_sq.trans ((Matrix.hadamard_det_sq_le V_fin).trans
      (hprod_split ▸ (mul_le_mul hblk1 hblk2 (by positivity) (by positivity)).trans_eq hcomb))
  have hN_eq : (N : ℝ) = m * ((Kmul : ℝ) + r) := by
    simp only [N]
    push_cast
    ring
  simpa only [NumberField.absLogHeight₁] using
    log_ineq_of_prod_pow_le hp_pos hm1 hK hN_eq hM_pos hsq_le

private lemma mahlerMeasure_map_eq_absMulHeight₁_pow {K : Type*} [Field K] [CharZero K]
    {α : K} (hα_int : IsIntegral ℚ α) {P₀ : ℤ[X]}
    (hP₀_rat : P₀.map (Int.castRingHom ℚ) = minpoly ℚ α) :
    (P₀.map (Int.castRingHom ℂ)).mahlerMeasure =
      NumberField.absMulHeight₁ α ^ (minpoly ℚ α).natDegree := by
  let P := WeilHeightAndMahlerMeasure.primitiveMinPoly α
  have hP : P = Polynomial.C P.leadingCoeff * P₀ := Polynomial.map_injective _ Int.cast_injective
    (by rw [WeilHeightAndMahlerMeasure.primitiveMinPoly_map_rat hα_int, Polynomial.map_mul,
      Polynomial.map_C, hP₀_rat]; rfl)
  have hu : |P.leadingCoeff| = 1 := Int.isUnit_iff_abs_eq.mp
    (WeilHeightAndMahlerMeasure.primitiveMinPoly_isPrimitive α P.leadingCoeff ⟨P₀, hP⟩)
  rw [← WeilHeightAndMahlerMeasure.mahlerMeasure_primitiveMinPoly_eq_absMulHeight₁_pow hα_int]
  change _ = (P.map _).mahlerMeasure
  rw [hP, Polynomial.map_mul, Polynomial.map_C, Polynomial.mahlerMeasure_mul,
    Polynomial.mahlerMeasure_const, Int.coe_castRingHom, ← Complex.ofReal_intCast,
    Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, hu, Int.cast_one, one_mul]

/-- **Cantor–Straus inequality** ([CantorStraus1982], §2, pp. 98–99, in the form of
[Voutier1996], Lemmas 7–8, pp. 88–90): let `α` be a nonzero non-torsion algebraic integer of
degree `m` with monic integer minimal polynomial `P₀`, let `K ≥ 1`, and let `ps` be a finite
set of primes with `ℚ(α ^ p) = ℚ(α)` for every `p ∈ ps`. Writing `r = #ps`, the auxiliary
confluent Vandermonde determinant yields
`K ∑ log p + ∑_{t < K} log t! - ((K² + r)/2) log(m (K + r)) ≤ m (K + r)(K + ∑ p) h(α)`. -/
public lemma cantorStraus_ineq {K : Type*} [Field K] [CharZero K]
    {α : K} (hα0 : α ≠ 0) (hnt : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {P₀ : ℤ[X]} (hP₀_mon : P₀.Monic) (hP₀_rat : P₀.map (Int.castRingHom ℚ) = minpoly ℚ α)
    {Kmul : ℕ} (hK : 1 ≤ Kmul) {ps : Finset ℕ}
    (hps_prime : ∀ p ∈ ps, p.Prime)
    (hps_adj : ∀ p ∈ ps, IntermediateField.adjoin ℚ ({α ^ p} : Set K) =
      IntermediateField.adjoin ℚ ({α} : Set K)) :
    (Kmul : ℝ) * ∑ p ∈ ps, Real.log p + ∑ t ∈ Finset.range Kmul, Real.log (Nat.factorial t : ℝ) -
      (1 / 2 : ℝ) * ((Kmul : ℝ) ^ 2 + ps.card) *
        Real.log ((minpoly ℚ α).natDegree * ((Kmul : ℝ) + ps.card)) ≤
      ((minpoly ℚ α).natDegree : ℝ) * ((Kmul : ℝ) + ps.card) *
        ((Kmul : ℝ) + ∑ p ∈ ps, (p : ℝ)) * NumberField.absLogHeight₁ α := by
  have hα_int : IsIntegral ℚ α :=
    ⟨P₀.map (Int.castRingHom ℚ), hP₀_mon.map _, hP₀_rat.symm ▸ minpoly.aeval ℚ α⟩
  have hP₀_deg : P₀.natDegree = (minpoly ℚ α).natDegree :=
    (hP₀_mon.natDegree_map (Int.castRingHom ℚ)).symm.trans (congrArg Polynomial.natDegree hP₀_rat)
  let L := (minpoly ℚ α).SplittingField
  have : NumberField L := {}
  have : IsGalois ℚ L :=
    IsGalois.of_separable_splitting_field (minpoly.irreducible hα_int).separable
  obtain ⟨z, hz_inj, hz_root, hz_int, hprod, hmah⟩ :=
    splittingField_roots_family hα_int hP₀_mon hP₀_rat
  let zInt : Fin (minpoly ℚ α).natDegree → NumberField.RingOfIntegers L := fun i => ⟨z i, hz_int i⟩
  let r := ps.card
  let eqv := ps.equivFin
  let p : Fin r → ℕ := fun j => (eqv.symm j).val
  obtain ⟨hdvd, hne⟩ := csMatrix_det_dvd_and_ne_zero hα_int hα0 hnt hP₀_mon hP₀_rat hP₀_deg
    hz_inj hz_root zInt (fun _ => rfl) hK (fun _ _ h => eqv.symm.injective (Subtype.ext h))
    (fun j => hps_prime _ (eqv.symm j).property) (fun j => hps_adj _ (eqv.symm j).property)
  let τ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hnorm := csMatrix_galois_norm_le hP₀_rat hz_inj hz_root hprod zInt (fun _ => rfl) hdvd hne τ
  have hineq := csMatrix_hadamard_ineq zInt (fun _ => rfl) τ
    ((hmah τ).trans (mahlerMeasure_map_eq_absMulHeight₁_pow hα_int hP₀_rat)) hK
    (minpoly.natDegree_pos hα_int)
    (fun j => (hps_prime _ (eqv.symm j).property).pos) hnorm
  have hsum_log : ∑ j : Fin r, Real.log (p j : ℝ) = ∑ q ∈ ps, Real.log (q : ℝ) := by
    rw [← Finset.sum_attach ps fun q => Real.log (q : ℝ)]
    exact Finset.sum_equiv eqv.symm (by simp) fun _ _ => rfl
  have hsum_nat : ∑ j : Fin r, (p j : ℝ) = ∑ q ∈ ps, (q : ℝ) := by
    rw [← Finset.sum_attach ps fun q => (q : ℝ)]
    exact Finset.sum_equiv eqv.symm (by simp) fun _ _ => rfl
  dsimp only [p] at hsum_log hsum_nat
  simpa [r, hsum_log, hsum_nat] using hineq

end CantorStraus

end Cslib.ForMathlib.NumberTheory.RegulatorLowerBound
