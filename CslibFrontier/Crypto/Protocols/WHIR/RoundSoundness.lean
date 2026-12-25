/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.WHIR.OutOfDomain
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.ConstrainedMCA
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.WeightedCurveMCA
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mutual Correlated Agreement and WHIR Sumcheck-Folding Round Soundness

This module establishes the mutual correlated agreement (MCA) and single-round sumcheck-folding
soundness theorems for Constrained Reed–Solomon (`CRS`) codes in WHIR
([ArnonChiesaFenziYogev2025], locator not verified):

1. **Reed–Solomon affine-line MCA interfaces (`HasRSLineMCA`, `HasRSLineExactMCA`)** and two
   unconditional instantiations:
   * **Unique-decoding regime** (`hasRSLineExactMCA_of_unique`, `hasRSLineMCA_of_unique`):
     unconditional sharp bound `B_mca = |ι|`, `ℓ = 1` with exact agreement-set preservation
     `rsAgreeSet = rsCorrAgreeSet`, proved directly from
     `Cslib.Code.exists_correlatedAgreement_unique`
     (`CslibFrontier/Foundations/Data/Code/ProximityGap/Unique.lean`).
   * **Beyond-unique-decoding regime** (`hasRSLineMCA_beyond_unique`): unconditional list-decoding
     MCA up to `(1 - (|ι| - a) / |ι|) ^ 3 > (k - 1) / |ι|` (strictly exceeding the
     unique-decoding radius `(1 - ρ_eff) / 2` when `ρ_eff := (k - 1) / |ι| < √5 - 2 ≈ 0.2361`,
     equivalently relative distance `δ = (|ι| - k + 1) / |ι| > 3 - √5`, matching
     `WeightedCurveMCA`; asymptotically `ρ < √5 - 2`, e.g., power-of-two rates `ρ ≤ 1 / 8`,
     subject to the discrete integer-`a` condition `hgap`), proved directly from
     `Cslib.Code.LinearCodeIOPP.unweighted_mca_line_beyond_unique` and
     `Cslib.Code.LinearCodeIOPP.interleaved_johnson_list_bound`.
2. **Degree-2 sumcheck-folding bad-set bound (`sumcheckFoldBadSet`, `card_sumcheckFoldBadSet_le`)**
   and **coset pullback (`two_mul_card_rsCorrAgreeSet_le_lift`)**: every pair `(g₀, g₁)` in the
   canonical correlated-agreement list lifts to `g₀(X^2) + X * g₁(X^2)` doubling its agreement
   count, so any CRS-violating candidate survives at most `2` sumcheck challenges `z`.
3. **Single-round WHIR sumcheck-folding soundness**:
   * `whir_sumcheck_fold_soundness_of_mca`: generic `≤ (B_mca + 2 * ℓ) / |F|` bound under any
     `HasRSLineMCA` hypothesis.
   * `whir_sumcheck_fold_soundness_of_unique`: unconditional `≤ (N + 2) / |F|` unique-decoding
     round soundness.
   * `whir_sumcheck_fold_soundness_beyond_unique`: unconditional beyond-unique-decoding round
     soundness.

## Main definitions

* `Cslib.Crypto.Protocols.WHIR.rsAgreeSet`, `Cslib.Crypto.Protocols.WHIR.rsCorrAgreeSet`:
  single-word and correlated-pair polynomial agreement sets on `α : ι → F`.
* `Cslib.Crypto.Protocols.WHIR.HasRSLineMCA`, `Cslib.Crypto.Protocols.WHIR.HasRSLineExactMCA`:
  list-surjectivity and exact-agreement-preserving affine-line MCA interfaces for Reed–Solomon
  codes.
* `Cslib.Crypto.Protocols.WHIR.sumcheckFoldBadSet`: set of folding challenges `z` on which some
  canonical pair satisfies a claimed degree-`≤ 2` sumcheck polynomial `h`.

## Main results

* `Cslib.Crypto.Protocols.WHIR.hasRSLineExactMCA_of_unique`,
  `Cslib.Crypto.Protocols.WHIR.hasRSLineMCA_of_unique`,
  `Cslib.Crypto.Protocols.WHIR.hasRSLineMCA_beyond_unique`: unconditional unique-decoding and
  beyond-unique-decoding affine-line MCA for `Cslib.Code.reedSolomon`.
* `Cslib.Crypto.Protocols.WHIR.two_mul_card_rsCorrAgreeSet_le_lift`: 2-to-1 coset agreement
  pullback for `g₀(X^2) + X * g₁(X^2)`.
* `Cslib.Crypto.Protocols.WHIR.card_sumcheckFoldBadSet_le`: `≤ 2 * L.card` bound on bad sumcheck
  challenges.
* `Cslib.Crypto.Protocols.WHIR.whir_sumcheck_fold_soundness_of_mca`,
  `Cslib.Crypto.Protocols.WHIR.whir_sumcheck_fold_soundness_of_unique`,
  `Cslib.Crypto.Protocols.WHIR.whir_sumcheck_fold_soundness_beyond_unique`: generic and
  unconditional WHIR sumcheck-folding round soundness bounds.

## References

* [G. Arnon, A. Chiesa, G. Fenzi, E. Yogev, *WHIR: Reed–Solomon Proximity Testing with Super-Fast
  Verification*][ArnonChiesaFenziYogev2025] (EUROCRYPT 2025 / ePrint 2024/1586, locator not
  verified).
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020] (Theorem 4.1).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.WHIR

open Finset Polynomial Cslib.Code Cslib.Code.LinearCodeIOPP Cslib.Crypto.Protocols.FRI
open Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Section 1: Agreement Sets and Affine-Line Mutual Correlated Agreement -/

section AffineLineMCA

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- Agreement set `{i : ι | f.eval (α i) = u i}` of a polynomial `f` with word `u` on `α`. -/
def rsAgreeSet (α : ι → F) (u : ι → F) (f : F[X]) : Finset ι :=
  Finset.univ.filter fun i => f.eval (α i) = u i

/-- Correlated agreement set `{i : ι | g₀(α i) = u₀ i ∧ g₁(α i) = u₁ i}` of a pair `(g₀, g₁)`
with `(u₀, u₁)` on `α`. -/
def rsCorrAgreeSet (α : ι → F) (u₀ u₁ : ι → F) (g₀ g₁ : F[X]) : Finset ι :=
  Finset.univ.filter fun i => g₀.eval (α i) = u₀ i ∧ g₁.eval (α i) = u₁ i

/-- Hamming distance from `u` to `i ↦ q.eval (α i)` is at most `|ι| - a` iff `q` agrees with `u` on
at least `a` coordinates (when `a ≤ |ι|`). -/
theorem hammingDist_le_sub_iff_le_card_rsAgreeSet (α : ι → F) (u : ι → F) (q : F[X]) {a : ℕ}
    (ha : a ≤ Fintype.card ι) :
    hammingDist u (fun i => q.eval (α i)) ≤ Fintype.card ι - a ↔
      a ≤ (rsAgreeSet α u q).card := by
  have hpart := card_filter_eq_add_hammingDist u (fun i => q.eval (α i))
  have hswap : (Finset.univ.filter fun i => u i = q.eval (α i)) = rsAgreeSet α u q := by
    ext i; simp [rsAgreeSet, eq_comm]
  rw [hswap] at hpart
  omega

omit [Fintype ι] [DecidableEq F] in
/-- Rewriting `LinearCodeIOPP.curveEval ![u₀, u₁ - u₀] z` as the affine combination
`(1 - z) • u₀ + z • u₁`. -/
theorem curveEval_affine_line_eq (u₀ u₁ : ι → F) (z : F) :
    curveEval ![u₀, u₁ - u₀] z = (1 - z) • u₀ + z • u₁ := by
  ext i
  change (∑ j : Fin 2, z ^ (j : ℕ) * ![u₀, u₁ - u₀] j i) = (1 - z) * u₀ i + z * u₁ i
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.sub_apply]
  ring

/-- **Affine-line Mutual Correlated Agreement (`HasRSLineMCA`)** for `reedSolomon α k` at agreement
threshold `a`, bad-challenge budget `B_mca`, and canonical list-size bound `ℓ`: every word pair
`(u₀, u₁)` admits a canonical correlated-agreement list `L` (`|L| ≤ ℓ`) and bad set `Bad`
(`|Bad| ≤ B_mca`) such that outside `Bad`, every `q` of degree `< k` with `≥ a` agreements against
`(1 - z) • u₀ + z • u₁` equals `C (1 - z) * g.1 + C z * g.2` for some `g ∈ L`. -/
def HasRSLineMCA (α : ι → F) (k a B_mca ℓ : ℕ) : Prop :=
  ∀ u₀ u₁ : ι → F,
    ∃ (L : Finset (F[X] × F[X])) (Bad : Finset F),
      L.card ≤ ℓ ∧ Bad.card ≤ B_mca ∧
      (∀ g ∈ L, g.1.degree < k ∧ g.2.degree < k ∧ a ≤ (rsCorrAgreeSet α u₀ u₁ g.1 g.2).card) ∧
      ∀ z ∉ Bad, ∀ q : F[X], q.degree < k →
        a ≤ (rsAgreeSet α ((1 - z) • u₀ + z • u₁) q).card →
        ∃ g ∈ L, q = C (1 - z) * g.1 + C z * g.2

/-- **Exact-agreement-preserving Affine-line MCA (`HasRSLineExactMCA`)**: strengthens `HasRSLineMCA`
by guaranteeing exact agreement-set preservation for every `z ∉ Bad` and `g ∈ L`. -/
def HasRSLineExactMCA (α : ι → F) (k a B_mca ℓ : ℕ) : Prop :=
  ∀ u₀ u₁ : ι → F,
    ∃ (L : Finset (F[X] × F[X])) (Bad : Finset F),
      L.card ≤ ℓ ∧ Bad.card ≤ B_mca ∧
      (∀ g ∈ L, g.1.degree < k ∧ g.2.degree < k ∧ a ≤ (rsCorrAgreeSet α u₀ u₁ g.1 g.2).card) ∧
      ∀ z ∉ Bad,
        (∀ q : F[X], q.degree < k → a ≤ (rsAgreeSet α ((1 - z) • u₀ + z • u₁) q).card →
          ∃ g ∈ L, q = C (1 - z) * g.1 + C z * g.2) ∧
        ∀ g ∈ L,
          rsAgreeSet α ((1 - z) • u₀ + z • u₁) (C (1 - z) * g.1 + C z * g.2) =
            rsCorrAgreeSet α u₀ u₁ g.1 g.2

/-- `HasRSLineExactMCA` immediately implies `HasRSLineMCA`. -/
theorem HasRSLineExactMCA.toMCA {α : ι → F} {k a B_mca ℓ : ℕ}
    (h : HasRSLineExactMCA α k a B_mca ℓ) : HasRSLineMCA α k a B_mca ℓ := fun u₀ u₁ => by
  obtain ⟨L, Bad, hL, hBad, hLmem, hgood⟩ := h u₀ u₁
  exact ⟨L, Bad, hL, hBad, hLmem, fun z hz => (hgood z hz).1⟩

private theorem card_filter_affine_zero_le_one [Fintype F] (δ₀ δ₁ : F) (hne : δ₀ ≠ 0 ∨ δ₁ ≠ 0) :
    (Finset.univ.filter fun z : F => (1 - z) * δ₀ + z * δ₁ = 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
  have h1 := (Finset.mem_filter.mp hz₁).2
  have h2 := (Finset.mem_filter.mp hz₂).2
  have hdiff : (z₁ - z₂) * (δ₁ - δ₀) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp hdiff with hz | hδ
  · exact sub_eq_zero.mp hz
  · have heq : δ₁ = δ₀ := sub_eq_zero.mp hδ
    rw [heq] at h1
    have h0 : δ₀ = 0 := by linear_combination h1
    exact absurd (heq.trans h0) (hne.resolve_left (not_not.mpr h0))

/-- **Unconditional unique-decoding exact affine-line MCA for `Cslib.Code.reedSolomon`:**
whenever `|ι| + k ≤ 2 * a` and `α` is injective, `HasRSLineExactMCA α k a |ι| 1` holds
unconditionally via `Cslib.Code.exists_correlatedAgreement_unique`
([BenSassonCarmonIshaiKoppartySaraf2020, Theorem 4.1]). -/
theorem hasRSLineExactMCA_of_unique [Finite F] {α : ι → F} (hα : Function.Injective α)
    {k a : ℕ} (huniq : Fintype.card ι + k ≤ 2 * a) :
    HasRSLineExactMCA α k a (Fintype.card ι) 1 := by
  have := Fintype.ofFinite F
  classical
  intro u₀ u₁
  by_cases ha_gt : Fintype.card ι < a
  · refine ⟨∅, ∅, by simp, Nat.zero_le _, by simp, fun _ _ => ⟨fun q _ hq => ?_, by simp⟩⟩
    exact absurd (hq.trans (Finset.card_le_univ _)) (not_le.mpr ha_gt)
  have ha_le : a ≤ Fintype.card ι := Nat.le_of_not_lt ha_gt
  by_cases hex : ∃ g : F[X] × F[X],
      g.1.degree < k ∧ g.2.degree < k ∧ a ≤ (rsCorrAgreeSet α u₀ u₁ g.1 g.2).card
  · obtain ⟨⟨g₀, g₁⟩, hg₀, hg₁, hga⟩ := hex
    let Dstar := rsCorrAgreeSet α u₀ u₁ g₀ g₁
    let Bad : Finset F := (Finset.univ \ Dstar).biUnion fun i =>
      Finset.univ.filter fun z : F =>
        (1 - z) * (g₀.eval (α i) - u₀ i) + z * (g₁.eval (α i) - u₁ i) = 0
    have hBad_card : Bad.card ≤ Fintype.card ι := by
      refine Finset.card_biUnion_le.trans <|
        (Finset.sum_le_sum (g := fun _ => 1) fun i hi => ?_).trans
          (by simpa using Finset.card_le_univ (Finset.univ \ Dstar))
      have hne : g₀.eval (α i) - u₀ i ≠ 0 ∨ g₁.eval (α i) - u₁ i ≠ 0 := by
        by_contra hall; push Not at hall
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, sub_eq_zero.mp hall.1, sub_eq_zero.mp hall.2⟩)
      exact card_filter_affine_zero_le_one _ _ hne
    refine ⟨{(g₀, g₁)}, Bad, by simp, hBad_card, fun g hg => ?_, fun z hz => ⟨?_, ?_⟩⟩
    · obtain rfl := Finset.mem_singleton.mp hg; exact ⟨hg₀, hg₁, hga⟩
    · intro q hq hqa
      let qz := C (1 - z) * g₀ + C z * g₁
      have hDstar_sub : Dstar ⊆ rsAgreeSet α ((1 - z) • u₀ + z • u₁) qz := fun i hi => by
        obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        simp only [qz, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, h0, h1,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hq_mem : q ∈ agreePolyList α k ((1 - z) • u₀ + z • u₁) a :=
        mem_agreePolyList.mpr ⟨hq, by simpa only [rsAgreeSet, eq_comm] using hqa⟩
      have hqz_mem : qz ∈ agreePolyList α k ((1 - z) • u₀ + z • u₁) a :=
        mem_agreePolyList.mpr ⟨degree_affineComb_lt hg₀ hg₁ z, by
          simpa only [rsAgreeSet, eq_comm] using hga.trans (Finset.card_le_card hDstar_sub)⟩
      exact ⟨(g₀, g₁), Finset.mem_singleton_self _,
        Finset.card_le_one.mp (card_agreePolyList_le_one_of_unique hα huniq _) q hq_mem qz hqz_mem⟩
    · intro g hg; obtain rfl := Finset.mem_singleton.mp hg
      ext i; simp only [rsAgreeSet, rsCorrAgreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun heq => by_contra fun hnot => hz (Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hm => hnot (Finset.mem_filter.mp hm).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩⟩), fun ⟨h0, h1⟩ => by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, h0, h1,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at heq
      linear_combination heq
  · let Bad : Finset F := Finset.univ.filter fun z : F =>
      ∃ q : F[X], q.degree < k ∧ a ≤ (rsAgreeSet α ((1 - z) • u₀ + z • u₁) q).card
    have hBad_card : Bad.card ≤ Fintype.card ι := by
      by_contra hgt
      have hS_close : ∀ z ∈ Bad, ∃ v ∈ reedSolomon α k,
          hammingDist (u₀ + z • (u₁ - u₀)) v ≤ Fintype.card ι - a := by
        intro z hz; obtain ⟨q, hq, hqa⟩ := (Finset.mem_filter.mp hz).2
        refine ⟨fun i => q.eval (α i), eval_mem_reedSolomon α hq, ?_⟩
        rw [show u₀ + z • (u₁ - u₀) = (1 - z) • u₀ + z • u₁ by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring]
        exact (hammingDist_le_sub_iff_le_card_rsAgreeSet α _ q ha_le).mpr hqa
      obtain ⟨D', hD', v₀, hv₀, v₁, hv₁, hagree⟩ :=
        exists_correlatedAgreement_unique hα
          (by omega : 2 * (Fintype.card ι - a) + k ≤ Fintype.card ι)
          u₀ (u₁ - u₀) Bad (Nat.lt_of_not_ge hgt) hS_close
      obtain ⟨g₀, hg₀, hv₀eq⟩ := mem_reedSolomon.mp hv₀
      obtain ⟨g₁, hg₁, hv₁eq⟩ := mem_reedSolomon.mp ((reedSolomon α k).add_mem hv₀ hv₁)
      have hsub : D' ⊆ rsCorrAgreeSet α u₀ u₁ g₀ g₁ := fun i hi => by
        obtain ⟨h0, h1⟩ := hagree i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, (congrFun hv₀eq i).trans h0.symm, ?_⟩
        have h1' : g₁.eval (α i) = v₀ i + v₁ i := congrFun hv₁eq i
        rw [h1', ← h0, ← h1]; simp [Pi.sub_apply]
      have hcard := Finset.card_le_card hsub
      have hga : a ≤ (rsCorrAgreeSet α u₀ u₁ g₀ g₁).card := by omega
      exact hex ⟨(g₀, g₁), hg₀, hg₁, hga⟩
    exact ⟨∅, Bad, by simp, hBad_card, by simp, fun z hz =>
      ⟨fun q hq hqa => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, q, hq, hqa⟩) hz, by simp⟩⟩

/-- **Unconditional unique-decoding `HasRSLineMCA` for `Cslib.Code.reedSolomon`.** -/
theorem hasRSLineMCA_of_unique [Finite F] {α : ι → F} (hα : Function.Injective α)
    {k a : ℕ} (huniq : Fintype.card ι + k ≤ 2 * a) :
    HasRSLineMCA α k a (Fintype.card ι) 1 :=
  (hasRSLineExactMCA_of_unique hα huniq).toMCA

/-- Bridge between `LinearCodeIOPP.IsCorrAgree` on `![u₀, u₁ - u₀]` and polynomial pair
correlated agreement `rsCorrAgreeSet α u₀ u₁ g₀ g₁`. -/
theorem isCorrAgree_iff_rsCorrAgree (α : ι → F) {k a : ℕ} (ha : a ≤ Fintype.card ι)
    (u₀ u₁ : ι → F) (v : Fin 2 → ι → F) :
    IsCorrAgree (reedSolomon α k) (Fintype.card ι - a) ![u₀, u₁ - u₀] v ↔
      ∃ g₀ g₁ : F[X], g₀.degree < k ∧ g₁.degree < k ∧
        (fun i => g₀.eval (α i)) = v 0 ∧ (fun i => (g₁ - g₀).eval (α i)) = v 1 ∧
        a ≤ (rsCorrAgreeSet α u₀ u₁ g₀ g₁).card := by
  have hpart : (Finset.univ.filter fun i : ι => ∀ j : Fin 2, ![u₀, u₁ - u₀] j i = v j i).card +
      (Finset.univ.filter fun i : ι => ∃ j : Fin 2, ![u₀, u₁ - u₀] j i ≠ v j i).card =
      Fintype.card ι := by
    have hneg : (Finset.univ.filter fun i : ι => ¬ ∀ j : Fin 2, ![u₀, u₁ - u₀] j i = v j i) =
        Finset.univ.filter fun i : ι => ∃ j : Fin 2, ![u₀, u₁ - u₀] j i ≠ v j i :=
      Finset.filter_congr fun _ _ => not_forall
    rw [← hneg, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  constructor
  · rintro ⟨hvRS, hdis⟩
    obtain ⟨g₀, hg₀, hgv₀⟩ := mem_reedSolomon.mp (hvRS 0)
    obtain ⟨g₁, hg₁, hgv₁⟩ := mem_reedSolomon.mp ((reedSolomon α k).add_mem (hvRS 0) (hvRS 1))
    refine ⟨g₀, g₁, hg₀, hg₁, hgv₀, funext fun i => ?_, ?_⟩
    · rw [Polynomial.eval_sub, congrFun hgv₁ i, congrFun hgv₀ i, Pi.add_apply, add_sub_cancel_left]
    · have hsub : (Finset.univ.filter fun i : ι => ∀ j : Fin 2, ![u₀, u₁ - u₀] j i = v j i) ⊆
          rsCorrAgreeSet α u₀ u₁ g₀ g₁ := fun i hi => by
        have h0 := (Finset.mem_filter.mp hi).2 0
        have h1 := (Finset.mem_filter.mp hi).2 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply] at h0 h1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, (congrFun hgv₀ i).trans h0.symm, ?_⟩
        rw [congrFun hgv₁ i, Pi.add_apply, ← h0, ← h1]; ring
      have hle := Finset.card_le_card hsub
      have hdis' : (Finset.univ.filter fun i : ι => ∃ j : Fin 2, ![u₀, u₁ - u₀] j i ≠ v j i).card ≤
          Fintype.card ι - a := by convert hdis
      omega
  · rintro ⟨g₀, g₁, hg₀, hg₁, hgv₀, hgv₁, hga⟩
    refine ⟨Fin.forall_fin_two.mpr ⟨hgv₀ ▸ eval_mem_reedSolomon α hg₀,
      hgv₁ ▸ eval_mem_reedSolomon α ((Polynomial.degree_sub_le g₁ g₀).trans_lt (max_lt hg₁ hg₀))⟩,
      ?_⟩
    have hsub : rsCorrAgreeSet α u₀ u₁ g₀ g₁ ⊆
        Finset.univ.filter fun i : ι => ∀ j : Fin 2, ![u₀, u₁ - u₀] j i = v j i := fun i hi => by
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp only [Matrix.cons_val_zero, ← hgv₀, h0]
      · simp only [Matrix.cons_val_one, ← hgv₁, Polynomial.eval_sub, h0, h1]; rfl
    have hle := Finset.card_le_card hsub
    have hdis' : (Finset.univ.filter fun i : ι => ∃ j : Fin 2, ![u₀, u₁ - u₀] j i ≠ v j i).card ≤
        Fintype.card ι - a := by omega
    convert hdis'

/-- **Unconditional beyond-unique-decoding affine-line MCA for `Cslib.Code.reedSolomon`:**
whenever `1 ≤ k ≤ |ι|`, `a ≤ |ι|`, and `(1 - (|ι| - a) / |ι|) ^ 3 > (k - 1) / |ι|` (which
strictly beats the unique-decoding radius `(1 - ρ_eff) / 2` whenever
`ρ_eff := (k - 1) / |ι| < √5 - 2 ≈ 0.2361`, equivalently relative distance
`δ = (|ι| - k + 1) / |ι| > 3 - √5`, matching `WeightedCurveMCA`; asymptotically
`ρ < √5 - 2`, e.g., power-of-two rates `ρ ≤ 1 / 8`, subject to the discrete integer-`a`
condition `hgap`), `HasRSLineMCA` holds unconditionally with explicit `curveMcaBound`
bad-challenge budget and `johnsonListBound` canonical list size, via
`LinearCodeIOPP.unweighted_mca_line_beyond_unique` and `interleaved_johnson_list_bound`. -/
theorem hasRSLineMCA_beyond_unique [Finite F] {α : ι → F} (hα : Function.Injective α)
    {k a : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (ha : a ≤ Fintype.card ι)
    (hgap : 0 < (1 - ((Fintype.card ι - a : ℕ) : ℝ) / Fintype.card ι) ^ 3 -
      (1 - ((Fintype.card ι - k + 1 : ℕ) : ℝ) / Fintype.card ι)) :
    HasRSLineMCA α k a
      ⌊curveMcaBound (Fintype.card ι) (Fintype.card ι - k + 1) 1 1 a⌋₊
      ⌊johnsonListBound (Fintype.card ι) (Fintype.card ι - k + 1) (Fintype.card ι - a)⌋₊ := by
  have := Fintype.ofFinite F
  classical
  intro u₀ u₁
  set n := Fintype.card ι; set d := n - k + 1; set e := n - a
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn
  have hd : 0 < d := by omega
  have hdn : d ≤ n := by omega
  have he : e ≤ n := Nat.sub_le n a
  have hmin : (d : ℕ∞) ≤ minDist (reedSolomon α k : Set (ι → F)) := le_minDist_reedSolomon hα k
  have hη₂ : 0 < (1 - (e : ℝ) / n) ^ 2 - (1 - (d : ℝ) / n) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h1me_le1 : 1 - (e : ℝ) / n ≤ 1 := by linarith [div_nonneg (Nat.cast_nonneg e) hn_pos.le]
    have hpow : (1 - (e : ℝ) / n) ^ 3 ≤ (1 - (e : ℝ) / n) ^ 2 := by
      calc (1 - (e : ℝ) / n) ^ 3 = (1 - (e : ℝ) / n) ^ 2 * (1 - (e : ℝ) / n) := by ring
        _ ≤ (1 - (e : ℝ) / n) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1me_le1 (sq_nonneg _)
        _ = (1 - (e : ℝ) / n) ^ 2 := mul_one _
    linarith
  let T : Finset (Fin 2 → ι → F) := Finset.univ.filter fun v =>
    IsCorrAgree (reedSolomon α k) e ![u₀, u₁ - u₀] v
  let polyOf : (Fin 2 → ι → F) → F[X] × F[X] := fun v =>
    if h : IsCorrAgree (reedSolomon α k) e ![u₀, u₁ - u₀] v then
      let hex := (isCorrAgree_iff_rsCorrAgree α ha u₀ u₁ v).mp h
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
    else (0, 0)
  let L : Finset (F[X] × F[X]) := T.image polyOf
  let Bad : Finset F := Finset.univ.filter fun z : F =>
    ∃ c ∈ reedSolomon α k, hammingDist (curveEval ![u₀, u₁ - u₀] z) c ≤ e ∧
      ∀ v : Fin 2 → ι → F, IsCorrAgree (reedSolomon α k) e ![u₀, u₁ - u₀] v →
        c ≠ curveEval v z
  have hL_card : L.card ≤ ⌊johnsonListBound n d e⌋₊ :=
    Finset.card_image_le.trans <| Nat.le_floor <|
      interleaved_johnson_list_bound hn hd hdn he hmin hη₂ ![u₀, u₁ - u₀] T
        fun v hv => (Finset.mem_filter.mp hv).2
  have hBad_card : Bad.card ≤ ⌊curveMcaBound n d 1 1 a⌋₊ := by
    rw [show a = n - e by omega]
    exact Nat.le_floor (unweighted_mca_line_beyond_unique hn hd hdn he hmin hgap ![u₀, u₁ - u₀] Bad
      fun z hz => (Finset.mem_filter.mp hz).2)
  refine ⟨L, Bad, hL_card, hBad_card, fun g hg => ?_, fun z hz q hq hqa => ?_⟩
  · obtain ⟨v, hvT, rfl⟩ := Finset.mem_image.mp hg
    have hv := (Finset.mem_filter.mp hvT).2
    obtain ⟨hg₀, hg₁, _, _, hga⟩ := Classical.choose_spec (Classical.choose_spec
      ((isCorrAgree_iff_rsCorrAgree α ha u₀ u₁ v).mp hv))
    simpa only [polyOf, hv, ↓reduceDIte] using ⟨hg₀, hg₁, hga⟩
  · have hdist : hammingDist (curveEval ![u₀, u₁ - u₀] z) (fun i => q.eval (α i)) ≤ e := by
      rw [curveEval_affine_line_eq]
      exact (hammingDist_le_sub_iff_le_card_rsAgreeSet α _ q ha).mpr hqa
    have hex_v : ∃ v : Fin 2 → ι → F, IsCorrAgree (reedSolomon α k) e ![u₀, u₁ - u₀] v ∧
        (fun i => q.eval (α i)) = curveEval v z := by
      by_contra hno
      push Not at hno
      exact hz (Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, fun i => q.eval (α i), eval_mem_reedSolomon α hq, hdist, hno⟩)
    obtain ⟨v, hv, hqv⟩ := hex_v
    refine ⟨polyOf v, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩,
      ?_⟩
    set g₀ := Classical.choose ((isCorrAgree_iff_rsCorrAgree α ha u₀ u₁ v).mp hv)
    set g₁ := Classical.choose (Classical.choose_spec
      ((isCorrAgree_iff_rsCorrAgree α ha u₀ u₁ v).mp hv))
    obtain ⟨hg₀, hg₁, hgv₀, hgv₁, _⟩ := Classical.choose_spec (Classical.choose_spec
      ((isCorrAgree_iff_rsCorrAgree α ha u₀ u₁ v).mp hv))
    rw [show polyOf v = (g₀, g₁) by simp [polyOf, hv, g₀, g₁]]
    refine eq_of_degree_lt_of_eval_eq_on hα (by rw [Finset.card_univ]; exact hkn) hq
      (degree_affineComb_lt hg₀ hg₁ z) fun i _ => ?_
    have hi := congrFun hqv i
    have hv0 : g₀.eval (α i) = v 0 i := congrFun hgv₀ i
    have hv1 : (g₁ - g₀).eval (α i) = v 1 i := congrFun hgv₁ i
    rw [hi]
    change (∑ j : Fin 2, z ^ (j : ℕ) * v j i) = (C (1 - z) * g₀ + C z * g₁).eval (α i)
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, ← hv0, ← hv1,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    ring

end AffineLineMCA

/-! ### Section 2: Coset Pullback and WHIR Sumcheck-Folding Round Soundness -/

section SumcheckFoldSoundness

variable {F : Type*} [Field F] [DecidableEq F]

/-- **2-to-1 coset agreement pullback:** if `(g₀, g₁)` correlates with
`(fold2Even f, fold2Odd g ω f)` on `S ⊆ Fin N`, then `G = g₀(X^2) + X * g₁(X^2)` agrees with `f`
on `≥ 2 * S.card` points. -/
theorem two_mul_card_rsCorrAgreeSet_le_lift {g ω : F} {N : ℕ} (hg : g ≠ 0) (h2 : (2 : F) ≠ 0)
    (hω : IsPrimitiveRoot ω (2 * N)) (f : Fin (2 * N) → F) (g₀ g₁ : F[X]) :
    2 * (rsCorrAgreeSet (cosetPoint (g ^ 2) (ω ^ 2) N) (fold2Even f) (fold2Odd g ω f) g₀ g₁).card ≤
      (rsAgreeSet (cosetPoint g ω (2 * N)) f (g₀.comp (X ^ 2) + X * g₁.comp (X ^ 2))).card := by
  cases N with
  | zero =>
    simp [rsCorrAgreeSet]
  | succ N' =>
    have hN : 0 < N' + 1 := Nat.succ_pos N'
    let S := rsCorrAgreeSet (cosetPoint (g ^ 2) (ω ^ 2) (N' + 1)) (fold2Even f) (fold2Odd g ω f)
      g₀ g₁
    let G := g₀.comp (X ^ 2) + X * g₁.comp (X ^ 2)
    have h2' : ((2 : ℕ) : F) ≠ 0 := by simpa using h2
    let emb : Fin (N' + 1) × Fin 2 → Fin (2 * (N' + 1)) := fun p => fiberIdx p.1 p.2
    have hemb_inj : Function.Injective emb := fun ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ h => by
      have hval : j₁.val + t₁.val * (N' + 1) = j₂.val + t₂.val * (N' + 1) := congrArg Fin.val h
      have hj : j₁ = j₂ := Fin.ext (by
        have hmod := congrArg (· % (N' + 1)) hval
        rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hmod)
      subst hj
      exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right hN (Nat.add_left_cancel hval)))
    have hsub : (S ×ˢ (Finset.univ : Finset (Fin 2))).image emb ⊆
        rsAgreeSet (cosetPoint g ω (2 * (N' + 1))) f G := by
      intro i hi
      obtain ⟨⟨j, t⟩, hjt, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp (Finset.mem_product.mp hjt).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hpow := cosetPoint_pow_eq g ω hN hω (fiberIdx j t)
      have hfin : (⟨(fiberIdx j t).val % (N' + 1), Nat.mod_lt _ hN⟩ : Fin (N' + 1)) = j :=
        Fin.ext <| by
          simp [fiberIdx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      rw [hfin] at hpow
      have hrec := reconstruct_foldComp (a := 2) hg h2' hN hω f j t
      simp only [G, emb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
        Polynomial.eval_pow, Polynomial.eval_X, hpow, h0, h1]
      rw [← hrec]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
        fold2Even_eq_foldComp (g := g) (ω := ω) f, fold2Odd_eq_foldComp hN hω f]
      rfl
    have hcard_img : ((S ×ˢ (Finset.univ : Finset (Fin 2))).image emb).card = 2 * S.card := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, mul_comm]
    rw [← hcard_img]
    exact Finset.card_le_card hsub

/-- Set of sumcheck folding challenges `z ∈ U` for which some pair `(g₀, g₁) ∈ L` matches `h.eval z`
under the folded weight `foldWeight w z`. -/
noncomputable def sumcheckFoldBadSet (m : ℕ) (w : (Fin (m + 1) → Bool) → F) (h : F[X])
    (L : Finset (F[X] × F[X])) (U : Finset F) : Finset F :=
  U.filter fun z => ∃ g ∈ L,
    hypercubeWeightSum m (foldWeight w z) (C (1 - z) * g.1 + C z * g.2) = h.eval z

/-- **Degree-2 sumcheck-folding bad-set cardinality bound:** if `h.degree ≤ 2`,
`h.eval 0 + h.eval 1 = σ`, and every `(g₀, g₁) ∈ L` lifts to a CRS-violating polynomial
`hypercubeWeightSum (m + 1) w (g₀(X^2) + X * g₁(X^2)) ≠ σ`, then at most `2 * L.card` challenges
`z ∈ U` let any `g ∈ L` satisfy `h.eval z`. -/
theorem card_sumcheckFoldBadSet_le (m : ℕ) (w : (Fin (m + 1) → Bool) → F) (σ : F) (h : F[X])
    (hh_deg : h.degree ≤ 2) (hh_sum : h.eval 0 + h.eval 1 = σ)
    (L : Finset (F[X] × F[X])) (U : Finset F)
    (hfail : ∀ g ∈ L,
      hypercubeWeightSum (m + 1) w (g.1.comp (X ^ 2) + X * g.2.comp (X ^ 2)) ≠ σ) :
    (sumcheckFoldBadSet m w h L U).card ≤ 2 * L.card := by
  classical
  let badOf : F[X] × F[X] → Finset F := fun g =>
    U.filter fun z => hypercubeWeightSum m (foldWeight w z) (C (1 - z) * g.1 + C z * g.2) = h.eval z
  have hsub : sumcheckFoldBadSet m w h L U ⊆ L.biUnion badOf := fun z hz => by
    obtain ⟨hzU, g, hgL, hsat⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_biUnion.mpr ⟨g, hgL, Finset.mem_filter.mpr ⟨hzU, hsat⟩⟩
  have hle : ∀ g ∈ L, (badOf g).card ≤ 2 := fun g hg => by
    let Q := sumcheckRoundPoly m w g.1 g.2 - h
    have hQne : Q ≠ 0 := by
      intro h0
      have hsub0 : sumcheckRoundPoly m w g.1 g.2 = h := sub_eq_zero.mp h0
      have hsum_eq := sumcheckRoundPoly_eval_zero_add_one m w g.1 g.2
      rw [hsub0, hh_sum] at hsum_eq
      exact hfail g hg hsum_eq.symm
    have hQdeg : Q.natDegree ≤ 2 :=
      Polynomial.natDegree_le_iff_degree_le.mpr
        ((Polynomial.degree_sub_le _ _).trans (max_le (degree_sumcheckRoundPoly_le m w g.1 g.2)
          hh_deg))
    exact (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hQne fun z hz => by
      rw [Polynomial.eval_sub, sumcheckRoundPoly_eval, sub_eq_zero]
      exact (Finset.mem_filter.mp hz).2).trans hQdeg
  calc (sumcheckFoldBadSet m w h L U).card
      ≤ (L.biUnion badOf).card := Finset.card_le_card hsub
    _ ≤ ∑ g ∈ L, (badOf g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ L, 2 := Finset.sum_le_sum hle
    _ = 2 * L.card := by simp [mul_comm]

/-- **Generic WHIR Sumcheck-Folding Round Soundness:**
given `HasRSLineMCA (cosetPoint (g^2) (ω^2) N) (2 ^ m) a B_mca ℓ`, if `f` has strictly fewer than
`2 * a` agreements with every codeword of `CRS[cosetPoint g ω (2 * N), m + 1, w, σ]` and `h` is any
degree-`≤ 2` polynomial with `h(0) + h(1) = σ`, then under uniform `z ← F`, `affineFoldWord g ω f z`
achieves `≥ a` agreements with some codeword of
`CRS[cosetPoint (g^2) (ω^2) N, m, foldWeight w z, h(z)]` with probability at most
`(B_mca + 2 * ℓ) / |F|`. -/
theorem whir_sumcheck_fold_soundness_of_mca [Fintype F] {g ω : F} {N m a B_mca ℓ : ℕ}
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot ω (2 * N))
    (hmca : HasRSLineMCA (cosetPoint (g ^ 2) (ω ^ 2) N) (2 ^ m) a B_mca ℓ)
    (w : (Fin (m + 1) → Bool) → F) (σ : F) (f : Fin (2 * N) → F)
    (hfar : ∀ P : F[X], P.degree < (2 ^ (m + 1) : ℕ) → hypercubeWeightSum (m + 1) w P = σ →
      (rsAgreeSet (cosetPoint g ω (2 * N)) f P).card < 2 * a)
    (h : F[X]) (hh_deg : h.degree ≤ 2) (hh_sum : h.eval 0 + h.eval 1 = σ) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {z : F | ∃ q : F[X], q.degree < (2 ^ m : ℕ) ∧
          hypercubeWeightSum m (foldWeight w z) q = h.eval z ∧
          a ≤ (rsAgreeSet (cosetPoint (g ^ 2) (ω ^ 2) N) (affineFoldWord g ω f z) q).card} ≤
      ((B_mca + 2 * ℓ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  obtain ⟨L, Bad, hLcard, hBadCard, hLmem, hmca_good⟩ := hmca (fold2Even f) (fold2Odd g ω f)
  have hfail : ∀ p ∈ L,
      hypercubeWeightSum (m + 1) w (p.1.comp (X ^ 2) + X * p.2.comp (X ^ 2)) ≠ σ := by
    intro p hpL hsat
    obtain ⟨hp1, hp2, hpa⟩ := hLmem p hpL
    have hP_rec : p.1.comp (X ^ 2) + X * p.2.comp (X ^ 2) = reconstructPoly 2 ![p.1, p.2] := by
      simp [reconstructPoly, Fin.sum_univ_two]
    have hP_deg :
        (p.1.comp (X ^ 2) + X * p.2.comp (X ^ 2)).degree < ((2 ^ (m + 1) : ℕ) : WithBot ℕ) := by
      rw [hP_rec, pow_succ']
      exact degree_reconstructPoly_lt two_pos (Fin.forall_fin_two.mpr ⟨hp1, hp2⟩)
    have hlt := hfar _ hP_deg hsat
    have hpull := two_mul_card_rsCorrAgreeSet_le_lift hg h2 hω f p.1 p.2
    omega
  have hsub : {z : F | ∃ q : F[X], q.degree < (2 ^ m : ℕ) ∧
        hypercubeWeightSum m (foldWeight w z) q = h.eval z ∧
        a ≤ (rsAgreeSet (cosetPoint (g ^ 2) (ω ^ 2) N) (affineFoldWord g ω f z) q).card} ⊆
      ((Bad ∪ sumcheckFoldBadSet m w h L Finset.univ : Finset F) : Set F) := by
    intro z ⟨q, hq_deg, hq_w, hq_a⟩
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases hz : z ∈ Bad
    · exact Or.inl hz
    · right
      obtain ⟨p, hpL, rfl⟩ := hmca_good z hz q hq_deg hq_a
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, p, hpL, hq_w⟩
  have hcard_le : (Bad ∪ sumcheckFoldBadSet m w h L Finset.univ).card ≤ B_mca + 2 * ℓ :=
    (Finset.card_union_le _ _).trans <| Nat.add_le_add hBadCard <|
      (card_sumcheckFoldBadSet_le m w σ h hh_deg hh_sum L Finset.univ hfail).trans
        (Nat.mul_le_mul_left 2 hLcard)
  calc (PMF.uniformOfFintype F).toOuterMeasure _
      ≤ (PMF.uniformOfFintype F).toOuterMeasure
          ((Bad ∪ sumcheckFoldBadSet m w h L Finset.univ : Finset F) : Set F) :=
        MeasureTheory.measure_mono hsub
    _ = ((Bad ∪ sumcheckFoldBadSet m w h L Finset.univ).card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
        rw [PMF.toOuterMeasure_apply_finset, div_eq_mul_inv]
        simp [PMF.uniformOfFintype_apply]
    _ ≤ ((B_mca + 2 * ℓ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
        ENNReal.div_le_div_right (Nat.cast_le.mpr hcard_le) _

omit [DecidableEq F] in
private theorem cosetPoint_sq_injective {g ω : F} {N : ℕ} (hg : g ≠ 0)
    (hω : IsPrimitiveRoot ω (2 * N)) :
    Function.Injective (cosetPoint (g ^ 2) (ω ^ 2) N) := by
  have hω2 : IsPrimitiveRoot (ω ^ 2) N := by
    simpa only [Nat.mul_div_cancel_left N two_pos] using
      hω.pow_of_dvd (by decide : (2 : ℕ) ≠ 0) (dvd_mul_right 2 N)
  exact cosetPoint_injective (pow_ne_zero 2 hg) hω2

/-- **Unconditional unique-decoding WHIR sumcheck-folding round soundness (`≤ (N + 2) / |F|`):**
whenever `N + 2 ^ m ≤ 2 * a`, escape probability of one WHIR sumcheck-folding round is at most
`(N + 2) / |F|`. -/
theorem whir_sumcheck_fold_soundness_of_unique [Fintype F] {g ω : F} {N m a : ℕ}
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot ω (2 * N))
    (huniq : N + 2 ^ m ≤ 2 * a)
    (w : (Fin (m + 1) → Bool) → F) (σ : F) (f : Fin (2 * N) → F)
    (hfar : ∀ P : F[X], P.degree < (2 ^ (m + 1) : ℕ) → hypercubeWeightSum (m + 1) w P = σ →
      (rsAgreeSet (cosetPoint g ω (2 * N)) f P).card < 2 * a)
    (h : F[X]) (hh_deg : h.degree ≤ 2) (hh_sum : h.eval 0 + h.eval 1 = σ) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {z : F | ∃ q : F[X], q.degree < (2 ^ m : ℕ) ∧
          hypercubeWeightSum m (foldWeight w z) q = h.eval z ∧
          a ≤ (rsAgreeSet (cosetPoint (g ^ 2) (ω ^ 2) N) (affineFoldWord g ω f z) q).card} ≤
      ((N + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have hmca := hasRSLineMCA_of_unique (cosetPoint_sq_injective hg hω)
    (by simpa only [Fintype.card_fin] using huniq)
  simpa only [Fintype.card_fin, mul_one] using
    whir_sumcheck_fold_soundness_of_mca hg h2 hω hmca w σ f hfar h hh_deg hh_sum

/-- **Unconditional beyond-unique-decoding WHIR sumcheck-folding round soundness:**
whenever `2 ^ m ≤ N`, `a ≤ N`, and `(1 - (N - a) / N) ^ 3 > (2 ^ m - 1) / N`, escape probability of
one WHIR sumcheck-folding round is bounded via `LinearCodeIOPP.unweighted_mca_line_beyond_unique`.
-/
theorem whir_sumcheck_fold_soundness_beyond_unique [Fintype F] {g ω : F} {N m a : ℕ}
    (hg : g ≠ 0) (h2 : (2 : F) ≠ 0) (hω : IsPrimitiveRoot ω (2 * N))
    (hkn : 2 ^ m ≤ N) (ha : a ≤ N)
    (hgap : 0 < (1 - ((N - a : ℕ) : ℝ) / N) ^ 3 - (1 - ((N - 2 ^ m + 1 : ℕ) : ℝ) / N))
    (w : (Fin (m + 1) → Bool) → F) (σ : F) (f : Fin (2 * N) → F)
    (hfar : ∀ P : F[X], P.degree < (2 ^ (m + 1) : ℕ) → hypercubeWeightSum (m + 1) w P = σ →
      (rsAgreeSet (cosetPoint g ω (2 * N)) f P).card < 2 * a)
    (h : F[X]) (hh_deg : h.degree ≤ 2) (hh_sum : h.eval 0 + h.eval 1 = σ) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {z : F | ∃ q : F[X], q.degree < (2 ^ m : ℕ) ∧
          hypercubeWeightSum m (foldWeight w z) q = h.eval z ∧
          a ≤ (rsAgreeSet (cosetPoint (g ^ 2) (ω ^ 2) N) (affineFoldWord g ω f z) q).card} ≤
      ((⌊curveMcaBound N (N - 2 ^ m + 1) 1 1 a⌋₊ +
        2 * ⌊johnsonListBound N (N - 2 ^ m + 1) (N - a)⌋₊ : ℕ) : ℝ≥0∞) /
          (Fintype.card F : ℝ≥0∞) := by
  have hmca := hasRSLineMCA_beyond_unique (cosetPoint_sq_injective hg hω) (Nat.one_le_two_pow)
    (by simpa only [Fintype.card_fin] using hkn)
    (by simpa only [Fintype.card_fin] using ha)
    (by simpa only [Fintype.card_fin] using hgap)
  simpa only [Fintype.card_fin] using
    whir_sumcheck_fold_soundness_of_mca hg h2 hω hmca w σ f hfar h hh_deg hh_sum

end SumcheckFoldSoundness

/-! ### Concrete Non-Vacuity Witnesses (`ZMod 17` Unique & `ZMod 577` Beyond-Unique) -/

private example :
    ∃ _ : Fact (Nat.Prime 17),
      ∀ (w : (Fin 2 → Bool) → ZMod 17) (σ : ZMod 17) (f : Fin 8 → ZMod 17),
        (∀ P : (ZMod 17)[X], P.degree < (4 : ℕ) → hypercubeWeightSum 2 w P = σ →
          (rsAgreeSet (cosetPoint (1 : ZMod 17) (2 : ZMod 17) 8) f P).card < 6) →
        ∀ (h : (ZMod 17)[X]), h.degree ≤ 2 → h.eval 0 + h.eval 1 = σ →
          let α4 := cosetPoint ((1 : ZMod 17) ^ 2) ((2 : ZMod 17) ^ 2) 4
          HasRSLineExactMCA α4 2 3 4 1 ∧
          (PMF.uniformOfFintype (ZMod 17)).toOuterMeasure
              {z : ZMod 17 | ∃ q : (ZMod 17)[X], q.degree < (2 : ℕ) ∧
                hypercubeWeightSum 1 (foldWeight w z) q = h.eval z ∧
                3 ≤ (rsAgreeSet α4 (affineFoldWord (1 : ZMod 17) (2 : ZMod 17) f z) q).card} ≤
            (6 : ℝ≥0∞) / 17 := by
  have hprim8 : IsPrimitiveRoot (2 : ZMod 17) 8 :=
    IsPrimitiveRoot.mk_of_lt (2 : ZMod 17) (by decide) (by decide) fun l hl hlt => by
      interval_cases l <;> decide
  have h1_ne : (1 : ZMod 17) ≠ 0 := by decide
  have h2_ne : (2 : ZMod 17) ≠ 0 := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨this, fun w σ f hfar h hh_deg hh_sum => ?_⟩
  have hinj4 : Function.Injective (cosetPoint ((1 : ZMod 17) ^ 2) ((2 : ZMod 17) ^ 2) 4) :=
    cosetPoint_sq_injective h1_ne hprim8
  refine ⟨hasRSLineExactMCA_of_unique hinj4 (by decide : Fintype.card (Fin 4) + 2 ≤ 2 * 3), ?_⟩
  have hcard : (Fintype.card (ZMod 17) : ℝ≥0∞) = 17 := by simp
  simpa only [hcard, pow_one, Nat.reduceAdd, Nat.cast_ofNat] using
    whir_sumcheck_fold_soundness_of_unique (g := (1 : ZMod 17)) (ω := (2 : ZMod 17)) (N := 4)
      (m := 1) (a := 3) h1_ne h2_ne hprim8 (by decide) w σ f hfar h hh_deg hh_sum

private example :
    ∃ _ : Fact (Nat.Prime 577),
      2 * 8 < 16 + 2 ∧
      464 + 2 * 5 < Fintype.card (ZMod 577) ∧
      HasRSLineMCA (cosetPoint ((1 : ZMod 577) ^ 2) ((33 : ZMod 577) ^ 2) 16) 2 8 464 5 ∧
      ∀ (w : (Fin 2 → Bool) → ZMod 577) (σ : ZMod 577) (f : Fin 32 → ZMod 577),
        (∀ P : (ZMod 577)[X], P.degree < (4 : ℕ) → hypercubeWeightSum 2 w P = σ →
          (rsAgreeSet (cosetPoint (1 : ZMod 577) (33 : ZMod 577) 32) f P).card < 16) →
        ∀ (h : (ZMod 577)[X]), h.degree ≤ 2 → h.eval 0 + h.eval 1 = σ →
          (PMF.uniformOfFintype (ZMod 577)).toOuterMeasure
              {z : ZMod 577 | ∃ q : (ZMod 577)[X], q.degree < (2 : ℕ) ∧
                hypercubeWeightSum 1 (foldWeight w z) q = h.eval z ∧
                8 ≤ (rsAgreeSet (cosetPoint ((1 : ZMod 577) ^ 2) ((33 : ZMod 577) ^ 2) 16)
                  (affineFoldWord (1 : ZMod 577) (33 : ZMod 577) f z) q).card} ≤
            (474 : ℝ≥0∞) / 577 := by
  have hprim32 : IsPrimitiveRoot (33 : ZMod 577) 32 :=
    IsPrimitiveRoot.mk_of_lt (33 : ZMod 577) (by decide) (by decide) fun l hl hlt => by
      interval_cases l <;> decide
  have h1_ne : (1 : ZMod 577) ≠ 0 := by decide
  have h2_ne : (2 : ZMod 577) ≠ 0 := by decide
  have hprime : Nat.Prime 577 := by
    refine Nat.prime_def.mpr ⟨by decide, fun m hm => ?_⟩
    by_cases hle : m ≤ 24
    · interval_cases m
      all_goals omega
    · obtain ⟨k, hk⟩ := hm
      have hk_le : k ≤ 23 := by nlinarith
      interval_cases k
      all_goals omega
  have hmca_val : ⌊curveMcaBound 16 15 1 1 8⌋₊ = 464 := by
    have heq : curveMcaBound 16 15 1 1 8 = (464 : ℕ) := by
      unfold curveMcaBound
      norm_num
    rw [heq, Nat.floor_natCast]
  have hlist_val : ⌊johnsonListBound 16 15 8⌋₊ = 5 := by
    have heq : johnsonListBound 16 15 8 = (5 : ℕ) := by
      unfold johnsonListBound
      norm_num
    rw [heq, Nat.floor_natCast]
  have hgap : 0 < (1 - ((16 - 8 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) ^ 3 -
      (1 - ((16 - 2 + 1 : ℕ) : ℝ) / ((16 : ℕ) : ℝ)) := by
    norm_num
  have : Fact (Nat.Prime 577) := ⟨hprime⟩
  refine ⟨this, by decide, by simp, ?_, fun w σ f hfar h hh_deg hh_sum => ?_⟩
  · have hraw := hasRSLineMCA_beyond_unique (cosetPoint_sq_injective (N := 16) h1_ne hprim32)
      (k := 2) (a := 8) (by decide) (by decide) (by decide)
      (by simpa only [Fintype.card_fin] using hgap)
    simpa only [Fintype.card_fin, Nat.reduceSub, Nat.reduceAdd, hmca_val, hlist_val] using hraw
  · have hcard : (Fintype.card (ZMod 577) : ℝ≥0∞) = 577 := by simp
    have hres := whir_sumcheck_fold_soundness_beyond_unique (g := (1 : ZMod 577))
      (ω := (33 : ZMod 577)) (N := 16) (m := 1) (a := 8) h1_ne h2_ne hprim32 (by decide)
      (by decide) (by simpa only [pow_one] using hgap) w σ f hfar h hh_deg hh_sum
    simpa only [pow_one, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, hmca_val, hlist_val, hcard,
      Nat.cast_ofNat] using hres

-- Negative boundary checks: at `N = 16, k = 8` (`ρ = 1 / 2`, `d = 9`, `a = 12`, `e = 4`), `hgap`
-- fails even at the unique-decoding boundary; at `N = 256, k = 64` (`ρ = 1 / 4`),
-- `((1 + 1 / 4) / 2) ^ 3 = 125 / 512 < 63 / 256 = (k - 1) / N`.
private example :
    ¬ (0 < (1 - 4 / 16 : ℝ) ^ 3 - (1 - 9 / 16)) ∧
    (125 : ℝ) / 512 < 63 / 256 := by
  norm_num

end Cslib.Crypto.Protocols.WHIR
