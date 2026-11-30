/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.NearNeighbor.LSH
public import CslibFrontier.Probability.LocalitySensitiveHash.Measure
import CslibFrontier.Probability.EventCount
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Real

/-!
# Probabilistic query-failure step for probability-measure LSH families

This module formalizes the probabilistic candidate-collision and query-failure step on unbucketed
point-set filtering over arbitrary probability-measure seed laws `ν : Measure ι` (after
[IndykMotwani1998] and [HarPeledIndykMotwani2012], Section 3; not a bucketed sublinear approximate
near-neighbour data structure, tracked in #3361).

`CslibFrontier.DataStructure.NearNeighbor.LSH` proves the discrete `PMF ι` query-failure bounds on
the unbucketed `candidates`, `query`, and `queryRepeat` definitions with parameter functions `rho`,
`numHashes`, and `numTables`. Here the failure bounds are extended to independent table seeds drawn
via `Measure.pi` under the measurability assumption `{i | g i x = g i q}`; Word-RAM hash buckets,
seed storage, and sublinear `O(n ^ ρ)` query running time remain open in #3361.

## Main results

* `Cslib.DataStructure.NearNeighbor.lintegral_pi_countP_candidates_le`: expected far colliding
  candidates over `L` independent tables is at most `L |P| P₂`.
* `Cslib.DataStructure.NearNeighbor.measureReal_query_eq_none_le`: probabilistic query-failure step
  `(1 - P₁) ^ L + L |P| P₂ / T` on unbucketed `candidates` for probability-measure table seeds.
* `Cslib.DataStructure.NearNeighbor.measureReal_query_andHash_eq_none_le`: AND-table query-failure
  step `(1 - p₁ ^ k) ^ L + L |P| p₂ ^ k / T`.
* `Cslib.DataStructure.NearNeighbor.measureReal_query_numTables_eq_none_le`: explicit-parameter
  query-failure step `≤ e⁻¹ + 1 / 3` with `numHashes`, `numTables`, and `3 L`.
* `Cslib.DataStructure.NearNeighbor.measureReal_queryRepeat_numTables_eq_none_le`: `R` independent
  repetitions all fail with probability at most `(e⁻¹ + 1 / 3) ^ R`.

## References

* [P. Indyk, R. Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse of
  Dimensionality*][IndykMotwani1998]
* [S. Har-Peled, P. Indyk, R. Motwani, *Approximate Nearest Neighbor: Towards Removing the Curse
  of Dimensionality*][HarPeledIndykMotwani2012], Section 3.
-/

public section

namespace Cslib.DataStructure.NearNeighbor

open Cslib.Probability MeasureTheory
open scoped ENNReal

variable {ι X Y : Type*} [MeasurableSpace ι] [DecidableEq Y]

/-- A list count of far colliding candidates in a single table is measurable and bounded in
expectation by `P.length * ENNReal.ofReal P₂`. -/
private theorem measurable_and_lintegral_table_le {far : X → X → Prop} [DecidableRel far]
    (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → X → Y) (L : ℕ) (P : List X) (q : X)
    {P₂ : ℝ} (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q})
    (hfar : ∀ x ∈ P, far x q → measureCollisionProb ν g x q ≤ P₂) (j : Fin L) :
    Measurable (fun s : Fin L → ι =>
        ((P.countP fun x => decide (g (s j) x = g (s j) q ∧ far x q) : ℕ) : ℝ≥0∞)) ∧
      ∫⁻ s, ((P.countP fun x => decide (g (s j) x = g (s j) q ∧ far x q) : ℕ) : ℝ≥0∞)
          ∂(Measure.pi fun _ : Fin L => ν) ≤ P.length * ENNReal.ofReal P₂ := by
  refine measurable_and_lintegral_countP_le (Measure.pi fun _ : Fin L => ν)
    (fun s x => g (s j) x = g (s j) q ∧ far x q) (ENNReal.ofReal P₂) P (fun x hx => ?_)
    (fun x hx => ?_) <;> by_cases hxf : far x q
  · simpa [hxf, Set.preimage] using
      measurable_pi_apply (X := fun _ : Fin L => ι) j (hmeas x hx)
  · simp [hxf]
  · have hset : {s : Fin L → ι | g (s j) x = g (s j) q ∧ far x q} =
        Set.pi Set.univ fun k : Fin L => if k = j then {i | g i x = g i q} else Set.univ := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, hxf, and_true]
      exact ⟨fun hs k => by split_ifs with h <;> simp [h, hs], fun h => by simpa using h j⟩
    simp only [hset, Measure.pi_pi, apply_ite (fun s => ν s), measure_univ, Finset.prod_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hfar x hx hxf))
  · simp [hxf]

/-- Expected far-candidate step for probability-measure seeds on unbucketed `candidates` (#3361):
over `L` independent table seeds, the expected number of far colliding candidates is at most
`L * |P| * P₂`. -/
theorem lintegral_pi_countP_candidates_le {far : X → X → Prop} [DecidableRel far]
    (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → X → Y) (L : ℕ) (P : List X) (q : X)
    {P₂ : ℝ} (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q})
    (hfar : ∀ x ∈ P, far x q → measureCollisionProb ν g x q ≤ P₂) :
    Measurable (fun s : Fin L → ι =>
        (((candidates g s P q).countP fun y => decide (far y q) : ℕ) : ℝ≥0∞)) ∧
      ∫⁻ s, (((candidates g s P q).countP fun y => decide (far y q) : ℕ) : ℝ≥0∞)
          ∂(Measure.pi fun _ : Fin L => ν) ≤ L * (P.length * ENNReal.ofReal P₂) := by
  simp only [countP_candidates, Nat.cast_sum]
  have htab := measurable_and_lintegral_table_le (far := far) ν g L P q hmeas hfar
  refine ⟨Finset.measurable_sum _ fun j _ => (htab j).1, ?_⟩
  rw [lintegral_finsetSum _ fun j _ => (htab j).1]
  exact (Finset.sum_le_sum fun j _ => (htab j).2).trans_eq (by simp)

/-- Probabilistic query-failure step for probability-measure seeds on unbucketed point-set filtering
(after [IndykMotwani1998]; not a bucketed sublinear near-neighbour data structure, #3361): with `L`
independent tables drawn from `ν` and stop limit `T > 0`, `query` returns `none` with probability at
most `(1 - P₁) ^ L + L * |P| * P₂ / T`. -/
theorem measureReal_query_eq_none_le {far : X → X → Prop} [DecidableRel far]
    (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → X → Y) (L : ℕ) {T : ℕ} (hT : 0 < T)
    {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P) (hnf : ¬ far x₀ q) {P₁ P₂ : ℝ}
    (hmeas : ∀ x ∈ P, MeasurableSet {i | g i x = g i q})
    (hP₁ : P₁ ≤ measureCollisionProb ν g x₀ q) (hP₂ : 0 ≤ P₂)
    (hfar : ∀ x ∈ P, far x q → measureCollisionProb ν g x q ≤ P₂) :
    (Measure.pi fun _ : Fin L => ν).real {s | query g far s T P q = none} ≤
      (1 - P₁) ^ L + L * P.length * P₂ / T := by
  set μ := Measure.pi fun _ : Fin L => ν
  set A : Set (Fin L → ι) := Set.pi Set.univ fun _ : Fin L => {i | g i x₀ = g i q}ᶜ
  set f : (Fin L → ι) → ℝ≥0∞ := fun s =>
    (((candidates g s P q).countP fun y => decide (far y q) : ℕ) : ℝ≥0∞)
  set B : Set (Fin L → ι) := {s | (T : ℝ≥0∞) ≤ f s}
  have hsub : {s | query g far s T P q = none} ⊆ A ∪ B := by
    intro s hs
    by_cases hj : ∃ j, g (s j) x₀ = g (s j) q
    · exact Or.inr (show (T : ℝ≥0∞) ≤ f s from Nat.cast_le.2 (le_countP_candidates hx₀ hnf hj hs))
    · exact Or.inl fun j _ hj' => hj ⟨j, hj'⟩
  have hA : μ A = ν {i | g i x₀ = g i q}ᶜ ^ L := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hfm, hfl⟩ := lintegral_pi_countP_candidates_le ν g L P q hmeas hfar
  have hB : μ B ≤ L * (P.length * ENNReal.ofReal P₂) / T := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hT.ne'))
      (Or.inl (ENNReal.natCast_ne_top T)), mul_comm]
    exact (mul_meas_ge_le_lintegral hfm (T : ℝ≥0∞)).trans hfl
  have hcompl : (ν {i | g i x₀ = g i q}ᶜ).toReal = 1 - measureCollisionProb ν g x₀ q := by
    rw [← measureReal_def, probReal_compl_eq_one_sub (hmeas x₀ hx₀), measureCollisionProb]
  have hBfin : L * (P.length * ENNReal.ofReal P₂) / (T : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top))
      (by exact_mod_cast hT.ne')
  have hle : μ {s | query g far s T P q = none} ≤
      ν {i | g i x₀ = g i q}ᶜ ^ L + L * (P.length * ENNReal.ofReal P₂) / T :=
    (measure_mono hsub).trans ((measure_union_le A B).trans (add_le_add hA.le hB))
  ennreal_to_real at hle
  refine hle.trans ?_
  rw [hcompl, ← mul_assoc]
  have h1 := sub_nonneg.2 (measureCollisionProb_le_one ν g x₀ q)
  gcongr

/-- Probabilistic AND-table query-failure step for probability-measure seeds on unbucketed
point-set filtering (after [IndykMotwani1998]; #3361):
`(1 - p₁ ^ k) ^ L + L * |P| * p₂ ^ k / T`. -/
theorem measureReal_query_andHash_eq_none_le {near far : X → X → Prop} [DecidableRel far]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (measureCollisionProb seed hash) near far p₁ p₂) (hp₂ : 0 ≤ p₂)
    (hp : p₂ < p₁) (k L : ℕ) {T : ℕ} (hT : 0 < T) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q}) (hnear : near x₀ q) :
    (Measure.pi fun _ : Fin L => Measure.pi fun _ : Fin k => seed).real
        {s | query (andHash hash k) far s T P q = none} ≤
      (1 - p₁ ^ k) ^ L + L * P.length * p₂ ^ k / T := by
  have hk := h.measureAnd (hp₂.trans hp.le) k
  exact measureReal_query_eq_none_le _ _ L hT hx₀ (h.not_far hp hnear)
    (fun x hx => measurableSet_andHash_eq hash k (hmeas x hx))
    (hk.le_of_near x₀ q hnear) (pow_nonneg hp₂ k) fun x _ hx => hk.le_of_far x q hx

/-- Probabilistic query-failure step with explicit parameters for probability-measure seeds on
unbucketed point-set filtering (after [HarPeledIndykMotwani2012], Theorem 3.4; not a bucketed
sublinear near-neighbour data structure, #3361): with `k = numHashes |P| p₂`,
`L = numTables |P| p₁ p₂`, and stop limit `T = 3 * L`, `query` returns `none` with probability at
most `exp (-1) + 1 / 3`. -/
theorem measureReal_query_numTables_eq_none_le {near far : X → X → Prop} [DecidableRel far]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (measureCollisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q}) (hnear : near x₀ q) :
    (Measure.pi fun _ : Fin (numTables P.length p₁ p₂) =>
        Measure.pi fun _ : Fin (numHashes P.length p₂) => seed).real
        {s | query (andHash hash (numHashes P.length p₂)) far s (3 * numTables P.length p₁ p₂)
          P q = none} ≤ Real.exp (-1) + 1 / 3 := by
  obtain ⟨hL, hnum⟩ := numTables_failure_bound_le (List.length_pos_of_mem hx₀) hp₂ hp₂₁ hp₁
  refine (measureReal_query_andHash_eq_none_le h hp₂.le hp₂₁ (numHashes P.length p₂)
    (numTables P.length p₁ p₂) (by omega) hx₀ hmeas hnear).trans ?_
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnum

/-- Under product probability-measure seeds, `R` independent instances of the unbucketed `query`
model all return `none` with the `R`-th power of a single instance's failure probability
(#3361). -/
theorem measureReal_queryRepeat_eq_none {far : X → X → Prop} [DecidableRel far]
    (ν : Measure ι) [IsProbabilityMeasure ν] (g : ι → X → Y) (R L T : ℕ) (P : List X) (q : X) :
    (Measure.pi fun _ : Fin R => Measure.pi fun _ : Fin L => ν).real
        {s | queryRepeat g far s T P q = none} =
      ((Measure.pi fun _ : Fin L => ν).real {s | query g far s T P q = none}) ^ R := by
  have hset : {s : Fin R → Fin L → ι | queryRepeat g far s T P q = none} =
      Set.pi Set.univ fun _ : Fin R => {t | query g far t T P q = none} :=
    Set.ext fun s => by simp [queryRepeat_eq_none_iff]
  rw [measureReal_def, hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def]

/-- Probabilistic repetition step for probability-measure seeds on unbucketed point-set filtering
(#3361): `R` independent instances of `query` all return `none` with probability at most
`(e⁻¹ + 1 / 3) ^ R`. -/
theorem measureReal_queryRepeat_numTables_eq_none_le {near far : X → X → Prop} [DecidableRel far]
    {seed : Measure ι} [IsProbabilityMeasure seed] {hash : ι → X → Y} {p₁ p₂ : ℝ}
    (h : IsLocalitySensitive (measureCollisionProb seed hash) near far p₁ p₂) (hp₂ : 0 < p₂)
    (hp₂₁ : p₂ < p₁) (hp₁ : p₁ ≤ 1) (R : ℕ) {P : List X} {q x₀ : X} (hx₀ : x₀ ∈ P)
    (hmeas : ∀ x ∈ P, MeasurableSet {i | hash i x = hash i q}) (hnear : near x₀ q) :
    (Measure.pi fun _ : Fin R => Measure.pi fun _ : Fin (numTables P.length p₁ p₂) =>
        Measure.pi fun _ : Fin (numHashes P.length p₂) => seed).real
        {s | queryRepeat (andHash hash (numHashes P.length p₂)) far s
          (3 * numTables P.length p₁ p₂) P q = none} ≤
      (Real.exp (-1) + 1 / 3) ^ R := by
  rw [measureReal_queryRepeat_eq_none]
  exact pow_le_pow_left₀ measureReal_nonneg
    (measureReal_query_numTables_eq_none_le h hp₂ hp₂₁ hp₁ hx₀ hmeas hnear) R

end Cslib.DataStructure.NearNeighbor
