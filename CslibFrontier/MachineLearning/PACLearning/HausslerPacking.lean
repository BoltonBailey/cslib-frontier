/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.DualVCDimension
public import CslibFrontier.MachineLearning.PACLearning.GrowthFunction
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.MachineLearning.PACLearning.Packing
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Haussler's Sphere-Packing Lemma for VC Classes

Subsampling alone bounds an `ε`-separated set of labelings of VC dimension `d` by Dudley's
`O((1 / ε) ^ (2 d))` (`card_le_div_pow_of_le_hammingDist` in
`CslibFrontier/MachineLearning/PACLearning/Packing.lean`), losing a factor of `2` in the exponent.
Haussler [Haussler1995] sharpened the exponent to the optimal `d`, proving that every `ε`-separated
subset `P ⊆ {0, 1}^m` whose shattered sets have size at most `d` satisfies

`|P| ≤ e (d + 1) (2 e / ε) ^ d`.

This module formalizes Haussler's sphere-packing bound and its Hamming covering-net corollary:

1. **Weighted one-inclusion shifting inequality** (`sum_min_update_le_mul_sum`): a weighted
   coordinate-shifting strengthening of the hypercube edge-density bound in [Haussler1995]. For any
   nonnegative weight `μ : (ι → Bool) → ℝ` whose positive support shatters no finite set of more
   than `d` coordinates, the sum of `min (μ f) (μ (update f i true))` over all hypercube edges is
   at most `d · ∑ f, μ f`. Coordinate shifting replaces `μ` on `Fin (n + 1) → Bool` by pointwise
   `max` and `min` across coordinate `0`, whose supports shatter at most `d` and `d - 1`
   coordinates respectively.
2. **Harmonic-mean edge bound** (`sum_harmonic_update_le_two_mul_sum`): since
   `2 a b / (a + b) ≤ 2 min a b` for `a, b ≥ 0`, the harmonic-mean edge sum is at most
   `2 d · ∑ f, μ f`, obtained directly from the weighted shifting step without an edge-orientation
   argument.
3. **Random-projection fiber gap** (`mul_sub_expect_card_image_le`): applying the harmonic-mean
   bound to fiber multiplicities of `P` on uniform `(r + 1)`-tuples `t : Fin (r + 1) → Fin m`
   (sampled *with replacement*, so the argument allows `r = ⌊2 (d + 1) / ε⌋₊` even when `r ≥ m`)
   and counting within-fiber disagreements across the `(r + 1)`-st coordinate yields
   `((r + 1) ε - 2 d) |P| ≤ (r + 1) ε · 𝔼_s [|P|_s|]`.
4. **Haussler's Boolean `n`-cube sphere-packing theorem**
   (`card_le_exp_mul_add_one_mul_pow_of_setShatters`, `card_le_exp_mul_add_one_mul_pow`,
   [Haussler1995]): choosing `r = ⌊2 (d + 1) / ε⌋₊` and bounding `|P|_s|` by
   `growthFunction_le_exp_mul_pow` at `T = 2 / ε` gives `|P| ≤ e (d + 1) (2 e / ε) ^ d` for
   `0 < ε ≤ 1`, along with the `vcDim` form and the maximal-packing covering-net bound
   (`exists_covering_haussler`). The 1995 *J. Combin. Theory Ser. A* PDF has not been inspected
   firsthand here, so internal lemma/theorem numbers are omitted; the general `L¹(P)` probability-
   measure extension remains open under #4920.

## Main definitions

- `hypercubeEdgeMinSum μ`: sum of `min (μ f) (μ (Function.update f i true))` over hypercube edges
  `(i, f)` with `f i = false`.

## Main results

- `sum_min_update_le_mul_sum`: `hypercubeEdgeMinSum μ ≤ d * ∑ f, μ f` when `{f | 0 < μ f}` shatters
  no finite set of size exceeding `d`.
- `sum_harmonic_update_le_two_mul_sum`: harmonic-mean hypercube edge inequality.
- `mul_sub_expect_card_image_le`: `((r + 1) ε - 2 d) |P| ≤ (r + 1) ε · 𝔼_s [|P|_s|]`.
- `card_le_exp_mul_add_one_mul_pow_of_setShatters`, `card_le_exp_mul_add_one_mul_pow`,
  `card_le_exp_mul_vcDim_add_one_mul_pow`: Haussler's `e (d + 1) (2 e / ε) ^ d` packing bound.
- `exists_covering_haussler`: `ε m`-Hamming covering net of size at most `e (d + 1) (2 e / ε) ^ d`.

## References

* [D. Haussler, *Sphere Packing Numbers for Subsets of the Boolean `n`-Cube with Bounded
  Vapnik-Chervonenkis Dimension*][Haussler1995]
* [R. Vershynin, *High-Dimensional Probability*][Vershynin2018], Section 8.3
-/

public section

open Finset

namespace Cslib.MachineLearning.PACLearning

variable {α ι : Type*}

/-! ### 1. Weighted hypercube min-edge shifting inequality -/

/-- Sum of `min (μ f) (μ (Function.update f i true))` across all undirected hypercube edges `(i, f)`
with `f i = false` (weighted analogue of the hypercube edge count in [Haussler1995]). -/
noncomputable def hypercubeEdgeMinSum [DecidableEq ι] [Fintype ι] (μ : (ι → Bool) → ℝ) : ℝ :=
  ∑ i : ι, ∑ f : ι → Bool,
    if f i = false then min (μ f) (μ (Function.update f i true)) else 0

/-- The edge-minimum sum counts each edge at its endpoint with coordinate `i` equal to `false`. -/
theorem hypercubeEdgeMinSum_eq_sum [DecidableEq ι] [Fintype ι] (μ : (ι → Bool) → ℝ) :
    hypercubeEdgeMinSum μ = ∑ i : ι, ∑ f : ι → Bool,
      if f i = false then min (μ f) (μ (Function.update f i true)) else 0 := by
  rw [hypercubeEdgeMinSum]

private theorem min_add_min_le_min_max_add_min_min (a₀ a₁ b₀ b₁ : ℝ) :
    min a₀ b₀ + min a₁ b₁ ≤ min (max a₀ a₁) (max b₀ b₁) + min (min a₀ a₁) (min b₀ b₁) := by
  grind

private theorem arrowCongr_update {κ β : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (g : ι → β) (j : ι) (b : β) :
    Equiv.arrowCongr e (Equiv.refl β) (Function.update g j b) =
      Function.update (Equiv.arrowCongr e (Equiv.refl β) g) (e j) b := by
  ext x
  by_cases hx : x = e j
  · subst hx
    simp [Equiv.arrowCongr]
  · have hxj : e.symm x ≠ j := fun h => hx (by rw [← h, Equiv.apply_symm_apply])
    simp [Equiv.arrowCongr, hx, hxj]

private noncomputable def harm (a b : ℝ) : ℝ := 2 * a * b / (a + b)

private theorem sum_fin_succ_bool {n : ℕ} (Φ : (Fin (n + 1) → Bool) → ℝ) :
    (∑ f : Fin (n + 1) → Bool, Φ f) =
      ∑ g : Fin n → Bool, (Φ (Fin.cons false g) + Φ (Fin.cons true g)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, sum_add_distrib]
  exact add_comm _ _

private theorem setShatters_cons_both {n : ℕ} {S : Set (Fin (n + 1) → Bool)} {W : Set (Fin n)}
    (hW : SetShatters {g | Fin.cons false g ∈ S ∧ Fin.cons true g ∈ S} W) :
    SetShatters S (insert 0 (Fin.succ '' W)) := by
  classical
  intro T hT
  obtain ⟨g, ⟨hg0, hg1⟩, hgT⟩ := hW (W ∩ Fin.succ ⁻¹' T) Set.inter_subset_left
  refine ⟨Fin.cons (decide ((0 : Fin (n + 1)) ∈ T)) g,
    by cases decide ((0 : Fin (n + 1)) ∈ T) <;> [exact hg0; exact hg1], Set.ext fun x => ?_⟩
  rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
  · simp
  · have hgi := congrArg (i ∈ ·) hgT
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_image, Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right,
      Fin.cons_succ] at hgi ⊢
    refine ⟨fun ⟨hg, hi⟩ => (hgi.mp ⟨hg, hi⟩).2, fun hiT => ?_⟩
    have hiW : i ∈ W := by simpa [Fin.succ_ne_zero] using hT hiT
    exact ⟨(hgi.mpr ⟨hiW, hiT⟩).1, hiW⟩

private theorem sum_min_update_fin_le :
    ∀ {n d : ℕ} {μ : (Fin n → Bool) → ℝ},
      (∀ f, 0 ≤ μ f) →
      (∀ W : Finset (Fin n), SetShatters {f : Fin n → Bool | 0 < μ f} ↑W → W.card ≤ d) →
      hypercubeEdgeMinSum μ ≤ d * ∑ f : Fin n → Bool, μ f
  | 0, d, μ, hμ, _ => by
    rw [show hypercubeEdgeMinSum μ = 0 by simp [hypercubeEdgeMinSum]]
    exact mul_nonneg (Nat.cast_nonneg d) (sum_nonneg fun f _ => hμ f)
  | n + 1, d, μ, hμ, hsh => by
    let μ_max : (Fin n → Bool) → ℝ := fun g => max (μ (Fin.cons false g)) (μ (Fin.cons true g))
    let μ_min : (Fin n → Bool) → ℝ := fun g => min (μ (Fin.cons false g)) (μ (Fin.cons true g))
    have hmax_nonneg : ∀ g, 0 ≤ μ_max g := fun g => le_max_of_le_left (hμ _)
    have hmin_nonneg : ∀ g, 0 ≤ μ_min g := fun g => le_min (hμ _) (hμ _)
    have hsum_total : (∑ f : Fin (n + 1) → Bool, μ f) =
        (∑ g : Fin n → Bool, μ_max g) + ∑ g : Fin n → Bool, μ_min g := by
      rw [sum_fin_succ_bool, ← sum_add_distrib]
      exact sum_congr rfl fun g _ => (max_add_min _ _).symm
    have hstep : hypercubeEdgeMinSum μ ≤
        (∑ g : Fin n → Bool, μ_min g) +
          (hypercubeEdgeMinSum μ_max + hypercubeEdgeMinSum μ_min) := by
      rw [hypercubeEdgeMinSum, Fin.sum_univ_succ]
      refine add_le_add ?_ ?_
      · rw [sum_fin_succ_bool]
        exact (sum_congr rfl fun g _ => by
          simp only [Fin.cons_zero, Fin.update_cons_zero, ↓reduceIte, Bool.true_eq_false, add_zero,
            μ_min]).le
      · rw [hypercubeEdgeMinSum, hypercubeEdgeMinSum, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [sum_fin_succ_bool, ← sum_add_distrib]
        refine sum_le_sum fun g _ => ?_
        simp only [Fin.cons_succ, ← Fin.cons_update]
        split_ifs with hgj
        · exact min_add_min_le_min_max_add_min_min _ _ _ _
        · simp
    have hsh_max : ∀ W : Finset (Fin n),
        SetShatters {g : Fin n → Bool | 0 < μ_max g} ↑W → W.card ≤ d := fun W hW =>
      (hW.superset (C' := Fin.tail '' {f : Fin (n + 1) → Bool | 0 < μ f}) fun g hg => by
        rcases lt_max_iff.mp (show 0 < μ_max g from hg) with hg0 | hg1
        · exact ⟨Fin.cons false g, hg0, by simp [Fin.tail_cons]⟩
        · exact ⟨Fin.cons true g, hg1, by simp [Fin.tail_cons]⟩).card_le_of_comp hsh
    have hsh_min : ∀ W : Finset (Fin n),
        SetShatters {g : Fin n → Bool | 0 < μ_min g} ↑W → W.card + 1 ≤ d := fun W hW => by
      have h0not : (0 : Fin (n + 1)) ∉ W.map (Fin.succEmb n) := by
        simp [Fin.succ_ne_zero]
      have hsh' : SetShatters {f : Fin (n + 1) → Bool | 0 < μ f}
          ↑(insert 0 (W.map (Fin.succEmb n))) := by
        rw [coe_insert, coe_map]
        exact setShatters_cons_both
          (hW.superset fun _ hg => lt_min_iff.mp (show 0 < μ_min _ from hg))
      simpa only [card_insert_of_notMem h0not, card_map] using hsh _ hsh'
    rcases d with _ | d
    · have hmin_zero : ∀ g : Fin n → Bool, μ_min g = 0 := fun g =>
        le_antisymm (not_lt.mp fun hpos => by
          have := hsh_min ∅ fun T hT =>
            ⟨g, hpos, by simp [Set.subset_empty_iff.mp (by simpa using hT)]⟩
          omega) (hmin_nonneg g)
      have ih_max := sum_min_update_fin_le (d := 0) hmax_nonneg hsh_max
      have he_min : hypercubeEdgeMinSum μ_min = 0 := by simp [hypercubeEdgeMinSum, hmin_zero]
      have hs_min : (∑ g : Fin n → Bool, μ_min g) = 0 := by simp [hmin_zero]
      cast_linarith [hstep]
    · have ih_max := sum_min_update_fin_le (d := d + 1) hmax_nonneg hsh_max
      have ih_min := sum_min_update_fin_le (d := d) hmin_nonneg fun W hW =>
        Nat.le_of_succ_le_succ (hsh_min W hW)
      cast_nlinarith [hstep, hsum_total]

/-- **Weighted hypercube edge-density inequality** (a weighted coordinate-shifting strengthening of
the edge-density lemma in [Haussler1995]): if `μ : (ι → Bool) → ℝ` is nonnegative and its support
`{f | 0 < μ f}` shatters no finite set of more than `d` coordinates, then
`hypercubeEdgeMinSum μ ≤ d * ∑ f, μ f`. -/
theorem sum_min_update_le_mul_sum [DecidableEq ι] [Fintype ι] {d : ℕ} {μ : (ι → Bool) → ℝ}
    (hμ : ∀ f, 0 ≤ μ f)
    (hsh : ∀ W : Finset ι, SetShatters {f : ι → Bool | 0 < μ f} ↑W → W.card ≤ d) :
    hypercubeEdgeMinSum μ ≤ d * ∑ f : ι → Bool, μ f := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ef : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  let μ' : (Fin (Fintype.card ι) → Bool) → ℝ := fun g => μ (ef g)
  have hedge_eq : hypercubeEdgeMinSum μ' = hypercubeEdgeMinSum μ := by
    rw [hypercubeEdgeMinSum, hypercubeEdgeMinSum, ← e.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    rw [← ef.sum_comp]
    refine sum_congr rfl fun g _ => ?_
    have hefg : (ef g) (e j) = g j := by simp [ef, Equiv.arrowCongr]
    simp only [μ', hefg]
    rw [show Function.update (ef g) (e j) true = ef (Function.update g j true) from
      (arrowCongr_update e g j true).symm]
  rw [← hedge_eq, ← ef.sum_comp μ]
  exact sum_min_update_fin_le (fun g => hμ (ef g)) fun W hW =>
    (hW.superset (C' := (fun f : ι → Bool => f ∘ e) '' {f : ι → Bool | 0 < μ f})
      fun g hg => ⟨ef g, hg, funext fun j => by simp [ef, Equiv.arrowCongr]⟩).card_le_of_comp hsh

/-- Harmonic-mean hypercube edge inequality: under the hypotheses of `sum_min_update_le_mul_sum`,
`∑ i, ∑ f, (if f i = false then 2 μ(f) μ(f⊕e_i) / (μ(f) + μ(f⊕e_i)) else 0) ≤ 2 d ∑ f, μ(f)`. -/
theorem sum_harmonic_update_le_two_mul_sum [DecidableEq ι] [Fintype ι] {d : ℕ}
    {μ : (ι → Bool) → ℝ} (hμ : ∀ f, 0 ≤ μ f)
    (hsh : ∀ W : Finset ι, SetShatters {f : ι → Bool | 0 < μ f} ↑W → W.card ≤ d) :
    (∑ i : ι, ∑ f : ι → Bool,
      if f i = false then
        2 * μ f * μ (Function.update f i true) / (μ f + μ (Function.update f i true))
      else 0) ≤ 2 * d * ∑ f : ι → Bool, μ f := by
  have hle : (∑ i : ι, ∑ f : ι → Bool, if f i = false then
      harm (μ f) (μ (Function.update f i true)) else 0) ≤ 2 * hypercubeEdgeMinSum μ := by
    simp only [hypercubeEdgeMinSum, mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun f _ => ?_
    split_ifs with hfi
    · have ha : 0 ≤ μ f := hμ f
      have hb : 0 ≤ μ (Function.update f i true) := hμ _
      rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
      · simp [harm, show μ f = 0 by linarith, hb]
      · rw [harm, div_le_iff₀ hab]
        rcases le_total (μ f) (μ (Function.update f i true)) with h | h <;>
          simp only [min_eq_left, min_eq_right, h] <;> nlinarith
    · simp
  unfold harm at hle
  linarith [sum_min_update_le_mul_sum hμ hsh]

/-! ### 2. Random-projection fiber gap and Haussler's sphere-packing bound -/

private def fiberCount {m n : ℕ} (P : Finset (Fin m → Bool)) (t : Fin n → Fin m)
    (f : Fin n → Bool) : ℝ :=
  ((P.filter fun u => u ∘ t = f).card : ℝ)

private noncomputable def coordHarmonic {m n : ℕ} (P : Finset (Fin m → Bool)) (t : Fin n → Fin m)
    (i : Fin n) : ℝ :=
  ∑ f : Fin n → Bool,
    if f i = false then harm (fiberCount P t f) (fiberCount P t (Function.update f i true)) else 0

private theorem sum_fiberCount_eq_card {m n : ℕ} (P : Finset (Fin m → Bool))
    (t : Fin n → Fin m) :
    (∑ f : Fin n → Bool, fiberCount P t f) = P.card := by
  rw [show (∑ f : Fin n → Bool, fiberCount P t f) =
      ↑(∑ f : Fin n → Bool, (P.filter fun u => u ∘ t = f).card) from (Nat.cast_sum ..).symm]
  exact congrArg Nat.cast (card_eq_sum_card_fiberwise (f := fun u : Fin m → Bool => u ∘ t)
    (t := Finset.univ) fun _ _ => mem_univ _).symm

private theorem sum_coordHarmonic_eq_zero {m r : ℕ} (P : Finset (Fin m → Bool))
    (k : Fin (r + 1)) :
    (∑ t : Fin (r + 1) → Fin m, coordHarmonic P t k) =
      ∑ t : Fin (r + 1) → Fin m, coordHarmonic P t 0 := by
  let σ : Fin (r + 1) ≃ Fin (r + 1) := Equiv.swap 0 k
  let et : (Fin (r + 1) → Fin m) ≃ (Fin (r + 1) → Fin m) :=
    Equiv.arrowCongr σ (Equiv.refl (Fin m))
  let ef : (Fin (r + 1) → Bool) ≃ (Fin (r + 1) → Bool) :=
    Equiv.arrowCongr σ (Equiv.refl Bool)
  rw [← et.sum_comp]
  refine sum_congr rfl fun t _ => (ef.sum_comp _).symm.trans <| sum_congr rfl fun f _ => ?_
  have hfib (g : Fin (r + 1) → Bool) : fiberCount P (et t) (ef g) = fiberCount P t g :=
    congrArg Nat.cast <| congrArg Finset.card <| Finset.filter_congr fun u _ =>
      ⟨fun h => funext fun j => by simpa [et, ef, Equiv.arrowCongr] using congrFun h (σ j),
       fun h => funext fun j => by simpa [et, ef, Equiv.arrowCongr] using congrFun h (σ.symm j)⟩
  rw [show (ef f) k = f 0 by simp [ef, Equiv.arrowCongr, σ],
    show Function.update (ef f) k true = ef (Function.update f 0 true) by
      simpa [σ] using (arrowCongr_update σ f 0 true).symm,
    hfib f, hfib (Function.update f 0 true)]

private theorem two_mul_card_false_mul_card_true_eq_sum_ne {m : ℕ}
    (Q : Finset (Fin m → Bool)) (i : Fin m) :
    2 * (Q.filter fun u => u i = false).card * (Q.filter fun u => u i = true).card =
      ∑ u ∈ Q, ∑ v ∈ Q, if u i ≠ v i then 1 else 0 := by
  have hinner (u : Fin m → Bool) :
      (∑ v ∈ Q, if u i ≠ v i then 1 else 0) = (Q.filter fun v => v i = !u i).card := by
    rw [← card_filter]
    congr 1
    ext v
    cases u i <;> cases v i <;> simp
  simp_rw [hinner]
  rw [← sum_filter_add_sum_filter_not Q (fun u => u i = false),
    show (Q.filter fun u => ¬ u i = false) = Q.filter fun u => u i = true from
      filter_congr fun _ _ => by simp,
    sum_congr rfl fun _ hu => congrArg (fun b => (Q.filter fun v => v i = !b).card)
      (mem_filter.mp hu).2,
    sum_congr rfl fun _ hu => congrArg (fun b => (Q.filter fun v => v i = !b).card)
      (mem_filter.mp hu).2,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  simp only [Bool.not_false, Bool.not_true]
  ring

private theorem sum_coordHarmonic_zero_ge {m r : ℕ} (P : Finset (Fin m → Bool)) {ε : ℝ}
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) (s : Fin r → Fin m) :
    ε * m * ((P.card : ℝ) - (P.image (fun u => u ∘ s)).card) ≤
      ∑ i : Fin m, coordHarmonic P (Fin.cons i s) 0 := by
  classical
  let V := P.image fun u => u ∘ s
  have hsum_le : (∑ w ∈ V, ∑ i : Fin m,
      harm (fiberCount P (Fin.cons i s) (Fin.cons false w))
        (fiberCount P (Fin.cons i s) (Fin.cons true w))) ≤
      ∑ i : Fin m, coordHarmonic P (Fin.cons i s) 0 := by
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [coordHarmonic, sum_fin_succ_bool]
    simpa only [Fin.cons_zero, Fin.update_cons_zero, ↓reduceIte, Bool.true_eq_false, add_zero] using
      sum_le_univ_sum_of_nonneg (s := V) fun w => by
        unfold harm fiberCount
        positivity
  refine le_trans ?_ hsum_le
  have hfib_sum : (∑ w ∈ V, ((P.filter fun u => u ∘ s = w).card : ℝ)) = P.card := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise (f := fun u : Fin m → Bool => u ∘ s)
      (t := V) fun _ hu => mem_image_of_mem _ hu).symm
  rw [show ε * m * ((P.card : ℝ) - V.card) =
      ∑ w ∈ V, ε * m * (((P.filter fun u => u ∘ s = w).card : ℝ) - 1) by
        rw [← mul_sum, sum_sub_distrib, hfib_sum, sum_const, nsmul_eq_mul, mul_one]]
  refine sum_le_sum fun w hw => ?_
  let Q := P.filter fun u => u ∘ s = w
  obtain ⟨u₀, hu₀P, hu₀w⟩ := mem_image.mp hw
  have hfib_eq (i : Fin m) (b : Bool) :
      fiberCount P (Fin.cons i s) (Fin.cons b w) = ((Q.filter fun u => u i = b).card : ℝ) :=
    congrArg Nat.cast <| congrArg Finset.card <| Finset.ext fun u => by
      simp only [Q, mem_filter, funext_iff, Function.comp_apply, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ]
      tauto
  have hden_eq (i : Fin m) :
      fiberCount P (Fin.cons i s) (Fin.cons false w) +
        fiberCount P (Fin.cons i s) (Fin.cons true w) = (Q.card : ℝ) := by
    rw [hfib_eq i false, hfib_eq i true, ← Nat.cast_add,
      show (Q.filter fun u => u i = true) = Q.filter fun u => ¬ u i = false from
        filter_congr fun _ _ => by simp,
      card_filter_add_card_filter_not]
  simp_rw [harm, hden_eq, hfib_eq _ false, hfib_eq _ true, div_eq_mul_inv, ← sum_mul,
    ← div_eq_mul_inv]
  rw [le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr ⟨u₀, mem_filter.mpr ⟨hu₀P, hu₀w⟩⟩))]
  have hnum_nat : (∑ i : Fin m,
      2 * (Q.filter fun u => u i = false).card * (Q.filter fun u => u i = true).card) =
      ∑ p ∈ Q.offDiag, hammingDist p.1 p.2 := by
    simp_rw [two_mul_card_false_mul_card_true_eq_sum_ne]
    rw [sum_comm]
    calc (∑ u ∈ Q, ∑ i : Fin m, ∑ v ∈ Q, if u i ≠ v i then 1 else 0)
        = ∑ p ∈ Q ×ˢ Q, hammingDist p.1 p.2 :=
          (sum_congr rfl fun u _ => sum_comm.trans
            (sum_congr rfl fun v _ => by rw [hammingDist, card_filter])).trans
            (sum_product' _ _ _).symm
      _ = ∑ p ∈ Q.offDiag, hammingDist p.1 p.2 :=
          (sum_subset (fun _ hp => mem_product.mpr ⟨(mem_offDiag.mp hp).1, (mem_offDiag.mp hp).2.1⟩)
            fun p hp hnot => by
              rcases mem_product.mp hp with ⟨h1, h2⟩
              simp [not_not.mp fun hne => hnot (mem_offDiag.mpr ⟨h1, h2, hne⟩)]).symm
  rw [show (∑ i : Fin m, 2 * ((Q.filter fun u => u i = false).card : ℝ) *
      ((Q.filter fun u => u i = true).card : ℝ)) = ∑ p ∈ Q.offDiag, (hammingDist p.1 p.2 : ℝ) by
        exact_mod_cast hnum_nat]
  calc ε * m * ((Q.card : ℝ) - 1) * Q.card
      = ∑ _ ∈ Q.offDiag, ε * m := by
          rw [sum_const, nsmul_eq_mul, offDiag_card, Nat.cast_sub (Nat.le_mul_self Q.card),
            Nat.cast_mul]
          ring
    _ ≤ ∑ p ∈ Q.offDiag, (hammingDist p.1 p.2 : ℝ) := sum_le_sum fun p hp =>
          let ⟨hp1, hp2, hne⟩ := mem_offDiag.mp hp
          hP p.1 (mem_filter.mp hp1).1 p.2 (mem_filter.mp hp2).1 hne

/-- **Random-projection fiber gap** [Haussler1995]: for an `ε`-separated subset `P` of `{0, 1}^m`
(`0 < m`) whose shattered sets have size at most `d`, and any `r : ℕ`,
`((r + 1) ε - 2 d) |P| ≤ (r + 1) ε · (∑ s : Fin r → Fin m, |P|_s|) / m ^ r`. -/
theorem mul_sub_expect_card_image_le {m d : ℕ} (hm : 0 < m) {P : Finset (Fin m → Bool)}
    (hsh : ∀ W : Finset (Fin m), SetShatters (P : Set (Fin m → Bool)) ↑W → W.card ≤ d)
    {ε : ℝ} (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) (r : ℕ) :
    (((r : ℝ) + 1) * ε - 2 * d) * P.card ≤
      ((r : ℝ) + 1) * ε *
        ((∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ)) / (m : ℝ) ^ r) := by
  have hm_pow : (0 : ℝ) < (m : ℝ) ^ r := by positivity
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hub_total : (∑ t : Fin (r + 1) → Fin m, ∑ k : Fin (r + 1), coordHarmonic P t k) ≤
      ((m : ℝ) ^ (r + 1)) * (2 * d * P.card) :=
    (sum_le_sum (g := fun _ => 2 * d * (P.card : ℝ)) fun t _ => by
      have hharm := sum_harmonic_update_le_two_mul_sum (μ := fiberCount P t)
        (fun _ => Nat.cast_nonneg _) fun W hW =>
          (hW.superset (C' := (fun u : Fin m → Bool => u ∘ t) '' (P : Set (Fin m → Bool)))
            fun f hf => by
              have hf' : 0 < ((P.filter fun u => u ∘ t = f).card : ℝ) := hf
              obtain ⟨u, hu⟩ := card_pos.mp (Nat.cast_pos.mp hf')
              exact ⟨u, (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩).card_le_of_comp hsh
      simpa only [coordHarmonic, harm, sum_fiberCount_eq_card] using hharm).trans_eq <| by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, Nat.cast_pow]
  have hsym : (∑ t : Fin (r + 1) → Fin m, ∑ k : Fin (r + 1), coordHarmonic P t k) =
      ((r : ℝ) + 1) * ∑ s : Fin r → Fin m, ∑ i : Fin m, coordHarmonic P (Fin.cons i s) 0 := by
    rw [sum_comm]
    simp_rw [sum_coordHarmonic_eq_zero]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    congr 1
    rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => Fin m)).sum_comp, Fintype.sum_prod_type, sum_comm]
    rfl
  have hcomb : ((r : ℝ) + 1) * (ε * m *
      ((m : ℝ) ^ r * P.card - ∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ))) ≤
      ((m : ℝ) ^ (r + 1)) * (2 * d * P.card) := by
    have h1 := mul_le_mul_of_nonneg_left
      (sum_le_sum fun (s : Fin r → Fin m) (_ : s ∈ Finset.univ) =>
        sum_coordHarmonic_zero_ge P hP s)
      (by positivity : (0 : ℝ) ≤ r + 1)
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at h1
    linarith [hsym, hub_total]
  set S_avg := (∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ)) / (m : ℝ) ^ r
  rw [← div_mul_cancel₀ (∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ)) hm_pow.ne',
    pow_succ'] at hcomb
  have hdiv := le_of_mul_le_mul_left (hcomb.trans_eq' (by ring) :
    ((m : ℝ) * (m : ℝ) ^ r) * (((r : ℝ) + 1) * ε * (P.card - S_avg)) ≤ _) (mul_pos hm_pos hm_pow)
  linarith

/-- **Haussler's Sphere-Packing Theorem** for a Boolean subset [Haussler1995]: if
`P : Finset (Fin m → Bool)` shatters no finite set of more than `d` coordinates and its members
pairwise have Hamming distance at least `ε m` (`0 < ε ≤ 1`), then
`P.card ≤ e (d + 1) (2 e / ε) ^ d`. -/
theorem card_le_exp_mul_add_one_mul_pow_of_setShatters {m d : ℕ} {P : Finset (Fin m → Bool)}
    (hsh : ∀ W : Finset (Fin m), SetShatters (P : Set (Fin m → Bool)) ↑W → W.card ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) :
    (P.card : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hle1 : (P.card : ℝ) ≤ 1 := by exact_mod_cast (card_le_univ P).trans (by simp)
    have hpow : (1 : ℝ) ≤ (2 * Real.exp 1 / ε) ^ d :=
      one_le_pow₀ ((le_div_iff₀ hε).mpr (by linarith [Real.one_le_exp zero_le_one]))
    exact hle1.trans <| by
      nlinarith [Real.one_le_exp zero_le_one, (show (1 : ℝ) ≤ d + 1 by cast_linarith),
        mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ Real.exp 1 * (d + 1) by positivity)]
  set r : ℕ := ⌊2 * ((d : ℝ) + 1) / ε⌋₊
  have hr_gt : 2 * ((d : ℝ) + 1) < ((r : ℝ) + 1) * ε :=
    (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
  set T : ℝ := 2 / ε
  have hT1 : 1 ≤ T := (le_div_iff₀ hε).mpr (by linarith)
  have hproj_le (s : Fin r → Fin m) :
      ((P.image (fun u => u ∘ s)).card : ℝ) ≤ Real.exp 1 * (2 * Real.exp 1 / ε) ^ d := by
    have hcard_ncard : (P.image (fun u => u ∘ s)).card =
        (restriction (P : Set (Fin m → Bool)) s).ncard :=
      (Set.ncard_coe_finset _).symm.trans <| congrArg Set.ncard <| Set.ext fun _ => by
        simp only [Finset.mem_coe, Finset.mem_image, mem_restriction]
        exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, congrFun h⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, funext h⟩⟩
    have hrT : (r : ℝ) / T ≤ (d : ℝ) + 1 := by
      have hmul := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity) : (r : ℝ) ≤ _) hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at hmul
      rw [show (r : ℝ) / T = ε * r / 2 by simp only [T, div_div_eq_mul_div, mul_comm]]
      linarith
    exact ((Nat.cast_le.mpr (hcard_ncard.trans_le (ncard_restriction_le_growthFunction _ s))).trans
      ((growthFunction_le_exp_mul_pow hsh r hT1).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrT) (by positivity)))).trans_eq <| by
          rw [add_comm, Real.exp_add, show (d : ℝ) = (d : ℕ) * (1 : ℝ) by simp,
            Real.exp_natCast_mul, mul_assoc, ← mul_pow]
          congr 2
          simp only [T]
          ring
  have havg_le : (∑ s : Fin r → Fin m, ((P.image (fun u => u ∘ s)).card : ℝ)) / (m : ℝ) ^ r ≤
      Real.exp 1 * (2 * Real.exp 1 / ε) ^ d :=
    (div_le_iff₀ (by positivity)).mpr <| (sum_le_sum fun s _ => hproj_le s).trans_eq <| by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_pow, mul_comm]
  set x : ℝ := ((r : ℝ) + 1) * ε
  have hfinal : (x - 2 * d) * P.card ≤
      (x - 2 * d) * (Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d) :=
    ((mul_sub_expect_card_image_le hm hsh hP r).trans
      (mul_le_mul_of_nonneg_left havg_le (by positivity))).trans <|
      (mul_le_mul_of_nonneg_right (show x ≤ ((d : ℝ) + 1) * (x - 2 * d) by cast_nlinarith)
        (by positivity)).trans_eq (by ring)
  exact le_of_mul_le_mul_left hfinal (by linarith)

/-- **Haussler's Sphere-Packing Theorem** for concept classes on a sample [Haussler1995]: if every
finite set shattered by `C : ConceptClass α Bool` has at most `d` points, then any `ε`-separated set
`P ⊆ restriction C x` of labelings on `m` sample points (`0 < ε ≤ 1`) has at most
`e (d + 1) (2 e / ε) ^ d` elements, sharpening Dudley's `(8 / ε) ^ (2 d)` bound in
`card_le_div_pow_of_le_hammingDist`. -/
theorem card_le_exp_mul_add_one_mul_pow {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} {x : Fin m → α}
    {P : Finset (Fin m → Bool)} (hPC : ∀ u ∈ P, u ∈ restriction C x) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) :
    (P.card : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d :=
  card_le_exp_mul_add_one_mul_pow_of_setShatters
    (fun _ hW => (hW.superset fun u hu => by
      obtain ⟨c, hc, hcu⟩ := mem_restriction.mp (hPC u hu)
      exact ⟨c, hc, funext hcu⟩).card_le_of_comp hC) hε hε1 hP

/-- Haussler's packing bound stated in terms of `vcDim` for a class of finite VC dimension. -/
theorem card_le_exp_mul_vcDim_add_one_mul_pow {C : ConceptClass α Bool} (hC : HasFiniteVCDim C)
    {m : ℕ} {x : Fin m → α} {P : Finset (Fin m → Bool)} (hPC : ∀ u ∈ P, u ∈ restriction C x)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hP : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → ε * m ≤ hammingDist u v) :
    (P.card : ℝ) ≤ Real.exp 1 * (vcDim C + 1) * (2 * Real.exp 1 / ε) ^ vcDim C :=
  card_le_exp_mul_add_one_mul_pow (fun _ hW => hW.card_le_vcDim hC) hPC hε hε1 hP

/-- **Haussler Hamming covering-number bound:** if every finite set shattered by `C` has size at
most `d`, then for any `m` sample points `x` and `0 < ε ≤ 1`, `restriction C x` admits an
`ε m`-Hamming net `N ⊆ restriction C x` of size at most `e (d + 1) (2 e / ε) ^ d`. -/
theorem exists_covering_haussler {C : ConceptClass α Bool} {d : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d) {m : ℕ} (x : Fin m → α) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : Finset (Fin m → Bool), (∀ u ∈ N, u ∈ restriction C x) ∧
      (N.card : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 / ε) ^ d ∧
      ∀ u ∈ restriction C x, ∃ v ∈ N, (hammingDist v u : ℝ) ≤ ε * m := by
  classical
  let V : Finset (Fin m → Bool) := (Set.toFinite (restriction C x)).toFinset
  obtain ⟨N, hNV, hsep, hcov⟩ := exists_subset_separated_and_covering V hε.le
  have hNC : ∀ u ∈ N, u ∈ restriction C x :=
    fun u hu => (Set.Finite.mem_toFinset _).mp (hNV hu)
  exact ⟨N, hNC, card_le_exp_mul_add_one_mul_pow hC hNC hε hε1 hsep,
    fun u hu => hcov u ((Set.Finite.mem_toFinset _).mpr hu)⟩

end Cslib.MachineLearning.PACLearning
