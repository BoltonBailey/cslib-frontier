/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.SetCover.LundYannakakis.ConstantGap
import CslibFrontier.Tactic.RealLog

/-!
# Lund–Yannakakis / Feige hardness of approximating Set Cover

The Lund–Yannakakis / Feige reduction from Label Cover (`GapLabelCover`) to weighted and unweighted
Set Cover (`GapWeightedSetCover`, `GapSetCover`) ([LundYannakakis1994]; [Feige1998]).

This module re-exports the combinatorial bipartite model (`Model`), weighted and unweighted
reductions (`Weighted`, `Unweighted`), polynomial-time certificates, and constant-factor
`NP`-hardness (`ConstantGap`), and proves the per-instance `c * Real.log n` gap theorems using
`exists_small_partitionGadget`: for any `0 < c < 1 / (4 * log 2)` and any
`t ≥ logGapThreshold c p g.edges.length |γ|` (an explicit threshold growing like
`O(p * log m + log log |γ|)`), a Label Cover instance with soundness `≤ 1 / t ^ 2` maps into the
`(c * Real.log n)`-gap promise problem.

Obtaining unconditional complexity-theoretic hardness from this conditional reduction requires
ingredients beyond the constant-round `exists_GapLabelCover_npHard` base: super-constant parallel
repetition uses a quasi-polynomial reduction and therefore yields hardness against polynomial-time
algorithms only under `NP ⊈ DTIME(n^{O(log log n)})` rather than `P ≠ NP` alone, whereas `P ≠ NP`
hardness requires a polynomial-time low-soundness Label Cover theorem (such as Dinur–Steurer for
`(1 - ε) ln n`).

## Main definitions

* `Cslib.Complexity.SetCoverReduction.toWeightedSetCoverOf`,
  `Cslib.Complexity.SetCoverReduction.toSetCoverOf`: computable weighted and unweighted reductions
  from Label Cover parameterized by explicit label lists and a `PartitionGadget`.
* `Cslib.Complexity.logGapThreshold`: explicit `O(p * log m + log log |γ|)` threshold above
  which the `c * ln n` gap arithmetic holds.

## Main results

* `Cslib.Complexity.polyTimeReducible_GapLabelCover_GapWeightedSetCover`,
  `Cslib.Complexity.polyTimeReducible_GapLabelCover_GapSetCover`: gap-preserving polynomial-time
  reductions from `GapLabelCover`.
* `Cslib.Complexity.GapSetCover_npHard`, `Cslib.Complexity.GapWeightedSetCover_npHard`,
  `Cslib.Complexity.P_eq_NP_of_setCover_approx_const`,
  `Cslib.Complexity.P_eq_NP_of_weightedSetCover_approx_const`: constant-factor NP-hardness for
  every constant.
* `Cslib.Complexity.exists_weightedSetCover_log_gap`,
  `Cslib.Complexity.exists_setCover_log_gap`: per-instance `c * ln n` gap for any `t` above
  `logGapThreshold`, conditional on `1 / t ^ 2` Label Cover soundness.

## References

Primary texts uninspected (bibliographic metadata checked via search records only; locators
unverified and no numbered paper theorems are claimed). The parameterized constructions
`toWeightedSetCoverOf` and `toSetCoverOf` (explicit label lists, `PartitionGadget`, and
`deg_L(u) * deg_R(v)` edge duplication) and the explicit constant threshold `c < 1 / (4 * log 2)`
in `exists_weightedSetCover_log_gap` / `exists_setCover_log_gap` are this library's formalization.

* [C. Lund, M. Yannakakis, *On the hardness of approximating minimization
  problems*][LundYannakakis1994]
* [U. Feige, *A threshold of ln n for approximating set cover*][Feige1998]
-/

public section

namespace Cslib.Complexity

open Cslib.PCP Cslib.PCP.Encoded

/-! ### Logarithmic (`c ln n`) gap endpoints -/

section LogGap

open SetCoverReduction

/-- Explicit lower threshold on the separation parameter `t` in terms of `c`, polynomial blowup
degree `p`, edge count `m`, and label cardinality `cardGamma` for the `c * Real.log n` gap
reductions. Asymptotically this threshold grows as `O(p * log m + log log cardGamma)` for fixed
`0 < c < 1 / (4 * log 2)`. -/
@[expose] noncomputable def logGapThreshold (c : ℝ) (p m cardGamma : ℕ) : ℕ :=
  let gap : ℝ := 1 - 4 * Real.log 2 * c
  let δ : ℝ := gap / (8 * c)
  let α : ℝ := δ / 2
  let A₀ : ℕ := Nat.clog 2 (2 * cardGamma + 1)
  let B : ℝ := (p : ℝ) * Real.log m + Real.log ((A₀ + 1 : ℕ) : ℝ)
  let T₀ : ℕ := Nat.ceil (max (α - 1 - Real.log α) 0 / α) + 1
  let T₁ : ℕ := Nat.ceil (1 / (c * Real.log 2)) + 1
  let T₂ : ℕ := Nat.ceil (max B 0 / δ) + 1
  max (max 4 T₀) (max T₁ T₂)

/-- `logGapThreshold` is always at least `4`. -/
theorem four_le_logGapThreshold (c : ℝ) (p m cardGamma : ℕ) :
    4 ≤ logGapThreshold c p m cardGamma :=
  le_trans (le_max_left 4 _) (le_max_left _ _)

private theorem le_mul_of_ceil_succ_le {x a : ℝ} {t : ℕ} (ha : 0 < a)
    (ht : Nat.ceil (max x 0 / a) + 1 ≤ t) : x ≤ a * t := by
  have hdiv : max x 0 / a ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le ht)
  exact (le_max_left x 0).trans ((div_le_iff₀ ha).1 hdiv |>.trans_eq (mul_comm _ _))

private theorem logGapThreshold_spec {c : ℝ} {p m cardGamma t : ℕ}
    (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (ht : logGapThreshold c p m cardGamma ≤ t) :
    4 ≤ t ∧ 1 < c * (t * Real.log 2) ∧
      c * (((p : ℝ) * Real.log m +
        Real.log ((Nat.clog 2 (2 * cardGamma + 1) + 1 : ℕ) : ℝ)) +
        Real.log ((t : ℝ) + 1) + t * Real.log 2) ≤ (t : ℝ) / 4 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap : 0 < 1 - 4 * Real.log 2 * c := by nlinarith [(lt_div_iff₀ (by positivity)).1 hc]
  obtain ⟨⟨ht4, htT0⟩, htT1, htT2⟩ := by simpa only [logGapThreshold, max_le_iff] using ht
  set δ : ℝ := (1 - 4 * Real.log 2 * c) / (8 * c)
  refine ⟨ht4, ?_, ?_⟩
  · have ht1 : 1 / (c * Real.log 2) < t :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_of_succ_le htT1)
    linarith [(div_lt_iff₀ (by positivity : 0 < c * Real.log 2)).1 ht1]
  · have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < δ / 2 * ((t : ℝ) + 1))
    rw [Real.log_mul (by positivity) (by positivity)] at h1
    have hlogt := le_mul_of_ceil_succ_le (by positivity) htT0
    have hBt := le_mul_of_ceil_succ_le (by positivity) htT2
    have hδeq : δ * (8 * c) = 1 - 4 * Real.log 2 * c := div_mul_cancel₀ _ (by positivity)
    nlinarith

private theorem exists_log_gap_aux {β γ : Type}
    [Fintype β] [Fintype γ] [DecidableEq γ]
    {Sys Inst : Type} (groundLen optCost : Sys → ℕ)
    (Coverable : Sys → Prop) (mkInst : Sys → ℕ → Inst)
    (GapFn : (Sys → ℝ) → PromiseProblem Inst)
    (hYes_iff : ∀ X k r, mkInst X k ∈ (GapFn r).yes ↔ Coverable X ∧ optCost X ≤ k)
    (hNo_iff : ∀ X k r,
      mkInst X k ∈ (GapFn r).no ↔ Coverable X ∧ r X * k ≤ optCost X ∧ (k : ℝ) < r X * k)
    {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (g : Graph (β → γ)) (hm : 0 < List.length g.edges) (p : ℕ)
    (mkSys : List β → List γ → PartitionGadget γ → Sys)
    (hcov : ∀ {bs gs} (G : PartitionGadget γ),
      (∀ a, a ∈ bs) → (∀ b, b ∈ gs) → Coverable (mkSys bs gs G))
    (hlow : ∀ {bs gs} (G : PartitionGadget γ), G.size ≤ groundLen (mkSys bs gs G))
    (hup : ∀ {bs gs} (G : PartitionGadget γ),
      groundLen (mkSys bs gs G) ≤ List.length g.edges ^ p * G.size)
    (hcomplete : ∀ {bs gs} (G : PartitionGadget γ), (∀ a, a ∈ bs) → (∀ b, b ∈ gs) →
      1 ≤ 1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) →
      optCost (mkSys bs gs G) ≤ 2 * List.length g.edges)
    (hsound : ∀ {bs gs} (G : PartitionGadget γ) {t : ℕ},
      (∀ a, a ∈ bs) → (∀ b, b ∈ gs) → 0 < t → G.Separates t →
      ∀ {ρ : ℝ}, (optCost (mkSys bs gs G) : ℝ) ≤ ρ * (2 * List.length g.edges) →
        (1 - 2 * ρ / t) * (4 / (t : ℝ) ^ 2) ≤
          1 - ConstraintGraph.unsatVal (g.toGraph projectionEval))
    {t : ℕ} (ht : logGapThreshold c p g.edges.length (Fintype.card γ) ≤ t) :
    4 ≤ t ∧ ∃ G : PartitionGadget γ, G.Separates t ∧
      G.size = 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card γ + 1) + 1) ∧
      let bs : List β := Finset.univ.toList
      let gs : List γ := Finset.univ.toList
      let S := mkSys bs gs G
      let k := 2 * List.length g.edges
      Coverable S ∧
      (1 ≤ 1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) →
        mkInst S k ∈ (GapFn fun Y => c * Real.log (groundLen Y)).yes) ∧
      (1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) ≤ 1 / (t : ℝ) ^ 2 →
        mkInst S k ∈ (GapFn fun Y => c * Real.log (groundLen Y)).no) := by
  let bs : List β := Finset.univ.toList
  let gs : List γ := Finset.univ.toList
  have hbs (a : β) : a ∈ bs := Finset.mem_toList.2 (Finset.mem_univ a)
  have hgs (b : γ) : b ∈ gs := Finset.mem_toList.2 (Finset.mem_univ b)
  obtain ⟨ht4, hlog_low, hlog_high⟩ := logGapThreshold_spec hc0 hc ht
  obtain ⟨G, hsep, hGsize⟩ := exists_small_partitionGadget γ t
  let S := mkSys bs gs G
  let A₀ := Nat.clog 2 (2 * Fintype.card γ + 1)
  refine ⟨ht4, G, hsep, hGsize, hcov G hbs hgs,
    fun hyes => (hYes_iff ..).2 ⟨hcov G hbs hgs, hcomplete G hbs hgs hyes⟩, fun hno => ?_⟩
  have hlow_real : (2 : ℝ) ^ t ≤ groundLen S := by
    exact_mod_cast (hGsize ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hlow G)
  have hlen_pos : (0 : ℝ) < groundLen S := lt_of_lt_of_le (by positivity) hlow_real
  have hlog_ge : t * Real.log 2 ≤ Real.log (groundLen S) := by real_log [hlow_real]
  have hup_real : (groundLen S : ℝ) ≤
      (g.edges.length : ℝ) ^ p * ((2 : ℝ) ^ t * (((t : ℝ) + 1) * ((A₀ + 1 : ℕ) : ℝ))) := by
    exact_mod_cast (hGsize ▸ hup G).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith)))
  have hlog_le : Real.log (groundLen S) ≤
      ((p : ℝ) * Real.log g.edges.length + Real.log ((A₀ + 1 : ℕ) : ℝ)) +
      Real.log ((t : ℝ) + 1) + t * Real.log 2 := by real_log [hup_real]
  refine (hNo_iff ..).2 ⟨hcov G hbs hgs, ?_, lt_mul_of_one_lt_left (by positivity) (by nlinarith)⟩
  by_contra! hlt
  exact absurd ((hsound G hbs hgs (by omega) hsep
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hlt.le)).trans hno)
    (not_le_of_gt (one_div_sq_lt_gap (by omega) (by nlinarith)))

/-- **Per-instance logarithmic gap for weighted Set Cover (`c * ln n`)** for any `0 < c < 1 /
(4 * log 2)` and any separation parameter `t ≥ logGapThreshold c 1 g.edges.length |γ|` (using the
`O(t * 2 ^ t * log |γ|)` separating partition gadget `exists_small_partitionGadget`), conditional
on `1 - unsatVal ≤ 1 / t ^ 2`. Upgrading this conditional reduction to hardness requires either
super-constant parallel repetition via a quasi-polynomial reduction (assuming
`NP ⊈ DTIME(n^{O(log log n)})`, not `P ≠ NP` alone) or polynomial-time low-soundness Label Cover
such as Dinur–Steurer (for `P ≠ NP`). -/
theorem exists_weightedSetCover_log_gap {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (g : Graph (β → γ)) (hm : 0 < List.length g.edges)
    {t : ℕ} (ht : logGapThreshold c 1 g.edges.length (Fintype.card γ) ≤ t) :
    4 ≤ t ∧ ∃ G : PartitionGadget γ, G.Separates t ∧
      G.size = 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card γ + 1) + 1) ∧
      let bs : List β := Finset.univ.toList
      let gs : List γ := Finset.univ.toList
      let W := weightedSetSystemOf bs gs (Classical.arbitrary γ) G g
      let k := 2 * List.length g.edges
      W.Coverable ∧
      (1 ≤ 1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) →
        (⟨W, k⟩ : WeightedSetCoverInstance) ∈
          (GapWeightedSetCoverFn fun X => c * Real.log (List.length X.ground)).yes) ∧
      (1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) ≤ 1 / (t : ℝ) ^ 2 →
        (⟨W, k⟩ : WeightedSetCoverInstance) ∈
          (GapWeightedSetCoverFn fun X => c * Real.log (List.length X.ground)).no) := by
  obtain ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩ := exists_log_gap_aux
    (fun X => X.ground.length) WeightedSetSystem.optCoverWeight
    WeightedSetSystem.Coverable WeightedSetCoverInstance.mk GapWeightedSetCoverFn
    (fun _ _ _ => mem_yes_GapWeightedSetCoverFn) (fun _ _ _ => mem_no_GapWeightedSetCoverFn)
    hc0 hc g hm 1 (fun bs gs G => weightedSetSystemOf bs gs (Classical.arbitrary γ) G g)
    (fun _ hbs hgs => weightedSetSystemOf_coverable hbs hgs _ _)
    (fun _ => weightedSetSystemOf_ground_length.symm ▸ Nat.le_mul_of_pos_left _ hm)
    (fun _ => by rw [pow_one, weightedSetSystemOf_ground_length])
    (fun _ hbs hgs => weightedSetSystemOf_complete hbs hgs _ _)
    (fun _ _ hbs hgs ht hs _ => weightedSetSystemOf_sound hbs hgs ht hs hm) ht
  exact ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩

/-- **Per-instance logarithmic gap for unweighted Set Cover (`c * ln n`)** for any `0 < c < 1 /
(4 * log 2)` and any separation parameter `t ≥ logGapThreshold c 3 g.edges.length |γ|`, conditional
on Label Cover soundness `≤ 1 / t ^ 2`. Upgrading this conditional reduction beyond the
constant-round `exists_GapLabelCover_npHard` base requires either super-constant parallel repetition
via a quasi-polynomial reduction (assuming `NP ⊈ DTIME(n^{O(log log n)})`, not `P ≠ NP` alone) or
polynomial-time low-soundness Label Cover such as Dinur–Steurer (for `P ≠ NP`). -/
theorem exists_setCover_log_gap {β γ : Type} [Fintype β] [Nonempty β]
    [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / (4 * Real.log 2))
    (g : Graph (β → γ)) (hm : 0 < List.length g.edges)
    {t : ℕ} (ht : logGapThreshold c 3 g.edges.length (Fintype.card γ) ≤ t) :
    4 ≤ t ∧ ∃ G : PartitionGadget γ, G.Separates t ∧
      G.size = 2 ^ t * (t * Nat.clog 2 (2 * Fintype.card γ + 1) + 1) ∧
      let bs : List β := Finset.univ.toList
      let gs : List γ := Finset.univ.toList
      let S := setSystemOf bs gs (Classical.arbitrary γ) G g
      let k := 2 * List.length g.edges
      S.Coverable ∧
      (1 ≤ 1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) →
        (⟨S, k⟩ : SetCoverInstance) ∈
          (GapSetCoverFn fun X => c * Real.log (List.length X.ground)).yes) ∧
      (1 - ConstraintGraph.unsatVal (g.toGraph projectionEval) ≤ 1 / (t : ℝ) ^ 2 →
        (⟨S, k⟩ : SetCoverInstance) ∈
          (GapSetCoverFn fun X => c * Real.log (List.length X.ground)).no) := by
  obtain ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩ := exists_log_gap_aux
    (fun X => X.ground.length) SetSystem.optCoverSize SetSystem.Coverable
    SetCoverInstance.mk GapSetCoverFn
    (fun _ _ _ => mem_yes_GapSetCoverFn) (fun _ _ _ => mem_no_GapSetCoverFn)
    hc0 hc g hm 3 (fun bs gs G => setSystemOf bs gs (Classical.arbitrary γ) G g)
    (fun _ hbs hgs => setSystemOf_coverable hbs hgs _ _)
    (fun _ => setSystemOf_ground_length_ge hm) (fun _ => setSystemOf_ground_length_le)
    (fun _ hbs hgs => setSystemOf_complete hbs hgs _ _)
    (fun _ _ hbs hgs ht hs _ => setSystemOf_sound hbs hgs ht hs hm) ht
  exact ⟨ht4, G, hsep, hGsize, hcov, hyes, hno⟩

end LogGap

end Cslib.Complexity
