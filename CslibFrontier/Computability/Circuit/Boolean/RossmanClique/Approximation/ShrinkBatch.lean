/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.State
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Per-layer parameter budget, shrinkage bounds, and `CleanBatch` failure probabilities

This module defines `ParamsLayerBudget` — the uniform per-layer numeric budget sufficient to bound
every unplanted and planted error term at every layer `ℓ < P.d` by `δ_layer / 12` — and proves
the single-layer probabilistic failure bounds for `StepGood` (Chebyshev vertex-size tails and
spread shrinkage) and `CleanBatch.GoodOn` in Rossman's `k`-clique circuit approximation
[Rossman2008].

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.ParamsLayerBudget`: uniform per-layer numeric error budget
  extending `ParamsStepOK`, together with layer-`ℓ` weight and batch-error abbreviations.
* `Cslib.Circuits.Boolean.RossmanClique.BranchDNFBounds`: width, support, truncation-inclusion, and
  weight bounds for a pair of positive DNFs `(trunc, nodes)`.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.half_rpow_le_sizeThresh`: uniform lower bound on
  `sizeThresh n βStep ℓ` across layers `ℓ ≤ d`.
* `Cslib.Circuits.Boolean.RossmanClique.oneStep_not_stepGood_prob_le`,
  `oneStep_not_stepGood_plant_le`: unplanted and planted-weighted failure bounds for `StepGood`.
* `Cslib.Circuits.Boolean.RossmanClique.oneGate_batches_bad_prob_le`: uniform `CleanBatch` failure
  bound across all `(node, batch)` pairs of `approxAndRawOut`.

## Implementation notes

* All layer-`ℓ` budget expressions inside `ParamsLayerBudget` use transparent `abbrev` definitions
  on `ApproxParams` (`rawMaxSpread`, `cleanStepWeight`, `rawTruncWeight`, `rawNodesWeight`,
  `restrTruncWeight`, `restrNodesWeight`, `batchCount`, `batchErr`, `shrinkTerm`, `shrinkProb`),
  so theorem statements require no inline `let`-bindings while remaining definitionally identical
  for asymptotic instantiation in `LowerBound.lean`.
* Width and support hypotheses on families of edge sets are kept unbundled
  (`hcard : ∀ A ∈ S, A.card ≤ r`, `hsub : ∀ A ∈ S, A ⊆ cliqueEdges U`), and `BranchDNFBounds`
  packages the shared node/truncation invariants of `posBranch`, `approxAndRawOut`, and
  `diffExpand` without positional tuple projections.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean

variable {n : ℕ}

/-! ### Section 1: Per-layer numeric budget (`ParamsLayerBudget`) -/

/-- Joint spread ceiling `M_both = max M_dom M_neg` for `rawGateAt` at layer `ℓ`. -/
abbrev ApproxParams.rawMaxSpread (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  max (P.rawDomSpread ℓ) (P.rawNegSpread ℓ)

/-- Per-branch clean-difference weight factor `W` at layer `ℓ`. -/
noncomputable abbrev ApproxParams.cleanStepWeight (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  (1 + P.cleanBound ℓ) *
    (2 : ℝ) ^ (P.s * widthAt P.s ℓ + P.s * (P.rPosAt ℓ + widthAt P.s ℓ) + P.rPosAt ℓ) *
    P.γ * P.τ⁻¹ ^ P.rPosAt ℓ

/-- Combined truncation weight bound for raw-gate DNFs at layer `ℓ`. -/
noncomputable abbrev ApproxParams.rawTruncWeight (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  P.γ * ((2 : ℝ) ^ P.rPosAt ℓ * P.γ) ^ P.s +
    ((2 : ℝ) ^ (P.s * widthAt P.s ℓ) * P.γ) ^ P.s +
    P.d0Weight ℓ * P.cleanStepWeight ℓ ^ P.s

/-- Combined node weight bound for raw-gate DNFs at layer `ℓ`. -/
noncomputable abbrev ApproxParams.rawNodesWeight (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  P.γ * (1 + (2 : ℝ) ^ P.rPosAt ℓ * P.γ) ^ P.s +
    (1 + (2 : ℝ) ^ (P.s * widthAt P.s ℓ) * P.γ) ^ P.s +
    P.d0Weight ℓ * ((1 + P.cleanBound ℓ) * (1 + P.cleanStepWeight ℓ) ^ P.s)

/-- Combined truncation weight bound for vertex-restricted DNFs at layer `ℓ`. -/
abbrev ApproxParams.restrTruncWeight (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  P.γShrunk * ((2 : ℝ) ^ (P.s * P.rRawAt ℓ) * P.γShrunk) ^ P.s +
    ((2 : ℝ) ^ (P.s * P.rRawAt ℓ) * P.γShrunk) ^ P.s +
    P.shrunkStepSpread ℓ * ((2 : ℝ) ^ widthAt P.s (ℓ + 1) * P.shrunkStepSpread ℓ) ^ P.s

/-- Combined node weight bound for vertex-restricted DNFs at layer `ℓ`. -/
abbrev ApproxParams.restrNodesWeight (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  P.γShrunk * (1 + (2 : ℝ) ^ (P.s * P.rRawAt ℓ) * P.γShrunk) ^ P.s +
    (1 + (2 : ℝ) ^ (P.s * P.rRawAt ℓ) * P.γShrunk) ^ P.s +
    P.shrunkStepSpread ℓ * (1 + (2 : ℝ) ^ widthAt P.s (ℓ + 1) * P.shrunkStepSpread ℓ) ^ P.s

/-- Upper bound on the number of `(node, batch)` pairs for one gate at layer `ℓ`. -/
abbrev ApproxParams.batchCount (P : ApproxParams) (n ℓ : ℕ) : ℝ :=
  ((n ^ 2 + 1 : ℝ) ^ P.rRawAt ℓ) * ((n ^ 2 + 1 : ℝ) ^ P.rPosAt ℓ)

/-- Uniform per-batch failure probability bound for `CleanBatch.GoodOn` at layer `ℓ`. -/
noncomputable abbrev ApproxParams.batchErr (P : ApproxParams) (n ℓ : ℕ) : ℝ :=
  2 * Real.exp (-P.L / (8 * (P.rPosAt ℓ : ℝ) * (1 + (2 : ℝ) ^ P.rPosAt ℓ))) +
    ((2 : ℝ) ^ (2 * (P.m * (P.rPosAt ℓ + widthAt P.s ℓ) + P.k.choose 2) + 4) * P.τ) ^ P.m +
    ((n ^ 2 + 1 : ℝ) ^ widthAt P.s ℓ) *
      Real.exp (-(P.τ * P.L) / (8 * (P.rPosAt ℓ : ℝ) * (1 + (2 : ℝ) ^ P.rPosAt ℓ)))

/-- Single-subset shrinkage moment bound at layer `ℓ`. -/
noncomputable abbrev ApproxParams.shrinkTerm (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  (shrinkConst P.m (P.rRawAt ℓ) *
    (P.q * P.rawMaxSpread ℓ + P.p * (1 + P.rawMaxSpread ℓ)) / P.γShrunk) ^ P.m

/-- Total shrinkage failure probability budget across `g` gates at layer `ℓ`. -/
noncomputable abbrev ApproxParams.shrinkProb (P : ApproxParams) (n g ℓ : ℕ) : ℝ :=
  (g : ℝ) * (1 + ((n ^ 2 + 1 : ℝ) ^ P.rRawAt ℓ)) * ((n ^ 2 + 1 : ℝ) ^ P.rRawAt ℓ) *
    P.shrinkTerm ℓ

/-- Uniform per-layer numeric budget sufficient to bound every unplanted and planted error term
at every layer `ℓ < P.d` by `δ_layer / 12`. -/
structure ParamsLayerBudget (n g : ℕ) (P : ApproxParams) (δ_layer : ℝ) : Prop extends
    ParamsStepOK n P where
  hp_eq : P.p = (n : ℝ) ^ (-cliqueAlpha P.k)
  hq_eq : P.q = (n : ℝ) ^ (-P.βStep)
  hδ_pos : 0 < δ_layer
  hsize_beta : (2 : ℝ) * (4 : ℝ) ^ P.d ≤ (n : ℝ) ^ P.βStep
  hk_small : 4 * (P.k : ℝ) ≤ sizeThresh n P.βStep P.d
  hsize_tail : 8 / (sizeThresh n P.βStep P.d * P.q) ≤ δ_layer / 12
  hbatch_params : ∀ ℓ < P.d,
    (P.rPosAt ℓ : ℝ) ≤ P.τ * P.L ∧
      (2 : ℝ) ^ (P.rRawAt ℓ + P.rPosAt ℓ) * P.γ * P.τ⁻¹ ^ P.rPosAt ℓ ≤ P.τ
  hshrink_err : ∀ ℓ < P.d,
    P.shrinkProb n g ℓ ≤ δ_layer / 12 ∧
      (n : ℝ) ^ P.k * P.shrinkProb n g ℓ ≤
        (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ))
  hraw_eval_err : ∀ ℓ < P.d,
    (g : ℝ) * (2 : ℝ) ^ P.rRawAt ℓ * (2 * (P.k : ℝ)) ^ P.k *
        (n : ℝ) ^ (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ)) * P.rawTruncWeight ℓ +
      (g : ℝ) * P.batchCount n ℓ * P.batchErr n ℓ ≤ δ_layer / 12
  hrestr_eval_err : ∀ ℓ < P.d,
    (g : ℝ) * (2 : ℝ) ^ widthAt P.s (ℓ + 1) * (2 * (P.k : ℝ)) ^ P.k *
      (n : ℝ) ^ (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ)) * P.restrTruncWeight ℓ ≤
      δ_layer / 12
  hraw_small_err : ∀ ℓ < P.d,
    (g : ℝ) * (2 : ℝ) ^ P.rRawAt ℓ * (2 * (P.k : ℝ)) ^ P.k *
      (n : ℝ) ^ (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ) - ((P.k : ℝ) + 1) / 4) *
      P.rawNodesWeight ℓ ≤ δ_layer / 12
  hrestr_small_err : ∀ ℓ < P.d,
    (g : ℝ) * (2 : ℝ) ^ widthAt P.s (ℓ + 1) * (2 * (P.k : ℝ)) ^ P.k *
      (n : ℝ) ^ (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ) - ((P.k : ℝ) + 1) / 4) *
      P.restrNodesWeight ℓ ≤ δ_layer / 12

private theorem ParamsLayerBudget.q_pos {g : ℕ} {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n g P δ_layer) : 0 < P.q := by
  rw [hB.hq_eq]
  exact Real.rpow_pos_of_pos (by exact_mod_cast hB.one_le_n) _

private theorem ParamsStepOK.shrinkTerm_nonneg {P : ApproxParams} (hP : ParamsStepOK n P) (ℓ : ℕ) :
    0 ≤ P.shrinkTerm ℓ := by
  have hp0 := hP.hp0
  have hq0 := hP.hq0
  have hγsh0 := hP.hγsh0
  have hMboth0 : 0 ≤ P.rawMaxSpread ℓ :=
    le_trans hP.hγ0 ((le_max_left _ _).trans (le_max_left _ _))
  dsimp only [ApproxParams.shrinkTerm, shrinkConst]
  positivity

private theorem ParamsStepOK.batchErr_nonneg {P : ApproxParams} (hP : ParamsStepOK n P) (ℓ : ℕ) :
    0 ≤ P.batchErr n ℓ := by
  have hτ0 := hP.hτ0
  dsimp only [ApproxParams.batchErr]
  positivity

private theorem sizeThresh_nonneg (n : ℕ) (βStep : ℝ) (ℓ : ℕ) : 0 ≤ sizeThresh n βStep ℓ := by
  unfold sizeThresh
  positivity

private theorem ParamsLayerBudget.sizeThresh_pos {g : ℕ} {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n g P δ_layer) : 0 < sizeThresh n P.βStep P.d := by
  have hk_pos : (0 : ℝ) < 4 * (P.k : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hB.two_le_k))
  linarith only [hk_pos, hB.hk_small]

/-! ### Section 2: Cardinality, threshold, and Bernoulli-probability helpers -/

/-- Helper: `#(cliqueEdges U) ≤ n ^ 2`. -/
private theorem card_cliqueEdges_le_sq (U : Finset (Fin n)) : (cliqueEdges U).card ≤ n ^ 2 := by
  rw [card_cliqueEdges]
  have hU : U.card ≤ n := by simpa using card_le_univ U
  calc U.card.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hU
    _ ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    _ = n ^ 2 := (sq n).symm

/-- Any edge set `S ⊆ cliqueEdges U` satisfies `(#S + 1) ^ r ≤ (n ^ 2 + 1) ^ r`. -/
private theorem card_add_one_pow_le_sq {U : Finset (Fin n)} {S : Finset (Edge n)}
    (hS : S ⊆ cliqueEdges U) (r : ℕ) :
    ((S.card + 1 : ℝ) ^ r) ≤ (n ^ 2 + 1 : ℝ) ^ r := by
  have hc : (S.card : ℝ) ≤ (n ^ 2 : ℝ) := by
    exact_mod_cast (card_le_card hS).trans (card_cliqueEdges_le_sq U)
  gcongr

/-- Any family of subsets of `cliqueEdges U` of size `≤ r` has cardinality `≤ (n ^ 2 + 1) ^ r`. -/
private theorem card_le_sq_add_one_pow {U : Finset (Fin n)} {S : Finset (Finset (Edge n))} {r : ℕ}
    (hcard : ∀ A ∈ S, A.card ≤ r) (hsub : ∀ A ∈ S, A ⊆ cliqueEdges U) :
    (S.card : ℝ) ≤ (n ^ 2 + 1 : ℝ) ^ r := by
  have hfilt : S ⊆ (cliqueEdges U).powerset.filter fun A => A.card ≤ r := fun A hA =>
    mem_filter.mpr ⟨mem_powerset.mpr (hsub A hA), hcard A hA⟩
  have h1 : (S.card : ℝ) ≤ ((cliqueEdges U).card + 1 : ℝ) ^ r := by
    exact_mod_cast (card_le_card hfilt).trans
      ((card_filter_powerset_card_le_eq_sum_choose _ _).trans_le
        (Cslib.sum_range_choose_le_add_one_pow _ _))
  exact h1.trans (card_add_one_pow_le_sq Subset.rfl r)

/-- `sizeThresh n βStep ℓ` is antitone in `ℓ` for `n ≥ 1` and `βStep ≥ 0`. -/
private theorem sizeThresh_antitone {n : ℕ} {βStep : ℝ} (hn : 1 ≤ n) (hβ : 0 ≤ βStep)
    {a b : ℕ} (hab : a ≤ b) : sizeThresh n βStep b ≤ sizeThresh n βStep a := by
  unfold sizeThresh
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab)
    (Real.rpow_le_rpow_of_exponent_le hn1
      (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hab) hβ]))
    (by positivity) (by positivity)

/-- `(1 / 2) * n ^ (1 - (d + 1) * βStep) ≤ sizeThresh n βStep ℓ` for all `ℓ ≤ d`. -/
theorem half_rpow_le_sizeThresh {n d ℓ : ℕ} {βStep : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ βStep) (hℓ : ℓ ≤ d)
    (hsz : (2 : ℝ) * (4 : ℝ) ^ d ≤ (n : ℝ) ^ βStep) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ((d + 1 : ℕ) : ℝ) * βStep) ≤ sizeThresh n βStep ℓ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : 1 - ((d + 1 : ℕ) : ℝ) * βStep = (1 - (d : ℝ) * βStep) - βStep := by
    push_cast
    ring
  have hcoef : 1 / (2 * (n : ℝ) ^ βStep) ≤ (1 / 4 : ℝ) ^ d := by
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
    linarith
  calc (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ((d + 1 : ℕ) : ℝ) * βStep)
      = (1 / 2 : ℝ) * ((n : ℝ) ^ (1 - (d : ℝ) * βStep) / (n : ℝ) ^ βStep) := by
          rw [hexp, Real.rpow_sub hn_pos]
    _ = (1 / (2 * (n : ℝ) ^ βStep)) * (n : ℝ) ^ (1 - (d : ℝ) * βStep) := by ring
    _ ≤ (1 / 4 : ℝ) ^ d * (n : ℝ) ^ (1 - (d : ℝ) * βStep) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = sizeThresh n βStep d := rfl
    _ ≤ sizeThresh n βStep ℓ := sizeThresh_antitone hn hβ hℓ

/-- Recurrence `sizeThresh n βStep (ℓ + 1) = (1 / 4) * sizeThresh n βStep ℓ * n ^ (-βStep)`. -/
private theorem sizeThresh_succ {n : ℕ} {βStep : ℝ} (hn : 1 ≤ n) (ℓ : ℕ) :
    sizeThresh n βStep (ℓ + 1) = (1 / 4 : ℝ) * sizeThresh n βStep ℓ * (n : ℝ) ^ (-βStep) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hexp : 1 - ((ℓ + 1 : ℕ) : ℝ) * βStep = (1 - (ℓ : ℝ) * βStep) + (-βStep) := by
    push_cast
    ring
  calc sizeThresh n βStep (ℓ + 1)
      = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ ℓ * ((n : ℝ) ^ (1 - (ℓ : ℝ) * βStep) * (n : ℝ) ^ (-βStep)) := by
          unfold sizeThresh
          rw [pow_succ', hexp, Real.rpow_add hn_pos]
    _ = (1 / 4 : ℝ) * sizeThresh n βStep ℓ * (n : ℝ) ^ (-βStep) := by
          unfold sizeThresh
          ring

private theorem bernProb_sdiff_eq {U U' : Finset (Fin n)} (p : ℝ)
    (P : Finset (Edge n) → Prop) :
    bernProb (cliqueEdges U \ cliqueEdges U') p P =
      bernProb (cliqueEdges U) p (fun G => P (G \ cliqueEdges U')) := by
  classical
  unfold bernProb
  rw [← bernExpect_of_subset (sdiff_subset (s := cliqueEdges U) (t := cliqueEdges U')) p]
  refine bernExpect_congr fun G hG => ?_
  have heq : G ∩ (cliqueEdges U \ cliqueEdges U') = G \ cliqueEdges U' := by
    ext e
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hG h1, h2⟩⟩
  rw [heq]

/-! ### Section 3: Shrinkage and vertex-size bounds for `StepGood` -/

section StepGoodBounds

variable {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)
variable {P : ApproxParams} {δ_layer : ℝ}

/-- Single-gate shrink-failure probability bound at layer `ℓ`. -/
private theorem oneGate_shrinkBad_prob_le
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (hkd : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)) ≤
      (1 + ((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level)) * ((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) *
        P.shrinkTerm st.level := by
  have hMboth0 : 0 ≤ P.rawMaxSpread st.level :=
    le_trans hB.hγ0 ((le_max_left _ _).trans (le_max_left _ _))
  have hshTerm0 := hB.toParamsStepOK.shrinkTerm_nonneg st.level
  have hUcard := card_add_one_pow_le_sq (U := U) Subset.rfl (P.rRawAt st.level)
  set F := (rawGateAt prog P U st k).body
  obtain ⟨hdom_raw, hdom_sp, hneg_raw⟩ :=
    rawGateAt_wellFormed prog hB.toParamsStepOK hval hlt hgood k hkd hne
  -- Union-bound `¬ShrinkGoodFor` into failure on `F.dom` plus failure on each `F.neg A`.
  have hsplit : bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ¬ShrinkGoodFor U' G_step P.p P.γShrunk F)) ≤
      bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p (fun G =>
        ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') F.dom))) +
      ∑ A ∈ F.dom, bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p (fun G =>
        ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') (F.neg A)))) := by
    rw [← bernExpect_sum, ← bernExpect_add]
    refine bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ => ?_
    rw [bernProb_sdiff_eq P.p]
    refine (bernProb_mono hB.hp0 hB.hp1 fun G _ hng => by
      unfold ShrinkGoodFor at hng
      push Not at hng
      exact (em _).elim (fun h => Or.inr (hng h)) Or.inl).trans
      ((bernProb_or_le _ hB.hp0 hB.hp1 _ _).trans
        (add_le_add le_rfl (bernProb_exists_le F.dom _ hB.hp0 hB.hp1 _)))
  -- Bound the domain and negative-clause terms via `bernExpect_not_isSpread_restrictPosDNF_le`.
  have hdom_le : bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p (fun G =>
      ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') F.dom))) ≤
      ((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) * P.shrinkTerm st.level :=
    (bernExpect_not_isSpread_restrictPosDNF_le hB.hp0 hB.hp1 hB.hq0 hB.hq1 hMboth0
      hB.hγsh0 hdom_raw (hdom_sp.mono_gamma (le_max_left _ _)) P.m).trans
      (mul_le_mul_of_nonneg_right hUcard hshTerm0)
  have hneg_le : ∑ A ∈ F.dom, bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p
      (fun G => ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') (F.neg A)))) ≤
      ((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) *
        (((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) * P.shrinkTerm st.level) := by
    calc ∑ A ∈ F.dom, bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p
            (fun G => ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') (F.neg A))))
        ≤ ∑ _A ∈ F.dom, (((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) * P.shrinkTerm st.level) := by
          refine sum_le_sum fun A hA => ?_
          obtain ⟨hneg_terms, hneg_sp, _⟩ := hneg_raw A hA
          refine (bernExpect_not_isSpread_restrictPosDNF_le hB.hp0 hB.hp1 hB.hq0 hB.hq1
            hMboth0 hB.hγsh0 (fun B hB' => ?_) (hneg_sp.mono_gamma (le_max_right _ _)) P.m).trans
            (mul_le_mul_of_nonneg_right hUcard hshTerm0)
          obtain ⟨_, hcard, hsub⟩ := hneg_terms B hB'
          exact ⟨hcard, hsub⟩
      _ = (F.dom.card : ℝ) * (((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) * P.shrinkTerm st.level) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) *
            (((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) * P.shrinkTerm st.level) :=
          mul_le_mul_of_nonneg_right
            (card_le_sq_add_one_pow (fun A hA => (hdom_raw A hA).1) (fun A hA => (hdom_raw A hA).2))
            (by positivity)
  linarith

/-- Shared probability bound on the shrink-failure event across all active gates at layer `ℓ`. -/
private theorem oneStep_shrinkBad_prob_le
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
        (prog.lines k).op ≠ .not ∧
        ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)) ≤
      P.shrinkProb n (prog.cost Unbounded.andOrCost) st.level := by
  have hshTerm0 := hB.toParamsStepOK.shrinkTerm_nonneg st.level
  set active := (univ : Finset (Fin g)).filter
    fun k => prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧ (prog.lines k).op ≠ .not
  calc bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
          (fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
            (prog.lines k).op ≠ .not ∧
            ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body))
      ≤ bernExpect U P.q (fun U' => ∑ k ∈ active,
          bernProb (cliqueEdges U \ cliqueEdges U') P.p
            (fun G_step => ¬ShrinkGoodFor U' G_step P.p P.γShrunk
              (rawGateAt prog P U st k).body)) := by
          refine bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ => ?_
          have h1 := bernProb_mono hB.hp0 hB.hp1 (s := cliqueEdges U \ cliqueEdges U')
            (P := fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
              (prog.lines k).op ≠ .not ∧
              ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)
            (Q := fun G_step => ∃ k ∈ active,
              ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)
            fun G_step _ ⟨k, hkd, hne, hns⟩ => ⟨k, mem_filter.mpr ⟨mem_univ k, hkd, hne⟩, hns⟩
          exact h1.trans (bernProb_exists_le active _ hB.hp0 hB.hp1 _)
    _ = ∑ k ∈ active, bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
          (fun G_step => ¬ShrinkGoodFor U' G_step P.p P.γShrunk
            (rawGateAt prog P U st k).body)) := bernExpect_sum active U P.q _
    _ ≤ ∑ _k ∈ active, ((1 + ((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level)) *
          ((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) * P.shrinkTerm st.level) := by
          refine sum_le_sum fun k hk => ?_
          obtain ⟨_, hkd, hne⟩ := mem_filter.mp hk
          exact oneGate_shrinkBad_prob_le prog hB hval hlt hgood k hkd hne
    _ ≤ P.shrinkProb n (prog.cost Unbounded.andOrCost) st.level := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) hshTerm0
          have hcard : active.card ≤ prog.cost Unbounded.andOrCost := by
            rw [Unbounded.cost_andOrCost_eq_card]
            exact card_le_card fun k hk => mem_filter.mpr ⟨mem_univ k, (mem_filter.mp hk).2.2⟩
          exact Nat.cast_le.mpr hcard

open scoped Classical in
/-- Pointwise split of `¬StepGood` into vertex-size failure and gate-shrink failure. -/
private theorem bernProb_not_stepGood_split (hp0 : 0 ≤ P.p) (hp1 : P.p ≤ 1)
    (U U' : Finset (Fin n)) (st : ApproxState n g) :
    bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ¬StepGood prog P U U' G_step st) ≤
      (if ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card) then
        (1 : ℝ) else 0) +
      bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
          (prog.lines k).op ≠ .not ∧
          ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body) := by
  let Psz : Prop := ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card)
  let Psh : Finset (Edge n) → Prop := fun G_step =>
    ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧ (prog.lines k).op ≠ .not ∧
      ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body
  have hcov : ∀ G_step, G_step ⊆ cliqueEdges U \ cliqueEdges U' →
      ¬StepGood prog P U U' G_step st → Psz ∨ Psh G_step := by
    intro G_step _ hng
    by_cases h1 : Psz
    · exact Or.inl h1
    · right
      push Not at h1
      by_contra h2
      apply hng
      refine ⟨h1.1, h1.2, fun k hkd hne => ?_⟩
      by_contra hns
      exact h2 ⟨k, hkd, hne, hns⟩
  have h1 := bernProb_mono hp0 hp1 hcov
  have h2 := bernProb_or_le (cliqueEdges U \ cliqueEdges U') hp0 hp1 (fun _ => Psz) Psh
  have hconst : bernProb (cliqueEdges U \ cliqueEdges U') P.p (fun _ => Psz) =
      if Psz then 1 else 0 := by
    by_cases h : Psz <;> simp [bernProb, h, bernExpect_const]
  exact h1.trans (h2.trans (add_le_add (le_of_eq hconst) le_rfl))

open scoped Classical in
/-- Chebyshev size-tail bound shared by unplanted (`W = ∅`) and planted (`W = X`) layers. -/
private theorem bernProb_stepSize_bad_le (hB : ParamsLayerBudget n g P δ_layer)
    {ℓ : ℕ} (hlt : ℓ < P.d)
    {V W : Finset (Fin n)} (hV : (3 / 4 : ℝ) * sizeThresh n P.βStep ℓ ≤ (V.card : ℝ)) :
    bernProb V P.q (fun V' =>
      ¬(sizeThresh n P.βStep (ℓ + 1) ≤ ((W ∪ V').card : ℝ) ∧ P.k ≤ (W ∪ V').card)) ≤
      δ_layer / 12 := by
  have hn1 : 1 ≤ n := hB.one_le_n
  have hsz_pos : 0 < sizeThresh n P.βStep P.d := hB.sizeThresh_pos
  have hsz_le : sizeThresh n P.βStep P.d ≤ sizeThresh n P.βStep ℓ :=
    sizeThresh_antitone hn1 hB.hβ0 hlt.le
  have hV_pos : 0 < V.card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hsz_pos, hsz_le]) hV)
  have hq_pos : 0 < P.q := hB.q_pos
  -- Any `V'` with `#V' ≥ #V * q / 2` satisfies both the size threshold and `P.k ≤ #(W ∪ V')`.
  have hle : sizeThresh n P.βStep (ℓ + 1) ≤ (V.card : ℝ) * P.q / 2 := by
    rw [sizeThresh_succ hn1 ℓ, ← hB.hq_eq]
    have hmul := mul_le_mul_of_nonneg_right hV hB.hq0
    have hsz0 : 0 ≤ sizeThresh n P.βStep ℓ * P.q :=
      mul_nonneg (by linarith only [hsz_pos, hsz_le]) hB.hq0
    linarith only [hmul, hsz0]
  have hkle : (P.k : ℝ) ≤ sizeThresh n P.βStep (ℓ + 1) :=
    by linarith only [sizeThresh_antitone hn1 hB.hβ0 hlt, hB.hk_small]
  have hmono : bernProb V P.q (fun V' =>
      ¬(sizeThresh n P.βStep (ℓ + 1) ≤ ((W ∪ V').card : ℝ) ∧ P.k ≤ (W ∪ V').card)) ≤
      bernProb V P.q (fun V' => (V'.card : ℝ) < (V.card : ℝ) * P.q / 2) :=
    bernProb_mono hB.hq0 hB.hq1 fun V' _ hng => lt_of_not_ge fun hge =>
      let hge' := hle.trans (hge.trans (Nat.cast_le.mpr (card_le_card subset_union_right)))
      hng ⟨hge', Nat.cast_le.mp (hkle.trans hge')⟩
  -- Apply Chebyshev's lower-tail inequality and relate `#V * q` to `sizeThresh ... P.d * q`.
  refine hmono.trans ((bernProb_card_lt_half V hq_pos hB.hq1 hV_pos).trans ?_)
  have hden : (1 / 2 : ℝ) * (sizeThresh n P.βStep P.d * P.q) ≤ (V.card : ℝ) * P.q := by
    have hmul := mul_le_mul_of_nonneg_right (le_trans (by linarith only [hsz_pos, hsz_le] :
      (1 / 2 : ℝ) * sizeThresh n P.βStep P.d ≤ (3 / 4 : ℝ) * sizeThresh n P.βStep ℓ) hV) hB.hq0
    linarith only [hmul]
  calc 4 / ((V.card : ℝ) * P.q)
      ≤ 4 / ((1 / 2 : ℝ) * (sizeThresh n P.βStep P.d * P.q)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 8 / (sizeThresh n P.βStep P.d * P.q) := by ring
    _ ≤ δ_layer / 12 := hB.hsize_tail

open scoped Classical in
/-- Unplanted failure bound for `StepGood` (vertex size + shrink) at one layer `ℓ < P.d`. -/
theorem oneStep_not_stepGood_prob_le
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ¬StepGood prog P U U' G_step st)) ≤ δ_layer / 6 := by
  have hsplit : bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ¬StepGood prog P U U' G_step st)) ≤
      bernExpect U P.q (fun U' =>
        if ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card) then
          (1 : ℝ) else 0) +
      bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
          (prog.lines k).op ≠ .not ∧
          ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)) := by
    rw [← bernExpect_add]
    exact bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
      bernProb_not_stepGood_split prog hB.hp0 hB.hp1 U U' st
  have hPart1 : bernExpect U P.q (fun U' =>
      if ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card) then
        (1 : ℝ) else 0) ≤ δ_layer / 12 := by
    have hV : (3 / 4 : ℝ) * sizeThresh n P.βStep st.level ≤ (U.card : ℝ) :=
      by linarith only [hval.size_ge hgood, sizeThresh_nonneg n P.βStep st.level]
    rw [bernExpect_ite_eq_bernProb]
    simpa only [empty_union] using bernProb_stepSize_bad_le hB hlt (W := ∅) hV
  have hPart2 := (oneStep_shrinkBad_prob_le prog hB hval hlt hgood).trans
    (hB.hshrink_err st.level hlt).1
  linarith

open scoped Classical in
/-- Planted-weighted failure bound for `StepGood` at one layer `ℓ < P.d`. -/
theorem oneStep_not_stepGood_plant_le
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ¬StepGood prog P U U' G_step st)) ≤
      (δ_layer / 12) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) +
        (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by
  have hn1 : 1 ≤ n := hB.one_le_n
  have hszU : sizeThresh n P.βStep st.level ≤ (U.card : ℝ) := hval.size_ge hgood
  let Psz : Finset (Fin n) → Prop := fun U' =>
    ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card)
  let Psh : Finset (Fin n) → Finset (Edge n) → Prop := fun U' G_step =>
    ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
      (prog.lines k).op ≠ .not ∧
      ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body
  -- Split `¬StepGood` pointwise into the vertex-size failure and gate-shrink failure parts.
  have hsplit : bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ¬StepGood prog P U U' G_step st)) ≤
      bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) * (if Psz U' then 1 else 0)) +
      bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
        bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U')) := by
    rw [← bernExpect_add]
    refine bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (bernProb_not_stepGood_split prog hB.hp0 hB.hp1 U U' st) (Nat.cast_nonneg _)
  -- Part 1: condition on each `k`-clique `X ⊆ U'` and apply Chebyshev to `U \ X`.
  have hPart1 : bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      (if Psz U' then 1 else 0)) ≤ (δ_layer / 12) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) := by
    have hrew : ∀ U', U' ⊆ U → (U'.card.choose P.k : ℝ) * (if Psz U' then 1 else 0) =
        ∑ X ∈ U.powersetCard P.k, if X ⊆ U' then (if Psz U' then (1 : ℝ) else 0) else 0 := by
      intro U' hU'
      rw [← sum_filter, powersetCard_filter_subset_eq_powersetCard hU', sum_const,
        card_powersetCard, nsmul_eq_mul]
    rw [bernExpect_congr hrew, bernExpect_sum]
    calc ∑ X ∈ U.powersetCard P.k,
            bernExpect U P.q (fun U' => if X ⊆ U' then (if Psz U' then (1 : ℝ) else 0) else 0)
        ≤ ∑ _X ∈ U.powersetCard P.k, (P.q ^ P.k * (δ_layer / 12)) := by
            refine sum_le_sum fun X hX => ?_
            obtain ⟨hXU, hXk⟩ := mem_powersetCard.mp hX
            rw [bernExpect_mul_ind_subset hXU, hXk]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hB.hq0 _)
            have hUX_card : ((U \ X).card : ℝ) = (U.card : ℝ) - (P.k : ℝ) := by
              rw [card_sdiff_of_subset hXU, hXk, Nat.cast_sub (hXk ▸ card_le_card hXU)]
            have hUX_ge : (3 / 4 : ℝ) * sizeThresh n P.βStep st.level ≤ ((U \ X).card : ℝ) := by
              rw [hUX_card]
              linarith only [hszU, sizeThresh_antitone hn1 hB.hβ0 hlt.le, hB.hk_small]
            rw [bernExpect_ite_eq_bernProb]
            exact bernProb_stepSize_bad_le hB hlt (W := X) hUX_ge
      _ = (δ_layer / 12) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) := by
            rw [sum_const, card_powersetCard, nsmul_eq_mul]
            ring
  -- Part 2: bound `(#U').choose k ≤ n ^ k` and invoke the unplanted shrinkage failure bound.
  have hPart2 : bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U')) ≤
      (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by
    have hch_le : ∀ U' : Finset (Fin n), (U'.card.choose P.k : ℝ) ≤ (n : ℝ) ^ P.k := fun U' => by
      have h1 : U'.card.choose P.k ≤ n ^ P.k :=
        (Nat.choose_le_choose P.k (by simpa using card_le_univ U')).trans
          ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans
            (by
              rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow n P.k))
      exact_mod_cast h1
    calc bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
            bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U'))
        ≤ bernExpect U P.q (fun U' => (n : ℝ) ^ P.k *
            bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U')) :=
            bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
              mul_le_mul_of_nonneg_right (hch_le U') (bernProb_nonneg _ hB.hp0 hB.hp1 _)
      _ = (n : ℝ) ^ P.k * bernExpect U P.q (fun U' =>
            bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U')) := bernExpect_mul_const _ _ _ _
      _ ≤ (n : ℝ) ^ P.k * P.shrinkProb n (prog.cost Unbounded.andOrCost) st.level :=
            mul_le_mul_of_nonneg_left
              (oneStep_shrinkBad_prob_le prog hB hval hlt hgood) (by positivity)
      _ ≤ (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) :=
            (hB.hshrink_err st.level hlt).2
  linarith only [hsplit, hPart1, hPart2]

end StepGoodBounds

/-! ### Section 4: `BranchDNFBounds` and `CleanBatch` failure probability bounds -/

/-- Width, support, truncation-inclusion, and weight bounds for a branching DNF pair
`(trunc, nodes)` supported on `V`. -/
structure BranchDNFBounds (V : Finset (Edge n)) (p : ℝ) (R : ℕ) (wTrunc wNodes : ℝ)
    (trunc nodes : PosDNF n) : Prop where
  /-- Every clause in `nodes` has size at most `R`. -/
  card_le : ∀ F ∈ nodes, F.card ≤ R
  /-- Every clause in `nodes` is supported on `V`. -/
  subset : ∀ F ∈ nodes, F ⊆ V
  /-- Every truncated clause belongs to `nodes`. -/
  trunc_subset_nodes : ∀ F ∈ trunc, F ∈ nodes
  /-- Total `p`-weight of `trunc` is at most `wTrunc`. -/
  trunc_weight_le : weightSum p trunc ≤ wTrunc
  /-- Total `p`-weight of `nodes` is at most `wNodes`. -/
  nodes_weight_le : weightSum p nodes ≤ wNodes

/-- Shared support, width, and weight bounds for `posBranch P.s (andRawPosList ch)`. -/
theorem posBranch_andRawPosList_bounds {P : ApproxParams}
    {U : Finset (Fin n)} {r : ℕ} {ch : List (SignedPairDNF n)}
    (hp0 : 0 ≤ P.p) (hγ0 : 0 ≤ P.γ)
    (hch_wf : ∀ S ∈ ch, S.body.WellFormed (cliqueEdges U) P.p P.γ r) :
    BranchDNFBounds (cliqueEdges U) P.p (P.s * r)
      (((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s)
      ((1 + (2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s)
      (posBranch P.s (andRawPosList ch)).trunc
      (posBranch P.s (andRawPosList ch)).nodes := by
  have hmem : ∀ D ∈ andRawPosList ch,
      IsSpread P.p P.γ D ∧ ∀ A ∈ D, A.card ≤ r ∧ A ⊆ cliqueEdges U := by
    intro D hD
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hD
    obtain ⟨hdom_wf, hdom_sp, _⟩ := hch_wf S (List.mem_filter.mp hS).1
    refine ⟨hdom_sp, fun A hA => ?_⟩
    obtain ⟨_, hcard, hsub⟩ := hdom_wf A hA
    exact ⟨hcard, hsub⟩
  refine
    { card_le := fun F hF => (posBranch_nodes_props (fun D hD => (hmem D hD).2) F hF).1
      subset := fun F hF => (posBranch_nodes_props (fun D hD => (hmem D hD).2) F hF).2
      trunc_subset_nodes := fun F hF => posBranch_trunc_subset_nodes P.s _ hF
      trunc_weight_le := posBranch_trunc_weight_le hp0 hγ0 fun D hD =>
        ⟨(hmem D hD).1, fun A hA => ((hmem D hD).2 A hA).1⟩
      nodes_weight_le := posBranch_nodes_weight_le hp0 hγ0 fun D hD =>
        ⟨(hmem D hD).1, fun A hA => ((hmem D hD).2 A hA).1⟩ }

/-- Shared node-size, support, truncation-inclusion, and weight bounds for `approxAndRawOut`. -/
theorem approxAndRawOut_bounds {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {ℓ : ℕ} {ch : List (SignedPairDNF n)}
    (hch_wf : ∀ S ∈ ch, S.body.WellFormed (cliqueEdges U) P.p P.γ (widthAt P.s ℓ)) :
    BranchDNFBounds (cliqueEdges U) P.p (P.rRawAt ℓ)
      (P.d0Weight ℓ * P.cleanStepWeight ℓ ^ P.s)
      (P.d0Weight ℓ * ((1 + P.cleanBound ℓ) * (1 + P.cleanStepWeight ℓ) ^ P.s))
      (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s ℓ) P.thresh ch).trunc
      (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s ℓ) P.thresh ch).nodes := by
  have hr_pos : 1 ≤ widthAt P.s ℓ := widthAt_pos hP.hs ℓ
  have hitems := andRawItems_valid (s := P.s) hP.hp0 hP.hγ0 hch_wf
  have hpb := posBranch_andRawPosList_bounds hP.hp0 hP.hγ0 hch_wf
  have hweights := approxAndRawOut_weights_le (s := P.s) hP.hp0 hP.hp1 hP.hγ0 hP.hγ1 hP.hτ0 hP.hτ1
    hr_pos (P.thresh_antitone hP.hL1) (fun t _ => P.thresh_one_le hP.hL1 t)
    (P.thresh_nonneg hP.hL1) hch_wf
  have hnode_prop : ∀ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s ℓ)
      P.thresh ch).nodes, x.card ≤ P.rRawAt ℓ ∧ x ⊆ cliqueEdges U := by
    intro x hx
    obtain ⟨B, hB0, hxB⟩ := mem_biUnion.mp hx
    have hBp : B.card ≤ P.s * widthAt P.s ℓ ∧ B ⊆ cliqueEdges U := by
      unfold andRawD0 at hB0
      split_ifs at hB0 with h1 h2
      · cases hB0
      · obtain rfl := mem_singleton.mp hB0
        exact ⟨Nat.zero_le _, empty_subset _⟩
      · have hBn := posBranch_accept_subset_nodes P.s _ hB0
        exact ⟨hpb.card_le B hBn, hpb.subset B hBn⟩
    have hγ0 : 0 ≤ P.γ := hP.hγ0
    obtain ⟨_, hnp_card, hnp_sub⟩ := cleanDiffAux_nodes_props hP.hp0 hP.hp1 (by positivity)
      hP.hτ0 hP.hτ1 (Nat.mul_pos (Nat.succ_pos P.s) hr_pos)
      (P.thresh_antitone hP.hL1) (fun t _ => P.thresh_one_le hP.hL1 t)
      (P.thresh_nonneg hP.hL1) hitems hBp.2 x hxB
    exact ⟨hnp_card.trans (Nat.add_le_add_right hBp.1 _), hnp_sub⟩
  refine
    { card_le := fun x hx => (hnode_prop x hx).1
      subset := fun x hx => (hnode_prop x hx).2
      trunc_subset_nodes := fun x hx => by
        obtain ⟨B, hB0, hxB⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨B, hB0, cleanDiffAux_trunc_subset_nodes _ _ _ _ _ _ _ _ hxB⟩
      trunc_weight_le := hweights.1
      nodes_weight_le := hweights.2 }

/-! ### Section 5: `CleanBatch` failure probability bounds -/

section BatchBounds

variable {g : ℕ} {P : ApproxParams} {δ_layer : ℝ}

open scoped Classical in
/-- Single-batch failure probability bound for a valid `CleanBatch` at a node `x` of
`approxAndRawOut`. -/
private theorem oneBatch_bad_prob_le (hB : ParamsLayerBudget n g P δ_layer)
    {U : Finset (Fin n)} {ℓ : ℕ} (hlt : ℓ < P.d)
    {E_X : Finset (Edge n)} (hEX : E_X.card ≤ P.k.choose 2)
    {x : Finset (Edge n)} (hxcard : x.card ≤ P.rRawAt ℓ)
    {b : CleanBatch n}
    (hbv : b.Valid (cliqueEdges U \ x) P.p
      ((2 : ℝ) ^ x.card * ((2 : ℝ) ^ P.rPosAt ℓ * P.γ)) P.τ
      (P.rPosAt ℓ) (widthAt P.s ℓ) P.thresh) :
    bernProb (cliqueEdges U) P.p (fun G => ¬b.GoodOn G E_X) ≤ P.batchErr n ℓ := by
  set r := widthAt P.s ℓ
  set rPos := P.rPosAt ℓ
  set rOut := P.rRawAt ℓ
  have hp0 := hB.hp0
  have hγ0 := hB.hγ0
  have hτ0 := hB.hτ0
  have hL0 : 0 ≤ P.L := zero_le_one.trans hB.hL1
  have hrPos_pos : 1 ≤ rPos := Nat.mul_pos (Nat.succ_pos P.s) (widthAt_pos hB.hs ℓ)
  have hbparams := hB.hbatch_params ℓ hlt
  have hcore_lt : b.core.card < rPos := hbv.core_card_lt
  have hrPos_le_max : rPos ≤ rPosMax P.s P.d :=
    Nat.mul_le_mul_left (P.s + 1) (widthAt_mono hB.hs hlt.le)
  -- Relate consecutive geometric thresholds: `thresh c = L * thresh (c + 1)`.
  have hth_eq : P.thresh b.core.card = P.L * P.thresh (b.core.card + 1) := by
    have hsub : rPosMax P.s P.d - b.core.card = (rPosMax P.s P.d - (b.core.card + 1)) + 1 := by
      omega
    unfold ApproxParams.thresh
    rw [hsub, pow_succ']
  set μ : ℝ := (b.petals.card : ℝ) * P.p ^ b.petalSize
  set M_lo : ℝ := P.thresh (b.core.card + 1)
  have hM_lo1 : 1 ≤ M_lo := P.thresh_one_le hB.hL1 _
  have hM_lo0 : 0 ≤ M_lo := zero_le_one.trans hM_lo1
  have hμ_gt : P.L * M_lo / (rPos : ℝ) < μ := hth_eq ▸ hbv.petals_weight_gt
  have hμ_pos : 0 < μ := lt_of_le_of_lt (by positivity) hμ_gt
  have hM_ratio : M_lo ≤ P.τ * μ := by
    have h1 : (rPos : ℝ) * M_lo ≤ (P.τ * P.L) * M_lo := mul_le_mul_of_nonneg_right hbparams.1 hM_lo0
    have h2 : M_lo ≤ P.τ * (P.L * M_lo / (rPos : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (rPos : ℝ))]
      linarith only [h1]
    exact h2.trans (mul_le_mul_of_nonneg_left hμ_gt.le hτ0.le)
  -- Check the spread-threshold hypothesis and apply `bernProb_cleanBatch_not_goodOn_le`.
  have hγθ : ((2 : ℝ) ^ x.card * ((2 : ℝ) ^ rPos * P.γ)) * P.τ⁻¹ ^ rPos ≤ P.τ := by
    have h2p : (2 : ℝ) ^ (x.card + rPos) ≤ (2 : ℝ) ^ (rOut + rPos) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((2 : ℝ) ^ x.card * ((2 : ℝ) ^ rPos * P.γ)) * P.τ⁻¹ ^ rPos
        = (2 : ℝ) ^ (x.card + rPos) * P.γ * P.τ⁻¹ ^ rPos := by
          rw [pow_add]
          ring
      _ ≤ (2 : ℝ) ^ (rOut + rPos) * P.γ * P.τ⁻¹ ^ rPos := by gcongr
      _ ≤ P.τ := hbparams.2
  have h1 := bernProb_cleanBatch_not_goodOn_le (U := U) (E_X := E_X) sdiff_subset
    hB.hp0 hB.hp1 (by positivity) hB.hτ0 hB.hτ1 hB.hτ0.le hB.hτ1
    (P.thresh_nonneg hB.hL1) hbv hμ_pos (hM_lo1.trans hM_ratio) hM_ratio hγθ le_rfl P.m
  -- Replace batch-specific `b.petalSize`, `μ`, and `E_X.card` by uniform layer-`ℓ` bounds.
  have hpet_le : b.petalSize ≤ rPos := hbv.petalSize_le
  have hden_le : 1 + (2 : ℝ) ^ b.petalSize * M_lo ≤ (1 + (2 : ℝ) ^ rPos) * M_lo := by
    have h2p : (2 : ℝ) ^ b.petalSize * M_lo ≤ (2 : ℝ) ^ rPos * M_lo :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hpet_le) hM_lo0
    linarith only [hM_lo1, h2p]
  have hratio1 : P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)) ≤
      μ / (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : P.L * M_lo ≤ μ * (rPos : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (rPos : ℝ))).mp hμ_gt.le
    calc P.L * (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo))
        ≤ P.L * (8 * ((1 + (2 : ℝ) ^ rPos) * M_lo)) := by gcongr
      _ = (P.L * M_lo) * (8 * (1 + (2 : ℝ) ^ rPos)) := by ring
      _ ≤ (μ * (rPos : ℝ)) * (8 * (1 + (2 : ℝ) ^ rPos)) := by gcongr
      _ = μ * (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)) := by ring
  have hexp1 : Real.exp (-μ / (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo))) ≤
      Real.exp (-P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact neg_le_neg hratio1
  have hexp2 : Real.exp (-(P.τ * μ) / (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo))) ≤
      Real.exp (-(P.τ * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, mul_div_assoc P.τ μ, mul_div_assoc P.τ P.L]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hratio1 hτ0.le)
  have hpow_m : ((2 : ℝ) ^ (2 * (P.m * (b.petalSize + r) + E_X.card) + 4) * P.τ) ^ P.m ≤
      ((2 : ℝ) ^ (2 * (P.m * (rPos + r) + P.k.choose 2) + 4) * P.τ) ^ P.m := by
    have hpm : P.m * (b.petalSize + r) ≤ P.m * (rPos + r) := Nat.mul_le_mul_left P.m (by omega)
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hτ0.le) P.m
  have hVcard := card_add_one_pow_le_sq (U := U) (S := cliqueEdges U \ x) sdiff_subset r
  have h3 := mul_le_mul hVcard hexp2 (Real.exp_pos _).le (by positivity)
  linarith only [h1, hexp1, hpow_m, h3]

open scoped Classical in
/-- Uniform batch failure bound for `cleanAt` at any `x ∈ (approxAndRawOut ...).nodes` and fixed
`E_X` with `E_X.card ≤ P.k.choose 2`. -/
theorem oneGate_batches_bad_prob_le {gBudget : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g)
    (hB : ParamsLayerBudget n gBudget P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) {E_X : Finset (Edge n)} (hEX : E_X.card ≤ P.k.choose 2) :
    bernProb (cliqueEdges U) P.p (fun G =>
      ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
          (gateChildren prog st.wireApprox k)).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ (P.rPosAt st.level) P.thresh
          (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
          ¬b.GoodOn G E_X) ≤ P.batchCount n st.level * P.batchErr n st.level := by
  set r := widthAt P.s st.level
  set rPos := P.rPosAt st.level
  set ch := gateChildren prog st.wireApprox k
  have hp0 := hB.hp0
  have hγ0 := hB.hγ0
  have hτ0 := hB.hτ0
  have hr_pos : 1 ≤ r := widthAt_pos hB.hs st.level
  have hrPos_pos : 1 ≤ rPos := Nat.mul_pos (Nat.succ_pos P.s) hr_pos
  have hch_wf := gateChildren_wellFormed prog hval hgood heq hne
  have hitems := andRawItems_valid (s := P.s) hB.hp0 hB.hγ0 hch_wf
  have hnodes_b := approxAndRawOut_bounds hB.toParamsStepOK hch_wf
  have hbErr0 := hB.toParamsStepOK.batchErr_nonneg st.level
  -- Union bound over nodes `x` and distinct batches `b` produced by `cleanAt`.
  have hcov : bernProb (cliqueEdges U) P.p (fun G =>
      ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh (andRawItems P.s ch) x).batches,
          ¬b.GoodOn G E_X) ≤
      ∑ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
        ∑ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
            (andRawItems P.s ch) x).batches.toFinset,
          bernProb (cliqueEdges U) P.p (fun G => ¬b.GoodOn G E_X) := by
    refine (bernProb_exists_le _ _ hB.hp0 hB.hp1
      (fun x G => ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
        (andRawItems P.s ch) x).batches, ¬b.GoodOn G E_X)).trans (sum_le_sum fun x _ => ?_)
    have h1 := bernProb_mono hB.hp0 hB.hp1 (s := cliqueEdges U)
      (P := fun G => ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
        (andRawItems P.s ch) x).batches, ¬b.GoodOn G E_X)
      (Q := fun G => ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
        (andRawItems P.s ch) x).batches.toFinset, ¬b.GoodOn G E_X)
      (fun G _ ⟨b, hb, hng⟩ => ⟨b, List.mem_toFinset.mpr hb, hng⟩)
    exact h1.trans
      (bernProb_exists_le _ _ hB.hp0 hB.hp1 fun (b : CleanBatch n) G => ¬b.GoodOn G E_X)
  -- Bound each batch by `batchErr` and count distinct batch cores and nodes.
  refine hcov.trans ?_
  calc _ ≤ ∑ _x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes,
            (((n ^ 2 + 1 : ℝ) ^ rPos) * P.batchErr n st.level) := by
          refine sum_le_sum fun x hx => ?_
          have hinv := cleanAt_inv hB.hp0 hB.hp1 (by positivity) hB.hτ0 hB.hτ1 hrPos_pos
            (P.thresh_antitone hB.hL1) (fun t _ => P.thresh_one_le hB.hL1 t)
            (P.thresh_nonneg hB.hL1) hitems x
          calc _ ≤ ∑ _b ∈ (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
                    (andRawItems P.s ch) x).batches.toFinset, P.batchErr n st.level := by
                  refine sum_le_sum fun b hb => ?_
                  obtain ⟨_, _, _, _, hbv⟩ := hinv.batches_valid b (List.mem_toFinset.mp hb)
                  exact oneBatch_bad_prob_le hB hlt hEX (hnodes_b.card_le x hx) hbv
            _ = ((cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
                  (andRawItems P.s ch) x).batches.toFinset.card : ℝ) * P.batchErr n st.level := by
                  rw [sum_const, nsmul_eq_mul]
            _ ≤ ((n ^ 2 + 1 : ℝ) ^ rPos) * P.batchErr n st.level := by
                  refine mul_le_mul_of_nonneg_right ?_ hbErr0
                  set bs := (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh
                    (andRawItems P.s ch) x).batches
                  have hinj : Set.InjOn CleanBatch.core (bs.toFinset : Set (CleanBatch n)) :=
                    fun b₁ hb₁ b₂ hb₂ hce =>
                      (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hinv.batches_nodup)).mp
                        hinv.batches_nodup _ (List.mem_toFinset.mp hb₁) _
                        (List.mem_toFinset.mp hb₂) hce
                  rw [← card_image_of_injOn hinj]
                  refine card_le_sq_add_one_pow (U := U) (fun C hC => ?_) (fun C hC => ?_)
                  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
                    obtain ⟨_, _, _, _, hbv⟩ := hinv.batches_valid b (List.mem_toFinset.mp hb)
                    exact hbv.core_card_lt.le
                  · obtain ⟨b, hb, rfl⟩ := mem_image.mp hC
                    obtain ⟨_, _, _, _, hbv⟩ := hinv.batches_valid b (List.mem_toFinset.mp hb)
                    exact hbv.core_sub.trans sdiff_subset
    _ = ((approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes.card : ℝ) *
          (((n ^ 2 + 1 : ℝ) ^ rPos) * P.batchErr n st.level) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ P.batchCount n st.level * P.batchErr n st.level := by
          dsimp only [ApproxParams.batchCount]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (card_le_sq_add_one_pow hnodes_b.card_le hnodes_b.subset) (by positivity)

end BatchBounds

end Cslib.Circuits.Boolean.RossmanClique
