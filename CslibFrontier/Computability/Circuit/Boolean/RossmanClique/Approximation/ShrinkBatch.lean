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
import Mathlib.Tactic.Positivity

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
  have hM : 0 ≤ P.rawMaxSpread ℓ :=
    hP.hγ0.trans ((le_max_left _ _).trans (le_max_left _ _))
  exact pow_nonneg (div_nonneg (mul_nonneg (shrinkConst_nonneg ..)
    (add_nonneg (mul_nonneg hP.hq0 hM) (mul_nonneg hP.hp0 (by linarith)))) hP.hγsh0.le) _

private theorem ParamsStepOK.batchErr_nonneg {P : ApproxParams} (hP : ParamsStepOK n P) (ℓ : ℕ) :
    0 ≤ P.batchErr n ℓ := by
  have := hP.hτ0
  positivity

private theorem sizeThresh_nonneg (n : ℕ) (βStep : ℝ) (ℓ : ℕ) : 0 ≤ sizeThresh n βStep ℓ := by
  unfold sizeThresh
  positivity

private theorem ParamsLayerBudget.sizeThresh_pos {g : ℕ} {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n g P δ_layer) : 0 < sizeThresh n P.βStep P.d := by
  linarith [hB.hk_small, Nat.cast_pos (α := ℝ).mpr (Nat.zero_lt_of_lt hB.two_le_k)]

/-! ### Section 2: Cardinality, threshold, and Bernoulli-probability helpers -/

/-- Helper: `#(cliqueEdges U) ≤ n ^ 2`. -/
private theorem card_cliqueEdges_le_sq (U : Finset (Fin n)) : (cliqueEdges U).card ≤ n ^ 2 :=
  (card_cliqueEdges U).trans_le <|
    (Nat.choose_le_choose 2 (by simpa using card_le_univ U)).trans
      (Nat.choose_two_right n ▸ (Nat.div_le_self _ _).trans
        ((Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans_eq (sq n).symm))

/-- Any edge set `S ⊆ cliqueEdges U` satisfies `(#S + 1) ^ r ≤ (n ^ 2 + 1) ^ r`. -/
private theorem card_add_one_pow_le_sq {U : Finset (Fin n)} {S : Finset (Edge n)}
    (hS : S ⊆ cliqueEdges U) (r : ℕ) :
    ((S.card + 1 : ℝ) ^ r) ≤ (n ^ 2 + 1 : ℝ) ^ r := by
  have : (S.card : ℝ) ≤ (n ^ 2 : ℝ) := by
    exact_mod_cast (card_le_card hS).trans (card_cliqueEdges_le_sq U)
  gcongr

/-- Any family of subsets of `cliqueEdges U` of size `≤ r` has cardinality `≤ (n ^ 2 + 1) ^ r`. -/
private theorem card_le_sq_add_one_pow {U : Finset (Fin n)} {S : Finset (Finset (Edge n))} {r : ℕ}
    (hcard : ∀ A ∈ S, A.card ≤ r) (hsub : ∀ A ∈ S, A ⊆ cliqueEdges U) :
    (S.card : ℝ) ≤ (n ^ 2 + 1 : ℝ) ^ r :=
  (Nat.cast_le.mpr <| (card_le_card fun A hA =>
      mem_filter.mpr ⟨mem_powerset.mpr (hsub A hA), hcard A hA⟩).trans
    ((card_filter_powerset_card_le_eq_sum_choose _ _).trans_le
      (Cslib.sum_range_choose_le_add_one_pow _ _))).trans
    (by simpa using card_add_one_pow_le_sq (U := U) Subset.rfl r)

/-- `sizeThresh n βStep ℓ` is antitone in `ℓ` for `n ≥ 1` and `βStep ≥ 0`. -/
private theorem sizeThresh_antitone {n : ℕ} {βStep : ℝ} (hn : 1 ≤ n) (hβ : 0 ≤ βStep)
    {a b : ℕ} (hab : a ≤ b) : sizeThresh n βStep b ≤ sizeThresh n βStep a :=
  mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hab) hβ]))
    (by positivity) (by positivity)

/-- `(1 / 2) * n ^ (1 - (d + 1) * βStep) ≤ sizeThresh n βStep ℓ` for all `ℓ ≤ d`. -/
theorem half_rpow_le_sizeThresh {n d ℓ : ℕ} {βStep : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ βStep) (hℓ : ℓ ≤ d)
    (hsz : (2 : ℝ) * (4 : ℝ) ^ d ≤ (n : ℝ) ^ βStep) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ((d + 1 : ℕ) : ℝ) * βStep) ≤ sizeThresh n βStep ℓ := by
  refine le_trans ?_ (sizeThresh_antitone hn hβ hℓ)
  have hcoef : 1 / (2 * (n : ℝ) ^ βStep) ≤ (1 / 4 : ℝ) ^ d := by
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    linarith [hsz, show (0 : ℝ) ≤ (4 : ℝ) ^ d by positivity]
  calc _ = (1 / (2 * (n : ℝ) ^ βStep)) * (n : ℝ) ^ (1 - (d : ℝ) * βStep) := by
          rw [show (1 : ℝ) - ((d + 1 : ℕ) : ℝ) * βStep = (1 - (d : ℝ) * βStep) - βStep by
            push_cast
            ring, Real.rpow_sub (by exact_mod_cast hn)]
          ring
    _ ≤ sizeThresh n βStep d := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Recurrence `sizeThresh n βStep (ℓ + 1) = (1 / 4) * sizeThresh n βStep ℓ * n ^ (-βStep)`. -/
private theorem sizeThresh_succ {n : ℕ} {βStep : ℝ} (hn : 1 ≤ n) (ℓ : ℕ) :
    sizeThresh n βStep (ℓ + 1) = (1 / 4 : ℝ) * sizeThresh n βStep ℓ * (n : ℝ) ^ (-βStep) := by
  unfold sizeThresh
  rw [pow_succ', show (1 : ℝ) - ((ℓ + 1 : ℕ) : ℝ) * βStep = (1 - (ℓ : ℝ) * βStep) + (-βStep) by
    push_cast
    ring, Real.rpow_add (by exact_mod_cast hn)]
  ring

private theorem bernProb_sdiff_eq {U U' : Finset (Fin n)} (p : ℝ)
    (P : Finset (Edge n) → Prop) :
    bernProb (cliqueEdges U \ cliqueEdges U') p P =
      bernProb (cliqueEdges U) p (fun G => P (G \ cliqueEdges U')) := by
  classical
  unfold bernProb
  rw [← bernExpect_of_subset (sdiff_subset (s := cliqueEdges U) (t := cliqueEdges U')) p]
  refine bernExpect_congr fun G hG => congrArg (fun S => if P S then (1 : ℝ) else 0) <|
    Finset.ext fun e => by
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hG h1, h2⟩⟩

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
    hB.hγ0.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hshTerm0 := hB.toParamsStepOK.shrinkTerm_nonneg st.level
  have hUcard := card_add_one_pow_le_sq (U := U) Subset.rfl (P.rRawAt st.level)
  set F := (rawGateAt prog P U st k).body
  obtain ⟨hdom_raw, hdom_sp, hneg_raw⟩ :=
    rawGateAt_wellFormed prog hB.toParamsStepOK hval hlt hgood k hkd hne
  have hbd : ∀ {D : PosDNF n}, (∀ A ∈ D, A.card ≤ P.rRawAt st.level ∧ A ⊆ cliqueEdges U) →
      IsSpread P.p (P.rawMaxSpread st.level) D →
      bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p fun G =>
        ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') D)) ≤
        ((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) * P.shrinkTerm st.level := fun hD hsp =>
    (bernExpect_not_isSpread_restrictPosDNF_le hB.hp0 hB.hp1 hB.hq0 hB.hq1 hMboth0
      hB.hγsh0 hD hsp P.m).trans (mul_le_mul_of_nonneg_right hUcard hshTerm0)
  refine ((bernExpect_le_bernExpect (g := fun U' =>
      bernProb (cliqueEdges U) P.p (fun G =>
        ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') F.dom)) +
      ∑ A ∈ F.dom, bernProb (cliqueEdges U) P.p (fun G =>
        ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') (F.neg A))))
      hB.hq0 hB.hq1 fun U' _ => by
      rw [bernProb_sdiff_eq P.p]
      exact (bernProb_mono hB.hp0 hB.hp1 fun G _ hng => by
        unfold ShrinkGoodFor at hng
        push Not at hng
        exact (em _).elim (fun h => Or.inr (hng h)) Or.inl).trans
        ((bernProb_or_le _ hB.hp0 hB.hp1 _ _).trans
          (add_le_add le_rfl (bernProb_exists_le F.dom _ hB.hp0 hB.hp1 _)))).trans_eq <| by
      rw [bernExpect_add, bernExpect_sum]).trans ?_
  have hdom_le := hbd hdom_raw (hdom_sp.mono_gamma (le_max_left _ _))
  have hneg_le : ∑ A ∈ F.dom, bernExpect U P.q (fun U' => bernProb (cliqueEdges U) P.p fun G =>
        ¬IsSpread P.p P.γShrunk (restrictPosDNF U' (G \ cliqueEdges U') (F.neg A))) ≤
      ((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) *
        (((n ^ 2 + 1 : ℝ) ^ P.rRawAt st.level) * P.shrinkTerm st.level) :=
    ((sum_le_sum fun A hA => hbd (fun B hB' => ⟨((hneg_raw A hA).1 B hB').2.1,
      ((hneg_raw A hA).1 B hB').2.2⟩) ((hneg_raw A hA).2.1.mono_gamma (le_max_right _ _))).trans_eq
      (by rw [sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right
        (card_le_sq_add_one_pow (fun A hA => (hdom_raw A hA).1) (fun A hA => (hdom_raw A hA).2))
        (by positivity))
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
  refine (((bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
    (bernProb_mono hB.hp0 hB.hp1 (Q := fun G_step => ∃ k ∈ active,
        ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body)
      fun _ _ ⟨k, hkd, hne, hns⟩ => ⟨k, mem_filter.mpr ⟨mem_univ k, hkd, hne⟩, hns⟩).trans
      (bernProb_exists_le active _ hB.hp0 hB.hp1 _)).trans_eq (bernExpect_sum active U P.q _)).trans
    ((sum_le_sum fun k hk =>
      oneGate_shrinkBad_prob_le prog hB hval hlt hgood k (mem_filter.mp hk).2.1
        (mem_filter.mp hk).2.2).trans_eq (by rw [sum_const, nsmul_eq_mul]))).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ?_) (by positivity)) (by positivity)) hshTerm0
  rw [Unbounded.cost_andOrCost_eq_card]
  exact card_le_card fun k hk => mem_filter.mpr ⟨mem_univ k, (mem_filter.mp hk).2.2⟩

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
  refine (bernProb_mono hp0 hp1 (Q := fun G_step => Psz ∨ Psh G_step) fun G_step _ hng =>
    by_contra fun h => by
      push Not at h
      exact hng ⟨h.1.1, h.1.2, fun k hkd hne => not_not.mp fun hns => h.2 ⟨k, hkd, hne, hns⟩⟩).trans
    ((bernProb_or_le _ hp0 hp1 (fun _ => Psz) Psh).trans
      (add_le_add (le_of_eq (by
        change bernProb _ P.p (fun _ => Psz) = if Psz then 1 else 0
        by_cases h : Psz <;> simp [h, bernProb, bernExpect_const])) le_rfl))

open scoped Classical in
/-- Chebyshev size-tail bound shared by unplanted (`W = ∅`) and planted (`W = X`) layers. -/
private theorem bernProb_stepSize_bad_le (hB : ParamsLayerBudget n g P δ_layer)
    {ℓ : ℕ} (hlt : ℓ < P.d)
    {V W : Finset (Fin n)} (hV : (3 / 4 : ℝ) * sizeThresh n P.βStep ℓ ≤ (V.card : ℝ)) :
    bernProb V P.q (fun V' =>
      ¬(sizeThresh n P.βStep (ℓ + 1) ≤ ((W ∪ V').card : ℝ) ∧ P.k ≤ (W ∪ V').card)) ≤
      δ_layer / 12 := by
  have hsz_pos : 0 < sizeThresh n P.βStep P.d := hB.sizeThresh_pos
  have hsz_le := sizeThresh_antitone hB.one_le_n hB.hβ0 hlt.le
  have hV_pos : 0 < V.card :=
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hsz_pos, hsz_le]) hV)
  have hle : sizeThresh n P.βStep (ℓ + 1) ≤ (V.card : ℝ) * P.q / 2 := by
    rw [sizeThresh_succ hB.one_le_n ℓ, ← hB.hq_eq]
    linarith only [mul_le_mul_of_nonneg_right hV hB.hq0,
      mul_nonneg (by linarith only [hsz_pos, hsz_le] : 0 ≤ sizeThresh n P.βStep ℓ) hB.hq0]
  have hkle : (P.k : ℝ) ≤ sizeThresh n P.βStep (ℓ + 1) := by
    linarith only [sizeThresh_antitone hB.one_le_n hB.hβ0 hlt, hB.hk_small]
  refine ((bernProb_mono hB.hq0 hB.hq1 fun V' _ hng => lt_of_not_ge fun hge =>
    let hge' := hle.trans (hge.trans (Nat.cast_le.mpr (card_le_card subset_union_right)))
    hng ⟨hge', Nat.cast_le.mp (hkle.trans hge')⟩).trans
    (bernProb_card_lt_half V hB.q_pos hB.hq1 hV_pos)).trans ?_
  have hden : (1 / 2 : ℝ) * (sizeThresh n P.βStep P.d * P.q) ≤ (V.card : ℝ) * P.q := by
    linarith only [mul_le_mul_of_nonneg_right (le_trans (by linarith only [hsz_pos, hsz_le] :
      (1 / 2 : ℝ) * sizeThresh n P.βStep P.d ≤ (3 / 4 : ℝ) * sizeThresh n P.βStep ℓ) hV) hB.hq0]
  exact ((div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num)
    (mul_pos hsz_pos hB.q_pos)) hden).trans_eq (by ring)).trans hB.hsize_tail

open scoped Classical in
/-- Unplanted failure bound for `StepGood` (vertex size + shrink) at one layer `ℓ < P.d`. -/
theorem oneStep_not_stepGood_prob_le
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernExpect U P.q (fun U' => bernProb (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => ¬StepGood prog P U U' G_step st)) ≤ δ_layer / 6 := by
  have hsplit := (bernExpect_le_bernExpect (s := U) hB.hq0 hB.hq1 fun U' _ =>
    bernProb_not_stepGood_split prog hB.hp0 hB.hp1 U U' st).trans_eq (bernExpect_add ..)
  have hPart1 : bernExpect U P.q (fun U' =>
      if ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card) then
        (1 : ℝ) else 0) ≤ δ_layer / 12 := by
    rw [bernExpect_ite_eq_bernProb]
    simpa only [empty_union] using bernProb_stepSize_bad_le hB hlt (W := ∅)
      (by linarith only [hval.size_ge hgood, sizeThresh_nonneg n P.βStep st.level])
  linarith [hsplit, hPart1, (oneStep_shrinkBad_prob_le prog hB hval hlt hgood).trans
    (hB.hshrink_err st.level hlt).1]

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
  let Psz : Finset (Fin n) → Prop := fun U' =>
    ¬(sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ) ∧ P.k ≤ U'.card)
  let Psh : Finset (Fin n) → Finset (Edge n) → Prop := fun U' G_step =>
    ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
      (prog.lines k).op ≠ .not ∧
      ¬ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body
  have hsplit := (bernExpect_le_bernExpect (s := U) hB.hq0 hB.hq1 fun U' _ =>
    (mul_le_mul_of_nonneg_left (bernProb_not_stepGood_split prog hB.hp0 hB.hp1 U U' st)
      (Nat.cast_nonneg (U'.card.choose P.k))).trans_eq (mul_add ..)).trans_eq (bernExpect_add ..)
  have hPart1 : bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      (if Psz U' then 1 else 0)) ≤ (δ_layer / 12) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) := by
    rw [bernExpect_congr (g := fun U' =>
      ∑ X ∈ U.powersetCard P.k, if X ⊆ U' then (if Psz U' then (1 : ℝ) else 0) else 0)
      fun U' hU' => by
        rw [← sum_filter, powersetCard_filter_subset_eq_powersetCard hU', sum_const,
          card_powersetCard, nsmul_eq_mul], bernExpect_sum]
    refine (sum_le_sum (g := fun _ => P.q ^ P.k * (δ_layer / 12)) fun X hX => ?_).trans_eq <| by
      rw [sum_const, card_powersetCard, nsmul_eq_mul]
      ring
    obtain ⟨hXU, hXk⟩ := mem_powersetCard.mp hX
    rw [bernExpect_mul_ind_subset hXU, hXk, bernExpect_ite_eq_bernProb]
    refine mul_le_mul_of_nonneg_left (bernProb_stepSize_bad_le hB hlt (W := X) ?_)
      (pow_nonneg hB.hq0 _)
    rw [card_sdiff_of_subset hXU, hXk, Nat.cast_sub (hXk ▸ card_le_card hXU)]
    linarith only [hval.size_ge hgood, sizeThresh_antitone hB.one_le_n hB.hβ0 hlt.le, hB.hk_small]
  have hPart2 : bernExpect U P.q (fun U' => (U'.card.choose P.k : ℝ) *
      bernProb (cliqueEdges U \ cliqueEdges U') P.p (Psh U')) ≤
      (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) :=
    ((bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ => mul_le_mul_of_nonneg_right
      ((Nat.cast_le (α := ℝ).mpr ((Nat.choose_le_choose P.k (by simpa using card_le_univ U')).trans
        ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans <| by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow n P.k))).trans_eq (Nat.cast_pow n P.k))
      (bernProb_nonneg _ hB.hp0 hB.hp1 _)).trans_eq (bernExpect_mul_const ..)).trans
      ((mul_le_mul_of_nonneg_left (oneStep_shrinkBad_prob_le prog hB hval hlt hgood)
        (by positivity)).trans (hB.hshrink_err st.level hlt).2)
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
      IsSpread P.p P.γ D ∧ ∀ A ∈ D, A.card ≤ r ∧ A ⊆ cliqueEdges U := fun _ hD => by
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hD
    obtain ⟨hd, hsp, _⟩ := hch_wf S (List.mem_filter.mp hS).1
    exact ⟨hsp, fun A hA => ⟨(hd A hA).2.1, (hd A hA).2.2⟩⟩
  exact ⟨fun F hF => (posBranch_nodes_props (fun D hD => (hmem D hD).2) F hF).1,
    fun F hF => (posBranch_nodes_props (fun D hD => (hmem D hD).2) F hF).2,
    fun _ hF => posBranch_trunc_subset_nodes P.s _ hF,
    posBranch_trunc_weight_le hp0 hγ0
      (fun D hD => ⟨(hmem D hD).1, fun A hA => ((hmem D hD).2 A hA).1⟩),
    posBranch_nodes_weight_le hp0 hγ0
      (fun D hD => ⟨(hmem D hD).1, fun A hA => ((hmem D hD).2 A hA).1⟩)⟩

/-- Shared node-size, support, truncation-inclusion, and weight bounds for `approxAndRawOut`. -/
theorem approxAndRawOut_bounds {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {ℓ : ℕ} {ch : List (SignedPairDNF n)}
    (hch_wf : ∀ S ∈ ch, S.body.WellFormed (cliqueEdges U) P.p P.γ (widthAt P.s ℓ)) :
    BranchDNFBounds (cliqueEdges U) P.p (P.rRawAt ℓ)
      (P.d0Weight ℓ * P.cleanStepWeight ℓ ^ P.s)
      (P.d0Weight ℓ * ((1 + P.cleanBound ℓ) * (1 + P.cleanStepWeight ℓ) ^ P.s))
      (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s ℓ) P.thresh ch).trunc
      (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s ℓ) P.thresh ch).nodes := by
  have hr_pos := widthAt_pos hP.hs ℓ
  have hpb := posBranch_andRawPosList_bounds hP.hp0 hP.hγ0 hch_wf
  have hweights := approxAndRawOut_weights_le (s := P.s) hP.hp0 hP.hp1 hP.hγ0 hP.hγ1 hP.hτ0 hP.hτ1
    hr_pos (P.thresh_antitone hP.hL1) (fun t _ => P.thresh_one_le hP.hL1 t)
    (P.thresh_nonneg hP.hL1) hch_wf
  have hnode : ∀ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s ℓ)
      P.thresh ch).nodes, x.card ≤ P.rRawAt ℓ ∧ x ⊆ cliqueEdges U := fun x hx => by
    obtain ⟨B, hB0, hxB⟩ := mem_biUnion.mp hx
    have hBp : B.card ≤ P.s * widthAt P.s ℓ ∧ B ⊆ cliqueEdges U := by
      unfold andRawD0 at hB0
      split_ifs at hB0
      · cases hB0
      · exact mem_singleton.mp hB0 ▸ ⟨Nat.zero_le _, empty_subset _⟩
      · exact ⟨hpb.card_le B (posBranch_accept_subset_nodes P.s _ hB0),
          hpb.subset B (posBranch_accept_subset_nodes P.s _ hB0)⟩
    have := hP.hγ0
    obtain ⟨_, hc, hs⟩ := cleanDiffAux_nodes_props hP.hp0 hP.hp1 (by positivity)
      hP.hτ0 hP.hτ1 (Nat.mul_pos (Nat.succ_pos P.s) hr_pos) (P.thresh_antitone hP.hL1)
      (fun t _ => P.thresh_one_le hP.hL1 t) (P.thresh_nonneg hP.hL1)
      (andRawItems_valid (s := P.s) hP.hp0 hP.hγ0 hch_wf) hBp.2 x hxB
    exact ⟨hc.trans (Nat.add_le_add_right hBp.1 _), hs⟩
  exact ⟨fun x hx => (hnode x hx).1, fun x hx => (hnode x hx).2, fun _ hx =>
      let ⟨B, hB0, hxB⟩ := mem_biUnion.mp hx
      mem_biUnion.mpr ⟨B, hB0, cleanDiffAux_trunc_subset_nodes _ _ _ _ _ _ _ _ hxB⟩,
    hweights.1, hweights.2⟩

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
  have hγ0 := hB.hγ0
  have hτ0 := hB.hτ0
  have hL0 : 0 ≤ P.L := zero_le_one.trans hB.hL1
  have hrPos_pos : 1 ≤ rPos := Nat.mul_pos (Nat.succ_pos P.s) (widthAt_pos hB.hs ℓ)
  have hbparams := hB.hbatch_params ℓ hlt
  set μ : ℝ := (b.petals.card : ℝ) * P.p ^ b.petalSize
  set M_lo : ℝ := P.thresh (b.core.card + 1)
  have hM_lo1 : 1 ≤ M_lo := P.thresh_one_le hB.hL1 _
  have hμ_gt : P.L * M_lo / (rPos : ℝ) < μ := by
    have := hbv.core_card_lt
    have : rPos ≤ rPosMax P.s P.d := Nat.mul_le_mul_left (P.s + 1) (widthAt_mono hB.hs hlt.le)
    have hth_eq : P.thresh b.core.card = P.L * M_lo := by
      dsimp only [M_lo, ApproxParams.thresh]
      rw [show rPosMax P.s P.d - b.core.card = (rPosMax P.s P.d - (b.core.card + 1)) + 1 by omega,
        pow_succ']
    exact hth_eq ▸ hbv.petals_weight_gt
  have hM_ratio : M_lo ≤ P.τ * μ :=
    (show M_lo ≤ P.τ * (P.L * M_lo / (rPos : ℝ)) by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < rPos)]
      linarith only [mul_le_mul_of_nonneg_right hbparams.1 (zero_le_one.trans hM_lo1)]).trans
      (mul_le_mul_of_nonneg_left hμ_gt.le hτ0.le)
  have hγθ : ((2 : ℝ) ^ x.card * ((2 : ℝ) ^ rPos * P.γ)) * P.τ⁻¹ ^ rPos ≤ P.τ := by
    have h2 : (2 : ℝ) ^ x.card * (2 : ℝ) ^ rPos ≤ (2 : ℝ) ^ (P.rRawAt ℓ + rPos) :=
      (pow_add (2 : ℝ) _ _).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hγ0)
      (by positivity : 0 ≤ P.τ⁻¹ ^ rPos), hbparams.2]
  have h1 := bernProb_cleanBatch_not_goodOn_le (U := U) (E_X := E_X) sdiff_subset
    hB.hp0 hB.hp1 (by positivity) hB.hτ0 hB.hτ1 hB.hτ0.le hB.hτ1
    (P.thresh_nonneg hB.hL1) hbv (lt_of_le_of_lt (by positivity) hμ_gt)
    (hM_lo1.trans hM_ratio) hM_ratio hγθ le_rfl P.m
  have hratio1 : P.L / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos)) ≤
      μ / (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo)) := by
    have hden_le : 1 + (2 : ℝ) ^ b.petalSize * M_lo ≤ (1 + (2 : ℝ) ^ rPos) * M_lo := by
      linarith only [hM_lo1, mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hbv.petalSize_le) (zero_le_one.trans hM_lo1)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : P.L * M_lo ≤ μ * (rPos : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < rPos)).mp hμ_gt.le
    nlinarith [mul_le_mul_of_nonneg_left hden_le (by positivity : (0 : ℝ) ≤ 8 * P.L),
      mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 8 * (1 + (2 : ℝ) ^ rPos))]
  have hexp : ∀ c : ℝ, 0 ≤ c →
      Real.exp (-(c * μ) / (8 * (1 + (2 : ℝ) ^ b.petalSize * M_lo))) ≤
        Real.exp (-(c * P.L) / (8 * (rPos : ℝ) * (1 + (2 : ℝ) ^ rPos))) := fun c hc =>
    Real.exp_le_exp.mpr <| by
      rw [neg_div, neg_div, mul_div_assoc c μ, mul_div_assoc c P.L]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hratio1 hc)
  have hpow_m : ((2 : ℝ) ^ (2 * (P.m * (b.petalSize + r) + E_X.card) + 4) * P.τ) ^ P.m ≤
      ((2 : ℝ) ^ (2 * (P.m * (rPos + r) + P.k.choose 2) + 4) * P.τ) ^ P.m :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (by
        have := Nat.mul_le_mul_left P.m (Nat.add_le_add_right hbv.petalSize_le r)
        omega)) hτ0.le) P.m
  linarith only [h1, by simpa only [one_mul] using hexp 1 zero_le_one, hpow_m,
    mul_le_mul (card_add_one_pow_le_sq (U := U) (S := cliqueEdges U \ x) sdiff_subset r)
      (hexp P.τ hτ0.le) (Real.exp_pos _).le (by positivity)]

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
  set nodes := (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh ch).nodes
  set bs : Finset (Edge n) → List (CleanBatch n) := fun x =>
    (cleanAt (cliqueEdges U) P.p P.τ rPos P.thresh (andRawItems P.s ch) x).batches
  have hγ0 := hB.hγ0
  have hrPos_pos : 1 ≤ rPos := Nat.mul_pos (Nat.succ_pos P.s) (widthAt_pos hB.hs st.level)
  have hch_wf := gateChildren_wellFormed prog hval hgood heq hne
  have hitems := andRawItems_valid (s := P.s) hB.hp0 hB.hγ0 hch_wf
  have hnodes_b := approxAndRawOut_bounds hB.toParamsStepOK hch_wf
  have hbErr0 := hB.toParamsStepOK.batchErr_nonneg st.level
  refine ((bernProb_exists_le nodes _ hB.hp0 hB.hp1 fun x G => ∃ b ∈ bs x, ¬b.GoodOn G E_X).trans
    (sum_le_sum (g := fun _ => (n ^ 2 + 1 : ℝ) ^ rPos * P.batchErr n st.level)
      fun x hx => ?_)).trans ?_
  · have hinv := cleanAt_inv hB.hp0 hB.hp1 (by positivity) hB.hτ0 hB.hτ1 hrPos_pos
      (P.thresh_antitone hB.hL1) (fun t _ => P.thresh_one_le hB.hL1 t)
      (P.thresh_nonneg hB.hL1) hitems x
    have hcov := (bernProb_mono (s := cliqueEdges U) hB.hp0 hB.hp1
      (P := fun G => ∃ b ∈ bs x, ¬b.GoodOn G E_X)
      (Q := fun G => ∃ b ∈ (bs x).toFinset, ¬b.GoodOn G E_X)
      fun _ _ ⟨b, hb, hng⟩ => ⟨b, List.mem_toFinset.mpr hb, hng⟩).trans
      (bernProb_exists_le (bs x).toFinset (cliqueEdges U) hB.hp0 hB.hp1 fun b G => ¬b.GoodOn G E_X)
    refine hcov.trans (((sum_le_sum fun b hb => oneBatch_bad_prob_le hB hlt hEX
      (hnodes_b.card_le x hx) (hinv.batches_valid b (List.mem_toFinset.mp hb)).2.2.2.2).trans_eq
      (by rw [sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right ?_ hbErr0))
    have hinj : Set.InjOn CleanBatch.core ((bs x).toFinset : Set (CleanBatch n)) := fun _ h₁ _ h₂ =>
      (List.nodup_map_iff_inj_on hinv.batches_nodup.of_map).mp hinv.batches_nodup
        _ (List.mem_toFinset.mp h₁) _ (List.mem_toFinset.mp h₂)
    rw [← card_image_of_injOn hinj]
    exact card_le_sq_add_one_pow (U := U)
      (fun _ hC => let ⟨b, hb, h⟩ := mem_image.mp hC
        h ▸ (hinv.batches_valid b (List.mem_toFinset.mp hb)).2.2.2.2.core_card_lt.le)
      (fun _ hC => let ⟨b, hb, h⟩ := mem_image.mp hC
        h ▸ (hinv.batches_valid b (List.mem_toFinset.mp hb)).2.2.2.2.core_sub.trans sdiff_subset)
  · rw [sum_const, nsmul_eq_mul, ApproxParams.batchCount, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (card_le_sq_add_one_pow hnodes_b.card_le hnodes_b.subset) (by positivity)

end BatchBounds

end Cslib.Circuits.Boolean.RossmanClique
