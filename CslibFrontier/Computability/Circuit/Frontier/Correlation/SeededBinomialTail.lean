/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.CutMultiplicity
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BinomialTail
import CslibFrontier.Computability.Circuit.Frontier.Correlation.BoundedWitnesses
import CslibFrontier.Computability.Circuit.Frontier.Correlation.SeededCut

/-!
# Binomial witness tails after fixing visible seed bits

The cut may be chosen from the visible seed before the remaining data inputs are fixed.
On every fixed suffix, feasible crossing states still define rectangles on the remaining data
coordinates. This lets the average witness-tail estimate be applied slice by slice without
specializing or rebuilding the circuit.

## Main results

* `Network.abs_correlation_seededQuadForms_le_of_stateMoments` allows a different cut and
  degree on each seed and charges the average factorial moments of feasible states.
* `abs_correlation_seededQuadForms_le_of_witnessTail` averages the accepting-witness tail over
  visible seeds while keeping both the circuit cut and genuinely hidden inputs fixed.
* `abs_correlation_seededQuadForms_le_of_witnessTailSecondMoment` uses a second witness-tail
  moment and Jensen's inequality to remove the additive `d + 3` loss from the rank gap.
* `abs_correlation_seededQuadForms_le_of_witnessAverageTail` trades the old `d + 3` term in the
  rank-gap hypothesis for an explicit first-moment multiplier, using the binomial-basis
  factorial-moment estimate on each seed.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix
open scoped BigOperators

variable {V E : Type*} [Finite E]

private def Network.fixSuffix {n k : ℕ} (N : Network Bool (Fin (n + k)) V E)
    (z : Fin k → Bool) : Network Bool (Fin n) V E where
  toMultigraph := N.toMultigraph
  site i := N.site (Fin.castAdd k i)
  Constraint v x α := N.Constraint v (Fin.append x z) α
  constraint_congr v x x' α α' hx hα :=
    N.constraint_congr v _ _ α α' (fun i hi => by
      induction i using Fin.addCases with
      | left j => simpa only [Fin.append_left] using hx j hi
      | right j => simp only [Fin.append_right]) hα

private theorem expect_fixedSuffixSum_div_le {n k : ℕ}
    (f : (Fin (n + k) → Bool) → ℝ) {ε : ℝ}
    (h : (∑ u, f u) ≤ ε * 2 ^ (n + k)) :
    (𝔼 z : Fin k → Bool, (∑ x : Fin n → Bool, f (Fin.append x z)) / (2 : ℝ) ^ n) ≤ ε := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have hsum : (∑ z, ∑ x, f (Fin.append x z)) = ∑ u, f u :=
    (Fintype.sum_prod_type _).symm.trans
      (Equiv.sum_comp ((Equiv.prodComm _ _).trans (Fin.appendEquiv (α := Bool) n k)) f)
  rw [hsum]
  simpa only [pow_add, mul_assoc, mul_comm, mul_left_comm] using h

private theorem abs_correlation_seededQuadForms_le_of_witnessSlice {σ : Signature}
    {n k t d : ℕ} (c : Circuit σ ((n + k) + t) 1) (I : Interpretation σ Bool)
    (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    (Q : (Fin k → Bool) → Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Set (Fin (n + k) → Bool))
    (hS : ∀ x z, Fin.append x z ∈ S ↔ BitString.quadForm (Q z) x)
    (B : Set (Fin k → Bool)) {δ r B_avg : ℝ} (hr : 0 ≤ r)
    (ht : (∑ u : Fin (n + k) → Bool,
      (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ (n + k))
    (b : (Fin k → Bool) → ℝ) (hb : ∀ z, 0 ≤ b z) (hbavg : (𝔼 z, b z) ≤ B_avg)
    (hslice : ∀ z ∉ B,
      let N := Compiler.hiddenNetwork c I fun _ => Acc
      let δz := (∑ x : Fin n → Bool,
        (({y : Fin t → Bool |
          c.eval I (Fin.append (Fin.append x z) y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) / (2 : ℝ) ^ n
      (∑ x : Fin n → Bool,
        ((((N.fixSuffix z).feasibleCutStates L x).ncard - 1).choose d : ℝ)) ≤
          δz * 2 ^ Fintype.card (Fin n) →
      |correlation {x | BitString.quadForm (Q z) x} (N.fixSuffix z).accepted| ≤
        2 * δz + √(b z) * r) :
    |correlation S {u | ∃ y : Fin t → Bool, c.eval I (Fin.append u y) 0 ∈ Acc}| ≤
      2 * δ + √B_avg * r + B.ncard / (2 : ℝ) ^ k := by
  classical
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  let e u := (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)
  let δz z := (∑ x : Fin n → Bool, e (Fin.append x z)) / (2 : ℝ) ^ n
  refine abs_correlation_le_of_append_of_averageSecondMoment S _ B (fun z => 2 * δz z) b
    (fun z => mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (by positivity))) hb hr
    (by simpa only [← Finset.mul_expect] using
      mul_le_mul_of_nonneg_left (expect_fixedSuffixSum_div_le e ht) (by norm_num))
    hbavg fun z hz => ?_
  rw [show {x | Fin.append x z ∈ S} = {x | BitString.quadForm (Q z) x} from Set.ext fun x => hS x z,
    show {x | Fin.append x z ∈ {u | ∃ y : Fin t → Bool, c.eval I (Fin.append u y) 0 ∈ Acc}} =
      (N.fixSuffix z).accepted from Set.ext fun x => by
        change _ ↔ Fin.append x z ∈ N.accepted
        simp [N, Compiler.accepted_hiddenNetwork]]
  refine hslice z hz (by
    rw [Fintype.card_fin, div_mul_cancel₀ _ (by positivity)]
    exact Finset.sum_le_sum fun x _ => Nat.cast_le (α := ℝ).mpr (Nat.choose_le_choose d
      (Nat.sub_le_sub_right (ncard_feasibleCutStates_le_witnesses c I Acc L (Fin.append x z)) 1)))

/-- Average first and second accepting-witness tails over visible seeds. Compared with
`abs_correlation_seededQuadForms_le_of_witnessTail`, the extra second-moment premise removes the
additive `d + 3` loss in the rank-gap exponent. Jensen's inequality charges only the global
second moment, not the worst seed slice. -/
theorem abs_correlation_seededQuadForms_le_of_witnessTailSecondMoment {σ : Signature}
    {n k t d : ℕ} (c : Circuit σ ((n + k) + t) 1) (I : Interpretation σ Bool)
    (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    (Q : (Fin k → Bool) → Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Set (Fin (n + k) → Bool))
    (hS : ∀ x z, Fin.append x z ∈ S ↔ BitString.quadForm (Q z) x)
    (B : Set (Fin k → Bool)) (hd : 0 < d) {δ τ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ u : Fin (n + k) → Bool,
      (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ (n + k))
    (ht2 : (∑ u : Fin (n + k) → Bool,
      (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ) ^ 2) ≤
        τ ^ 2 * 2 ^ (n + k))
    (hgap : ∀ z ∉ B, (2 : ℝ) ^
        ((((Compiler.graph c).edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q z + (Q z)ᵀ).cutRank
        (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation S
      {u | ∃ y : Fin t → Bool, c.eval I (Fin.append u y) 0 ∈ Acc}| ≤
        2 * δ + √(1 + 4 * δ + 4 * τ ^ 2) * r + B.ncard / (2 : ℝ) ^ k := by
  classical
  let e u := (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)
  let δz z := (∑ x : Fin n → Bool, e (Fin.append x z)) / (2 : ℝ) ^ n
  let ηz z := (∑ x : Fin n → Bool, (e (Fin.append x z)) ^ 2) / (2 : ℝ) ^ n
  have hδz (z) : 0 ≤ δz z :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  have hηz (z) : 0 ≤ ηz z := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  refine abs_correlation_seededQuadForms_le_of_witnessSlice c I Acc L Q S hS B hr ht
    (fun z => 1 + 4 * δz z + 4 * ηz z) (fun z => by positivity) ?_ fun z hz ht' => ?_
  · have hδavg : (𝔼 z, δz z) ≤ δ := expect_fixedSuffixSum_div_le e ht
    have hηavg : (𝔼 z, ηz z) ≤ τ ^ 2 := expect_fixedSuffixSum_div_le (fun u => (e u) ^ 2) ht2
    rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const,
      ← Finset.mul_expect, ← Finset.mul_expect]
    gcongr
  · simpa only [Real.sq_sqrt (hηz z)] using
      ((Compiler.hiddenNetwork c I fun _ => Acc).fixSuffix z)
        |>.abs_correlation_le_of_binomialTailSecondMoment
        L (Q z) hd (δ := δz z) (τ := √(ηz z)) hr ht'
        (by
          rw [Fintype.card_fin, Real.sq_sqrt (hηz z), div_mul_cancel₀ _ (by positivity)]
          exact Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (by positivity)
            (Nat.cast_le (α := ℝ).mpr (Nat.choose_le_choose d (Nat.sub_le_sub_right
              (ncard_feasibleCutStates_le_witnesses c I Acc L (Fin.append x z)) 1))) 2)
        (hgap z hz)

/-- **Seeded average-tail criterion.** A single global degree-`d` accepting-witness-tail
bound controls both the approximation error and the binomial-basis factorial moments after
averaging over visible seeds. Compared with `abs_correlation_seededQuadForms_le_of_witnessTail`,
the rank-gap hypothesis drops `d + 3` in exchange for the explicit multiplier
`√(1 + 4 * (2 ^ d - 1) * (1 + δ))` on `r`. This improves the constant factor when `δ ≤ 1 / 2`,
but retains exponential dependence on `d`. -/
theorem abs_correlation_seededQuadForms_le_of_witnessAverageTail {σ : Signature}
    {n k t d : ℕ} (c : Circuit σ ((n + k) + t) 1) (I : Interpretation σ Bool)
    (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    (Q : (Fin k → Bool) → Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Set (Fin (n + k) → Bool))
    (hS : ∀ x z, Fin.append x z ∈ S ↔ BitString.quadForm (Q z) x)
    (B : Set (Fin k → Bool)) (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ u : Fin (n + k) → Bool,
      (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ (n + k))
    (hgap : ∀ z ∉ B, (2 : ℝ) ^
        ((((Compiler.graph c).edgeCut L).ncard + 1) * d) ≤
      r ^ 2 * 2 ^ (Q z + (Q z)ᵀ).cutRank
        (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation S
      {u | ∃ y : Fin t → Bool, c.eval I (Fin.append u y) 0 ∈ Acc}| ≤
        2 * δ + √(1 + 4 * ((2 : ℝ) ^ d - 1) * (1 + δ)) * r +
          B.ncard / (2 : ℝ) ^ k := by
  classical
  let e u := (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)
  let δz z := (∑ x : Fin n → Bool, e (Fin.append x z)) / (2 : ℝ) ^ n
  have hδz (z) : 0 ≤ δz z :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  have hA : (0 : ℝ) ≤ (2 : ℝ) ^ d - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Nat.one_le_two_pow (n := d))
  refine abs_correlation_seededQuadForms_le_of_witnessSlice c I Acc L Q S hS B hr ht
    (fun z => 1 + 4 * ((2 : ℝ) ^ d - 1) * (1 + δz z)) (fun z => by positivity) ?_ fun z hz ht' =>
    ((Compiler.hiddenNetwork c I fun _ => Acc).fixSuffix z)
      |>.abs_correlation_le_of_binomialAverageTail
      L (Q z) hd hr ht' (hgap z hz)
  have hδavg : (𝔼 z, δz z) ≤ δ := expect_fixedSuffixSum_div_le e ht
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
    Finset.expect_add_distrib, Fintype.expect_const]
  gcongr

/-- Average a raw accepting-witness tail over all visible seeds. The circuit cut and its data
partition are fixed before the seed; only the quadratic form and its rank may depend on the seed.
This is the rescaled `d + 3`-gap form of
`abs_correlation_seededQuadForms_le_of_witnessAverageTail`. -/
theorem abs_correlation_seededQuadForms_le_of_witnessTail {σ : Signature}
    {n k t d : ℕ} (c : Circuit σ ((n + k) + t) 1) (I : Interpretation σ Bool)
    (Acc : Set Bool) (L : Set (Compiler.Vertex c))
    (Q : (Fin k → Bool) → Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Set (Fin (n + k) → Bool))
    (hS : ∀ x z, Fin.append x z ∈ S ↔ BitString.quadForm (Q z) x)
    (B : Set (Fin k → Bool)) (hd : 0 < d) {δ r : ℝ} (hr : 0 ≤ r)
    (ht : (∑ u : Fin (n + k) → Bool,
      (({y : Fin t → Bool | c.eval I (Fin.append u y) 0 ∈ Acc}.ncard - 1).choose d : ℝ)) ≤
        δ * 2 ^ (n + k))
    (hgap : ∀ z ∉ B, (2 : ℝ) ^
        ((((Compiler.graph c).edgeCut L).ncard + 1) * d + d + 3) ≤
      r ^ 2 * 2 ^ (Q z + (Q z)ᵀ).cutRank
        (Fin.castAdd k ⁻¹' (Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) :
    |correlation S
      {u | ∃ y : Fin t → Bool, c.eval I (Fin.append u y) 0 ∈ Acc}| ≤
        2 * δ + r + B.ncard / (2 : ℝ) ^ k := by
  by_cases hδ : 1 ≤ 2 * δ
  · exact (abs_correlation_le_one _ _).trans
      (by linarith [show 0 ≤ B.ncard / (2 : ℝ) ^ k by positivity])
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (d + 3) := by positivity
  refine (abs_correlation_seededQuadForms_le_of_witnessAverageTail c I Acc L Q S hS B hd
    (r := r / √((2 : ℝ) ^ (d + 3))) (by positivity) ht fun z hz => by
      rw [div_pow, Real.sq_sqrt hpow.le, div_mul_eq_mul_div, le_div_iff₀ hpow, ← pow_add,
        ← add_assoc]
      exact hgap z hz).trans ?_
  have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.one_le_two_pow (n := d)
  have hcoef : 1 + 4 * ((2 : ℝ) ^ d - 1) * (1 + δ) ≤ (2 : ℝ) ^ (d + 3) := by
    rw [pow_add]
    nlinarith
  gcongr
  exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcoef) (by positivity)).trans_eq
    (mul_div_cancel₀ r (Real.sqrt_ne_zero'.mpr hpow))

/-- The cut and truncation degree may depend on the visible suffix, before the data are read.
Count distinct feasible states, so multiple witnesses realizing one state incur no extra cost.
Both moment budgets are averaged over all data and seeds. Only the rank test excludes bad
seeds. -/
theorem Network.abs_correlation_seededQuadForms_le_of_stateMoments {n k : ℕ}
    (N : Network Bool (Fin (n + k)) V E) (L : (Fin k → Bool) → Set V)
    (Q : (Fin k → Bool) → Matrix (Fin n) (Fin n) (ZMod 2))
    (S : Set (Fin (n + k) → Bool))
    (hS : ∀ x z, Fin.append x z ∈ S ↔ BitString.quadForm (Q z) x)
    (B : Set (Fin k → Bool)) (d : (Fin k → Bool) → ℕ) (hd : ∀ z, 0 < d z)
    {δ μ r : ℝ} (hr : 0 ≤ r)
    (ht : (𝔼 z, (∑ x : Fin n → Bool,
      (((N.feasibleCutStates (L z) (Fin.append x z)).ncard - 1).choose (d z) : ℝ)) /
        (2 : ℝ) ^ n) ≤ δ)
    (hm : (𝔼 z, (∑ x : Fin n → Bool, ∑ j ∈ Finset.range (d z),
      ((N.feasibleCutStates (L z) (Fin.append x z)).ncard.choose (j + 1) : ℝ)) /
        (2 : ℝ) ^ n) ≤ μ)
    (hgap : ∀ z ∉ B, (2 : ℝ) ^ (((N.edgeCut (L z)).ncard + 1) * d z) ≤
      r ^ 2 * 2 ^ (Q z + (Q z)ᵀ).cutRank (Fin.castAdd k ⁻¹' N.readIn (L z))) :
    |correlation S N.accepted| ≤ 2 * δ + √(1 + 4 * μ) * r + B.ncard / (2 : ℝ) ^ k := by
  let e z := (∑ x, (((N.feasibleCutStates (L z) (Fin.append x z)).ncard - 1).choose (d z) : ℝ)) /
    (2 : ℝ) ^ n
  let f z := (∑ x, ∑ j ∈ Finset.range (d z),
    ((N.feasibleCutStates (L z) (Fin.append x z)).ncard.choose (j + 1) : ℝ)) / (2 : ℝ) ^ n
  refine abs_correlation_le_of_append_of_averageSecondMoment S N.accepted B
    (fun z => 2 * e z) (fun z => 1 + 4 * f z)
    (fun z => mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (by positivity)))
    (fun z => add_nonneg zero_le_one (mul_nonneg (by norm_num)
      (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (by positivity)))) hr
    (by simpa only [← Finset.mul_expect] using mul_le_mul_of_nonneg_left ht (by norm_num))
    (by
      rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
      gcongr) fun z hz => ?_
  rw [show {x | Fin.append x z ∈ S} = {x | BitString.quadForm (Q z) x} from Set.ext fun x => hS x z]
  refine (N.fixSuffix z).abs_correlation_le_of_binomialFactorialMoments (L z) (Q z) (hd z) hr
    ?_ ?_ (hgap z hz)
  · rw [Fintype.card_fin, div_mul_cancel₀ _ (by positivity)]
    exact le_rfl
  · rw [Fintype.card_fin, div_mul_cancel₀ _ (by positivity)]
    exact le_rfl

end Cslib.Circuits.Frontier
