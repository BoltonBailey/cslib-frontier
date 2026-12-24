/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.Stochastic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Probability.UnionBound
import CslibFrontier.Probability.SubGaussian
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The UCB1 algorithm for stochastic multi-armed bandits

The **UCB1** policy of Auer, Cesa-Bianchi and Fischer ([AuerCesaBianchiFischer2002, §2.1,
Figure 1 and Theorem 1], locator not re-verified against primary PDF) is a deterministic,
horizon-free index policy for `[0, 1]`-bounded stochastic `K`-armed bandits (`StochasticBandit ι`):

* **Initialization:** while any arm has not yet been pulled (`pullCount hist i = 0`), pull the
  least unpulled arm in the arm order `[LinearOrder ι]`. After `K = Fintype.card ι` plays every arm
  has been pulled once (`one_le_pullCount_ucb1`).
* **Upper-confidence loop:** once every arm has been pulled at least once (`t = hist.length ≥ K`),
  pull an arm maximizing the upper confidence index (`ucb1Index`) `x̄_i + √(2 ln t / n_i)`,
  breaking ties deterministically toward the least arm in `[LinearOrder ι]` (`ucb1Policy`).

Because `ucb1Policy` is a `MeasurablePolicy ι`, it accesses only the observed `(arm, value)`
pairs of previous pulls, and its deterministic tie-breaking bundles Borel measurability
(`ucb1Policy_isMeasurable`).

## Proof overview

1. **Hoeffding sub-Gaussian tails on the reward stack**: under `B.sampleMeasure T`, the first `m`
   entries of arm `i`'s reward stack are independent `[0, 1]` a.e. random variables with mean
   `B.mean i`. The coordinate-subset Hoeffding tail bounds
   `Cslib.ForMathlib.ProbabilityTheory.measurePi_sum_emb_ge_add_le` and
   `Cslib.ForMathlib.ProbabilityTheory.measurePi_sum_emb_le_sub_le` yield one-sided tails
   `≤ exp (-2 m c²)`; at
   the UCB radius `c = √(2 ln t / m)` (`t ≥ 2`), each tail is at most `1 / t ^ 4`.
2. **Expected pulls of suboptimal arms** (`ucb1_expectedPulls_le_add_two`): for any arm `i` with
   `Δ_i = B.gap i > 0`, partitioning the pulls of `i` before and after `ℓ = ⌈8 ln T / Δ_i²⌉₊` leaves
   only rounds `t ∈ [K, T)` where either the optimal arm `i*` under-performs by `√(2 ln t / s)` for
   some `s ∈ [1, t]` or arm `i` over-performs by `√(2 ln t / s_i)` for some `s_i ∈ [ℓ, t]`. Because
   the two events decouple across `s` and `s_i`, the union bound at round `t ≥ K ≥ 2` costs at most
   `2 t * t⁻⁴ = 2 / t³ ≤ 1 / (t - 1) - 1 / t`, which telescopes to at most `1`. Together with
   `ℓ ≤ 8 ln T / Δ_i² + 1`, this gives the sharp finite-time pull bound
   `B.expectedPulls ucb1Policy T i ≤ 8 * log T / (B.gap i) ^ 2 + 2` (sharpening `1 + π² / 3`
   since `2 < 4 < 1 + π² / 3`).
3. **Instance-dependent logarithmic regret and `O(√(K T ln T))` minimax regret**:
   - Combining `ucb1_expectedPulls_le_add_two` with Wald's identity
     (`B.stochasticRegret_eq_pseudoRegret`) proves both the sharpened bound with constant `2`
     (`ucb1_stochasticRegret_le_sharp`) and the exact display of
     [AuerCesaBianchiFischer2002, Theorem 1] (`ucb1_stochasticRegret_le`):
     `B.stochasticRegret ucb1Policy T ≤ ∑_{Δ_i > 0} (8 ln T / Δ_i) + (1 + π² / 3) ∑_i Δ_i`.
   - Applying Cauchy–Schwarz across arms
     (`(Δ_i 𝔼[N_i])² = 𝔼[N_i] (Δ_i² 𝔼[N_i]) ≤ 𝔼[N_i] (8 ln T + 2)`) yields problem-independent
     minimax bounds `√(K T (8 ln T + 2))` for all `T ≥ 1` (`ucb1_stochasticRegret_le_sqrt_add`)
     and `2 √(3 K T ln T)` for all `T ≥ 2` (`ucb1_stochasticRegret_le_sqrt`, compare
     [BubeckCesaBianchi2012, Theorem 2.1], locator not re-verified against primary PDF).

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1Index`: upper confidence index
  `empiricalMean hist i + √(2 * log hist.length / pullCount hist i)`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1Policy`: deterministic `UCB1` policy.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1Policy_isMeasurable`: Borel measurability of
  `ucb1Policy`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.one_le_pullCount_ucb1`: after `K` rounds, every arm
  has been pulled at least once.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_expectedPulls_le_add_two`: suboptimal arm pull
  bound `𝔼[N_i(T)] ≤ 8 ln T / Δ_i² + 2`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_stochasticRegret_le`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_stochasticRegret_le_sharp`: logarithmic
  instance-dependent expected regret ([AuerCesaBianchiFischer2002, Theorem 1], locator not
  re-verified against primary PDF).
* `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_stochasticRegret_le_sqrt_add`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.ucb1_stochasticRegret_le_sqrt`: minimax
  `O(√(K T ln T))` expected regret bounds.

## References

* [P. Auer, N. Cesa-Bianchi, P. Fischer, *Finite-Time Analysis of the Multiarmed Bandit
  Problem*][AuerCesaBianchiFischer2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators

section Policy

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Upper confidence index `x̄_i + √(2 ln t / n_i)` of arm `i` after transcript `hist`
([AuerCesaBianchiFischer2002, Figure 1], locator not re-verified against primary PDF). -/
noncomputable def ucb1Index (hist : List (BanditStep ι)) (i : ι) : ℝ :=
  empiricalMean hist i + √(2 * log hist.length / pullCount hist i)

omit [Fintype ι] in
theorem ucb1Index_def (hist : List (BanditStep ι)) (i : ι) :
    ucb1Index hist i = empiricalMean hist i + √(2 * log hist.length / pullCount hist i) := by
  rw [ucb1Index]

/-- Arms not yet pulled in `hist`. -/
def unpulledArms (hist : List (BanditStep ι)) : Finset ι :=
  univ.filter fun i => pullCount hist i = 0

@[simp]
theorem mem_unpulledArms (hist : List (BanditStep ι)) (i : ι) :
    i ∈ unpulledArms hist ↔ pullCount hist i = 0 := by
  simp [unpulledArms]

/-- Deterministic arm selection of `UCB1`: pull the least unpulled arm if any exists; otherwise pull
the least arm maximizing `ucb1Index hist`. -/
private noncomputable def ucb1Choose [Nonempty ι] (hist : List (BanditStep ι)) : ι :=
  if h : (unpulledArms hist).Nonempty then
    (unpulledArms hist).min' h
  else
    let M := univ.filter fun i : ι => ∀ j : ι, ucb1Index hist j ≤ ucb1Index hist i
    have hM : M.Nonempty := by
      obtain ⟨i, _, hi⟩ := exists_max_image univ (ucb1Index hist) univ_nonempty
      exact ⟨i, mem_filter.mpr ⟨mem_univ i, fun j => hi j (mem_univ j)⟩⟩
    M.min' hM

/-- While any arm is unpulled, `ucb1Choose` selects the least unpulled arm. -/
private theorem ucb1Choose_of_nonempty [Nonempty ι] {hist : List (BanditStep ι)}
    (h : (unpulledArms hist).Nonempty) :
    ucb1Choose hist = (unpulledArms hist).min' h := by
  simp only [ucb1Choose, h, ↓reduceDIte]

/-- When all arms have been pulled, `ucb1Choose` maximizes `ucb1Index hist`. -/
private theorem ucb1Index_le_ucb1Choose_of_unpulled_empty [Nonempty ι] {hist : List (BanditStep ι)}
    (h : ¬ (unpulledArms hist).Nonempty) (j : ι) :
    ucb1Index hist j ≤ ucb1Index hist (ucb1Choose hist) := by
  simp only [ucb1Choose, h, ↓reduceDIte]
  exact (mem_filter.mp
    (min'_mem (univ.filter fun m : ι => ∀ k : ι, ucb1Index hist k ≤ ucb1Index hist m) _)).2 j

/-- When all arms have been pulled, `ucb1Choose` breaks ties toward the least maximizer. -/
private theorem ucb1Choose_le_of_unpulled_empty [Nonempty ι] {hist : List (BanditStep ι)}
    (h : ¬ (unpulledArms hist).Nonempty) {i : ι}
    (hi : ∀ j : ι, ucb1Index hist j ≤ ucb1Index hist i) :
    ucb1Choose hist ≤ i := by
  simp only [ucb1Choose, h, ↓reduceDIte]
  exact min'_le _ i (mem_filter.mpr ⟨mem_univ i, hi⟩)

omit [Fintype ι] in
/-- For any measurable family of real-valued scores indexed by a finite linear order `ι`, the fiber
where `i` is the least maximizer is measurable. -/
private theorem measurableSet_least_argmax {α : Type*} [MeasurableSpace α] [Finite ι]
    (score : α → ι → ℝ) (hscore : ∀ j : ι, Measurable fun x => score x j)
    (choose : α → ι) (hmax : ∀ x j, score x j ≤ score x (choose x))
    (hle : ∀ x k, (∀ j, score x j ≤ score x k) → choose x ≤ k) (i : ι) :
    MeasurableSet {x : α | choose x = i} := by
  rw [show {x : α | choose x = i} = (⋂ j : ι, {x | score x j ≤ score x i}) ∩
      ⋂ k ∈ {k : ι | k < i}, (⋂ j : ι, {x | score x j ≤ score x k})ᶜ by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, not_forall]
    exact ⟨fun h => ⟨fun j => h ▸ hmax x j, fun k hki => by_contra fun hall =>
        not_le_of_gt hki (h ▸ hle x k (by simpa using hall))⟩,
      fun ⟨hi_max, hlt_not⟩ => le_antisymm (hle x i hi_max) (by_contra fun hlt =>
        let ⟨j, hj⟩ := hlt_not (choose x) (not_le.mp hlt)
        hj (hmax x j))⟩]
  exact (MeasurableSet.iInter fun j => measurableSet_le (hscore j) (hscore i)).inter <|
    (Set.toFinite {k : ι | k < i}).measurableSet_biInter fun k _ =>
      (MeasurableSet.iInter fun j => measurableSet_le (hscore j) (hscore k)).compl

/-- `ucb1Choose` is Borel-measurable on finite-length transcripts. -/
private theorem ucb1Choose_isMeasurable [Nonempty ι] :
    ({choose := ucb1Choose} : DeterministicPolicy ι).IsMeasurable := by
  rw [DeterministicPolicy.isMeasurable_def]
  intro t arms i
  let H (vals : Fin t → ℝ) : List (BanditStep ι) := List.ofFn fun r => ⟨arms r, vals r⟩
  have hunpulled_const (vals : Fin t → ℝ) : unpulledArms (H vals) = unpulledArms (H 0) :=
    Finset.ext fun j => by simp [unpulledArms, H, pullCount_ofFn]
  by_cases hun : (unpulledArms (H 0)).Nonempty
  · change MeasurableSet {vals | ucb1Choose (H vals) = i}
    simp_rw [fun vals => (ucb1Choose_of_nonempty (hunpulled_const vals ▸ hun)).trans
      (show (unpulledArms (H vals)).min' _ = (unpulledArms (H 0)).min' hun by
        simp_rw [hunpulled_const vals])]
    exact MeasurableSet.const _
  · refine measurableSet_least_argmax (fun vals j => ucb1Index (H vals) j) (fun j => ?_)
      (fun vals => ucb1Choose (H vals))
      (fun vals j => ucb1Index_le_ucb1Choose_of_unpulled_empty (by rwa [hunpulled_const]) j)
      (fun vals _ hk => ucb1Choose_le_of_unpulled_empty (by rwa [hunpulled_const]) hk) i
    simp_rw [ucb1Index_def, empiricalMean_def, H, pullCount_ofFn, feedbackSum_ofFn,
      List.length_ofFn]
    exact ((Finset.measurable_sum univ fun r _ => by
      by_cases hr : arms r = j <;> simp only [hr, ↓reduceIte]
      exacts [measurable_pi_apply r, measurable_const]).div_const _).add measurable_const

/-- The Borel-measurable deterministic `UCB1` bandit policy
([AuerCesaBianchiFischer2002, §2.1, Figure 1]). -/
noncomputable def ucb1Policy [Nonempty ι] : MeasurablePolicy ι where
  choose := ucb1Choose
  isMeasurable := ucb1Choose_isMeasurable

/-- While any arm is unpulled, `UCB1` selects the least unpulled arm. -/
theorem ucb1Policy_choose_of_nonempty [Nonempty ι] {hist : List (BanditStep ι)}
    (h : (unpulledArms hist).Nonempty) :
    ucb1Policy.choose hist = (unpulledArms hist).min' h :=
  ucb1Choose_of_nonempty h

/-- When all arms have been pulled (`unpulledArms hist = ∅`), the arm chosen by `UCB1` maximizes
`ucb1Index hist` across all arms. -/
theorem ucb1Index_le_choose_of_unpulled_empty [Nonempty ι] {hist : List (BanditStep ι)}
    (h : ¬ (unpulledArms hist).Nonempty) (j : ι) :
    ucb1Index hist j ≤ ucb1Index hist (ucb1Policy.choose hist) :=
  ucb1Index_le_ucb1Choose_of_unpulled_empty h j

/-- Deterministic tie-breaking of `UCB1`: when all arms have been pulled,
`ucb1Policy.choose hist ≤ i` for every arm `i` maximizing `ucb1Index hist`. -/
theorem ucb1Policy_choose_le_of_unpulled_empty [Nonempty ι] {hist : List (BanditStep ι)}
    (h : ¬ (unpulledArms hist).Nonempty) {i : ι}
    (hi : ∀ j : ι, ucb1Index hist j ≤ ucb1Index hist i) :
    ucb1Policy.choose hist ≤ i :=
  ucb1Choose_le_of_unpulled_empty h hi

/-- `ucb1Policy` is Borel-measurable: for fixed past arms `arms : Fin t → ι`, pull counts and
`unpulledArms` do not depend on the observed reward values `vals : Fin t → ℝ`, and the index
maximizer fiber is a finite Boolean combination of linear half-spaces. -/
theorem ucb1Policy_isMeasurable [Nonempty ι] :
    (ucb1Policy (ι := ι)).toDeterministicPolicy.IsMeasurable :=
  ucb1Policy.isMeasurable

/-- Initialization invariant: at round `r`, either every arm has been pulled at least once or at
least `r` distinct arms have been pulled. -/
private theorem card_pulled_ge_min [Nonempty ι] {T : ℕ} (X : ι × Fin T → ℝ) (r : ℕ) :
    min r (Fintype.card ι) ≤
      (univ.filter fun i : ι =>
        0 < pullCount (runStochastic ucb1Policy.toDeterministicPolicy X r) i).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    set hist := runStochastic ucb1Policy.toDeterministicPolicy X r
    set S := univ.filter fun i : ι => 0 < pullCount hist i
    set S' := univ.filter fun i : ι =>
      0 < pullCount (runStochastic ucb1Policy.toDeterministicPolicy X (r + 1)) i
    have hsub : S ⊆ S' := fun j hj => mem_filter.mpr ⟨mem_univ j,
      (mem_filter.mp hj).2.trans_le
        (pullCount_runStochastic_mono ucb1Policy.toDeterministicPolicy X (Nat.le_succ r) j)⟩
    by_cases hun : (unpulledArms hist).Nonempty
    · set a := (unpulledArms hist).min' hun
      have ha0 : pullCount hist a = 0 := (mem_filter.mp (min'_mem (unpulledArms hist) hun)).2
      have hcard : (insert a S).card ≤ S'.card := card_le_card (insert_subset (mem_filter.mpr
        ⟨mem_univ a, by
          rw [runStochastic_succ, pullCount_append, pullCount_singleton,
            ucb1Policy_choose_of_nonempty hun, ite_eq_left rfl]
          omega⟩) hsub)
      rw [card_insert_of_notMem (by simp [S, ha0])] at hcard
      have := card_le_univ S'
      omega
    · have hcard := card_le_card hsub
      have hS : S = univ := eq_univ_of_forall fun j => mem_filter.mpr ⟨mem_univ j,
        Nat.pos_of_ne_zero fun h0 => hun ⟨j, mem_filter.mpr ⟨mem_univ j, h0⟩⟩⟩
      rw [hS, card_univ] at hcard
      omega

/-- After `K = Fintype.card ι` rounds, `UCB1` has pulled every arm at least once. -/
theorem one_le_pullCount_ucb1 [Nonempty ι] {T t : ℕ} (X : ι × Fin T → ℝ)
    (ht : Fintype.card ι ≤ t) (i : ι) :
    1 ≤ pullCount (runStochastic ucb1Policy.toDeterministicPolicy X t) i := by
  have hmem : i ∈ univ.filter (fun j : ι =>
      0 < pullCount (runStochastic ucb1Policy.toDeterministicPolicy X t) j) :=
    (eq_of_subset_of_card_le (subset_univ _)
      (min_eq_right ht ▸ card_pulled_ge_min X t)).symm ▸ mem_univ i
  exact Nat.succ_le_of_lt (mem_filter.mp hmem).2

/-- In any round `r < Fintype.card ι` (and overall whenever an arm has `pullCount = 0`), `UCB1`
only pulls unpulled arms; hence if `pullCount hist i ≥ 1` and `UCB1` pulls `i` at round `t`, we must
have `Fintype.card ι ≤ t`. -/
private theorem card_le_of_choose_of_pos [Nonempty ι] {T t : ℕ} (X : ι × Fin T → ℝ) {i : ι}
    (hpos : 1 ≤ pullCount (runStochastic ucb1Policy.toDeterministicPolicy X t) i)
    (hchoose : ucb1Policy.choose (runStochastic ucb1Policy.toDeterministicPolicy X t) = i) :
    Fintype.card ι ≤ t := by
  by_contra hlt
  set hist := runStochastic ucb1Policy.toDeterministicPolicy X t
  have hun : (unpulledArms hist).Nonempty := by_contra fun hemp => by
    have hsum : Fintype.card ι ≤ t :=
      ((by simp : Fintype.card ι = ∑ _j : ι, 1).trans_le <| sum_le_sum fun j _ =>
        Nat.pos_of_ne_zero fun hj0 => hemp ⟨j, mem_filter.mpr ⟨mem_univ j, hj0⟩⟩).trans_eq
        ((sum_pullCount_eq_length hist).trans
          (length_runStochastic ucb1Policy.toDeterministicPolicy X t))
    omega
  have hmem : i ∈ unpulledArms hist := by
    rw [← hchoose, ucb1Policy_choose_of_nonempty hun]
    exact min'_mem _ hun
  have h0 : pullCount hist i = 0 := (mem_filter.mp hmem).2
  omega

end Policy

/-! ### Hoeffding concentration on the reward stack and suboptimal pull bound -/

section Regret

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Prefix empirical average `(∑_{r < m} X (i, r)) / m` on arm `i`'s reward stack (`m ≤ T`). -/
private noncomputable def stackMean {T : ℕ} (X : ι × Fin T → ℝ) (i : ι) (m : ℕ) (hmT : m ≤ T) :
    ℝ :=
  (∑ r : Fin m, X (i, ⟨r.val, r.isLt.trans_le hmT⟩)) / m

omit [Fintype ι] in
/-- When `t ≤ T`, `empiricalMean (runStochastic pol X t) i` equals `stackMean` at `pullCount`. -/
private theorem empiricalMean_runStochastic_eq_stackMean (pol : DeterministicPolicy ι)
    {T t : ℕ} (ht : t ≤ T) (X : ι × Fin T → ℝ) (i : ι) :
    empiricalMean (runStochastic pol X t) i =
      stackMean X i (pullCount (runStochastic pol X t) i)
        ((pullCount_le_length _ i).trans (ht.trans_eq' (length_runStochastic pol X t).symm)) := by
  rw [stackMean, empiricalMean_def, feedbackSum_runStochastic_eq pol X ht i]
  congr 1
  exact Fin.sum_ite_lt_eq_sum_fin
    ((pullCount_le_length _ i).trans (ht.trans_eq' (length_runStochastic pol X t).symm))
    (fun s => X (i, s))

omit [LinearOrder ι] in
/-- Upper and lower Hoeffding tail bounds at the UCB radius `√(2 ln t / m)` (`t ≥ 2`, `1 ≤ m ≤ T`):
both probabilities are at most `1 / t ^ 4`. -/
private theorem measureReal_stackMean_deviation_le (B : StochasticBandit ι) {T t m : ℕ}
    (ht2 : 2 ≤ t) (hm : 0 < m) (hmT : m ≤ T) (i : ι) :
    (B.sampleMeasure T).real
        {X | B.mean i + √(2 * log t / m) ≤ stackMean X i m hmT} ≤ 1 / (t : ℝ) ^ 4 ∧
      (B.sampleMeasure T).real
        {X | stackMean X i m hmT ≤ B.mean i - √(2 * log t / m)} ≤ 1 / (t : ℝ) ^ 4 := by
  rw [B.sampleMeasure_def]
  let emb : Fin m ↪ ι × Fin T :=
    ⟨fun r => (i, ⟨r.val, r.isLt.trans_le hmT⟩),
      fun _ _ h => Fin.ext (Fin.mk.inj (Prod.mk.inj h).2)⟩
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog : 0 < log t := log_pos (by exact_mod_cast ht2)
  have hε : 0 ≤ (m : ℝ) * √(2 * log t / m) := by positivity
  have hexp : exp (-(2 * ((m : ℝ) * √(2 * log t / m)) ^ 2) /
      ∑ _r : Fin m, ((1 : ℝ) - 0) ^ 2) = 1 / (t : ℝ) ^ 4 := by
    rw [show -(2 * ((m : ℝ) * √(2 * log t / m)) ^ 2) / ∑ _r : Fin m, ((1 : ℝ) - 0) ^ 2 =
        -((4 : ℕ) * log t) by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero, one_pow,
        mul_one, Nat.cast_ofNat]
      rw [mul_pow, sq_sqrt (by positivity)]
      field_simp
      ring, exp_neg, exp_natCast_mul, exp_log (by positivity), one_div]
  refine ⟨(measureReal_mono fun X hX => ?_).trans
      ((Cslib.ForMathlib.ProbabilityTheory.measurePi_sum_emb_ge_add_le emb
        (fun _ => aemeasurable_id) (fun _ => B.mem_unitInterval i) hε).trans_eq hexp),
    (measureReal_mono fun X hX => ?_).trans
      ((Cslib.ForMathlib.ProbabilityTheory.measurePi_sum_emb_le_sub_le emb
        (fun _ => aemeasurable_id) (fun _ => B.mem_unitInterval i) hε).trans_eq hexp)⟩ <;>
  · simp only [Set.mem_ofPred_eq, stackMean, le_div_iff₀ hmR, div_le_iff₀ hmR, id_eq,
      show ∀ r : Fin m, emb r = (i, ⟨r.val, r.isLt.trans_le hmT⟩) from fun _ => rfl,
      ← B.mean_def, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hX ⊢
    linarith

/-- Pathwise pull-count decomposition: for any positive threshold `ℓ ≥ 1`, arm `i` is pulled at most
`ℓ` times plus the number of post-initialization rounds `t ∈ [K, T)` at which `UCB1` selects `i`
while `ℓ ≤ pullCount hist_t i`. -/
private theorem pullCount_ucb1_le_add_sum [Nonempty ι] {T ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (X : ι × Fin T → ℝ) (i : ι) :
    pullCount (runStochastic ucb1Policy.toDeterministicPolicy X T) i ≤
      ℓ + ∑ t ∈ Ico (Fintype.card ι) T,
        if ucb1Policy.choose (runStochastic ucb1Policy.toDeterministicPolicy X t) = i ∧
            ℓ ≤ pullCount (runStochastic ucb1Policy.toDeterministicPolicy X t) i
          then 1 else 0 := by
  rw [pullCount_runStochastic_eq_card_filter, ← card_filter]
  set S := (range T).filter fun t =>
    ucb1Policy.choose (runStochastic ucb1Policy.toDeterministicPolicy X t) = i
  rw [← card_filter_add_card_filter_not (s := S)
    (p := fun t => pullCount (runStochastic ucb1Policy.toDeterministicPolicy X t) i < ℓ)]
  refine Nat.add_le_add ((card_le_card_of_injOn
      (fun t => pullCount (runStochastic ucb1Policy.toDeterministicPolicy X t) i)
      (fun _ ht => mem_range.mpr (mem_filter.mp ht).2) fun t₁ ht₁ t₂ ht₂ heq =>
        le_antisymm (not_lt.mp fun h => (pullCount_runStochastic_lt_of_choose _ X
            (mem_filter.mp (mem_filter.mp ht₂).1).2 h).ne heq.symm)
          (not_lt.mp fun h => (pullCount_runStochastic_lt_of_choose _ X
            (mem_filter.mp (mem_filter.mp ht₁).1).2 h).ne heq)).trans_eq (card_range ℓ))
    (card_le_card fun t ht =>
      let ⟨htS, hge⟩ := mem_filter.mp ht
      let ⟨htT, hch⟩ := mem_filter.mp htS
      mem_filter.mpr ⟨mem_Ico.mpr ⟨card_le_of_choose_of_pos X (hℓ.trans (not_lt.mp hge)) hch,
        mem_range.mp htT⟩, hch, not_lt.mp hge⟩)

/-- Elementary telescoping bound `∑_{t ∈ Ico K T} 2 / t³ ≤ 1` for `2 ≤ K`. -/
private theorem sum_Ico_two_div_cube_le_one {K T : ℕ} (hK : 2 ≤ K) :
    ∑ t ∈ Ico K T, (2 / (t : ℝ) ^ 3) ≤ 1 := by
  calc ∑ t ∈ Ico K T, (2 / (t : ℝ) ^ 3)
      ≤ ∑ t ∈ Ico K T, (1 / (t : ℝ) ^ 2) := sum_le_sum fun t ht => by
        have ht2 : 2 ≤ t := hK.trans (mem_Ico.mp ht).1
        rw [div_le_div_iff₀ (pow_pos (by cast_linarith) 3) (pow_pos (by cast_linarith) 2)]
        cast_nlinarith
    _ ≤ 1 / ((K : ℝ) - 1) := Finset.sum_Ico_inv_sq_le hK
    _ ≤ 1 := (div_le_one (by cast_linarith)).mpr (by cast_linarith)

/-- **UCB1 bad-round trichotomy**: if `UCB1` picks a suboptimal arm `i` at a post-initialization
round `t ∈ [K, T)` after at least `8 ln T / Δ_i²` pulls of `i`, then either the optimal arm `iStar`
under-concentrates at some pull count `s ∈ [1, t]` or arm `i` over-concentrates at some
`s ∈ [1, t]`. -/
private theorem ucb1_badRound_trichotomy [Nonempty ι] (B : StochasticBandit ι) {T t ℓ : ℕ}
    (hKt : Fintype.card ι ≤ t) (htT : t < T) {i iStar : ι}
    (hiStar : B.mean iStar = B.bestMean) (hgap : 0 < B.gap i)
    (hx_le_ℓ : 8 * log T / B.gap i ^ 2 ≤ ℓ) {X : ι × Fin T → ℝ}
    (hch : ucb1Policy.choose (runStochastic ucb1Policy.toDeterministicPolicy X t) = i)
    (hℓ_le_ni : ℓ ≤ pullCount (runStochastic ucb1Policy.toDeterministicPolicy X t) i) :
    ∃ s : Fin t,
      stackMean X iStar (s.val + 1) (Nat.succ_le_of_lt (s.isLt.trans htT)) ≤
          B.mean iStar - √(2 * log t / (s.val + 1 : ℕ)) ∨
        B.mean i + √(2 * log t / (s.val + 1 : ℕ)) ≤
          stackMean X i (s.val + 1) (Nat.succ_le_of_lt (s.isLt.trans htT)) := by
  let hist := runStochastic ucb1Policy.toDeterministicPolicy X t
  have hidx_le : ucb1Index hist iStar ≤ ucb1Index hist i :=
    hch ▸ ucb1Index_le_choose_of_unpulled_empty (fun ⟨j, hj⟩ =>
      (Nat.ne_of_gt (one_le_pullCount_ucb1 X hKt j)) (mem_filter.mp hj).2) iStar
  set s_star := pullCount hist iStar
  set s_i := pullCount hist i
  have hs_star_1 : 1 ≤ s_star := one_le_pullCount_ucb1 X hKt iStar
  have hs_i_1 : 1 ≤ s_i := one_le_pullCount_ucb1 X hKt i
  have hs_star_t : s_star ≤ t := (pullCount_le_length hist iStar).trans_eq (length_runStochastic ..)
  have hs_i_t : s_i ≤ t := (pullCount_le_length hist i).trans_eq (length_runStochastic ..)
  rw [ucb1Index_def, ucb1Index_def, length_runStochastic ucb1Policy.toDeterministicPolicy X t,
    empiricalMean_runStochastic_eq_stackMean ucb1Policy.toDeterministicPolicy htT.le X iStar,
    empiricalMean_runStochastic_eq_stackMean ucb1Policy.toDeterministicPolicy htT.le X i] at hidx_le
  have hbonus_le : 2 * √(2 * log t / s_i) ≤ B.gap i := by
    have hfrac : 2 * log t / s_i ≤ (B.gap i / 2) ^ 2 :=
      (div_le_iff₀ (show (0 : ℝ) < s_i by cast_linarith)).mpr <| by
        linarith [log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast htT.le : (t : ℝ) ≤ T),
          mul_le_mul_of_nonneg_left (hx_le_ℓ.trans (Nat.cast_le.mpr hℓ_le_ni : (ℓ : ℝ) ≤ s_i))
            (sq_nonneg (B.gap i / 2)),
          show (B.gap i / 2) ^ 2 * (8 * log T / B.gap i ^ 2) = 2 * log T by
            field_simp [hgap.ne']
            ring]
    linarith [(sqrt_le_sqrt hfrac).trans_eq (sqrt_sq (by positivity))]
  by_contra! hneither
  have h1 := (hneither ⟨s_star - 1, by omega⟩).1
  have h2 := (hneither ⟨s_i - 1, by omega⟩).2
  simp only [show s_star - 1 + 1 = s_star by omega, show s_i - 1 + 1 = s_i by omega] at h1 h2
  linarith [show B.mean iStar - B.mean i = B.gap i by rw [B.gap_def, hiStar]]

/-- Union-bound probability estimate at a post-initialization round `t ∈ [K, T)` for `UCB1`:
the bad-round event has probability at most `2 / t ^ 3`. -/
private theorem measureReal_badRound_le [Nonempty ι] (B : StochasticBandit ι) {T t ℓ : ℕ}
    (hK2 : 2 ≤ Fintype.card ι) (hKt : Fintype.card ι ≤ t) (htT : t < T) {i iStar : ι}
    (hiStar : B.mean iStar = B.bestMean) (hgap : 0 < B.gap i)
    (hx_le_ℓ : 8 * log T / B.gap i ^ 2 ≤ ℓ) :
    (B.sampleMeasure T).real
        {X : ι × Fin T → ℝ |
          ucb1Policy.choose (runStochastic ucb1Policy.toDeterministicPolicy X t) = i ∧
            ℓ ≤ pullCount (runStochastic ucb1Policy.toDeterministicPolicy X t) i} ≤
      2 / (t : ℝ) ^ 3 := by
  let E (p : Bool × Fin t) : Set (ι × Fin T → ℝ) :=
    if p.1 then
      {X | stackMean X iStar (p.2.val + 1) (Nat.succ_le_of_lt (p.2.isLt.trans htT)) ≤
        B.mean iStar - √(2 * log t / (p.2.val + 1 : ℕ))}
    else
      {X | B.mean i + √(2 * log t / (p.2.val + 1 : ℕ)) ≤
        stackMean X i (p.2.val + 1) (Nat.succ_le_of_lt (p.2.isLt.trans htT))}
  refine (measureReal_le_card_mul (B.sampleMeasure T) (univ : Finset (Bool × Fin t)) E
    (c := 1 / (t : ℝ) ^ 4) ?_ ?_).trans_eq ?_
  · rintro X ⟨hch, hℓ_le_ni⟩
    exact (ucb1_badRound_trichotomy B hKt htT hiStar hgap hx_le_ℓ hch hℓ_le_ni).elim fun s hs =>
      hs.elim (fun h1 => ⟨(true, s), mem_univ _, h1⟩) (fun h2 => ⟨(false, s), mem_univ _, h2⟩)
  · rintro ⟨_ | _, s⟩ _
    · exact (measureReal_stackMean_deviation_le B (hK2.trans hKt) (Nat.succ_pos _) _ i).1
    · exact (measureReal_stackMean_deviation_le B (hK2.trans hKt) (Nat.succ_pos _) _ iStar).2
  · simp only [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat]
    field_simp [Nat.cast_ne_zero.mpr (by omega : t ≠ 0)]

/-- **Expected pulls of a suboptimal arm under `UCB1`** (sharpened step of
[AuerCesaBianchiFischer2002, Theorem 1], locator not re-verified against primary PDF): for every
`T ≥ 1` and every suboptimal arm `i` (`B.gap i > 0`),
`B.expectedPulls ucb1Policy T i ≤ 8 * log T / (B.gap i) ^ 2 + 2`. -/
theorem ucb1_expectedPulls_le_add_two [Nonempty ι] (B : StochasticBandit ι) {T : ℕ} (hT : 1 ≤ T)
    {i : ι} (hgap : 0 < B.gap i) :
    B.expectedPulls ucb1Policy T i ≤ 8 * log T / B.gap i ^ 2 + 2 := by
  obtain ⟨iStar, hiStar_mean, _⟩ := B.exists_optimal_arm
  have hK2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card_iff.mpr
    ⟨i, iStar, fun h => hgap.ne' (by rw [h, B.gap_def, hiStar_mean, sub_self])⟩
  rcases eq_or_lt_of_le hT with rfl | hT2
  · simp only [Nat.cast_one, log_one, mul_zero, zero_div, zero_add]
    linarith [show (∑ j, B.expectedPulls ucb1Policy 1 j) = 1 by
        simpa using B.sum_expectedPulls_eq ucb1Policy 1,
      single_le_sum (fun j _ => B.expectedPulls_nonneg ucb1Policy 1 j) (mem_univ i)]
  have hlogT_pos : 0 < log T := log_pos (by exact_mod_cast hT2)
  set x := 8 * log T / B.gap i ^ 2
  set ℓ := ⌈x⌉₊
  let badRound (t : ℕ) : Set (ι × Fin T → ℝ) :=
    {X | ucb1Policy.choose (runStochastic ucb1Policy.toDeterministicPolicy X t) = i ∧
      ℓ ≤ pullCount (runStochastic ucb1Policy.toDeterministicPolicy X t) i}
  have hbad_meas (t : ℕ) : MeasurableSet (badRound t) :=
    (measurableSet_choose_runStochastic _ ucb1Policy_isMeasurable t i).inter
      ((measurable_pullCount _ ucb1Policy_isMeasurable t i) measurableSet_Ici)
  have hint_bad : ∀ t ∈ Ico (Fintype.card ι) T,
      Integrable ((badRound t).indicator fun _ => (1 : ℝ)) (B.sampleMeasure T) := fun t _ =>
    Integrable.of_mem_Icc 0 1 (measurable_const.indicator (hbad_meas t)).aemeasurable
      (ae_of_all _ fun X => by by_cases h : X ∈ badRound t <;> simp [h])
  have hint_le := integral_mono (B.integrable_pullCount ucb1Policy T i)
    ((integrable_const (ℓ : ℝ)).add (integrable_finsetSum _ hint_bad)) fun X => by
      simpa [Set.indicator_apply, badRound] using
        (Nat.cast_le.mpr (pullCount_ucb1_le_add_sum (Nat.ceil_pos.mpr (by positivity)) X i) :
          (pullCount (runStochastic ucb1Policy.toDeterministicPolicy X T) i : ℝ) ≤ _)
  simp only [Pi.add_apply] at hint_le
  rw [← B.expectedPulls_def, integral_add (integrable_const _) (integrable_finsetSum _ hint_bad),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_finsetSum _ hint_bad,
    sum_congr rfl fun t _ => by
      rw [integral_indicator_const _ (hbad_meas t), smul_eq_mul, mul_one]] at hint_le
  linarith [Nat.ceil_lt_add_one (show 0 ≤ x by positivity),
    (sum_le_sum fun t ht => measureReal_badRound_le B hK2 (mem_Ico.mp ht).1 (mem_Ico.mp ht).2
      hiStar_mean hgap (Nat.le_ceil x)).trans (sum_Ico_two_div_cube_le_one hK2)]

/-- **Sharpened logarithmic expected regret of `UCB1`** (sharpening the `1 + π² / 3` constant of
[AuerCesaBianchiFischer2002, Theorem 1] to `2`, locator not re-verified against primary PDF): for
every `T ≥ 1`,
`B.stochasticRegret ucb1Policy T ≤ ∑_{Δ_i > 0} (8 ln T / Δ_i) + 2 ∑_i Δ_i`. -/
theorem ucb1_stochasticRegret_le_sharp [Nonempty ι] (B : StochasticBandit ι) {T : ℕ}
    (hT : 1 ≤ T) :
    B.stochasticRegret ucb1Policy T ≤
      (∑ i ∈ univ.filter (fun i => 0 < B.gap i), 8 * log T / B.gap i) +
        2 * ∑ i : ι, B.gap i := by
  rw [B.stochasticRegret_eq_pseudoRegret ucb1Policy T, B.pseudoRegret_def,
    sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hpos : 0 < B.gap i
  · simp only [hpos, ↓reduceIte]
    refine (mul_le_mul_of_nonneg_left (ucb1_expectedPulls_le_add_two B hT hpos) hpos.le).trans_eq ?_
    have := hpos.ne'
    field_simp
  · simp [le_antisymm (le_of_not_gt hpos) (B.gap_nonneg i)]

/-- **Instance-dependent logarithmic regret of `UCB1`** ([AuerCesaBianchiFischer2002, Theorem 1],
locator not re-verified against primary PDF): for any `[0, 1]`-bounded stochastic `K`-armed bandit
`B` and horizon `T ≥ 1`,
`B.stochasticRegret ucb1Policy T ≤ ∑_{Δ_i > 0} (8 ln T / Δ_i) + (1 + π² / 3) ∑_i Δ_i`. -/
theorem ucb1_stochasticRegret_le [Nonempty ι] (B : StochasticBandit ι) {T : ℕ} (hT : 1 ≤ T) :
    B.stochasticRegret ucb1Policy T ≤
      (∑ i ∈ univ.filter (fun i => 0 < B.gap i), 8 * log T / B.gap i) +
        (1 + π ^ 2 / 3) * ∑ i : ι, B.gap i :=
  (ucb1_stochasticRegret_le_sharp B hT).trans <| add_le_add le_rfl <|
    mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three])
      (sum_nonneg fun i _ => B.gap_nonneg i)

/-- **Problem-independent (minimax) regret of `UCB1` for `T ≥ 1`**: for every `[0, 1]`-bounded
stochastic `K`-armed bandit `B` and `T ≥ 1`,
`B.stochasticRegret ucb1Policy T ≤ √(K T (8 ln T + 2))`. -/
theorem ucb1_stochasticRegret_le_sqrt_add [Nonempty ι] (B : StochasticBandit ι) {T : ℕ}
    (hT : 1 ≤ T) :
    B.stochasticRegret ucb1Policy T ≤
      √((Fintype.card ι : ℝ) * T * (8 * log T + 2)) := by
  rw [B.stochasticRegret_eq_pseudoRegret ucb1Policy T, B.pseudoRegret_def]
  have hlog_nonneg : 0 ≤ log T := log_nonneg (by exact_mod_cast hT)
  have hsq_arm (i : ι) : (B.gap i * B.expectedPulls ucb1Policy T i) ^ 2 ≤
      B.expectedPulls ucb1Policy T i * (8 * log T + 2) := by
    have hN0 := B.expectedPulls_nonneg ucb1Policy T i
    by_cases hpos : 0 < B.gap i
    · have hmul := mul_le_mul_of_nonneg_left (ucb1_expectedPulls_le_add_two B hT hpos)
        (sq_nonneg (B.gap i))
      rw [mul_add, mul_div_cancel₀ _ (pow_pos hpos 2).ne'] at hmul
      nlinarith [B.gap_le_one i, show B.gap i ^ 2 ≤ 1 by nlinarith [B.gap_le_one i]]
    · rw [le_antisymm (le_of_not_gt hpos) (B.gap_nonneg i), zero_mul, sq, zero_mul]
      positivity
  refine le_sqrt_of_sq_le <| (sq_sum_le_card_mul_sum_sq (s := univ)).trans <|
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsq_arm i) (Nat.cast_nonneg _)).trans_eq ?_
  rw [card_univ, ← sum_mul, B.sum_expectedPulls_eq ucb1Policy T, mul_assoc]

/-- **Minimax `O(√(K T ln T))` expected regret of `UCB1`** (compare [BubeckCesaBianchi2012,
Theorem 2.1], locator not re-verified against primary PDF): for every `[0, 1]`-bounded stochastic
`K`-armed bandit `B` and every horizon `T ≥ 2`,
`B.stochasticRegret ucb1Policy T ≤ 2 √(3 K T ln T)`. -/
theorem ucb1_stochasticRegret_le_sqrt [Nonempty ι] (B : StochasticBandit ι) {T : ℕ}
    (hT : 2 ≤ T) :
    B.stochasticRegret ucb1Policy T ≤
      2 * √(3 * (Fintype.card ι : ℝ) * T * log T) := by
  refine (ucb1_stochasticRegret_le_sqrt_add B (by omega)).trans ?_
  have hlog2 : (1 : ℝ) / 2 ≤ log T :=
    (by linarith [log_two_gt_d9] : (1 : ℝ) / 2 ≤ log 2).trans
      (log_le_log zero_lt_two (by exact_mod_cast hT))
  conv_rhs => rw [← sqrt_sq zero_le_two, ← sqrt_mul (sq_nonneg 2)]
  exact sqrt_le_sqrt (by nlinarith [show (0 : ℝ) ≤ (Fintype.card ι : ℝ) * T by positivity])

end Regret

end Cslib.MachineLearning.OnlineLearning.Bandits
