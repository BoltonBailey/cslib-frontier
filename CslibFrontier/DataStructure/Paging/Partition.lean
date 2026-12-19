/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Paging.Partition.Tracker
public import CslibFrontier.DataStructure.Paging.Partition.Bounds
public import CslibFrontier.DataStructure.Paging.Partition.Law
public import CslibFrontier.DataStructure.Paging.RandomizedLowerBound
import CslibFrontier.Foundations.NumberTheory.Harmonic

/-!
# The McGeoch–Sleator Partition algorithm for randomized paging (`H_k`-competitiveness)

Umbrella module re-exporting the Partition submodules and proving `(H_k, 0)`-competitiveness and
tightness of the McGeoch–Sleator Partition algorithm [McGeochSleator1991] for demand paging
(`Paging.problem α k`, `0 < k`) against an oblivious adversary over any page universe `α` and any
admissible initial cache `s₀` (`s₀.card ≤ k`):

* `Partition.Tracker`: deterministic labeled partition (`PartBlock`, `PartTracker`,
  `ValidBlocks`, `ValidPartTracker`), transitions (`dropZeroQuota`, `decQuotas`, `promoteBlocks`,
  `stepPartTracker`, `runPartTracker`), outside-request counter (`isOutsideReq`, `outsideCount`),
  and rational expected-cost recursion (`tailHitProb`, `blocksMissProb`, `stepPartCost`,
  `partExpectedCost`).
* `Partition.Bounds`: harmonic potential upper bound
  (`partExpectedCost_le_harmonic_mul_outsideCount`, `E[PARTITION] ≤ H_k · #outside`) and offline
  suffix-deficit lower bound (`outsideCount_le_scheduleCost`, `#outside ≤ OPT`), combined in
  `partExpectedCost_le_harmonic_mul_scheduleCost`.
* `Partition.Law`: controller memory (`PartLevel`, `PartMem`, `PartMem.cache`, `ValidPartMem`),
  behavioural Partition strategy (`partitionStep`, `partitionStrategy`), exact hierarchical mark
  law (`partLaw`, `partLaw_bind_partitionStep`), and rational expected-cost identity
  (`expectedCost_partitionStrategy_eq`).

## Main results

* `partitionStrategy_expectedCost_le`, `partitionStrategy_isCompetitive`,
  `partitionStrategy_expectedCost_toReal_le`: Partition is `(H_k, 0)`-competitive in `ℝ≥0∞` and `ℝ`.
* `partitionStrategy_tight`, `partitionStrategy_tight_on_fin`,
  `partitionStrategy_vs_markingStrategy_fin_four`: tight `H_k` characterization on arbitrary
  universes of size `≥ k + 1` and strict `k = 2, n = 4` separation from randomized marking.

## References

* [L. A. McGeoch and D. D. Sleator, *A Strongly Competitive Randomized Paging
  Algorithm*][McGeochSleator1991]
* [A. Fiat, R. M. Karp, M. Luby, L. A. McGeoch, D. D. Sleator, and N. E. Young, *Competitive Paging
  Algorithms*][FiatKarpLubyMcGeochSleatorYoung1991]
-/

open scoped ENNReal

public section

namespace Cslib.DataStructure.Paging

open Cslib.DataStructure.Online

section Decidable

variable {α : Type} [DecidableEq α]

/-- **McGeoch–Sleator Partition competitiveness (`ℝ≥0∞` cost bound)** [McGeochSleator1991]: for
every admissible initial cache `s₀` (`|s₀| ≤ k`), request sequence `reqs`, and valid offline
schedule `offStates` from `s₀`, the expected cost of `partitionStrategy` is at most `H_k` times
the offline schedule's cost. -/
theorem partitionStrategy_expectedCost_le {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α k).ValidSchedule s₀ reqs offStates) :
    (partitionStrategy k hk).expectedCost s₀ reqs ≤
      ENNReal.ofReal (harmonic k) * (problem α k).scheduleCost s₀ reqs offStates := by
  rw [expectedCost_partitionStrategy_eq hk hs₀,
    ← ENNReal.ofReal_natCast ((problem α k).scheduleCost s₀ reqs offStates),
    ← ENNReal.ofReal_mul (by exact_mod_cast harmonic_nonneg k)]
  refine ENNReal.ofReal_le_ofReal ?_
  simpa only [Rat.cast_mul, Rat.cast_natCast] using
    (Rat.cast_le (K := ℝ)).mpr (partExpectedCost_le_harmonic_mul_scheduleCost hk hs₀ hv)

/-- **McGeoch–Sleator Partition competitiveness (`BehavioralStrategy.IsCompetitive`)**
[McGeochSleator1991]: the Partition strategy is `(H_k, 0)`-competitive for demand paging against an
oblivious adversary over any page universe `α`. -/
theorem partitionStrategy_isCompetitive {k : ℕ} (hk : 0 < k) :
    (partitionStrategy (α := α) k hk).IsCompetitive (ENNReal.ofReal (harmonic k)) 0 :=
  fun _ hs₀ _ _ hv => by simpa only [add_zero] using partitionStrategy_expectedCost_le hk hs₀ hv

/-- Real-valued expectation form of McGeoch–Sleator Partition competitiveness. -/
theorem partitionStrategy_expectedCost_toReal_le {k : ℕ} (hk : 0 < k) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) {reqs : List α} {offStates : List (Finset α)}
    (hv : (problem α k).ValidSchedule s₀ reqs offStates) :
    ((partitionStrategy k hk).expectedCost s₀ reqs).toReal ≤
      (harmonic k : ℝ) * (problem α k).scheduleCost s₀ reqs offStates := by
  rw [expectedCost_partitionStrategy_eq hk hs₀,
    ENNReal.toReal_ofReal (by exact_mod_cast partExpectedCost_nonneg k (initPartTracker s₀) reqs)]
  simpa only [Rat.cast_mul, Rat.cast_natCast] using
    (Rat.cast_le (K := ℝ)).mpr (partExpectedCost_le_harmonic_mul_scheduleCost hk hs₀ hv)

/-- **Tight `H_k` characterization of randomized oblivious paging**: over any page universe
containing at least `k + 1` pages (`k + 1 ≤ S.card`, `0 < k`), `partitionStrategy` achieves
`(H_k, 0)`-competitiveness, while no behavioural randomized strategy is `(c, b)`-competitive
from `∅` for any `c < H_k` and finite `b ≠ ⊤`. -/
theorem partitionStrategy_tight {k : ℕ} (hk : 0 < k) {S : Finset α} (hS : k + 1 ≤ S.card) :
    (partitionStrategy (α := α) k hk).IsCompetitive (ENNReal.ofReal (harmonic k)) 0 ∧
      ∀ (B : BehavioralStrategy (problem α k)) {c b : ℝ≥0∞},
        c < ENNReal.ofReal (harmonic k) → b ≠ ⊤ → ¬ B.IsCompetitiveFrom ∅ c b :=
  ⟨partitionStrategy_isCompetitive hk,
    fun B {_ _} hc hb =>
      not_isCompetitiveFrom_behavioral_of_lt B (validCache_empty k) hS hc hb⟩

end Decidable

/-- **Tight `H_k` characterization on `Fin n` for every `0 < k < n`**: `partitionStrategy` achieves
`(H_k, 0)`-competitiveness on every finite page universe `Fin n`, matching the FKLMSY `H_k` lower
bound whenever `k < n` (in contrast to `markingStrategy`, which reaches `H_k` only for
`n ≤ k + 1`). -/
theorem partitionStrategy_tight_on_fin {k n : ℕ} (hk : 0 < k) (hkn : k < n) :
    (partitionStrategy (α := Fin n) k hk).IsCompetitive (ENNReal.ofReal (harmonic k)) 0 ∧
      ∀ (B : BehavioralStrategy (problem (Fin n) k)) {c b : ℝ≥0∞},
        c < ENNReal.ofReal (harmonic k) → b ≠ ⊤ → ¬ B.IsCompetitiveFrom ∅ c b :=
  ⟨partitionStrategy_isCompetitive hk,
    fun B {_ _} hc hb => fin_not_isCompetitiveFrom_empty_behavioral_of_lt hkn B hc hb⟩

/-- **Strict separation between Partition and Marking on `Fin 4` at `k = 2`**: `partitionStrategy 2`
is `(H_2, 0)`-competitive (`H_2 = 3 / 2`) on `Fin 4`, whereas `markingStrategy 2` is not
`(H_2, b)`-competitive for any finite additive constant `b ≠ ⊤`. -/
theorem partitionStrategy_vs_markingStrategy_fin_four :
    (partitionStrategy (α := Fin 4) 2 (by omega)).IsCompetitive (ENNReal.ofReal (harmonic 2)) 0 ∧
      ∀ {b : ℝ≥0∞}, b ≠ ⊤ →
        ¬ (markingStrategy (α := Fin 4) 2 (by omega)).IsCompetitive
            (ENNReal.ofReal (harmonic 2)) b :=
  ⟨partitionStrategy_isCompetitive (by omega),
    fun hb => markingStrategy_not_isCompetitive_harmonic_two_fin_four hb⟩

end Cslib.DataStructure.Paging
