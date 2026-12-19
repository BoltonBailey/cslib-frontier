/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Instance
public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Amortized
public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.Randomized
public import CslibFrontier.DataStructure.PrefixSums.CellProbe.FredmanSaksRandomized.SpecBridge

/-!
# Amortized and Las Vegas randomized Fredman–Saks lower bounds for dynamic prefix parity

Barrel module extending `CslibFrontier/DataStructure/PrefixSums/CellProbe/LowerBound.lean` with
the **Fredman–Saks (1989)** trade-off `t_q = Ω(log n / log (t_u (w + 1)))` [FredmanSaks1989] for:

1. **Deterministic schemes with amortized updates** (`FredmanSaksRandomized.Amortized`):
   step-indexed schemes `D : Cslib.CellProbe.IndexedScheme Op Result S w` bounded only in total
   (amortized) update probes across the update sequence rather than worst-case per-update depth.
2. **Las Vegas (zero-error) randomized schemes** (`FredmanSaksRandomized.Randomized`):
   `Cslib.CellProbe.Randomized.Scheme`, via cell-probe Yao averaging
   (`Cslib.CellProbe.Randomized.Scheme.runSeq_eq_indexedSchemeLaw_bind`, [Yao1977]) with
   simultaneous two-budget coin fixing on update and query probes.
3. **Certified `PrefixSums.spec (ZMod 2)` implementations** (`FredmanSaksRandomized.SpecBridge`):
   bridges to deterministic `DataStructure.CellProbe.StateTransitionImpl`, randomized
   `DataStructure.CellProbe.Randomized.StateTransitionImpl`, and `ObliviousSequenceImpl`.

## Main definitions

* `Cslib.DataStructure.PrefixSums.CellProbe.FSInput`: bit-assignment inputs for the `β ^ L`-step
  amortized chronogram sequence.
* `Cslib.DataStructure.PrefixSums.CellProbe.fsUpdates`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsPrefix`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsQueryIdx`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsFullSeq`,
  `Cslib.DataStructure.PrefixSums.CellProbe.fsAnswer`: the bit-reversed update sequence, prefixes,
  query indices, full sequences, and target parity answers.
* `Cslib.DataStructure.PrefixSums.CellProbe.FSAnswersOn`: pointwise correctness on a single
  `(t, X, q)` chronogram instance.
* `Cslib.DataStructure.PrefixSums.CellProbe.AnswersQueriesRandomized`: zero-error (Las Vegas)
  correctness for a randomized cell-probe scheme on dynamic prefix parity.

## Main results

* `Cslib.DataStructure.PrefixSums.CellProbe.card_fs_mul_le_sum_probes`,
  `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_of_amortized`: sum-form and probe-depth
  amortized Fredman–Saks bounds for step-indexed deterministic schemes.
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_amortized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_amortized_word`: logarithmic amortized
  Fredman–Saks lower bounds on `Op n`.
* `Cslib.DataStructure.PrefixSums.CellProbe.le_mul_expectedProbes_of_randomized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_randomized`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_randomized_word`: Las Vegas randomized
  Fredman–Saks lower bounds via two-budget Yao averaging [Yao1977].
* `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_det_stateTransitionImpl`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_rand_stateTransitionImpl`,
  `Cslib.DataStructure.PrefixSums.CellProbe.log_le_of_prefixSums_obliviousSequenceImpl`: bridges
  to certified `PrefixSums.spec (ZMod 2)` implementations.

## Scope

* **Initial potential inside the logarithm base:** the logarithmic lower bounds fold `initPot`
  (or `C.initPotential`) additively into the update cost `initPot + tu` inside the base
  `β = max 32 (32 * (initPot + tu) * ((c + 1) * w + 1))` (and `64 * (initPot + tu) * ...` in the
  randomized case), via the coarse bound `initPot ≤ β ^ L * initPot`. Consequently, the full
  asymptotic trade-off `t_q = Ω(log n / log (t_u (w + 1)))` applies when `initPot = O(tu)` (in
  particular `initPot = 0`), whereas `initPot = Θ(n)` makes `Nat.log β n` degenerate.
* **Query-probe hypotheses:** the randomized logarithmic bounds assume expected query probes
  `P.expectedStepProbes ops (.query i) ≤ tq` (or `P.expectedStepProbes ops (.sum len) ≤ tq`),
  averaged over `P.init` and all internal coins of `ops` and the query, after every update-only
  sequence `ops` (rather than worst-case over arbitrary or unreachable memories). Likewise, the
  deterministic amortized bounds assume query probes are bounded on memories reachable after
  update-only sequences `(D.runSeq ops).2` / `(P.runSeq ops).2`.

## References

* [M. L. Fredman and M. E. Saks, *The cell probe complexity of dynamic data
  structures*][FredmanSaks1989]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/
